import AIRLean.IR.Syntax
import AIRLean.Sem.Value

/-!
# Type layout and GEP offsets

Sizes, alignments, field offsets, and GEP byte offsets for `AIRLean.IR.Ty` under AIR's datalayout.
-/

namespace AIRLean.Sem
open AIRLean.IR

structure Info where
  size : Nat
  align : Nat
  alloc : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure Layout where
  intAlign : List (Nat × Nat) := [(1, 1), (8, 1), (16, 2), (32, 4), (64, 8)]
  vecAlign : List (Nat × Nat) :=
    [(16, 2), (24, 4), (32, 4), (48, 8), (64, 8), (96, 16), (128, 16), (192, 32), (256, 32),
     (512, 64), (1024, 128)]
  types : List (String × Ty) := []
  deriving Inhabited

def setAlign (tbl : List (Nat × Nat)) (bits abi : Nat) : List (Nat × Nat) :=
  (bits, abi) :: tbl.filter (·.1 != bits)

def Layout.parse (dl : String) (types : List (String × Ty) := []) : Layout :=
  (dl.splitOn "-").foldl (init := { types }) fun L part =>
    match part.toList with
    | c :: rest =>
      if (c == 'i' || c == 'v') && rest.contains ':' then
        match (String.ofList rest).splitOn ":" with
        | b :: a :: _ => match b.toNat?, a.toNat? with
          | some b, some a =>
            let abi := max 1 (a / 8)
            if c == 'i' then { L with intAlign := setAlign L.intAlign b abi }
            else { L with vecAlign := setAlign L.vecAlign b abi }
          | _, _ => L
        | _ => L
      else L
    | [] => L

def Layout.ofModule (m : Module) : Layout := Layout.parse m.datalayout m.types

def alignFor (tbl : List (Nat × Nat)) (bits : Nat) : Nat :=
  match tbl.filter (·.1 ≥ bits) with
  | e :: es => (es.foldl (fun m x => if x.1 < m.1 then x else m) e).2
  | [] => match tbl with
    | e :: es => (es.foldl (fun m x => if x.1 > m.1 then x else m) e).2
    | [] => 1

def roundUp (o a : Nat) : Nat := (o + a - 1) / a * a
def pow2Ceil (n : Nat) : Nat := if n = 0 then 2 else n.nextPowerOfTwo
def fieldAlign (packed : Bool) (f : Info) : Nat := if packed then 1 else max 1 f.align

def structGo (packed : Bool) : Nat → Nat → List Info → List Nat × Nat × Nat
  | o, m, [] => ([], o, m)
  | o, m, f :: fs =>
    let o' := roundUp o (fieldAlign packed f)
    let r := structGo packed (o' + f.alloc) (max m (fieldAlign packed f)) fs
    (o' :: r.1, r.2.1, r.2.2)

def structLayout (packed : Bool) (fs : List Info) : Info × List Nat :=
  let r := structGo packed 0 1 fs; let size := roundUp r.2.1 r.2.2
  (⟨size, r.2.2, size⟩, r.1)

def Layout.resolve (L : Layout) : Ty → Ty
  | .named n => (L.types.lookup n).getD (.named n) | t => t

def layoutFuel : Nat := 256

def Layout.infoF (L : Layout) : Nat → Ty → R Info
  | 0, _ => .error (.unsupported "layout: type nesting too deep")
  | fuel + 1, t => match t with
    | .int b => let n := (b + 7) / 8; let a := alignFor L.intAlign b; pure ⟨n, a, roundUp n a⟩
    | .float k => let n := k.bits / 8; pure ⟨n, n, n⟩
    | .ptr .. | .func .. => pure ⟨8, 8, 8⟩
    | .vec n e => do
      let sz ← match L.resolve e with
        | .int 1 => pure ((n + 7) / 8, n)
        | e' => do let es := (← L.infoF fuel e').size; pure (es * n, es * n * 8)
      let a := (L.vecAlign.lookup sz.2).getD (pow2Ceil sz.1)
      pure ⟨sz.1, a, roundUp sz.1 a⟩
    | .arr n e => do let i ← L.infoF fuel e; pure ⟨i.alloc * n, i.align, i.alloc * n⟩
    | .struct fs packed => do pure (structLayout packed (← fs.mapM (L.infoF fuel))).1
    | .named nm => match L.types.lookup nm with
      | some t' => L.infoF fuel t' | none => .error (.unsupported s!"layout of unknown type %{nm}")
    | .void => pure ⟨0, 1, 0⟩
    | .label | .metadata => .error (.unsupported "layout of label or metadata")

def Layout.info (L : Layout) (t : Ty) : R Info := L.infoF layoutFuel t

def Layout.fieldOffsets (L : Layout) (fs : List Ty) (packed : Bool) : R (List Nat) := do
  pure (structLayout packed (← fs.mapM L.info)).2

def Layout.stride (L : Layout) : Ty → R Nat
  | .arr _ e => return (← L.info e).alloc
  | .vec _ e => match L.resolve e with
    | .int 1 => .error (.unsupported "stride of bit-packed <n x i1> vector")
    | _ => return (← L.info e).size
  | t => .error (.unsupported s!"stride of a non-sequential type {repr t}")

def sextIdx (w : Nat) (b : UInt64) : Int :=
  let x := (b &&& mask w).toNat
  if w ≠ 0 ∧ x ≥ 2 ^ (w - 1) then (x : Int) - 2 ^ w else x

def Layout.gepRest (L : Layout) : Nat → Ty → List (Nat × UInt64) → R Int
  | _, _, [] => pure 0
  | 0, _, _ => .error (.unsupported "GEP: type nesting too deep")
  | fuel + 1, t, (w, b) :: rest => match L.resolve t with
    | .struct fs packed => do
      let k := (b &&& mask w).toNat
      match fs[k]? with
      | some f => do return ((← L.fieldOffsets fs packed).getD k 0) + (← L.gepRest fuel f rest)
      | none => .error (.unsupported s!"GEP: struct index {k} out of range")
    | .arr _ e => do return sextIdx w b * (← L.info e).alloc + (← L.gepRest fuel e rest)
    | .vec _ e => match L.resolve e with
      | .int 1 => .error (.unsupported "GEP into bit-packed <n x i1> vector")
      | _ => do return sextIdx w b * (← L.info e).size + (← L.gepRest fuel e rest)
    | t' => .error (.unsupported s!"GEP into non-aggregate {repr t'}")

def Layout.gepOffset (L : Layout) (srcTy : Ty) : List (Nat × UInt64) → R Int
  | [] => pure 0
  | (w, b) :: rest => do return sextIdx w b * (← L.info srcTy).alloc + (← L.gepRest layoutFuel srcTy rest)

/-! ## Layout facts -/

theorem roundUp_ge (o a : Nat) (ha : 1 ≤ a) : o ≤ roundUp o a := by
  unfold roundUp; have h := Nat.lt_mul_div_succ (o + a - 1) (by omega : 0 < a)
  rw [Nat.mul_comm, Nat.succ_mul] at h; omega

theorem dvd_roundUp (o a : Nat) : a ∣ roundUp o a := Nat.dvd_mul_left a _

theorem fieldAlign_pos (packed : Bool) (f : Info) : 1 ≤ fieldAlign packed f := by
  unfold fieldAlign; split <;> omega

theorem structGo_spec (packed : Bool) :
    ∀ (fs : List Info) (o m : Nat),
      o ≤ (structGo packed o m fs).2.1 ∧ m ≤ (structGo packed o m fs).2.2 ∧
      (structGo packed o m fs).1.length = fs.length ∧
      ∀ i (hi : i < fs.length),
        ∃ off, (structGo packed o m fs).1[i]? = some off ∧
          off + fs[i].alloc ≤ (structGo packed o m fs).2.1 ∧
          fieldAlign packed fs[i] ≤ (structGo packed o m fs).2.2 ∧
          fieldAlign packed fs[i] ∣ off
  | [], _, _ => by simp [structGo]
  | f :: fs, o, m => by
    have ih := structGo_spec packed fs (roundUp o (fieldAlign packed f) + f.alloc) (max m (fieldAlign packed f))
    have hr := roundUp_ge o _ (fieldAlign_pos packed f)
    simp only [structGo, List.length_cons]
    refine ⟨by omega, by omega, by simp [ih.2.2.1], fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨_, rfl, by simp; omega, by simp; omega, dvd_roundUp _ _⟩
    | succ j =>
      obtain ⟨off, h1, h2, h3, h4⟩ := ih.2.2.2 j (by simpa using hi)
      exact ⟨off, by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩

theorem struct_field_fits (packed : Bool) (fs : List Info) (i : Nat) (hi : i < fs.length) :
    ∃ off, (structLayout packed fs).2[i]? = some off ∧ off + fs[i].alloc ≤ (structLayout packed fs).1.size := by
  have hs := structGo_spec packed fs 0 1
  obtain ⟨off, h1, h2, _, _⟩ := hs.2.2.2 i hi
  have := roundUp_ge (structGo packed 0 1 fs).2.1 _ (by omega : 1 ≤ (structGo packed 0 1 fs).2.2)
  exact ⟨off, h1, by simp only [structLayout]; omega⟩

theorem struct_field_aligned (fs : List Info) (i : Nat) (hi : i < fs.length) :
    ∃ off, (structLayout false fs).2[i]? = some off ∧ max 1 fs[i].align ∣ off ∧
      max 1 fs[i].align ≤ (structLayout false fs).1.align := by
  obtain ⟨off, h1, _, h3, h4⟩ := (structGo_spec false fs 0 1).2.2.2 i hi
  exact ⟨off, h1, by simpa [fieldAlign] using h4, by simpa [fieldAlign, structLayout] using h3⟩

theorem struct_size_aligned (packed : Bool) (fs : List Info) :
    (structLayout packed fs).1.align ∣ (structLayout packed fs).1.size := dvd_roundUp _ _

end AIRLean.Sem
