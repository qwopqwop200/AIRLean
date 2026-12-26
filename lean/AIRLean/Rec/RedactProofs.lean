import AIRLean.Rec.Redact

/-!
# Formal Proofs for Deterministic Redaction (`AIRLean.Rec.RedactProofs`)

Proof-only module decoupled from `airlean-bin` (`AIRLean.Rec.Redact` holds all runtime
definitions). Proves idempotence, `/Users/` prefix/substring elimination, and sensitive
environment variable filtering under `namespace AIRLean.Rec.Redact`.
-/

namespace AIRLean.Rec.Redact

private theorem hasPrefixChars_mem (p xs : List Char) (h : hasPrefixChars p xs = true) :
    ∀ c ∈ p, c ∈ xs := by
  induction p generalizing xs with
  | nil => intro _ hc; cases hc
  | cons a ps ih =>
    cases xs with
    | nil => simp [hasPrefixChars] at h
    | cons b bs =>
      simp only [hasPrefixChars, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hrest⟩
      intro c hc; rcases List.mem_cons.mp hc with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih bs hrest c hm)

private theorem hasPrefixChars_append_self (p rest : List Char) :
    hasPrefixChars p (p ++ rest) = true := by
  induction p with | nil => rfl | cons _ _ ih => simp [hasPrefixChars, ih]

private theorem hasPrefixChars_false_of_disjoint (p q xs : List Char)
    (hdisj : hasPrefixChars q p = false ∧ hasPrefixChars p q = false)
    (hp : hasPrefixChars p xs = true) : hasPrefixChars q xs = false := by
  induction p generalizing q xs with
  | nil => simp [hasPrefixChars] at hdisj
  | cons a ps ih =>
    cases q with
    | nil => simp [hasPrefixChars] at hdisj
    | cons b qs =>
      cases xs with
      | nil => simp [hasPrefixChars] at hp
      | cons x rest =>
        simp only [hasPrefixChars, Bool.and_eq_true, beq_iff_eq] at hp
        rcases hp with ⟨rfl, hrest⟩
        simp only [hasPrefixChars, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hdisj ⊢
        by_cases hab : b = a
        · subst hab; exact .inr (ih qs rest ⟨by simpa using hdisj.1, by simpa using hdisj.2⟩ hrest)
        · exact .inl hab

private theorem lastSegmentGo_no_slash (cur cs : List Char) (h : ∀ c ∈ cs, c ≠ '/') :
    lastSegmentGo cur cs = cur.reverse ++ cs := by
  induction cs generalizing cur with
  | nil => simp [lastSegmentGo]
  | cons c rest ih =>
    simp only [lastSegmentGo, beq_false_of_ne (h c List.mem_cons_self), Bool.false_eq_true, ite_false]
    rw [ih (c :: cur) fun x hx => h x (List.mem_cons_of_mem c hx)]; simp

private theorem isSafeNameChar_not_slash (c : Char) (h : isSafeNameChar c = true) : c ≠ '/' := by
  rintro rfl; revert h; decide

private theorem isSafeNameChar_not_delim (c : Char) (h : isSafeNameChar c = true) : isDelim c = false := by
  cases hd : isDelim c with
  | false => rfl
  | true =>
    exfalso; simp only [isDelim, Bool.or_eq_true, beq_iff_eq] at hd
    repeat (rcases hd with hd | rfl)
    all_goals first | (subst hd; revert h; decide) | (revert h; decide)

private theorem sanitizeNameChars_all_safe (cs : List Char) :
    ∀ c ∈ sanitizeNameChars cs, isSafeNameChar c = true := by
  intro c hc; rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
  by_cases hs : isSafeNameChar x = true <;> simp [hs]; decide

private theorem sanitizeNameChars_id_of_safe (cs : List Char)
    (h : ∀ c ∈ cs, isSafeNameChar c = true) : sanitizeNameChars cs = cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp [sanitizeNameChars, h c List.mem_cons_self]
    exact ih fun x hx => h x (List.mem_cons_of_mem c hx)

private theorem safeBasenameChars_all_safe (cs : List Char) :
    ∀ c ∈ safeBasenameChars cs, isSafeNameChar c = true := by
  unfold safeBasenameChars; split
  · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  · exact sanitizeNameChars_all_safe _

private theorem safeBasenameChars_nonempty (cs : List Char) :
    (safeBasenameChars cs).isEmpty = false := by
  unfold safeBasenameChars; split
  · rfl
  · rename_i hne; unfold sanitizeNameChars; cases hb : lastSegmentChars cs <;> simp_all

private theorem safeBasenameChars_idempotent (cs : List Char) :
    safeBasenameChars (safeBasenameChars cs) = safeBasenameChars cs := by
  have hsafe := safeBasenameChars_all_safe cs
  have hlast : lastSegmentChars (safeBasenameChars cs) = safeBasenameChars cs := by
    unfold lastSegmentChars; rw [lastSegmentGo_no_slash [] _ fun c hc => isSafeNameChar_not_slash c (hsafe c hc)]; rfl
  change (if (lastSegmentChars (safeBasenameChars cs)).isEmpty then ['f', 'i', 'l', 'e']
    else sanitizeNameChars (lastSegmentChars (safeBasenameChars cs))) = safeBasenameChars cs
  rw [hlast, safeBasenameChars_nonempty cs]; simp only [Bool.false_eq_true, ite_false]
  exact sanitizeNameChars_id_of_safe _ hsafe

private theorem redactedSlash_safe_drop_idem (cs : List Char) :
    safeBasenameChars ((redactedSlashChars ++ safeBasenameChars cs).drop redactedSlashChars.length) =
      safeBasenameChars cs := by
  rw [List.drop_left, safeBasenameChars_idempotent]

private theorem redactPathChars_redactedSlash_fixed (cs : List Char) :
    redactPathChars (redactedSlashChars ++ safeBasenameChars cs) =
      redactedSlashChars ++ safeBasenameChars cs := by
  unfold redactPathChars
  have h4 : (redactedSlashChars ++ safeBasenameChars cs == redactedTagChars) = false := by
    cases safeBasenameChars cs <;> rfl
  have h5 := hasPrefixChars_append_self redactedSlashChars (safeBasenameChars cs)
  have h1 : (redactedSlashChars ++ safeBasenameChars cs).isEmpty = false := rfl
  have h2 : (hasPrefixChars libsPrefixChars (redactedSlashChars ++ safeBasenameChars cs) ||
      hasPrefixChars systemPrefixChars (redactedSlashChars ++ safeBasenameChars cs)) = false := rfl
  simp only [h1, h2, h4, h5, Bool.false_eq_true, ite_false, ite_true, redactedSlash_safe_drop_idem]

private theorem redactPathChars_redactedTag_fixed :
    redactPathChars redactedTagChars = redactedTagChars := by decide

private theorem redactPathChars_idempotent (cs : List Char) :
    redactPathChars (redactPathChars cs) = redactPathChars cs := by
  generalize heq : redactPathChars cs = out
  have hdef := heq; unfold redactPathChars at hdef
  repeat' (split at hdef)
  all_goals subst hdef
  all_goals first | rfl | exact heq | exact redactPathChars_redactedTag_fixed | exact redactPathChars_redactedSlash_fixed _

theorem redactPath_idempotent (p : String) :
    redactPath (redactPath p) = redactPath p := by
  unfold redactPath; rw [String.toList_ofList, redactPathChars_idempotent]

private theorem redactPathChars_users_result (rest : List Char) :
    redactPathChars (usersPrefixChars ++ rest) = redactedTagChars ∨
    redactPathChars (usersPrefixChars ++ rest) =
      redactedSlashChars ++ safeBasenameChars (usersPrefixChars ++ rest) := by
  unfold redactPathChars
  have h6 : bareLocalPrefixes.any ((usersPrefixChars ++ rest) == ·) = false := by
    cases rest <;> rfl
  have h7 : localHomePrefixes.any (hasPrefixChars · (usersPrefixChars ++ rest)) = true := by
    simp only [localHomePrefixes, bareLocalPrefixes, List.map_cons, List.any_cons, Bool.or_eq_true]
    exact .inl (hasPrefixChars_append_self usersPrefixChars rest)
  have h1 : (usersPrefixChars ++ rest).isEmpty = false := rfl
  have h2 : (hasPrefixChars libsPrefixChars (usersPrefixChars ++ rest) ||
      hasPrefixChars systemPrefixChars (usersPrefixChars ++ rest)) = false := rfl
  have h4 : ((usersPrefixChars ++ rest) == redactedTagChars) = false := rfl
  have h5 : hasPrefixChars redactedSlashChars (usersPrefixChars ++ rest) = false := rfl
  simp only [h1, h2, h4, h5, h6, h7, Bool.false_eq_true, ite_false, ite_true]
  split <;> simp

private theorem containsSubstr_users_no_slash (xs : List Char) (h : ∀ c ∈ xs, c ≠ '/') :
    containsSubstrChars usersPrefixChars xs = false := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hpre : hasPrefixChars usersPrefixChars (x :: rest) = false := by
      simp [usersPrefixChars, usersBareChars, hasPrefixChars, beq_false_of_ne (Ne.symm (h x List.mem_cons_self))]
    change (hasPrefixChars usersPrefixChars (x :: rest) || containsSubstrChars usersPrefixChars rest) = false
    rw [hpre, ih fun c hc => h c (List.mem_cons_of_mem x hc)]; rfl

private theorem not_contains_users_redactedSlash_safe (cs : List Char) :
    containsSubstrChars usersPrefixChars (redactedSlashChars ++ safeBasenameChars cs) = false := by
  have hnoslash : ∀ c ∈ safeBasenameChars cs, c ≠ '/' :=
    fun c hc => isSafeNameChar_not_slash c (safeBasenameChars_all_safe cs c hc)
  have htail := containsSubstr_users_no_slash (safeBasenameChars cs) hnoslash
  have hpreSlash : hasPrefixChars usersPrefixChars ('/' :: safeBasenameChars cs) = false := by
    cases hp : hasPrefixChars usersPrefixChars ('/' :: safeBasenameChars cs) with
    | false => rfl
    | true =>
      have hp' : hasPrefixChars ['U', 's', 'e', 'r', 's', '/'] (safeBasenameChars cs) = true := by
        simpa [usersPrefixChars, usersBareChars, hasPrefixChars] using hp
      exact False.elim (hnoslash '/' (hasPrefixChars_mem _ _ hp' '/' (by decide)) rfl)
  simp only [redactedSlashChars, redactedTagChars, List.cons_append, List.nil_append,
    containsSubstrChars, hasPrefixChars, usersPrefixChars, usersBareChars,
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hpreSlash htail ⊢
  repeat' (first | exact .inl (by decide) | exact hpreSlash | exact htail | refine ⟨?_, ?_⟩)

private theorem usersString_toList : "/Users/".toList = usersPrefixChars := by decide

/-- Headline theorem 1: `redactPath` strips `/Users/` from any `/Users/...` path so `/Users/`
appears neither as a prefix nor anywhere inside the redacted result. -/
theorem redactPath_removes_users_prefix (rest : String) :
    hasPrefixChars usersPrefixChars (redactPath ("/Users/" ++ rest)).toList = false ∧
    containsSubstr (redactPath ("/Users/" ++ rest)) "/Users/" = false := by
  unfold redactPath containsSubstr
  rw [String.toList_ofList, String.toList_append, usersString_toList]
  rcases redactPathChars_users_result rest.toList with h | h
  · rw [h]; decide
  · rw [h]; exact ⟨rfl, not_contains_users_redactedSlash_safe _⟩

/-- Headline theorem 2: `isSensitiveEnvKey` catches all core secret/token/credential key classes. -/
theorem isSensitiveEnvKey_catches_secret_token :
    isSensitiveEnvKey "SECRET" = true ∧ isSensitiveEnvKey "TOKEN" = true ∧
    isSensitiveEnvKey "API_KEY" = true ∧ isSensitiveEnvKey "PASSWORD" = true ∧
    isSensitiveEnvKey "AUTH" = true ∧ isSensitiveEnvKey "COOKIE" = true ∧
    isSensitiveEnvKey "OPENAI_API_KEY" = true ∧ isSensitiveEnvKey "GITHUB_TOKEN" = true ∧
    isSensitiveEnvKey "my_secret_value" = true ∧ isSensitiveEnvKey "session_cookie" = true := by decide

theorem isSensitiveEnvKey_of_pattern (k pat : String)
    (hpat : pat ∈ sensitiveEnvPatterns) (hsub : containsSubstr (toUpperAscii k) pat = true) :
    isSensitiveEnvKey k = true := List.any_eq_true.mpr ⟨pat, hpat, hsub⟩

/-- Headline theorem 3: every `(k, v)` remaining after `redactEnv` is guaranteed non-sensitive. -/
theorem redactEnv_drops_all_sensitive (env : List (String × String)) (k v : String)
    (hmem : (k, v) ∈ redactEnv env) : isSensitiveEnvKey k = false := by
  unfold redactEnv at hmem; rcases List.mem_map.mp hmem with ⟨⟨k', v'⟩, hfilt, heq⟩; cases heq
  simpa [Bool.not_eq_true'] using (List.mem_filter.mp hfilt).2

private theorem redactPathChars_nonempty (tok : List Char) (hne : tok.isEmpty = false) :
    (redactPathChars tok).isEmpty = false := by
  unfold redactPathChars; simp only [hne, Bool.false_eq_true, ite_false]
  (repeat' split) <;> first | rfl | exact hne

private theorem redactTokenChars_nonempty (tok : List Char) (hne : tok.isEmpty = false) :
    (redactTokenChars tok).isEmpty = false := by
  unfold redactTokenChars; simp only [hne, Bool.false_eq_true, ite_false]
  (repeat' split) <;> first | rfl | exact hne | exact redactPathChars_nonempty tok hne

private theorem redactedTagChars_no_delim : ∀ c ∈ redactedTagChars, isDelim c = false := by decide
private theorem redactedSlashChars_no_delim : ∀ c ∈ redactedSlashChars, isDelim c = false := by decide
private theorem hostTagChars_no_delim : ∀ c ∈ hostTagChars, isDelim c = false := by decide

private theorem redactedSlash_safe_no_delim (cs : List Char) :
    ∀ c ∈ redactedSlashChars ++ safeBasenameChars cs, isDelim c = false := fun c hc => by
  rcases List.mem_append.mp hc with h1 | h2
  · exact redactedSlashChars_no_delim c h1
  · exact isSafeNameChar_not_delim c (safeBasenameChars_all_safe cs c h2)

private theorem redactPathChars_no_delim (cs : List Char) (h : ∀ c ∈ cs, isDelim c = false) :
    ∀ c ∈ redactPathChars cs, isDelim c = false := by
  unfold redactPathChars
  (repeat' split) <;> first | exact h | exact redactedTagChars_no_delim | exact redactedSlash_safe_no_delim _ | (intro _ hc; cases hc)

private theorem redactTokenChars_no_delim (tok : List Char) (h : ∀ c ∈ tok, isDelim c = false) :
    ∀ c ∈ redactTokenChars tok, isDelim c = false := by
  unfold redactTokenChars
  (repeat' split) <;> first | exact h | exact redactedTagChars_no_delim | exact hostTagChars_no_delim |
    exact redactedSlash_safe_no_delim _ | exact redactPathChars_no_delim tok h | (intro _ hc; cases hc)

private theorem redactTokenChars_redactedSlash_fixed (cs : List Char) :
    redactTokenChars (redactedSlashChars ++ safeBasenameChars cs) =
      redactedSlashChars ++ safeBasenameChars cs := by
  unfold redactTokenChars
  have h1 : (redactedSlashChars ++ safeBasenameChars cs).isEmpty = false := rfl
  have h2 : (redactedSlashChars ++ safeBasenameChars cs == redactedTagChars) = false := by cases safeBasenameChars cs <;> rfl
  simp only [h1, h2, hasPrefixChars_append_self redactedSlashChars _, Bool.false_eq_true, ite_false, ite_true,
    redactedSlash_safe_drop_idem]

private theorem redactTokenChars_redactedTag_fixed : redactTokenChars redactedTagChars = redactedTagChars := by decide
private theorem redactTokenChars_hostTag_fixed : redactTokenChars hostTagChars = hostTagChars := by decide

private theorem localOrTilde_not_prefix (q : List Char)
    (hbare : bareLocalPrefixes.all (fun p => !hasPrefixChars q p) = true)
    (hpre : localHomePrefixes.all (fun p => !hasPrefixChars q p && !hasPrefixChars p q) = true)
    (htilde : hasPrefixChars q ['~', '/'] = false ∧ hasPrefixChars ['~', '/'] q = false)
    (tok : List Char) (h5 : (isLocalHomePathChars tok || hasPrefixChars ['~', '/'] tok) = true) :
    hasPrefixChars q tok = false := by
  rcases Bool.or_eq_true_iff.mp h5 with hhome | ht
  · unfold isLocalHomePathChars at hhome
    rcases Bool.or_eq_true_iff.mp hhome with hb | hp
    · obtain ⟨p, hpmem, heq⟩ := List.any_eq_true.mp hb
      have : tok = p := eq_of_beq heq; subst this; simpa using List.all_eq_true.mp hbare tok hpmem
    · obtain ⟨p, hpmem, hpx⟩ := List.any_eq_true.mp hp
      have hdisj := List.all_eq_true.mp hpre p hpmem
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdisj
      exact hasPrefixChars_false_of_disjoint p q tok hdisj hpx
  · exact hasPrefixChars_false_of_disjoint ['~', '/'] q tok htilde ht

private theorem redactTokenChars_idempotent (tok : List Char) :
    redactTokenChars (redactTokenChars tok) = redactTokenChars tok := by
  generalize heq : redactTokenChars tok = out
  have hdef := heq; unfold redactTokenChars at hdef
  repeat' (split at hdef)
  all_goals subst hdef
  all_goals first | rfl | exact heq | exact redactTokenChars_redactedTag_fixed |
    exact redactTokenChars_redactedSlash_fixed _ | exact redactTokenChars_hostTag_fixed | skip
  rename_i h1 h2 h3 _ h5
  have hnotLibs := localOrTilde_not_prefix libsPrefixChars (by decide) (by decide) (by decide) tok h5
  have hnotSys := localOrTilde_not_prefix systemPrefixChars (by decide) (by decide) (by decide) tok h5
  have hres : redactPathChars tok = redactedTagChars ∨
      redactPathChars tok = redactedSlashChars ++ safeBasenameChars tok := by
    unfold redactPathChars
    simp only [h1, hnotLibs, hnotSys, h2, h3, Bool.or_self, Bool.false_eq_true, ite_false]
    (repeat' split) <;> first | exact .inl rfl | exact .inr rfl | skip
    rename_i hbare hpre htl; exfalso
    rcases Bool.or_eq_true_iff.mp h5 with hhome | ht
    · unfold isLocalHomePathChars at hhome; simp [hbare, hpre] at hhome
    · simp [ht] at htl
  rcases hres with hEq | hEq <;> rw [hEq]
  · exact redactTokenChars_redactedTag_fixed
  · exact redactTokenChars_redactedSlash_fixed tok

private inductive WfTokens : Bool → List (Sum Char (List Char)) → Prop where
  | nil (prevWord : Bool) : WfTokens prevWord []
  | delim (prevWord : Bool) (c : Char) (rest : List (Sum Char (List Char))) :
      isDelim c = true → WfTokens false rest → WfTokens prevWord (.inl c :: rest)
  | word (tok : List Char) (rest : List (Sum Char (List Char))) :
      tok.isEmpty = false → (∀ c ∈ tok, isDelim c = false) →
      WfTokens true rest → WfTokens false (.inr tok :: rest)

private theorem splitTokensGo_wf (cur cs : List Char) (hcur : ∀ c ∈ cur, isDelim c = false) :
    WfTokens false (splitTokensGo cur cs) := by
  induction cs generalizing cur with
  | nil =>
    unfold splitTokensGo; split
    · exact .nil false
    · exact .word cur.reverse [] (by simp [List.isEmpty_reverse, *]) (fun c hc => hcur c (List.mem_reverse.mp hc)) (.nil true)
  | cons c rest ih =>
    unfold splitTokensGo
    by_cases hd : isDelim c = true
    · simp only [hd, ite_true]; split
      · exact .delim false c _ hd (ih [] fun _ hx => by cases hx)
      · exact .word cur.reverse (.inl c :: splitTokensGo [] rest)
          (by simp [List.isEmpty_reverse, *]) (fun x hx => hcur x (List.mem_reverse.mp hx))
          (.delim true c _ hd (ih [] fun _ hx => by cases hx))
    · simp only [hd, Bool.false_eq_true, ite_false]
      exact ih (c :: cur) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm; exact Bool.eq_false_iff.mpr hd; exact hcur x hm

private theorem splitTokensGo_append_nodelim (cur tok rest : List Char)
    (htok : ∀ c ∈ tok, isDelim c = false) :
    splitTokensGo cur (tok ++ rest) = splitTokensGo (tok.reverse ++ cur) rest := by
  induction tok generalizing cur with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, splitTokensGo, htok c List.mem_cons_self, Bool.false_eq_true, ite_false]
    rw [ih (c :: cur) fun x hx => htok x (List.mem_cons_of_mem c hx)]; simp [List.reverse_cons, List.append_assoc]

private theorem splitTokens_joinTokens_of_wf :
    ∀ (prevWord : Bool) (ts : List (Sum Char (List Char))), WfTokens prevWord ts →
      (prevWord = false → splitTokensGo [] (joinTokens ts) = ts) ∧
      (∀ cur : List Char, cur.isEmpty = false → prevWord = true →
        splitTokensGo cur (joinTokens ts) = .inr cur.reverse :: ts) := by
  intro prevWord ts hwf
  induction hwf with
  | nil _ => exact ⟨fun _ => rfl, fun cur hne _ => by simp [joinTokens, splitTokensGo, hne]⟩
  | delim _ c rest hd _ ih =>
    exact ⟨fun _ => by simp [joinTokens, splitTokensGo, hd, ih.1 rfl],
      fun cur hne _ => by simp [joinTokens, splitTokensGo, hd, hne, ih.1 rfl]⟩
  | word tok rest hne hnodelim _ ih =>
    refine ⟨fun _ => ?_, fun _ _ hf => by cases hf⟩
    simp only [joinTokens]
    rw [splitTokensGo_append_nodelim [] tok (joinTokens rest) hnodelim, List.append_nil,
      ih.2 tok.reverse (by simp [List.isEmpty_reverse, hne]) rfl, List.reverse_reverse]

private theorem map_wfTokens_redactToken :
    ∀ (prevWord : Bool) (ts : List (Sum Char (List Char))), WfTokens prevWord ts →
      WfTokens prevWord (ts.map (Sum.map id redactTokenChars)) := by
  intro prevWord ts hwf
  induction hwf with
  | nil p => exact .nil p
  | delim p c _ hd _ ih => exact .delim p c _ hd ih
  | word tok _ hne hnodelim _ ih =>
    exact .word (redactTokenChars tok) _ (redactTokenChars_nonempty tok hne) (redactTokenChars_no_delim tok hnodelim) ih

private theorem redactEmbeddedPathsChars_idempotent (cs : List Char) :
    redactEmbeddedPathsChars (redactEmbeddedPathsChars cs) = redactEmbeddedPathsChars cs := by
  unfold redactEmbeddedPathsChars splitTokens
  have hwf := map_wfTokens_redactToken false _ (splitTokensGo_wf [] cs fun _ h => by cases h)
  rw [(splitTokens_joinTokens_of_wf false _ hwf).1 rfl, List.map_map]
  congr 1; apply List.map_congr_left
  rintro (c | tok) _
  · rfl
  · simp only [Function.comp_apply, Sum.map_inr, redactTokenChars_idempotent]

theorem redactEmbeddedPaths_idempotent (s : String) :
    redactEmbeddedPaths (redactEmbeddedPaths s) = redactEmbeddedPaths s := by
  unfold redactEmbeddedPaths; rw [String.toList_ofList, redactEmbeddedPathsChars_idempotent]

theorem redactHostname_idempotent (h : String) : redactHostname (redactHostname h) = redactHostname h := by
  unfold redactHostname; split <;> rfl

theorem redactUsername_idempotent (u : String) : redactUsername (redactUsername u) = redactUsername u := by
  unfold redactUsername; split <;> rfl

theorem redactEnvValue_idempotent (k v : String) :
    redactEnvValue k (redactEnvValue k v) = redactEnvValue k v := by
  unfold redactEnvValue; dsimp only
  repeat' (split <;> simp_all [redactHostname_idempotent, redactUsername_idempotent, redactPath_idempotent, redactEmbeddedPaths_idempotent])

theorem redactEnv_idempotent (env : List (String × String)) :
    redactEnv (redactEnv env) = redactEnv env := by
  unfold redactEnv
  induction env with
  | nil => rfl
  | cons kv _ ih => rcases kv with ⟨k, v⟩; cases hb : isSensitiveEnvKey k <;> simp [hb, redactEnvValue_idempotent, ih]

/-- Headline theorem 4: deterministic redaction is strictly idempotent (`redact ∘ redact = redact`). -/
theorem redact_idempotent (cfg : RedactConfig) (r : RedactableRecord) :
    redactRecord cfg (redactRecord cfg r) = redactRecord cfg r := by
  unfold redactRecord
  simp only [RedactableRecord.mk.injEq, and_true]
  refine ⟨by cases cfg.redactPaths <;> simp [redactPath_idempotent],
    by cases cfg.redactPaths <;> simp [redactEmbeddedPaths_idempotent],
    by cases cfg.redactHostnames <;> simp [redactHostname_idempotent],
    by cases cfg.redactUsernames <;> simp [redactUsername_idempotent],
    by cases cfg.redactPaths <;> (try by_cases h : r.cwd.isEmpty = true) <;> simp_all,
    by cases cfg.redactPaths <;> (try by_cases h : r.argv.isEmpty = true) <;> simp_all,
    by cases cfg.redactEnvVars <;> simp [redactEnv_idempotent],
    by cases cfg.redactPayloads <;> (try by_cases h : r.payloadBytes ≥ cfg.payloadMinBytes) <;> simp_all⟩

end AIRLean.Rec.Redact
