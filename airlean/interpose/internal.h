// Shared internal declarations for AIRLean's Metal dispatch recorder (`airlean/interpose/`).
//
//
// Loaded with DYLD_INSERT_LIBRARIES into a process we start ourselves (MLX, PyTorch MPS, ...).
// Records every compute dispatch as one JSON line in the airlean.dispatch.Dispatch format.
//
// Environment:
//   MTLREC_OUT            output JSONL path (required; nothing is hooked without it)
//   MTLREC_SNAPSHOT=1     copy the visible bytes of every bound buffer at encode time; when
//                         the whole MTLBuffer fits the cap, also the bytes before the binding
//                         offset ("data_before"), which negative-stride kernels read
//   MTLREC_SNAPSHOT_MAX   per-buffer snapshot cap in bytes (default 64 MiB); a binding whose
//                         visible bytes exceed it gets a window [offset, offset + cap) only
//                         (len(data) < length)
//   MTLREC_SNAPSHOT_WINDOW=0  disable partial window snapshots when a binding exceeds
//                         MTLREC_SNAPSHOT_MAX (default: 1, snapshot [offset, offset + cap))
//   MTLREC_SNAPSHOT_PRIVATE=0  do not snapshot private-storage buffers (default: copied out
//                         through a blit on the recorder's own queue when final)
//   MTLREC_DEDUPE_N       snapshot each launch signature at most N times (default: unlimited);
//                         later launches are recorded without data, "skipped": "dedupe" (see
//                         dedupe_signature)
//   MTLREC_KEEP_KERNELS   comma-separated kernel names or glob patterns exempt from dedupe
//                         skipping
//   MTLREC_MAX_BYTES      stop snapshotting once the main JSONL and the blob store hold this
//                         many bytes on disk; later
//                         dispatches are still recorded, without data, "skipped": "budget"
//                         (default: unlimited; airlean/recorder.py passes 1 GiB)
//   MTLREC_GPU_SNAPSHOT   with MTLREC_SNAPSHOT=1: 1 (default) a binding whose encode-time bytes
//                         are not final is copied on the GPU right before its dispatch instead
//                         (see "GPU-side snapshots"); 2 also copy the bindings whose CPU snapshot
//                         is valid (a cross-check: both are written); 0 off
//   MTLREC_GPU_INFLIGHT   bytes of GPU-snapshot staging in flight at once (default: an eighth
//                         of the device's recommended working set, 1 to 4 GiB); a binding
//                         over it gets no GPU copy
//   MTLREC_GPU_ERROR_STATUS=1  request MTLCommandBufferErrorOptionEncoderExecutionStatus on
//                         command buffers and insert debug signposts for GPU fault attribution
//   MTLREC_AFTER=1        also snapshot bound buffers when the command buffer completes
//                         (written to $MTLREC_OUT.after.jsonl as {seq,index,data})
//   MTLREC_BLOB_FILE      path to a shared blob store reused across runs (default:
//                         $MTLREC_OUT.blobs)
//   MTLREC_BLOB_CODEC     blob compression codec: auto (default), zlib, shuffle4-zlib
//                         (or shuffle-zlib), shuffle2-zlib, or lz4
//   MTLREC_BLOB_LEVEL     zlib compression level 1..9 (default: 1; 6 for shuffle*-zlib)
//   MTLREC_LIBDIR         where metallibs loaded from memory (newLibraryWithData:) are saved
//                         (default: <dir of MTLREC_OUT>/libs)
//   MTLREC_TRACE=1        log every hooked call to stderr
//   MTLREC_CENSUS=1       count the program's calls of Metal methods the recorder does not
//                         hook; the exit meta line names them ("census", see "API census")
//   MTLREC_EVENTS=0       do not write the ordering trace $MTLREC_OUT.events.jsonl (default: on)
//   MTLREC_GUARD=1        install SIGBUS/SIGSEGV page-guard handlers to trap host accesses to
//                         GPU-in-flight shared buffers (requires MTLREC_EVENTS != 0)
//   MTLREC_ROTATE_SIGNAL=0  disable SIGUSR1 log rotation (default: enabled when SIGUSR1 is
//                         SIG_DFL)
//   MTLREC_CHILDREN       which child processes get the recorder: all (default), python (only
//                         executables whose name starts with "python"), none; the others are
//                         started without it and named by an "unrecorded-child" note, why
//                         "excluded" (see child_env)
//   MTLREC_TORCH_EXTENTS=1  (read by airlean/pyhook/sitecustomize.py, not here) the
//                         recorded Python process reports PyTorch storage extents through
//                         mtlrec_extent_push/pop/out (see "tensor extents" below)
// Side files: $MTLREC_OUT.meta.jsonl (one line per process at start and at exit: concrete
// classes, per-selector call counts, unsupported API use; the start line names the format,
// see MTLREC_FORMAT_VERSION, and the environment, see start_env; a "note" line {what:
// "write-failed", file, seq | n} for every line the recorder could not write (file "meta", no
// id: before the exit line, see g_meta_lost), which makes the analysis exit 3; a "library" line
// {path, size, mtime_ns, sha256} per metallib file loaded by path, see manifest_library; an
// "invalid" line {seq, buffer, why} for a snapshot found stale after its dispatch line was
// written, see recheck_snapshots). The start line requires "snapshot-validity": a reader that does not
// apply the invalid lines must refuse the recording; and "icb-range" (format 2.3): a reader that
// does not drop the indirect commands not known to have run must refuse it (see
// execute_icb_pending).
// $MTLREC_OUT.blobs: the blob store (format 2, see "blob store"): every snapshot and every
// source of 1 KiB or more, cut into 64 KiB chunks stored once per content id, compressed; lines
// name them by id ("blob": {id, start, len} on a binding, "source_blob" on a dispatch line).
// $MTLREC_OUT.gpu.jsonl: GPU-side snapshots {seq, buffer, start, len, blob, status[, unordered]},
// written when the command buffer completes; a binding they replace says "snap": "gpu" in its
// dispatch line (see "GPU-side snapshots"). A line with "icb_call" instead of seq is the copy of
// the range of an executeCommandsInBuffer call that the GPU wrote (see execute_icb_pending).
// A process image ends with an "exit" line (atexit, the _exit hook, or SIGTERM: "signal", see
// on_sigterm) or an "exec" line {path, dispatches} ("exec-failed" when the exec returns, and the exit line comes later); a
// "note" line {what: "unrecorded-child", path, why: protected|environment[, cmd, cmd_len]}
// names a child that runs without the recorder, and {what: "late-load"} a recorder loaded after
// the program started (see "process start, end, children"). The analysis exits 3 for each,
// except for a child left out on purpose by MTLREC_CHILDREN (why: excluded) and a shell whose
// command runs only programs without GPU work (see child_note).
// Every line of every file carries "pid" and "epoch": (pid, epoch) names one process image.
// The epoch is CLOCK_MONOTONIC_RAW in ns when the recorder started in that image: a program
// that execs itself keeps its pid but runs the constructor again (new epoch, counters from 0),
// and a fork child (pthread_atfork) gets a new epoch and continues its parent's counters. So
// seq, n and command buffer ids are unique per (pid, epoch), never per pid alone.
// $MTLREC_OUT.events.jsonl: the ordering trace read by the Lean hazard engine
// (`airlean-bin hazardextcmd` / `lean/AIRLean/`), one JSON object per
// host-side Metal call that orders GPU work, in call order ("n": counter per (pid, epoch)).
// Kinds ("ev"): cb (command buffer created: cb, q, unretained), enc (encoder created: enc, cb,
// kind compute|blit, concurrent), end (endEncoding), dispatch (seq of the dispatch line, enc,
// cb, bufs [[buffer_id, uid]...], pso {max_threads, exec_width, static_tg}; "icb_call": the
// executeCommandsInBuffer call of an indirect command, see execute_icb; "icb_pending" [i, i + 1]:
// a command not known to have run, see execute_icb_pending), barrier (enc,
// scope bitmask | resources [[buffer_id, uid]...]; "icb": command index for an indirect
// command's setBarrier, see execute_icb; "icb_pending" [lo, hi): the commands it stands for),
// fence_update / fence_wait (enc, fence),
// signal / wait (cb, event, value), blit (enc, op copy|fill, src/dst [[buffer_id, uid]],
// offsets, size), enqueue (cb: an explicit enqueue), commit (cb), complete (cb, status,
// domain, code, error: from a completion handler), host_wait (cb, status, optional via: waitUntilCompleted returned / the program saw a final
// status / a completion or feedback handler ran), host_event (event, value, optional via: the program saw a shared event's value or notification), host_signal
// (event, value: the program set a shared event's value, setSignaledValue:), buffer (buf,
// uid, len, storage, hazard tracked|untracked, heap), mtl4 (q: a Metal 4 queue was created;
// its work has no other events, see "Metal 4"). Buffer "uid"s distinguish MTLBuffers that
// reuse an address; fence / event ids are per-object serials.
//
// Hooks are installed per concrete class with class_replaceMethod; each installed IMP is a
// block that captures the class's original IMP.  Classes are discovered by creating dummy
// objects in the constructor and lazily whenever a hooked factory returns an object of a
// class we have not hooked yet.  Object-returning hooks use void* so ARC never changes the
// ownership of +1 ("new...") results; a per-thread depth counter makes nested calls (one
// Metal API implemented on top of another, debug-layer wrappers) pass through unrecorded.


#ifndef AIRLEAN_INTERPOSE_INTERNAL_H
#define AIRLEAN_INTERPOSE_INTERNAL_H

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#import <IOSurface/IOSurface.h>
#import <objc/runtime.h>
#import <objc/message.h>
#import <CommonCrypto/CommonDigest.h>
#include <compression.h>
#include <zlib.h>
#include <pthread.h>
#include <signal.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <fnmatch.h>
#include <unistd.h>
#include <stdatomic.h>
#include <os/lock.h>
#include <dlfcn.h>
#include <spawn.h>
#include <crt_externs.h>
#include <sys/sysctl.h>
#include <sys/mman.h>
#include <sys/ucontext.h>
#include <mach-o/dyld.h>
#include <mach-o/fat.h>
#include <mach-o/getsect.h>
#include <mach/mach.h>
#include <mach/mach_vm.h>
#include <arpa/inet.h>


#define MTLREC_INTERNAL __attribute__((visibility("hidden")))

#define MAXB 32
#define MAXT 128

// Render stage bitmask constants (indices match RecRenderEnc arrays: 0=vertex, 1=fragment, 2=object, 3=mesh, 4=tile).
#define REC_STAGE_VERTEX   (1u << 0)
#define REC_STAGE_FRAGMENT (1u << 1)
#define REC_STAGE_OBJECT   (1u << 2)
#define REC_STAGE_MESH     (1u << 3)
#define REC_STAGE_TILE     (1u << 4)
#define REC_STAGES_REGULAR (REC_STAGE_VERTEX | REC_STAGE_FRAGMENT)
#define REC_STAGES_MESH    (REC_STAGE_OBJECT | REC_STAGE_MESH | REC_STAGE_FRAGMENT)
#define REC_STAGES_TILE    (REC_STAGE_TILE)
#define REC_STAGES_RENDER  (REC_STAGE_VERTEX | REC_STAGE_FRAGMENT | REC_STAGE_OBJECT | REC_STAGE_MESH)

// Recording format written here (lean/AIRLean/Rec/Recording.lean reads it; its FORMAT_VERSION must be the
// same): in the meta start line, and its major as "fmt" on every
// dispatch line, because a dispatch file can travel without its meta file.
#define MTLREC_FORMAT "airlean-recording"
#define MTLREC_FORMAT_VERSION "2.5"


typedef size_t (*iosurf_plane_fn)(IOSurfaceRef, size_t);

#define LOCK pthread_mutex_lock(&g_lock)
#define UNLOCK pthread_mutex_unlock(&g_lock)
#define NOSTRIDE NSUIntegerMax
#define PEND_RAW_BIT (1ull << 63)
typedef struct { uint64_t key; uint64_t r[4]; } PendingKey;          // no padding: 40 bytes
typedef struct { uint64_t key; uint64_t r[4]; long n; } Pending;     // r: gpu lo, hi, cpu lo, hi
#define BLOB_CHUNK (64u << 10)
#define BLOB_ID 16
typedef struct {
    uint8_t *keys;   // cap * BLOB_ID bytes
    uint8_t *used;   // cap bytes (0 empty, 1 occupied)
    size_t cap;      // power of 2
    size_t len;
} BlobIdSet;
typedef struct { int dt; const char *name; char kind; int esize; int n; } DTInfo;
typedef struct {
    uint64_t addr;
    uint64_t end;
    uint64_t sub_max_end;
    long uid;
    const void *ptr;
    void *ref;                  // CFBridgingRetain(RecBufRef *), released on compaction
} BufRegEntry;
#define SCAN_BUFFER_MAX 4096   // scan the first bytes of bound buffers for embedded GPU pointers
#define CENSUS_N 16384
typedef void *(*IMP_o)(id, SEL);
typedef void *(*IMP_oo)(id, SEL, id);
typedef void *(*IMP_oe)(id, SEL, id, void *);
typedef void *(*IMP_ooe)(id, SEL, id, id, void *);

// Resource-ID namespace indices (see provenance.m).
enum {
    RID_TEX = 0,
    RID_SMP = 1,
    RID_ACCEL = 2,
    RID_VFT = 3,
    RID_IFT = 4,
    RID_RENDER_PSO = 5,
    RID_OTHER = 6,
    RID_KIND_COUNT = 7,
};

// Internal Objective-C state classes (implementations live in their owning .m files).
@class RecCB;
@class RecEnc;
@class RecICB;

MTLREC_INTERNAL @interface RecWeakBox : NSObject { @public __weak id obj; } @end

MTLREC_INTERNAL @interface RecCB : NSObject {
@public
    long cbid;
    long qid;                  // queue serial (0: unknown)
    long enq;                  // order of an explicit enqueue (0: not enqueued)
    long pos;                  // its place in queue order: enq, else its commit's (0: neither yet)
    NSMutableSet *touched;     // NSData(PendingKey) bound/written earlier in this CB
    NSMutableSet *touchedUids; // NSNumber(buffer uid) bound/written earlier in this CB (buffer_released)
    NSMutableArray *afters;    // @[seq, index, buffer, offset, staging buffer | NSNull]
    NSMutableArray *checks;    // @[seq, buffer, start, length, hash] of valid CPU/private snapshots
    NSMutableArray *icbChecks; // @[icb, @(gen), @[seq, ...]] of recorded ICB dispatches
    NSMutableArray *guardBufs; // @[buffer, @(uid)] CPU-visible buffers protected on commit (MTLREC_GUARD=1)
    NSMutableArray *gsnaps;    // @[seq | NSNull, buffer id, start, staging, length, group | NSNull, line fields
                               // | NSNull, objects kept alive | NSNull]: GPU copies (write_gpu_snaps)
    _Atomic BOOL committed;
    BOOL released;             // touched entries removed from the pending memory
    _Atomic BOOL hostSaw;      // a host_wait event was written for this command buffer
    BOOL opaque;               // it has an encoder whose writes the recorder does not follow
    __weak id obj;             // the command buffer (its live status, see buffer_released)
    __weak id queueObj;        // parent MTLCommandQueue for Metal 3 CBs (residency sets)
    NSHashTable *rsets;        // weak RecRSet instances attached via useResidencySet(s):
    NSMutableArray *noneSeqs;  // seqs of dispatches on this CB that had a "resident": "none" resource
    _Atomic BOOL finished;     // our completion handler has returned (at_exit waits for it)
    _Atomic BOOL active;       // counted in g_active_cbs
    BOOL isMtl4;               // MTL4CommandBuffer (no -status selector; tracked via finished/committed)
    BOOL isIO;                 // MTLIOCommandBuffer (MTLIOStatus != MTLCommandBufferStatus)
    long ioEncId;              // synthetic blit encoder id for MTLIOCommandBuffer writes
    BOOL ioEncEnded;           // synthetic encoder end emitted on commit
    long allocUid;             // backing MTL4CommandAllocator uid (0: none/Metal 3)
    BOOL ready;                // kState initialization (handlers installed) complete
    id doneEv;                 // Metal 4 trailing completion MTLSharedEvent (live status check)
    uint64_t doneVal;          // Metal 4 trailing completion signal value
    long activeM4Eid;          // currently open Metal 4 compute encoder id (0: none)
    BOOL hasM4Gsnaps;          // has Metal 4 gsnaps entries tracked by g_m4_gsnaps_live
}
@end

MTLREC_INTERNAL @interface RecEnc : NSObject {
@public
    id pso;
    __weak id bufs[MAXB];      // weak: the recorder must not keep a freed buffer alive
    uint64_t buf_uids[MAXB];   // recorded buffer uid even if the weak ref later becomes nil
    NSUInteger offs[MAXB];
    NSUInteger strides[MAXB];  // attributeStride of setBuffer / setBytes (NOSTRIDE: none)
    NSData *__strong bytes[MAXB];
    BOOL nilset[MAXB];         // setBuffer:nil at this index: the kernel sees a null pointer
    BOOL concurrent;           // MTLDispatchTypeConcurrent
    NSMutableArray *group;     // concurrent: seqs of the dispatches since the last buffer barrier
                               // (-1: a command the recorder did not see), see write_gpu_snaps
    NSUInteger tgmem[MAXB];
    BOOL tgset[MAXB];
    BOOL textures;
    NSMutableDictionary *texs; // NSNumber(index) -> bound texture (texture_dict), see "textures"
    NSMapTable *texBufs;       // NSNumber(index) -> weak backing id<MTLBuffer> of buffer-backed texture
    NSMapTable *texObjs;       // NSNumber(index) -> weak root id<MTLTexture> of non-buffer-backed texture
    NSMutableIndexSet *samplers;  // indices of bound sampler states
    BOOL heaps;
    BOOL tables;               // visible function tables: calls the replay cannot rebuild
    NSMutableIndexSet *rtSlots; // buffer indices holding intersection function tables / accel structs
    NSMutableIndexSet *rtIftSlots; // buffer indices holding non-nil intersection function tables
    NSMapTable *rtIftObjs;     // NSNumber(index) -> weak id<MTLIntersectionFunctionTable>
    NSMutableDictionary *rtAccels; // NSNumber(index) -> captured acceleration structure descriptor
    uint64_t accelUids[MAXB];  // bound MTLAccelerationStructure obj_uids per buffer slot
    BOOL accelUntracked[MAXB]; // whether each bound acceleration structure is untracked
    BOOL rtIft;                // non-nil intersection function table bound on this encoder
    BOOL stageIn;              // setStageInRegion: called on this encoder
    NSHashTable *used;         // weak pointer-identity set of resources from useResource(s):usage:
    NSMutableDictionary *usedUsage; // buf_id(r) -> @(combined MTLResourceUsage)
    NSHashTable *usedHeaps;    // weak pointer-identity set of heaps from useHeap(s):
    NSHashTable *everBound;    // every buffer bound on it at an index so far (weak)
    NSMutableArray *noneSeqs;  // seqs of its dispatches that reach a resource not made resident
    RecCB *cb;
    long eid;                  // encoder serial (events.jsonl)
    BOOL mtl4;                 // a Metal 4 encoder: none of its work is in events.jsonl
    NSUInteger m4stages;       // Metal 4: stages encoded since the last visibility barrier (mtl4_barrier)
    NSSet *m4prior;            // Metal 4: what earlier encoders of its command buffer touched (mtl4_outside)
    os_unfair_lock busy_lock;  // held by the thread inside one of its hooked methods (enc_busy_in)
    _Atomic uint64_t busy;     // the last thread that took it
    _Atomic(const char *) busy_sel;
    BOOL raced;                // a "concurrent" event was written for it
}
@end

MTLREC_INTERNAL @interface RecWait : NSObject { @public id ev; uint64_t val; __weak RecCB *cb; BOOL hasCb; } @end

MTLREC_INTERNAL @interface RecRidTag : NSObject {
@public
    uint64_t rid;
    const void *ptr;
    int kind;
}
@end

MTLREC_INTERNAL @interface RecVft : NSObject {
@public
    __weak id pso;             // the pipeline that made it
    NSMutableArray *entries;   // function name | NSNull (not set)
    BOOL unknown;              // an entry was set from a handle the recorder did not see made
    NSMutableArray *uses;      // RecVftUse: dispatches whose command buffer may not have completed
}
@end

MTLREC_INTERNAL @interface RecVftUse : NSObject {
@public
    __weak RecCB *cb;
    long seq;
    NSUInteger index;
}
@end

MTLREC_INTERNAL @interface RecIft : NSObject {
@public
    __weak id pso;             // the pipeline that made it
    NSMutableArray *entries;   // NSString (fn name or opaque marker) | NSNull
    __weak id bufs[MAXB];      // buffers bound via setBuffer:offset:atIndex:
    NSUInteger offs[MAXB];
    BOOL unknown;              // an entry was set from a handle the recorder did not see made
    NSMutableArray *uses;      // RecVftUse: dispatches whose command buffer may not have completed
}
@end

MTLREC_INTERNAL @interface RecBufRef : NSObject { @public __weak id buf; const void *ptr; NSUInteger len; long uid; BOOL dead; } @end

MTLREC_INTERNAL @interface RecBufTag : NSObject { @public uint64_t addr; const void *ptr; long uid; _Atomic long gen; _Atomic BOOL nocopy; RecBufRef *ref; } @end

MTLREC_INTERNAL @interface RecRSet : NSObject {
@public
    NSHashTable *pendingAdd;    // weak allocations added since last commit
    NSHashTable *pendingRemove; // weak allocations removed since last commit
    BOOL pendingRemoveAll;      // removeAllAllocations called since last commit
    NSHashTable *committed;     // weak allocations committed in this set
    NSHashTable *queues;        // weak command queues this set is attached to
    BOOL requested;             // requestResidency active (cleared by endResidency)
    uint64_t commitGen;         // monotonic generation per commit()
    NSMapTable *lastAddGen;     // weak allocation -> NSNumber(commitGen) of last commit that added it
}
@end

typedef struct {
    uint64_t uid;
    uint32_t levelLo;
    uint32_t levelHi;
    uint32_t sliceLo;
    uint32_t sliceHi;
} RecTexSubres;

MTLREC_INTERNAL @interface RecRenderEnc : NSObject {
@public
    id pso;
    __weak id vbufs[MAXB];
    uint64_t vbuf_uids[MAXB];
    NSUInteger voffs[MAXB];
    NSUInteger vstrides[MAXB];
    NSData *__strong vbytes[MAXB];
    BOOL vnil[MAXB];
    __weak id fbufs[MAXB];
    uint64_t fbuf_uids[MAXB];
    NSUInteger foffs[MAXB];
    NSData *__strong fbytes[MAXB];
    BOOL fnil[MAXB];
    __weak id obufs[MAXB];
    uint64_t obuf_uids[MAXB];
    NSUInteger ooffs[MAXB];
    NSData *__strong obytes[MAXB];
    BOOL onil[MAXB];
    __weak id mbufs[MAXB];
    uint64_t mbuf_uids[MAXB];
    NSUInteger moffs[MAXB];
    NSData *__strong mbytes[MAXB];
    BOOL mnil[MAXB];
    __weak id tbufs[MAXB];
    uint64_t tbuf_uids[MAXB];
    NSUInteger toffs[MAXB];
    NSData *__strong tbytes[MAXB];
    BOOL tnil[MAXB];
    NSUInteger tgmem[MAXB];
    NSUInteger tgoff[MAXB];
    BOOL tgset[MAXB];
    NSUInteger imageblockWidth;
    NSUInteger imageblockHeight;
    BOOL hasImageblockSize;
    NSUInteger imageblockSampleLength;
    NSUInteger passTileWidth;
    NSUInteger passTileHeight;
    BOOL hasTextures;
    RecTexSubres rtexSubres[5][MAXT]; // 0=vertex, 1=fragment, 2=object, 3=mesh, 4=tile
    BOOL rtexFresh[5][MAXT];
    uint64_t accelUids[5][MAXB];
    BOOL accelUntracked[5][MAXB];
    NSMutableDictionary *rtAccels;    // @"stage:idx" -> captured acceleration structure descriptor
    NSHashTable *used;                // weak pointer-identity set of resources from useResource(s):
    NSMutableDictionary *usedUsage;   // buf_id(r) -> @(combined MTLResourceUsage)
    NSHashTable *usedHeaps;           // weak pointer-identity set of heaps from useHeap(s):
    BOOL heaps;
    NSDictionary *colorAtts[8];       // initial color attachment dicts (for setColorStoreAction:atIndex:)
    NSDictionary *depthAtt;           // initial depth attachment dict (for setDepthStoreAction:)
    NSDictionary *stencilAtt;         // initial stencil attachment dict (for setStencilStoreAction:)
    BOOL hasColorAttMap;
    int8_t colorAttMap[8];            // logical index -> physical index [0..7], or -1 if unmapped
    NSDictionary *passInfo;
    BOOL hasViewport;
    MTLViewport viewport;
    BOOL hasCullMode;
    NSUInteger cullMode;
    BOOL hasWinding;
    NSUInteger frontFacingWinding;
    BOOL firstDrawClean;
    NSUInteger drawCount;
    BOOL mtl4;
    id m4at[5];                       // RecAT* per stage (0=vertex, 1=fragment, 2=object, 3=mesh, 4=tile)
    BOOL m4atTexFresh[5];             // per-stage texture freshness across setRenderPipelineState:
    uint64_t m4atPsoTexGen[5];        // RecAT->texGen captured at last PSO switch
    RecCB *cb;
    __weak id cbObj;
    long eid;
    os_unfair_lock lock;
}
@end

MTLREC_INTERNAL @interface RecAccelEnc : NSObject {
@public
    long cbid;
    long eid;
}
@end

MTLREC_INTERNAL @interface RecICmd : NSObject {
@public
    __weak id owner;
    id pso;
    __weak id bufs[MAXB];      // weak: the recorder must not keep a freed buffer alive
    uint64_t buf_uids[MAXB];   // recorded buffer uid so executeCommandsInBuffer: knows it even after dealloc
    NSUInteger offs[MAXB];
    NSUInteger strides[MAXB];
    BOOL nilset[MAXB];
    NSUInteger tgmem[MAXB];
    BOOL tgset[MAXB];
    int kind;                 // 0 none, 1 threadgroups, 2 threads
    MTLSize grid, tpt;
    BOOL barrier;
    BOOL stageIn;
    NSUInteger index;
}
@end

MTLREC_INTERNAL @interface RecIRenderCmd : NSObject {
@public
    __weak id owner;
    id pso;
    __weak id vbufs[MAXB];
    uint64_t vbuf_uids[MAXB];
    NSUInteger voffs[MAXB];
    NSUInteger vstrides[MAXB];
    BOOL vnil[MAXB];
    __weak id fbufs[MAXB];
    uint64_t fbuf_uids[MAXB];
    NSUInteger foffs[MAXB];
    BOOL fnil[MAXB];
    __weak id obufs[MAXB];
    uint64_t obuf_uids[MAXB];
    NSUInteger ooffs[MAXB];
    BOOL onil[MAXB];
    __weak id mbufs[MAXB];
    uint64_t mbuf_uids[MAXB];
    NSUInteger moffs[MAXB];
    BOOL mnil[MAXB];
    int drawKind;             // -1 opaque/unsupported (patches), 0 none, 1 primitives, 2 indexed, 3 mesh_threadgroups, 4 mesh_threads
    NSUInteger primType;
    NSUInteger vStart, vCount, instCount, baseInstance;
    NSInteger baseVertex;
    NSUInteger indexCount, indexType;
    __weak id<MTLBuffer> indexBuffer;
    uint64_t indexBufferUid;
    NSUInteger indexOffset;
    MTLSize meshGrid, objectTpt, meshTpt;
    BOOL barrier;
    NSUInteger index;
}
@end

MTLREC_INTERNAL @interface RecICB : NSObject {
@public
    NSMutableDictionary *cmds;       // NSNumber(index) -> RecICmd
    NSMutableDictionary *renderCmds; // NSNumber(index) -> RecIRenderCmd
    NSMutableIndexSet *gpuChanged;   // commands a blit reset, copied over or optimized
    NSUInteger commandTypes;
    BOOL inheritPSO, inheritBuffers;
    NSUInteger maxKernelBufferBindCount;
    NSUInteger maxKernelTgmemBindCount;
    BOOL supportRayTracing;
    NSUInteger options;
    uint64_t gpuResourceID;
    BOOL untracked;
    long regGen;
    NSUInteger maxCount;
    uint64_t gen;             // incremented on every CPU/GPU mutation to detect post-encode edits
    BOOL gpuWritten;          // YES once a recorded compute dispatch wrote/targeted this ICB
    BOOL postWriteBlit;       // YES if a partial reset or copy blit hit this ICB after a GPU write
    BOOL hasIcbCopy;          // YES if copyIndirectCommandBuffer targeted this ICB
    NSMutableArray *producerSeqs; // @[@(cbid), @(seq)] of producer dispatches that wrote this ICB
}
@end

MTLREC_INTERNAL @interface RecWeakObj : NSObject { @public __weak id obj; BOOL dead; } @end

MTLREC_INTERNAL @interface RecResIdTag : NSObject { @public uint64_t rid; BOOL isPso; RecWeakObj *box; } @end

MTLREC_INTERNAL @interface RecArgEnc : NSObject { @public __weak id<MTLBuffer> buf; NSUInteger off; NSMutableDictionary *slotOffs; } @end

MTLREC_INTERNAL @interface RecEventSeen : NSObject { @public
    os_unfair_lock lock;
    BOOL init;
    uint64_t val;
} @end

#if defined(__MAC_26_0) && !defined(AIRLEAN_DISABLE_MTL4)
MTLREC_INTERNAL @interface RecAT : NSObject {
@public
    uint64_t addr[MAXB];          // 0: nothing bound
    NSUInteger strides[MAXB];
    NSMutableDictionary *texRids;     // NSNumber(idx) -> NSNumber(uint64_t gpuResourceID)
    NSMutableDictionary *samplerRids; // NSNumber(idx) -> NSNumber(uint64_t gpuResourceID)
    NSMutableDictionary *resRids;     // NSNumber(idx) -> NSNumber(uint64_t gpuResourceID)
    uint64_t texGen;                  // monotonic counter incremented on every texture slot update (under LOCK)
    uint64_t texSlotGen[MAXT];        // per-slot texGen written on texture update (under LOCK)
}
@end

MTLREC_INTERNAL @interface RecQ : NSObject {
@public
    id<MTLSharedEvent> ev;        // the recorder's completion event on this queue
    uint64_t value;               // its last signalled value
    os_unfair_lock lock;          // a commit and its signal, in the same order
}
@end

MTLREC_INTERNAL @interface RecM4Batch : NSObject {
@public
    NSArray *cbs;
}
@end

MTLREC_INTERNAL @interface RecM4Opt : NSObject {
@public
    RecM4Batch *pending;
}
@end

MTLREC_INTERNAL @interface RecMLEnc : NSObject { @public
    os_unfair_lock lock;
    __weak RecCB *cb;
    uint64_t cbid;
    uint64_t encid;
    uint64_t pipeid;
    uint64_t argtable;
    RecAT *at;
    NSString *pipeLabel;
} @end

#endif

// Cross-TU internal globals (defined once in their owning .m file).
// state_guard.m
MTLREC_INTERNAL extern pthread_mutex_t g_lock;
MTLREC_INTERNAL extern pthread_mutex_t g_hook_lock;
MTLREC_INTERNAL extern pthread_mutex_t g_cb_init_lock;
MTLREC_INTERNAL extern pthread_cond_t g_cb_init_cond;
MTLREC_INTERNAL extern pthread_mutex_t g_commit_lock;
MTLREC_INTERNAL extern atomic_int g_rotate_inflight;
MTLREC_INTERNAL extern FILE *g_out;
MTLREC_INTERNAL extern FILE *g_after;
MTLREC_INTERNAL extern FILE *g_meta;
MTLREC_INTERNAL extern FILE *g_events;
MTLREC_INTERNAL extern FILE *g_gpu;
MTLREC_INTERNAL extern FILE *g_blobs;
MTLREC_INTERNAL extern atomic_bool g_recording;
MTLREC_INTERNAL extern atomic_bool g_forked_closed;
MTLREC_INTERNAL extern BOOL g_meta_on;
MTLREC_INTERNAL extern BOOL g_events_on;
MTLREC_INTERNAL extern BOOL g_gpu_on;
MTLREC_INTERNAL extern BOOL g_blobs_on;
MTLREC_INTERNAL extern _Atomic(char *) g_out_path;
MTLREC_INTERNAL extern _Atomic pid_t g_pid;
MTLREC_INTERNAL extern _Atomic unsigned long long g_epoch;
MTLREC_INTERNAL extern _Atomic long g_evn;
MTLREC_INTERNAL extern long g_objid;
MTLREC_INTERNAL extern BOOL g_snapshot;
MTLREC_INTERNAL extern BOOL g_after_on;
MTLREC_INTERNAL extern BOOL g_trace;
MTLREC_INTERNAL extern BOOL g_encoder_status;
MTLREC_INTERNAL extern BOOL g_guard;
MTLREC_INTERNAL extern size_t g_pagesize;
MTLREC_INTERNAL extern unsigned long long g_snap_max;
MTLREC_INTERNAL extern BOOL g_snap_window;
MTLREC_INTERNAL extern unsigned long long g_max_bytes;
MTLREC_INTERNAL extern _Atomic unsigned long long g_out_bytes;
MTLREC_INTERNAL extern _Atomic unsigned long long g_budget_reserved;
MTLREC_INTERNAL extern long g_dedupe_n;
MTLREC_INTERNAL extern NSCountedSet *g_sigs;
MTLREC_INTERNAL extern NSMutableSet *g_keepsigs;
MTLREC_INTERNAL extern NSMutableSet *g_keep_kernels;
MTLREC_INTERNAL extern NSMutableArray<NSString *> *g_keep_patterns;
MTLREC_INTERNAL extern __thread BOOL t_nosnap;
MTLREC_INTERNAL extern __thread BOOL t_waitpend;
MTLREC_INTERNAL extern __thread BOOL t_ignore_self_opaque;
MTLREC_INTERNAL extern NSMutableArray *g_waits;
MTLREC_INTERNAL extern NSString *g_libdir;
MTLREC_INTERNAL extern _Atomic long g_seq;
MTLREC_INTERNAL extern _Atomic long g_cbid;
MTLREC_INTERNAL extern _Atomic unsigned long long g_present_epoch;
MTLREC_INTERNAL extern NSHashTable *g_enq;
MTLREC_INTERNAL extern NSHashTable *g_live_cbs;
MTLREC_INTERNAL extern NSHashTable *g_rsets;
MTLREC_INTERNAL extern long g_enqn;
MTLREC_INTERNAL extern BOOL g_snap_private;
MTLREC_INTERNAL extern NSCountedSet *g_counts;
MTLREC_INTERNAL extern NSMutableSet *g_hooked;
MTLREC_INTERNAL extern NSMutableSet *g_ourImps;
MTLREC_INTERNAL extern NSMutableDictionary *g_classes;
MTLREC_INTERNAL extern NSMutableArray *g_unsupported;
MTLREC_INTERNAL extern __thread int t_depth;
MTLREC_INTERNAL extern int g_gpu_snap;
MTLREC_INTERNAL extern unsigned long long g_gpu_inflight;
MTLREC_INTERNAL extern unsigned long long g_gpu_inflight_max;
MTLREC_INTERNAL extern __thread __unsafe_unretained id t_enc;
MTLREC_INTERNAL extern __thread __unsafe_unretained NSMutableArray *t_copies;
MTLREC_INTERNAL extern __thread BOOL t_ours;
MTLREC_INTERNAL extern __thread __unsafe_unretained id t_ind;
MTLREC_INTERNAL extern __thread NSUInteger t_ind_off;
MTLREC_INTERNAL extern __thread __unsafe_unretained NSString *t_m4;
MTLREC_INTERNAL extern __thread long t_icb_call;
MTLREC_INTERNAL extern __thread __unsafe_unretained NSMutableArray *t_icb_group;
MTLREC_INTERNAL extern __thread BOOL t_icb_pend;
MTLREC_INTERNAL extern __thread NSUInteger t_icb_cmd;
MTLREC_INTERNAL extern __thread long t_seq_out;
MTLREC_INTERNAL extern __thread uint64_t t_ind4;
MTLREC_INTERNAL extern __thread BOOL t_ind4_threads;
MTLREC_INTERNAL extern const void *kProv;
MTLREC_INTERNAL extern const void *kState;
MTLREC_INTERNAL extern const void *kConst;
MTLREC_INTERNAL extern const void *kTexIOSurfaceMeta;
MTLREC_INTERNAL extern iosurf_plane_fn g_iosurf_plane_w;
MTLREC_INTERNAL extern iosurf_plane_fn g_iosurf_plane_h;
MTLREC_INTERNAL extern iosurf_plane_fn g_iosurf_plane_bpr;
MTLREC_INTERNAL extern atomic_bool g_unsupported_any;
MTLREC_INTERNAL extern atomic_long g_active_cbs;
MTLREC_INTERNAL extern const void *kObjId;
MTLREC_INTERNAL extern sigset_t g_fork_guard_mask;
MTLREC_INTERNAL extern BOOL g_fork_guard_locked;
MTLREC_INTERNAL extern Pending *g_pend;
MTLREC_INTERNAL extern size_t g_npend;
MTLREC_INTERNAL extern BOOL g_pend_lost;
MTLREC_INTERNAL extern long g_opaque;
MTLREC_INTERNAL extern pthread_mutex_t g_stage_lock;
// io_blobs.m
MTLREC_INTERNAL extern atomic_bool g_meta_lost;
MTLREC_INTERNAL extern _Atomic long g_gen;
MTLREC_INTERNAL extern BlobIdSet g_blob_set;
MTLREC_INTERNAL extern pthread_mutex_t g_blob_lock;
MTLREC_INTERNAL extern NSMutableDictionary *g_src_blobs;
MTLREC_INTERNAL extern NSString *g_shared_blobs_path;
MTLREC_INTERNAL extern char *g_shared_blobs_cpath;
MTLREC_INTERNAL extern int g_blob_codec;
MTLREC_INTERNAL extern int g_blob_level;
MTLREC_INTERNAL extern off_t g_blob_known_end;
// provenance.m
MTLREC_INTERNAL extern int g_census;
MTLREC_INTERNAL extern _Atomic unsigned long long g_census_n[CENSUS_N];
MTLREC_INTERNAL extern int g_census_used;
MTLREC_INTERNAL extern NSMutableSet *g_census_done;
MTLREC_INTERNAL extern const void *kIOQueueSerial;
MTLREC_INTERNAL extern NSMutableSet *g_libfiles;
MTLREC_INTERNAL extern NSMutableArray *g_liblines;
MTLREC_INTERNAL extern const void *kVft;
MTLREC_INTERNAL extern const void *kVftBind;
// snapshots.m
MTLREC_INTERNAL extern atomic_int g_handlers;
MTLREC_INTERNAL extern const void *kAccelDesc;
MTLREC_INTERNAL extern BufRegEntry *g_bufreg;
MTLREC_INTERNAL extern size_t g_bufreg_n;
MTLREC_INTERNAL extern size_t g_bufreg_cap;
MTLREC_INTERNAL extern size_t g_bufreg_dead;
MTLREC_INTERNAL extern BOOL g_bufreg_dirty;
MTLREC_INTERNAL extern _Atomic uint64_t g_va_lo;
MTLREC_INTERNAL extern _Atomic uint64_t g_va_hi;
MTLREC_INTERNAL extern NSMutableDictionary *g_extents;
MTLREC_INTERNAL extern NSMutableDictionary *g_ranges;
MTLREC_INTERNAL extern _Atomic size_t g_extents_count;
MTLREC_INTERNAL extern _Atomic size_t g_ranges_count;
MTLREC_INTERNAL extern const void *kTag;
MTLREC_INTERNAL extern NSMutableArray *g_copy_psos;
MTLREC_INTERNAL extern const void *kQRsets;
MTLREC_INTERNAL extern const void *kHeapBufs;
MTLREC_INTERNAL extern uint64_t g_rset_gen;
MTLREC_INTERNAL extern const void *kATObj;
// icb_textures.m
MTLREC_INTERNAL extern NSMutableDictionary *g_icbreg;
MTLREC_INTERNAL extern NSMutableDictionary *g_psoreg;

// Cross-TU internal functions (defined in their owning .m file).
// state_guard.m
MTLREC_INTERNAL void iosurf_resolve_plane_fns(void);
MTLREC_INTERNAL void count(const char *sel);
MTLREC_INTERNAL void note_unsupported(NSString *what);
MTLREC_INTERNAL void m4_gsnaps_mark_locked(RecCB *s);
MTLREC_INTERNAL void m4_gsnaps_clear_locked(RecCB *s);
MTLREC_INTERNAL void cb_active(RecCB *s);
MTLREC_INTERNAL void cb_done(RecCB *s);
MTLREC_INTERNAL long obj_uid(id o);
MTLREC_INTERNAL void emit(NSDictionary *ev);
MTLREC_INTERNAL void guard_spin_lock_nosig(sigset_t *oldmask);
MTLREC_INTERNAL void guard_spin_unlock_nosig(const sigset_t *oldmask);
MTLREC_INTERNAL int guard_suppress_push(void);
MTLREC_INTERNAL void guard_suppress_pop(int slot);
MTLREC_INTERNAL void guard_install(void);
MTLREC_INTERNAL void guard_drain_traps(void);
MTLREC_INTERNAL void guard_protect_cb(RecCB *s);
MTLREC_INTERNAL void guard_set_cb_status(long cbid, int status);
MTLREC_INTERNAL void guard_unprotect_cb(long cbid, int status);
MTLREC_INTERNAL void guard_invalidate_uid(uint64_t uid);
MTLREC_INTERNAL void guard_unprotect_all(void);
MTLREC_INTERNAL void guard_reset_child(void);
MTLREC_INTERNAL BOOL cpu_visible(id<MTLBuffer> b);
MTLREC_INTERNAL void mem_ranges(id<MTLBuffer> b, uint64_t r[4]);
MTLREC_INTERNAL BOOL overlaps(const uint64_t a[2], const uint64_t b[2]);
MTLREC_INTERNAL void touch_mem(RecCB *cb, uint64_t key, const uint64_t r[4]);
MTLREC_INTERNAL RecWait *make_wait(id ev, uint64_t val, RecCB *cb);
MTLREC_INTERNAL void touch(RecCB *cb, id buf);
MTLREC_INTERNAL void touch_read(RecCB *cb, id buf);
MTLREC_INTERNAL void release_touched(RecCB *s);
MTLREC_INTERNAL BOOL waits_pending(void);
MTLREC_INTERNAL BOOL enqueued_ahead(RecCB *cb);
MTLREC_INTERNAL BOOL is_dirty(id buf);
MTLREC_INTERNAL id<MTLBuffer> stage_acquire(id<MTLDevice> dev, NSUInteger n);
MTLREC_INTERNAL void stage_release(id<MTLBuffer> buf);
MTLREC_INTERNAL NSData *private_snapshot(id<MTLBuffer> b, NSUInteger off, NSUInteger len);
// io_blobs.m
MTLREC_INTERNAL int flock_retry(int fd, int op);
MTLREC_INTERNAL int truncate_torn_line(int fd, off_t *io_end, BOOL is_meta, BOOL strict);
MTLREC_INTERNAL BOOL write_line(FILE **fp, NSDictionary *obj);
MTLREC_INTERNAL void blobset_clear(BlobIdSet *s);
MTLREC_INTERNAL void preload_blob_ids(FILE *fp);
MTLREC_INTERNAL NSString *hex(const uint8_t *p, size_t n);
MTLREC_INTERNAL NSString *store_blob_aligned(const void *p, size_t n, size_t buf_start);
MTLREC_INTERNAL NSString *store_blob(const void *p, size_t n);
MTLREC_INTERNAL NSString *store_blob_locked(const void *p, size_t n);
MTLREC_INTERNAL void put_text(NSMutableDictionary *d, NSString *key, NSString *src);
MTLREC_INTERNAL void put_source(NSMutableDictionary *d, NSString *src);
MTLREC_INTERNAL const DTInfo *dtinfo(NSUInteger dt);
MTLREC_INTERNAL size_t dt_size(const DTInfo *t);
MTLREC_INTERNAL id float_value(float v);
MTLREC_INTERNAL NSDictionary *const_entry(const void *value, NSUInteger dt, NSString *name);
// provenance.m
MTLREC_INTERNAL IMP prep_hook(Class c, SEL s);
MTLREC_INTERNAL void install_hook(Class c, SEL s, id block);
MTLREC_INTERNAL BOOL claim(NSString *cat, Class c);
MTLREC_INTERNAL NSDictionary *census_dict(void);
MTLREC_INTERNAL NSDictionary *compile_options_dict(MTLCompileOptions *o);
MTLREC_INTERNAL void set_prov(id obj, NSDictionary *prov);
MTLREC_INTERNAL NSDictionary *get_prov(id obj);
MTLREC_INTERNAL NSString *save_lib_data(NSData *data);
MTLREC_INTERNAL void manifest_library(NSString *path);
MTLREC_INTERNAL void lib_created(id lib, NSDictionary *prov, NSString *img);
MTLREC_INTERNAL NSDictionary *resolve_function_constants(id fn, id lib, NSString *name, NSDictionary *constsByKey);
MTLREC_INTERNAL void fn_created(id fn, id lib, NSString *name, NSDictionary *constsByKey);
MTLREC_INTERNAL BOOL kernel_is_kept(NSString *k);
MTLREC_INTERNAL NSString *json_sha256(id obj);
MTLREC_INTERNAL NSString *code_key(NSDictionary *p);
MTLREC_INTERNAL NSString *system_caller(void *ra);
MTLREC_INTERNAL NSString *loader_image(void *ra);
MTLREC_INTERNAL NSError *err_from_out(void *err);
MTLREC_INTERNAL void record_build_failure(NSString *kind, NSString *api, NSString *name, NSString *lib_path, NSString *img, NSError *err);
MTLREC_INTERNAL void pso_failed(NSString *api, id fn, NSString *img, NSError *err);
MTLREC_INTERNAL void fn_failed(NSString *api, id lib, NSString *name, NSError *err);
MTLREC_INTERNAL NSDictionary *pso_pipeline_stats(id pso);
MTLREC_INTERNAL void pso_created(id pso, id fn, NSString *img);
MTLREC_INTERNAL void ensure_linked_blob(id pso, NSDictionary *prov, NSMutableDictionary *d);
MTLREC_INTERNAL NSDictionary *dag_prov(id dag, NSArray *fns);
MTLREC_INTERNAL NSDictionary *stitched_prov(MTLStitchedLibraryDescriptor *desc);
MTLREC_INTERNAL void pso_desc_created(id pso, MTLComputePipelineDescriptor *desc, NSString *img);
MTLREC_INTERNAL void register_rid_kind(id obj, int kind);
MTLREC_INTERNAL void register_resource_obj(id obj);
MTLREC_INTERNAL id lookup_rid_kind(uint64_t rid, int kind);
MTLREC_INTERNAL void render_pso_created(id pso, MTLRenderPipelineDescriptor *desc, NSString *img);
MTLREC_INTERNAL void mesh_pso_created(id pso, id descObj, NSString *img);
MTLREC_INTERNAL void tile_pso_created(id pso, id descObj, NSString *img);
MTLREC_INTERNAL NSDictionary *vertex_descriptor_dict(MTLVertexDescriptor *vd);
MTLREC_INTERNAL void vft_unbind(RecEnc *e, NSUInteger idx);
MTLREC_INTERNAL void vft_bind(RecEnc *e, id table, NSUInteger idx);
MTLREC_INTERNAL void put_function_tables(NSMutableDictionary *d, RecEnc *e, long seq);
MTLREC_INTERNAL void hook_pso_class(Class c);
MTLREC_INTERNAL void dylib_created(id dyl, NSDictionary *lp, NSString *path);
MTLREC_INTERNAL NSDictionary *offload_compile_options(NSDictionary *co, int depth);
MTLREC_INTERNAL NSArray *offload_dylib_list(NSArray *ls, int depth);
MTLREC_INTERNAL void hook_device_dylib(Class c);
// snapshots.m
MTLREC_INTERNAL NSDictionary *error_info(NSError *err);
MTLREC_INTERNAL void write_after_snaps(RecCB *st, MTLCommandBufferStatus status);
MTLREC_INTERNAL RecCB *new_cb_state(id cb);
MTLREC_INTERNAL void cb_mark_ready(RecCB *s);
MTLREC_INTERNAL void emit_host_wait_once(RecCB *s, NSInteger st, NSDictionary *errInfo, NSString *via);
MTLREC_INTERNAL RecCB *cb_state_q(id cb, id qobj, long qid, int unretained);
MTLREC_INTERNAL RecCB *cb_state(id cb);
MTLREC_INTERNAL void host_saw_via(id cb, NSString *via);
MTLREC_INTERNAL void host_saw(id cb);
MTLREC_INTERNAL void emit_wait_enter(id cb, NSString *kind);
MTLREC_INTERNAL RecEnc *enc_state(id enc);
MTLREC_INTERNAL RecEnc *new_enc_state(id enc, RecCB *cb, BOOL concurrent);
MTLREC_INTERNAL void encoder_created(id enc, id cb, BOOL compute, NSInteger dispatchType);
MTLREC_INTERNAL RecEnc *enc_busy_in(id enc, const char *sel);
MTLREC_INTERNAL void enc_event(id enc, NSString *ev, NSDictionary *extra);
MTLREC_INTERNAL void set_buf(id enc, id buf, NSUInteger off, NSUInteger stride, NSUInteger idx);
MTLREC_INTERNAL void set_bytes(id enc, const void *p, NSUInteger len, NSUInteger stride, NSUInteger idx);
MTLREC_INTERNAL void record_accel_build(id accel, id desc);
MTLREC_INTERNAL void accel_encoder_created(id enc, id cb);
MTLREC_INTERNAL void hook_accel_encoder_class(Class c);
MTLREC_INTERNAL BOOL is_res_untracked(id res);
MTLREC_INTERNAL void emit_accel_op_ex(long cbid, long eid, NSString *op, id dst, id src, id desc, id scratch, NSUInteger off, NSUInteger explicitScratchLen);
MTLREC_INTERNAL void rt_bind_accel(id enc, id obj, NSUInteger idx);
MTLREC_INTERNAL void rt_bind(id enc, id obj, NSUInteger idx);
MTLREC_INTERNAL NSArray *size3(MTLSize s);
MTLREC_INTERNAL long bufreg_live_meta_locked(unsigned long long buf, uint64_t *outAddr, NSUInteger *outLen);
MTLREC_INTERNAL BOOL extent_matches_buf_locked(id<MTLBuffer> b, NSArray *entry, NSUInteger uidIdx);
MTLREC_INTERNAL BOOL guard_buf_info(id buf, uint64_t *outUid);
MTLREC_INTERNAL void register_buffer_ex(id<MTLBuffer> b, BOOL nocopy);
MTLREC_INTERNAL void register_buffer(id<MTLBuffer> b);
MTLREC_INTERNAL uint64_t buf_pend_key_existing(id buf);
MTLREC_INTERNAL uint64_t buf_pend_key(id buf);
MTLREC_INTERNAL BOOL mtl4_cb_completed(RecCB *s);
MTLREC_INTERNAL void mtl4_unprotect_completed(void);
MTLREC_INTERNAL void buffer_released(long uid, const void *ptr, NSString *how);
MTLREC_INTERNAL NSArray *bref(id b);
MTLREC_INTERNAL size_t lookup_gpu_addresses(uint64_t v, NSMutableArray *outBufs, uint64_t *outBases, long *outUids, size_t maxOut);
MTLREC_INTERNAL id<MTLBuffer> lookup_gpu_address(uint64_t v, uint64_t *base);
MTLREC_INTERNAL NSString *buf_id(id b);
MTLREC_INTERNAL uint64_t snap_hash(const uint8_t *p, size_t n);
MTLREC_INTERNAL id<MTLComputePipelineState> copy_pipeline_named(id<MTLDevice> dev, NSString *name);
MTLREC_INTERNAL unsigned long long inflight_cap(id<MTLDevice> dev);
MTLREC_INTERNAL BOOL plan_gpu_snapshot(id<MTLBuffer> b, NSUInteger start, NSUInteger n);
MTLREC_INTERNAL BOOL encode_gpu_snapshots(id<MTLComputeCommandEncoder> enc, RecEnc *e, id seq, NSDictionary *extra);
MTLREC_INTERNAL void drop_gpu_snaps(NSArray *gs);
MTLREC_INTERNAL void write_gpu_snaps(RecCB *s, MTLCommandBufferStatus status);
MTLREC_INTERNAL NSMutableDictionary *binding_dict(id<MTLBuffer> b, NSInteger index, NSUInteger off, NSData **raw, RecCB *cb, long seq);
MTLREC_INTERNAL RecRSet *rset_state(id rs);
MTLREC_INTERNAL void global_residency_late(void);
MTLREC_INTERNAL void queue_add_rset(id q, id rs);
MTLREC_INTERNAL void queue_remove_rset(id q, id rs);
MTLREC_INTERNAL void cb_use_rset(id cb, id rs);
MTLREC_INTERNAL NSString *residency(RecEnc *e, id<MTLBuffer> r);
MTLREC_INTERNAL void residency_late(RecEnc *e);
MTLREC_INTERNAL void record_dispatch(id enc, NSString *kind, MTLSize grid, MTLSize tpt, NSString *note);
MTLREC_INTERNAL void record_dispatch_state(RecEnc *e, NSString *kind, MTLSize grid, MTLSize tpt, NSString *note);
// device_queue.m
MTLREC_INTERNAL void record_dispatch_state_post_touch(RecCB *cb, RecEnc *e, NSArray *bound, long seq);
MTLREC_INTERNAL void hook_device_class(Class c);
MTLREC_INTERNAL NSDictionary *fcv_snapshot(id cv);
MTLREC_INTERNAL void hook_library_class(Class c);
MTLREC_INTERNAL void hook_fcv_class(Class c);
MTLREC_INTERNAL void hook_buffer_class(Class c);
MTLREC_INTERNAL void hook_texture_class(Class c);
MTLREC_INTERNAL void hook_heap_class(Class c);
MTLREC_INTERNAL void hook_residency_set_class(Class c);
MTLREC_INTERNAL void hook_queue_class(Class c);
MTLREC_INTERNAL void recheck_snapshots(RecCB *s);
// render_io.m
MTLREC_INTERNAL RecRenderEnc *render_enc_state(id enc);
MTLREC_INTERNAL void render_enc_set_state(id enc, RecRenderEnc *e);
MTLREC_INTERNAL RecTexSubres resolve_tex_subres(id<MTLTexture> tex);
MTLREC_INTERNAL NSDictionary *render_pass_att_dict(MTLRenderPassAttachmentDescriptor *att, NSString *slot);
MTLREC_INTERNAL NSDictionary *render_pass_info(id desc);
MTLREC_INTERNAL void render_set_color_store_action(id enc, NSUInteger storeAction, NSUInteger idx);
MTLREC_INTERNAL void render_set_depth_store_action(id enc, NSUInteger storeAction);
MTLREC_INTERNAL void render_set_stencil_store_action(id enc, NSUInteger storeAction);
MTLREC_INTERNAL void render_set_color_attachment_map(id enc, id mapping);
MTLREC_INTERNAL void record_render_draw(id enc, NSString *drawKind, NSUInteger primType,
                                        NSUInteger vStart, NSUInteger vCount, NSUInteger instCount,
                                        NSInteger baseVertex, NSUInteger baseInstance,
                                        NSUInteger indexCount, NSUInteger indexType,
                                        id<MTLBuffer> indexBuffer, NSUInteger indexOffset,
                                        MTLSize meshGrid, MTLSize objectTpt, MTLSize meshTpt);
MTLREC_INTERNAL void record_render_draw_ex(id enc, NSString *drawKind, NSUInteger primType,
                                           NSUInteger vStart, NSUInteger vCount, NSUInteger instCount,
                                           NSInteger baseVertex, NSUInteger baseInstance,
                                           NSUInteger indexCount, NSUInteger indexType,
                                           id<MTLBuffer> indexBuffer, NSUInteger indexOffset,
                                           NSUInteger indexLength,
                                           MTLSize meshGrid, MTLSize objectTpt, MTLSize meshTpt,
                                           NSString *originNote);
MTLREC_INTERNAL void record_tile_dispatch(id enc, MTLSize sz);
MTLREC_INTERNAL void record_tile_dispatch_ex(id enc, MTLSize sz, NSString *originNote);
MTLREC_INTERNAL void render_bump_draw(id self);
MTLREC_INTERNAL void render_bump_draw_stages(id self, uint32_t stageMask);
MTLREC_INTERNAL void render_bump_opaque_draw(id self);
MTLREC_INTERNAL void render_execute_icb(id enc, id icb, NSRange rg, NSString *how);
MTLREC_INTERNAL void render_execute_icb_indirect(id enc, id icb, id<MTLBuffer> ib, NSUInteger off);
MTLREC_INTERNAL void opaque_encoder(id cb, NSString *kind);
MTLREC_INTERNAL void hook_cb_class(Class c);
MTLREC_INTERNAL void hook_ioqueue_class(Class c);
// icb_textures.m
MTLREC_INTERNAL void register_pso_rid(id pso);
MTLREC_INTERNAL void pso_capture_res_slots(id pso, id fn, MTLComputePipelineDescriptor *desc, MTLComputePipelineReflection *refl);
MTLREC_INTERNAL void render_pso_capture_res_slots(id pso, id reflObj);
MTLREC_INTERNAL void render_pso_capture_res_slots_desc(id pso, id descObj, int psoKind, id reflObj);
MTLREC_INTERNAL void hook_fn_class(Class c);
MTLREC_INTERNAL void hook_argenc_class(Class c);
MTLREC_INTERNAL void collect_icb_pso_fixups(RecEnc *e, RecCB *cb, long seq, NSArray *bound, NSDictionary *boundRaw, NSDictionary *resRaw, NSMutableDictionary *d, BOOL *anyIcbOut);
MTLREC_INTERNAL void collect_render_bindless_fixups(id pso, NSString *primaryStage, NSArray *stageBounds, NSDictionary *stageRaw, NSDictionary *resRaw, NSArray *resBufs, NSMutableDictionary *d);
MTLREC_INTERNAL RecICB *icb_state(id icb);
MTLREC_INTERNAL void icb_created(id icb, MTLIndirectCommandBufferDescriptor *desc, NSUInteger n, NSUInteger opt);
MTLREC_INTERNAL void emit_icb_exec_read(id enc, id icb, NSUInteger loc, NSUInteger len);
MTLREC_INTERNAL NSDictionary *icb_desc_dict(RecICB *s);
MTLREC_INTERNAL void put_ift_tables(NSMutableDictionary *d, RecEnc *e, RecCB *cb, long seq, NSMutableArray *bound);
MTLREC_INTERNAL void emit_indirect_read(id enc, NSString *op, id<MTLBuffer> ib, NSUInteger off, NSUInteger sz);
MTLREC_INTERNAL uint64_t icb_current_gen(id icb);
MTLREC_INTERNAL void hook_icb_class(Class c);
MTLREC_INTERNAL void hook_icmd_class(Class c);
MTLREC_INTERNAL NSArray *execute_icb(id enc, id icb, NSRange rg, NSString *how);
MTLREC_INTERNAL void execute_icb_pending(id enc, id icb, id<MTLBuffer> ib, NSUInteger off);
MTLREC_INTERNAL id<MTLTexture> texture_buffer_owner(id<MTLTexture> t);
MTLREC_INTERNAL id texture_buffer(id<MTLTexture> t);
MTLREC_INTERNAL id<MTLTexture> root_tex(id<MTLTexture> t);
MTLREC_INTERNAL NSArray *tex_ref(id t);
MTLREC_INTERNAL NSDictionary *texture_dict(id<MTLTexture> t, NSUInteger idx);
MTLREC_INTERNAL BOOL put_textures(NSMutableDictionary *d, RecEnc *e);
MTLREC_INTERNAL id<MTLBuffer> res_backing_buf(id obj, NSUInteger *outOff);
MTLREC_INTERNAL void register_tensor_buffers(id tensor);
MTLREC_INTERNAL void blit_copy_tensor_planes(id enc, id src, NSInteger sp, id dst, NSInteger dp);
MTLREC_INTERNAL void blit_copy_res(id enc, id src, NSUInteger so, id dst, NSUInteger dof, NSUInteger sz);
MTLREC_INTERNAL void hook_texture_blits(Class c);
MTLREC_INTERNAL void hook_icb_blits(Class c);
MTLREC_INTERNAL void hook_compute_encoder_class(Class c);
MTLREC_INTERNAL void hook_blit_encoder_class(Class c);
MTLREC_INTERNAL void hook_pso_ift_class(Class c);
// metal4.m
MTLREC_INTERNAL void mtl4_blit_op(RecEnc *e);
MTLREC_INTERNAL BOOL mtl4_copy(id enc, RecEnc *e, uint64_t addr, NSUInteger words, id seq, NSDictionary *extra);
MTLREC_INTERNAL void encode_mtl4_gpu_snapshots(id enc, RecEnc *e, id seq, NSDictionary *extra);
MTLREC_INTERNAL void hook_device_mtl4(Class c);
MTLREC_INTERNAL void hook_event_class(Class c);
// lifecycle.m
MTLREC_INTERNAL void lazy_reopen_file_locked(FILE **fp);
MTLREC_INTERNAL void lazy_reopen_blobs_locked(void);
MTLREC_INTERNAL void range_extent(id<MTLBuffer> b, NSUInteger off, NSUInteger alloc, NSMutableDictionary *bb);

#if defined(__MAC_26_0) && !defined(AIRLEAN_DISABLE_MTL4)
#endif

// Shared inline helpers and hook/guard macros.
static inline RecWeakBox *wbox(id o) { RecWeakBox *b = [RecWeakBox new]; b->obj = o; return b; }

static inline void hook_lock_cleanup(int *locked) {
    if (*locked) pthread_mutex_unlock(&g_hook_lock);
}
#define CLAIM_GUARD(cat, cls) \
    int _hk_locked __attribute__((cleanup(hook_lock_cleanup))) = 1; \
    pthread_mutex_lock(&g_hook_lock); \
    if (!(cls) || !claim((cat), (cls))) return

#define HOOK(CLS, SELSTR, ...) do { \
    SEL _s = sel_registerName(SELSTR); IMP _o = prep_hook(CLS, _s); \
    if (_o) { const char *_n = SELSTR; (void)_n; install_hook(CLS, _s, __VA_ARGS__); } } while (0)

typedef struct { int active; } DepthGuard;
static inline void depth_guard_cleanup(DepthGuard *g) { if (g->active) { g->active = 0; t_depth--; } }
typedef struct { os_unfair_lock_t lock; } EncBusyGuard;
static inline void enc_busy_cleanup(EncBusyGuard *g) { if (g->lock) { os_unfair_lock_unlock(g->lock); g->lock = NULL; } }
typedef struct { int saved, active; } AsProgramGuard;
static inline void as_program_cleanup(AsProgramGuard *g) { if (g->active) { g->active = 0; t_depth = g->saved; } }

#define ENTER(name) count(name); t_depth++; DepthGuard _dg __attribute__((cleanup(depth_guard_cleanup))) = {1}; BOOL outer = (t_depth == 1); (void)outer
#define LEAVE do { if (_dg.active) { _dg.active = 0; t_depth--; } } while (0)
#define AS_PROGRAM(call) do { AsProgramGuard _apg __attribute__((cleanup(as_program_cleanup))) = {t_depth, 1}; t_depth = 0; call; _apg.active = 0; t_depth = _apg.saved; } while (0)
#define ENC_ENTER(name) ENTER(name); RecEnc *_busy = outer ? enc_busy_in(self, name) : nil; EncBusyGuard _bg __attribute__((cleanup(enc_busy_cleanup))) = {_busy ? &_busy->busy_lock : NULL}; (void)_busy
#define ENC_LEAVE do { if (_bg.lock) { os_unfair_lock_unlock(_bg.lock); _bg.lock = NULL; } LEAVE; } while (0)
#define CALLER NSString *_img = outer ? system_caller(__builtin_return_address(0)) : nil

#endif // AIRLEAN_INTERPOSE_INTERNAL_H
