// io_blobs.m — JSONL output, content-addressed blob store, and data types
#import "internal.h"

// --------------------------------------------------------------------------- output
// Nothing here may throw into the host program or leave a partial line. A line that cannot be
// serialised or written is dropped and a meta "note" line names it (seq of a dispatch or an
// after-snapshot, n of an event); the analysis then reports the run as not trustworthy.

// Append bytes to `f` while the caller holds flock(fileno(f), LOCK_EX). When `line` is YES and a
// crashed prior writer left a torn non-newline-terminated line at EOF, truncate back to the last
// complete '\n' so this line is never fused onto it. A failed write is cut off again so the file
// stays well-formed. Returns 0 or the errno of the failure.
MTLREC_INTERNAL atomic_bool g_meta_lost;

MTLREC_INTERNAL int flock_retry(int fd, int op) { int r; do { r = flock(fd, op); } while (r < 0 && errno == EINTR); return r; }

static ssize_t pread_full(int fd, void *buf, size_t n, off_t off) {
    size_t done = 0;
    while (done < n) {
        ssize_t r = pread(fd, (uint8_t *)buf + done, n - done, off + (off_t)done);
        if (r < 0) { if (errno == EINTR) continue; return -1; }
        if (r == 0) break;
        done += (size_t)r;
    }
    return (ssize_t)done;
}

MTLREC_INTERNAL int truncate_torn_line(int fd, off_t *io_end, BOOL is_meta, BOOL strict) {
    off_t end = *io_end;
    if (end <= 0) return 0;
    char last = '\0';
    ssize_t lr = pread_full(fd, &last, 1, end - 1);
    if (lr < 0) return strict ? (errno ? errno : EIO) : 0;
    if (lr != 1 || last == '\n') return 0;
    off_t cut = 0, pos = end;
    char buf[4096];
    while (pos > 0) {
        size_t chunk = (size_t)(pos > (off_t)sizeof(buf) ? (off_t)sizeof(buf) : pos);
        pos -= (off_t)chunk;
        ssize_t r = pread_full(fd, buf, chunk, pos);
        if (r != (ssize_t)chunk) return strict ? (errno ? errno : EIO) : 0;
        for (ssize_t i = r - 1; i >= 0; i--)
            if (buf[i] == '\n') { cut = pos + i + 1; pos = 0; break; }
    }
    if (ftruncate(fd, cut) != 0) {
        if (strict) return errno ? errno : EIO;
        *io_end = lseek(fd, 0, SEEK_END);
        return 0;
    }
    *io_end = lseek(fd, 0, SEEK_END);
    if (is_meta) atomic_store(&g_meta_lost, true);
    return 0;
}

static int append_locked(FILE *f, const void *p, size_t n, BOOL line) {
    int fd = fileno(f);
    off_t end = lseek(fd, 0, SEEK_END);
    if (line) { int terr = truncate_torn_line(fd, &end, f == g_meta, YES); if (terr) return terr; }
    int err = 0;
    if (fwrite(p, 1, n, f) != n || (line && fputc('\n', f) == EOF) || fflush(f) != 0) {
        err = errno ? errno : EIO;
        fpurge(f);              // drop what stdio still buffers, or the next fflush writes it
        clearerr(f);
        if (end >= 0) (void)ftruncate(fd, end);
    }
    return err;
}

// Append one line (or one blob record: no newline) under the file lock (other processes of the
// recording append to the same file).
static int append(FILE *f, const void *p, size_t n, BOOL line) {
    int fd = fileno(f);
    if (flock_retry(fd, LOCK_EX) != 0) return errno ? errno : EIO;
    int err = append_locked(f, p, n, line);
    (void)flock_retry(fd, LOCK_UN);
    return err;
}

MTLREC_INTERNAL _Atomic long g_gen;
// A meta line could not be written (or a torn prior meta tail was truncated in append_locked):
// no note can say so in the meta file now. The exit line writes it first, and is left out when
// that fails too (write_meta), so the image reads as cut.
static void lost_line(FILE **fp, NSDictionary *obj, const char *why) {
    static atomic_bool warned;
    const char *file = fp == &g_out ? "dispatches" : fp == &g_after ? "after" : fp == &g_events ? "events" :
                       fp == &g_gpu ? "gpu" : "meta";
    if (!atomic_exchange(&warned, true))
        fprintf(stderr, "[mtlrec] could not write a line of the %s file (%s); the recording is incomplete\n",
                file, why);
    if (fp == &g_meta) { atomic_store(&g_meta_lost, true); return; }
    NSMutableDictionary *m = [NSMutableDictionary dictionaryWithDictionary:
        @{@"phase": @"note", @"what": @"write-failed", @"file": @(file)}];
    for (NSString *k in @[@"seq", @"n"])
        if ([obj[k] isKindOfClass:[NSNumber class]]) m[k] = obj[k];
    write_line(&g_meta, m);
}

static void lost_blob(const char *why, size_t bytes) {
    static atomic_bool warned;
    const char *msg = why ?: "I/O error";
    if (!atomic_exchange(&warned, true))
        fprintf(stderr, "[mtlrec] could not write a record of the blobs file (%s); the recording is incomplete\n",
                msg);
    write_line(&g_meta, @{@"phase": @"note", @"what": @"write-failed", @"file": @"blobs",
                          @"bytes": @(bytes), @"error": @(msg)});
}


// Every line names its process image: "pid" and "epoch". NO when it was lost (lost_line).
// Takes the global FILE** slot so concurrent mtlrec_rotate never causes a closed FILE* UAF
// or writes a stale epoch into the rotated file.
MTLREC_INTERNAL BOOL write_line(FILE **fp, NSDictionary *obj) {
    for (;;) {
        LOCK;
        if (!*fp && atomic_load_explicit(&g_forked_closed, memory_order_acquire)) lazy_reopen_file_locked(fp);
        FILE *f = *fp;
        pid_t pid = atomic_load_explicit(&g_pid, memory_order_relaxed);
        unsigned long long epoch = atomic_load_explicit(&g_epoch, memory_order_relaxed);
        long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
        UNLOCK;
        if (!f) return NO;
        NSData *d = nil;
        NSString *why = nil;
        @try {
            NSMutableDictionary *m = [obj mutableCopy];
            m[@"pid"] = @(pid);
            m[@"epoch"] = @(epoch);
            NSError *err = nil;
            d = [NSJSONSerialization dataWithJSONObject:m options:NSJSONWritingWithoutEscapingSlashes error:&err];
            if (!d) why = err.description;
        } @catch (NSException *e) {
            why = e.reason;
        }
        if (!d) { lost_line(fp, obj, why.UTF8String ?: "JSON error"); return NO; }
        LOCK;
        if (atomic_load_explicit(&g_gen, memory_order_acquire) != gen) {
            UNLOCK;
            continue;
        }
        if (!*fp && atomic_load_explicit(&g_forked_closed, memory_order_acquire)) lazy_reopen_file_locked(fp);
        f = *fp;
        if (!f) { UNLOCK; return NO; }
        int err = append(f, d.bytes, d.length, YES);
        if (!err && fp == &g_out) g_out_bytes += d.length + 1;
        if (err && fp == &g_meta) atomic_store(&g_meta_lost, true);
        UNLOCK;
        if (err) lost_line(fp, obj, strerror(err));
        return !err;
    }
}

// --------------------------------------------------------------------------- blob store
// Snapshots and long sources go to $MTLREC_OUT.blobs (format 2), content-addressed: a record
// per distinct piece of content, appended once per process image. Bytes over BLOB_CHUNK (64 KiB)
// are aligned to 64 KiB buffer boundaries (format 2.5, aligned-chunks) so successive snapshots
// and offset windows share every unchanged interior chunk, and stored as a manifest record
// listing the chunks' ids. A record: id (16 bytes: the start of SHA-256 over the kind
// byte and the content), content length and stored length (uint32 LE), kind (0 bytes,
// 1 manifest), codec (0 none, 1 zlib, 2 4-byte shuffle + zlib, 3 LZ4 raw), 2 zero bytes; then
// the stored content. A line names a record by its id in hex. The budget (MTLREC_MAX_BYTES)
// counts the stored bytes.

MTLREC_INTERNAL BlobIdSet g_blob_set;
MTLREC_INTERNAL pthread_mutex_t g_blob_lock;
MTLREC_INTERNAL NSMutableDictionary *g_src_blobs;
MTLREC_INTERNAL NSString *g_shared_blobs_path;
MTLREC_INTERNAL char *g_shared_blobs_cpath;
MTLREC_INTERNAL int g_blob_codec;
MTLREC_INTERNAL int g_blob_level = 1;
MTLREC_INTERNAL off_t g_blob_known_end = -1;

// Under g_blob_lock and LOCK_EX on `fd`: if another process wrote to `fd` (or we have not
// validated its tail yet), advance across complete 28-byte-header records and truncate any
// torn trailing record left by a crashed writer before appending new records.
static int repair_blob_tail_locked(int fd) {
    off_t sz = lseek(fd, 0, SEEK_END);
    if (sz < 0) return errno ? errno : EIO;
    if (sz == g_blob_known_end) return 0;
    off_t pos = (g_blob_known_end >= 0 && g_blob_known_end < sz) ? g_blob_known_end : 0;
    uint8_t hd[28];
    while (pos + 28 <= sz) {
        ssize_t r = pread_full(fd, hd, 28, pos);
        if (r < 0) { g_blob_known_end = -1; return errno ? errno : EIO; }
        if (r != 28) break;
        uint32_t sn = 0;
        memcpy(&sn, hd + 20, 4);
        uint8_t kind = hd[24], codec = hd[25];
        if (kind > 1 || codec > 5 || (off_t)sn > sz - pos - 28) break;
        pos += 28 + (off_t)sn;
    }
    if (pos < sz) {
        if (ftruncate(fd, pos) != 0) { g_blob_known_end = -1; return errno ? errno : EIO; }
        sz = pos;
    }
    (void)lseek(fd, sz, SEEK_SET);
    g_blob_known_end = sz;
    return 0;
}

static BOOL blobset_grow(BlobIdSet *s, size_t new_cap) {
    uint8_t *nk = calloc(new_cap, BLOB_ID);
    uint8_t *nu = calloc(new_cap, 1);
    if (!nk || !nu) { free(nk); free(nu); return NO; }
    size_t mask = new_cap - 1;
    for (size_t i = 0; i < s->cap; i++) {
        if (!s->used[i]) continue;
        const uint8_t *k = s->keys + i * BLOB_ID;
        uint64_t h = 0;
        memcpy(&h, k, 8);
        size_t pos = (size_t)h & mask;
        while (nu[pos]) pos = (pos + 1) & mask;
        memcpy(nk + pos * BLOB_ID, k, BLOB_ID);
        nu[pos] = 1;
    }
    free(s->keys);
    free(s->used);
    s->keys = nk;
    s->used = nu;
    s->cap = new_cap;
    return YES;
}

static BOOL blobset_has(const BlobIdSet *s, const uint8_t id[BLOB_ID]) {
    if (!s->cap) return NO;
    uint64_t h = 0;
    memcpy(&h, id, 8);
    size_t mask = s->cap - 1;
    size_t pos = (size_t)h & mask;
    while (s->used[pos]) {
        if (memcmp(s->keys + pos * BLOB_ID, id, BLOB_ID) == 0) return YES;
        pos = (pos + 1) & mask;
    }
    return NO;
}

static void blobset_add(BlobIdSet *s, const uint8_t id[BLOB_ID]) {
    if (!s->cap) {
        if (!blobset_grow(s, 1024)) return;
    } else if ((s->len + 1) * 10 >= s->cap * 7) {
        if (!blobset_grow(s, s->cap * 2)) return;
    }
    uint64_t h = 0;
    memcpy(&h, id, 8);
    size_t mask = s->cap - 1;
    size_t pos = (size_t)h & mask;
    while (s->used[pos]) {
        if (memcmp(s->keys + pos * BLOB_ID, id, BLOB_ID) == 0) return;
        pos = (pos + 1) & mask;
    }
    memcpy(s->keys + pos * BLOB_ID, id, BLOB_ID);
    s->used[pos] = 1;
    s->len++;
}

MTLREC_INTERNAL void blobset_clear(BlobIdSet *s) {
    if (s->used && s->cap) memset(s->used, 0, s->cap);
    s->len = 0;
}

static void blob_id(uint8_t kind, const uint8_t *p, size_t n, uint8_t id[BLOB_ID]) {
    CC_SHA256_CTX c;
    uint8_t md[CC_SHA256_DIGEST_LENGTH];
    CC_SHA256_Init(&c);
    CC_SHA256_Update(&c, &kind, 1);
    CC_SHA256_Update(&c, p, (CC_LONG)n);
    CC_SHA256_Final(md, &c);
    memcpy(id, md, BLOB_ID);
}

static void shuffle4(uint8_t *dst, const uint8_t *src, size_t n) {
    size_t q = n / 4, rem = n % 4;
    for (size_t i = 0; i < q; i++) {
        dst[i] = src[4 * i];
        dst[q + i] = src[4 * i + 1];
        dst[2 * q + i] = src[4 * i + 2];
        dst[3 * q + i] = src[4 * i + 3];
    }
    if (rem) memcpy(dst + 4 * q, src + 4 * q, rem);
}

static void shuffle2(uint8_t *dst, const uint8_t *src, size_t n) {
    size_t h = n / 2, rem = n & 1;
    for (size_t i = 0; i < h; i++) {
        dst[i] = src[2 * i];
        dst[h + i] = src[2 * i + 1];
    }
    if (rem) dst[2 * h] = src[2 * h];
}

static BOOL is_uniform_bytes(const uint8_t *p, size_t n) {
    if (n <= 1) return YES;
    uint8_t b = p[0];
    uint64_t pat = (uint64_t)b * 0x0101010101010101ULL;
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        uint64_t v = 0;
        memcpy(&v, p + i, 8);
        if (v != pat) return NO;
    }
    for (; i < n; i++) {
        if (p[i] != b) return NO;
    }
    return YES;
}

MTLREC_INTERNAL void preload_blob_ids(FILE *fp) {
    if (!fp) return;
    int fd = fileno(fp);
    if (fd < 0) return;
    if (flock_retry(fd, LOCK_SH) != 0) return;
    struct stat st;
    if (fstat(fd, &st) == 0 && st.st_size >= 28) {
        off_t pos = 0, sz = st.st_size;
        uint8_t hd[28];
        while (pos + 28 <= sz) {
            if (pread_full(fd, hd, 28, pos) != 28) break;
            uint32_t sn = 0;
            memcpy(&sn, hd + 20, 4);
            uint8_t kind = hd[24], codec = hd[25];
            if (kind > 1 || codec > 5) break;
            if ((off_t)sn > sz - pos - 28) break;
            blobset_add(&g_blob_set, hd);
            pos += 28 + (off_t)sn;
        }
    }
    (void)flock_retry(fd, LOCK_UN);
}

// Pack one blob record [28-byte header | body] into a newly allocated buffer (caller frees).
// Runs completely outside g_blob_lock so concurrent threads compress in parallel.
static uint8_t *pack_record(uint8_t kind, const uint8_t *p, size_t n, const uint8_t id[BLOB_ID],
                            size_t *out_len) {
    uint8_t codec = 0;
    uint8_t ubyte = 0;
    const uint8_t *body = p;
    size_t best_len = n;
    uint8_t *z1 = NULL, *z2 = NULL, *z3 = NULL, *shuf = NULL;

    // Fast path (codec 5: uniform-fill) in auto mode: 64 KiB zero/constant chunks compress to 1 byte
    // with zero compressor allocations.
    if (kind == 0 && n > 1 && g_blob_codec == 0 && is_uniform_bytes(p, n)) {
        ubyte = p[0];
        codec = 5;
        body = &ubyte;
        best_len = 1;
    } else if (g_blob_codec == 3 && n > 0) {
        size_t cap = n + 64;
        z1 = malloc(cap);
        if (z1) {
            size_t lz = compression_encode_buffer(z1, cap, p, n, NULL, COMPRESSION_LZ4_RAW);
            if (lz > 0 && lz < best_len) {
                codec = 3;
                body = z1;
                best_len = lz;
            }
        }
    } else if (n > 0) {
        uLong zcap = compressBound((uLong)n);
        if (g_blob_codec != 2 && g_blob_codec != 4) {
            z1 = malloc(zcap);
            if (z1) {
                uLongf zn = zcap;
                if (compress2(z1, &zn, p, (uLong)n, g_blob_level) == Z_OK && zn < best_len) {
                    codec = 1;
                    body = z1;
                    best_len = (size_t)zn;
                }
            }
        }
        // In auto mode (0), skip shuffle passes when zlib already cut size by >= 80%.
        BOOL try_shuf4 = (kind == 0 && n >= 64 && g_blob_codec != 1 && g_blob_codec != 4) &&
                         (g_blob_codec == 2 || best_len * 5 > n);
        if (try_shuf4) {
            shuf = malloc(n);
            z2 = malloc(zcap);
            if (shuf && z2) {
                shuffle4(shuf, p, n);
                uLongf zn2 = zcap;
                if (compress2(z2, &zn2, shuf, (uLong)n, g_blob_level) == Z_OK && zn2 < best_len) {
                    codec = 2;
                    body = z2;
                    best_len = (size_t)zn2;
                }
            }
        }
        // Codec 4 (shuffle2+zlib): 2-byte plane shuffle for FP16/BF16 tensors.
        BOOL try_shuf2 = (kind == 0 && n >= 64 && g_blob_codec != 1 && g_blob_codec != 2) &&
                         (g_blob_codec == 4 || best_len * 5 > n);
        if (try_shuf2) {
            if (!shuf) shuf = malloc(n);
            uint8_t *zout = (z2 && body != z2) ? z2 : (z3 = malloc(zcap));
            if (shuf && zout) {
                shuffle2(shuf, p, n);
                uLongf zn3 = zcap;
                if (compress2(zout, &zn3, shuf, (uLong)n, g_blob_level) == Z_OK && zn3 < best_len) {
                    codec = 4;
                    body = zout;
                    best_len = (size_t)zn3;
                }
            }
        }
    }

    size_t total = 28 + best_len;
    uint8_t *rec = malloc(total);
    if (rec) {
        uint32_t lens[2] = {(uint32_t)n, (uint32_t)best_len};
        memset(rec, 0, 28);
        memcpy(rec, id, BLOB_ID);
        memcpy(rec + BLOB_ID, lens, 8);
        rec[24] = kind;
        rec[25] = codec;
        if (best_len) memcpy(rec + 28, body, best_len);
        *out_len = total;
    }
    free(z1);
    free(z2);
    free(z3);
    free(shuf);
    return rec;
}

typedef struct {
    uint8_t *buf;
    size_t len;
    size_t cap;
    uint8_t (*ids)[BLOB_ID];
    size_t n_ids;
    size_t cap_ids;
} BlobBatch;

static void batch_free(BlobBatch *b) {
    free(b->buf);
    free(b->ids);
    b->buf = NULL; b->ids = NULL;
    b->len = b->cap = b->n_ids = b->cap_ids = 0;
}

static BOOL batch_has(const BlobBatch *b, const uint8_t id[BLOB_ID]) {
    for (size_t i = 0; i < b->n_ids; i++)
        if (memcmp(b->ids[i], id, BLOB_ID) == 0) return YES;
    return NO;
}

static BOOL batch_append(BlobBatch *b, const uint8_t id[BLOB_ID], const uint8_t *rec, size_t rlen) {
    if (b->len + rlen > b->cap) {
        size_t nc = b->cap ? b->cap * 2 : 65536;
        while (nc < b->len + rlen) nc *= 2;
        uint8_t *nb = realloc(b->buf, nc);
        if (!nb) return NO;
        b->buf = nb;
        b->cap = nc;
    }
    if (b->n_ids + 1 > b->cap_ids) {
        size_t nc = b->cap_ids ? b->cap_ids * 2 : 32;
        uint8_t (*ni)[BLOB_ID] = realloc(b->ids, nc * BLOB_ID);
        if (!ni) return NO;
        b->ids = ni;
        b->cap_ids = nc;
    }
    memcpy(b->buf + b->len, rec, rlen);
    b->len += rlen;
    memcpy(b->ids[b->n_ids++], id, BLOB_ID);
    return YES;
}

// Flush a batch of packed records under one g_blob_lock + one flock + one fwrite/fflush.
// If g_gen changed since the batch was planned (concurrent mtlrec_rotate), sets *gen_mismatch
// and returns NO without recording a lost-blob error so the caller can retry in the new segment.
static int write_blob_bytes_locked(const void *buf, size_t len) {
    int fd = fileno(g_blobs);
    if (flock_retry(fd, LOCK_EX) != 0) return errno ? errno : EIO;
    int err = repair_blob_tail_locked(fd);
    if (!err) err = append_locked(g_blobs, buf, len, NO);
    if (!err && g_blob_known_end >= 0) g_blob_known_end += (off_t)len;
    (void)flock_retry(fd, LOCK_UN);
    return err;
}
static BOOL batch_pack_append(BlobBatch *b, uint8_t kind, const void *p, size_t n, const uint8_t id[BLOB_ID]) {
    size_t rlen = 0;
    uint8_t *rec = pack_record(kind, p, n, id, &rlen);
    BOOL ok = rec != NULL && batch_append(b, id, rec, rlen);
    free(rec);
    return ok;
}

static BOOL flush_batch(const BlobBatch *b, long expect_gen, BOOL *gen_mismatch) {
    if (gen_mismatch) *gen_mismatch = NO;
    if (!b->len) return YES;
    pthread_mutex_lock(&g_blob_lock);
    if (atomic_load_explicit(&g_gen, memory_order_acquire) != expect_gen) {
        pthread_mutex_unlock(&g_blob_lock);
        if (gen_mismatch) *gen_mismatch = YES;
        return NO;
    }
    BOOL ok = NO;
    int err = 0;
    BOOL missing = NO;
    if (g_blobs) {
        err = write_blob_bytes_locked(b->buf, b->len);
        ok = (err == 0);
        if (ok) {
            for (size_t i = 0; i < b->n_ids; i++) blobset_add(&g_blob_set, b->ids[i]);
            g_out_bytes += b->len;
        }
    } else {
        missing = g_blobs_on;
    }
    pthread_mutex_unlock(&g_blob_lock);
    if (err) lost_blob(strerror(err), b->len);
    else if (missing) lost_blob("blob store closed", b->len);
    return ok;
}

// Store one record (n <= 4 GiB) unless this image (or shared store) did already. NO when it cannot be written.
static BOOL put_record(uint8_t kind, const uint8_t *p, size_t n, uint8_t id[BLOB_ID]) {
    blob_id(kind, p, n, id);
    uint8_t *rec = NULL;
    size_t rlen = 0;
    for (int attempt = 0; attempt < 4; attempt++) {
        pthread_mutex_lock(&g_blob_lock);
        if (!g_blobs && g_blobs_on && atomic_load_explicit(&g_forked_closed, memory_order_acquire))
            lazy_reopen_blobs_locked();
        long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
        BOOL have = blobset_has(&g_blob_set, id);
        BOOL has_file = g_blobs != NULL;
        pthread_mutex_unlock(&g_blob_lock);
        if (have) {
            if (atomic_load_explicit(&g_gen, memory_order_acquire) != gen) continue;
            free(rec);
            return YES;
        }
        if (!has_file) {
            free(rec);
            if (g_blobs_on) lost_blob("blob store closed", n);
            return NO;
        }

        if (!rec) {
            rec = pack_record(kind, p, n, id, &rlen);
            if (!rec) {
                lost_blob("out of memory", n);
                return NO;
            }
        }

        pthread_mutex_lock(&g_blob_lock);
        if (atomic_load_explicit(&g_gen, memory_order_acquire) != gen) {
            pthread_mutex_unlock(&g_blob_lock);
            continue;
        }
        BOOL ok = blobset_has(&g_blob_set, id);
        int err = 0;
        BOOL missing = NO;
        if (!ok && g_blobs) {
            err = write_blob_bytes_locked(rec, rlen);
            ok = (err == 0);
            if (ok) { blobset_add(&g_blob_set, id); g_out_bytes += rlen; }
        } else if (!ok) {
            missing = g_blobs_on;
        }
        pthread_mutex_unlock(&g_blob_lock);
        free(rec);
        if (err) lost_blob(strerror(err), rlen);
        else if (missing) lost_blob("blob store closed", rlen);
        return ok;
    }
    free(rec);
    lost_blob("rotation race", n);
    return NO;
}

MTLREC_INTERNAL NSString *hex(const uint8_t *p, size_t n) {
    static const char kHex[] = "0123456789abcdef";
    char buf[BLOB_ID * 2 + 1];
    if (n == BLOB_ID) {
        for (size_t i = 0; i < BLOB_ID; i++) {
            buf[2 * i] = kHex[p[i] >> 4];
            buf[2 * i + 1] = kHex[p[i] & 0xf];
        }
        buf[BLOB_ID * 2] = '\0';
        return [NSString stringWithUTF8String:buf];
    }
    NSMutableString *h = [NSMutableString stringWithCapacity:2 * n];
    for (size_t i = 0; i < n; i++) [h appendFormat:@"%02x", p[i]];
    return h;
}

// Store bytes p[0, n) starting at byte offset `buf_start` in their buffer: chunks are cut on
// BLOB_CHUNK boundaries relative to buffer start 0 so windows of one large buffer at different
// offsets share interior chunks. Compresses outside g_blob_lock and writes all new chunks +
// manifest in one batched flock/fwrite. Returns the record id (hex), or nil on error.
MTLREC_INTERNAL NSString *store_blob_aligned(const void *p, size_t n, size_t buf_start) {
    uint8_t id[BLOB_ID];
    if (n > (1ull << 32) - 1) return nil;
    size_t rem_in_block = (size_t)BLOB_CHUNK - (buf_start % (size_t)BLOB_CHUNK);
    size_t first = n < rem_in_block ? n : rem_in_block;
    if (first == n) return put_record(0, p, n, id) ? hex(id, BLOB_ID) : nil;
    size_t rest = n - first;
    size_t k = 1 + (rest + BLOB_CHUNK - 1) / BLOB_CHUNK;
    uint8_t *ids = malloc(k * BLOB_ID);
    if (!ids) { lost_blob("out of memory", n); return nil; }

    // 1) Hash all chunks outside g_blob_lock
    const uint8_t *base = (const uint8_t *)p;
    blob_id(0, base, first, ids);
    size_t off = first;
    for (size_t i = 1; i < k; i++) {
        size_t clen = MIN((size_t)BLOB_CHUNK, n - off);
        blob_id(0, base + off, clen, ids + i * BLOB_ID);
        off += clen;
    }
    blob_id(1, ids, k * BLOB_ID, id);

    // 2) Single lock check to find which chunks + manifest are missing; retry on concurrent rotate
    uint8_t *need = calloc(k + 1, 1);
    if (!need) { free(ids); lost_blob("out of memory", n); return nil; }
    BOOL ok = NO;
    for (int attempt = 0; attempt < 4; attempt++) {
        memset(need, 0, k + 1);
        pthread_mutex_lock(&g_blob_lock);
        if (!g_blobs && g_blobs_on && atomic_load_explicit(&g_forked_closed, memory_order_acquire))
            lazy_reopen_blobs_locked();
        long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
        BOOL has_file = g_blobs != NULL;
        BOOL manifest_known = blobset_has(&g_blob_set, id);
        if (!manifest_known && has_file) {
            for (size_t i = 0; i < k; i++)
                need[i] = !blobset_has(&g_blob_set, ids + i * BLOB_ID);
            need[k] = 1;
        }
        pthread_mutex_unlock(&g_blob_lock);

        if (manifest_known) {
            if (atomic_load_explicit(&g_gen, memory_order_acquire) != gen) continue;
            ok = YES;
            break;
        }
        if (!has_file) {
            if (g_blobs_on) lost_blob("blob store closed", n);
            ok = NO;
            break;
        }

        // 3) Compress all missing chunks + manifest outside g_blob_lock into one contiguous batch
        BlobBatch batch = {0};
        BOOL built = YES;
        off = 0;
        for (size_t i = 0; built && i < k; i++) {
            size_t clen = (i == 0) ? first : MIN((size_t)BLOB_CHUNK, n - off);
            const uint8_t *cid = ids + i * BLOB_ID;
            if (need[i] && !batch_has(&batch, cid)) {
                size_t rlen = 0;
                uint8_t *rec = pack_record(0, base + off, clen, cid, &rlen);
                built = rec != NULL && batch_append(&batch, cid, rec, rlen);
                free(rec);
            }
            off += clen;
        }
        if (built && need[k]) {
            size_t rlen = 0;
            uint8_t *rec = pack_record(1, ids, k * BLOB_ID, id, &rlen);
            built = rec != NULL && batch_append(&batch, id, rec, rlen);
            free(rec);
        }

        // 4) Single g_blob_lock + flock + fwrite/fflush for the whole buffer
        BOOL gen_mismatch = NO;
        if (built) ok = flush_batch(&batch, gen, &gen_mismatch);
        else { lost_blob("out of memory", n); ok = NO; }
        batch_free(&batch);
        if (gen_mismatch) {
            ok = NO;
            if (attempt == 3) lost_blob("rotation race", n);
            continue;
        }
        break;
    }
    free(need);
    free(ids);
    return ok ? hex(id, BLOB_ID) : nil;
}

// Store bytes p[0, n): the id (hex) of their record, or nil when they could not be stored.
MTLREC_INTERNAL NSString *store_blob(const void *p, size_t n) {
    return store_blob_aligned(p, n, 0);
}

// Caller holds g_blob_lock (mtlrec_rotate preserves cached source/dag blobs in the new store).
MTLREC_INTERNAL NSString *store_blob_locked(const void *p, size_t n) {
    if (!g_blobs || n > (1ull << 32) - 1) return nil;
    uint8_t id[BLOB_ID];
    BlobBatch batch = {0};
    BOOL built = YES;
    if (n <= (size_t)BLOB_CHUNK) {
        blob_id(0, p, n, id);
        if (!blobset_has(&g_blob_set, id)) built = batch_pack_append(&batch, 0, p, n, id);
    } else {
        size_t k = (n + (size_t)BLOB_CHUNK - 1) / (size_t)BLOB_CHUNK;
        uint8_t *ids = malloc(k * BLOB_ID);
        if (!ids) return nil;
        const uint8_t *base = (const uint8_t *)p;
        for (size_t i = 0; i < k; i++) {
            size_t off = i * (size_t)BLOB_CHUNK;
            blob_id(0, base + off, MIN((size_t)BLOB_CHUNK, n - off), ids + i * BLOB_ID);
        }
        blob_id(1, ids, k * BLOB_ID, id);
        if (!blobset_has(&g_blob_set, id)) {
            for (size_t i = 0; built && i < k; i++) {
                size_t off = i * (size_t)BLOB_CHUNK;
                const uint8_t *cid = ids + i * BLOB_ID;
                if (!blobset_has(&g_blob_set, cid) && !batch_has(&batch, cid))
                    built = batch_pack_append(&batch, 0, base + off, MIN((size_t)BLOB_CHUNK, n - off), cid);
            }
            if (built) built = batch_pack_append(&batch, 1, ids, k * BLOB_ID, id);
        }
        free(ids);
    }
    BOOL ok = built;
    if (ok && batch.len > 0) {
        ok = (write_blob_bytes_locked(batch.buf, batch.len) == 0);
        if (ok) {
            for (size_t i = 0; i < batch.n_ids; i++) blobset_add(&g_blob_set, batch.ids[i]);
            g_out_bytes += batch.len;
        }
    }
    batch_free(&batch);
    return ok ? hex(id, BLOB_ID) : nil;
}

// d[key] = text when short, else d[key + "_blob"] = the id of the text in the blob store (stored
// once): the source of a dispatch line ("source_blob"), the description of a DAG library.
MTLREC_INTERNAL void put_text(NSMutableDictionary *d, NSString *key, NSString *src) {
    if (![src isKindOfClass:[NSString class]] || src.length < 1024 || !g_blobs_on) {
        d[key] = src ?: [NSNull null];
        return;
    }
    NSString *bid = nil;
    for (int attempt = 0; attempt < 4; attempt++) {
        pthread_mutex_lock(&g_blob_lock);
        long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
        bid = g_src_blobs[src];
        pthread_mutex_unlock(&g_blob_lock);
        if (bid) {
            if (atomic_load_explicit(&g_gen, memory_order_acquire) != gen) { bid = nil; continue; }
            break;
        }
        NSData *u = [src dataUsingEncoding:NSUTF8StringEncoding];
        bid = u ? store_blob(u.bytes, u.length) : nil;
        if (!bid) break;
        pthread_mutex_lock(&g_blob_lock);
        BOOL same_gen = (atomic_load_explicit(&g_gen, memory_order_acquire) == gen);
        if (same_gen) g_src_blobs[src] = bid;
        pthread_mutex_unlock(&g_blob_lock);
        if (same_gen) break;
        bid = nil;
    }
    d[key] = bid ? [NSNull null] : src;
    if (bid) d[[key stringByAppendingString:@"_blob"]] = bid;
}
MTLREC_INTERNAL void put_source(NSMutableDictionary *d, NSString *src) { put_text(d, @"source", src); }

// --------------------------------------------------------------------------- data types
static const DTInfo kDT[] = {
    {3,"float",'f',4,1},{4,"float2",'f',4,2},{5,"float3",'f',4,3},{6,"float4",'f',4,4},
    {16,"half",'h',2,1},{17,"half2",'h',2,2},{18,"half3",'h',2,3},{19,"half4",'h',2,4},
    {29,"int",'i',4,1},{30,"int2",'i',4,2},{31,"int3",'i',4,3},{32,"int4",'i',4,4},
    {33,"uint",'u',4,1},{34,"uint2",'u',4,2},{35,"uint3",'u',4,3},{36,"uint4",'u',4,4},
    {37,"short",'i',2,1},{38,"short2",'i',2,2},{39,"short3",'i',2,3},{40,"short4",'i',2,4},
    {41,"ushort",'u',2,1},{42,"ushort2",'u',2,2},{43,"ushort3",'u',2,3},{44,"ushort4",'u',2,4},
    {45,"char",'i',1,1},{46,"char2",'i',1,2},{47,"char3",'i',1,3},{48,"char4",'i',1,4},
    {49,"uchar",'u',1,1},{50,"uchar2",'u',1,2},{51,"uchar3",'u',1,3},{52,"uchar4",'u',1,4},
    {53,"bool",'b',1,1},{54,"bool2",'b',1,2},{55,"bool3",'b',1,3},{56,"bool4",'b',1,4},
    {81,"long",'i',8,1},{82,"long2",'i',8,2},{83,"long3",'i',8,3},{84,"long4",'i',8,4},
    {85,"ulong",'u',8,1},{86,"ulong2",'u',8,2},{87,"ulong3",'u',8,3},{88,"ulong4",'u',8,4},
    {121,"bfloat",'B',2,1},{122,"bfloat2",'B',2,2},{123,"bfloat3",'B',2,3},{124,"bfloat4",'B',2,4},
};
MTLREC_INTERNAL const DTInfo *dtinfo(NSUInteger dt) {
    for (size_t i = 0; i < sizeof(kDT) / sizeof(kDT[0]); i++) if ((NSUInteger)kDT[i].dt == dt) return &kDT[i];
    return NULL;
}
MTLREC_INTERNAL size_t dt_size(const DTInfo *t) {  // 3-vectors are padded to 4 elements in Metal (including char3/uchar3/bool3)
    if (!t) return 0;
    int n = (t->n == 3) ? 4 : t->n;
    return (size_t)t->esize * n;
}
MTLREC_INTERNAL id float_value(float v) {   // JSON has no inf or NaN: strings, decoded by the reader
    if (isnan(v)) return @"nan";
    if (isinf(v)) return v > 0 ? @"inf" : @"-inf";
    return @(v);
}
static id decode_scalar(const DTInfo *t, const uint8_t *p) {
    switch (t->kind) {
    case 'f': { float v; memcpy(&v, p, 4); return float_value(v); }
    case 'h': { __fp16 v; memcpy(&v, p, 2); return float_value((float)v); }
    case 'B': { uint16_t raw; memcpy(&raw, p, 2); uint32_t u = (uint32_t)raw << 16; float v; memcpy(&v, &u, 4); return float_value(v); }
    case 'b': return @((BOOL)(p[0] != 0));
    case 'i':
        if (t->esize == 1) { int8_t v; memcpy(&v, p, 1); return @(v); }
        if (t->esize == 2) { int16_t v; memcpy(&v, p, 2); return @(v); }
        if (t->esize == 4) { int32_t v; memcpy(&v, p, 4); return @(v); }
        { int64_t v; memcpy(&v, p, 8); return @(v); }
    case 'u':
        if (t->esize == 1) { uint8_t v; memcpy(&v, p, 1); return @(v); }
        if (t->esize == 2) { uint16_t v; memcpy(&v, p, 2); return @(v); }
        if (t->esize == 4) { uint32_t v; memcpy(&v, p, 4); return @(v); }
        { uint64_t v; memcpy(&v, p, 8); return @(v); }
    }
    return [NSNull null];
}
MTLREC_INTERNAL NSDictionary *const_entry(const void *value, NSUInteger dt, NSString *name) {
    const DTInfo *t = dtinfo(dt);
    NSMutableDictionary *e = [NSMutableDictionary dictionary];
    if (!t) {
        e[@"type"] = @(dt);
        e[@"value"] = [NSNull null];
        return e;
    }
    size_t sz = dt_size(t);
    size_t live = (size_t)t->esize * (size_t)t->n;
    uint8_t buf[32] = {0};
    if (live > sizeof(buf)) live = sizeof(buf);
    if (sz > sizeof(buf)) sz = sizeof(buf);
    if (value && live) memcpy(buf, value, live);
    e[@"type"] = @(t->name);
    e[@"raw"] = [[NSData dataWithBytes:buf length:sz] base64EncodedStringWithOptions:0];
    if (t->n == 1) e[@"value"] = decode_scalar(t, buf);
    else {
        NSMutableArray *a = [NSMutableArray array];
        for (int i = 0; i < t->n; i++) [a addObject:decode_scalar(t, buf + i * t->esize)];
        e[@"value"] = a;
    }
    if (name) e[@"name"] = name;
    return e;
}

