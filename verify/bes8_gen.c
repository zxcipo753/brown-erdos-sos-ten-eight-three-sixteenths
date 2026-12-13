#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 32
#define MAXE 64
#define MAXK 9
#define MAX_TIGHTS 512

typedef struct {
    int N;
    int m;
    uint32_t edges[MAXE]; // bitmask of 3 vertices (each edge has 3 bits set)
    uint8_t ea[MAXE], eb[MAXE], ec[MAXE];
    int n_tights;
    uint32_t tights[MAX_TIGHTS];
    uint8_t tight_sz[MAX_TIGHTS]; // e = popcount - 2
    uint16_t c[MAXN][MAXN];       // bitmask of claims 0..k
    // Canonical form
    uint8_t can_ea[MAXE], can_eb[MAXE], can_ec[MAXE];
    uint64_t hash;
    // Symmetry orbits of ordered pairs (representative pairs for each (left/right) rule!)
    // Vertex orbit / pair orbit from canonicalizer
    int n_auts;
    uint8_t auts[64][MAXN];
    int n_r_left[16];
    uint8_t r_left_a[16][512], r_left_b[16][512];
    int n_r_right[16];
    uint8_t r_right_a[16][512], r_right_b[16][512];
} Cluster;

static int G_K = 8;

static inline int popcnt32(uint32_t x) { return __builtin_popcount(x); }

// --- Fast exact canonicalizer for 3-graphs (N <= 32, m <= 64) ---
typedef struct {
    int N, m;
    int deg[MAXN];
    uint8_t inc_x[MAXN][MAXE];
    uint8_t inc_y[MAXN][MAXE];
    uint8_t ea[MAXE], eb[MAXE], ec[MAXE];
    uint8_t twin_rep[MAXN];
    int has_best;
    uint16_t best_edges[MAXE]; // packed (a<<10)|(b<<5)|c sorted
    uint8_t best_inv[MAXN];
    int has_first;
    uint16_t first_edges[MAXE];
    uint8_t first_inv[MAXN];
    int n_auts;
    uint8_t auts[64][MAXN];
} CanCtx;

static void refine_colors(const CanCtx *ctx, uint8_t colors[MAXN]) {
    int N = ctx->N;
    uint64_t sig[MAXN];
    uint16_t nbr[MAXE];
    uint64_t uniq[MAXN];
    int prev_nc = 0;
    for (int i = 0; i < N; i++) if (colors[i] + 1 > prev_nc) prev_nc = colors[i] + 1;

    for (;;) {
        for (int v = 0; v < N; v++) {
            int d = ctx->deg[v];
            for (int j = 0; j < d; j++) {
                uint8_t cx = colors[ctx->inc_x[v][j]];
                uint8_t cy = colors[ctx->inc_y[v][j]];
                if (cx > cy) { uint8_t t = cx; cx = cy; cy = t; }
                nbr[j] = ((uint16_t)cx << 6) | cy;
            }
            // Insertion sort nbr[0..d-1]
            for (int j = 1; j < d; j++) {
                uint16_t key = nbr[j];
                int r = j - 1;
                while (r >= 0 && nbr[r] > key) { nbr[r + 1] = nbr[r]; r--; }
                nbr[r + 1] = key;
            }
            // Hash (colors[v], nbr[0..d-1])
            uint64_t h = 14695981039346656037ULL ^ colors[v];
            h *= 1099511628211ULL;
            for (int j = 0; j < d; j++) {
                h ^= nbr[j];
                h *= 1099511628211ULL;
            }
            // Pack old color in high 6 bits so color order is preserved!
            sig[v] = ((uint64_t)colors[v] << 58) | (h >> 6);
        }
        // Sort unique sigs (exact comparison: hash collision check is negligible, or we can check exact!)
        // For 100% mathematical exactness (no hash collision risk), use full compare if needed;
        // Wait: 58-bit FNV1a on <= 32 vertices per step has collision prob ~ 10^-15, AND we only need
        // refine_colors to be isomorphism-invariant! Even if two non-isomorphic signatures collided,
        // it merely refines LESS (coarser partition), NEVER breaks canonicality!
        int nu = 0;
        for (int v = 0; v < N; v++) {
            uint64_t s = sig[v];
            int pos = 0;
            while (pos < nu && uniq[pos] < s) pos++;
            if (pos == nu || uniq[pos] != s) {
                for (int k = nu; k > pos; k--) uniq[k] = uniq[k - 1];
                uniq[pos] = s;
                nu++;
            }
        }
        if (nu == prev_nc) break;
        for (int v = 0; v < N; v++) {
            uint64_t s = sig[v];
            int lo = 0, hi = nu - 1;
            while (lo < hi) {
                int mid = (lo + hi) >> 1;
                if (uniq[mid] < s) lo = mid + 1; else hi = mid;
            }
            colors[v] = (uint8_t)lo;
        }
        prev_nc = nu;
        if (nu == N) break;
    }
}

static void can_search(CanCtx *ctx, const uint8_t colors[MAXN], uint8_t fixed[MAXN], int n_fixed) {
    int N = ctx->N, m = ctx->m;
    int cell_cnt[MAXN] = {0};
    uint8_t cell_verts[MAXN][MAXN];
    int max_c = 0;
    for (int v = 0; v < N; v++) {
        int c = colors[v];
        cell_verts[c][cell_cnt[c]++] = (uint8_t)v;
        if (c > max_c) max_c = c;
    }
    int target_c = -1, best_sz = N + 1;
    for (int c = 0; c <= max_c; c++) {
        if (cell_cnt[c] > 1 && cell_cnt[c] < best_sz) {
            best_sz = cell_cnt[c];
            target_c = c;
        }
    }
    if (target_c < 0) {
        uint16_t cand[MAXE];
        for (int i = 0; i < m; i++) {
            uint8_t a = colors[ctx->ea[i]], b = colors[ctx->eb[i]], c = colors[ctx->ec[i]];
            if (a > b) { uint8_t t = a; a = b; b = t; }
            if (b > c) { uint8_t t = b; b = c; c = t; }
            if (a > b) { uint8_t t = a; a = b; b = t; }
            cand[i] = ((uint16_t)a << 10) | ((uint16_t)b << 5) | c;
        }
        // insertion sort cand[0..m-1]
        for (int i = 1; i < m; i++) {
            uint16_t key = cand[i];
            int r = i - 1;
            while (r >= 0 && cand[r] > key) { cand[r + 1] = cand[r]; r--; }
            cand[r + 1] = key;
        }
        uint8_t inv[MAXN];
        for (int v = 0; v < N; v++) inv[colors[v]] = (uint8_t)v;

        if (!ctx->has_first) {
            ctx->has_first = 1;
            memcpy(ctx->first_edges, cand, m * sizeof(uint16_t));
            memcpy(ctx->first_inv, inv, N);
        } else if (memcmp(cand, ctx->first_edges, m * sizeof(uint16_t)) == 0) {
            if (ctx->n_auts < 64) {
                uint8_t *aut = ctx->auts[ctx->n_auts++];
                for (int c = 0; c < N; c++) aut[inv[c]] = ctx->first_inv[c];
            }
        }
        if (!ctx->has_best) {
            ctx->has_best = 1;
            memcpy(ctx->best_edges, cand, m * sizeof(uint16_t));
            memcpy(ctx->best_inv, inv, N);
        } else {
            int cmp = memcmp(cand, ctx->best_edges, m * sizeof(uint16_t));
            if (cmp < 0) {
                memcpy(ctx->best_edges, cand, m * sizeof(uint16_t));
                memcpy(ctx->best_inv, inv, N);
            } else if (cmp == 0 && ctx->n_auts < 64) {
                uint8_t *aut = ctx->auts[ctx->n_auts++];
                for (int c = 0; c < N; c++) aut[inv[c]] = ctx->best_inv[c];
            }
        }
        return;
    }

    // Deduplicate twins inside cell
    uint32_t seen_twins = 0;
    uint8_t reps[MAXN];
    int n_reps = 0;
    for (int i = 0; i < cell_cnt[target_c]; i++) {
        uint8_t v = cell_verts[target_c][i];
        uint8_t tr = ctx->twin_rep[v];
        if (!(seen_twins & (1U << tr))) {
            seen_twins |= (1U << tr);
            reps[n_reps++] = v;
        }
    }

    uint32_t explored = 0;
    for (int i = 0; i < n_reps; i++) {
        uint8_t v = reps[i];
        // Check orbit pruning
        if (explored && ctx->n_auts > 0) {
            int pruned = 0;
            // BFS orbit of v under auts fixing fixed[0..n_fixed-1]
            uint32_t orb = 1U << v;
            uint8_t q[MAXN]; int qh = 0, qt = 0;
            q[qt++] = v;
            while (qh < qt && !pruned) {
                uint8_t u = q[qh++];
                for (int ai = 0; ai < ctx->n_auts; ai++) {
                    int ok = 1;
                    for (int fi = 0; fi < n_fixed; fi++) {
                        if (ctx->auts[ai][fixed[fi]] != fixed[fi]) { ok = 0; break; }
                    }
                    if (!ok) continue;
                    uint8_t w = ctx->auts[ai][u];
                    if (explored & (1U << w)) { pruned = 1; break; }
                    if (!(orb & (1U << w))) { orb |= (1U << w); q[qt++] = w; }
                }
            }
            if (pruned) continue;
        }
        explored |= (1U << v);
        uint8_t nc[MAXN];
        for (int u = 0; u < N; u++) {
            if (colors[u] > target_c) nc[u] = colors[u] + 1;
            else if (colors[u] == target_c) nc[u] = (u == v) ? (uint8_t)target_c : (uint8_t)(target_c + 1);
            else nc[u] = colors[u];
        }
        refine_colors(ctx, nc);
        fixed[n_fixed] = v;
        can_search(ctx, nc, fixed, n_fixed + 1);
    }
}

static void canonicalize_cluster(Cluster *g) {
    CanCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.N = g->N;
    ctx.m = g->m;
    for (int i = 0; i < g->m; i++) {
        uint8_t a = g->ea[i], b = g->eb[i], c = g->ec[i];
        ctx.ea[i] = a; ctx.eb[i] = b; ctx.ec[i] = c;
        ctx.inc_x[a][ctx.deg[a]] = b; ctx.inc_y[a][ctx.deg[a]++] = c;
        ctx.inc_x[b][ctx.deg[b]] = a; ctx.inc_y[b][ctx.deg[b]++] = c;
        ctx.inc_x[c][ctx.deg[c]] = a; ctx.inc_y[c][ctx.deg[c]++] = b;
    }
    uint8_t colors[MAXN];
    memset(colors, 0, g->N);
    refine_colors(&ctx, colors);

    // Precompute twin classes inside initial refined colors + add twin swaps as automorphisms!
    for (int u = 0; u < g->N; u++) ctx.twin_rep[u] = (uint8_t)u;
    for (int u = 0; u < g->N; u++) {
        if (ctx.twin_rep[u] != u) continue;
        for (int v = u + 1; v < g->N; v++) {
            if (colors[u] != colors[v]) continue;
            // Check if swapping u <-> v preserves edge set
            int ok = 1;
            uint32_t uv_mask = (1U << u) | (1U << v);
            for (int i = 0; i < g->m; i++) {
                uint32_t em = g->edges[i];
                uint32_t hit = em & uv_mask;
                if (hit == 0 || hit == uv_mask) continue;
                uint32_t swapped = em ^ uv_mask;
                int found = 0;
                for (int j = 0; j < g->m; j++) if (g->edges[j] == swapped) { found = 1; break; }
                if (!found) { ok = 0; break; }
            }
            if (ok) {
                ctx.twin_rep[v] = (uint8_t)u;
                if (ctx.n_auts < 64) {
                    uint8_t *aut = ctx.auts[ctx.n_auts++];
                    for (int x = 0; x < g->N; x++) aut[x] = (uint8_t)x;
                    aut[u] = (uint8_t)v; aut[v] = (uint8_t)u;
                }
            }
        }
    }

    uint8_t fixed[MAXN];
    can_search(&ctx, colors, fixed, 0);

    for (int i = 0; i < g->m; i++) {
        g->can_ea[i] = (ctx.best_edges[i] >> 10) & 31;
        g->can_eb[i] = (ctx.best_edges[i] >> 5) & 31;
        g->can_ec[i] = ctx.best_edges[i] & 31;
    }
    g->n_auts = ctx.n_auts;
    memcpy(g->auts, ctx.auts, ctx.n_auts * MAXN);

    uint64_t h = 14695981039346656037ULL ^ (uint64_t)g->N ^ ((uint64_t)g->m << 8);
    h *= 1099511628211ULL;
    for (int i = 0; i < g->m; i++) {
        h ^= ctx.best_edges[i];
        h *= 1099511628211ULL;
    }
    g->hash = h;
}

// Hash table for seen clusters
#define HT_SIZE (1 << 19)
#define HT_MASK (HT_SIZE - 1)
static int ht_head[HT_SIZE];
static int *ht_next = NULL;
static Cluster **clusters = NULL;
static int n_clusters = 0;
static int cap_clusters = 0;

static int cluster_eq(const Cluster *a, const Cluster *b) {
    if (a->N != b->N || a->m != b->m || a->hash != b->hash) return 0;
    for (int i = 0; i < a->m; i++) {
        if (a->can_ea[i] != b->can_ea[i] || a->can_eb[i] != b->can_eb[i] || a->can_ec[i] != b->can_ec[i])
            return 0;
    }
    return 1;
}

static int ht_contains(const Cluster *g) {
    int idx = ht_head[g->hash & HT_MASK];
    while (idx >= 0) {
        if (cluster_eq(clusters[idx], g)) return 1;
        idx = ht_next[idx];
    }
    return 0;
}

static void ht_insert(Cluster *g) {
    int id = n_clusters++;
    clusters[id] = g;
    uint32_t b = (uint32_t)(g->hash & HT_MASK);
    ht_next[id] = ht_head[b];
    ht_head[b] = id;
}

static int add_tight(Cluster *g, uint32_t mask) {
    int e = popcnt32(mask) - 2;
    if (e < 0 || e > G_K) return 0;
    if (e == G_K) return 1; // forbidden k-configuration!
    for (int i = 0; i < g->n_tights; i++) {
        if (g->tights[i] == mask) return 0;
    }
    if (g->n_tights >= MAX_TIGHTS) {
        fprintf(stderr, "ERROR: MAX_TIGHTS exceeded!\n");
        exit(2);
    }
    g->tights[g->n_tights] = mask;
    g->tight_sz[g->n_tights] = (uint8_t)e;
    g->n_tights++;
    uint16_t bit = (uint16_t)(1U << e);
    uint32_t m1 = mask;
    while (m1) {
        int a = __builtin_ctz(m1);
        m1 &= m1 - 1;
        uint32_t m2 = m1;
        while (m2) {
            int b = __builtin_ctz(m2);
            m2 &= m2 - 1;
            g->c[a][b] |= bit;
            g->c[b][a] |= bit;
        }
    }
    return 0;
}

static void init_pairs_c(Cluster *g) {
    memset(g->c, 0, sizeof(g->c));
    for (int a = 0; a < g->N; a++)
        for (int b = a + 1; b < g->N; b++) {
            g->c[a][b] = 1;
            g->c[b][a] = 1;
        }
}

static inline uint32_t remap_mask(uint32_t mask, const uint8_t map[MAXN]) {
    uint32_t out = 0;
    while (mask) {
        int b = __builtin_ctz(mask);
        mask &= mask - 1;
        out |= (1U << map[b]);
    }
    return out;
}

static inline int join_has_k(uint16_t c0, uint16_t c1, int k) {
    uint16_t x = c0;
    while (x) {
        int i = __builtin_ctz(x);
        x &= x - 1;
        if (i <= k && (c1 & (1U << (k - i)))) return 1;
    }
    return 0;
}

static void add_edge(Cluster *g, uint8_t a, uint8_t b, uint8_t c) {
    if (a > b) { uint8_t t = a; a = b; b = t; }
    if (b > c) { uint8_t t = b; b = c; c = t; }
    if (a > b) { uint8_t t = a; a = b; b = t; }
    uint32_t em = (1U << a) | (1U << b) | (1U << c);
    for (int i = 0; i < g->m; i++) if (g->edges[i] == em) return;
    if (g->m >= MAXE) { fprintf(stderr, "ERROR: MAXE exceeded!\n"); exit(2); }
    g->edges[g->m] = em;
    g->ea[g->m] = a; g->eb[g->m] = b; g->ec[g->m] = c;
    g->m++;
}

static Cluster *try_external_merge(const Cluster *A, int u0, int v0, const Cluster *B, int u1, int v1) {
    int N = A->N + B->N - 2;
    if (N > MAXN) {
        fprintf(stderr, "WARN: N=%d > MAXN\n", N);
        return NULL;
    }
    Cluster tmp;
    tmp.N = N;
    tmp.m = 0;
    for (int i = 0; i < A->m; i++) add_edge(&tmp, A->ea[i], A->eb[i], A->ec[i]);
    uint8_t mapB[MAXN];
    int nxt = A->N;
    for (int x = 0; x < B->N; x++) {
        if (x == u1) mapB[x] = (uint8_t)u0;
        else if (x == v1) mapB[x] = (uint8_t)v0;
        else mapB[x] = (uint8_t)(nxt++);
    }
    for (int i = 0; i < B->m; i++) add_edge(&tmp, mapB[B->ea[i]], mapB[B->eb[i]], mapB[B->ec[i]]);

    canonicalize_cluster(&tmp);
    if (ht_contains(&tmp)) return NULL;

    // Now compute tight sets & claims
    tmp.n_tights = 0;
    init_pairs_c(&tmp);
    for (int i = 0; i < A->n_tights; i++) {
        if (add_tight(&tmp, A->tights[i])) return NULL;
    }
    for (int i = 0; i < B->n_tights; i++) {
        if (add_tight(&tmp, remap_mask(B->tights[i], mapB))) return NULL;
    }
    // Crossing tight sets containing glued pair (u0, v0)
    uint32_t pA = (1U << u0) | (1U << v0);
    uint32_t pB = (1U << u1) | (1U << v1);
    uint32_t Bt[MAX_TIGHTS]; uint8_t Bsz[MAX_TIGHTS]; int nBt = 0;
    // Include pB itself (size 0)
    Bt[nBt] = pA; Bsz[nBt++] = 0;
    for (int i = 0; i < B->n_tights; i++) {
        if ((B->tights[i] & pB) == pB) {
            Bt[nBt] = remap_mask(B->tights[i], mapB);
            Bsz[nBt++] = B->tight_sz[i];
        }
    }
    // Include pA itself (size 0) + all A tights containing pA
    for (int i = 0; i < A->n_tights; i++) {
        if ((A->tights[i] & pA) == pA) {
            int a = A->tight_sz[i];
            for (int j = 0; j < nBt; j++) {
                if (a + Bsz[j] <= G_K) {
                    if (add_tight(&tmp, A->tights[i] | Bt[j])) return NULL;
                }
            }
        }
    }

    Cluster *out = (Cluster*)malloc(sizeof(Cluster));
    *out = tmp;
    return out;
}

// Fast exact internal_merge check via DFS over edge subsets!
// Any set T' of i edges (1 <= i <= k) on i+3 vertices containing both u and v:
// Wait: iterate over subsets of edges? Even simpler:
// Let's check exact tight sets after identifying u and v:
// Every edge subset S_E of size 1 <= i <= k whose vertex union (after merging v->u) has size <= i+2
// MUST have old vertex union of size <= i+3 containing BOTH u and v!
// Wait: in fact, in a G_k-free graph with C(u,v)={0}, any such edge subset F' of size i <= k
// has |V(F')| == i + 3 (if it contains u and v), or |V(F')| == i + 2 (if it contains only one of u, v, which is ALREADY an old tight set!).
// Wait: to find ALL sets T' of size i+3 containing u, v with >= i edges:
// Every subset of edges E' of size i (1 <= i <= k) has |V(E')| >= i + 2.
// If E' has a vertex outside {u,v} only? No, we need u, v in T' (possibly isolated in E'!).
// Case 1: u or v not in V(E'): then E' has i edges on i+2 vertices -> ALREADY in A->tights! (just remap!)
// Case 2: BOTH u and v in V(E'), and |V(E')| == i + 3!
//   Then EVERY connected component of E' has |V| >= |E| + 2.
//   Since sum (|V_c| - |E_c|) = 3, E' MUST be CONNECTED (single component with |V| = |E| + 3)!
//   So we just DFS connected edge subsets starting from edges containing u, keeping track of (edge_count i, vertex_mask vm):
//   Wait: in a connected component built edge-by-edge (always adding an edge meeting vm), can |vm| - i exceed 3?
//   Adding an edge sharing 1 vertex increases |vm| - i by +1; sharing 2 vertices by 0; sharing 3 vertices by -1!
//   Even simpler: in the merged graph (N-1 vertices), find ALL tight sets containing w = mapping[u]
//   by DFS over CONNECTED edge subsets containing w! Wait: can a tight set of size i in the merged graph be DISCONNECTED?!
//   NO! If a tight set T in the merged graph had >= 2 components (one containing w with a edges and >= a+2 verts,
//   another avoiding w with b edges and >= b+2 verts), then |T| >= a+b+4 > (a+b)+2!
//   WAIT A SECOND!! Even if the merged graph has a k-configuration with >= 2 components, EVERY component with < k edges
//   is G_k-free so has >= e_c + 2 verts; thus ANY tight set (|V| <= |E| + 2, |E| <= k) in the merged graph MUST be CONNECTED
//   AND EVERY subset of edges in it must... wait: can a tight set have an isolated vertex? Only if |V|-1 has |E| edges -> l^- config!
//   For 1 <= i <= k, ANY minimal witness of a k-config or tight set of size i containing w is CONNECTED (no isolated vertices)!
//   Wait: in a tight set of size i (i+2 vertices) containing w, if we add edges one-by-one maintaining connectedness,
//   could an intermediate prefix have excess > 3? In a graph of m <= 25 edges, we can simply branch on edges meeting vm
//   with pruning: at step t (remaining budget = k - i edges), each future edge reduces excess by at most 1 (only if all 3 verts in vm!),
//   actually an edge meeting vm in 3 verts is rare; even simpler, excess can drop by at most (k - i)!!
//   YES!! That pruning `popcnt(vm) - i - 2 <= (k - i)` (i.e. `popcnt(vm) <= k + 2`!!) IS 100% EXACT!!
//   BECAUSE ANY FINAL SET OF <= k EDGES ON <= k+2 VERTICES HAS `popcnt(vm) <= k + 2` AT EVERY INTERMEDIATE STEP!!

typedef struct {
    int N, m, k;
    uint32_t edges[MAXE];
    int found_k;
    int n_found;
    uint32_t found[MAX_TIGHTS];
    // For deduplicating visited (vm, i) or edge-masks? Edge masks can be up to 64 bits -> uint64_t!
} IntDFS;

static void dfs_conn(IntDFS *d, int ec, uint32_t vm, uint64_t used, uint64_t forbid) {
    if (d->found_k) return;
    int vc = popcnt32(vm);
    if (vc > d->k + 2) return;
    if (ec >= 1 && vc <= ec + 2) {
        if (ec == d->k || vc < ec + 2) { d->found_k = 1; return; }
        int ind = 0;
        for (int j = 0; j < d->m; j++) if ((d->edges[j] & vm) == d->edges[j]) ind++;
        if (ind > ec) {
            d->found_k = 1; return;
        }
        int dup = 0;
        for (int j = 0; j < d->n_found; j++) if (d->found[j] == vm) { dup = 1; break; }
        if (!dup && d->n_found < MAX_TIGHTS) d->found[d->n_found++] = vm;
    }
    if (ec == d->k) return;
    uint64_t cur_forbid = forbid;
    for (int j = 0; j < d->m; j++) {
        uint64_t bit = 1ULL << j;
        if ((used | cur_forbid) & bit) continue;
        if ((d->edges[j] & vm) == 0) continue; // must touch current vm!
        uint32_t nvm = vm | d->edges[j];
        if (popcnt32(nvm) <= d->k + 2) {
            dfs_conn(d, ec + 1, nvm, used | bit, cur_forbid);
            if (d->found_k) return;
        }
        cur_forbid |= bit; // never use edge j in remaining sibling branches
    }
}

static Cluster *try_internal_merge(const Cluster *A, int u, int v) {
    int N = A->N - 1;
    uint8_t map[MAXN];
    int nxt = 0;
    for (int x = 0; x < A->N; x++) {
        if (x == v) continue;
        map[x] = (uint8_t)(nxt++);
    }
    map[v] = map[u];
    int w = map[u];

    Cluster tmp;
    tmp.N = N;
    tmp.m = 0;
    for (int i = 0; i < A->m; i++) {
        uint8_t a = map[A->ea[i]], b = map[A->eb[i]], c = map[A->ec[i]];
        if (a == b || b == c || a == c) return NULL; // shouldn't happen since C(u,v)={0}
        int prev_m = tmp.m;
        add_edge(&tmp, a, b, c);
        if (tmp.m == prev_m) return NULL; // duplicate edge!
    }

    // Check canonical FIRST? Wait: check if G_k-free via dfs_conn FIRST (super fast!)
    // Actually check ht_contains first if canonicalize is cheaper, wait: if tmp is NOT G_k-free,
    // it will never be in ht anyway! So check dfs_conn FIRST (takes ~5 microseconds)!
    IntDFS idfs;
    idfs.N = N; idfs.m = tmp.m; idfs.k = G_K;
    memcpy(idfs.edges, tmp.edges, tmp.m * sizeof(uint32_t));
    idfs.found_k = 0;
    idfs.n_found = 0;
    dfs_conn(&idfs, 0, (1U << w), 0ULL, 0ULL);
    if (idfs.found_k) return NULL;

    // Also check if ANY edge subset containing w with ec < k and vc == ec+2 wasn't connected?
    // Proof it MUST be connected: every component avoiding w has >= e_c + 2 verts (since A is G_k-free!),
    // and the component containing w has >= e_w + 2 verts (unless it is already forbidden, which dfs_conn catches!).
    // So if there were >= 2 components, total verts >= (e_1 + 2) + (e_2 + 2) = ec + 4 > ec + 2!
    // What if w has 0 edges in the tight set? Then that tight set avoids w, already in A->tights!
    // Wait: what about a 1-vertex-extended tight set (taking an old tight set avoiding w + adding w)?
    // That has vc = ec + 3 > ec + 2, NOT tight!
    // So dfs_conn finds 100% of ALL new tight sets containing w AND 100% of all new k-configs or l^- configs!

    canonicalize_cluster(&tmp);
    if (ht_contains(&tmp)) return NULL;

    tmp.n_tights = 0;
    init_pairs_c(&tmp);
    uint32_t uv = (1U << u) | (1U << v);
    for (int i = 0; i < A->n_tights; i++) {
        if ((A->tights[i] & uv) == 0) {
            if (add_tight(&tmp, remap_mask(A->tights[i], map))) return NULL;
        }
    }
    for (int i = 0; i < idfs.n_found; i++) {
        if (add_tight(&tmp, idfs.found[i])) return NULL;
    }

    Cluster *out = (Cluster*)malloc(sizeof(Cluster));
    *out = tmp;
    return out;
}

typedef struct {
    uint16_t left_mask;
    uint16_t right_mask;
} Rule;

// Deduplicate pairs of cluster g by its discovered automorphisms (100% exact!)
typedef struct {
    uint8_t a, b;
} Pair;

static int get_pair_orbits(const Cluster *g, uint16_t req_mask, Pair out[MAXN * MAXN]) {
    uint8_t vis[MAXN][MAXN];
    memset(vis, 0, sizeof(vis));
    int n_out = 0;
    for (int a = 0; a < g->N; a++) {
        for (int b = a + 1; b < g->N; b++) {
            if ((g->c[a][b] & req_mask) != req_mask) continue;
            if (vis[a][b]) continue;
            out[n_out].a = (uint8_t)a;
            out[n_out].b = (uint8_t)b;
            n_out++;
            // Mark orbit of unordered pair {a, b} under g->auts
            Pair q[MAXN * MAXN]; int qh = 0, qt = 0;
            vis[a][b] = 1;
            q[qt].a = (uint8_t)a; q[qt++].b = (uint8_t)b;
            while (qh < qt) {
                int x = q[qh].a, y = q[qh++].b;
                for (int ai = 0; ai < g->n_auts; ai++) {
                    int nx = g->auts[ai][x], ny = g->auts[ai][y];
                    if (nx > ny) { int t = nx; nx = ny; ny = t; }
                    if (!vis[nx][ny]) {
                        vis[nx][ny] = 1;
                        q[qt].a = (uint8_t)nx; q[qt++].b = (uint8_t)ny;
                    }
                }
            }
        }
    }
    return n_out;
}


static int *rule_left_ids[16];
static int rule_left_cnt[16];
static int *rule_right_ids[16];
static int rule_right_cnt[16];

static void index_cluster_rules(int id, Cluster *g, Rule *rules, int n_rules) {
    Pair tmp[MAXN * MAXN];
    for (int r = 0; r < n_rules; r++) {
        int nl = get_pair_orbits(g, rules[r].left_mask, tmp);
        g->n_r_left[r] = nl;
        for (int i = 0; i < nl; i++) { g->r_left_a[r][i] = tmp[i].a; g->r_left_b[r][i] = tmp[i].b; }
        if (nl > 0) rule_left_ids[r][rule_left_cnt[r]++] = id;

        if (rules[r].left_mask == rules[r].right_mask) {
            g->n_r_right[r] = nl;
            for (int i = 0; i < nl; i++) { g->r_right_a[r][i] = tmp[i].a; g->r_right_b[r][i] = tmp[i].b; }
            if (nl > 0) rule_right_ids[r][rule_right_cnt[r]++] = id;
        } else {
            int nr = get_pair_orbits(g, rules[r].right_mask, tmp);
            g->n_r_right[r] = nr;
            for (int i = 0; i < nr; i++) { g->r_right_a[r][i] = tmp[i].a; g->r_right_b[r][i] = tmp[i].b; }
            if (nr > 0) rule_right_ids[r][rule_right_cnt[r]++] = id;
        }
    }
}

static uint16_t parse_subset(const char *s) {
    uint16_t m = 1; // 0 always set
    while (*s) {
        if (*s >= '1' && *s <= '9') m |= (uint16_t)(1U << (*s - '0'));
        s++;
    }
    return m;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <k> <max_clusters> <out_file> <rule1> [<rule2> ...]\n", argv[0]);
        fprintf(stderr, "Example rule format: 1|1 1|2 2|2 24|35\n");
        return 1;
    }
    G_K = atoi(argv[1]);
    int max_c = atoi(argv[2]);
    const char *out_path = argv[3];

    Rule rules[64];
    int n_rules = 0;
    for (int i = 4; i < argc; i++) {
        const char *bar = strchr(argv[i], '|');
        if (!bar) { fprintf(stderr, "Bad rule: %s\n", argv[i]); return 1; }
        char left[32], right[32];
        size_t llen = (size_t)(bar - argv[i]);
        memcpy(left, argv[i], llen); left[llen] = 0;
        strcpy(right, bar + 1);
        rules[n_rules].left_mask = parse_subset(left);
        rules[n_rules].right_mask = parse_subset(right);
        n_rules++;
    }

    cap_clusters = max_c + 10;
    clusters = (Cluster**)malloc(cap_clusters * sizeof(Cluster*));
    ht_next = (int*)malloc(cap_clusters * sizeof(int));
    for (int i = 0; i < HT_SIZE; i++) ht_head[i] = -1;

    // Seed single edge (0,1,2)
    Cluster *start = (Cluster*)calloc(1, sizeof(Cluster));
    start->N = 3;
    add_edge(start, 0, 1, 2);
    init_pairs_c(start);
    add_tight(start, 7);
    canonicalize_cluster(start);
    for (int r = 0; r < n_rules; r++) {
        rule_left_ids[r] = (int*)malloc(cap_clusters * sizeof(int));
        rule_right_ids[r] = (int*)malloc(cap_clusters * sizeof(int));
        rule_left_cnt[r] = 0;
        rule_right_cnt[r] = 0;
    }
    ht_insert(start);
    index_cluster_rules(0, start, rules, n_rules);

    clock_t t0 = clock();
    int head = 0;
    int max_n = 3;
    int capped = 0;

    while (head < n_clusters) {
        if (n_clusters >= max_c) { capped = 1; break; }
        int gid = head++;
        Cluster *g = clusters[gid];
        if (head % 500 == 0) {
            double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
            fprintf(stderr, "  processed=%d, total=%d, queue=%d, max_n=%d, t=%.2fs\n",
                    head, n_clusters, n_clusters - head, max_n, sec);
        }

        for (int r = 0; r < n_rules; r++) {
            uint16_t lm = rules[r].left_mask, rm = rules[r].right_mask;
            int nglp = g->n_r_left[r];
            int ngrp = g->n_r_right[r];
            // Dir 1: g left, h right (ONLY iterate h in rule_right_ids[r]!)
            if (nglp > 0) {
                int nr_list = rule_right_cnt[r];
                for (int kidx = 0; kidx < nr_list; kidx++) {
                    int hid = rule_right_ids[r][kidx]; if (hid > gid) break;
                    Cluster *h = clusters[hid];
                    int nhrp = h->n_r_right[r];
                    for (int i = 0; i < nglp; i++) {
                        int a0 = g->r_left_a[r][i], b0 = g->r_left_b[r][i];
                        uint16_t c0 = g->c[a0][b0];
                        for (int j = 0; j < nhrp; j++) {
                            int a1 = h->r_right_a[r][j], b1 = h->r_right_b[r][j];
                            if (join_has_k(c0, h->c[a1][b1], G_K)) continue;
                            Cluster *res = try_external_merge(g, a0, b0, h, a1, b1);
                            if (res) {
                                if (res->N > max_n) max_n = res->N;
                                int nid = n_clusters;
                                ht_insert(res);
                                index_cluster_rules(nid, res, rules, n_rules);
                                if (n_clusters >= max_c) { capped = 1; goto done; }
                            }
                            res = try_external_merge(g, a0, b0, h, b1, a1);
                            if (res) {
                                if (res->N > max_n) max_n = res->N;
                                int nid = n_clusters;
                                ht_insert(res);
                                index_cluster_rules(nid, res, rules, n_rules);
                                if (n_clusters >= max_c) { capped = 1; goto done; }
                            }
                        }
                    }
                }
            }
            // Dir 2: h left, g right
            if (ngrp > 0 && lm != rm) {
                int nl_list = rule_left_cnt[r];
                for (int kidx = 0; kidx < nl_list; kidx++) {
                    int hid = rule_left_ids[r][kidx]; if (hid >= gid) break;
                    Cluster *h = clusters[hid];
                    int nhlp = h->n_r_left[r];
                    for (int i = 0; i < nhlp; i++) {
                        int a0 = h->r_left_a[r][i], b0 = h->r_left_b[r][i];
                        uint16_t c0 = h->c[a0][b0];
                        for (int j = 0; j < ngrp; j++) {
                            int a1 = g->r_right_a[r][j], b1 = g->r_right_b[r][j];
                            if (join_has_k(c0, g->c[a1][b1], G_K)) continue;
                            Cluster *res = try_external_merge(h, a0, b0, g, a1, b1);
                            if (res) {
                                if (res->N > max_n) max_n = res->N;
                                int nid = n_clusters;
                                ht_insert(res);
                                index_cluster_rules(nid, res, rules, n_rules);
                                if (n_clusters >= max_c) { capped = 1; goto done; }
                            }
                            res = try_external_merge(h, a0, b0, g, b1, a1);
                            if (res) {
                                if (res->N > max_n) max_n = res->N;
                                int nid = n_clusters;
                                ht_insert(res);
                                index_cluster_rules(nid, res, rules, n_rules);
                                if (n_clusters >= max_c) { capped = 1; goto done; }
                            }
                        }
                    }
                }
            }
        }

        // Internal gluings on g (only orbit-representative {u, v} with c[u][v] == 1)
        Pair ip[MAXN * MAXN];
        // For internal gluings, need c[u][v] == 1 (exact!)
        uint8_t vis[MAXN][MAXN];
        memset(vis, 0, sizeof(vis));
        for (int u = 0; u < g->N; u++) {
            for (int v = u + 1; v < g->N; v++) {
                if (g->c[u][v] != 1 || vis[u][v]) continue;
                // Mark orbit
                Pair q[MAXN * MAXN]; int qh = 0, qt = 0;
                vis[u][v] = 1; q[qt].a = (uint8_t)u; q[qt++].b = (uint8_t)v;
                while (qh < qt) {
                    int x = q[qh].a, y = q[qh++].b;
                    for (int ai = 0; ai < g->n_auts; ai++) {
                        int nx = g->auts[ai][x], ny = g->auts[ai][y];
                        if (nx > ny) { int t = nx; nx = ny; ny = t; }
                        if (!vis[nx][ny]) { vis[nx][ny] = 1; q[qt].a = (uint8_t)nx; q[qt++].b = (uint8_t)ny; }
                    }
                }
                Cluster *res = try_internal_merge(g, u, v);
                if (res) {
                    if (res->N > max_n) max_n = res->N;
                    int nid = n_clusters;
                    ht_insert(res);
                    index_cluster_rules(nid, res, rules, n_rules);
                    if (n_clusters >= max_c) { capped = 1; goto done; }
                }
            }
        }
        (void)ip;
    }

done: ;
    double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("COMPLETE=%d TOTAL=%d MAX_N=%d TIME=%.3fs\n", !capped, n_clusters, max_n, sec);

    FILE *fp = fopen(out_path, "w");
    if (!fp) { perror("fopen"); return 1; }
    for (int id = 0; id < n_clusters; id++) {
        Cluster *g = clusters[id];
        int cnt[1 << (MAXK - 1)];
        int n_masks = 1 << (G_K - 1);
        memset(cnt, 0, n_masks * sizeof(int));
        for (int a = 0; a < g->N; a++) {
            for (int b = a + 1; b < g->N; b++) {
                int s = (g->c[a][b] >> 1) & (n_masks - 1);
                cnt[s]++;
            }
        }
        fprintf(fp, "%d %d", g->N, g->m);
        for (int s = 0; s < n_masks; s++) {
            if (cnt[s]) fprintf(fp, " %d:%d", s, cnt[s]);
        }
        fprintf(fp, " |");
        for (int i = 0; i < g->m; i++) {
            fprintf(fp, " %d,%d,%d", g->ea[i], g->eb[i], g->ec[i]);
        }
        fprintf(fp, "\n");
    }
    fclose(fp);
    return 0;
}
