#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* Completely independent, zero-automorphism-pruning closure & generation auditor
 * for the Phase-1 universal catalogue C_1 = F'_{R_8}(3, 8) (clusters_C1_5683.txt).
 *
 * Verifies from scratch without trusting any generator symmetry reductions:
 *   1. All 5,683 rows are simple, uniform, support-covered, G_8^(3)-free 3-graphs
 *      with max |V| = 21, max |E| = 19, containing the single-edge seed, and are
 *      PAIRWISE NON-ISOMORPHIC under exact canonical labelling.
 *   2. ALL 57,701 compatible unordered pairs of eligible roots (115,402 oriented
 *      external gluings under R_8 = {1|1, 1|2, 2|2} avoiding claim-sum 8) lie in
 *      the catalogue, covering 5,561 distinct types with strictly larger edge count.
 *   3. ALL 142,239 unordered vertex pairs with empty positive claim set S_F(uv) = {}
 *      yield exactly 2,058 simple, edge-count-preserving, G_8^(3)-free internal
 *      identifications, ALL of which lie in the catalogue, covering 505 distinct
 *      types with the same edge count and one fewer vertex.
 *   4. Exactly 384 types arise from both operations, and 1 + 5,561 + 505 - 384 = 5,683;
 *      hence every non-seed row is generated from strictly smaller (e(F), -v(F))
 *      parents, proving the catalogue equals F'_{R_8}(3, 8) exactly.
 */

#define MAXN 32
#define MAXE 64
#define MAXC 8192
#define HT_BITS 15
#define HT_SIZE (1 << HT_BITS)
#define HT_MASK (HT_SIZE - 1)

typedef struct {
    int N, m;
    uint8_t ea[MAXE], eb[MAXE], ec[MAXE];
    uint32_t edges[MAXE];
    uint16_t canon[MAXE];
    uint64_t hash;
    uint8_t pair_c[MAXN][MAXN]; /* 7-bit mask of positive claims 1..7 */
} Row;

typedef struct {
    int N, m;
    int deg[MAXN];
    uint8_t inc_x[MAXN][MAXE];
    uint8_t inc_y[MAXN][MAXE];
    uint8_t ea[MAXE], eb[MAXE], ec[MAXE];
    uint8_t twin_rep[MAXN];
    int has_best;
    uint16_t best[MAXE];
} CanCtx;

static Row rows[MAXC];
static int n_rows = 0;
static int ht_head[HT_SIZE];
static int ht_next[MAXC];

typedef struct {
    int cid;
    uint8_t u, v;
} Root;

static Root *mask_roots[128];
static int mask_cnt[128];
static int mask_cap[128];

static uint64_t hash_canon(int N, int m, const uint16_t *ce) {
    uint64_t h = 14695981039346656037ULL ^ (uint64_t)N;
    h *= 1099511628211ULL;
    h ^= (uint64_t)m;
    h *= 1099511628211ULL;
    for (int i = 0; i < m; i++) {
        h ^= ce[i];
        h *= 1099511628211ULL;
    }
    return h;
}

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
                nbr[j] = (uint16_t)(((uint16_t)cx << 6) | cy);
            }
            for (int j = 1; j < d; j++) {
                uint16_t key = nbr[j];
                int r = j - 1;
                while (r >= 0 && nbr[r] > key) { nbr[r + 1] = nbr[r]; r--; }
                nbr[r + 1] = key;
            }
            uint64_t h = 14695981039346656037ULL ^ colors[v];
            h *= 1099511628211ULL;
            for (int j = 0; j < d; j++) {
                h ^= nbr[j];
                h *= 1099511628211ULL;
            }
            sig[v] = ((uint64_t)colors[v] << 58) | (h >> 6);
        }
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
        for (int v = 0; v < N; v++) {
            uint64_t s = sig[v];
            int lo = 0, hi = nu - 1;
            while (lo < hi) {
                int mid = (lo + hi) >> 1;
                if (uniq[mid] < s) lo = mid + 1; else hi = mid;
            }
            colors[v] = (uint8_t)lo;
        }
        if (nu == prev_nc || nu == N) break;
        prev_nc = nu;
    }
}

static void can_dfs(CanCtx *ctx, const uint8_t colors[MAXN]) {
    int N = ctx->N;
    int cnt[MAXN] = {0};
    for (int v = 0; v < N; v++) cnt[colors[v]]++;

    int best_c = -1, best_sz = 1000;
    for (int c = 0; c < N; c++) {
        if (cnt[c] > 1 && cnt[c] < best_sz) {
            best_sz = cnt[c];
            best_c = c;
            if (best_sz == 2) break;
        }
    }
    if (best_c == -1) {
        uint16_t cur[MAXE];
        int m = ctx->m;
        for (int i = 0; i < m; i++) {
            uint8_t a = colors[ctx->ea[i]];
            uint8_t b = colors[ctx->eb[i]];
            uint8_t c = colors[ctx->ec[i]];
            if (a > b) { uint8_t t = a; a = b; b = t; }
            if (b > c) { uint8_t t = b; b = c; c = t; }
            if (a > b) { uint8_t t = a; a = b; b = t; }
            cur[i] = (uint16_t)((a << 10) | (b << 5) | c);
        }
        for (int i = 1; i < m; i++) {
            uint16_t key = cur[i];
            int r = i - 1;
            while (r >= 0 && cur[r] > key) { cur[r + 1] = cur[r]; r--; }
            cur[r + 1] = key;
        }
        if (!ctx->has_best || memcmp(cur, ctx->best, (size_t)m * sizeof(uint16_t)) < 0) {
            memcpy(ctx->best, cur, (size_t)m * sizeof(uint16_t));
            ctx->has_best = 1;
        }
        return;
    }

    uint8_t used_rep[MAXN] = {0};
    for (int v = 0; v < N; v++) {
        if (colors[v] != best_c) continue;
        uint8_t tr = ctx->twin_rep[v];
        if (used_rep[tr]) continue;
        used_rep[tr] = 1;

        uint8_t nc[MAXN];
        for (int x = 0; x < N; x++) {
            if (colors[x] > best_c) nc[x] = (uint8_t)(colors[x] + 1);
            else if (colors[x] == best_c && x != v) nc[x] = (uint8_t)(best_c + 1);
            else nc[x] = colors[x];
        }
        refine_colors(ctx, nc);
        can_dfs(ctx, nc);
    }
}

static void canonicalize_graph(int N, int m, const uint8_t *ea, const uint8_t *eb, const uint8_t *ec,
                               uint16_t out_canon[MAXE], uint64_t *out_hash) {
    CanCtx ctx;
    ctx.N = N; ctx.m = m;
    ctx.has_best = 0;
    for (int v = 0; v < N; v++) ctx.deg[v] = 0;
    for (int i = 0; i < m; i++) {
        uint8_t a = ea[i], b = eb[i], c = ec[i];
        ctx.ea[i] = a; ctx.eb[i] = b; ctx.ec[i] = c;
        int da = ctx.deg[a]++; ctx.inc_x[a][da] = b; ctx.inc_y[a][da] = c;
        int db = ctx.deg[b]++; ctx.inc_x[b][db] = a; ctx.inc_y[b][db] = c;
        int dc = ctx.deg[c]++; ctx.inc_x[c][dc] = a; ctx.inc_y[c][dc] = b;
    }
    /* Exact twin detection: vertices u, v whose transposition preserves the edge set identically. */
    uint32_t emasks[MAXE];
    for (int i = 0; i < m; i++) emasks[i] = (1U << ea[i]) | (1U << eb[i]) | (1U << ec[i]);
    for (int v = 0; v < N; v++) ctx.twin_rep[v] = (uint8_t)v;
    for (int u = 0; u < N; u++) {
        if (ctx.twin_rep[u] != u) continue;
        for (int v = u + 1; v < N; v++) {
            if (ctx.deg[u] != ctx.deg[v]) continue;
            int ok = 1;
            uint32_t uv = (1U << u) | (1U << v);
            for (int i = 0; i < m; i++) {
                uint32_t em = emasks[i];
                uint32_t muv = em & uv;
                if (muv == 0 || muv == uv) continue;
                uint32_t sw = em ^ uv;
                int found = 0;
                for (int j = 0; j < m; j++) {
                    if (emasks[j] == sw) { found = 1; break; }
                }
                if (!found) { ok = 0; break; }
            }
            if (ok) ctx.twin_rep[v] = (uint8_t)u;
        }
    }

    uint8_t colors[MAXN];
    memset(colors, 0, (size_t)N);
    refine_colors(&ctx, colors);
    can_dfs(&ctx, colors);
    memcpy(out_canon, ctx.best, (size_t)m * sizeof(uint16_t));
    *out_hash = hash_canon(N, m, out_canon);
}

static int ht_find(int N, int m, const uint16_t *canon, uint64_t hash) {
    int b = (int)(hash & HT_MASK);
    for (int id = ht_head[b]; id != -1; id = ht_next[id]) {
        if (rows[id].hash == hash && rows[id].N == N && rows[id].m == m &&
            memcmp(rows[id].canon, canon, (size_t)m * sizeof(uint16_t)) == 0) {
            return id;
        }
    }
    return -1;
}

/* Brute-force G_8^(3)-freeness & exact claims DFS (1..8 edge subsets with vc <= 10). */
static int g_m_cur;
static uint32_t g_edges[MAXE];
static uint8_t g_pair_c[MAXN][MAXN];
static int g_bad;
static int g_record_claims;

static void dfs_subsets(int idx, int ec, uint32_t vm) {
    if (g_bad) return;
    int vc = __builtin_popcount(vm);
    if (vc > 10) return;
    if (ec >= 1) {
        if (ec < 8) {
            if (vc <= ec + 1) { g_bad = 1; return; }
            if (g_record_claims && vc == ec + 2) {
                uint8_t bit = (uint8_t)(1U << (ec - 1));
                uint32_t m1 = vm;
                while (m1) {
                    int a = __builtin_ctz(m1); m1 &= m1 - 1;
                    uint32_t m2 = m1;
                    while (m2) {
                        int b = __builtin_ctz(m2); m2 &= m2 - 1;
                        g_pair_c[a][b] |= bit;
                    }
                }
            }
        } else {
            if (vc <= 10) { g_bad = 1; return; }
        }
    }
    if (ec == 8) return;
    for (int j = idx; j < g_m_cur; j++) {
        uint32_t nvm = vm | g_edges[j];
        if (__builtin_popcount(nvm) <= 10) {
            dfs_subsets(j + 1, ec + 1, nvm);
            if (g_bad) return;
        }
    }
}

static int join_has_8(int m1, int m2) {
    int c1 = (m1 << 1) | 1;
    int c2 = (m2 << 1) | 1;
    for (int i = 0; i <= 8; i++) {
        if (((c1 >> i) & 1) && ((c2 >> (8 - i)) & 1)) return 1;
    }
    return 0;
}

static void push_root(int mask, int cid, uint8_t u, uint8_t v) {
    if (mask_cnt[mask] >= mask_cap[mask]) {
        int nc = mask_cap[mask] ? mask_cap[mask] * 2 : 256;
        Root *nr = (Root*)realloc(mask_roots[mask], (size_t)nc * sizeof(Root));
        if (!nr) { fprintf(stderr, "ERROR: out of memory in push_root\n"); exit(2); }
        mask_roots[mask] = nr;
        mask_cap[mask] = nc;
    }
    mask_roots[mask][mask_cnt[mask]].cid = cid;
    mask_roots[mask][mask_cnt[mask]].u = u;
    mask_roots[mask][mask_cnt[mask]].v = v;
    mask_cnt[mask]++;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <clusters_C1_5683.txt>\n", argv[0]);
        return 1;
    }
    FILE *fp = fopen(argv[1], "r");
    if (!fp) { perror("fopen catalogue"); return 1; }
    for (int i = 0; i < HT_SIZE; i++) ht_head[i] = -1;

    char line[4096];
    int max_N = 0, max_m = 0, seed_id = -1;
    long long eligible_roots = 0;
    while (fgets(line, sizeof(line), fp)) {
        char *bar = strchr(line, '|');
        if (!bar) continue;
        *bar = 0;
        char *left = line, *right = bar + 1;
        if (n_rows >= MAXC) { fprintf(stderr, "ERROR: too many rows (> %d)\n", MAXC); fclose(fp); return 1; }
        Row *r = &rows[n_rows];
        char *tok = strtok(left, " \t\r\n");
        if (!tok) { fprintf(stderr, "Malformed row %d\n", n_rows); fclose(fp); return 1; }
        r->N = atoi(tok);
        tok = strtok(NULL, " \t\r\n");
        if (!tok) { fprintf(stderr, "Malformed row %d\n", n_rows); fclose(fp); return 1; }
        r->m = atoi(tok);
        if (r->N < 3 || r->N > MAXN || r->m < 1 || r->m > MAXE) {
            fprintf(stderr, "Out-of-range (N=%d, m=%d) on row %d\n", r->N, r->m, n_rows);
            fclose(fp);
            return 1;
        }
        int ei = 0;
        uint32_t supp = 0;
        tok = strtok(right, " \t\r\n");
        while (tok != NULL) {
            int a, b, c;
            if (sscanf(tok, "%d,%d,%d", &a, &b, &c) != 3 ||
                a < 0 || b < 0 || c < 0 || a >= r->N || b >= r->N || c >= r->N ||
                a == b || b == c || a == c || ei >= r->m) {
                fprintf(stderr, "Malformed edge on row %d\n", n_rows);
                fclose(fp);
                return 1;
            }
            uint32_t em = (1U << a) | (1U << b) | (1U << c);
            for (int k = 0; k < ei; k++) {
                if (r->edges[k] == em) {
                    fprintf(stderr, "Duplicate edge on row %d\n", n_rows);
                    fclose(fp);
                    return 1;
                }
            }
            r->ea[ei] = (uint8_t)a; r->eb[ei] = (uint8_t)b; r->ec[ei] = (uint8_t)c;
            r->edges[ei] = em;
            supp |= em;
            ei++;
            tok = strtok(NULL, " \t\r\n");
        }
        if (ei != r->m) { fprintf(stderr, "Edge count mismatch on row %d\n", n_rows); fclose(fp); return 1; }
        uint32_t full_supp = (r->N == 32) ? 0xFFFFFFFFU : ((1U << r->N) - 1U);
        if (supp != full_supp) {
            fprintf(stderr, "Isolated vertex on row %d\n", n_rows);
            fclose(fp);
            return 1;
        }

        /* Brute-force freeness + exact claims. */
        g_m_cur = r->m;
        memcpy(g_edges, r->edges, (size_t)r->m * sizeof(uint32_t));
        memset(g_pair_c, 0, sizeof(g_pair_c));
        g_bad = 0;
        g_record_claims = 1;
        dfs_subsets(0, 0, 0);
        if (g_bad) {
            fprintf(stderr, "Row %d is NOT G8-free!\n", n_rows);
            fclose(fp);
            return 1;
        }
        memcpy(r->pair_c, g_pair_c, sizeof(g_pair_c));

        /* Exact canonical form & duplicate isomorphism check. */
        canonicalize_graph(r->N, r->m, r->ea, r->eb, r->ec, r->canon, &r->hash);
        int dup = ht_find(r->N, r->m, r->canon, r->hash);
        if (dup >= 0) {
            fprintf(stderr, "ERROR: Row %d is isomorphic to row %d (duplicate isomorphism type)!\n", n_rows, dup);
            fclose(fp);
            return 1;
        }
        int b = (int)(r->hash & HT_MASK);
        ht_next[n_rows] = ht_head[b];
        ht_head[b] = n_rows;

        if (r->N > max_N) max_N = r->N;
        if (r->m > max_m) max_m = r->m;
        if (r->N == 3 && r->m == 1) seed_id = n_rows;

        for (int u = 0; u < r->N; u++) {
            for (int v = u + 1; v < r->N; v++) {
                int s = r->pair_c[u][v];
                if (s & 3) {
                    push_root(s, n_rows, (uint8_t)u, (uint8_t)v);
                    eligible_roots++;
                }
            }
        }
        n_rows++;
    }
    fclose(fp);

    if (n_rows != 5683 || max_N != 21 || max_m != 19 || seed_id < 0) {
        fprintf(stderr, "ERROR: Unexpected catalogue header stats: n_rows=%d max_N=%d max_m=%d seed=%d\n",
                n_rows, max_N, max_m, seed_id);
        return 1;
    }

    uint8_t ext_hit[MAXC] = {0};
    uint8_t int_hit[MAXC] = {0};
    long long unord_compat = 0, oriented_ext = 0;

    /* Exhaustive external gluing closure check (ZERO automorphism pruning!). */
    for (int m1 = 0; m1 < 128; m1++) {
        if ((m1 & 3) == 0 || mask_cnt[m1] == 0) continue;
        for (int m2 = m1; m2 < 128; m2++) {
            if ((m2 & 3) == 0 || mask_cnt[m2] == 0) continue;
            if (join_has_8(m1, m2)) continue;
            int n1 = mask_cnt[m1], n2 = mask_cnt[m2];
            for (int i = 0; i < n1; i++) {
                Root r1 = mask_roots[m1][i];
                const Row *A = &rows[r1.cid];
                int j_start = (m1 == m2) ? i : 0;
                for (int j = j_start; j < n2; j++) {
                    Root r2 = mask_roots[m2][j];
                    const Row *B = &rows[r2.cid];
                    unord_compat++;
                    int N_new = A->N + B->N - 2;
                    int m_new = A->m + B->m;
                    if (N_new > MAXN || m_new > MAXE) {
                        fprintf(stderr, "ERROR: External gluing exceeded MAXN/MAXE (%d,%d)\n", N_new, m_new);
                        return 1;
                    }
                    for (int flip = 0; flip < 2; flip++) {
                        oriented_ext++;
                        uint8_t u1 = flip ? r2.v : r2.u;
                        uint8_t v1 = flip ? r2.u : r2.v;
                        uint8_t mapB[MAXN];
                        int nxt = A->N;
                        for (int x = 0; x < B->N; x++) {
                            if (x == u1) mapB[x] = r1.u;
                            else if (x == v1) mapB[x] = r1.v;
                            else mapB[x] = (uint8_t)(nxt++);
                        }
                        uint8_t ea[MAXE], eb[MAXE], ec[MAXE];
                        for (int e = 0; e < A->m; e++) {
                            ea[e] = A->ea[e]; eb[e] = A->eb[e]; ec[e] = A->ec[e];
                        }
                        for (int e = 0; e < B->m; e++) {
                            ea[A->m + e] = mapB[B->ea[e]];
                            eb[A->m + e] = mapB[B->eb[e]];
                            ec[A->m + e] = mapB[B->ec[e]];
                        }
                        uint16_t canon[MAXE];
                        uint64_t h = 0;
                        canonicalize_graph(N_new, m_new, ea, eb, ec, canon, &h);
                        int tid = ht_find(N_new, m_new, canon, h);
                        if (tid < 0) {
                            fprintf(stderr, "ERROR: External gluing of rows (%d,%d) is MISSING from catalogue!\n",
                                    r1.cid, r2.cid);
                            return 1;
                        }
                        ext_hit[tid] = 1;
                    }
                }
            }
        }
    }

    /* Exhaustive internal gluing closure check (ZERO automorphism pruning!). */
    long long zero_roots = 0, valid_int = 0;
    for (int id = 0; id < n_rows; id++) {
        const Row *A = &rows[id];
        for (int u = 0; u < A->N; u++) {
            for (int v = u + 1; v < A->N; v++) {
                if (A->pair_c[u][v] != 0) continue;
                zero_roots++;
                int N_new = A->N - 1;
                uint8_t mp[MAXN];
                int nxt = 0;
                for (int x = 0; x < A->N; x++) {
                    if (x == v) continue;
                    mp[x] = (uint8_t)(nxt++);
                }
                mp[v] = mp[u];
                uint8_t ea[MAXE], eb[MAXE], ec[MAXE];
                uint32_t qedges[MAXE];
                int ok = 1;
                for (int e = 0; e < A->m; e++) {
                    uint8_t a = mp[A->ea[e]], b = mp[A->eb[e]], c = mp[A->ec[e]];
                    if (a == b || b == c || a == c) { ok = 0; break; }
                    uint32_t em = (1U << a) | (1U << b) | (1U << c);
                    for (int k = 0; k < e; k++) {
                        if (qedges[k] == em) { ok = 0; break; }
                    }
                    if (!ok) break;
                    ea[e] = a; eb[e] = b; ec[e] = c; qedges[e] = em;
                }
                if (!ok) continue;

                g_m_cur = A->m;
                memcpy(g_edges, qedges, (size_t)A->m * sizeof(uint32_t));
                g_bad = 0;
                g_record_claims = 0;
                dfs_subsets(0, 0, 0);
                if (g_bad) continue;

                valid_int++;
                uint16_t canon[MAXE];
                uint64_t h = 0;
                canonicalize_graph(N_new, A->m, ea, eb, ec, canon, &h);
                int tid = ht_find(N_new, A->m, canon, h);
                if (tid < 0) {
                    fprintf(stderr, "ERROR: Internal gluing of row %d (%d=%d) is MISSING from catalogue!\n", id, u, v);
                    return 1;
                }
                int_hit[tid] = 1;
            }
        }
    }

    int n_ext = 0, n_int = 0, n_both = 0, n_unreached = 0;
    for (int id = 0; id < n_rows; id++) {
        if (ext_hit[id]) n_ext++;
        if (int_hit[id]) n_int++;
        if (ext_hit[id] && int_hit[id]) n_both++;
        if (id != seed_id && !ext_hit[id] && !int_hit[id]) n_unreached++;
    }

    if (eligible_roots != 208579 || unord_compat != 57701 || oriented_ext != 115402 ||
        zero_roots != 142239 || valid_int != 2058 ||
        n_ext != 5561 || n_int != 505 || n_both != 384 || n_unreached != 0 ||
        (1 + n_ext + n_int - n_both) != 5683) {
        fprintf(stderr,
                "ERROR: Closure/generation count mismatch! elig=%lld unord=%lld ext_orient=%lld "
                "zero=%lld valid_int=%lld n_ext=%d n_int=%d n_both=%d unreached=%d\n",
                eligible_roots, unord_compat, oriented_ext, zero_roots, valid_int,
                n_ext, n_int, n_both, n_unreached);
        return 1;
    }

    for (int s = 0; s < 128; s++) free(mask_roots[s]);

    printf("[INDEPENDENT CLOSURE & GENERATION AUDIT PASSED] %d pairwise non-isomorphic rows (max N=%d, max m=%d); "
           "all %lld oriented external gluings (%lld unordered pairs -> %d types) and all %lld valid internal gluings "
           "(from %lld zero-claim roots -> %d types, %d common; 1+%d+%d-%d=%d) land inside C1 with 0 unreached rows.\n",
           n_rows, max_N, max_m, oriented_ext, unord_compat, n_ext, valid_int, zero_roots, n_int, n_both,
           n_ext, n_int, n_both, n_rows);
    return 0;
}
