#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* Completely independent brute-force auditor for ALL 5,683 clusters in clusters_C1_5683.txt:
 * For EVERY cluster (N, m, edges):
 *   1. Exhaustively checks ALL subsets of 1..8 edges (using fast DFS with vc <= 10 pruning)
 *      to verify G_8^(3)-freeness (NO l edges on <= l+1 verts for 1<=l<=7, NO 8 edges on <= 10 verts).
 *   2. Recomputes C_F^{<8}(uv) FROM SCRATCH for every pair uv, and asserts 100% EXACT equality
 *      with the claim histogram in clusters_C1_5683.txt.
 *   3. Verifies sum_{uv} W1[C_F^{<8}(uv)] >= (8 * m * 144) / 3 = 384 * m in 100% exact integer arithmetic.
 */

static int m_cur, N_cur;
static uint32_t edges[64];
static uint16_t pair_c[32][32];
static int bad_g8 = 0;

static void dfs_all_subsets(int idx, int ec, uint32_t vm) {
    if (bad_g8) return;
    int vc = __builtin_popcount(vm);
    if (vc > 10) return; /* Any subset of <= 8 edges on <= 10 verts has <= 10 verts at every prefix. */
    if (ec >= 1) {
        if (ec < 8) {
            if (vc <= ec + 1) { bad_g8 = 1; return; }
            if (vc == ec + 2) {
                uint16_t bit = (uint16_t)(1U << (ec - 1));
                uint32_t m1 = vm;
                while (m1) {
                    int a = __builtin_ctz(m1); m1 &= m1 - 1;
                    uint32_t m2 = m1;
                    while (m2) {
                        int b = __builtin_ctz(m2); m2 &= m2 - 1;
                        pair_c[a][b] |= bit;
                    }
                }
            }
        } else { /* ec == 8 */
            if (vc <= 10) { bad_g8 = 1; return; }
        }
    }
    if (ec == 8) return;
    for (int j = idx; j < m_cur; j++) {
        uint32_t nvm = vm | edges[j];
        if (__builtin_popcount(nvm) <= 10) {
            dfs_all_subsets(j + 1, ec + 1, nvm);
            if (bad_g8) return;
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <clusters_C1_5683.txt> <w1_num_144.txt>\n", argv[0]);
        return 1;
    }
    FILE *fp = fopen(argv[1], "r");
    if (!fp) { perror("fopen clusters"); return 1; }
    int W1[128];
    FILE *fw = fopen(argv[2], "r");
    if (!fw) { perror("fopen weights"); fclose(fp); return 1; }
    for (int i = 0; i < 128; i++) {
        if (fscanf(fw, "%d", &W1[i]) != 1) {
            fprintf(stderr, "Bad W1 at index %d\n", i);
            fclose(fw);
            fclose(fp);
            return 1;
        }
    }
    fclose(fw);

    char line[4096];
    int total = 0, tight_cnt = 0;
    while (fgets(line, sizeof(line), fp)) {
        char *bar = strchr(line, '|');
        if (!bar) continue;
        *bar = 0;
        char *left = line, *right = bar + 1;
        int file_cnt[128] = {0};
        char *tok = strtok(left, " \t\r\n");
        N_cur = atoi(tok);
        tok = strtok(NULL, " \t\r\n");
        m_cur = atoi(tok);
        while ((tok = strtok(NULL, " \t\r\n")) != NULL) {
            int s, c;
            if (sscanf(tok, "%d:%d", &s, &c) != 2 || s < 0 || s >= 128) {
                fprintf(stderr, "Malformed histogram entry on cluster %d\n", total);
                fclose(fp);
                return 1;
            }
            file_cnt[s] = c;
        }
        int ei = 0;
        tok = strtok(right, " \t\r\n");
        while (tok != NULL) {
            int a, b, c;
            if (sscanf(tok, "%d,%d,%d", &a, &b, &c) != 3 ||
                a < 0 || b < 0 || c < 0 || a >= N_cur || b >= N_cur || c >= N_cur ||
                a == b || b == c || a == c || ei >= 64) {
                fprintf(stderr, "Malformed edge on cluster %d\n", total);
                fclose(fp);
                return 1;
            }
            edges[ei++] = (1U << a) | (1U << b) | (1U << c);
            tok = strtok(NULL, " \t\r\n");
        }
        if (ei != m_cur) {
            fprintf(stderr, "Edge count mismatch on cluster %d!\n", total);
            fclose(fp);
            return 1;
        }
        memset(pair_c, 0, sizeof(pair_c));
        bad_g8 = 0;
        dfs_all_subsets(0, 0, 0);
        if (bad_g8) {
            fprintf(stderr, "Cluster %d NOT G8-free!\n", total);
            fclose(fp);
            return 1;
        }

        int bf_cnt[128] = {0};
        long long wsum = 0;
        for (int a = 0; a < N_cur; a++) {
            for (int b = a + 1; b < N_cur; b++) {
                int s = pair_c[a][b];
                bf_cnt[s]++;
                wsum += W1[s];
            }
        }
        for (int s = 0; s < 128; s++) {
            if (bf_cnt[s] != file_cnt[s]) {
                fprintf(stderr, "Cluster %d claim mismatch at mask %d: bf=%d file=%d\n",
                        total, s, bf_cnt[s], file_cnt[s]);
                fclose(fp);
                return 1;
            }
        }
        long long req = 384LL * m_cur; /* (8/3) * 144 * m = 384 * m */
        if (wsum < req) {
            fprintf(stderr, "Cluster %d FAILS W1 bound: %lld < %lld\n", total, wsum, req);
            fclose(fp);
            return 1;
        }
        if (wsum == req) tight_cnt++;
        total++;
    }
    fclose(fp);
    printf("[INDEPENDENT BRUTE-FORCE C AUDIT PASSED] Checked ALL %d clusters (100%% G8-free, 100%% exact claims, 100%% W1 >= 384*m = (8/3)*144*m; %d tight clusters)\n", total, tight_cnt);
    return 0;
}
