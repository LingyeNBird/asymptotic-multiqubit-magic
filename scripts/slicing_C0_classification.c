/*
 * stage17_probe4_C0_classification.c
 *
 * Inspect the exact algebraic structure of C = 0 Pauli-support-disjoint pure-state pairs
 * (|phi+>, |phi->) minimizing F_m(phi+) + F_m(phi-) subject to C(phi+, phi-) = 0!
 *
 * Also check the exact n=8 Kerdock-sliced J_7 value using the 9-block (3+5 / 4+4) construction.
 *
 * Compile: gcc -O3 -march=native -fopenmp -o idea/stage17_probe4 idea/stage17_probe4_C0_classification.c -lm
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
#include <omp.h>

typedef struct { uint64_t s; } rng_t;
static inline uint64_t rng_next(rng_t *r) {
    uint64_t x = r->s;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    r->s = x;
    return x * 2685821657736338717ULL;
}
static inline double rng_u01(rng_t *r) {
    return (rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}
static inline double rng_norm(rng_t *r) {
    double u1 = rng_u01(r); if (u1 < 1e-15) u1 = 1e-15;
    return sqrt(-2.0 * log(u1)) * cos(6.2831853071795864769 * rng_u01(r));
}
static inline int parity_u(unsigned x) { return __builtin_parity(x); }

static void fwht(double *a, int D) {
    for (int len = 1; len < D; len <<= 1) {
        for (int i = 0; i < D; i += (len << 1)) {
            for (int j = 0; j < len; j++) {
                double u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
        }
    }
}

static void compute_pauli_c(int D, const double *re, const double *im, double *c,
                            double *buf_re, double *buf_im) {
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) {
            int xa = x ^ a;
            buf_re[x] = re[x] * re[xa] + im[x] * im[xa];
            buf_im[x] = re[x] * im[xa] - im[x] * re[xa];
        }
        fwht(buf_re, D); fwht(buf_im, D);
        double *row = c + (size_t)a * D;
        for (int b = 0; b < D; b++)
            row[b] = parity_u(a & b) ? -buf_im[b] : buf_re[b];
    }
}

static void apply_pauli_lincomb(int D, const double *w,
                                const double *re, const double *im,
                                double *out_re, double *out_im,
                                double *buf_re, double *buf_im) {
    memset(out_re, 0, sizeof(double) * D);
    memset(out_im, 0, sizeof(double) * D);
    for (int a = 0; a < D; a++) {
        const double *row = w + (size_t)a * D;
        for (int b = 0; b < D; b++) {
            if (parity_u(a & b)) { buf_re[b] = 0.0; buf_im[b] = row[b]; }
            else                 { buf_re[b] = row[b]; buf_im[b] = 0.0; }
        }
        fwht(buf_re, D); fwht(buf_im, D);
        for (int x = 0; x < D; x++) {
            int xa = x ^ a;
            double fr = buf_re[x], fi = buf_im[x];
            out_re[x] += fr * re[xa] - fi * im[xa];
            out_im[x] += fr * im[xa] + fi * re[xa];
        }
    }
}

static void normalize_state(int D, double *re, double *im) {
    double s = 0;
    for (int x = 0; x < D; x++) s += re[x]*re[x] + im[x]*im[x];
    double inv = 1.0 / sqrt(s);
    for (int x = 0; x < D; x++) { re[x] *= inv; im[x] *= inv; }
}

static void random_haar(rng_t *r, int D, double *re, double *im) {
    for (int x = 0; x < D; x++) { re[x] = rng_norm(r); im[x] = rng_norm(r); }
    normalize_state(D, re, im);
}

static double optimize_pair_ab(int D, double a_p, double a_q, double b_g,
                               double *pr, double *pi, double *qr, double *qi,
                               int max_iter) {
    int N = D * D;
    double *cp = malloc(sizeof(double)*N), *cq = malloc(sizeof(double)*N);
    double *wp = malloc(sizeof(double)*N), *wq = malloc(sizeof(double)*N);
    double *gpr = malloc(sizeof(double)*D), *gpi = malloc(sizeof(double)*D);
    double *gqr = malloc(sizeof(double)*D), *gqi = malloc(sizeof(double)*D);
    double *npr = malloc(sizeof(double)*D), *npi = malloc(sizeof(double)*D);
    double *nqr = malloc(sizeof(double)*D), *nqi = malloc(sizeof(double)*D);
    double *ppr = malloc(sizeof(double)*D), *ppi = malloc(sizeof(double)*D);
    double *pqr = malloc(sizeof(double)*D), *pqi = malloc(sizeof(double)*D);
    double *pgpr = malloc(sizeof(double)*D), *pgpi = malloc(sizeof(double)*D);
    double *pgqr = malloc(sizeof(double)*D), *pgqi = malloc(sizeof(double)*D);
    double *bf1 = malloc(sizeof(double)*D), *bf2 = malloc(sizeof(double)*D);

    double step = 0.2, fval = 1e30; int has_prev = 0;
    for (int it = 0; it < max_iter; it++) {
        compute_pauli_c(D, pr, pi, cp, bf1, bf2);
        compute_pauli_c(D, qr, qi, cq, bf1, bf2);
        double Fp = 0, Fq = 0, G = 0;
        for (int r = 0; r < N; r++) {
            double p = cp[r], q = cq[r], p2 = p*p, q2 = q*q;
            Fp += p2*p2; Fq += q2*q2; G += p2*q2;
            wp[r] = 4.0*a_p*p*p2 + 2.0*b_g*p*q2;
            wq[r] = 4.0*a_q*q*q2 + 2.0*b_g*q*p2;
        }
        fval = a_p*Fp + a_q*Fq + b_g*G;
        apply_pauli_lincomb(D, wp, pr, pi, gpr, gpi, bf1, bf2);
        apply_pauli_lincomb(D, wq, qr, qi, gqr, gqi, bf1, bf2);

        double dp = 0, dq = 0;
        for (int x = 0; x < D; x++) {
            dp += pr[x]*gpr[x] + pi[x]*gpi[x];
            dq += qr[x]*gqr[x] + qi[x]*gqi[x];
        }
        double gnorm2 = 0;
        for (int x = 0; x < D; x++) {
            gpr[x] = 2.0*(gpr[x]-dp*pr[x]); gpi[x] = 2.0*(gpi[x]-dp*pi[x]);
            gqr[x] = 2.0*(gqr[x]-dq*qr[x]); gqi[x] = 2.0*(gqi[x]-dq*qi[x]);
            gnorm2 += gpr[x]*gpr[x] + gpi[x]*gpi[x] + gqr[x]*gqr[x] + gqi[x]*gqi[x];
        }
        if (gnorm2 < 1e-26) break;
        if (has_prev) {
            double ss = 0, sy = 0;
            for (int x = 0; x < D; x++) {
                double dpr = pr[x]-ppr[x], dpi = pi[x]-ppi[x];
                double dqr = qr[x]-pqr[x], dqi = qi[x]-pqi[x];
                ss += dpr*dpr + dpi*dpi + dqr*dqr + dqi*dqi;
                sy += dpr*(gpr[x]-pgpr[x]) + dpi*(gpi[x]-pgpi[x])
                    + dqr*(gqr[x]-pgqr[x]) + dqi*(gqi[x]-pgqi[x]);
            }
            if (sy > 1e-22) { step = ss/sy; if (step > 5.0) step = 5.0; if (step < 1e-6) step = 1e-6; }
            else step = 0.2;
        }
        memcpy(ppr, pr, sizeof(double)*D); memcpy(ppi, pi, sizeof(double)*D);
        memcpy(pqr, qr, sizeof(double)*D); memcpy(pqi, qi, sizeof(double)*D);
        memcpy(pgpr, gpr, sizeof(double)*D); memcpy(pgpi, gpi, sizeof(double)*D);
        memcpy(pgqr, gqr, sizeof(double)*D); memcpy(pgqi, gqi, sizeof(double)*D);
        has_prev = 1;
        double cs = step; int acc = 0;
        for (int ls = 0; ls < 18; ls++) {
            for (int x = 0; x < D; x++) {
                npr[x] = pr[x]-cs*gpr[x]; npi[x] = pi[x]-cs*gpi[x];
                nqr[x] = qr[x]-cs*gqr[x]; nqi[x] = qi[x]-cs*gqi[x];
            }
            normalize_state(D, npr, npi); normalize_state(D, nqr, nqi);
            compute_pauli_c(D, npr, npi, cp, bf1, bf2);
            compute_pauli_c(D, nqr, nqi, cq, bf1, bf2);
            double nFp = 0, nFq = 0, nG = 0;
            for (int r = 0; r < N; r++) {
                double p2 = cp[r]*cp[r], q2 = cq[r]*cq[r];
                nFp += p2*p2; nFq += q2*q2; nG += p2*q2;
            }
            double nf = a_p*nFp + a_q*nFq + b_g*nG;
            if (nf <= fval - 1e-4*cs*gnorm2) {
                memcpy(pr, npr, sizeof(double)*D); memcpy(pi, npi, sizeof(double)*D);
                memcpy(qr, nqr, sizeof(double)*D); memcpy(qi, nqi, sizeof(double)*D);
                fval = nf; acc = 1; break;
            }
            cs *= 0.4;
        }
        if (!acc) { if (step < 1e-8) break; step *= 0.25; has_prev = 0; }
    }
    free(cp); free(cq); free(wp); free(wq);
    free(gpr); free(gpi); free(gqr); free(gqi);
    free(npr); free(npi); free(nqr); free(nqi);
    free(ppr); free(ppi); free(pqr); free(pqi);
    free(pgpr); free(pgpi); free(pgqr); free(pgqi);
    free(bf1); free(bf2);
    return fval;
}

static int cmp_dbl(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da < db) ? -1 : (da > db ? 1 : 0);
}

/* Check if subset S (as boolean array on 0..N-1 with S[0]=1) is closed under XOR (a linear subspace!),
 * and compute stabilizer group sizes (|c_r| == 1)! */
static void analyze_C0_pair(int m, const double *pr, const double *pi,
                            const double *qr, const double *qi) {
    int D = 1 << m, N = D * D;
    double *cp = malloc(sizeof(double)*N), *cq = malloc(sizeof(double)*N);
    double *bf1 = malloc(sizeof(double)*D), *bf2 = malloc(sizeof(double)*D);
    compute_pauli_c(D, pr, pi, cp, bf1, bf2);
    compute_pauli_c(D, qr, qi, cq, bf1, bf2);

    double Fp = 0, Fq = 0, G = 0;
    int stab_p = 0, stab_q = 0, nz_p = 0, nz_q = 0, both_nz = 0, both_zero = 0;
    double *sp = malloc(sizeof(double)*N), *sq = malloc(sizeof(double)*N);
    for (int r = 0; r < N; r++) {
        double p2 = cp[r]*cp[r], q2 = cq[r]*cq[r];
        Fp += p2*p2; Fq += q2*q2; G += p2*q2;
        sp[r] = p2; sq[r] = q2;
        if (r > 0) {
            if (p2 > 0.99) stab_p++;
            if (q2 > 0.99) stab_q++;
            int ip = (p2 > 1e-4), iq = (q2 > 1e-4);
            if (ip) nz_p++;
            if (iq) nz_q++;
            if (ip && iq) both_nz++;
            if (!ip && !iq) both_zero++;
        }
    }
    /* Check if support S_+ U {0} or S_- U {0} is a linear subspace! */
    int p_sub = 1, q_sub = 1;
    int *in_p = calloc(N, sizeof(int)), *in_q = calloc(N, sizeof(int));
    in_p[0] = 1; in_q[0] = 1;
    for (int r = 1; r < N; r++) {
        if (cp[r]*cp[r] > 1e-4) in_p[r] = 1;
        if (cq[r]*cq[r] > 1e-4) in_q[r] = 1;
    }
    int p_comm_pairs = 0, q_comm_pairs = 0;
    if (N <= 1024) {
        for (int r1 = 1; r1 < N; r1++) if (in_p[r1]) {
            for (int r2 = r1 + 1; r2 < N; r2++) if (in_p[r2]) {
                if (!in_p[r1 ^ r2]) p_sub = 0;
                int a1 = r1 >> m, b1 = r1 & (D - 1), a2 = r2 >> m, b2 = r2 & (D - 1);
                if (parity_u((a1 & b2) ^ (b1 & a2)) == 0) p_comm_pairs++;
            }
        }
        for (int r1 = 1; r1 < N; r1++) if (in_q[r1]) {
            for (int r2 = r1 + 1; r2 < N; r2++) if (in_q[r2]) {
                if (!in_q[r1 ^ r2]) q_sub = 0;
                int a1 = r1 >> m, b1 = r1 & (D - 1), a2 = r2 >> m, b2 = r2 & (D - 1);
                if (parity_u((a1 & b2) ^ (b1 & a2)) == 0) q_comm_pairs++;
            }
        }
    } else { p_sub = -1; q_sub = -1; }

    /* Print distinct nonzero c_r^2 spectrum (grouped within 1e-3) */
    qsort(sp + 1, N - 1, sizeof(double), cmp_dbl);
    qsort(sq + 1, N - 1, sizeof(double), cmp_dbl);
    printf("m=%d (D=%2d): F+=%.6f F-=%.6f (sum=%.6f) | C=%.2e | J=%.6f\n",
           m, D, Fp, Fq, Fp + Fq, G - 1.0, 0.125*(Fp + Fq) + 1.25*G);
    printf("  |S+|=%d (stab=%d, sub=%d), |S-|=%d (stab=%d, sub=%d), |both_nz|=%d, |both_0|=%d\n",
           nz_p, stab_p, p_sub, nz_q, stab_q, q_sub, both_nz, both_zero);
    printf("  spec(c+^2): ");
    int i = 1;
    while (i < N) {
        double v = sp[i]; int cnt = 0;
        while (i < N && fabs(sp[i] - v) < 2e-3) { cnt++; i++; }
        if (cnt > 0 && (v > 1e-4 || cnt > 0)) printf("%.4f(x%d) ", v, cnt);
    }
    printf("\n  spec(c-^2): ");
    i = 1;
    while (i < N) {
        double v = sq[i]; int cnt = 0;
        while (i < N && fabs(sq[i] - v) < 2e-3) { cnt++; i++; }
        printf("%.4f(x%d) ", v, cnt);
    }
    printf("\n");
    free(cp); free(cq); free(bf1); free(bf2); free(sp); free(sq); free(in_p); free(in_q);
}

int main(void) {
    printf("=== PART 1: EXACT C = 0 DISJOINT-SUPPORT MINIMIZERS (m = 2..5) ===\n");
    for (int m = 2; m <= 5; m++) {
        int D = 1 << m;
        int nr = (m <= 4) ? 40 : 24;
        double best_obj = 1e30;
        double *bpr = malloc(sizeof(double)*D), *bpi = malloc(sizeof(double)*D);
        double *bqr = malloc(sizeof(double)*D), *bqi = malloc(sizeof(double)*D);
        #pragma omp parallel
        {
            double lo = 1e30;
            double *pr = malloc(sizeof(double)*D), *pi = malloc(sizeof(double)*D);
            double *qr = malloc(sizeof(double)*D), *qi = malloc(sizeof(double)*D);
            double *lpr = malloc(sizeof(double)*D), *lpi = malloc(sizeof(double)*D);
            double *lqr = malloc(sizeof(double)*D), *lqi = malloc(sizeof(double)*D);
            #pragma omp for schedule(dynamic)
            for (int t = 0; t < nr; t++) {
                rng_t rng = { 0x55aa55aa12345678ULL ^ ((uint64_t)(m*1000 + t + 1) * 0x9e3779b97f4a7c15ULL) };
                random_haar(&rng, D, pr, pi); random_haar(&rng, D, qr, qi);
                /* Stage 1: lam = 0.01 (strong C=0 penalty), Stage 2: lam = 0.001 polish */
                optimize_pair_ab(D, 0.01, 0.01, 1.0, pr, pi, qr, qi, 500);
                double v = optimize_pair_ab(D, 0.001, 0.001, 1.0, pr, pi, qr, qi, 600);
                if (v < lo) {
                    lo = v;
                    memcpy(lpr, pr, sizeof(double)*D); memcpy(lpi, pi, sizeof(double)*D);
                    memcpy(lqr, qr, sizeof(double)*D); memcpy(lqi, qi, sizeof(double)*D);
                }
            }
            #pragma omp critical
            {
                if (lo < best_obj) {
                    best_obj = lo;
                    memcpy(bpr, lpr, sizeof(double)*D); memcpy(bpi, lpi, sizeof(double)*D);
                    memcpy(bqr, lqr, sizeof(double)*D); memcpy(bqi, lqi, sizeof(double)*D);
                }
            }
            free(pr); free(pi); free(qr); free(qi); free(lpr); free(lpi); free(lqr); free(lqi);
        }
        analyze_C0_pair(m, bpr, bpi, bqr, bqi);
        free(bpr); free(bpi); free(bqr); free(bqi);
    }

    printf("\n=== PART 2: TEST EXACT 9-BLOCK KERDOCK n=8 (m=7) SLICE ===\n");
    /* Construct 4-qubit CCKS Kerdock real MUB set (8 quadratic phase states + |0000> = 9 blocks)
     * in 4+4 qubit tensor decomposition! Actually we know from Stage 14 that n=8 seed 0 had
     * 8 blocks on 4 qubits (3+5 or 4+4). Even simpler: test 9-block (4+4) Kerdock state:
     * |psi> = sum_{y in 0..8} c_y |y> (x) |mu_y> where mu_y are 9 real MUBs on 4 qubits,
     * and slice on the 4-qubit index bit 0!
     * Wait: first check exact m=4 Kerdock real MUBs: diagonal (1,1,0,0) -> symmetric matrices with
     * pairwise invertible differences on GF(2)^4 (dim 4, 8 symmetric binary matrices with same diag)!
     */
    {
        /* Build 4-qubit Kerdock set via Stage 13/14 exact alternating matrices on F_2^4:
         * On F_2^4 (GF(16), poly x^4+x+1 = 0x13), Tr(s * x^3) has alternating bilinear form
         * B_s(x, y) = Tr(s * (x^2 y + x y^2)) which is invertible for ALL s != 0 in GF(16) (Wait: for m=4,
         * x^2 y + x y^2 = xy(x+y) is degenerate on F_4; Kerdock set of size 8 on F_2^4 exists via
         * symplectic spread of F_2^4 = 5 Lagrangians -> Wait: max invertible alternating matrices on F_2^4 is 2^3 = 8!
         * Let's find 8 pairwise-invertible 4x4 alternating matrices (including 0) by greedy/exact search in 0.001s! */
        unsigned mats[64]; int nm = 0;
        /* An alternating 4x4 binary matrix has 6 upper-triangular bits */
        for (int mask = 0; mask < 64; mask++) {
            int M[4][4] = {{0}};
            int bit = 0;
            for (int i = 0; i < 4; i++)
                for (int j = i + 1; j < 4; j++) {
                    int v = (mask >> bit++) & 1;
                    M[i][j] = M[j][i] = v;
                }
            /* Check Pfaffian (det != 0 mod 2): Pf = M01*M23 ^ M02*M13 ^ M03*M12 */
            int pf = (M[0][1]&M[2][3]) ^ (M[0][2]&M[1][3]) ^ (M[0][3]&M[1][2]);
            if (mask == 0 || pf == 1) mats[nm++] = mask;
        }
        /* Find clique of size 8 (where mask_a ^ mask_b is invertible for all a != b) */
        unsigned clique[8]; clique[0] = 0;
        int found = 0;
        /* Backtrack */
        int idx[8] = {0};
        for (int a = 1; a < nm && !found; a++) {
            clique[1] = mats[a];
            for (int b = a+1; b < nm && !found; b++) {
                int ab = mats[a] ^ mats[b];
                int pf = ((ab>>0)&1)&((ab>>5)&1) ^ ((ab>>1)&1)&((ab>>4)&1) ^ ((ab>>2)&1)&((ab>>3)&1);
                if (!pf) continue;
                clique[2] = mats[b];
                /* Collect all candidates compatible with clique[0..2] */
                unsigned cand[32]; int nc = 0;
                for (int c = b+1; c < nm; c++) {
                    int ok = 1;
                    for (int k = 1; k < 3; k++) {
                        int d = mats[c] ^ clique[k];
                        int p = ((d>>0)&1)&((d>>5)&1) ^ ((d>>1)&1)&((d>>4)&1) ^ ((d>>2)&1)&((d>>3)&1);
                        if (!p) { ok = 0; break; }
                    }
                    if (ok) cand[nc++] = mats[c];
                }
                /* Find size-5 clique inside cand */
                for (int i0 = 0; i0 < nc && !found; i0++)
                for (int i1 = i0+1; i1 < nc && !found; i1++) {
                    int d01 = cand[i0]^cand[i1];
                    if (!(((d01>>0)&1)&((d01>>5)&1) ^ ((d01>>1)&1)&((d01>>4)&1) ^ ((d01>>2)&1)&((d01>>3)&1))) continue;
                    for (int i2 = i1+1; i2 < nc && !found; i2++) {
                        int d02=cand[i0]^cand[i2], d12=cand[i1]^cand[i2];
                        if (!(((d02>>0)&1)&((d02>>5)&1) ^ ((d02>>1)&1)&((d02>>4)&1) ^ ((d02>>2)&1)&((d02>>3)&1))) continue;
                        if (!(((d12>>0)&1)&((d12>>5)&1) ^ ((d12>>1)&1)&((d12>>4)&1) ^ ((d12>>2)&1)&((d12>>3)&1))) continue;
                        for (int i3 = i2+1; i3 < nc && !found; i3++) {
                            int ok = 1;
                            unsigned t3[3] = {cand[i0], cand[i1], cand[i2]};
                            for (int k=0;k<3;k++){int d=t3[k]^cand[i3]; if(!(((d>>0)&1)&((d>>5)&1)^((d>>1)&1)&((d>>4)&1)^((d>>2)&1)&((d>>3)&1)))ok=0;}
                            if (!ok) continue;
                            for (int i4 = i3+1; i4 < nc && !found; i4++) {
                                ok = 1;
                                unsigned t4[4] = {cand[i0], cand[i1], cand[i2], cand[i3]};
                                for (int k=0;k<4;k++){int d=t4[k]^cand[i4]; if(!(((d>>0)&1)&((d>>5)&1)^((d>>1)&1)&((d>>4)&1)^((d>>2)&1)&((d>>3)&1)))ok=0;}
                                if (ok) {
                                    clique[3]=cand[i0]; clique[4]=cand[i1]; clique[5]=cand[i2];
                                    clique[6]=cand[i3]; clique[7]=cand[i4];
                                    found = 1;
                                }
                            }
                        }
                    }
                }
            }
        }
        (void)idx;
        printf("Found 4-qubit Kerdock clique of size 8: %d\n", found);
        if (found) {
            /* Build n=8 9-block Kerdock state: 8 blocks on y=0..7 with phase (-1)^{q_y(x)} (and diag=(1,1,0,0) -> i^{x0+x1}),
             * plus block y=8 = |0000>, weight tuned! Slice on bit 7 (MSB of y) -> two 7-qubit states! */
            int d8 = 256, D7 = 128;
            double *re8 = calloc(d8, sizeof(double)), *im8 = calloc(d8, sizeof(double));
            /* Equal weights on 8 Kerdock blocks + 1 comp basis block at y=8 */
            for (int y = 0; y < 8; y++) {
                unsigned mask = clique[y];
                int M[4][4] = {{0}}, bit = 0;
                for (int i=0;i<4;i++) for (int j=i+1;j<4;j++) M[i][j] = (mask >> bit++) & 1;
                for (int x = 0; x < 16; x++) {
                    int ph = ((x>>0)&1) + ((x>>1)&1); /* i^{x0+x1} */
                    for (int i=0;i<4;i++) for (int j=i+1;j<4;j++)
                        if (M[i][j] && ((x>>i)&1) && ((x>>j)&1)) ph += 2;
                    ph &= 3;
                    int idx8 = (y << 4) | x;
                    double a = 0.25; /* 1/sqrt(16) */
                    if (ph==0) re8[idx8]=a; else if (ph==1) im8[idx8]=a;
                    else if (ph==2) re8[idx8]=-a; else im8[idx8]=-a;
                }
            }
            /* Block y=8: |0000> with weight 1 (same norm as each block) */
            re8[(8 << 4) | 0] = 1.0;
            normalize_state(d8, re8, im8);
            double *c8 = malloc(sizeof(double)*d8*d8), *bf1 = malloc(sizeof(double)*d8), *bf2 = malloc(sizeof(double)*d8);
            compute_pauli_c(d8, re8, im8, c8, bf1, bf2);
            double F8_raw = 0; for (int r = 0; r < d8*d8; r++) { double v=c8[r]; F8_raw += v*v*v*v; }
            /* Slice on bit 4 (LSB of y: y even vs y odd -> 5 blocks vs 4 blocks, near 50/50!) */
            double *pr = malloc(sizeof(double)*D7), *pi = malloc(sizeof(double)*D7);
            double *qr = malloc(sizeof(double)*D7), *qi = malloc(sizeof(double)*D7);
            int ip = 0, iq = 0;
            for (int idx8 = 0; idx8 < d8; idx8++) {
                if (!((idx8 >> 4) & 1)) { pr[ip]=re8[idx8]; pi[ip]=im8[idx8]; ip++; }
                else                    { qr[iq]=re8[idx8]; qi[iq]=im8[idx8]; iq++; }
            }
            normalize_state(D7, pr, pi); normalize_state(D7, qr, qi);
            double *cp = malloc(sizeof(double)*D7*D7), *cq = malloc(sizeof(double)*D7*D7);
            compute_pauli_c(D7, pr, pi, cp, bf1, bf2);
            compute_pauli_c(D7, qr, qi, cq, bf1, bf2);
            double Fp=0, Fq=0, G=0;
            for (int r = 0; r < D7*D7; r++) { double p2=cp[r]*cp[r], q2=cq[r]*cq[r]; Fp+=p2*p2; Fq+=q2*q2; G+=p2*q2; }
            printf("  9-block Kerdock raw: F_8=%.5f | y-LSB slice J_7=%.5f (F+=%.4f F-=%.4f C=%.4f)\n",
                   F8_raw, 0.125*(Fp+Fq)+1.25*G, Fp, Fq, G-1.0);
            /* Polish J_7 from this Kerdock slice with 600 iters! */
            double J7_pol = optimize_pair_ab(D7, 0.125, 0.125, 1.25, pr, pi, qr, qi, 600);
            compute_pauli_c(D7, pr, pi, cp, bf1, bf2);
            compute_pauli_c(D7, qr, qi, cq, bf1, bf2);
            Fp=0; Fq=0; G=0;
            for (int r = 0; r < D7*D7; r++) { double p2=cp[r]*cp[r], q2=cq[r]*cq[r]; Fp+=p2*p2; Fq+=q2*q2; G+=p2*q2; }
            printf("  9-block Kerdock polished J_7* = %.6f (F+=%.4f F-=%.4f C=%.4f)\n",
                   J7_pol, Fp, Fq, G-1.0);
            free(re8); free(im8); free(c8); free(bf1); free(bf2);
            free(pr); free(pi); free(qr); free(qi); free(cp); free(cq);
        }
    }
    return 0;
}
