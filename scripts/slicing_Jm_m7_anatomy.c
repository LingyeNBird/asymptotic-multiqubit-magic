/*
 * stage17_probe2_J_anatomy_and_m7.c
 *
 * Critical stress-test of New Tool 1 (Two-State Functional J_m):
 *  1) Test m = 7 (D = 128, n = 8): does J_7* bounce BACK UP above J_6* = 2.2705?
 *  2) Adversarial attack on m = 3..7: coherent superpositions of K MUB basis states
 *     from DISJOINT halves of a Desarguesian MUB spread (testing if pure states can
 *     mimic the mixed-state polytope loophole J < 2).
 *  3) Deep structural anatomy of J_m minimizers (m = 3..7):
 *     - |<phi+|phi->|^2, |<phi+^*|phi->|^2
 *     - Spectrum of c_r(phi+)^2, c_r(phi-)^2, and support overlap structure
 *     - 2-step slicing (n -> n-1 -> n-2) check on the minimizers!
 *     - Compare against exact min-F_n Z_1-sliced values for n = 7 (Kerdock 5-block) and n = 8 (9-block).
 *
 * Compile: gcc -O3 -march=native -fopenmp -o idea/stage17_probe2 idea/stage17_probe2_J_anatomy_and_m7.c -lm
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
        fwht(buf_re, D);
        fwht(buf_im, D);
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
        fwht(buf_re, D);
        fwht(buf_im, D);
        for (int x = 0; x < D; x++) {
            int xa = x ^ a;
            double fr = buf_re[x], fi = buf_im[x];
            out_re[x] += fr * re[xa] - fi * im[xa];
            out_im[x] += fr * im[xa] + fi * re[xa];
        }
    }
}

static void normalize_state(int D, double *re, double *im) {
    double s = 0.0;
    for (int x = 0; x < D; x++) s += re[x] * re[x] + im[x] * im[x];
    double inv = 1.0 / sqrt(s);
    for (int x = 0; x < D; x++) { re[x] *= inv; im[x] *= inv; }
}

static void random_haar(rng_t *r, int D, double *re, double *im) {
    for (int x = 0; x < D; x++) { re[x] = rng_norm(r); im[x] = rng_norm(r); }
    normalize_state(D, re, im);
}

/* GF(2^m) multiplication for Desarguesian MUB generation */
static const unsigned gf_poly[8] = {
    0, 0x3, 0x7, 0xb, 0x13, 0x25, 0x43, 0x89 /* primitive polys for m=1..7 */
};
static unsigned gf_mul(int m, unsigned a, unsigned b) {
    unsigned res = 0, hi = 1u << m, poly = gf_poly[m];
    while (b) {
        if (b & 1) res ^= a;
        a <<= 1;
        if (a & hi) a ^= poly;
        b >>= 1;
    }
    return res;
}
/* Quadratic phase for Desarguesian MUB index s in GF(2^m) (symmetric binary matrix M_s):
 * Using trace bilinear form Tr(s * x * y) -> diagonal Tr(s*x^2) gives i^{wt}, off-diag (-1).
 * Standard MUB basis state |psi_{s, v}> = (1/sqrt(D)) * sum_x i^{q_s(x)} (-1)^{v.x} |x>,
 * where q_s(x) = sum_{j} (s_j) ... Simpler exact construction:
 * For each s in [0, D-1], symmetric matrix S_s over GF(2) via self-dual/normal or simply
 * Hankel/GF-multiplication matrix M_s where (M_s)_{ij} = Tr(s * alpha^{i+j}):
 *   phi_s(x) = i^{x^T M_s x (mod 4)} where diagonal entries of M_s contribute +1 (mod 4)
 *   and upper-triangular pairs (j < k) contribute 2 * (M_s)_{jk} x_j x_k (mod 4)!
 */
static int gf_trace(int m, unsigned x) {
    /* Trace over GF(2): sum_{k=0}^{m-1} x^{2^k} */
    unsigned acc = 0, cur = x;
    for (int k = 0; k < m; k++) {
        acc ^= cur;
        cur = gf_mul(m, cur, cur);
    }
    return (int)(acc & 1u);
}

static void build_mub_state(int m, unsigned s, unsigned v, double *re, double *im) {
    int D = 1 << m;
    /* Precompute symmetric matrix M_s(j, k) = Tr(s * alpha^{j+k}) */
    int M[8][8];
    unsigned pow_a[16];
    pow_a[0] = 1;
    for (int i = 1; i < 2 * m; i++) pow_a[i] = gf_mul(m, pow_a[i - 1], 2);
    for (int j = 0; j < m; j++)
        for (int k = 0; k < m; k++)
            M[j][k] = gf_trace(m, gf_mul(m, s, pow_a[j + k]));

    double inv = 1.0 / sqrt((double)D);
    for (int x = 0; x < D; x++) {
        int ph = 0; /* mod 4: i^{ph} */
        for (int j = 0; j < m; j++) {
            if (!((x >> j) & 1)) continue;
            if (M[j][j]) ph += 1;
            for (int k = j + 1; k < m; k++) {
                if (((x >> k) & 1) && M[j][k]) ph += 2;
            }
        }
        if (parity_u(v & x)) ph += 2;
        ph &= 3;
        if (ph == 0)      { re[x] =  inv; im[x] =  0.0; }
        else if (ph == 1) { re[x] =  0.0; im[x] =  inv; }
        else if (ph == 2) { re[x] = -inv; im[x] =  0.0; }
        else              { re[x] =  0.0; im[x] = -inv; }
    }
}

/* Build coherent superposition of K MUB states from indices s_list[0..K-1] */
static void build_mub_superpos(rng_t *r, int m, const unsigned *s_list, int K,
                               double *re, double *im) {
    int D = 1 << m;
    double *tr = malloc(sizeof(double)*D), *ti = malloc(sizeof(double)*D);
    memset(re, 0, sizeof(double)*D);
    memset(im, 0, sizeof(double)*D);
    for (int j = 0; j < K; j++) {
        unsigned v = (unsigned)(rng_next(r) & (D - 1));
        build_mub_state(m, s_list[j], v, tr, ti);
        double th = 6.2831853071795864769 * rng_u01(r);
        double cr = cos(th), ci = sin(th);
        for (int x = 0; x < D; x++) {
            re[x] += cr * tr[x] - ci * ti[x];
            im[x] += cr * ti[x] + ci * tr[x];
        }
    }
    normalize_state(D, re, im);
    free(tr); free(ti);
}

static double optimize_J_pair(int D, double a_p, double a_q, double b_g,
                              double *pr, double *pi, double *qr, double *qi,
                              int max_iter) {
    int N = D * D;
    double *cp = malloc(sizeof(double) * N);
    double *cq = malloc(sizeof(double) * N);
    double *wp_mat = malloc(sizeof(double) * N);
    double *wq_mat = malloc(sizeof(double) * N);
    double *gp_r = malloc(sizeof(double) * D), *gp_i = malloc(sizeof(double) * D);
    double *gq_r = malloc(sizeof(double) * D), *gq_i = malloc(sizeof(double) * D);
    double *npr = malloc(sizeof(double) * D), *npi = malloc(sizeof(double) * D);
    double *nqr = malloc(sizeof(double) * D), *nqi = malloc(sizeof(double) * D);
    double *prev_pr = malloc(sizeof(double) * D), *prev_pi = malloc(sizeof(double) * D);
    double *prev_qr = malloc(sizeof(double) * D), *prev_qi = malloc(sizeof(double) * D);
    double *prev_gpr = malloc(sizeof(double) * D), *prev_gpi = malloc(sizeof(double) * D);
    double *prev_gqr = malloc(sizeof(double) * D), *prev_gqi = malloc(sizeof(double) * D);
    double *bf1 = malloc(sizeof(double) * D), *bf2 = malloc(sizeof(double) * D);

    double step = 0.2, fval = 1e30;
    int has_prev = 0;

    for (int it = 0; it < max_iter; it++) {
        compute_pauli_c(D, pr, pi, cp, bf1, bf2);
        compute_pauli_c(D, qr, qi, cq, bf1, bf2);
        double Fp = 0.0, Fq = 0.0, G = 0.0;
        for (int r = 0; r < N; r++) {
            double p = cp[r], q = cq[r];
            double p2 = p * p, q2 = q * q;
            Fp += p2 * p2; Fq += q2 * q2; G += p2 * q2;
            wp_mat[r] = 4.0 * a_p * p * p2 + 2.0 * b_g * p * q2;
            wq_mat[r] = 4.0 * a_q * q * q2 + 2.0 * b_g * q * p2;
        }
        fval = a_p * Fp + a_q * Fq + b_g * G;

        apply_pauli_lincomb(D, wp_mat, pr, pi, gp_r, gp_i, bf1, bf2);
        apply_pauli_lincomb(D, wq_mat, qr, qi, gq_r, gq_i, bf1, bf2);

        double dot_p = 0.0, dot_q = 0.0;
        for (int x = 0; x < D; x++) {
            dot_p += pr[x]*gp_r[x] + pi[x]*gp_i[x];
            dot_q += qr[x]*gq_r[x] + qi[x]*gq_i[x];
        }
        double gnorm2 = 0.0;
        for (int x = 0; x < D; x++) {
            gp_r[x] = 2.0 * (gp_r[x] - dot_p * pr[x]);
            gp_i[x] = 2.0 * (gp_i[x] - dot_p * pi[x]);
            gq_r[x] = 2.0 * (gq_r[x] - dot_q * qr[x]);
            gq_i[x] = 2.0 * (gq_i[x] - dot_q * qi[x]);
            gnorm2 += gp_r[x]*gp_r[x] + gp_i[x]*gp_i[x] + gq_r[x]*gq_r[x] + gq_i[x]*gq_i[x];
        }
        if (gnorm2 < 1e-22) break;

        if (has_prev) {
            double ss = 0.0, sy = 0.0;
            for (int x = 0; x < D; x++) {
                double dpr = pr[x] - prev_pr[x], dpi = pi[x] - prev_pi[x];
                double dqr = qr[x] - prev_qr[x], dqi = qi[x] - prev_qi[x];
                ss += dpr*dpr + dpi*dpi + dqr*dqr + dqi*dqi;
                sy += dpr*(gp_r[x]-prev_gpr[x]) + dpi*(gp_i[x]-prev_gpi[x])
                    + dqr*(gq_r[x]-prev_gqr[x]) + dqi*(gq_i[x]-prev_gqi[x]);
            }
            if (sy > 1e-20) {
                step = ss / sy;
                if (step > 5.0) step = 5.0;
                if (step < 1e-5) step = 1e-5;
            } else step = 0.2;
        }
        memcpy(prev_pr, pr, sizeof(double)*D); memcpy(prev_pi, pi, sizeof(double)*D);
        memcpy(prev_qr, qr, sizeof(double)*D); memcpy(prev_qi, qi, sizeof(double)*D);
        memcpy(prev_gpr, gp_r, sizeof(double)*D); memcpy(prev_gpi, gp_i, sizeof(double)*D);
        memcpy(prev_gqr, gq_r, sizeof(double)*D); memcpy(prev_gqi, gq_i, sizeof(double)*D);
        has_prev = 1;

        double cs = step; int acc = 0;
        for (int ls = 0; ls < 16; ls++) {
            for (int x = 0; x < D; x++) {
                npr[x] = pr[x] - cs*gp_r[x]; npi[x] = pi[x] - cs*gp_i[x];
                nqr[x] = qr[x] - cs*gq_r[x]; nqi[x] = qi[x] - cs*gq_i[x];
            }
            normalize_state(D, npr, npi); normalize_state(D, nqr, nqi);
            compute_pauli_c(D, npr, npi, cp, bf1, bf2);
            compute_pauli_c(D, nqr, nqi, cq, bf1, bf2);
            double nFp = 0.0, nFq = 0.0, nG = 0.0;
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
        if (!acc) { if (step < 1e-7) break; step *= 0.25; has_prev = 0; }
    }

    free(cp); free(cq); free(wp_mat); free(wq_mat);
    free(gp_r); free(gp_i); free(gq_r); free(gq_i);
    free(npr); free(npi); free(nqr); free(nqi);
    free(prev_pr); free(prev_pi); free(prev_qr); free(prev_qi);
    free(prev_gpr); free(prev_gpi); free(prev_gqr); free(prev_gqi);
    free(bf1); free(bf2);
    return fval;
}

static void inspect_pair(int m, const char *tag, const double *pr, const double *pi,
                         const double *qr, const double *qi) {
    int D = 1 << m, N = D * D;
    double *cp = malloc(sizeof(double)*N), *cq = malloc(sizeof(double)*N);
    double *bf1 = malloc(sizeof(double)*D), *bf2 = malloc(sizeof(double)*D);
    compute_pauli_c(D, pr, pi, cp, bf1, bf2);
    compute_pauli_c(D, qr, qi, cq, bf1, bf2);

    double Fp = 0, Fq = 0, G = 0;
    for (int r = 0; r < N; r++) {
        double p2 = cp[r]*cp[r], q2 = cq[r]*cq[r];
        Fp += p2*p2; Fq += q2*q2; G += p2*q2;
    }
    double J = 0.125*(Fp + Fq) + 1.25*G;

    /* |<phi+|phi->|^2 and |<phi+^*|phi->|^2 */
    double ov_r = 0, ov_i = 0, sov_r = 0, sov_i = 0;
    for (int x = 0; x < D; x++) {
        ov_r += pr[x]*qr[x] + pi[x]*qi[x];
        ov_i += pr[x]*qi[x] - pi[x]*qr[x];
        sov_r += pr[x]*qr[x] - pi[x]*qi[x];
        sov_i += pr[x]*qi[x] + pi[x]*qr[x];
    }
    double ov2 = ov_r*ov_r + ov_i*ov_i;
    double sov2 = sov_r*sov_r + sov_i*sov_i;

    /* Histogram of D * c_r^2 in bins: <0.05, [0.05,0.5), [0.5,1.5), [1.5,2.5), [2.5,4.0), >=4.0 */
    int hp[6] = {0}, hq[6] = {0};
    double c_sum_p_small = 0.0, c_sum_q_small = 0.0;
    for (int r = 1; r < N; r++) {
        double xp = D * cp[r]*cp[r], xq = D * cq[r]*cq[r];
        int bp = (xp < 0.05) ? 0 : (xp < 0.5) ? 1 : (xp < 1.5) ? 2 : (xp < 2.5) ? 3 : (xp < 4.0) ? 4 : 5;
        int bq = (xq < 0.05) ? 0 : (xq < 0.5) ? 1 : (xq < 1.5) ? 2 : (xq < 2.5) ? 3 : (xq < 4.0) ? 4 : 5;
        hp[bp]++; hq[bq]++;
        if (xq < 0.05) c_sum_p_small += cp[r]*cp[r];
        if (xp < 0.05) c_sum_q_small += cq[r]*cq[r];
    }

    /* Check exact MUB IPR distribution across Desarguesian MUBs (s=0..D-1) + Z-basis */
    double min_ipr_p = 1e9, max_ipr_p = 0, min_ipr_q = 1e9, max_ipr_q = 0;
    /* Z-basis IPR */
    double ipz_p = 0, ipz_q = 0;
    for (int x = 0; x < D; x++) {
        double p2 = pr[x]*pr[x] + pi[x]*pi[x];
        double q2 = qr[x]*qr[x] + qi[x]*qi[x];
        ipz_p += p2*p2; ipz_q += q2*q2;
    }
    ipz_p *= D; ipz_q *= D;
    min_ipr_p = max_ipr_p = ipz_p;
    min_ipr_q = max_ipr_q = ipz_q;
    double *mr = malloc(sizeof(double)*D), *mi = malloc(sizeof(double)*D);
    for (unsigned s = 0; s < (unsigned)D; s++) {
        /* Compute overlaps with all D states in MUB s via FWHT after multiplying by conj(i^{q_s(x)}) */
        build_mub_state(m, s, 0, mr, mi); /* mr, mi have 1/sqrt(D) factor -> multiply by sqrt(D) */
        double sD = sqrt((double)D);
        for (int x = 0; x < D; x++) {
            double cr = mr[x]*sD, ci = -mi[x]*sD; /* conj(i^{q_s(x)}) */
            bf1[x] = cr*pr[x] - ci*pi[x];
            bf2[x] = cr*pi[x] + ci*pr[x];
        }
        fwht(bf1, D); fwht(bf2, D);
        double ipr = 0;
        for (int v = 0; v < D; v++) {
            double prob = (bf1[v]*bf1[v] + bf2[v]*bf2[v]) / D;
            ipr += prob * prob;
        }
        ipr *= D;
        if (ipr < min_ipr_p) min_ipr_p = ipr;
        if (ipr > max_ipr_p) max_ipr_p = ipr;

        for (int x = 0; x < D; x++) {
            double cr = mr[x]*sD, ci = -mi[x]*sD;
            bf1[x] = cr*qr[x] - ci*qi[x];
            bf2[x] = cr*qi[x] + ci*qr[x];
        }
        fwht(bf1, D); fwht(bf2, D);
        ipr = 0;
        for (int v = 0; v < D; v++) {
            double prob = (bf1[v]*bf1[v] + bf2[v]*bf2[v]) / D;
            ipr += prob * prob;
        }
        ipr *= D;
        if (ipr < min_ipr_q) min_ipr_q = ipr;
        if (ipr > max_ipr_q) max_ipr_q = ipr;
    }

    printf("  [%s] m=%d (D=%3d): J=%.6f | F+=%.5f F-=%.5f C=%.5f | |<+|->|^2=%.4f |<+*|->|^2=%.4f\n",
           tag, m, D, J, Fp, Fq, G - 1.0, ov2, sov2);
    printf("    hist(D*c+^2) [<0.05,.5,1.5,2.5,4,+]: [%4d,%4d,%4d,%4d,%4d,%4d] | mass on q~0: %.3f/(D-1)\n",
           hp[0], hp[1], hp[2], hp[3], hp[4], hp[5], c_sum_p_small / (D - 1.0));
    printf("    hist(D*c-^2) [<0.05,.5,1.5,2.5,4,+]: [%4d,%4d,%4d,%4d,%4d,%4d] | mass on p~0: %.3f/(D-1)\n",
           hq[0], hq[1], hq[2], hq[3], hq[4], hq[5], c_sum_q_small / (D - 1.0));
    printf("    Desarguesian MUB D*IPR: phi+ in [%.3f, %.3f], phi- in [%.3f, %.3f]\n",
           min_ipr_p, max_ipr_p, min_ipr_q, max_ipr_q);

    free(cp); free(cq); free(bf1); free(bf2); free(mr); free(mi);
}

int main(void) {
    printf("=== STAGE 17 PROBE 2: ADVERSARIAL MUB-HALF ATTACK + m=7 BOUNCE TEST ===\n\n");

    for (int m = 3; m <= 7; m++) {
        int D = 1 << m;
        int n_haar = (m <= 5) ? 32 : (m == 6 ? 24 : 16);
        int n_mub  = (m <= 5) ? 24 : (m == 6 ? 16 : 12);
        int max_it = (m <= 5) ? 500 : (m == 6 ? 320 : 220);

        double best_J = 1e30;
        double best_J_mub_raw = 1e30, best_J_mub_opt = 1e30;
        double *best_pr = malloc(sizeof(double)*D), *best_pi = malloc(sizeof(double)*D);
        double *best_qr = malloc(sizeof(double)*D), *best_qi = malloc(sizeof(double)*D);

        int total = n_haar + n_mub;
        #pragma omp parallel
        {
            double lbest = 1e30, lmub_raw = 1e30, lmub_opt = 1e30;
            double *lpr = malloc(sizeof(double)*D), *lpi = malloc(sizeof(double)*D);
            double *lqr = malloc(sizeof(double)*D), *lqi = malloc(sizeof(double)*D);
            double *pr = malloc(sizeof(double)*D), *pi = malloc(sizeof(double)*D);
            double *qr = malloc(sizeof(double)*D), *qi = malloc(sizeof(double)*D);
            double *cp = malloc(sizeof(double)*D*D), *cq = malloc(sizeof(double)*D*D);
            double *bf1 = malloc(sizeof(double)*D), *bf2 = malloc(sizeof(double)*D);
            unsigned *sA = malloc(sizeof(unsigned)*D), *sB = malloc(sizeof(unsigned)*D);

            #pragma omp for schedule(dynamic)
            for (int t = 0; t < total; t++) {
                rng_t rng = { 0x123456789abcdef1ULL ^ ((uint64_t)(m * 1000 + t + 1) * 0x9e3779b97f4a7c15ULL) };
                int is_mub = (t >= n_haar);
                if (!is_mub) {
                    random_haar(&rng, D, pr, pi);
                    random_haar(&rng, D, qr, qi);
                } else {
                    /* Coherent superposition of K MUB states from DISJOINT halves of Desarguesian MUBs! */
                    int idx = t - n_haar;
                    int K_choices[4] = { 2, 3, 4, D / 2 };
                    int K = K_choices[idx % 4];
                    if (K > D / 2) K = D / 2;
                    for (int i = 0; i < D / 2; i++) { sA[i] = (unsigned)i; sB[i] = (unsigned)(i + D / 2); }
                    /* Random shuffle of halves */
                    for (int i = D / 2 - 1; i > 0; i--) {
                        int j = (int)(rng_next(&rng) % (i + 1));
                        unsigned tmp = sA[i]; sA[i] = sA[j]; sA[j] = tmp;
                        j = (int)(rng_next(&rng) % (i + 1));
                        tmp = sB[i]; sB[i] = sB[j]; sB[j] = tmp;
                    }
                    build_mub_superpos(&rng, m, sA, K, pr, pi);
                    build_mub_superpos(&rng, m, sB, K, qr, qi);
                    /* Measure raw J before optimization */
                    compute_pauli_c(D, pr, pi, cp, bf1, bf2);
                    compute_pauli_c(D, qr, qi, cq, bf1, bf2);
                    double Fp = 0, Fq = 0, G = 0;
                    for (int r = 0; r < D*D; r++) {
                        double p2 = cp[r]*cp[r], q2 = cq[r]*cq[r];
                        Fp += p2*p2; Fq += q2*q2; G += p2*q2;
                    }
                    double rawJ = 0.125*(Fp + Fq) + 1.25*G;
                    if (rawJ < lmub_raw) lmub_raw = rawJ;
                }
                double val = optimize_J_pair(D, 0.125, 0.125, 1.25, pr, pi, qr, qi, max_it);
                if (is_mub && val < lmub_opt) lmub_opt = val;
                if (val < lbest) {
                    lbest = val;
                    memcpy(lpr, pr, sizeof(double)*D); memcpy(lpi, pi, sizeof(double)*D);
                    memcpy(lqr, qr, sizeof(double)*D); memcpy(lqi, qi, sizeof(double)*D);
                }
            }

            #pragma omp critical
            {
                if (lmub_raw < best_J_mub_raw) best_J_mub_raw = lmub_raw;
                if (lmub_opt < best_J_mub_opt) best_J_mub_opt = lmub_opt;
                if (lbest < best_J) {
                    best_J = lbest;
                    memcpy(best_pr, lpr, sizeof(double)*D); memcpy(best_pi, lpi, sizeof(double)*D);
                    memcpy(best_qr, lqr, sizeof(double)*D); memcpy(best_qi, lqi, sizeof(double)*D);
                }
            }
            free(lpr); free(lpi); free(lqr); free(lqi);
            free(pr); free(pi); free(qr); free(qi);
            free(cp); free(cq); free(bf1); free(bf2);
            free(sA); free(sB);
        }

        printf("m=%d (D=%3d, n=m+1=%d): best J_m* = %.6f | MUB-half raw=%.5f -> opt=%.6f\n",
               m, D, m + 1, best_J, best_J_mub_raw, best_J_mub_opt);
        inspect_pair(m, "MIN_J", best_pr, best_pi, best_qr, best_qi);
        printf("\n");
        fflush(stdout);

        free(best_pr); free(best_pi); free(best_qr); free(best_qi);
    }
    return 0;
}
