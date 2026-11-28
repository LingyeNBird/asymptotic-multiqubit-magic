/*
 * stage17_probe1_pauli_slicing_J.c
 *
 * Stress-test of New Tool 1: Pauli-Slicing Renormalization (n -> n-1)
 * and the Two-State Pauli-Support-Disjointness Uncertainty Functional:
 *
 *   F_n(psi) = 2 w_+^4 F_{n-1}(psi_+) + 2 w_-^4 F_{n-1}(psi_-)
 *            + 20 w_+^2 w_-^2 G_{n-1}(psi_+, psi_-)
 *            + 8 w_+^2 w_-^2 Q_phase(psi_+, psi_-)
 *
 * where w_+- = (1 +- c_{Z_1}(psi))/2, G = sum_r c_r(psi_+)^2 c_r(psi_-)^2 = sum_r |z_r|^4,
 * z_r = <psi_+|P_r|psi_->, Q_phase = sum_r ((Re z_r)^2 - (Im z_r)^2)^2.
 *
 * Equal-weight two-state uncertainty functional (drops Q_phase >= 0):
 *   J_m(phi_+, phi_-) = (F_m(phi_+) + F_m(phi_-))/8 + (5/4) G_m(phi_+, phi_-)
 *
 * Unconditional universal reduction (for ALL n-qubit pure states psi):
 *   F_n^* >= (1 - 1/sqrt(2^n + 1))^4 * J_{n-1}^*
 *
 * Compile: gcc -O3 -march=native -o idea/stage17_probe1 idea/stage17_probe1_pauli_slicing_J.c -lm
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}
static inline double rand_u01(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}
static inline double rand_norm(void) {
    double u1 = rand_u01();
    if (u1 < 1e-15) u1 = 1e-15;
    double u2 = rand_u01();
    return sqrt(-2.0 * log(u1)) * cos(6.2831853071795864769 * u2);
}

static inline int parity_u(unsigned x) {
    return __builtin_parity(x);
}

/* In-place unnormalized FWHT on length D */
static void fwht(double *a, int D) {
    for (int len = 1; len < D; len <<= 1) {
        for (int i = 0; i < D; i += (len << 1)) {
            for (int j = 0; j < len; j++) {
                double u = a[i + j];
                double v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
        }
    }
}

/* Compute all D^2 real Pauli expectations c_{a,b} = <psi| i^{a.b} Z^b X^a |psi>
 * Index r = (a << m) | b.
 * Using: <psi|P_{a,b}|psi> = sum_x (-1)^{b.x} i^{a.b} conj(psi_x) psi_{x^a}.
 * Note: since P_{a,b} is Hermitian, when a.b is even, real part of FWHT gives c;
 * when a.b is odd, -imag part of FWHT gives c!
 */
static void compute_pauli_c(int D, const double *re, const double *im, double *c,
                            double *buf_re, double *buf_im) {
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) {
            int xa = x ^ a;
            /* conj(psi_x) * psi_{x^a} */
            buf_re[x] = re[x] * re[xa] + im[x] * im[xa];
            buf_im[x] = re[x] * im[xa] - im[x] * re[xa];
        }
        fwht(buf_re, D);
        fwht(buf_im, D);
        double *row = c + (size_t)a * D;
        for (int b = 0; b < D; b++) {
            if (parity_u(a & b)) {
                /* i * (u + i v) = -v + i u -> real part is -buf_im[b] */
                row[b] = -buf_im[b];
            } else {
                row[b] = buf_re[b];
            }
        }
    }
}

/* Compute cross overlaps z_{a,b} = <phi+| P_{a,b} |phi-> (complex!) */
static void compute_cross_z(int D, const double *pr, const double *pi,
                            const double *qr, const double *qi,
                            double *zre, double *zim,
                            double *buf_re, double *buf_im) {
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) {
            int xa = x ^ a;
            buf_re[x] = pr[x] * qr[xa] + pi[x] * qi[xa];
            buf_im[x] = pr[x] * qi[xa] - pi[x] * qr[xa];
        }
        fwht(buf_re, D);
        fwht(buf_im, D);
        double *rr = zre + (size_t)a * D;
        double *ri = zim + (size_t)a * D;
        for (int b = 0; b < D; b++) {
            if (parity_u(a & b)) {
                /* i * (u + i v) = -v + i u */
                rr[b] = -buf_im[b];
                ri[b] =  buf_re[b];
            } else {
                rr[b] = buf_re[b];
                ri[b] = buf_im[b];
            }
        }
    }
}

/* Apply Hermitian Pauli operator M = sum_{a,b} w_{a,b} P_{a,b} to state |psi>:
 * (M psi)_x = sum_a psi_{x^a} * [sum_b (w_{a,b} i^{a.b}) (-1)^{b.x}]
 */
static void apply_pauli_lincomb(int D, const double *w,
                                const double *re, const double *im,
                                double *out_re, double *out_im,
                                double *buf_re, double *buf_im) {
    memset(out_re, 0, sizeof(double) * D);
    memset(out_im, 0, sizeof(double) * D);
    for (int a = 0; a < D; a++) {
        const double *row = w + (size_t)a * D;
        for (int b = 0; b < D; b++) {
            if (parity_u(a & b)) {
                buf_re[b] = 0.0;
                buf_im[b] = row[b];
            } else {
                buf_re[b] = row[b];
                buf_im[b] = 0.0;
            }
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

static void random_haar_state(int D, double *re, double *im) {
    for (int x = 0; x < D; x++) { re[x] = rand_norm(); im[x] = rand_norm(); }
    normalize_state(D, re, im);
}

/* Compute F_m, G_m, Q_phase for a pair (phi+, phi-) */
static void eval_pair_metrics(int D, const double *pr, const double *pi,
                              const double *qr, const double *qi,
                              double *cp, double *cq,
                              double *zre, double *zim,
                              double *buf_re, double *buf_im,
                              double *out_Fp, double *out_Fq,
                              double *out_G, double *out_Qph) {
    compute_pauli_c(D, pr, pi, cp, buf_re, buf_im);
    compute_pauli_c(D, qr, qi, cq, buf_re, buf_im);
    int N = D * D;
    double Fp = 0.0, Fq = 0.0, G = 0.0;
    for (int r = 0; r < N; r++) {
        double p2 = cp[r] * cp[r];
        double q2 = cq[r] * cq[r];
        Fp += p2 * p2;
        Fq += q2 * q2;
        G += p2 * q2;
    }
    double Qph = 0.0;
    if (zre && zim && out_Qph) {
        compute_cross_z(D, pr, pi, qr, qi, zre, zim, buf_re, buf_im);
        for (int r = 0; r < N; r++) {
            double d2 = zre[r] * zre[r] - zim[r] * zim[r];
            Qph += d2 * d2;
        }
        *out_Qph = Qph;
    }
    *out_Fp = Fp;
    *out_Fq = Fq;
    *out_G = G;
}

/* Part 1: Exact verification of Pauli-slicing identity on n-qubit states */
static void verify_slicing_identity(int n, const char *label, const double *re, const double *im) {
    int d = 1 << n;
    int D = d >> 1;
    double *c_full = malloc(sizeof(double) * d * d);
    double *bf1 = malloc(sizeof(double) * d);
    double *bf2 = malloc(sizeof(double) * d);
    compute_pauli_c(d, re, im, c_full, bf1, bf2);
    double Fn = 0.0;
    for (int r = 0; r < d * d; r++) { double v = c_full[r]; Fn += v * v * v * v; }

    /* Slice on MSB (qubit 0): x in [0, D) is |0>, x in [D, d) is |1> */
    double wp = 0.0, wm = 0.0;
    for (int x = 0; x < D; x++) {
        wp += re[x] * re[x] + im[x] * im[x];
        wm += re[D + x] * re[D + x] + im[D + x] * im[D + x];
    }
    double *pr = malloc(sizeof(double) * D), *pi = malloc(sizeof(double) * D);
    double *qr = malloc(sizeof(double) * D), *qi = malloc(sizeof(double) * D);
    double invp = (wp > 1e-30) ? 1.0 / sqrt(wp) : 0.0;
    double invm = (wm > 1e-30) ? 1.0 / sqrt(wm) : 0.0;
    for (int x = 0; x < D; x++) {
        pr[x] = re[x] * invp; pi[x] = im[x] * invp;
        qr[x] = re[D + x] * invm; qi[x] = im[D + x] * invm;
    }
    double *cp = malloc(sizeof(double) * D * D), *cq = malloc(sizeof(double) * D * D);
    double *zre = malloc(sizeof(double) * D * D), *zim = malloc(sizeof(double) * D * D);
    double Fp, Fq, G, Qph;
    eval_pair_metrics(D, pr, pi, qr, qi, cp, cq, zre, zim, bf1, bf2, &Fp, &Fq, &G, &Qph);

    double rhs = 2.0 * pow(wp, 4) * Fp + 2.0 * pow(wm, 4) * Fq
               + 20.0 * wp * wp * wm * wm * G + 8.0 * wp * wp * wm * wm * Qph;
    double J_eq = 0.125 * (Fp + Fq) + 1.25 * G;
    printf("  %-18s n=%d: Fn=%.12f rhs=%.12f |err|=%.2e | w+=%.5f F+=%.5f F-=%.5f C=%.5f Qph=%.5f J_eq=%.5f\n",
           label, n, Fn, rhs, fabs(Fn - rhs), wp, Fp, Fq, G - 1.0, Qph, J_eq);

    free(c_full); free(bf1); free(bf2);
    free(pr); free(pi); free(qr); free(qi);
    free(cp); free(cq); free(zre); free(zim);
}

/* Compute min_p w_p(phi) = min_p |<phi^*|P_p|phi>|^2 using exact O(D^2) check */
static void compute_sym_stats(int D, const double *re, const double *im,
                              double *out_min_w, double *out_max_w) {
    /* w_{a,b} = |sum_x i^{a.b} (-1)^{b.x} phi_x phi_{x^a}|^2 for a.b even */
    double *br = malloc(sizeof(double) * D);
    double *bi = malloc(sizeof(double) * D);
    double mn = 1e9, mx = -1.0;
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) {
            int xa = x ^ a;
            /* phi_x * phi_{x^a} */
            br[x] = re[x] * re[xa] - im[x] * im[xa];
            bi[x] = re[x] * im[xa] + im[x] * re[xa];
        }
        fwht(br, D);
        fwht(bi, D);
        for (int b = 0; b < D; b++) {
            if (!parity_u(a & b)) {
                double w = br[b] * br[b] + bi[b] * bi[b];
                if (w < mn) mn = w;
                if (w > mx) mx = w;
            }
        }
    }
    *out_min_w = mn;
    *out_max_w = mx;
    free(br); free(bi);
}

/* Minimize J_m(phi+, phi-) = a_p * F_m(phi+) + a_q * F_m(phi-) + b_g * G_m(phi+, phi-)
 * using Riemannian Barzilai-Borwein with backtracking Armijo line search.
 * Standard J_m has a_p = a_q = 1/8, b_g = 5/4.
 */
static double optimize_J_pair(int D, double a_p, double a_q, double b_g,
                              double *pr, double *pi, double *qr, double *qi,
                              int max_iter, int real_only_p, int real_only_q) {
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

    double step = 0.2;
    double fval = 1e30;
    int has_prev = 0;

    for (int it = 0; it < max_iter; it++) {
        compute_pauli_c(D, pr, pi, cp, bf1, bf2);
        compute_pauli_c(D, qr, qi, cq, bf1, bf2);
        double Fp = 0.0, Fq = 0.0, G = 0.0;
        for (int r = 0; r < N; r++) {
            double p = cp[r], q = cq[r];
            double p2 = p * p, q2 = q * q;
            Fp += p2 * p2;
            Fq += q2 * q2;
            G  += p2 * q2;
            /* Wirtinger grad factor: d(a_p p^4 + b_g p^2 q^2)/dp = 4 a_p p^3 + 2 b_g p q^2 */
            /* Since d(<phi|P|phi>)/d(phi_x^*) = (P phi)_x, Euclidean grad in R^{2D} is 2 * (M phi) */
            wp_mat[r] = 4.0 * a_p * p * p2 + 2.0 * b_g * p * q2;
            wq_mat[r] = 4.0 * a_q * q * q2 + 2.0 * b_g * q * p2;
        }
        fval = a_p * Fp + a_q * Fq + b_g * G;

        apply_pauli_lincomb(D, wp_mat, pr, pi, gp_r, gp_i, bf1, bf2);
        apply_pauli_lincomb(D, wq_mat, qr, qi, gq_r, gq_i, bf1, bf2);
        if (real_only_p) memset(gp_i, 0, sizeof(double) * D);
        if (real_only_q) memset(gq_i, 0, sizeof(double) * D);

        /* Project Euclidean gradients onto tangent spaces of unit spheres: g <- 2*(g - Re<phi|g> phi) */
        double dot_p = 0.0, dot_q = 0.0;
        for (int x = 0; x < D; x++) {
            dot_p += pr[x] * gp_r[x] + pi[x] * gp_i[x];
            dot_q += qr[x] * gq_r[x] + qi[x] * gq_i[x];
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
                double ypr = gp_r[x] - prev_gpr[x], ypi = gp_i[x] - prev_gpi[x];
                double yqr = gq_r[x] - prev_gqr[x], yqi = gq_i[x] - prev_gqi[x];
                ss += dpr*dpr + dpi*dpi + dqr*dqr + dqi*dqi;
                sy += dpr*ypr + dpi*ypi + dqr*yqr + dqi*yqi;
            }
            if (sy > 1e-20) {
                step = ss / sy;
                if (step > 5.0) step = 5.0;
                if (step < 1e-5) step = 1e-5;
            } else {
                step = 0.2;
            }
        }

        memcpy(prev_pr, pr, sizeof(double) * D); memcpy(prev_pi, pi, sizeof(double) * D);
        memcpy(prev_qr, qr, sizeof(double) * D); memcpy(prev_qi, qi, sizeof(double) * D);
        memcpy(prev_gpr, gp_r, sizeof(double) * D); memcpy(prev_gpi, gp_i, sizeof(double) * D);
        memcpy(prev_gqr, gq_r, sizeof(double) * D); memcpy(prev_gqi, gq_i, sizeof(double) * D);
        has_prev = 1;

        /* Backtracking Armijo line search */
        double cur_step = step;
        int accepted = 0;
        for (int ls = 0; ls < 18; ls++) {
            for (int x = 0; x < D; x++) {
                npr[x] = pr[x] - cur_step * gp_r[x];
                npi[x] = pi[x] - cur_step * gp_i[x];
                nqr[x] = qr[x] - cur_step * gq_r[x];
                nqi[x] = qi[x] - cur_step * gq_i[x];
            }
            normalize_state(D, npr, npi);
            normalize_state(D, nqr, nqi);
            compute_pauli_c(D, npr, npi, cp, bf1, bf2);
            compute_pauli_c(D, nqr, nqi, cq, bf1, bf2);
            double nFp = 0.0, nFq = 0.0, nG = 0.0;
            for (int r = 0; r < N; r++) {
                double p2 = cp[r] * cp[r], q2 = cq[r] * cq[r];
                nFp += p2 * p2; nFq += q2 * q2; nG += p2 * q2;
            }
            double nf = a_p * nFp + a_q * nFq + b_g * nG;
            if (nf <= fval - 1e-4 * cur_step * gnorm2) {
                memcpy(pr, npr, sizeof(double) * D); memcpy(pi, npi, sizeof(double) * D);
                memcpy(qr, nqr, sizeof(double) * D); memcpy(qi, nqi, sizeof(double) * D);
                fval = nf;
                accepted = 1;
                break;
            }
            cur_step *= 0.4;
        }
        if (!accepted) {
            if (step < 1e-7) break;
            step *= 0.25;
            has_prev = 0;
        }
    }

    free(cp); free(cq); free(wp_mat); free(wq_mat);
    free(gp_r); free(gp_i); free(gq_r); free(gq_i);
    free(npr); free(npi); free(nqr); free(nqi);
    free(prev_pr); free(prev_pi); free(prev_qr); free(prev_qi);
    free(prev_gpr); free(prev_gpi); free(prev_gqr); free(prev_gqi);
    free(bf1); free(bf2);
    return fval;
}

/* Also minimize single-state F_n to compare F_n^* directly with J_{n-1}^* */
static double optimize_Fn_single(int d, double *re, double *im, int max_iter) {
    int N = d * d;
    double *c = malloc(sizeof(double) * N);
    double *w = malloc(sizeof(double) * N);
    double *gr = malloc(sizeof(double) * d), *gi = malloc(sizeof(double) * d);
    double *nr = malloc(sizeof(double) * d), *ni = malloc(sizeof(double) * d);
    double *pr = malloc(sizeof(double) * d), *pi = malloc(sizeof(double) * d);
    double *pgr = malloc(sizeof(double) * d), *pgi = malloc(sizeof(double) * d);
    double *bf1 = malloc(sizeof(double) * d), *bf2 = malloc(sizeof(double) * d);

    double step = 0.1, fval = 1e30;
    int has_prev = 0;
    for (int it = 0; it < max_iter; it++) {
        compute_pauli_c(d, re, im, c, bf1, bf2);
        fval = 0.0;
        for (int r = 0; r < N; r++) {
            double v = c[r], v2 = v * v;
            fval += v2 * v2;
            w[r] = 4.0 * v * v2;
        }
        apply_pauli_lincomb(d, w, re, im, gr, gi, bf1, bf2);
        double dot = 0.0;
        for (int x = 0; x < d; x++) dot += re[x] * gr[x] + im[x] * gi[x];
        double gn2 = 0.0;
        for (int x = 0; x < d; x++) {
            gr[x] = 2.0 * (gr[x] - dot * re[x]);
            gi[x] = 2.0 * (gi[x] - dot * im[x]);
            gn2 += gr[x] * gr[x] + gi[x] * gi[x];
        }
        if (gn2 < 1e-22) break;
        if (has_prev) {
            double ss = 0.0, sy = 0.0;
            for (int x = 0; x < d; x++) {
                double dr = re[x] - pr[x], di = im[x] - pi[x];
                ss += dr*dr + di*di;
                sy += dr*(gr[x] - pgr[x]) + di*(gi[x] - pgi[x]);
            }
            if (sy > 1e-20) {
                step = ss / sy;
                if (step > 5.0) step = 5.0;
                if (step < 1e-5) step = 1e-5;
            } else step = 0.1;
        }
        memcpy(pr, re, sizeof(double)*d); memcpy(pi, im, sizeof(double)*d);
        memcpy(pgr, gr, sizeof(double)*d); memcpy(pgi, gi, sizeof(double)*d);
        has_prev = 1;
        double cs = step;
        int acc = 0;
        for (int ls = 0; ls < 16; ls++) {
            for (int x = 0; x < d; x++) { nr[x] = re[x] - cs*gr[x]; ni[x] = im[x] - cs*gi[x]; }
            normalize_state(d, nr, ni);
            compute_pauli_c(d, nr, ni, c, bf1, bf2);
            double nf = 0.0;
            for (int r = 0; r < N; r++) { double v2 = c[r]*c[r]; nf += v2*v2; }
            if (nf <= fval - 1e-4 * cs * gn2) {
                memcpy(re, nr, sizeof(double)*d); memcpy(im, ni, sizeof(double)*d);
                fval = nf; acc = 1; break;
            }
            cs *= 0.4;
        }
        if (!acc) { if (step < 1e-7) break; step *= 0.25; has_prev = 0; }
    }
    free(c); free(w); free(gr); free(gi); free(nr); free(ni);
    free(pr); free(pi); free(pgr); free(pgi); free(bf1); free(bf2);
    return fval;
}

int main(void) {
    printf("=== PART 1: EXACT PAULI-SLICING IDENTITY VERIFICATION ===\n");
    /* n=3 Hoggar SIC canonical state: (1+i, 0, -1, 1, -1, -i, 0, 0) / sqrt(6) */
    {
        double re[8] = {1, 0, -1, 1, -1, 0, 0, 0};
        double im[8] = {1, 0,  0, 0,  0,-1, 0, 0};
        normalize_state(8, re, im);
        verify_slicing_identity(3, "Hoggar SIC", re, im);
    }
    /* n=3, 4, 5 random Haar */
    for (int n = 3; n <= 5; n++) {
        int d = 1 << n;
        double *re = malloc(sizeof(double)*d), *im = malloc(sizeof(double)*d);
        random_haar_state(d, re, im);
        char lbl[32]; sprintf(lbl, "Haar n=%d", n);
        verify_slicing_identity(n, lbl, re, im);
        free(re); free(im);
    }

    printf("\n=== PART 2: UNCONSTRAINED PURE-STATE MINIMIZATION OF J_m(phi+, phi-) ===\n");
    printf("J_m = (F_m(phi+) + F_m(phi-))/8 + (5/4) G_m(phi+, phi-),  C = G_m - 1\n");
    printf("Universal reduction: F_{m+1}^* >= (1 - 1/sqrt(2^{m+1}+1))^4 * J_m^*\n\n");

    int restarts_by_m[7] = {0, 30, 80, 120, 80, 40, 15};
    int iters_by_m[7]    = {0, 400, 500, 600, 500, 400, 250};

    for (int m = 1; m <= 6; m++) {
        int D = 1 << m;
        int N = D * D;
        double *best_pr = malloc(sizeof(double)*D), *best_pi = malloc(sizeof(double)*D);
        double *best_qr = malloc(sizeof(double)*D), *best_qi = malloc(sizeof(double)*D);
        double *pr = malloc(sizeof(double)*D), *pi = malloc(sizeof(double)*D);
        double *qr = malloc(sizeof(double)*D), *qi = malloc(sizeof(double)*D);
        double *cp = malloc(sizeof(double)*N), *cq = malloc(sizeof(double)*N);
        double *zre = malloc(sizeof(double)*N), *zim = malloc(sizeof(double)*N);
        double *bf1 = malloc(sizeof(double)*D), *bf2 = malloc(sizeof(double)*D);

        double best_J = 1e30;
        double best_J_real = 1e30;
        int n_rest = restarts_by_m[m];
        int max_it = iters_by_m[m];

        for (int t = 0; t < n_rest; t++) {
            if (t == 0 && m >= 2) {
                /* Seed 0: |0^m> and |+^m> perturbed slightly */
                memset(pr, 0, sizeof(double)*D); memset(pi, 0, sizeof(double)*D);
                pr[0] = 1.0;
                for (int x = 0; x < D; x++) { qr[x] = 1.0; qi[x] = 0.0; }
                for (int x = 0; x < D; x++) {
                    pr[x] += 0.05 * rand_norm(); pi[x] += 0.05 * rand_norm();
                    qr[x] += 0.05 * rand_norm(); qi[x] += 0.05 * rand_norm();
                }
                normalize_state(D, pr, pi); normalize_state(D, qr, qi);
            } else if (t < n_rest / 4) {
                /* Phase-state seeds */
                for (int x = 0; x < D; x++) {
                    double th1 = 6.2831853071795864769 * rand_u01();
                    double th2 = 6.2831853071795864769 * rand_u01();
                    pr[x] = cos(th1); pi[x] = sin(th1);
                    qr[x] = cos(th2); qi[x] = sin(th2);
                }
                normalize_state(D, pr, pi); normalize_state(D, qr, qi);
            } else {
                random_haar_state(D, pr, pi);
                random_haar_state(D, qr, qi);
            }
            double val = optimize_J_pair(D, 0.125, 0.125, 1.25, pr, pi, qr, qi, max_it, 0, 0);
            if (val < best_J) {
                best_J = val;
                memcpy(best_pr, pr, sizeof(double)*D); memcpy(best_pi, pi, sizeof(double)*D);
                memcpy(best_qr, qr, sizeof(double)*D); memcpy(best_qi, qi, sizeof(double)*D);
            }
        }

        /* Also test real-real pairs for comparison */
        for (int t = 0; t < 10; t++) {
            for (int x = 0; x < D; x++) { pr[x] = rand_norm(); pi[x] = 0.0; qr[x] = rand_norm(); qi[x] = 0.0; }
            normalize_state(D, pr, pi); normalize_state(D, qr, qi);
            double val = optimize_J_pair(D, 0.125, 0.125, 1.25, pr, pi, qr, qi, max_it, 1, 1);
            if (val < best_J_real) best_J_real = val;
        }

        double Fp, Fq, G, Qph;
        eval_pair_metrics(D, best_pr, best_pi, best_qr, best_qi, cp, cq, zre, zim, bf1, bf2, &Fp, &Fq, &G, &Qph);

        /* Analyze support disjointness and Pauli spectrum of minimizer */
        double thresh = 0.01 / D; /* c_r^2 < 0.01/D ~ "zero" */
        int cnt_p_zero = 0, cnt_q_zero = 0, cnt_both_nz = 0, cnt_both_zero = 0;
        double max_cp2 = 0.0, max_cq2 = 0.0;
        for (int r = 1; r < N; r++) {
            double p2 = cp[r]*cp[r], q2 = cq[r]*cq[r];
            if (p2 > max_cp2) max_cp2 = p2;
            if (q2 > max_cq2) max_cq2 = q2;
            int pz = (p2 < thresh), qz = (q2 < thresh);
            if (pz) cnt_p_zero++;
            if (qz) cnt_q_zero++;
            if (!pz && !qz) cnt_both_nz++;
            if (pz && qz) cnt_both_zero++;
        }
        double min_wp, max_wp, min_wq, max_wq;
        compute_sym_stats(D, best_pr, best_pi, &min_wp, &max_wp);
        compute_sym_stats(D, best_qr, best_qi, &min_wq, &max_wq);

        /* Also check best relative phase e^{i theta} for Q_phase on this pair! */
        double best_Qph_rot = Qph;
        for (int k = 0; k < 64; k++) {
            double th = 3.14159265358979323846 * k / 64.0;
            double ct = cos(th), st = sin(th);
            double qrot = 0.0;
            for (int r = 0; r < N; r++) {
                double rr = ct * zre[r] - st * zim[r];
                double ri = st * zre[r] + ct * zim[r];
                double d2 = rr*rr - ri*ri;
                qrot += d2 * d2;
            }
            if (qrot < best_Qph_rot) best_Qph_rot = qrot;
        }
        double F_lift = best_J + 0.5 * best_Qph_rot;

        printf("m=%d (D=%2d, n=m+1=%d): J_m* = %.6f | F+=%.5f F-=%.5f C=%.5f | F_lift=%.5f (Qph_min=%.5f) | J_real=%.5f\n",
               m, D, m+1, best_J, Fp, Fq, G - 1.0, F_lift, best_Qph_rot, best_J_real);
        printf("    nz_counts (of %4d): p_zero=%4d q_zero=%4d both_nz=%4d both_0=%4d | max c+^2=%.4f (%.2f/D) max c-^2=%.4f (%.2f/D)\n",
               N - 1, cnt_p_zero, cnt_q_zero, cnt_both_nz, cnt_both_zero,
               max_cp2, max_cp2 * D, max_cq2, max_cq2 * D);
        printf("    sym w_p: phi+ in [%.4f, %.4f], phi- in [%.4f, %.4f]  (ideal 2/(D+1)=%.4f)\n",
               min_wp, max_wp, min_wq, max_wq, 2.0 / (D + 1.0));

        /* Also check weighted J_m with |delta| = 1/sqrt(2D+1) (exact bound at n=m+1) */
        double delta = 1.0 / sqrt(2.0 * D + 1.0);
        double wp_e = 0.5 * (1.0 + delta), wm_e = 0.5 * (1.0 - delta);
        double ap_e = 2.0 * pow(wp_e, 4), aq_e = 2.0 * pow(wm_e, 4), bg_e = 20.0 * wp_e*wp_e*wm_e*wm_e;
        double best_Jwt = 1e30;
        for (int t = 0; t < (n_rest > 25 ? 25 : n_rest); t++) {
            random_haar_state(D, pr, pi);
            random_haar_state(D, qr, qi);
            double val = optimize_J_pair(D, ap_e, aq_e, bg_e, pr, pi, qr, qi, max_it, 0, 0);
            if (val < best_Jwt) best_Jwt = val;
        }
        /* Check weighted J with optimal free w_+ in [0.5, 0.9] just to see Hoggar asymmetry effect */
        double best_Jfree = best_Jwt;
        double best_wfree = wp_e;
        if (m <= 4) {
            for (int wi = 1; wi <= 7; wi++) {
                double w1 = 0.5 + 0.05 * wi, w2 = 1.0 - w1;
                double ap1 = 2.0*pow(w1,4), aq1 = 2.0*pow(w2,4), bg1 = 20.0*w1*w1*w2*w2;
                for (int t = 0; t < 12; t++) {
                    random_haar_state(D, pr, pi); random_haar_state(D, qr, qi);
                    double val = optimize_J_pair(D, ap1, aq1, bg1, pr, pi, qr, qi, 400, 0, 0);
                    if (val < best_Jfree) { best_Jfree = val; best_wfree = w1; }
                }
            }
        }
        printf("    weighted J_m (|delta|=1/sqrt(d+1)=%.4f): %.6f | free-w J_m: %.6f (at w+=%.2f)\n\n",
               delta, best_Jwt, best_Jfree, best_wfree);
        fflush(stdout);

        free(best_pr); free(best_pi); free(best_qr); free(best_qi);
        free(pr); free(pi); free(qr); free(qi);
        free(cp); free(cq); free(zre); free(zim); free(bf1); free(bf2);
    }

    printf("=== PART 3: PAULI-SLICING ANATOMY OF MIN-F_n EXTREMAL STATES (n = 3..6) ===\n");
    for (int n = 3; n <= 6; n++) {
        int d = 1 << n;
        double *re = malloc(sizeof(double)*d), *im = malloc(sizeof(double)*d);
        double *bre = malloc(sizeof(double)*d), *bim = malloc(sizeof(double)*d);
        double best_F = 1e30;
        int nr = (n <= 4) ? 40 : (n == 5 ? 25 : 12);
        for (int t = 0; t < nr; t++) {
            random_haar_state(d, re, im);
            double f = optimize_Fn_single(d, re, im, 400);
            if (f < best_F) {
                best_F = f;
                memcpy(bre, re, sizeof(double)*d); memcpy(bim, im, sizeof(double)*d);
            }
        }
        char lbl[32]; sprintf(lbl, "min-F_%d (Z1)", n);
        verify_slicing_identity(n, lbl, bre, bim);
        free(re); free(im); free(bre); free(bim);
    }

    return 0;
}
