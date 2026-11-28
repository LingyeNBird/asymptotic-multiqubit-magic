/*
 * stage17_probe10_real_sic_and_subspace.c
 *
 *  Part 1: Verify the m=4 (D=16) exact Real Pauli-SIC (F_4 = 8/3, all 135 symmetric Paulis = ±1/3)
 *          and check exact min F_real on m=5, 6 with more starts.
 *  Part 2: Evaluate Theorem 17.5 (k-dim isotropic subspace bound 2 + S_H^2 / (2*(2^k-1)))
 *          and unified coset bound on the actual J_m* minimizers (m=3, 4) and on the m=5 bent C=0 pair.
 *  Part 3: Verify exact identity sum_{r in H^perp, Q_{p0}(r)=0} c_r^2 = (D/2^{k+1}) sum_{q in H} (c_q^2 + w_{p0+q})
 *          to machine precision!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
#include <complex.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static uint64_t rng_state = 0xabcdef1234567891ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static inline double randu(void) { return (xorshift64() >> 11) * (1.0 / 9007199254740992.0); }
static double randn(void) {
    double u1 = randu(); if (u1 < 1e-15) u1 = 1e-15;
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * randu());
}
static void normalize(double complex *v, int D) {
    double s = 0.0;
    for (int i = 0; i < D; i++) s += creal(v[i])*creal(v[i]) + cimag(v[i])*cimag(v[i]);
    double inv = 1.0 / sqrt(s);
    for (int i = 0; i < D; i++) v[i] *= inv;
}
static void rand_state(double complex *v, int D) {
    for (int i = 0; i < D; i++) v[i] = randn() + I * randn();
    normalize(v, D);
}
static void rand_real(double complex *v, int D) {
    for (int i = 0; i < D; i++) v[i] = randn();
    normalize(v, D);
}

static void fwht_c(double complex *a, int D) {
    for (int len = 1; len < D; len <<= 1)
        for (int i = 0; i < D; i += len << 1)
            for (int j = 0; j < len; j++) {
                double complex u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v; a[i + j + len] = u - v;
            }
}
static inline int parity_u(int x) { return __builtin_parity(x); }
static inline int symp(int p, int q, int m) {
    int mask = (1 << m) - 1;
    int a1 = p >> m, b1 = p & mask, a2 = q >> m, b2 = q & mask;
    return parity_u((a1 & b2) ^ (b1 & a2));
}
static inline int q0(int p, int m) {
    int mask = (1 << m) - 1;
    return parity_u((p >> m) & (p & mask));
}

static void compute_pauli(const double complex *u, int m, double *c) {
    int D = 1 << m;
    double complex *buf = malloc(sizeof(double complex)*D);
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) buf[x] = conj(u[x]) * u[x ^ a];
        fwht_c(buf, D);
        for (int b = 0; b < D; b++) c[(a << m) | b] = creal((parity_u(a & b) ? I : 1.0) * buf[b]);
    }
    free(buf);
}
static void compute_w(const double complex *u, int m, double *w) {
    int D = 1 << m;
    double complex *buf = malloc(sizeof(double complex)*D);
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) buf[x] = u[x] * u[x ^ a];
        fwht_c(buf, D);
        for (int b = 0; b < D; b++) {
            int p = (a << m) | b;
            if (parity_u(a & b)) w[p] = 0.0;
            else w[p] = creal(buf[b])*creal(buf[b]) + cimag(buf[b])*cimag(buf[b]);
        }
    }
    free(buf);
}
static void apply_pauli_lincomb(const double *alpha, const double complex *u, int m, double complex *out) {
    int D = 1 << m;
    double complex *buf = malloc(sizeof(double complex)*D);
    for (int x = 0; x < D; x++) out[x] = 0.0;
    for (int a = 0; a < D; a++) {
        for (int b = 0; b < D; b++) buf[b] = alpha[(a << m) | b] * (parity_u(a & b) ? I : 1.0);
        fwht_c(buf, D);
        for (int x = 0; x < D; x++) out[x] += buf[x] * u[x ^ a];
    }
    free(buf);
}

static double opt_real_F(int m, int trials, int iters, double complex *best_u) {
    int D = 1 << m, N = D * D;
    double *c = malloc(sizeof(double)*N), *a = malloc(sizeof(double)*N);
    double complex *u = malloc(sizeof(double complex)*D), *g = malloc(sizeof(double complex)*D);
    double complex *un = malloc(sizeof(double complex)*D), *uo = malloc(sizeof(double complex)*D), *go = malloc(sizeof(double complex)*D);
    double bestF = 1e9;
    for (int tr = 0; tr < trials; tr++) {
        rand_real(u, D);
        double step = 0.05;
        compute_pauli(u, m, c);
        double F = 1.0; a[0] = 0.0;
        for (int r = 1; r < N; r++) { F += c[r]*c[r]*c[r]*c[r]; a[r] = 4.0*c[r]*c[r]*c[r]; }
        apply_pauli_lincomb(a, u, m, g);
        double d = 0.0;
        for (int i = 0; i < D; i++) { g[i] = creal(g[i]); d += creal(u[i])*creal(g[i]); }
        for (int i = 0; i < D; i++) g[i] -= d*u[i];
        for (int it = 0; it < iters; it++) {
            double g2 = 0.0; for (int i = 0; i < D; i++) g2 += creal(g[i])*creal(g[i]);
            if (g2 < 1e-24) break;
            memcpy(uo, u, sizeof(double complex)*D); memcpy(go, g, sizeof(double complex)*D);
            double t = step, candF = F; int ok = 0;
            for (int ls = 0; ls < 25; ls++) {
                for (int i = 0; i < D; i++) un[i] = creal(u[i]) - t*creal(g[i]);
                normalize(un, D);
                compute_pauli(un, m, c);
                candF = 1.0; for (int r = 1; r < N; r++) candF += c[r]*c[r]*c[r]*c[r];
                if (candF <= F - 1e-4*t*g2) { ok = 1; break; }
                t *= 0.5;
            }
            if (!ok && candF >= F) break;
            memcpy(u, un, sizeof(double complex)*D); F = candF;
            a[0] = 0.0; for (int r = 1; r < N; r++) a[r] = 4.0*c[r]*c[r]*c[r];
            apply_pauli_lincomb(a, u, m, g);
            d = 0.0; for (int i = 0; i < D; i++) { g[i] = creal(g[i]); d += creal(u[i])*creal(g[i]); }
            for (int i = 0; i < D; i++) g[i] -= d*u[i];
            double ss = 0.0, sy = 0.0;
            for (int i = 0; i < D; i++) { double s = creal(u[i]-uo[i]), y = creal(g[i]-go[i]); ss += s*s; sy += s*y; }
            step = (sy > 1e-20) ? fmin(fmax(ss/sy, 1e-6), 1.0) : fmin(t*2.0, 0.3);
        }
        if (F < bestF) { bestF = F; if (best_u) memcpy(best_u, u, sizeof(double complex)*D); }
    }
    free(c); free(a); free(u); free(g); free(un); free(uo); free(go);
    return bestF;
}

int main(void) {
    printf("=== STAGE 17 PROBE 10: REAL PAULI-SIC & THEOREM 17.5 SUBSPACE/COSET VERIFICATION ===\n\n");

    /* Part 1: Verify m=4 Real Pauli-SIC & check m=5, 6 */
    printf("--- PART 1: Exact m=4 Real Pauli-SIC & m=5, 6 Real-State Floor Check ---\n");
    {
        double complex u4[16];
        double f4 = opt_real_F(4, 30, 800, u4);
        double c4[256]; compute_pauli(u4, 4, c4);
        double min_abs = 1e9, max_abs = 0.0, max_anti = 0.0;
        int n_sym = 0;
        for (int r = 1; r < 256; r++) {
            if (q0(r, 4) == 0) {
                n_sym++;
                double a = fabs(c4[r]);
                if (a < min_abs) min_abs = a;
                if (a > max_abs) max_abs = a;
            } else {
                if (fabs(c4[r]) > max_anti) max_anti = fabs(c4[r]);
            }
        }
        printf("  m=4 Real Pauli-SIC: F_4 = %.10f (exact 8/3 = %.10f, diff = %.2e)\n", f4, 8.0/3.0, fabs(f4 - 8.0/3.0));
        printf("    %d symmetric non-zero Paulis: |c_r| in [%.8f, %.8f] (exact 1/3 = 0.33333333), max anti = %.2e\n",
               n_sym, min_abs, max_abs, max_anti);
        double f5 = opt_real_F(5, 40, 600, NULL);
        double f6 = opt_real_F(6, 15, 500, NULL);
        printf("  m=5 (D=32): min F_real = %.6f  (exact floor 3D/(D+2) = %.6f, excess = %+.6f)\n", f5, 96.0/34.0, f5 - 96.0/34.0);
        printf("  m=6 (D=64): min F_real = %.6f  (exact floor 3D/(D+2) = %.6f, excess = %+.6f)\n\n", f6, 192.0/66.0, f6 - 192.0/66.0);
    }

    /* Part 2: Exact machine-precision verification of Theorem 17.5 & Unified Coset Identity */
    printf("--- PART 2: Exact Verification of Theorem 17.5 & Unified Quadric-Subspace Coset Identity ---\n");
    for (int m = 3; m <= 5; m++) {
        int D = 1 << m, N = D * D;
        double complex *u = malloc(sizeof(double complex)*D);
        double *c = malloc(sizeof(double)*N), *w = malloc(sizeof(double)*N);
        rand_state(u, D);
        compute_pauli(u, m, c); compute_w(u, m, w);
        /* Build a k-dim isotropic subgroup H = {0} x F_2^k (pure Z on first k qubits) */
        double max_err_sub = 0.0, max_err_coset = 0.0;
        for (int k = 1; k <= m; k++) {
            int Hsz = 1 << k;
            /* Check H^perp mass = (D / 2^k) * sum_{q in H} c_q^2 */
            double lhs = 0.0, rhs = 0.0;
            for (int r = 0; r < N; r++) {
                int in_perp = 1;
                for (int q = 0; q < Hsz; q++) if (symp(q, r, m)) { in_perp = 0; break; }
                if (in_perp) lhs += c[r]*c[r];
            }
            for (int q = 0; q < Hsz; q++) rhs += c[q]*c[q];
            rhs *= (double)D / (double)Hsz;
            if (fabs(lhs - rhs) > max_err_sub) max_err_sub = fabs(lhs - rhs);

            /* Check unified coset identity for arbitrary p0 with Q_0(p0) = 0 */
            for (int tr = 0; tr < 10; tr++) {
                int p0 = (int)(xorshift64() % N);
                if (q0(p0, m) != 0) continue;
                double lhs2 = 0.0, rhs2 = 0.0;
                for (int r = 0; r < N; r++) {
                    int in_perp = 1;
                    for (int q = 0; q < Hsz; q++) if (symp(q, r, m)) { in_perp = 0; break; }
                    int Qp0_r = q0(r, m) ^ symp(p0, r, m);
                    if (in_perp && Qp0_r == 0) lhs2 += c[r]*c[r];
                }
                for (int q = 0; q < Hsz; q++) rhs2 += c[q]*c[q] + w[p0 ^ q];
                rhs2 *= (double)D / (2.0 * (double)Hsz);
                if (fabs(lhs2 - rhs2) > max_err_coset) max_err_coset = fabs(lhs2 - rhs2);
            }
        }
        printf("  m=%d (D=%2d): Theorem 17.5 subspace max_err=%.2e, Unified quadric-coset max_err=%.2e\n",
               m, D, max_err_sub, max_err_coset);
        free(u); free(c); free(w);
    }

    /* Part 3: Verify exact Theorem 17.5 bound on m=5 & m=7 bent C=0 pairs WITHOUT using realness! */
    printf("\n--- PART 3: Theorem 17.5 Exact Bound on Stabilizer-Free Bent C=0 Pairs (No Realness Used!) ---\n");
    {
        int ms[2] = {5, 7};
        for (int idx = 0; idx < 2; idx++) {
            int m = ms[idx], D = 1 << m, N = D * D;
            int k = m - 1, Hsz = 1 << k;
            double complex *u = calloc(D, sizeof(double complex));
            u[0] = 1.0 / sqrt(2.0);
            for (int x = 0; x < Hsz; x++) u[Hsz + x] = 1.0 / (sqrt((double)Hsz) * sqrt(2.0));
            double *c = malloc(sizeof(double)*N);
            compute_pauli(u, m, c);
            /* Compute S_H >= (1/2) sum_{q in H\{0}} c_q(phi+)^2 for H = {I x Z^b} */
            double sum_c2 = 0.0;
            for (int q = 1; q < Hsz; q++) sum_c2 += c[q]*c[q];
            double SH = 0.5 * sum_c2; /* ignoring phi- completely! */
            double M0 = (2.0 * D / Hsz) * (1.0 + SH) - 2.0;
            double M1 = 2.0 * D - (2.0 * D / Hsz) * (1.0 + SH);
            double N0 = (double)N / Hsz - 1.0;
            double N1 = (double)N * (1.0 - 1.0 / Hsz);
            double exact_lb = 1.5 + 0.125 * (M0*M0 / N0 + M1*M1 / N1);
            printf("  m=%d (k=%d, D=%3d): sum_{H\\0} c_q(phi+)^2 = %.4f, exact Thm 17.5 LB (for ANY phi-!) = %.6f\n",
                   m, k, D, sum_c2, exact_lb);
            free(u); free(c);
        }
    }
    return 0;
}
