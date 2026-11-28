/*
 * stage17_probe6_hinge_and_primes.c
 *
 *  Part 1: Hard-cap trade-off curve C_min(tau) subject to max_{r!=0} |c_r^±|^2 <= tau
 *          for F_2^m (m = 2, 3, 4) and Z_D (D = 5, 7, 8).
 *          Tests whether C = 0 strictly forces a stabilizer (max|c_r|^2 = 1) AND
 *          measures the quantitative scaling law C_min(tau) vs (1 - tau) and D!
 *  Part 2: High-precision convergence of J_{Z_D}^* on primes D = 5, 7, 11, 13, 17, 19
 *          and powers of 2 D = 8, 16, 32 (more starts & iterations), plus symmetry check.
 *  Part 3: Minimum F_m(phi_real) on F_2^m (m = 2..6) vs 3 - 2/D floor.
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

static uint64_t rng_state = 0x123456789abcdef1ULL;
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
static void rand_real_state(double complex *v, int D) {
    for (int i = 0; i < D; i++) v[i] = randn();
    normalize(v, D);
}

static void fwht_c(double complex *a, int D) {
    for (int len = 1; len < D; len <<= 1) {
        for (int i = 0; i < D; i += len << 1) {
            for (int j = 0; j < len; j++) {
                double complex u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
        }
    }
}
static inline int parity_u(int x) { return __builtin_parity(x); }

static void compute_pauli_f2(const double complex *u, int m, double *c_out) {
    int D = 1 << m;
    double complex *buf = (double complex *)malloc(sizeof(double complex) * D);
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) buf[x] = conj(u[x]) * u[x ^ a];
        fwht_c(buf, D);
        for (int b = 0; b < D; b++) {
            double complex ph = parity_u(a & b) ? I : 1.0;
            c_out[(a << m) | b] = creal(ph * buf[b]);
        }
    }
    free(buf);
}
static void apply_pauli_lincomb_f2(const double *alpha, const double complex *u, int m, double complex *out) {
    int D = 1 << m;
    double complex *buf = (double complex *)malloc(sizeof(double complex) * D);
    for (int x = 0; x < D; x++) out[x] = 0.0;
    for (int a = 0; a < D; a++) {
        for (int b = 0; b < D; b++) {
            double complex ph = parity_u(a & b) ? I : 1.0;
            buf[b] = alpha[(a << m) | b] * ph;
        }
        fwht_c(buf, D);
        for (int x = 0; x < D; x++) out[x] += buf[x] * u[x ^ a];
    }
    free(buf);
}

typedef struct { double Fp, Fm, C, J, max_cp2, max_cm2, obj; } EvalRes;

/* F_2^m objective: C + pen * sum_{r!=0} (max(0, c_r+^2 - tau)^2 + max(0, c_r-^2 - tau)^2) */
static EvalRes eval_hinge_f2(const double complex *u, const double complex *v, int m,
                             double tau, double pen, double complex *gu, double complex *gv) {
    int D = 1 << m, N = D * D;
    double *cu = (double *)malloc(sizeof(double) * N);
    double *cv = (double *)malloc(sizeof(double) * N);
    double *au = (double *)malloc(sizeof(double) * N);
    double *av = (double *)malloc(sizeof(double) * N);
    compute_pauli_f2(u, m, cu);
    compute_pauli_f2(v, m, cv);

    double Fp = 1.0, Fm = 1.0, C = 0.0, hpen = 0.0, mxp = 0.0, mxm = 0.0;
    au[0] = 0.0; av[0] = 0.0;
    for (int r = 1; r < N; r++) {
        double x = cu[r], y = cv[r], x2 = x*x, y2 = y*y;
        Fp += x2*x2; Fm += y2*y2; C += x2*y2;
        if (x2 > mxp) mxp = x2;
        if (y2 > mxm) mxm = y2;
        double du = 2.0 * y2 * x;
        double dv = 2.0 * x2 * y;
        if (x2 > tau) {
            double ex = x2 - tau;
            hpen += ex * ex;
            du += 4.0 * pen * ex * x;
        }
        if (y2 > tau) {
            double ex = y2 - tau;
            hpen += ex * ex;
            dv += 4.0 * pen * ex * y;
        }
        au[r] = du; av[r] = dv;
    }
    if (gu && gv) {
        apply_pauli_lincomb_f2(au, u, m, gu);
        apply_pauli_lincomb_f2(av, v, m, gv);
        double d1 = 0.0, d2 = 0.0;
        for (int i = 0; i < D; i++) { d1 += creal(conj(u[i])*gu[i]); d2 += creal(conj(v[i])*gv[i]); }
        for (int i = 0; i < D; i++) { gu[i] -= d1*u[i]; gv[i] -= d2*v[i]; }
    }
    free(cu); free(cv); free(au); free(av);
    EvalRes R = {Fp, Fm, C, 0.125*(Fp+Fm) + 1.25*(1.0+C), mxp, mxm, C + pen*hpen};
    return R;
}

static EvalRes opt_hinge_f2(double complex *u, double complex *v, int m,
                            double tau, double pen, int max_iter) {
    int D = 1 << m;
    double complex *gu = malloc(sizeof(double complex)*D), *gv = malloc(sizeof(double complex)*D);
    double complex *un = malloc(sizeof(double complex)*D), *vn = malloc(sizeof(double complex)*D);
    double complex *uo = malloc(sizeof(double complex)*D), *vo = malloc(sizeof(double complex)*D);
    double complex *guo = malloc(sizeof(double complex)*D), *gvo = malloc(sizeof(double complex)*D);
    EvalRes cur = eval_hinge_f2(u, v, m, tau, pen, gu, gv);
    double step = 0.02;
    for (int it = 0; it < max_iter; it++) {
        double g2 = 0.0;
        for (int i = 0; i < D; i++) g2 += creal(conj(gu[i])*gu[i] + conj(gv[i])*gv[i]);
        if (g2 < 1e-22) break;
        memcpy(uo, u, sizeof(double complex)*D); memcpy(vo, v, sizeof(double complex)*D);
        memcpy(guo, gu, sizeof(double complex)*D); memcpy(gvo, gv, sizeof(double complex)*D);
        double t = step; EvalRes cand = cur; int ok = 0;
        for (int ls = 0; ls < 30; ls++) {
            for (int i = 0; i < D; i++) { un[i] = u[i] - t*gu[i]; vn[i] = v[i] - t*gv[i]; }
            normalize(un, D); normalize(vn, D);
            cand = eval_hinge_f2(un, vn, m, tau, pen, NULL, NULL);
            if (cand.obj <= cur.obj - 1e-4*t*g2) { ok = 1; break; }
            t *= 0.5;
        }
        if (!ok && cand.obj >= cur.obj) break;
        memcpy(u, un, sizeof(double complex)*D); memcpy(v, vn, sizeof(double complex)*D);
        cur = eval_hinge_f2(u, v, m, tau, pen, gu, gv);
        double ss = 0.0, sy = 0.0;
        for (int i = 0; i < D; i++) {
            double complex su = u[i]-uo[i], sv = v[i]-vo[i], yu = gu[i]-guo[i], yv = gv[i]-gvo[i];
            ss += creal(conj(su)*su + conj(sv)*sv); sy += creal(conj(su)*yu + conj(sv)*yv);
        }
        step = (sy > 1e-20) ? fmin(fmax(ss/sy, 1e-6), 1.0) : fmin(t*2.0, 0.2);
    }
    free(gu); free(gv); free(un); free(vn); free(uo); free(vo); free(guo); free(gvo);
    return cur;
}

/* ==================== Z_D engine ==================== */
typedef struct { int D; double complex *dft; } ZDPre;
static ZDPre init_zd(int D) {
    ZDPre P = {D, malloc(sizeof(double complex)*D*D)};
    for (int b = 0; b < D; b++)
        for (int x = 0; x < D; x++) {
            double ang = 2.0 * M_PI * ((b * x) % D) / (double)D;
            P.dft[b*D + x] = cos(ang) + I * sin(ang);
        }
    return P;
}
static void compute_wh_zd(const ZDPre *P, const double complex *u, double complex *c) {
    int D = P->D;
    double complex *prod = malloc(sizeof(double complex)*D);
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) prod[x] = conj(u[x]) * u[(x + a) % D];
        for (int b = 0; b < D; b++) {
            double complex s = 0.0; const double complex *row = P->dft + b*D;
            for (int x = 0; x < D; x++) s += row[x] * prod[x];
            c[a*D + b] = s;
        }
    }
    free(prod);
}
static EvalRes eval_zd(const ZDPre *P, const double complex *u, const double complex *v,
                       double wF, double wC, double tau, double pen,
                       double complex *gu, double complex *gv) {
    int D = P->D, N = D * D;
    double complex *cu = malloc(sizeof(double complex)*N), *cv = malloc(sizeof(double complex)*N);
    double *wu = malloc(sizeof(double)*N), *wv = malloc(sizeof(double)*N);
    compute_wh_zd(P, u, cu); compute_wh_zd(P, v, cv);
    double Fp = 1.0, Fm = 1.0, C = 0.0, hpen = 0.0, mxp = 0.0, mxm = 0.0;
    wu[0] = 0.0; wv[0] = 0.0;
    for (int r = 1; r < N; r++) {
        double x2 = creal(cu[r])*creal(cu[r]) + cimag(cu[r])*cimag(cu[r]);
        double y2 = creal(cv[r])*creal(cv[r]) + cimag(cv[r])*cimag(cv[r]);
        Fp += x2*x2; Fm += y2*y2; C += x2*y2;
        if (x2 > mxp) mxp = x2;
        if (y2 > mxm) mxm = y2;
        double du = 2.0*wF*x2 + wC*y2;
        double dv = 2.0*wF*y2 + wC*x2;
        if (pen > 0.0 && x2 > tau) { double ex = x2 - tau; hpen += ex*ex; du += 2.0*pen*ex; }
        if (pen > 0.0 && y2 > tau) { double ex = y2 - tau; hpen += ex*ex; dv += 2.0*pen*ex; }
        wu[r] = du; wv[r] = dv;
    }
    if (gu && gv) {
        for (int x = 0; x < D; x++) { gu[x] = 0.0; gv[x] = 0.0; }
        double complex *tu1 = malloc(sizeof(double complex)*D), *tu2 = malloc(sizeof(double complex)*D);
        double complex *tv1 = malloc(sizeof(double complex)*D), *tv2 = malloc(sizeof(double complex)*D);
        for (int a = 0; a < D; a++) {
            for (int x = 0; x < D; x++) { tu1[x]=0; tu2[x]=0; tv1[x]=0; tv2[x]=0; }
            for (int b = 0; b < D; b++) {
                int r = a*D + b; if (r == 0) continue;
                double complex au = wu[r]*conj(cu[r]), av = wv[r]*conj(cv[r]);
                double complex bu = wu[r]*cu[r],       bv = wv[r]*cv[r];
                const double complex *row = P->dft + b*D;
                for (int x = 0; x < D; x++) {
                    int xm = (x - a + D) % D;
                    tu1[x] += au * row[x];       tv1[x] += av * row[x];
                    tu2[x] += bu * conj(row[xm]); tv2[x] += bv * conj(row[xm]);
                }
            }
            for (int x = 0; x < D; x++) {
                int xp = (x + a) % D, xm = (x - a + D) % D;
                gu[x] += tu1[x]*u[xp] + tu2[x]*u[xm];
                gv[x] += tv1[x]*v[xp] + tv2[x]*v[xm];
            }
        }
        double d1 = 0.0, d2 = 0.0;
        for (int i = 0; i < D; i++) { d1 += creal(conj(u[i])*gu[i]); d2 += creal(conj(v[i])*gv[i]); }
        for (int i = 0; i < D; i++) { gu[i] -= d1*u[i]; gv[i] -= d2*v[i]; }
        free(tu1); free(tu2); free(tv1); free(tv2);
    }
    free(cu); free(cv); free(wu); free(wv);
    EvalRes R = {Fp, Fm, C, 0.125*(Fp+Fm) + 1.25*(1.0+C), mxp, mxm, wF*(Fp+Fm) + wC*C + pen*hpen};
    return R;
}

static EvalRes opt_zd(const ZDPre *P, double complex *u, double complex *v,
                      double wF, double wC, double tau, double pen, int max_iter) {
    int D = P->D;
    double complex *gu = malloc(sizeof(double complex)*D), *gv = malloc(sizeof(double complex)*D);
    double complex *un = malloc(sizeof(double complex)*D), *vn = malloc(sizeof(double complex)*D);
    double complex *uo = malloc(sizeof(double complex)*D), *vo = malloc(sizeof(double complex)*D);
    double complex *guo = malloc(sizeof(double complex)*D), *gvo = malloc(sizeof(double complex)*D);
    EvalRes cur = eval_zd(P, u, v, wF, wC, tau, pen, gu, gv);
    double step = 0.05;
    for (int it = 0; it < max_iter; it++) {
        double g2 = 0.0;
        for (int i = 0; i < D; i++) g2 += creal(conj(gu[i])*gu[i] + conj(gv[i])*gv[i]);
        if (g2 < 1e-24) break;
        memcpy(uo, u, sizeof(double complex)*D); memcpy(vo, v, sizeof(double complex)*D);
        memcpy(guo, gu, sizeof(double complex)*D); memcpy(gvo, gv, sizeof(double complex)*D);
        double t = step; EvalRes cand = cur; int ok = 0;
        for (int ls = 0; ls < 30; ls++) {
            for (int i = 0; i < D; i++) { un[i] = u[i] - t*gu[i]; vn[i] = v[i] - t*gv[i]; }
            normalize(un, D); normalize(vn, D);
            cand = eval_zd(P, un, vn, wF, wC, tau, pen, NULL, NULL);
            if (cand.obj <= cur.obj - 1e-4*t*g2) { ok = 1; break; }
            t *= 0.5;
        }
        if (!ok && cand.obj >= cur.obj) break;
        memcpy(u, un, sizeof(double complex)*D); memcpy(v, vn, sizeof(double complex)*D);
        cur = eval_zd(P, u, v, wF, wC, tau, pen, gu, gv);
        double ss = 0.0, sy = 0.0;
        for (int i = 0; i < D; i++) {
            double complex su = u[i]-uo[i], sv = v[i]-vo[i], yu = gu[i]-guo[i], yv = gv[i]-gvo[i];
            ss += creal(conj(su)*su + conj(sv)*sv); sy += creal(conj(su)*yu + conj(sv)*yv);
        }
        step = (sy > 1e-20) ? fmin(fmax(ss/sy, 1e-6), 1.0) : fmin(t*2.0, 0.3);
    }
    free(gu); free(gv); free(un); free(vn); free(uo); free(vo); free(guo); free(gvo);
    return cur;
}

/* Single real-state F_m minimization on F_2^m */
static double min_F_real_f2(int m, int trials, int iters) {
    int D = 1 << m, N = D * D;
    double *c = malloc(sizeof(double)*N), *a = malloc(sizeof(double)*N);
    double complex *u = malloc(sizeof(double complex)*D), *g = malloc(sizeof(double complex)*D);
    double complex *un = malloc(sizeof(double complex)*D), *uo = malloc(sizeof(double complex)*D), *go = malloc(sizeof(double complex)*D);
    double bestF = 1e9;
    for (int tr = 0; tr < trials; tr++) {
        rand_real_state(u, D);
        double step = 0.05;
        compute_pauli_f2(u, m, c);
        double F = 1.0; a[0] = 0.0;
        for (int r = 1; r < N; r++) { F += c[r]*c[r]*c[r]*c[r]; a[r] = 4.0*c[r]*c[r]*c[r]; }
        apply_pauli_lincomb_f2(a, u, m, g);
        double d = 0.0;
        for (int i = 0; i < D; i++) { g[i] = creal(g[i]); d += creal(u[i])*creal(g[i]); }
        for (int i = 0; i < D; i++) g[i] -= d*u[i];
        for (int it = 0; it < iters; it++) {
            double g2 = 0.0;
            for (int i = 0; i < D; i++) g2 += creal(g[i])*creal(g[i]);
            if (g2 < 1e-22) break;
            memcpy(uo, u, sizeof(double complex)*D); memcpy(go, g, sizeof(double complex)*D);
            double t = step, candF = F; int ok = 0;
            for (int ls = 0; ls < 25; ls++) {
                for (int i = 0; i < D; i++) un[i] = creal(u[i]) - t*creal(g[i]);
                normalize(un, D);
                compute_pauli_f2(un, m, c);
                candF = 1.0; for (int r = 1; r < N; r++) candF += c[r]*c[r]*c[r]*c[r];
                if (candF <= F - 1e-4*t*g2) { ok = 1; break; }
                t *= 0.5;
            }
            if (!ok && candF >= F) break;
            memcpy(u, un, sizeof(double complex)*D); F = candF;
            a[0] = 0.0; for (int r = 1; r < N; r++) a[r] = 4.0*c[r]*c[r]*c[r];
            apply_pauli_lincomb_f2(a, u, m, g);
            d = 0.0; for (int i = 0; i < D; i++) { g[i] = creal(g[i]); d += creal(u[i])*creal(g[i]); }
            for (int i = 0; i < D; i++) g[i] -= d*u[i];
            double ss = 0.0, sy = 0.0;
            for (int i = 0; i < D; i++) {
                double s = creal(u[i]-uo[i]), y = creal(g[i]-go[i]);
                ss += s*s; sy += s*y;
            }
            step = (sy > 1e-20) ? fmin(fmax(ss/sy, 1e-6), 1.0) : fmin(t*2.0, 0.3);
        }
        if (F < bestF) bestF = F;
    }
    free(c); free(a); free(u); free(g); free(un); free(uo); free(go);
    return bestF;
}

int main(void) {
    printf("=== STAGE 17 PROBE 6: HARD-CAP C_min(tau), Z_p PRIMES & REAL-STATE F_m ===\n\n");

    double taus[] = {0.90, 0.75, 0.60, 0.45, 0.30};
    int ntau = 5;

    printf("--- PART 1A: F_2^m Hard-Cap C_min(tau) (pen=500) ---\n");
    for (int m = 2; m <= 4; m++) {
        int D = 1 << m;
        int trials = (m <= 3) ? 25 : 10;
        int iters = (m <= 3) ? 500 : 400;
        double complex *u = malloc(sizeof(double complex)*D), *v = malloc(sizeof(double complex)*D);
        printf("  F_2^%d (D=%d):\n", m, D);
        for (int ti = 0; ti < ntau; ti++) {
            double tau = taus[ti];
            EvalRes best = {0}; best.obj = 1e9;
            for (int tr = 0; tr < trials; tr++) {
                rand_state(u, D); rand_state(v, D);
                EvalRes e = opt_hinge_f2(u, v, m, tau, 500.0, iters);
                if (e.obj < best.obj) best = e;
            }
            printf("    tau=%.2f: min_C=%.6f, max_c2=(%.4f,%.4f), F+=%.3f, F-=%.3f, J=%.5f, C/(1-tau)^2=%.4f\n",
                   tau, best.C, best.max_cp2, best.max_cm2, best.Fp, best.Fm, best.J,
                   best.C / ((1.0 - tau)*(1.0 - tau)));
        }
        free(u); free(v);
    }

    printf("\n--- PART 1B: Z_D Hard-Cap C_min(tau) (pen=500) on D = 5, 7, 8 ---\n");
    int hDs[] = {5, 7, 8};
    for (int di = 0; di < 3; di++) {
        int D = hDs[di];
        ZDPre P = init_zd(D);
        double complex *u = malloc(sizeof(double complex)*D), *v = malloc(sizeof(double complex)*D);
        printf("  Z_%d:\n", D);
        for (int ti = 0; ti < ntau; ti++) {
            double tau = taus[ti];
            EvalRes best = {0}; best.obj = 1e9;
            for (int tr = 0; tr < 20; tr++) {
                rand_state(u, D); rand_state(v, D);
                EvalRes e = opt_zd(&P, u, v, 0.0, 1.0, tau, 500.0, 500);
                if (e.obj < best.obj) best = e;
            }
            printf("    tau=%.2f: min_C=%.6f, max_c2=(%.4f,%.4f), F+=%.3f, F-=%.3f, J=%.5f, C/(1-tau)^2=%.4f\n",
                   tau, best.C, best.max_cp2, best.max_cm2, best.Fp, best.Fm, best.J,
                   best.C / ((1.0 - tau)*(1.0 - tau)));
        }
        free(u); free(v); free(P.dft);
    }

    printf("\n--- PART 2: High-Precision J_{Z_D}^* on Primes D=5,7,11,13,17,19 & Powers of 2 D=8,16,32 ---\n");
    int pDs[] = {5, 7, 8, 11, 13, 16, 17, 19, 32};
    int npD = (int)(sizeof(pDs)/sizeof(pDs[0]));
    printf("%4s | %10s | %10s | %7s %7s | %8s | %13s\n",
           "D", "min J_ZD*", "surplus", "F+", "F-", "C_at_J*", "max|c|^2");
    for (int di = 0; di < npD; di++) {
        int D = pDs[di];
        ZDPre P = init_zd(D);
        double complex *u = malloc(sizeof(double complex)*D), *v = malloc(sizeof(double complex)*D);
        int trials = (D <= 13) ? 20 : (D <= 19 ? 14 : 10);
        int iters  = (D <= 13) ? 800 : (D <= 19 ? 800 : 700);
        EvalRes best = {0}; best.J = 1e9;
        for (int tr = 0; tr < trials; tr++) {
            rand_state(u, D); rand_state(v, D);
            EvalRes e = opt_zd(&P, u, v, 0.125, 1.25, 2.0, 0.0, iters);
            if (e.J < best.J) best = e;
        }
        double floor_val = 2.0 - 1.0 / (D + 1.0);
        printf("%4d | %10.6f | %+10.6f | %7.4f %7.4f | %8.5f | (%.4f,%.4f)\n",
               D, best.J, best.J - floor_val, best.Fp, best.Fm, best.C, best.max_cp2, best.max_cm2);
        fflush(stdout);
        free(u); free(v); free(P.dft);
    }

    printf("\n--- PART 3: Single Real-State min F_m(phi_real) on F_2^m (m = 2..6) ---\n");
    for (int m = 2; m <= 6; m++) {
        int D = 1 << m;
        int trials = (m <= 4) ? 40 : (m == 5 ? 20 : 8);
        int iters  = (m <= 4) ? 500 : 400;
        double fmin = min_F_real_f2(m, trials, iters);
        printf("  m=%d (D=%2d): min F_real = %.6f  (floor 3 - 2/D = %.6f, excess = %+.6f)\n",
               m, D, fmin, 3.0 - 2.0/D, fmin - (3.0 - 2.0/D));
    }
    return 0;
}
