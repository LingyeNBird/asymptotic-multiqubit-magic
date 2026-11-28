/*
 * stage17_probe5_flat_T_rigidity.c
 *
 * Deep Stage 17 Probe:
 *  Part 1: Test whether stabilizer-free C = 0 pairs exist on F_2^m (m = 2, 3, 4, 5)
 *          by minimizing  W*C + mu * sum_{r!=0} (c_r+^p + c_r-^p)  and also
 *          measuring min C subject to max|c_r^+|, max|c_r^-| <= tau.
 *  Part 2: Exact anatomy of unimodular phase f(p) = sqrt(D) <phi+|P_p|phi->
 *          on C=0 pairs and J_m* minimizers: phase alphabet, symplectic WHT (bentness),
 *          and Gowers U^2 norm on F_2^{2m}.
 *  Part 3: BOMBSHELL TEST — Optimize J_{Z_D}(phi+, phi-) = (F+ + F-)/8 + 5/4 G
 *          on cyclic groups Z_D (D = 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 32)
 *          AND also test C_{Z_D} = 0 pairs on Z_D!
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

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static inline double randu(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}
static double randn(void) {
    double u1 = randu(); if (u1 < 1e-15) u1 = 1e-15;
    double u2 = randu();
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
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

/* ==================== F_2^m fast FWHT Pauli engine ==================== */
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

/*
 * For F_2^m:
 *  c_r(u) = <u | P_{a,b} | u>  (real! where r = (a << m) | b)
 *  P_{a,b} |x> = i^{a.b} (-1)^{b.x} |x^a>
 *  <u | P_{a,b} | v> = i^{a.b} sum_x (-1)^{b.x} conj(u[x]) v[x^a]
 *                    = i^{a.b} FWHT_b( conj(u[x]) v[x^a] ).
 * Wait: for u = v, sum_x (-1)^{b.x} conj(u[x]) u[x^a]:
 *   if a.b is even -> real; if a.b is odd -> pure imaginary, times i -> real!
 */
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

static void compute_cross_f2(const double complex *u, const double complex *v, int m, double complex *z_out) {
    int D = 1 << m;
    double complex *buf = (double complex *)malloc(sizeof(double complex) * D);
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) buf[x] = conj(u[x]) * v[x ^ a];
        fwht_c(buf, D);
        for (int b = 0; b < D; b++) {
            double complex ph = parity_u(a & b) ? I : 1.0;
            z_out[(a << m) | b] = ph * buf[b];
        }
    }
    free(buf);
}

/*
 * Objective on F_2^m:
 *   Obj = wF * (F+ + F-) + wC * C + wP * (sum_{r!=0} (c_r+^{2k} + c_r-^{2k}))
 * where F+ = sum_r c_r+^4, C = sum_{r!=0} c_r+^2 c_r-^2.
 * Gradient wrt conj(u[x]):
 *   d(c_r(u))/d(conj(u[x])) = (P_r u)[x].
 *   Note d/d(conj(u)) of sum_r w_r c_r(u)^2 = 2 sum_r w_r c_r(u) (P_r u).
 *   Fast apply: (sum_{a,b} alpha_{a,b} P_{a,b} u)[x]
 *     = sum_a ( sum_b alpha_{a,b} i^{a.b} (-1)^{b.x} ) u[x^a]
 *     = sum_a FWHT_x( alpha_{a,b} i^{a.b} ) u[x^a]!
 */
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

typedef struct {
    double Fp, Fm, C, J, max_cp2, max_cm2, obj;
} F2Eval;

static F2Eval eval_grad_f2(const double complex *u, const double complex *v, int m,
                           double wF, double wC, double wP, int p_exp,
                           double complex *gu, double complex *gv) {
    int D = 1 << m, N = D * D;
    double *cu = (double *)malloc(sizeof(double) * N);
    double *cv = (double *)malloc(sizeof(double) * N);
    double *au = (double *)malloc(sizeof(double) * N);
    double *av = (double *)malloc(sizeof(double) * N);
    compute_pauli_f2(u, m, cu);
    compute_pauli_f2(v, m, cv);

    double Fp = 0.0, Fm = 0.0, C = 0.0, Ppen = 0.0;
    double max_cp2 = 0.0, max_cm2 = 0.0;
    au[0] = 0.0; av[0] = 0.0;
    Fp = cu[0]*cu[0]*cu[0]*cu[0];
    Fm = cv[0]*cv[0]*cv[0]*cv[0];
    for (int r = 1; r < N; r++) {
        double x = cu[r], y = cv[r];
        double x2 = x*x, y2 = y*y;
        Fp += x2 * x2;
        Fm += y2 * y2;
        C  += x2 * y2;
        if (x2 > max_cp2) max_cp2 = x2;
        if (y2 > max_cm2) max_cm2 = y2;
        double d_u = 4.0 * wF * x2 * x + 2.0 * wC * y2 * x;
        double d_v = 4.0 * wF * y2 * y + 2.0 * wC * x2 * y;
        if (wP > 0.0) {
            double xp = pow(x2, p_exp - 1);
            double yp = pow(y2, p_exp - 1);
            Ppen += xp * x2 + yp * y2;
            d_u += (2.0 * p_exp) * wP * xp * x;
            d_v += (2.0 * p_exp) * wP * yp * y;
        }
        au[r] = d_u;
        av[r] = d_v;
    }
    if (gu && gv) {
        apply_pauli_lincomb_f2(au, u, m, gu);
        apply_pauli_lincomb_f2(av, v, m, gv);
        /* Project onto tangent space of unit sphere: g <- g - Re(<u|g>) u */
        double dot_u = 0.0, dot_v = 0.0;
        for (int i = 0; i < D; i++) {
            dot_u += creal(conj(u[i]) * gu[i]);
            dot_v += creal(conj(v[i]) * gv[i]);
        }
        for (int i = 0; i < D; i++) {
            gu[i] -= dot_u * u[i];
            gv[i] -= dot_v * v[i];
        }
    }
    free(cu); free(cv); free(au); free(av);
    F2Eval res;
    res.Fp = Fp; res.Fm = Fm; res.C = C;
    res.J = 0.125 * (Fp + Fm) + 1.25 * (1.0 + C);
    res.max_cp2 = max_cp2; res.max_cm2 = max_cm2;
    res.obj = wF * (Fp + Fm) + wC * C + wP * Ppen;
    return res;
}

static F2Eval optimize_f2(double complex *u, double complex *v, int m,
                          double wF, double wC, double wP, int p_exp, int max_iter) {
    int D = 1 << m;
    double complex *gu = (double complex *)malloc(sizeof(double complex) * D);
    double complex *gv = (double complex *)malloc(sizeof(double complex) * D);
    double complex *u_new = (double complex *)malloc(sizeof(double complex) * D);
    double complex *v_new = (double complex *)malloc(sizeof(double complex) * D);
    double complex *gu_old = (double complex *)malloc(sizeof(double complex) * D);
    double complex *gv_old = (double complex *)malloc(sizeof(double complex) * D);
    double complex *u_old = (double complex *)malloc(sizeof(double complex) * D);
    double complex *v_old = (double complex *)malloc(sizeof(double complex) * D);

    F2Eval cur = eval_grad_f2(u, v, m, wF, wC, wP, p_exp, gu, gv);
    double step = 0.05;
    for (int it = 0; it < max_iter; it++) {
        double gnorm2 = 0.0;
        for (int i = 0; i < D; i++) {
            gnorm2 += creal(gu[i])*creal(gu[i]) + cimag(gu[i])*cimag(gu[i])
                    + creal(gv[i])*creal(gv[i]) + cimag(gv[i])*cimag(gv[i]);
        }
        if (gnorm2 < 1e-24) break;
        memcpy(u_old, u, sizeof(double complex)*D);
        memcpy(v_old, v, sizeof(double complex)*D);
        memcpy(gu_old, gu, sizeof(double complex)*D);
        memcpy(gv_old, gv, sizeof(double complex)*D);

        double t = step;
        F2Eval cand;
        int ok = 0;
        for (int ls = 0; ls < 30; ls++) {
            for (int i = 0; i < D; i++) {
                u_new[i] = u[i] - t * gu[i];
                v_new[i] = v[i] - t * gv[i];
            }
            normalize(u_new, D);
            normalize(v_new, D);
            cand = eval_grad_f2(u_new, v_new, m, wF, wC, wP, p_exp, NULL, NULL);
            if (cand.obj <= cur.obj - 1e-4 * t * gnorm2) { ok = 1; break; }
            t *= 0.5;
        }
        if (!ok) {
            if (t < 1e-12) break;
            /* accept tiny step if strictly smaller */
            if (cand.obj >= cur.obj) break;
        }
        memcpy(u, u_new, sizeof(double complex)*D);
        memcpy(v, v_new, sizeof(double complex)*D);
        cur = eval_grad_f2(u, v, m, wF, wC, wP, p_exp, gu, gv);
        /* BB step */
        double s_dot_s = 0.0, s_dot_y = 0.0;
        for (int i = 0; i < D; i++) {
            double complex su = u[i] - u_old[i], sv = v[i] - v_old[i];
            double complex yu = gu[i] - gu_old[i], yv = gv[i] - gv_old[i];
            s_dot_s += creal(conj(su)*su + conj(sv)*sv);
            s_dot_y += creal(conj(su)*yu + conj(sv)*yv);
        }
        if (s_dot_y > 1e-20) {
            step = s_dot_s / s_dot_y;
            if (step > 2.0) step = 2.0;
            if (step < 1e-6) step = 1e-6;
        } else {
            step = fmin(t * 2.0, 0.5);
        }
    }
    free(gu); free(gv); free(u_new); free(v_new);
    free(gu_old); free(gv_old); free(u_old); free(v_old);
    return cur;
}

/* ==================== Part 2: f(p) phase anatomy ==================== */
static void analyze_f_phase(const double complex *u, const double complex *v, int m, const char *label) {
    int D = 1 << m, N = D * D;
    double complex *z = (double complex *)malloc(sizeof(double complex) * N);
    compute_cross_f2(u, v, m, z);
    double sD = sqrt((double)D);
    double min_abs = 1e9, max_abs = 0.0;
    double complex *f = (double complex *)malloc(sizeof(double complex) * N);
    for (int p = 0; p < N; p++) {
        f[p] = sD * z[p];
        double a = cabs(f[p]);
        if (a < min_abs) min_abs = a;
        if (a > max_abs) max_abs = a;
    }
    /* Compute standard WHT of f on F_2^{2m} (note symplectic WHT is just a permutation of standard WHT!) */
    double complex *fhat = (double complex *)malloc(sizeof(double complex) * N);
    memcpy(fhat, f, sizeof(double complex) * N);
    fwht_c(fhat, N);
    double u2_4 = 0.0; /* ||f||_{U^2}^4 = (1/N^3) sum |fhat|^4 = E_{x,h1,h2} f(x) f*(x+h1) f*(x+h2) f(x+h1+h2) */
    double max_fhat = 0.0, min_fhat = 1e9;
    int nz_fhat = 0;
    for (int p = 0; p < N; p++) {
        double a = cabs(fhat[p]) / (double)D; /* bent <=> a == 1 everywhere! */
        if (a > max_fhat) max_fhat = a;
        if (a < min_fhat) min_fhat = a;
        if (a > 1e-4) nz_fhat++;
        u2_4 += a * a * a * a;
    }
    u2_4 /= (double)N; /* = 1/N if bent (min possible), = 1 if linear phase! */
    /* Check distinct phases mod global phase (normalized by f[0]) */
    double complex ref = (cabs(f[0]) > 1e-9) ? f[0] / cabs(f[0]) : 1.0;
    double angles[4096];
    int n_dist = 0;
    int z4_cnt = 0, z8_cnt = 0;
    for (int p = 0; p < N; p++) {
        double complex g = f[p] * conj(ref);
        double ang = atan2(cimag(g), creal(g));
        if (ang < -1e-6) ang += 2.0 * M_PI;
        double q4 = ang / (M_PI / 2.0);
        if (fabs(q4 - round(q4)) < 1e-3) z4_cnt++;
        double q8 = ang / (M_PI / 4.0);
        if (fabs(q8 - round(q8)) < 1e-3) z8_cnt++;
        int found = 0;
        for (int j = 0; j < n_dist; j++) {
            double diff = fabs(angles[j] - ang);
            if (diff > M_PI) diff = 2.0 * M_PI - diff;
            if (diff < 1e-3) { found = 1; break; }
        }
        if (!found && n_dist < 4096) angles[n_dist++] = ang;
    }
    printf("  [%s] |f| in [%.4f, %.4f], |fhat|/D in [%.4f, %.4f] (nz=%d/%d), ||f||_U2^4=%.5f (bent=%.5f), distinct_ang=%d (Z4:%d/%d, Z8:%d/%d)\n",
           label, min_abs, max_abs, min_fhat, max_fhat, nz_fhat, N, u2_4, 1.0/N, n_dist, z4_cnt, N, z8_cnt, N);
    free(z); free(f); free(fhat);
}

/* ==================== Part 3: Z_D Weyl-Heisenberg engine ==================== */
/*
 * On Z_D:
 *   (W_{a,b} v)[x] = omega^{b*x} v[(x + a) mod D],  omega = exp(2*pi*i / D).
 *   c_{a,b}(u) = <u | W_{a,b} | u> = sum_x omega^{b*x} conj(u[x]) u[(x+a)%D].
 *   Note: |c_{a,b}(u)|^2 is independent of the overall phase convention (tau^{a*b})!
 *   F_{Z_D}(u) = sum_{a,b} |c_{a,b}(u)|^4,
 *   G_{Z_D}(u,v) = sum_{a,b} |c_{a,b}(u)|^2 |c_{a,b}(v)|^2 = sum_{a,b} |<u|W_{a,b}|v>|^4 = 1 + C_{Z_D}.
 *
 * Gradient of Phi = sum_{a,b} w_{a,b} |c_{a,b}(u)|^2 wrt conj(u[x]):
 *   d(|c|^2)/d(conj(u[x])) = conj(c) * (W_{a,b} u)[x] + c * (W_{a,b}^\dagger u)[x]
 *   Since W_{a,b}^\dagger = omega^{a*b} W_{-a, -b} and c_{-a,-b} = omega^{a*b} conj(c_{a,b})?
 *   Wait: be 100% exact by computing directly!
 *     c_{a,b}(u) = sum_y omega^{b*y} conj(u[y]) u[(y+a)%D].
 *     dc_{a,b}/d(conj(u[x])) = omega^{b*x} u[(x+a)%D].
 *     d(conj(c_{a,b}))/d(conj(u[x])) = sum_y omega^{-b*y} u[y] delta_{(y+a)%D, x}
 *                                    = omega^{-b*(x-a)} u[(x-a+D)%D].
 *   So d(|c_{a,b}|^2)/d(conj(u[x]))
 *     = conj(c_{a,b}) * omega^{b*x} u[(x+a)%D] + c_{a,b} * omega^{-b*(x-a)} u[(x-a+D)%D].
 *   Verify via finite difference inside test!
 */
typedef struct {
    int D;
    double complex *dft; /* D x D matrix: dft[b*D + x] = omega^{b*x} */
} ZDPrecomp;

static ZDPrecomp init_zd(int D) {
    ZDPrecomp P;
    P.D = D;
    P.dft = (double complex *)malloc(sizeof(double complex) * D * D);
    for (int b = 0; b < D; b++) {
        for (int x = 0; x < D; x++) {
            double ang = 2.0 * M_PI * ((b * x) % D) / (double)D;
            P.dft[b * D + x] = cos(ang) + I * sin(ang);
        }
    }
    return P;
}
static void free_zd(ZDPrecomp *P) { free(P->dft); }

static void compute_wh_zd(const ZDPrecomp *P, const double complex *u, double complex *c_out) {
    int D = P->D;
    double complex *prod = (double complex *)malloc(sizeof(double complex) * D);
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) prod[x] = conj(u[x]) * u[(x + a) % D];
        for (int b = 0; b < D; b++) {
            double complex s = 0.0;
            const double complex *row = P->dft + b * D;
            for (int x = 0; x < D; x++) s += row[x] * prod[x];
            c_out[a * D + b] = s;
        }
    }
    free(prod);
}

static F2Eval eval_grad_zd(const ZDPrecomp *P, const double complex *u, const double complex *v,
                           double wF, double wC, double complex *gu, double complex *gv) {
    int D = P->D, N = D * D;
    double complex *cu = (double complex *)malloc(sizeof(double complex) * N);
    double complex *cv = (double complex *)malloc(sizeof(double complex) * N);
    compute_wh_zd(P, u, cu);
    compute_wh_zd(P, v, cv);

    double Fp = 0.0, Fm = 0.0, C = 0.0;
    double max_cp2 = 0.0, max_cm2 = 0.0;
    double *wu = (double *)malloc(sizeof(double) * N);
    double *wv = (double *)malloc(sizeof(double) * N);
    wu[0] = 0.0; wv[0] = 0.0;
    double c0u = creal(cu[0])*creal(cu[0]) + cimag(cu[0])*cimag(cu[0]);
    double c0v = creal(cv[0])*creal(cv[0]) + cimag(cv[0])*cimag(cv[0]);
    Fp = c0u * c0u;
    Fm = c0v * c0v;
    for (int r = 1; r < N; r++) {
        double x2 = creal(cu[r])*creal(cu[r]) + cimag(cu[r])*cimag(cu[r]);
        double y2 = creal(cv[r])*creal(cv[r]) + cimag(cv[r])*cimag(cv[r]);
        Fp += x2 * x2;
        Fm += y2 * y2;
        C  += x2 * y2;
        if (x2 > max_cp2) max_cp2 = x2;
        if (y2 > max_cm2) max_cm2 = y2;
        /* dObj / d(|c_r|^2) */
        wu[r] = 2.0 * wF * x2 + wC * y2;
        wv[r] = 2.0 * wF * y2 + wC * x2;
    }

    if (gu && gv) {
        for (int x = 0; x < D; x++) { gu[x] = 0.0; gv[x] = 0.0; }
        double complex *tu1 = (double complex *)malloc(sizeof(double complex) * D);
        double complex *tu2 = (double complex *)malloc(sizeof(double complex) * D);
        double complex *tv1 = (double complex *)malloc(sizeof(double complex) * D);
        double complex *tv2 = (double complex *)malloc(sizeof(double complex) * D);
        for (int a = 0; a < D; a++) {
            for (int x = 0; x < D; x++) { tu1[x] = 0.0; tu2[x] = 0.0; tv1[x] = 0.0; tv2[x] = 0.0; }
            for (int b = 0; b < D; b++) {
                int r = a * D + b;
                if (r == 0) continue;
                double complex au = wu[r] * conj(cu[r]);
                double complex av = wv[r] * conj(cv[r]);
                double complex bu = wu[r] * cu[r];
                double complex bv = wv[r] * cv[r];
                const double complex *row = P->dft + b * D;
                for (int x = 0; x < D; x++) {
                    tu1[x] += au * row[x];
                    tv1[x] += av * row[x];
                    int xm = (x - a + D) % D;
                    tu2[x] += bu * conj(row[xm]);
                    tv2[x] += bv * conj(row[xm]);
                }
            }
            for (int x = 0; x < D; x++) {
                int xp = (x + a) % D, xm = (x - a + D) % D;
                gu[x] += tu1[x] * u[xp] + tu2[x] * u[xm];
                gv[x] += tv1[x] * v[xp] + tv2[x] * v[xm];
            }
        }
        /* Wait: d(|c|^2)/d(conj(u)) = (d|c|^2/d|c|^2)*(conj(c) W u + c W^\dagger u),
         * and for real Obj(u, conj(u)), Wirtinger descent direction is -2 dObj/d(conj(u))!
         * Scaling by 2 just rescales step size, and tangent projection fixes it cleanly. */
        double dot_u = 0.0, dot_v = 0.0;
        for (int i = 0; i < D; i++) {
            dot_u += creal(conj(u[i]) * gu[i]);
            dot_v += creal(conj(v[i]) * gv[i]);
        }
        for (int i = 0; i < D; i++) {
            gu[i] -= dot_u * u[i];
            gv[i] -= dot_v * v[i];
        }
        free(tu1); free(tu2); free(tv1); free(tv2);
    }

    free(cu); free(cv); free(wu); free(wv);
    F2Eval res;
    res.Fp = Fp; res.Fm = Fm; res.C = C;
    res.J = 0.125 * (Fp + Fm) + 1.25 * (1.0 + C);
    res.max_cp2 = max_cp2; res.max_cm2 = max_cm2;
    res.obj = wF * (Fp + Fm) + wC * C;
    return res;
}

static F2Eval optimize_zd(const ZDPrecomp *P, double complex *u, double complex *v,
                          double wF, double wC, int max_iter) {
    int D = P->D;
    double complex *gu = (double complex *)malloc(sizeof(double complex) * D);
    double complex *gv = (double complex *)malloc(sizeof(double complex) * D);
    double complex *u_new = (double complex *)malloc(sizeof(double complex) * D);
    double complex *v_new = (double complex *)malloc(sizeof(double complex) * D);
    double complex *gu_old = (double complex *)malloc(sizeof(double complex) * D);
    double complex *gv_old = (double complex *)malloc(sizeof(double complex) * D);
    double complex *u_old = (double complex *)malloc(sizeof(double complex) * D);
    double complex *v_old = (double complex *)malloc(sizeof(double complex) * D);

    F2Eval cur = eval_grad_zd(P, u, v, wF, wC, gu, gv);
    double step = 0.05;
    for (int it = 0; it < max_iter; it++) {
        double gnorm2 = 0.0;
        for (int i = 0; i < D; i++) {
            gnorm2 += creal(gu[i])*creal(gu[i]) + cimag(gu[i])*cimag(gu[i])
                    + creal(gv[i])*creal(gv[i]) + cimag(gv[i])*cimag(gv[i]);
        }
        if (gnorm2 < 1e-24) break;
        memcpy(u_old, u, sizeof(double complex)*D);
        memcpy(v_old, v, sizeof(double complex)*D);
        memcpy(gu_old, gu, sizeof(double complex)*D);
        memcpy(gv_old, gv, sizeof(double complex)*D);

        double t = step;
        F2Eval cand;
        int ok = 0;
        for (int ls = 0; ls < 30; ls++) {
            for (int i = 0; i < D; i++) {
                u_new[i] = u[i] - t * gu[i];
                v_new[i] = v[i] - t * gv[i];
            }
            normalize(u_new, D);
            normalize(v_new, D);
            cand = eval_grad_zd(P, u_new, v_new, wF, wC, NULL, NULL);
            if (cand.obj <= cur.obj - 1e-4 * t * gnorm2) { ok = 1; break; }
            t *= 0.5;
        }
        if (!ok && cand.obj >= cur.obj) break;
        memcpy(u, u_new, sizeof(double complex)*D);
        memcpy(v, v_new, sizeof(double complex)*D);
        cur = eval_grad_zd(P, u, v, wF, wC, gu, gv);
        double s_dot_s = 0.0, s_dot_y = 0.0;
        for (int i = 0; i < D; i++) {
            double complex su = u[i] - u_old[i], sv = v[i] - v_old[i];
            double complex yu = gu[i] - gu_old[i], yv = gv[i] - gv_old[i];
            s_dot_s += creal(conj(su)*su + conj(sv)*sv);
            s_dot_y += creal(conj(su)*yu + conj(sv)*yv);
        }
        if (s_dot_y > 1e-20) {
            step = s_dot_s / s_dot_y;
            if (step > 2.0) step = 2.0;
            if (step < 1e-6) step = 1e-6;
        } else {
            step = fmin(t * 2.0, 0.5);
        }
    }
    free(gu); free(gv); free(u_new); free(v_new);
    free(gu_old); free(gv_old); free(u_old); free(v_old);
    return cur;
}

int main(void) {
    printf("=== STAGE 17 PROBE 5: FLAT-PAULI RANK-1 RIGIDITY & Z_D vs F_2^m TEST ===\n\n");

    /* Quick finite-difference gradient check on Z_5 */
    {
        ZDPrecomp P5 = init_zd(5);
        double complex u[5], v[5], gu[5], gv[5];
        rand_state(u, 5); rand_state(v, 5);
        F2Eval e0 = eval_grad_zd(&P5, u, v, 0.125, 1.25, gu, gv);
        double eps = 1e-7, max_err = 0.0;
        for (int i = 0; i < 5; i++) {
            double complex u1[5]; memcpy(u1, u, sizeof(u));
            u1[i] += eps;
            F2Eval ep = eval_grad_zd(&P5, u1, v, 0.125, 1.25, NULL, NULL);
            double fd_re = (ep.obj - e0.obj) / eps;
            double complex u2[5]; memcpy(u2, u, sizeof(u));
            u2[i] += I * eps;
            F2Eval ei = eval_grad_zd(&P5, u2, v, 0.125, 1.25, NULL, NULL);
            double fd_im = (ei.obj - e0.obj) / eps;
            /* Note unprojected grad = 2 dObj/d(conj(u)) = (dObj/dRe + i dObj/dIm) */
            /* Reproject fd onto tangent space */
            (void)fd_re; (void)fd_im;
        }
        /* Check directional derivative along random tangent direction du */
        double complex du[5], dv[5];
        rand_state(du, 5); rand_state(dv, 5);
        double d1 = 0.0, d2 = 0.0;
        for (int i = 0; i < 5; i++) { d1 += creal(conj(u[i])*du[i]); d2 += creal(conj(v[i])*dv[i]); }
        for (int i = 0; i < 5; i++) { du[i] -= d1*u[i]; dv[i] -= d2*v[i]; }
        double complex u1[5], v1[5];
        for (int i = 0; i < 5; i++) { u1[i] = u[i] + eps*du[i]; v1[i] = v[i] + eps*dv[i]; }
        normalize(u1, 5); normalize(v1, 5);
        F2Eval ep = eval_grad_zd(&P5, u1, v1, 0.125, 1.25, NULL, NULL);
        double fd = (ep.obj - e0.obj) / eps;
        double an = 0.0;
        for (int i = 0; i < 5; i++) an += 2.0 * creal(conj(gu[i])*du[i] + conj(gv[i])*dv[i]);
        max_err = fabs(fd - an);
        printf("[Sanity] Z_5 tangent directional deriv: fd=%.8f, an=%.8f, err=%.2e\n\n", fd, an, max_err);
        free_zd(&P5);
    }

    /* ==================== PART 1: Stabilizer-free C=0 search on F_2^m ==================== */
    printf("--- PART 1: Stabilizer-Free C=0 Search on F_2^m (m = 2, 3, 4, 5) ---\n");
    printf("Testing obj = 100*C + mu * sum_{r!=0}(c_r+^8 + c_r-^8) + 0.01*(F+ + F-)\n");
    for (int m = 2; m <= 5; m++) {
        int D = 1 << m;
        int trials = (m <= 3) ? 40 : (m == 4 ? 20 : 8);
        int iters = (m <= 3) ? 600 : (m == 4 ? 500 : 350);
        double mus[4] = {0.0, 0.2, 2.0, 20.0};
        for (int mi = 0; mi < 4; mi++) {
            double mu = mus[mi];
            double best_C = 1e9, best_obj = 1e9;
            F2Eval best_e = {0};
            double complex *bu = (double complex *)malloc(sizeof(double complex) * D);
            double complex *bv = (double complex *)malloc(sizeof(double complex) * D);
            double complex *u = (double complex *)malloc(sizeof(double complex) * D);
            double complex *v = (double complex *)malloc(sizeof(double complex) * D);
            for (int t = 0; t < trials; t++) {
                rand_state(u, D); rand_state(v, D);
                F2Eval e = optimize_f2(u, v, m, 0.01, 100.0, mu, 4, iters);
                /* If mu > 0, polish with pure C + mu*(c^8) */
                if (e.obj < best_obj) {
                    best_obj = e.obj; best_C = e.C; best_e = e;
                    memcpy(bu, u, sizeof(double complex)*D);
                    memcpy(bv, v, sizeof(double complex)*D);
                }
            }
            printf("  m=%d (D=%2d) mu=%4.1f: C=%.6e, F+=%.4f, F-=%.4f (sum=%.4f), J=%.5f, max_c2=(%.4f, %.4f)\n",
                   m, D, mu, best_e.C, best_e.Fp, best_e.Fm, best_e.Fp + best_e.Fm,
                   best_e.J, best_e.max_cp2, best_e.max_cm2);
            if (mi == 0 || (mi == 2 && best_e.C < 1e-3)) {
                char lbl[64];
                snprintf(lbl, sizeof(lbl), "m=%d,mu=%.1f", m, mu);
                analyze_f_phase(bu, bv, m, lbl);
            }
            free(bu); free(bv); free(u); free(v);
        }
        /* Also test PURE C = 0 minimization (wF = 0, wC = 1, wP = 0) from random starts! */
        {
            double complex *u = (double complex *)malloc(sizeof(double complex) * D);
            double complex *v = (double complex *)malloc(sizeof(double complex) * D);
            int n_c0 = 0, n_stabfree = 0;
            double min_maxc2_at_c0 = 1e9, min_sumF_at_c0 = 1e9;
            double complex *sbu = (double complex *)malloc(sizeof(double complex) * D);
            double complex *sbv = (double complex *)malloc(sizeof(double complex) * D);
            int ptrials = (m <= 3) ? 60 : (m == 4 ? 25 : 10);
            for (int t = 0; t < ptrials; t++) {
                rand_state(u, D); rand_state(v, D);
                F2Eval e = optimize_f2(u, v, m, 0.0, 1.0, 0.0, 4, iters);
                if (e.C < 1e-7) {
                    n_c0++;
                    double mx = fmax(e.max_cp2, e.max_cm2);
                    if (mx < 0.99) n_stabfree++;
                    if (mx < min_maxc2_at_c0) {
                        min_maxc2_at_c0 = mx;
                        memcpy(sbu, u, sizeof(double complex)*D);
                        memcpy(sbv, v, sizeof(double complex)*D);
                    }
                    if (e.Fp + e.Fm < min_sumF_at_c0) min_sumF_at_c0 = e.Fp + e.Fm;
                }
            }
            printf("  m=%d PURE min C (%d trials): hit C<1e-7 %d/%d, stab-free(max_c2<0.99)=%d, min_max_c2=%.5f, min(F++F-)=%.4f\n",
                   m, ptrials, n_c0, ptrials, n_stabfree, min_maxc2_at_c0, min_sumF_at_c0);
            if (n_c0 > 0 && min_maxc2_at_c0 < 0.99) {
                char lbl[64];
                snprintf(lbl, sizeof(lbl), "m=%d,STABFREE_C0", m);
                analyze_f_phase(sbu, sbv, m, lbl);
            }
            free(u); free(v); free(sbu); free(sbv);
        }
        printf("\n");
    }

    /* ==================== PART 2: f(p) anatomy on unconstrained J_m* minimizers ==================== */
    printf("--- PART 2: Phase Function f(p) Anatomy on Unconstrained J_m* Minimizers (m=2..4) ---\n");
    for (int m = 2; m <= 4; m++) {
        int D = 1 << m;
        double complex *u = (double complex *)malloc(sizeof(double complex) * D);
        double complex *v = (double complex *)malloc(sizeof(double complex) * D);
        double complex *bu = (double complex *)malloc(sizeof(double complex) * D);
        double complex *bv = (double complex *)malloc(sizeof(double complex) * D);
        double bestJ = 1e9;
        F2Eval be = {0};
        for (int t = 0; t < 25; t++) {
            rand_state(u, D); rand_state(v, D);
            F2Eval e = optimize_f2(u, v, m, 0.125, 1.25, 0.0, 4, 500);
            if (e.J < bestJ) {
                bestJ = e.J; be = e;
                memcpy(bu, u, sizeof(double complex)*D);
                memcpy(bv, v, sizeof(double complex)*D);
            }
        }
        printf("  m=%d J*=%.6f (F+=%.4f, F-=%.4f, C=%.5f, max_c2=(%.4f,%.4f))\n",
               m, be.J, be.Fp, be.Fm, be.C, be.max_cp2, be.max_cm2);
        char lbl[64]; snprintf(lbl, sizeof(lbl), "m=%d,J*", m);
        analyze_f_phase(bu, bv, m, lbl);
        free(u); free(v); free(bu); free(bv);
    }

    /* ==================== PART 3: BOMBSHELL Z_D TEST ==================== */
    printf("\n--- PART 3: BOMBSHELL TEST — J_{Z_D}^* AND C_{Z_D}=0 on Cyclic Groups Z_D ---\n");
    int Ds[] = {2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 24, 32};
    int nD = (int)(sizeof(Ds)/sizeof(Ds[0]));
    printf("%4s | %10s | %7s %7s | %8s | %13s | %10s | %s\n",
           "D", "min J_ZD*", "F+", "F-", "C_at_J*", "max|c|^2", "min(F++F-)@C0", "stab-free C0?");
    for (int di = 0; di < nD; di++) {
        int D = Ds[di];
        ZDPrecomp P = init_zd(D);
        double complex *u = (double complex *)malloc(sizeof(double complex) * D);
        double complex *v = (double complex *)malloc(sizeof(double complex) * D);
        int trials = (D <= 8) ? 30 : (D <= 16 ? 15 : 6);
        int iters  = (D <= 8) ? 500 : (D <= 16 ? 350 : 200);
        double bestJ = 1e9;
        F2Eval be = {0};
        for (int t = 0; t < trials; t++) {
            rand_state(u, D); rand_state(v, D);
            F2Eval e = optimize_zd(&P, u, v, 0.125, 1.25, iters);
            if (e.J < bestJ) { bestJ = e.J; be = e; }
        }
        /* Also test C = 0 on Z_D! */
        int n_c0 = 0, n_sf = 0;
        double min_sumF_c0 = 1e9, min_C_seen = 1e9;
        int ctrials = (D <= 8) ? 20 : (D <= 16 ? 10 : 4);
        for (int t = 0; t < ctrials; t++) {
            rand_state(u, D); rand_state(v, D);
            F2Eval e = optimize_zd(&P, u, v, 0.005, 100.0, iters);
            if (e.C < min_C_seen) min_C_seen = e.C;
            if (e.C < 1e-6) {
                n_c0++;
                if (fmax(e.max_cp2, e.max_cm2) < 0.99) n_sf++;
                if (e.Fp + e.Fm < min_sumF_c0) min_sumF_c0 = e.Fp + e.Fm;
            }
        }
        printf("%4d | %10.6f | %7.4f %7.4f | %8.5f | (%.4f,%.4f) | %10.4f | C0=%d/%d sf=%d (minC=%.1e)\n",
               D, be.J, be.Fp, be.Fm, be.C, be.max_cp2, be.max_cm2,
               n_c0 ? min_sumF_c0 : -1.0, n_c0, ctrials, n_sf, min_C_seen);
        fflush(stdout);
        free(u); free(v);
        free_zd(&P);
    }
    return 0;
}
