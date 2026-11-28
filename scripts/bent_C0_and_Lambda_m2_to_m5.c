/*
 * stage17_probe7_verify_m5_and_Lambda.c
 *
 *  Part 1: Verify the hand-constructed m=5 (D=32) STABILIZER-FREE exact C=0 pair:
 *            |phi+> = (|0>|0^4> + |1>|+^4>)/sqrt(2)
 *            |phi-> = (|0>|beta_0> + i|1>|beta_1>)/sqrt(2)
 *          with A0, A1 invertible alternating 4x4 over F_2 and det(A0+A1)=1.
 *          Also test m=7 (D=128) with degree-3 bent functions!
 *  Part 2: Test the UNIFIED Theorem 17.4 peak parameter:
 *            Lambda(phi+, phi-) = max( max_{q!=0} c_q+^2, max_{q!=0} c_q-^2,
 *                                      max_{Q0=0} w_p+,   max_{Q0=0} w_p- )
 *          by minimizing C subject to hard cap Lambda <= tau on m = 2, 3, 4, 5!
 *          Also check if ANY C=0 pair exists with Lambda < 0.99 on m = 2, 3, 4, 5!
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

static uint64_t rng_state = 0xdeadbeefcafebabeULL;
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

static void fwht_c(double complex *a, int D) {
    for (int len = 1; len < D; len <<= 1)
        for (int i = 0; i < D; i += len << 1)
            for (int j = 0; j < len; j++) {
                double complex u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v; a[i + j + len] = u - v;
            }
}
static inline int parity_u(int x) { return __builtin_parity(x); }

/* c_r(u) = <u | P_{a,b} | u>  (real) */
static void compute_pauli_f2(const double complex *u, int m, double *c_out) {
    int D = 1 << m;
    double complex *buf = malloc(sizeof(double complex) * D);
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

/* tilde_c_p(u) = <u* | P_{a,b} | u> = i^{a.b} sum_x (-1)^{b.x} u[x] u[x^a]
 * Note: vanishes when parity(a & b) == 1 (Q0(p) == 1)! */
static void compute_sympauli_f2(const double complex *u, int m, double complex *tc_out) {
    int D = 1 << m;
    double complex *buf = malloc(sizeof(double complex) * D);
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) buf[x] = u[x] * u[x ^ a];
        fwht_c(buf, D);
        for (int b = 0; b < D; b++) {
            if (parity_u(a & b)) tc_out[(a << m) | b] = 0.0;
            else tc_out[(a << m) | b] = buf[b];
        }
    }
    free(buf);
}

/* Apply linear comb of P_r to u: sum_r alpha_r P_r u */
static void apply_pauli_lincomb_f2(const double *alpha, const double complex *u, int m, double complex *out) {
    int D = 1 << m;
    double complex *buf = malloc(sizeof(double complex) * D);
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

/*
 * Gradient of sum_{Q0(p)=0} beta_p |<u*|P_p|u>|^2 wrt conj(u[x]):
 *   Let tc_p = sum_y (-1)^{b.y} u[y] u[y^a]  (for a.b = 0).
 *   d(tc_p)/d(u[x]) = 2 (-1)^{b.x} u[x^a]   (holomorphic in u!)
 *   d(conj(tc_p))/d(conj(u[x])) = 2 (-1)^{b.x} conj(u[x^a]).
 *   So d(|tc_p|^2)/d(conj(u[x])) = tc_p * 2 (-1)^{b.x} conj(u[x^a])
 *   (and Wirtinger gradient = 2 d/d(conj(u)) vs c_r gradient:
 *    recall for real f(u), d(c_r^2)/d(conj(u)) = 2 c_r P_r u, while in eval_hinge we used
 *    d(c_r^2)/d(conj(u)) = 2 c_r P_r u without an extra 2! Wait:
 *    for c_r(u) = <u|P_r|u>, d(c_r)/d(conj(u)) = P_r u, so d(c_r^2)/d(conj(u)) = 2 c_r P_r u!
 *    And for w_p(u) = |tc_p|^2, d(w_p)/d(conj(u[x])) = tc_p * 2 (-1)^{b.x} conj(u[x^a]) = 2 tc_p (P_p u*)[x]!).
 *   Exact match! Let's verify by finite difference inside main()!
 */
static void apply_sympauli_grad_f2(const double complex *coeff, const double complex *u, int m, double complex *out) {
    /* computes sum_{a.b=0} coeff_{a,b} (-1)^{b.x} conj(u[x^a]) */
    int D = 1 << m;
    double complex *buf = malloc(sizeof(double complex) * D);
    for (int x = 0; x < D; x++) out[x] = 0.0;
    for (int a = 0; a < D; a++) {
        for (int b = 0; b < D; b++) buf[b] = parity_u(a & b) ? 0.0 : coeff[(a << m) | b];
        fwht_c(buf, D);
        for (int x = 0; x < D; x++) out[x] += buf[x] * conj(u[x ^ a]);
    }
    free(buf);
}

typedef struct {
    double Fp, Fm, C, J, max_cp2, max_cm2, max_wp, max_wm, lambda, obj;
} EvalL;

static EvalL eval_lambda_f2(const double complex *u, const double complex *v, int m,
                            double tau, double pen, int cap_w,
                            double complex *gu, double complex *gv) {
    int D = 1 << m, N = D * D;
    double *cu = malloc(sizeof(double)*N), *cv = malloc(sizeof(double)*N);
    double *au = malloc(sizeof(double)*N), *av = malloc(sizeof(double)*N);
    double complex *tcu = malloc(sizeof(double complex)*N), *tcv = malloc(sizeof(double complex)*N);
    double complex *bu = malloc(sizeof(double complex)*N), *bv = malloc(sizeof(double complex)*N);
    compute_pauli_f2(u, m, cu);
    compute_pauli_f2(v, m, cv);
    compute_sympauli_f2(u, m, tcu);
    compute_sympauli_f2(v, m, tcv);

    double Fp = 1.0, Fm = 1.0, C = 0.0, hpen = 0.0;
    double mxcp = 0.0, mxcm = 0.0, mxwp = 0.0, mxwm = 0.0;
    au[0] = 0.0; av[0] = 0.0;
    for (int r = 1; r < N; r++) {
        double x = cu[r], y = cv[r], x2 = x*x, y2 = y*y;
        Fp += x2*x2; Fm += y2*y2; C += x2*y2;
        if (x2 > mxcp) mxcp = x2;
        if (y2 > mxcm) mxcm = y2;
        double du = 2.0 * y2 * x;
        double dv = 2.0 * x2 * y;
        if (pen > 0.0 && x2 > tau) { double ex = x2 - tau; hpen += ex*ex; du += 4.0*pen*ex*x; }
        if (pen > 0.0 && y2 > tau) { double ex = y2 - tau; hpen += ex*ex; dv += 4.0*pen*ex*y; }
        au[r] = du; av[r] = dv;
    }
    for (int p = 0; p < N; p++) {
        bu[p] = 0.0; bv[p] = 0.0;
        if (parity_u((p >> m) & (p & (D - 1)))) continue;
        double wp = creal(tcu[p])*creal(tcu[p]) + cimag(tcu[p])*cimag(tcu[p]);
        double wm = creal(tcv[p])*creal(tcv[p]) + cimag(tcv[p])*cimag(tcv[p]);
        if (wp > mxwp) mxwp = wp;
        if (wm > mxwm) mxwm = wm;
        if (cap_w && pen > 0.0) {
            if (wp > tau) { double ex = wp - tau; hpen += ex*ex; bu[p] = 4.0 * pen * ex * tcu[p]; }
            if (wm > tau) { double ex = wm - tau; hpen += ex*ex; bv[p] = 4.0 * pen * ex * tcv[p]; }
        }
    }
    if (gu && gv) {
        apply_pauli_lincomb_f2(au, u, m, gu);
        apply_pauli_lincomb_f2(av, v, m, gv);
        if (cap_w && pen > 0.0) {
            double complex *wu = malloc(sizeof(double complex)*D), *wv = malloc(sizeof(double complex)*D);
            apply_sympauli_grad_f2(bu, u, m, wu);
            apply_sympauli_grad_f2(bv, v, m, wv);
            for (int i = 0; i < D; i++) { gu[i] += wu[i]; gv[i] += wv[i]; }
            free(wu); free(wv);
        }
        double d1 = 0.0, d2 = 0.0;
        for (int i = 0; i < D; i++) { d1 += creal(conj(u[i])*gu[i]); d2 += creal(conj(v[i])*gv[i]); }
        for (int i = 0; i < D; i++) { gu[i] -= d1*u[i]; gv[i] -= d2*v[i]; }
    }
    free(cu); free(cv); free(au); free(av); free(tcu); free(tcv); free(bu); free(bv);
    double lam = fmax(fmax(mxcp, mxcm), fmax(mxwp, mxwm));
    EvalL R = {Fp, Fm, C, 0.125*(Fp+Fm) + 1.25*(1.0+C), mxcp, mxcm, mxwp, mxwm, lam, C + pen*hpen};
    return R;
}

static EvalL opt_lambda_f2(double complex *u, double complex *v, int m,
                           double tau, double pen, int cap_w, int max_iter) {
    int D = 1 << m;
    double complex *gu = malloc(sizeof(double complex)*D), *gv = malloc(sizeof(double complex)*D);
    double complex *un = malloc(sizeof(double complex)*D), *vn = malloc(sizeof(double complex)*D);
    double complex *uo = malloc(sizeof(double complex)*D), *vo = malloc(sizeof(double complex)*D);
    double complex *guo = malloc(sizeof(double complex)*D), *gvo = malloc(sizeof(double complex)*D);
    EvalL cur = eval_lambda_f2(u, v, m, tau, pen, cap_w, gu, gv);
    double step = 0.02;
    for (int it = 0; it < max_iter; it++) {
        double g2 = 0.0;
        for (int i = 0; i < D; i++) g2 += creal(conj(gu[i])*gu[i] + conj(gv[i])*gv[i]);
        if (g2 < 1e-22) break;
        memcpy(uo, u, sizeof(double complex)*D); memcpy(vo, v, sizeof(double complex)*D);
        memcpy(guo, gu, sizeof(double complex)*D); memcpy(gvo, gv, sizeof(double complex)*D);
        double t = step; EvalL cand = cur; int ok = 0;
        for (int ls = 0; ls < 30; ls++) {
            for (int i = 0; i < D; i++) { un[i] = u[i] - t*gu[i]; vn[i] = v[i] - t*gv[i]; }
            normalize(un, D); normalize(vn, D);
            cand = eval_lambda_f2(un, vn, m, tau, pen, cap_w, NULL, NULL);
            if (cand.obj <= cur.obj - 1e-4*t*g2) { ok = 1; break; }
            t *= 0.5;
        }
        if (!ok && cand.obj >= cur.obj) break;
        memcpy(u, un, sizeof(double complex)*D); memcpy(v, vn, sizeof(double complex)*D);
        cur = eval_lambda_f2(u, v, m, tau, pen, cap_w, gu, gv);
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

int main(void) {
    printf("=== STAGE 17 PROBE 7: m=5 STABILIZER-FREE C=0 VERIFICATION & UNIFIED LAMBDA BOUND ===\n\n");

    /* Gradient sanity check on m=3 with cap_w=1 */
    {
        int m = 3, D = 8;
        double complex u[8], v[8], gu[8], gv[8], du[8], dv[8], u1[8], v1[8];
        rand_state(u, D); rand_state(v, D);
        EvalL e0 = eval_lambda_f2(u, v, m, 0.1, 10.0, 1, gu, gv);
        rand_state(du, D); rand_state(dv, D);
        double d1 = 0.0, d2 = 0.0;
        for (int i = 0; i < D; i++) { d1 += creal(conj(u[i])*du[i]); d2 += creal(conj(v[i])*dv[i]); }
        for (int i = 0; i < D; i++) { du[i] -= d1*u[i]; dv[i] -= d2*v[i]; }
        double eps = 1e-7;
        for (int i = 0; i < D; i++) { u1[i] = u[i] + eps*du[i]; v1[i] = v[i] + eps*dv[i]; }
        normalize(u1, D); normalize(v1, D);
        EvalL ep = eval_lambda_f2(u1, v1, m, 0.1, 10.0, 1, NULL, NULL);
        double fd = (ep.obj - e0.obj) / eps;
        double an = 0.0;
        for (int i = 0; i < D; i++) an += 2.0 * creal(conj(gu[i])*du[i] + conj(gv[i])*dv[i]);
        printf("[Sanity] m=3 Lambda-hinge tangent deriv: fd=%.8f, an=%.8f, err=%.2e\n\n", fd, an, fabs(fd - an));
    }

    /* ==================== PART 1: Verify exact m=5 & m=7 stabilizer-free C=0 pairs ==================== */
    printf("--- PART 1: Verify Hand-Constructed Stabilizer-Free C=0 Pairs ---\n");
    {
        /* m=5 (D=32): |phi+> = (|0>|0^4> + |1>|+^4>)/sqrt(2),
         *             |phi-> = (|0>|beta_0> + i|1>|beta_1>)/sqrt(2)
         * q0(x) = x0*x1 + x2*x3  (bent on F_2^4)
         * q1(x) = x0*x1 + x0*x2 + x1*x3  (bent on F_2^4! A1 = [[0,1,1,0],[1,0,0,1],[1,0,0,0],[0,1,0,0]], det(A1)=1, det(A0+A1)=1!) */
        int m = 5, D = 32;
        double complex u[32], v[32];
        for (int i = 0; i < 32; i++) { u[i] = 0.0; v[i] = 0.0; }
        u[0] = 1.0 / sqrt(2.0);
        for (int x = 0; x < 16; x++) u[16 + x] = 1.0 / (4.0 * sqrt(2.0));
        for (int x = 0; x < 16; x++) {
            int x0 = (x>>0)&1, x1 = (x>>1)&1, x2 = (x>>2)&1, x3 = (x>>3)&1;
            int q0 = (x0 & x1) ^ (x2 & x3);
            int q1 = (x0 & x1) ^ (x0 & x2) ^ (x1 & x3);
            v[x]      = (q0 ? -1.0 : 1.0) / (4.0 * sqrt(2.0));
            v[16 + x] = I * (q1 ? -1.0 : 1.0) / (4.0 * sqrt(2.0));
        }
        EvalL e = eval_lambda_f2(u, v, m, 2.0, 0.0, 0, NULL, NULL);
        printf("  m=5 quadratic-bent pair: C=%.3e, F+=%.6f, F-=%.6f, J=%.6f\n", e.C, e.Fp, e.Fm, e.J);
        printf("    max_c2=(%.6f, %.6f) [ZERO STABILIZERS!], max_w=(%.6f, %.6f) [BOTH CLIFFORD-REAL!]\n",
               e.max_cp2, e.max_cm2, e.max_wp, e.max_wm);
    }
    {
        /* m=7 (D=128): |phi+> = (|0>|0^6> + |1>|+^6>)/sqrt(2),
         *              |phi-> = (|0>|beta_0> + i|1>|beta_1>)/sqrt(2)
         * Use DEGREE-3 bent functions on F_2^6!
         * Rothaus / Maiorana-McFarland degree-3 bent on (x0,x1,x2,y0,y1,y2):
         *   g0(x,y) = x.y + x0*x1*x2
         *   g1(x,y) = x.pi(y) + y0*y1*y2  (with pi(y)=(y1,y2,y0)) */
        int m = 7, D = 128;
        double complex *u = calloc(D, sizeof(double complex)), *v = calloc(D, sizeof(double complex));
        u[0] = 1.0 / sqrt(2.0);
        for (int z = 0; z < 64; z++) u[64 + z] = 1.0 / (8.0 * sqrt(2.0));
        for (int z = 0; z < 64; z++) {
            int x0=(z>>0)&1, x1=(z>>1)&1, x2=(z>>2)&1, y0=(z>>3)&1, y1=(z>>4)&1, y2=(z>>5)&1;
            int g0 = (x0&y0) ^ (x1&y1) ^ (x2&y2) ^ (x0&x1&x2);
            int g1 = (x0&y1) ^ (x1&y2) ^ (x2&y0) ^ (y0&y1&y2);
            v[z]      = (g0 ? -1.0 : 1.0) / (8.0 * sqrt(2.0));
            v[64 + z] = I * (g1 ? -1.0 : 1.0) / (8.0 * sqrt(2.0));
        }
        EvalL e = eval_lambda_f2(u, v, m, 2.0, 0.0, 0, NULL, NULL);
        printf("  m=7 degree-3 bent pair:  C=%.3e, F+=%.6f, F-=%.6f, J=%.6f\n", e.C, e.Fp, e.Fm, e.J);
        printf("    max_c2=(%.6f, %.6f), max_w=(%.6f, %.6f) [BOTH CLIFFORD-REAL!]\n\n",
               e.max_cp2, e.max_cm2, e.max_wp, e.max_wm);
        free(u); free(v);
    }

    /* ==================== PART 2: Unified Lambda <= tau Hard-Cap Test on m=2..5 ==================== */
    printf("--- PART 2: Unified Lambda(phi+,phi-) <= tau Hard-Cap Test (BOTH c_q^2 <= tau AND w_p <= tau) ---\n");
    double taus[] = {0.90, 0.75, 0.60, 0.45, 0.30};
    for (int m = 2; m <= 5; m++) {
        int D = 1 << m;
        int trials = (m <= 3) ? 25 : (m == 4 ? 12 : 6);
        int iters  = (m <= 3) ? 500 : (m == 4 ? 400 : 300);
        double complex *u = malloc(sizeof(double complex)*D), *v = malloc(sizeof(double complex)*D);
        printf("  F_2^%d (D=%d):\n", m, D);
        for (int ti = 0; ti < 5; ti++) {
            double tau = taus[ti];
            EvalL best = {0}; best.obj = 1e9;
            for (int tr = 0; tr < trials; tr++) {
                rand_state(u, D); rand_state(v, D);
                EvalL e = opt_lambda_f2(u, v, m, tau, 500.0, 1, iters);
                if (e.obj < best.obj) best = e;
            }
            printf("    tau=%.2f: min_C=%.6f, max_c2=(%.3f,%.3f), max_w=(%.3f,%.3f), F=(%.2f,%.2f), J=%.5f, C/(1-tau)^2=%.4f\n",
                   tau, best.C, best.max_cp2, best.max_cm2, best.max_wp, best.max_wm,
                   best.Fp, best.Fm, best.J, best.C / ((1.0 - tau)*(1.0 - tau)));
            fflush(stdout);
        }
        /* Also test cap_w=0 (ONLY c_q^2 <= 0.30) on m=5 starting near our analytic pair? No, from random starts too */
        if (m == 5) {
            EvalL best = {0}; best.obj = 1e9;
            for (int tr = 0; tr < 6; tr++) {
                rand_state(u, D); rand_state(v, D);
                EvalL e = opt_lambda_f2(u, v, m, 0.30, 500.0, 0, 300);
                if (e.obj < best.obj) best = e;
            }
            printf("    [compare m=5 cap_w=0 tau=0.30 random]: min_C=%.6f, max_c2=(%.3f,%.3f), max_w=(%.3f,%.3f)\n",
                   best.C, best.max_cp2, best.max_cm2, best.max_wp, best.max_wm);
        }
        free(u); free(v);
    }
    return 0;
}
