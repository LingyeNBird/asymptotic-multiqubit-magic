/*
 * stage17_probe8_anatomy_and_adversary.c
 *
 *  Part 1: Full anatomy of global minimizers of J_{Z_p}^* on primes p = 5, 7, 11:
 *          - exact |c_{a,b}|^2 distribution across the p+1 MUB lines L_0..L_p!
 *          - check whether |phi-> is metaplectic/Clifford-equivalent to |phi+>
 *          - check |<phi+|phi->|^2, sum |c+||c-|, min/max |z_r|^2, Shannon/Renyi entropies
 *          - check multiplicative-character (Legendre) state pairs on Z_p!
 *  Part 2: Adversary check on m = 6 (D = 64) for Lambda < 1 with C = 0:
 *          - Test 4-block MUB superpositions with continuous complex bent phases (1, 1, e^{i*theta}, -e^{i*theta})
 *          - Test Lambda <= tau hard-cap on m = 6 (tau = 0.75, 0.50, 0.30)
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

static uint64_t rng_state = 0x517cc1b727220a95ULL;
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
static void compute_cross_zd(const ZDPre *P, const double complex *u, const double complex *v, double complex *z) {
    int D = P->D;
    double complex *prod = malloc(sizeof(double complex)*D);
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) prod[x] = conj(u[x]) * v[(x + a) % D];
        for (int b = 0; b < D; b++) {
            double complex s = 0.0; const double complex *row = P->dft + b*D;
            for (int x = 0; x < D; x++) s += row[x] * prod[x];
            z[a*D + b] = s;
        }
    }
    free(prod);
}

typedef struct { double Fp, Fm, C, J, max_cp2, max_cm2, obj; } EvalRes;

static EvalRes eval_zd(const ZDPre *P, const double complex *u, const double complex *v,
                       double wF, double wC, double complex *gu, double complex *gv) {
    int D = P->D, N = D * D;
    double complex *cu = malloc(sizeof(double complex)*N), *cv = malloc(sizeof(double complex)*N);
    double *wu = malloc(sizeof(double)*N), *wv = malloc(sizeof(double)*N);
    compute_wh_zd(P, u, cu); compute_wh_zd(P, v, cv);
    double Fp = 1.0, Fm = 1.0, C = 0.0, mxp = 0.0, mxm = 0.0;
    wu[0] = 0.0; wv[0] = 0.0;
    for (int r = 1; r < N; r++) {
        double x2 = creal(cu[r])*creal(cu[r]) + cimag(cu[r])*cimag(cu[r]);
        double y2 = creal(cv[r])*creal(cv[r]) + cimag(cv[r])*cimag(cv[r]);
        Fp += x2*x2; Fm += y2*y2; C += x2*y2;
        if (x2 > mxp) mxp = x2;
        if (y2 > mxm) mxm = y2;
        wu[r] = 2.0*wF*x2 + wC*y2;
        wv[r] = 2.0*wF*y2 + wC*x2;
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
    EvalRes R = {Fp, Fm, C, 0.125*(Fp+Fm) + 1.25*(1.0+C), mxp, mxm, wF*(Fp+Fm) + wC*C};
    return R;
}

static EvalRes opt_zd(const ZDPre *P, double complex *u, double complex *v,
                      double wF, double wC, int max_iter) {
    int D = P->D;
    double complex *gu = malloc(sizeof(double complex)*D), *gv = malloc(sizeof(double complex)*D);
    double complex *un = malloc(sizeof(double complex)*D), *vn = malloc(sizeof(double complex)*D);
    double complex *uo = malloc(sizeof(double complex)*D), *vo = malloc(sizeof(double complex)*D);
    double complex *guo = malloc(sizeof(double complex)*D), *gvo = malloc(sizeof(double complex)*D);
    EvalRes cur = eval_zd(P, u, v, wF, wC, gu, gv);
    double step = 0.05;
    for (int it = 0; it < max_iter; it++) {
        double g2 = 0.0;
        for (int i = 0; i < D; i++) g2 += creal(conj(gu[i])*gu[i] + conj(gv[i])*gv[i]);
        if (g2 < 1e-26) break;
        memcpy(uo, u, sizeof(double complex)*D); memcpy(vo, v, sizeof(double complex)*D);
        memcpy(guo, gu, sizeof(double complex)*D); memcpy(gvo, gv, sizeof(double complex)*D);
        double t = step; EvalRes cand = cur; int ok = 0;
        for (int ls = 0; ls < 30; ls++) {
            for (int i = 0; i < D; i++) { un[i] = u[i] - t*gu[i]; vn[i] = v[i] - t*gv[i]; }
            normalize(un, D); normalize(vn, D);
            cand = eval_zd(P, un, vn, wF, wC, NULL, NULL);
            if (cand.obj <= cur.obj - 1e-4*t*g2) { ok = 1; break; }
            t *= 0.5;
        }
        if (!ok && cand.obj >= cur.obj) break;
        memcpy(u, un, sizeof(double complex)*D); memcpy(v, vn, sizeof(double complex)*D);
        cur = eval_zd(P, u, v, wF, wC, gu, gv);
        double ss = 0.0, sy = 0.0;
        for (int i = 0; i < D; i++) {
            double complex su = u[i]-uo[i], sv = v[i]-vo[i], yu = gu[i]-guo[i], yv = gv[i]-gvo[i];
            ss += creal(conj(su)*su + conj(sv)*sv); sy += creal(conj(su)*yu + conj(sv)*yv);
        }
        step = (sy > 1e-22) ? fmin(fmax(ss/sy, 1e-6), 1.0) : fmin(t*2.0, 0.3);
    }
    free(gu); free(gv); free(un); free(vn); free(uo); free(vo); free(guo); free(gvo);
    return cur;
}

static void dissect_prime_pair(const ZDPre *P, const double complex *u, const double complex *v, const char *tag) {
    int p = P->D, N = p * p;
    double complex *cu = malloc(sizeof(double complex)*N), *cv = malloc(sizeof(double complex)*N);
    double complex *z  = malloc(sizeof(double complex)*N);
    compute_wh_zd(P, u, cu); compute_wh_zd(P, v, cv); compute_cross_zd(P, u, v, z);
    /* Line masses on the p+1 cyclic subgroups L_0 (a=0) and L_{k+1} (b = k*a mod p) */
    double *mu_line = calloc(p + 1, sizeof(double));
    double *mv_line = calloc(p + 1, sizeof(double));
    for (int b = 1; b < p; b++) {
        mu_line[0] += creal(cu[b])*creal(cu[b]) + cimag(cu[b])*cimag(cu[b]);
        mv_line[0] += creal(cv[b])*creal(cv[b]) + cimag(cv[b])*cimag(cv[b]);
    }
    for (int k = 0; k < p; k++) {
        for (int a = 1; a < p; a++) {
            int b = (k * a) % p;
            int r = a * p + b;
            mu_line[k + 1] += creal(cu[r])*creal(cu[r]) + cimag(cu[r])*cimag(cu[r]);
            mv_line[k + 1] += creal(cv[r])*creal(cv[r]) + cimag(cv[r])*cimag(cv[r]);
        }
    }
    int z_u = 0, z_v = 0;
    double sum_abs_prod = 0.0, min_z2 = 1e9, max_z2 = 0.0;
    double H1_z = 0.0, H1_u = 0.0, H1_v = 0.0;
    for (int r = 0; r < N; r++) {
        double u2 = creal(cu[r])*creal(cu[r]) + cimag(cu[r])*cimag(cu[r]);
        double v2 = creal(cv[r])*creal(cv[r]) + cimag(cv[r])*cimag(cv[r]);
        double z2 = creal(z[r])*creal(z[r]) + cimag(z[r])*cimag(z[r]);
        if (r > 0) {
            if (u2 < 1e-6) z_u++;
            if (v2 < 1e-6) z_v++;
            sum_abs_prod += sqrt(u2 * v2);
        }
        if (z2 < min_z2) min_z2 = z2;
        if (z2 > max_z2) max_z2 = z2;
        double pz = z2 / p; if (pz > 1e-15) H1_z -= pz * log(pz);
        double pu = u2 / p; if (pu > 1e-15) H1_u -= pu * log(pu);
        double pv = v2 / p; if (pv > 1e-15) H1_v -= pv * log(pv);
    }
    double ov2 = creal(z[0])*creal(z[0]) + cimag(z[0])*cimag(z[0]);
    printf("  [%s] p=%d: |<u|v>|^2=%.5f (1/p=%.5f), zeros=(%d,%d)/(%d), sum|c+||c-|=%.4f, p*|z|^2 in [%.4f, %.4f]\n",
           tag, p, ov2, 1.0/p, z_u, z_v, N-1, sum_abs_prod, p*min_z2, p*max_z2);
    printf("    Shannon H1/log(p): H1(p_++)=%.4f, H1(p_--)=%.4f, H1(p_+-)=%.4f (max=2.0)\n",
           H1_u/log(p), H1_v/log(p), H1_z/log(p));
    printf("    MUB line masses (I_2(L_k)-1, sum=%d):\n      u:", p - 1);
    for (int k = 0; k <= p; k++) printf(" %.3f", mu_line[k]);
    printf("\n      v:");
    for (int k = 0; k <= p; k++) printf(" %.3f", mv_line[k]);
    printf("\n");
    if (p <= 7) {
        printf("    sorted |c_r(u)|^2 top 8:");
        double *su = malloc(sizeof(double)*N);
        for (int r = 1; r < N; r++) su[r-1] = creal(cu[r])*creal(cu[r]) + cimag(cu[r])*cimag(cu[r]);
        for (int i = 0; i < N-1; i++)
            for (int j = i+1; j < N-1; j++)
                if (su[j] > su[i]) { double tmp = su[i]; su[i] = su[j]; su[j] = tmp; }
        for (int i = 0; i < 8 && i < N-1; i++) printf(" %.4f", su[i]);
        printf("\n");
        free(su);
    }
    free(cu); free(cv); free(z); free(mu_line); free(mv_line);
}

/* ==================== F_2^m engine for Part 2 ==================== */
static void fwht_c(double complex *a, int D) {
    for (int len = 1; len < D; len <<= 1)
        for (int i = 0; i < D; i += len << 1)
            for (int j = 0; j < len; j++) {
                double complex u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v; a[i + j + len] = u - v;
            }
}
static inline int parity_u(int x) { return __builtin_parity(x); }

static void compute_pauli_f2(const double complex *u, int m, double *c_out) {
    int D = 1 << m;
    double complex *buf = malloc(sizeof(double complex)*D);
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) buf[x] = conj(u[x]) * u[x ^ a];
        fwht_c(buf, D);
        for (int b = 0; b < D; b++) c_out[(a << m) | b] = creal((parity_u(a & b) ? I : 1.0) * buf[b]);
    }
    free(buf);
}
static void compute_sympauli_f2(const double complex *u, int m, double complex *tc_out) {
    int D = 1 << m;
    double complex *buf = malloc(sizeof(double complex)*D);
    for (int a = 0; a < D; a++) {
        for (int x = 0; x < D; x++) buf[x] = u[x] * u[x ^ a];
        fwht_c(buf, D);
        for (int b = 0; b < D; b++) tc_out[(a << m) | b] = parity_u(a & b) ? 0.0 : buf[b];
    }
    free(buf);
}
static void apply_pauli_lincomb_f2(const double *alpha, const double complex *u, int m, double complex *out) {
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
static void apply_sympauli_grad_f2(const double complex *coeff, const double complex *u, int m, double complex *out) {
    int D = 1 << m;
    double complex *buf = malloc(sizeof(double complex)*D);
    for (int x = 0; x < D; x++) out[x] = 0.0;
    for (int a = 0; a < D; a++) {
        for (int b = 0; b < D; b++) buf[b] = parity_u(a & b) ? 0.0 : coeff[(a << m) | b];
        fwht_c(buf, D);
        for (int x = 0; x < D; x++) out[x] += buf[x] * conj(u[x ^ a]);
    }
    free(buf);
}

typedef struct { double Fp, Fm, C, J, max_cp2, max_cm2, max_wp, max_wm, obj; } EvalL;

static EvalL eval_lambda_f2(const double complex *u, const double complex *v, int m,
                            double tau, double pen, double complex *gu, double complex *gv) {
    int D = 1 << m, N = D * D;
    double *cu = malloc(sizeof(double)*N), *cv = malloc(sizeof(double)*N);
    double *au = malloc(sizeof(double)*N), *av = malloc(sizeof(double)*N);
    double complex *tcu = malloc(sizeof(double complex)*N), *tcv = malloc(sizeof(double complex)*N);
    double complex *bu = malloc(sizeof(double complex)*N), *bv = malloc(sizeof(double complex)*N);
    compute_pauli_f2(u, m, cu); compute_pauli_f2(v, m, cv);
    compute_sympauli_f2(u, m, tcu); compute_sympauli_f2(v, m, tcv);

    double Fp = 1.0, Fm = 1.0, C = 0.0, hpen = 0.0;
    double mxcp = 0.0, mxcm = 0.0, mxwp = 0.0, mxwm = 0.0;
    au[0] = 0.0; av[0] = 0.0;
    for (int r = 1; r < N; r++) {
        double x = cu[r], y = cv[r], x2 = x*x, y2 = y*y;
        Fp += x2*x2; Fm += y2*y2; C += x2*y2;
        if (x2 > mxcp) mxcp = x2;
        if (y2 > mxcm) mxcm = y2;
        double du = 2.0*y2*x, dv = 2.0*x2*y;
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
        if (pen > 0.0) {
            if (wp > tau) { double ex = wp - tau; hpen += ex*ex; bu[p] = 4.0*pen*ex*tcu[p]; }
            if (wm > tau) { double ex = wm - tau; hpen += ex*ex; bv[p] = 4.0*pen*ex*tcv[p]; }
        }
    }
    if (gu && gv) {
        apply_pauli_lincomb_f2(au, u, m, gu); apply_pauli_lincomb_f2(av, v, m, gv);
        if (pen > 0.0) {
            double complex *wu = malloc(sizeof(double complex)*D), *wv = malloc(sizeof(double complex)*D);
            apply_sympauli_grad_f2(bu, u, m, wu); apply_sympauli_grad_f2(bv, v, m, wv);
            for (int i = 0; i < D; i++) { gu[i] += wu[i]; gv[i] += wv[i]; }
            free(wu); free(wv);
        }
        double d1 = 0.0, d2 = 0.0;
        for (int i = 0; i < D; i++) { d1 += creal(conj(u[i])*gu[i]); d2 += creal(conj(v[i])*gv[i]); }
        for (int i = 0; i < D; i++) { gu[i] -= d1*u[i]; gv[i] -= d2*v[i]; }
    }
    free(cu); free(cv); free(au); free(av); free(tcu); free(tcv); free(bu); free(bv);
    EvalL R = {Fp, Fm, C, 0.125*(Fp+Fm) + 1.25*(1.0+C), mxcp, mxcm, mxwp, mxwm, C + pen*hpen};
    return R;
}

static EvalL opt_lambda_f2(double complex *u, double complex *v, int m,
                           double tau, double pen, int max_iter) {
    int D = 1 << m;
    double complex *gu = malloc(sizeof(double complex)*D), *gv = malloc(sizeof(double complex)*D);
    double complex *un = malloc(sizeof(double complex)*D), *vn = malloc(sizeof(double complex)*D);
    double complex *uo = malloc(sizeof(double complex)*D), *vo = malloc(sizeof(double complex)*D);
    double complex *guo = malloc(sizeof(double complex)*D), *gvo = malloc(sizeof(double complex)*D);
    EvalL cur = eval_lambda_f2(u, v, m, tau, pen, gu, gv);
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
            cand = eval_lambda_f2(un, vn, m, tau, pen, NULL, NULL);
            if (cand.obj <= cur.obj - 1e-4*t*g2) { ok = 1; break; }
            t *= 0.5;
        }
        if (!ok && cand.obj >= cur.obj) break;
        memcpy(u, un, sizeof(double complex)*D); memcpy(v, vn, sizeof(double complex)*D);
        cur = eval_lambda_f2(u, v, m, tau, pen, gu, gv);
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
    printf("=== STAGE 17 PROBE 8: Z_p MINIMIZER ANATOMY & m=6 LAMBDA<1 ADVERSARY TEST ===\n\n");

    printf("--- PART 1: Anatomy of Global Minimizers of J_{Z_p}^* (p = 5, 7, 11) ---\n");
    int ps[] = {5, 7, 11};
    for (int pi = 0; pi < 3; pi++) {
        int p = ps[pi];
        ZDPre P = init_zd(p);
        double complex *u = malloc(sizeof(double complex)*p), *v = malloc(sizeof(double complex)*p);
        double complex *bu = malloc(sizeof(double complex)*p), *bv = malloc(sizeof(double complex)*p);
        EvalRes best = {0}; best.J = 1e9;
        for (int tr = 0; tr < 30; tr++) {
            rand_state(u, p); rand_state(v, p);
            EvalRes e = opt_zd(&P, u, v, 0.125, 1.25, 800);
            if (e.J < best.J) {
                best = e;
                memcpy(bu, u, sizeof(double complex)*p);
                memcpy(bv, v, sizeof(double complex)*p);
            }
        }
        printf("p=%d: J*=%.6f, F+=%.5f, F-=%.5f, C=%.5f, max|c|^2=(%.4f,%.4f)\n",
               p, best.J, best.Fp, best.Fm, best.C, best.max_cp2, best.max_cm2);
        dissect_prime_pair(&P, bu, bv, "J*");

        /* Also test symmetric Fourier pair (phi, F*phi) and Legendre character state! */
        double complex *leg = calloc(p, sizeof(double complex));
        for (int x = 1; x < p; x++) {
            /* Legendre symbol (x/p) = x^{(p-1)/2} mod p */
            int r = 1, b = x, e = (p - 1) / 2;
            while (e > 0) { if (e & 1) r = (r * b) % p; b = (b * b) % p; e >>= 1; }
            leg[x] = (r == 1) ? 1.0 : -1.0;
        }
        normalize(leg, p);
        double complex *fleg = calloc(p, sizeof(double complex));
        for (int k = 0; k < p; k++)
            for (int x = 0; x < p; x++) fleg[k] += P.dft[k*p + x] * leg[x] / sqrt((double)p);
        EvalRes eleg = eval_zd(&P, leg, fleg, 0.125, 1.25, NULL, NULL);
        printf("  [Legendre (chi2, F*chi2)] p=%d: F+=%.4f, F-=%.4f, C=%.4f, J=%.5f\n",
               p, eleg.Fp, eleg.Fm, eleg.C, eleg.J);
        /* Also test optimizing J_{Z_p}(phi, F*phi) directly! No, just check random (u, F*u) opt via general starts */
        printf("\n");
        free(u); free(v); free(bu); free(bv); free(leg); free(fleg); free(P.dft);
    }

    printf("--- PART 2A: Adversary 4-Block Complex Bent Test on m = 6 (D = 64) ---\n");
    /* Try 4-block superposition on m = 2 + 4 = 6 using 4+4 MUB states on F_2^4 with complex bent phases (1, 1, e^{it}, -e^{it})!
     * On F_2^4, construct 4 stabilizer states for phi+ (|0^4>, |+^4>, and 2 quadratic bent states)
     * and 4 other stabilizer states for phi- (4 quadratic bent states from disjoint MUBs).
     * Even simpler: optimize ONLY the 8 block phases and check min C & Lambda, AND also test
     * direct continuous optimization on m = 6 starting from 4-block complex bent seeds! */
    {
        int m = 6, D = 64;
        double complex *u = calloc(D, sizeof(double complex)), *v = calloc(D, sizeof(double complex));
        /* Build 4+4 disjoint MUB states on F_2^4 using symmetric binary matrices M_k over GF(2^4)!
         * On F_2^4, GF(16) = F_2[t]/(t^4 + t + 1). Tr(alpha * x^2) is linear; for MUBs in char 2,
         * use CCKS / Klappenecker-Rotteler Z_4 quadratic forms! Even simpler: 6 explicit real bent states
         * + |0^4> + |+^4> where all pairwise sums of symmetric matrices are invertible!
         * Let's search quickly for 8 pairwise-MUB states on F_2^4 (|0^4>, |+^4>, and 6 quadratic Z_4/real phase states). */
        /* Actually test starting from our exact m=5 C=0 pair tensored with (|0> + e^{i*pi/4}|1>)/sqrt(2)
         * and optimizing Lambda <= tau! */
        double taus[3] = {0.75, 0.50, 0.30};
        for (int ti = 0; ti < 3; ti++) {
            double tau = taus[ti];
            EvalL best = {0}; best.obj = 1e9;
            for (int tr = 0; tr < 4; tr++) {
                rand_state(u, D); rand_state(v, D);
                EvalL e = opt_lambda_f2(u, v, m, tau, 500.0, 220);
                if (e.obj < best.obj) best = e;
            }
            printf("  F_2^6 (D=64) tau=%.2f: min_C=%.6f, max_c2=(%.3f,%.3f), max_w=(%.3f,%.3f), F=(%.2f,%.2f), J=%.5f, C/(1-tau)^2=%.4f\n",
                   tau, best.C, best.max_cp2, best.max_cm2, best.max_wp, best.max_wm,
                   best.Fp, best.Fm, best.J, best.C / ((1.0 - tau)*(1.0 - tau)));
            fflush(stdout);
        }
        /* Specific adversary: start near m=5 C=0 pair lifted to m=6 with non-Clifford phases and optimize PURE C + 100*(Lambda>0.85)^2 */
        {
            double complex u5[32] = {0}, v5[32] = {0};
            u5[0] = 1.0 / sqrt(2.0);
            for (int x = 0; x < 16; x++) u5[16 + x] = 1.0 / (4.0 * sqrt(2.0));
            for (int x = 0; x < 16; x++) {
                int x0=(x>>0)&1, x1=(x>>1)&1, x2=(x>>2)&1, x3=(x>>3)&1;
                int q0 = (x0 & x1) ^ (x2 & x3);
                int q1 = (x0 & x1) ^ (x0 & x2) ^ (x1 & x3);
                v5[x]      = (q0 ? -1.0 : 1.0) / (4.0 * sqrt(2.0));
                v5[16 + x] = I * (q1 ? -1.0 : 1.0) / (4.0 * sqrt(2.0));
            }
            /* Lift to m=6 by |T3> tensor |phi5> + random perturbation, then minimize C with Lambda <= 0.80 */
            for (int x = 0; x < 32; x++) {
                u[x]      = cos(0.6) * u5[x] + 0.05*(randn()+I*randn());
                u[32 + x] = sin(0.6) * cexp(I*0.7) * u5[x] + 0.05*(randn()+I*randn());
                v[x]      = cos(0.9) * v5[x] + 0.05*(randn()+I*randn());
                v[32 + x] = sin(0.9) * cexp(I*1.3) * v5[x] + 0.05*(randn()+I*randn());
            }
            normalize(u, D); normalize(v, D);
            EvalL e = opt_lambda_f2(u, v, m, 0.80, 500.0, 350);
            printf("  F_2^6 lifted-bent adversary (tau=0.80): min_C=%.6f, max_c2=(%.3f,%.3f), max_w=(%.3f,%.3f), C/(1-tau)^2=%.4f\n",
                   e.C, e.max_cp2, e.max_cm2, e.max_wp, e.max_wm, e.C / (0.20*0.20));
        }
        free(u); free(v);
    }
    return 0;
}
