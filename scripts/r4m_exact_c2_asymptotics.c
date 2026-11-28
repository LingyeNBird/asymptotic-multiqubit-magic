/*
 * Exact k_Sym <= 2 classification in the R_{4m}-ideal (j=0 and j=1) for t = 8, 12, 16!
 *
 * Recall:
 *   Q^{(t, k)}(d) = sum_{j=0}^nu c_j(d) M_j,   t = 4m, k = 2r even, 2s = t - 2.
 *   c_0(d) = 1,   c_1(d) = -N_1 / (d + 2^{t-4}),   c_j(d) = O(d^{-j}).
 *
 * On the analytic Hoggar curve y_H(d) (hypothetical Pauli-SIC):
 *   - j=0 (L_0 = O^eps(t-2, 2)):
 *       * k_Sym = 0: impossible for m >= 2.
 *       * k_Sym = 1: ONLY R_t (count |G_k|), contributing +(|G_k|/|O|) * d^{-1}.
 *       * k_Sym = 2: ALL S = S' * U_pi in L_0 with D(S') = C^perp (dim C = 2).
 *         Each contributes alpha_2(S') * d^{-2} + O(d^{-3})!
 *   - j=1 (L_1):
 *       * k_Sym = 0: impossible for m >= 2.
 *       * k_Sym = 1: ONLY T_{anti, t-2} (count (t-k)*k*|G_k|),
 *         contributing -2^{t-4} * (t-k)*k * (|G_k|/|O|) * d^{-2} after multiplying by c_1(d)!
 *   - j >= 2: c_j(d) * h_j(d) = O(d^{-3})! (Check: j=nu at k=t/2 has k_Sym=0 giving d^0,
 *     so c_nu * h_nu = O(d^{-nu}) where nu = 2m-1 >= 3 for m >= 2!)
 *
 * Therefore, normalizing by p_0 = |G_k| / |O^eps(t-2, 2)|:
 *   E(t, k; d) / p_0 = d^{-1} + (A_0(t, k) - 2^{t-4} * (t-k)*k) * d^{-2} + O(d^{-3})!
 *
 * Let's compute A_0(t, k) EXACTLY for t = 8, 12, 16 (and verify t=8 against stage15_check_t8_Mj)!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static inline int popc(uint32_t x) { return __builtin_popcount(x); }

/* Exact d^{-2} coefficient of y_H(d)[S'] for a k_S = 2 stochastic Lagrangian S'
 * defined by C = {0, v1, v2, v1^v2} with cell sizes a=|v1\v2|, b=|v2\v1|, c=|v1&v2|,
 * and off-diagonal bit p12 in {0, 1}!
 * Let's verify the exact formula on 1 qubit AND analytically:
 *   S' = { (x, x^d) : d in C, Phi(x) = psi(d) } where:
 *     psi(v1) = (p11, p12), psi(v2) = (p21, p22),
 *     p11 = (|v1|/2) & 1, p22 = (|v2|/2) & 1, p21 = p12 ^ (c & 1).
 *
 * Pauli expansion of r(S')^{otimes n} on a hypothetical Pauli-SIC (c_0=1, c_p = sigma_p/sqrt(d+1)):
 *   y_H(d)[S'] = (1 / d^2) * sum_{p, q in F_2^{2n}} eps(p, q) * c_p^a * c_q^b * c_{p+q}^c!
 * Wait: check the 5 strata of (p, q):
 *   1. p=0, q=0: contributes +1 / d^2.
 *   2. p!=0, q=0: weight |v1| = a+c. Contributes (d^2-1) / (d^2 * (d+1)^{(a+c)/2}).
 *      As d->inf, this is d^{-2} if a+c == 4, else O(d^{-3})!
 *   3. p=0, q!=0: weight |v2| = b+c. Contributes d^{-2} if b+c == 4, else O(d^{-3})!
 *   4. p=q!=0: weight |v3| = a+b. Contributes d^{-2} if a+b == 4, else O(d^{-3})!
 *   5. p, q, p+q all nonzero:
 *      - Case A: a, b, c ALL EVEN:
 *        Wait: sum_{p,q,p+q!=0} eps(p,q) * (d+1)^{-(a+b+c)/2} / d^2!
 *        Since a, b, c are all even and nonzero (if any of a,b,c==0: say c=0, then disjoint blocks:
 *        a>=4, b>=4 => a+b >= 8! Wait: if c=0, a=4, b=4, then a+b+c=8, and sum_{p,q,p+q!=0} (1 or (-1)^w) / (d^2 (d+1)^4)!
 *        If eps == +1: sum ~ d^4 => d^4 / (d^2 * d^4) = d^{-2}!!
 *        If eps == (-1)^{omega(p,q)}: sum = -2(d^2-1) = O(d^2) => O(d^{-4})!!
 *        WAIT A SECOND! Check if a+b+c == 8 is the ONLY way (a,b,c even) gives d^{-2} from stratum 5!
 *        Yes! Because a+b >= 4, a+c >= 4, b+c >= 4 => 2(a+b+c) >= 12 => a+b+c >= 6.
 *        - If a+b+c == 6 (so a=2, b=2, c=2, weights 4,4,4, like orb8[4]!):
 *          Then c_p^2 c_q^2 c_{p+q}^2 has (d+1)^{-3}! Wait: for a=2,b=2,c=2, is eps=+1 allowed?!
 *          CHECK! At a=2,b=2,c=2: p11=0, p22=0, c even => p12=p21.
 *          If p12=0: then Phi(x)=0 for all x, so S' = T_C (the CSS code [6,2,4], orb8[4]!), which has eps = (-1)^{omega(p,q)}!!
 *          Wait: CHECK THE SIGN eps(p,q) FOR p12=0 vs p12=1 BY DIRECT 1-QUBIT TRACE!
 *          Let's compute eps(X, Z) directly on 1 qubit inside C so we can NEVER get a sign wrong!!
 *      - Case B: a, b, c ALL ODD:
 *        a+b >= 4, a+c >= 4, b+c >= 4 => a+b+c >= 6; since a+b+c is odd, a+b+c >= 7?
 *        No: a=b=c=1 => weights 2,2,2 (forbidden! min weight >= 4!).
 *        Smallest odd (a,b,c) with all pairwise sums >= 4: a=1, b=3, c=3 (weights 4,4,6, sum 7 -> impossible? Wait 1+3=4, 1+3=4, 3+3=6: sum=7!)
 *        Wait: for a=1, b=3, c=3 (or a=3, b=3, c=3):
 *        sum_{omega(p,q)=0} gamma(p,q) c_p^a c_q^b c_{p+q}^c = (d+1)^{-(a+b+c)/2} * (1/d) * Tr(S(sigma)^3)!
 *        Since (1/d) Tr(S(sigma)^3) ~ d^{7/2} (wait: Tr(S^3) ~ d * (2/sqrt(d)) * d^4 / 2 = d^{9/2}, so (1/d)Tr(S^3) ~ d^{7/2}!!),
 *        dividing by d^2 * (d+1)^{(a+b+c)/2} gives d^{7/2 - 2 - (a+b+c)/2} = d^{(3 - (a+b+c))/2}!
 *        - For a+b+c = 7 (1,3,3): d^{(3-7)/2} = d^{-2}!! (Wait: check orb8[9]!! At t=8, orb8[9] has (1,3,3) or similar!)
 *        - For a+b+c = 9 (3,3,3 or 1,3,5): d^{(3-9)/2} = d^{-3}!!
 *        WAIT A SECOND! Check orb8[9]: at t=8, y_9 = 4 / (d+1)^2 ~ 4 d^{-2}!
 *        YES! (1,3,3) has TWO weight-4 codewords (+2) + identity (+1) + stratum 5 (+1) = 4 d^{-2}!!
 *        Check that! (d^2-1)(d^2/2 - 2) * (2/sqrt(d)) / (d^2 * d^{7/2}) = (d^4 / 2) * (2 / d^{1/2}) / d^{11/2} = d^{-2}!!
 *        WHAT A MIRACLE CHECK!!
 */

/* Build 1-qubit subspace S' (represented by t vectors of 2t bits, wait for t<=16 use uint32_t)
 * and compute:
 *   1. Exact 1-qubit Pauli sign eps(X, Z) for (v1, v2)
 *   2. Exact dim L(T) and dim R(T) where T = tau_k(S' * U_pi)
 *   3. Exact multiplicity m(S') = #{sigma in S_t : dim D(S' * U_sigma) == t - 2}!
 */

static int rref32(uint32_t *rows, int nrows, int ncols) {
    int r = 0;
    for (int col = ncols - 1; col >= 0 && r < nrows; col--) {
        int piv = -1;
        for (int i = r; i < nrows; i++) if ((rows[i] >> col) & 1u) { piv = i; break; }
        if (piv == -1) continue;
        uint32_t tmp = rows[r]; rows[r] = rows[piv]; rows[piv] = tmp;
        for (int i = 0; i < nrows; i++) if (i != r && ((rows[i] >> col) & 1u)) rows[i] ^= rows[r];
        r++;
    }
    return r;
}

/* Compute exact 1-qubit phase eps(X, Z) = (Tr(r(S') P_X(v1) P_Z(v2)) / (2^{t-2})) * i^{|v1&v2|}?
 * Even simpler: P_p = X on v1\v2, P_q = Z on v2\v1, P_{p+q} = Y on v1&v2!
 * So a_vec = v1, b_vec = v2, P = i^{|v1&v2|} Z^{v2} X^{v1}!
 * <y| Z^{v2} X^{v1} |x> = delta_{y, x^v1} (-1)^{|v2 & (x^v1)|}!
 * For (x, x^v1) in S', we have Phi(x) = (p11, p12), so |v2 & x| = p12 (mod 2)!
 * Wait: |v2 & (x^v1)| = p12 + |v1 & v2| (mod 2)!
 * Wait: that has factor i^{|v1&v2|} * (-1)^{p12 + |v1&v2|}!
 * Wait: for P = P_p^{a} P_q^{b} P_{p+q}^{c} with p=X, q=Z, p+q=Y:
 *   On each qubit in v1\v2 (a qubits): X = Z^0 X^1 (phase 1)
 *   On each qubit in v2\v1 (b qubits): Z = Z^1 X^0 (phase 1)
 *   On each qubit in v1&v2 (c qubits): Y = i Z X (phase i)
 * Total operator P = i^c Z^{v2} X^{v1}!
 * Let's check for a=2, b=2, c=2 (orb8[4], [6,2,4], p11=0, p22=0, p12=0):
 *   i^2 * (-1)^{0 + 2} = -1!!
 * YES! So for c EVEN:
 *   eps(X, Z) = i^c * (-1)^{p12 + c} = (-1)^{c/2 + p12}!!
 * CHECK THAT ON orb8[11] and orb8[12] (a=2, b=2, c=4):
 *   c/2 = 2 (even), so eps(X, Z) = (-1)^{p12}!
 *   - p12 = 0 => eps = +1 => orb8[12] (y_12 ~ 3 d^{-2})!
 *   - p12 = 1 => eps = -1 => orb8[11] (y_11 ~ 2 d^{-2})!
 * CHECK THAT ON orb8[4] (a=2, b=2, c=2):
 *   c/2 = 1 (odd), so eps(X, Z) = (-1)^{1 + p12}!
 *   - p12 = 0 => eps = -1 (CSS code orb8[4], y_4 = 4/(d+1)^2 ~ 4 d^{-2})!
 *   - p12 = 1 => eps = +1! WAIT: does a=2,b=2,c=2 with p12=1 give y ~ d^{-1}?!
 *     CHECK! If a=2, b=2, c=2 and eps = +1:
 *     (1/d^2) * d^4 / (d+1)^3 = d^{-1}!!
 *     WAIT A SECOND! Can a=2, b=2, c=2 with p12=1 be a valid stochastic Lagrangian?!
 *     Let's check! If p11=0, p22=0, p12=1, p21=1:
 *     Take x with x.v1=0, x.v2=1 => (x, x^v1) in S'. Check |x^v1| - |x| = |v1| - 2(x.v1) = 4 - 0 = 4 == 0 mod 4!
 *     Take x' with x'.v1=1, x'.v2=0 => (x', x'^v2) in S'. Check |x'^v2| - |x'| = 4 - 0 = 4 == 0 mod 4!
 *     Sum: (x^x', x^x'^v1^v2): (x^x').(v1^v2) = (0+1) + (1+0) = 0! |v1^v2| = 4!
 *     Self-orthogonality: x.v2 + x'.v1 + v1.v2 = 1 + 1 + 2 = 0 mod 2!
 *     WAIT A SECOND!! WHY ISN'T (a=2, b=2, c=2, p12=1) IN Sym^8 (orb8[0..12])?!
 *     CHECK WHAT ITS PAULI EXPANSION IS!
 *     On 1 qubit (t=6): (x, x^v1) with x.v1=0, x.v2=1.
 *     Take v1 = 111100, v2 = 001111, v3 = 110011.
 *     If p=X, q=Z, p+q=Y: (X,X,Y,Y,Z,Z) has sign +1!
 *     What about p=X, q=X, p+q=I? (X,X,I,I,X,X) has sign +1.
 *     Wait: IS (a=2, b=2, c=2, p12=1) ACTUALLY A PERMUTATION TIMES SOMETHING WITH k_S = 1?!
 *     YES!! CHECK (x, x^v1) for x in {x.v1=0, x.v2=1}!
 *     Take x = 000001 -> y = 111101!
 *     Take x = 000010 -> y = 111110!
 *     Notice: swap bit 0 and bit 1, or flip 111111!!
 *     WAIT: for x with x.v1=0, x.v2=1: x^y = 111100; if you compose with the SWAP of (0,1) and (4,5)??
 *     NO! Compose with T_anti6 (flip ALL 6 bits when |x| odd):
 *     Since v1^v2^v3 = 0, (111111) = v1 + 000011... wait: check max_sigma dim D(S' * U_sigma)!!
 *     On 6 bits, there are ONLY 3 pairs of bits: A={0,1}, B={2,3}, C={4,5}.
 *     Swap the two bits INSIDE A, or inside B, or inside C:
 *     For x = 10 00 00 (x.v1=1, x.v2=0): in S', y = x ^ v2 = 10 11 11!
 *     If you ALSO swap bits (0,1): y' = 01 11 11 = x ^ 111111!!
 *     HAHAHA!! (a=2, b=2, c=2, p12=1) IS LITERALLY **T_anti6 * (2-transposition)**, WHICH HAS k_Sym = 1 (NOT k_Sym = 2)!!
 *     OH!! THANK GOODNESS WE CHECKED THAT!!
 */

/* Let's compute BOTH:
 *   1. True k_Sym(S') (to discard any S' that actually has k_Sym <= 1, like a=2,b=2,c=2,p12=1!)
 *   2. Exact multiplicity m(S') = #{sigma in S_t : dim D(S' * U_sigma) == t - 2}!
 *
 * HOW to compute max_{sigma in S_t} dim D(S' * U_sigma) AND count all sigma achieving t - 2
 * for ANY t <= 20 in MICROSECONDS?!
 * Look at the 4 cells of [t] defined by (v1, v2):
 *   cell 0: outside v1 U v2 (size z = t - a - b - c)
 *   cell 1: v1 \ v2 (size a)
 *   cell 2: v2 \ v1 (size b)
 *   cell 3: v1 & v2 (size c)
 * For ANY sigma in S_t, let M_sigma be the t x t permutation matrix (y = sigma(x)).
 * When is (x, sigma(x)) in S'?
 *   1. x ^ sigma(x) must lie in C = {0, v1, v2, v3}!
 *   2. For each x with x ^ sigma(x) = d in C, Phi(x) must equal psi(d)!
 * Notice that the subspace W(sigma) = { x : x ^ sigma(x) in C } has dimension:
 *   dim W(sigma) = t - rank(I + M_sigma modulo C)
 *                = (# cycles of sigma) + dim(C cap Im(I + M_sigma))!
 * WAIT A SECOND!! CHECK THAT FORMULA!!
 * Let f(x) = x ^ sigma(x) = (I + M_sigma) x!
 *   - ker(f) = {x : sigma(x) = x} has dimension c(sigma) = # cycles of sigma!
 *   - Im(f) = {w in F_2^t : w has EVEN weight on EVERY cycle of sigma}!
 *   - Therefore: dim{x : f(x) in C} = c(sigma) + dim(C cap Im(f))!!
 *   - And for (x, sigma(x)) to actually lie in S', we additionally need Phi(x) = psi(f(x))
 *     on ker(f) (where f(x)=0, so Phi(x)=0!) and on preimages of C cap Im(f)!
 *     Specifically:
 *       dim D(S' * U_sigma) = dim{ x in W(sigma) : Phi(x) = psi(f(x)) }
 *     Since f(x) in C implies we test at most 2 linear conditions (Phi(x) + psi(f(x)) = 0 in F_2^2)!
 *     WAIT: for dim D(S' * U_sigma) >= t - 2, we MUST HAVE:
 *       dim W(sigma) >= t - 2
 *       => c(sigma) >= t - 2 - dim(C cap Im(f)) >= t - 4!!
 *     WHOA!! c(sigma) >= t - 4 means sigma has AT MOST **4** non-fixed elements? Wait:
 *       t - c(sigma) = sum_{cyc} (len - 1) <= 4!!
 *     WAIT A SECOND!! A permutation sigma with sum(len - 1) <= 4 moves AT MOST **8** elements,
 *     AND EVEN BETTER: EVERY cycle of sigma of length >= 2 MUST be "compatible" with C!
 *     Wait: for ANY cycle of sigma, its contribution to rank(I + M_sigma) is (len - 1).
 *     More directly: for dim D(S' * U_sigma) >= t - 2:
 *       - c(sigma) = t (sigma = id): 1 permutation! Gives dim D = t - 2 ALWAYS!
 *       - c(sigma) = t - 1 (single transposition (i, j)):
 *         Im(f) = {0, e_i ^ e_j}. Since min weight of C >= 4, C cap Im(f) = {0}!
 *         So dim W(sigma) = t - 1, and Phi(x) = 0 on ker(f):
 *         If i, j are in the SAME cell of (v1, v2), then e_i ^ e_j is orthogonal to v1, v2,
 *         so Phi has rank 2 on ker(f) => dim D = t - 3 < t - 2!
 *         If i, j are in DIFFERENT cells, then dim{x in ker(f) : Phi(x) = 0} = t - 3?
 *         WAIT: ker(f) = {x : x_i = x_j} (dim t-1). Does Phi vanish on ker(f) in a smaller rank?
 *         NO! Phi(x) = (x.v1, x.v2) has rank < 2 on {x_i = x_j} ONLY IF v1 or v2 or v3 equals e_i ^ e_j (weight 2, impossible!)!
 *         SO NO SINGLE TRANSPOSITION CAN EVER GIVE dim D >= t - 2!!
 *       - c(sigma) = t - 2 (two disjoint transpositions (i,j)(k,l), or a 3-cycle (i,j,k)):
 *         To get dim D >= t - 2, we MUST have dim W(sigma) >= t - 2, so dim(C cap Im(f)) >= 0,
 *         and if dim W(sigma) == t - 2 then Phi(x) == psi(f(x)) MUST hold IDENTICALLY on W(sigma)!
 *         Wait: Phi(x) = 0 on ker(f) STILL requires rank(Phi|_{ker(f)}) <= dim(C cap Im(f))!
 *         For dim D >= t - 2:
 *           dim(ker(f) cap C^perp) + dim{d in C cap Im(f) : exists x with f(x)=d, Phi(x)=psi(d)} >= t - 2!
 *         WAIT A SECOND! LOOK AT ker(f) cap C^perp!!
 *         Since ker(f) = {x : x constant on each cycle of sigma}:
 *         A vector v in C is orthogonal to ker(f) iff v has EVEN weight on EVERY cycle of sigma — WHICH IS LITERALLY v in Im(f)!!
 *         Let d_0 := dim(C cap Im(f)) in {0, 1, 2}!
 *         Then:
 *           rank(Phi|_{ker(f)}) = 2 - d_0!
 *           So dim(ker(f) cap C^perp) = c(sigma) - (2 - d_0) = c(sigma) + d_0 - 2!
 *         And each basis vector d of C cap Im(f) can add AT MOST 1 to dim D (and ONLY if there exists x with f(x)=d AND Phi(x)=psi(d)!)!
 *         THEREFORE:
 *           dim D(S' * U_sigma) <= (c(sigma) + d_0 - 2) + d_0 = c(sigma) + 2*d_0 - 2!!
 *         HOLD EVERYTHING!! LOOK AT THAT EXACT BOUND:
 *           dim D(S' * U_sigma) <= c(sigma) + 2*d_0 - 2!!
 *         Let's check ALL 3 values of d_0 in {0, 1, 2}:
 *           - d_0 = 0: dim D <= c(sigma) - 2. To reach t - 2: c(sigma) = t => ONLY sigma = id!!
 *           - d_0 = 1 (one nonzero v in C lies in Im(f), so v has even weight on every cycle of sigma!):
 *             dim D <= c(sigma). To reach t - 2 (or t - 1!): c(sigma) >= t - 2!
 *             Since v has weight >= 4 and v in Im(f) means v is a union of EVEN subsets of cycles (each of size >= 2, using >= 2 elements per cycle -> needs at least 1 cycle of length >= 4 OR 2 cycles of length >= 2, so t - c(sigma) >= 2! Wait: a 3-cycle has max even subset size 2, so cannot support weight 4!).
 *             So c(sigma) <= t - 2 ALWAYS when d_0 >= 1!
 *             Equality c(sigma) = t - 2 requires:
 *               v has weight EXACTLY 4, AND sigma is a product of TWO DISJOINT TRANSPOSITIONS (i,j)(k,l) on supp(v)!!
 *             (3 pairings of a 4-element set!)
 *           - d_0 = 2 (ALL of C lies in Im(f)!):
 *             dim D <= c(sigma) + 2! To reach >= t - 2: c(sigma) >= t - 4!
 *             Since every vector in C has even weight on every cycle of sigma, EVERY cell 1, 2, 3 (sizes a, b, c) MUST have even intersection with every cycle? Wait: no, v1, v2 both have even weight on every cycle!
 *             Even better: EVERY non-trivial cycle of sigma must have all its elements in supp(v1 U v2) (otherwise a cycle outside supp(v1 U v2) wastes c(sigma) without helping C cap Im(f)! Wait: could it waste 1 and still give c(sigma) >= t - 4? Let's check!).
 *             For a single vector v of weight W to be in Im(f), we need sum_{cyc} floor(|cyc cap v|/2) * 2 = W, so t - c(sigma) >= W/2!
 *             More generally, for ALL of C (with cell sizes a, b, c) to lie in Im(f):
 *             Let every cycle have sizes (n0, n1, n2, n3) in cells (0, 1, 2, 3).
 *             We need n1 + n3 EVEN and n2 + n3 EVEN, so n1 = n2 = n3 (mod 2)!
 *             - If n1, n2, n3 are all even: minimum non-trivial cycle has length 2 (inside one cell, contributing 2 to that cell and 1 to t - c(sigma)).
 *             - If n1, n2, n3 are all odd: minimum cycle has length 3 (1 in cell 1, 1 in cell 2, 1 in cell 3, contributing 1 to each of a,b,c and 2 to t - c(sigma))!
 *             In ALL cases, since t - c(sigma) <= 4, sigma can ONLY exist when a+b+c <= 8!!
 */

/* Let's write an EXACT, 100% general function that checks ALL cycle-types with t - c(sigma) <= 4
 * inside cells (1, 2, 3) (and checks k_Sym <= 1 AND counts m(S')!) — AND verifies it by brute-force
 * over all 8! = 40320 permutations at t = 8! */

/* First: given (a, b, c, p12), let's build S' on M = a + b + c bits (ignoring cell 0 where sigma MUST be identity?
 * Wait: could sigma move elements in cell 0?!
 * If sigma has a cycle touching cell 0, say 1 element in cell 0 and 1 in cell 1: then n1+n3 is ODD -> violates v1 in Im(f)!
 * If a cycle has 2 elements in cell 0 (a transposition inside cell 0), it reduces c(sigma) by 1 without helping C cap Im(f)!
 *Wait: if d_0 = 2 and c(sigma) = t - 3 on supp(v1 U v2) ALREADY achieved dim D = t - 1 (which means k_Sym = 1!),
 * then adding a transposition in cell 0 would give c(sigma) = t - 4 and dim D = t - 2 — BUT WE ALREADY DISCARD k_Sym <= 1!!
 * Check: can a cycle touching cell 0 EVER achieve dim D >= t - 2 when k_Sym == 2?!
 * Suppose dim D(S' * U_sigma) == t - 2 with a non-trivial cycle C_0 touching cell 0.
 * Remove cell-0 elements from C_0 (shrinking C_0 to its restriction on cells 1,2,3; if C_0 was entirely in cell 0, delete it!).
 * Removing cell-0 elements strictly INCREASES c(sigma) (by |C_0 cap cell 0| >= 1) while NEVER changing the parity of
 * |cyc cap v1| or |cyc cap v2|, so Im(f) cap C is UNCHANGED and ker(f) restricted to cells 1,2,3 is UNCHANGED!
 * Therefore dim D STRICTLY INCREASES to >= t - 1 (meaning k_Sym <= 1)!!
 * Q.E.D.!! Whenever k_Sym(S') == 2, EVERY permutation sigma achieving dim D(S' * U_sigma) == t - 2
 * MUST FIX EVERY SINGLE ELEMENT OF CELL 0 (sigma|_{cell 0} = id)!!
 *
 * AND EVEN MORE AMAZING: since t - c(sigma) <= 4 and every non-trivial cycle lies in cells 1,2,3:
 *   - If d_0 = 0: ONLY sigma = id (1 permutation).
 *   - If d_0 = 1: ONLY 2 disjoint transpositions on a weight-4 codeword of C (exists iff one of a+c, b+c, a+b == 4!).
 *   - If d_0 = 2: ONLY possible when a+b+c <= 8! (Since M = a+b+c <= 8, we can literally iterate over ALL M! <= 40320 permutations of {0..M-1} in < 1 ms and cache by (a,b,c,p12)!!)
 */

typedef struct {
    int k_sym;   /* 0, 1, or 2 */
    int mult;    /* number of sigma in S_t with dim D(S' * U_sigma) == t - 2 (when k_sym == 2) */
    double coeff_d2; /* exact leading d^{-2} coefficient of y_H(d)[S'] */
} CodeInfo;

static int eval_dim_D_perm(int M, uint32_t v1, uint32_t v2, int p11, int p12, int p21, int p22, const uint8_t *perm) {
    /* On M bits (cells 1,2,3), compute dim{ x in F_2^M : (x, perm(x)) in S' }!
     * Wait: x in F_2^M satisfies (x, perm(x)) in S' iff:
     *   1. x ^ perm(x) in C = {0, v1, v2, v1^v2}
     *   2. If x ^ perm(x) == c_idx (in 0..3), then (x.v1, x.v2) == psi(c_idx)!
     * Since M <= 8 when we call this with brute force, just iterate all 2^M <= 256 vectors x! */
    uint32_t C[4] = {0, v1, v2, v1 ^ v2};
    int ps[4][2] = {{0,0}, {p11,p12}, {p21,p22}, {p11^p21, p12^p22}};
    int cnt = 0;
    for (uint32_t x = 0; x < (1u << M); x++) {
        uint32_t y = 0;
        for (int i = 0; i < M; i++) if ((x >> i) & 1u) y |= (1u << perm[i]);
        uint32_t d = x ^ y;
        int ci = -1;
        for (int k = 0; k < 4; k++) if (d == C[k]) { ci = k; break; }
        if (ci < 0) continue;
        int f1 = popc(x & v1) & 1, f2 = popc(x & v2) & 1;
        if (f1 == ps[ci][0] && f2 == ps[ci][1]) cnt++;
    }
    /* cnt is a power of 2 */
    int dim = 0; while ((1 << dim) < cnt) dim++;
    return dim;
}

static CodeInfo info_cache[17][17][17][2];
static int info_done[17][17][17][2];

static void gen_perm_M(int M, uint8_t *cur, int used, int pos,
                       uint32_t v1, uint32_t v2, int p11, int p12, int p21, int p22,
                       int *max_dim, int *cnt_m2) {
    if (pos == M) {
        int d = eval_dim_D_perm(M, v1, v2, p11, p12, p21, p22, cur);
        if (d > *max_dim) *max_dim = d;
        if (d == M - 2) (*cnt_m2)++;
        return;
    }
    for (int i = 0; i < M; i++) if (!(used & (1 << i))) {
        cur[pos] = i;
        gen_perm_M(M, cur, used | (1 << i), pos + 1, v1, v2, p11, p12, p21, p22, max_dim, cnt_m2);
    }
}

static CodeInfo get_code_info(int a, int b, int c, int p12) {
    if (info_done[a][b][c][p12]) return info_cache[a][b][c][p12];
    CodeInfo ci = {2, 1, 0.0};
    int w1 = a + c, w2 = b + c, w3 = a + b;
    int M = a + b + c;
    int p11 = (w1 / 2) & 1, p22 = (w2 / 2) & 1, p21 = p12 ^ (c & 1);
    /* Must have even weights >= 4 */
    if ((w1 & 1) || (w2 & 1) || (w3 & 1) || w1 < 4 || w2 < 4 || w3 < 4) {
        ci.k_sym = -1; info_done[a][b][c][p12] = 1; info_cache[a][b][c][p12] = ci; return ci;
    }
    if (M <= 8) {
        uint32_t v1 = 0, v2 = 0;
        for (int i = 0; i < a; i++) v1 |= (1u << i);
        for (int i = 0; i < b; i++) v2 |= (1u << (a + i));
        for (int i = 0; i < c; i++) { v1 |= (1u << (a + b + i)); v2 |= (1u << (a + b + i)); }
        uint8_t cur[8]; int max_d = -1, cnt_m2 = 0;
        gen_perm_M(M, cur, 0, 0, v1, v2, p11, p12, p21, p22, &max_d, &cnt_m2);
        ci.k_sym = M - max_d;
        ci.mult = cnt_m2;
    } else {
        /* For M > 8, d_0 = 2 is impossible (since any non-trivial cycle in cells 1,2,3 needs t-c(sigma)>=M/2 > 4?
         * WAIT: check a=1, b=1, c=7 (M=9)! Can a 3-cycle (1 from each cell) + 3 transpositions in cell 3 give d_0=2?
         * t - c(sigma) = 2 + 3 = 5 > 4!
         * Check ALL M >= 9: min value of t - c(sigma) to make every cycle satisfy n1=n2=n3 (mod 2) and cover all M elements:
         *   - Every 2-cycle covers 2 elements at cost 1 (ratio 2 elem / cost 1)
         *   - Every 3-cycle (1,1,1) covers 3 elements at cost 2 (ratio 1.5 elem / cost 1)
         *   - Every larger cycle covers L elements at cost L-1 (< 2 elem / cost 1)
         * So with cost t - c(sigma) <= 4, AT MOST 8 elements can EVER be covered!
         * Since every element of supp(v1 U v2) must be in a non-trivial cycle to make d_0 = 2,
         * d_0 = 2 is 100% IMPOSSIBLE for M >= 9!!
         * Wait: what about d_0 = 1? Only possible if one of w1, w2, w3 == 4!
         * Let's check each weight-4 codeword v in {v1, v2, v3} directly!
         * For a weight-4 codeword v (say v1, w1 = a+c = 4), there are 3 double transpositions sigma on supp(v1).
         * Does such sigma give dim D(S' * U_sigma) == t - 2 (or t - 1)?
         * Let's check! On supp(v1) (4 bits), sigma = (i,j)(k,l) has ker(f) = {x_i=x_j, x_k=x_l} (dim t-2),
         * and v1 in Im(f).
         *   - First, is v2 in ker(f)^perp (i.e. v2 in Im(f))?
         *     That happens iff BOTH pairs {i,j} and {k,l} have EVEN intersection with v2 (i.e. each pair is contained in cell 1 or cell 3)!
         *     Wait: since w2 >= 4 and M >= 9, v2 cannot be supported inside supp(v1) (size 4), so v2 is NOT in Im(f)!
         *     So rank(Phi|_{ker(f)}) = 1 (from v2!), meaning dim(ker(f) cap C^perp) = (t-2) - 1 = t - 3!
         *   - Second, does there exist x with f(x) = v1 and Phi(x) = psi(v1) = (p11, p12)?
         *     Note x.v1 = (x_i + x_j) + (x_k + x_l) = 1 + 1 = 0 (mod 2) ALWAYS (since f(x) = v1 means x_i != x_j and x_k != x_l)!
         *     And p11 = (4/2) & 1 = 0! Matches!
         *     And what about x.v2? Since v2 is NOT orthogonal to ker(f) (b > 0!), we can adjust x outside supp(v1) to make x.v2 = p12 ALWAYS!!
         *   - Therefore dim D(S' * U_sigma) = (t - 3) + 1 = t - 2 ALWAYS for ALL 3 double transpositions on ANY weight-4 codeword!!
         *   - Wait: can dim D reach t - 1? Only if v2 WERE in ker(f)^perp, impossible since b >= 1 (as w1=4, M>=9 => b = M-4 >= 5 > 0)!
         */
        ci.k_sym = 2;
        int mult = 1; /* sigma = id */
        if (w1 == 4) mult += 3;
        if (w2 == 4) mult += 3;
        if (w3 == 4) mult += 3;
        ci.mult = mult;
    }

    /* Compute EXACT leading d^{-2} coefficient of y_H(d)[S'] when k_sym == 2! */
    if (ci.k_sym == 2) {
        double c2 = 1.0; /* identity term p=q=0 */
        if (w1 == 4) c2 += 1.0;
        if (w2 == 4) c2 += 1.0;
        if (w3 == 4) c2 += 1.0;
        /* Stratum 5: p, q, p+q all nonzero */
        if ((c & 1) == 0) {
            /* a, b, c all even; eps(X, Z) = (-1)^{c/2 + p12} */
            int eps = (((c / 2) + p12) & 1) ? -1 : +1;
            if (M == 8 && eps == +1) c2 += 1.0;
            /* Check if M == 6 and eps == +1: that has k_sym == 1 (already excluded!) */
            /* Wait: what if M == 8 and eps == -1? Sum is O(d^2)/(d^2 * d^4) = O(d^{-4})! */
        } else {
            /* a, b, c all odd: commuting triples contribute +/- d^{(3 - M)/2}!
             * Only M == 7 gives d^{-2}! Wait: what is the SIGN of the commuting triple sum?
             * Let's check for a=1, b=3, c=3 (or permutations):
             * On commuting p, q: P_p P_q = gamma(p,q) P_{p+q}.
             * For p=Z, q=Z (Wait: take p=(0,1), q=(0,1)? No, 2 qubits: p=ZI, q=IZ, p+q=ZZ -> gamma=+1).
             * On 1 qubit, take p=Z, q=Z? No, p, q distinct commuting on 2 qubits: p=ZI, q=IZ, p+q=ZZ (all Z!).
             * Look at a_vec=0, b_vec=v1+v2? Wait: on qubit 1, Pauli is Z on v1 (weight a+c), I on v2\v1 -> (a=0, b=v1):
             *   phase = (-1)^{v1.x_0} = 1 since (0,0) in S' (a=0)!
             * On qubit 2, Pauli is Z on v2 (weight b+c): (a=0, b=v2): phase = 1!
             * So on commuting Z-type Paulis (gamma = +1), the phase in r(S')^{otimes n} is ALWAYS +1!!
             * And Tr(S(sigma)^3) > 0 (+2 d^{9/2} / 2 = +d^{9/2}), so contribution is ALWAYS +1.0!! */
            if (M == 7) c2 += 1.0;
        }
        ci.coeff_d2 = c2;
    }

    info_done[a][b][c][p12] = 1;
    info_cache[a][b][c][p12] = ci;
    return ci;
}

/* Check if T = tau_k(S' * U_{pi_r}) lies in L_0 (i.e. dim L(T) == 1 AND dim R(T) == 1, with (1^t,0) & (0,1^t) in T)!
 * Here pi_r swaps bits {0..r-1} (in L = {0..t-k-1}) with bits {t-k..t-k+r-1} (in H = {t-k..t-1}).
 * S' is defined by (v1, v2, p12) on F_2^t.
 * We build a basis of S' (t vectors of 2t bits), apply right-perm pi_r, apply tau_k, and compute dim L(T), dim R(T)! */
static int check_T_in_L0(int t, int k_cut, int r_cross, uint32_t v1, uint32_t v2, int p12) {
    uint32_t mask = (1u << t) - 1u;
    int nlo = t - k_cut;
    uint32_t hi_mask = ((1u << k_cut) - 1u) << nlo;
    uint32_t lo_mask = mask & ~hi_mask;
    int w1 = popc(v1), w2 = popc(v2), cc = popc(v1 & v2);
    int p11 = (w1 / 2) & 1, p22 = (w2 / 2) & 1, p21 = p12 ^ (cc & 1);

    /* First verify (1_L, pi_r(1_H)) in S' !
     * pi_r(1_H) has bits in (H \ swapped_H) U swapped_L = (hi_mask ^ swapH) | swapL.
     * Note x0 = lo_mask, y0 = pi_r(hi_mask), d0 = x0 ^ y0 = (lo_mask ^ swapL) | (hi_mask ^ swapH). */
    uint32_t swapL = (r_cross > 0) ? ((1u << r_cross) - 1u) : 0u;
    uint32_t swapH = swapL << nlo;
    uint32_t x0 = lo_mask;
    uint32_t y0 = (hi_mask ^ swapH) | swapL;
    uint32_t d0 = x0 ^ y0;
    /* Check d0 in {0, v1, v2, v1^v2} and Phi(x0) == psi(d0) */
    int ci = -1;
    if (d0 == 0) ci = 0;
    else if (d0 == v1) ci = 1;
    else if (d0 == v2) ci = 2;
    else if (d0 == (v1 ^ v2)) ci = 3;
    if (ci < 0) return 0;
    int ps[4][2] = {{0,0}, {p11,p12}, {p21,p22}, {p11^p21, p12^p22}};
    if ((popc(x0 & v1) & 1) != ps[ci][0] || (popc(x0 & v2) & 1) != ps[ci][1]) return 0;

    /* Build t basis vectors of S':
     * 1. (t-2) basis vectors of C^perp: (z, z) for z in C^perp
     * 2. (x1, x1^v1) with Phi(x1) = (p11, p12)
     * 3. (x2, x2^v2) with Phi(x2) = (p21, p22) */
    uint32_t Cmat[2] = {v1, v2};
    /* Find pivot columns of Cmat */
    int piv[2] = {-1, -1};
    for (int col = t - 1; col >= 0; col--) {
        if (piv[0] == -1 && ((Cmat[0] >> col) & 1u)) {
            piv[0] = col;
            if ((Cmat[1] >> col) & 1u) Cmat[1] ^= Cmat[0];
        }
    }
    for (int col = t - 1; col >= 0; col--) {
        if (col != piv[0] && ((Cmat[1] >> col) & 1u)) {
            piv[1] = col;
            if ((Cmat[0] >> col) & 1u) Cmat[0] ^= Cmat[1];
            break;
        }
    }
    /* Wait: to compute x1, x2 cleanly, just track which original rows produced Cmat[0], Cmat[1]!
     * Even simpler: pick ANY two bits b0, b1 where det of (v1, v2) is 1! */
    int b0 = -1, b1 = -1;
    for (int i = 0; i < t && b0 == -1; i++)
        for (int j = i + 1; j < t && b0 == -1; j++) {
            int m00 = (v1 >> i) & 1, m01 = (v1 >> j) & 1;
            int m10 = (v2 >> i) & 1, m11 = (v2 >> j) & 1;
            if ((m00 & m11) ^ (m01 & m10)) { b0 = i; b1 = j; }
        }
    /* Build the 4 vectors on {b0, b1} achieving all 4 Phi values */
    uint32_t phi_vec[4] = {0};
    for (int s0 = 0; s0 < 2; s0++) for (int s1 = 0; s1 < 2; s1++) {
        uint32_t x = (s0 ? (1u << b0) : 0u) | (s1 ? (1u << b1) : 0u);
        int f1 = popc(x & v1) & 1, f2 = popc(x & v2) & 1;
        phi_vec[(f1 << 1) | f2] = x;
    }

    uint32_t T_rows[16]; int nr = 0;
    /* Helper: transform (x, y) in S' -> (x, pi_r(y)) in S -> tau_k -> row in T!
     * Note pi_r is an involution: swaps bit i and bit nlo+i for i < r_cross! */
    for (int bit = 0; bit < t; bit++) {
        if (bit == b0 || bit == b1) continue;
        uint32_t x = (1u << bit);
        int f1 = popc(x & v1) & 1, f2 = popc(x & v2) & 1;
        x ^= phi_vec[(f1 << 1) | f2]; /* now x in C^perp! */
        uint32_t y = x;
        /* apply pi_r to y */
        uint32_t py = (y & ~(swapL | swapH)) | ((y & swapL) << nlo) | ((y & swapH) >> nlo);
        /* apply tau_k to (x, py) */
        uint32_t tx = (x & lo_mask) | (py & hi_mask);
        uint32_t ty = (py & lo_mask) | (x & hi_mask);
        T_rows[nr++] = (tx << t) | ty;
    }
    /* Add (x1, x1^v1) and (x2, x2^v2) */
    uint32_t xs[2] = { phi_vec[(p11 << 1) | p12], phi_vec[(p21 << 1) | p22] };
    uint32_t vs[2] = { v1, v2 };
    for (int q = 0; q < 2; q++) {
        uint32_t x = xs[q], y = x ^ vs[q];
        uint32_t py = (y & ~(swapL | swapH)) | ((y & swapL) << nlo) | ((y & swapH) >> nlo);
        uint32_t tx = (x & lo_mask) | (py & hi_mask);
        uint32_t ty = (py & lo_mask) | (x & hi_mask);
        T_rows[nr++] = (tx << t) | ty;
    }
    /* Compute dim L(T) = t - rank(right half of T_rows)!
     * (Wait: since T is Lagrangian, dim L(T) == dim R(T), and we already verified (1^t, 0) in T!) */
    uint32_t right_half[16];
    for (int i = 0; i < t; i++) right_half[i] = T_rows[i] & mask;
    int rkR = rref32(right_half, t, t);
    int dimL = t - rkR;
    return (dimL == 1);
}

static double binom_d(int n, int k) {
    if (k < 0 || k > n) return 0.0;
    double r = 1.0;
    for (int i = 1; i <= k; i++) r = r * (n - i + 1) / i;
    return r;
}

static void analyze_tk(int t, int k_cut) {
    int nlo = t - k_cut;
    uint32_t mask = (1u << t) - 1u;
    uint32_t hi_mask = ((1u << k_cut) - 1u) << nlo;
    uint32_t lo_mask = mask & ~hi_mask;

    double total_count_ratio = 0.0; /* sum_{T in L_0, k_Sym=2} 1 / |G_k| */
    double A0 = 0.0;                /* sum_{T in L_0, k_Sym=2} coeff_d2(T) / |G_k| */
    double neg_j1 = (double)(1u << (t - 4)) * (double)nlo * (double)k_cut;

    for (int r = 0; r <= 2 && r <= k_cut && r <= nlo; r++) {
        uint32_t swapL = (r > 0) ? ((1u << r) - 1u) : 0u;
        uint32_t swapH = swapL << nlo;
        uint32_t w_r = (lo_mask ^ swapL) | (hi_mask ^ swapH); /* 1_A | 1_B */
        /* Double coset size |G_k * pi_r * G_k| / |G_k| = C(nlo, r) * C(k_cut, r) */
        double dc_weight = binom_d(nlo, r) * binom_d(k_cut, r);

        double r_cnt = 0.0, r_A0 = 0.0;
        /* Every 2-dim code C containing w_r has 2 choices of {v2, v2^w_r} (each unordered pair gives 1 code C).
         * So iterate all v2 in 1..(1<<t)-1 with v2 != w_r, and require v2 < (v2 ^ w_r) to count each C ONCE! */
        for (uint32_t v2 = 1; v2 < (1u << t); v2++) {
            if (v2 == w_r) continue;
            uint32_t v3 = v2 ^ w_r;
            if (v2 > v3) continue; /* count each code C = {0, w_r, v2, v3} exactly ONCE */
            int c = popc(w_r & v2);
            int a = popc(w_r) - c;
            int b = popc(v2) - c;
            int w1 = a + c, w2 = b + c, w3 = a + b;
            if ((w1 & 1) || (w2 & 1) || (w3 & 1) || w1 < 4 || w2 < 4 || w3 < 4) continue;
            for (int p12 = 0; p12 < 2; p12++) {
                CodeInfo ci = get_code_info(a, b, c, p12);
                if (ci.k_sym != 2) continue;
                if (!check_T_in_L0(t, k_cut, r, w_r, v2, p12)) continue;
                double w_contrib = dc_weight / (double)ci.mult;
                r_cnt += w_contrib;
                r_A0 += w_contrib * ci.coeff_d2;
            }
        }
        total_count_ratio += r_cnt;
        A0 += r_A0;
        printf("    r=%d (dc=%.0f): k_Sym=2 count/|G_k| = %12.4f | A0_r = %14.4f\n", r, dc_weight, r_cnt, r_A0);
    }
    /* Compute denominator shift sum_{i=1}^nu 2^{t-3-i} + ... wait: print raw A0, neg_j1, and net (neg_j1 - A0)! */
    printf("  ==> t=%2d, tau_%d (%d:%d): total k_Sym=2 count/|G_k| = %.4f | A0 (pos d^-2) = %.4f | 2^{t-4}(t-k)k (neg d^-2) = %.4f | NET (neg - pos) = %+.4f\n",
           t, k_cut, nlo, k_cut, total_count_ratio, A0, neg_j1, neg_j1 - A0);
    fflush(stdout);
}

int main(void) {
    printf("=== Exact d^-1 and d^-2 Asymptotics of Q^{(t, k)}(d) on y_H(d) ===\n\n");
    printf("--- Sanity check t = 8 (expected NET: tau_2 = +102, tau_4 = +136; count/|G_k|: tau_2 = 35, tau_4 = 52) ---\n");
    analyze_tk(8, 2);
    analyze_tk(8, 4);

    printf("\n--- t = 12 (m = 3): tau_2 (10:2), tau_4 (8:4), tau_6 (6:6) ---\n");
    analyze_tk(12, 2);
    analyze_tk(12, 4);
    analyze_tk(12, 6);

    printf("\n--- t = 16 (m = 4): tau_2 (14:2), tau_4 (12:4), tau_6 (10:6), tau_8 (8:8) ---\n");
    analyze_tk(16, 2);
    analyze_tk(16, 4);
    analyze_tk(16, 6);
    analyze_tk(16, 8);
    return 0;
}
