# Erdős Problem #536 — Quantitative Upper Bound

[Paper (PDF)](paper/erdos536.pdf) · [LaTeX source](paper/erdos536.tex) · [Problem statement](https://www.erdosproblems.com/536)

Let $f(N)$ be the maximum cardinality of a subset $A \subseteq \{1,\dots,N\}$ containing no three distinct elements $a, b, c \in A$ with
$$\operatorname{lcm}(a, b) = \operatorname{lcm}(b, c) = \operatorname{lcm}(a, c).$$

## Main Result

There exists an absolute constant $c > 0$ such that, for all sufficiently large integers $N$,
$$f(N) \ll \frac{N}{(\log\log N)^c}.$$

## Attribution & What Is New

In July 2026, Shouqiao Wang ([`ShouqiaoW/erdos/536`](https://github.com/ShouqiaoW/erdos/tree/main/536)) posted a manuscript proving the qualitative bound $f(N) = o(N)$, with a companion Lean 4 development verifying components of the proof, via a one-band five-state balanced triple law, unit-exponent deletion, alternative-band marginal flattening ($M$ alternatives per coordinate, with whole-word $L^1$ error at most $H\sqrt{K/M}$), and the Ellenberg–Gijswijt cap-set theorem.

Building directly on Wang's one-band five-state moment estimates (reproduced in self-contained form in Section 7 using only the classical prime number theorem with de la Vallée Poussin's error term), this paper removes the alternative-band bottleneck and unit-exponent deletion to obtain a quantitative upper bound with a power saving in $\log\log N$:

1. **Exact-marginal completion with one band per coordinate (Lemma 3.1):** Retain a triple only when $g_T(q_r) \le 6K$ for each $r \in \{0,1,2\}$, scale by $1/(12K)$ so its marginal is dominated pointwise by the full multiplicative measure $\gamma_Q$, and fill the residual mass with constant triples $(q,q,q)$. Every coordinate then has *exact* marginal $\gamma_Q$ with active probability $\ge 1/(24K)$.
2. **Random-dimension cap-set and min-vertex moving cutoff (Proposition 4.1):** Given the cube, drawing a single cutoff $X$ with density $x \mapsto m\mathbf{1}_{x \ge m}/x^2$ ($m = \min_\omega v_\omega$) combines $m \ge e^{-B}v_\omega$ with the exact cancellation $(\delta_P/q)\cdot q = \delta_P$ to yield $C(P) \le 3e^B\rho^k$.
3. **Uniform Bonferroni sieve on $[N]$ (Proposition 5.1):** An even-degree Bonferroni bound ($J = 2\lceil 5\log\log N\rceil$) transfers $C(P)$ uniformly to $f(N)$ for any finite set of primes $P \subseteq \{p \text{ prime} : p \le \exp(\sqrt{\log N})\}$, accommodating $k = (\log\log\log N)/\log 200 + O(1)$ disjoint bands.

## Lean 4 Verification

[Lean source](lean/Erdos536.lean) · [Pinned toolchain](lean/lean-toolchain)

The Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) development verifies finite-support components of the arguments in Sections 3–5 with zero `sorry`, zero warnings, and only standard axioms (`[propext, Classical.choice, Quot.sound]`):

- `isLcmTriangle_pair_products`, `isLcmTriangle_mul_left`, `LcmTriangleFree.image_mul_left`, and `isLcmTriangle_band_products` — pair products of pairwise coprime $x,y,z > 1$ form LCM-triangles, invariance under positive scaling, and affine lines in band-product cubes yield LCM-triangles.
- `completeTripleWeights_spec` — truncation + constant-triple completion on a finite type giving exact marginal $\gamma$ on all three coordinates and active mass $\ge 1/(24K)$ (assuming $\mu/2 \le \gamma$, symmetry, and the $L^2$ bound).
- `finite_completed_bands_capacity` — finite-support capacity $\le 3e^B \prod_i (1 - a_i(1-\kappa))$ (assuming `CapSetBound κ` and the log-range bound).
- `fibreSum_eq_sum_increments` and `fibreSum_le_of_nat_div` — exact fibre sum exchange and summation-by-parts transfer (assuming the uniform rough-number bound `hrough`).

The passage to the infinite prime monoid $\mathcal{M}_P$, Ellenberg–Gijswijt, the Bonferroni/Markov sieve bounds, the one-band moment estimates (Proposition 2.1 / Section 7), and the asymptotic Theorem 1.1 are proved in the paper and are not formalized in Lean.

To verify locally:
```bash
cd lean && lake exe cache get && lake build Erdos536
```
