# Erdős Problem #536 — Quantitative Upper Bound

[Paper (PDF)](paper/erdos536.pdf) · [LaTeX source](paper/erdos536.tex) · [Problem statement](https://www.erdosproblems.com/536)

Let $f(N)$ be the maximum cardinality of a subset $A \subseteq \{1,\dots,N\}$ containing no three distinct elements $a, b, c \in A$ with
$$\operatorname{lcm}(a, b) = \operatorname{lcm}(b, c) = \operatorname{lcm}(a, c).$$

## Main Result

There exists an absolute constant $c > 0$ such that
$$f(N) \ll \frac{N}{(\log\log N)^c}.$$

## Attribution & What Is New

In July 2026, Shouqiao Wang ([`ShouqiaoW/erdos/536`](https://github.com/ShouqiaoW/erdos/tree/main/536)) proved the qualitative bound $f(N) = o(N)$ (with a Lean 4 formalization) via a one-band five-state balanced triple law, unit-exponent deletion, alternative-band marginal flattening ($M \gg H^2/\varepsilon^2$ bands per coordinate), and the Ellenberg–Gijswijt cap-set theorem.

Building directly on Wang's one-band five-state moment estimates (proved in self-contained form in Section 6 using only the classical prime number theorem with de la Vallée Poussin error term), this paper removes the alternative-band bottleneck and unit-exponent deletion to obtain the first quantitative power saving in $\log\log N$:

1. **Exact-marginal completion with one band per coordinate (Lemma 3.1):** Truncate the symmetric one-band triple law where the root density exceeds $6K$, scale by $1/(12K)$ so its marginal is dominated pointwise by the full multiplicative measure $\gamma_Q$, and fill the residual mass with constant triples $(q,q,q)$. Every coordinate then has *exact* marginal $\gamma_Q$ with active probability $\ge 1/(24K)$.
2. **Random-dimension cap-set and min-vertex moving cutoff (Proposition 4.1):** Drawing a single cutoff $X$ with density $m\mathbf{1}_{x \ge m}\,dx/x^2$ ($m = \min_\omega v_\omega$) gives exact cancellation $(\delta_P/q)\cdot q = \delta_P$ and $C(P) \le 3e^B\rho^k$.
3. **Uniform Bonferroni sieve on $[N]$ (Proposition 5.1):** An even-degree Bonferroni bound ($J = 2\lceil 5\log\log N\rceil$) transfers $C(P)$ uniformly to $f(N)$ for any prime set $P \subseteq \{p \le \exp(\sqrt{\log N})\}$, accommodating $k = (\log\log\log N)/\log 200 + O(1)$ disjoint bands.

## Lean 4 Verification

[Lean source](lean/Erdos536.lean) · [Pinned toolchain](lean/lean-toolchain)

Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalizes the core finite theorems of Sections 3–5 with zero `sorry`, zero warnings, and only standard axioms (`[propext, Classical.choice, Quot.sound]`):

- `isLcmTriangle_pair_products` & `LcmTriangleFree.image_mul_left` — pair-product LCM-triangle characterization and scaling invariance.
- `completeTripleWeights_spec` — truncation + constant-triple completion giving exact marginal $\gamma$ on all three coordinates and active mass $\ge 1/(24K)$.
- `finite_completed_bands_capacity` — random-dimension cap-set + min-vertex moving cutoff bound $C(P) \le 3e^B \prod_i (1 - a_i(1-\kappa))$.
- `fibreSum_le_of_nat_div` — exact fibre sum exchange and summation-by-parts transfer.

To verify locally:
```bash
cd lean && lake build Erdos536
```
