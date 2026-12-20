# Erdős Problem 800 (`JSP-000657`): Linear Ramsey Numbers for Graphs Without Adjacent Vertices of Degree at Least Three in Lean 4

**Authors:** Tyler Wildberger ([ORCID: `0009-0004-8896-0539`](https://orcid.org/0009-0004-8896-0539)) and Anugya Sood (*Department of Philosophy, The Hebrew University of Jerusalem*, [ORCID: `0009-0007-0497-5998`](https://orcid.org/0009-0007-0497-5998))  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · `0` `sorry`s · `0` custom axioms · `0` `native_decide`

Complete, unconditional Lean `4.36.0` formalization over stock Mathlib and public mathematical exposition of [Erdős Problem #800](https://www.erdosproblems.com/800) (`JSP-000657`), originating in the Ramsey-linearity program of Stefan A. Burr and Paul Erdős (1975) and resolved by Noga Alon (*"Subdivided graphs have linear Ramsey numbers"*, *Journal of Graph Theory* **18**(4) (1994), 343–347, Theorem 1.1 at $\Delta = 2$):

> *There exists an absolute constant $C > 0$ such that every $n$-vertex simple graph $G$ with no two adjacent vertices of degree $\ge 3$ satisfies $R(G) \le C n$.*

*(Historical & Scope Note: Every $1$-subdivided graph—formed by subdividing each edge of a base graph once—is necessarily bipartite and has no two adjacent vertices of degree $\ge 3$, forming a **proper motivating subclass** of the degree-defined class in Erdős Problem #800, which also includes non-bipartite graphs such as $K_3$, odd cycles, and triangle windmills around a high-degree hub. Alon's 1994 Theorem 1.1 proves more generally that $R(G) \le c(\Delta) n$ whenever no edge joins two vertices of degree $> \Delta$, without stating a numerical value for $c(2)$; the explicit constant $524288 = 2^{19}$ below is derived by the quantitative multi-scale Dependent Random Choice proof construction in this Lean formalization.)*

## Main Proved Theorems (`Solution.lean` / `Challenge.lean`)

1. **Erdős Problem #800 (`Erdos800Challenge.erdos_800`):** Standalone stock-Mathlib adaptation of `Erdos800.erdos_800` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/800.lean) (`FormalConjectures/ErdosProblems/800.lean` at immutable commit `eba4bb653e77d345ced35adab1a25d20ca460701`), proving $\exists C > 0,\ \forall n\ V\ G,\ |V| = n \to (\forall u\ v,\ G.\mathrm{Adj}\ u\ v \to \neg(3 \le \deg_G(u) \land 3 \le \deg_G(v))) \to R(G) \le C n$.
2. **Explicit Quantitative Linear Ramsey Bound (`Erdos800Challenge.alon_1994_explicit`):** For every $n \ge 0$ and every $n$-vertex simple graph $G$ **with no two adjacent vertices of degree $\ge 3$**, $\mathrm{diagonalGraphRamsey}\ G \le 524288 \cdot n$, where $524288 = 2^{19}$ is the explicit constant produced by this formalization's quantitative implementation of Alon's 1994 method. *(The no-adjacent-degree-$\ge 3$ hypothesis is essential: an unrestricted $524288 \cdot n$ bound fails on general finite graphs, e.g. on the $64$-vertex clique $K_{64}$, where Erdős's 1947 lower bound gives $R(K_{64}) > 2^{32} = 4{,}294{,}967{,}296 > 524{,}288 \times 64 = 33{,}554{,}432$.)*
3. **Complement-Pair & 2-Edge-Partition Equivalence (`Erdos800Challenge.diagonalGraphRamsey_eq_multicolourRamsey_two`, `erdos_800_multicolour_two`):** Proves $\mathrm{diagonalGraphRamsey}\ G = \mathrm{multicolourRamsey}\ G\ 2$ for all finite simple graphs $G$ (where nonemptiness of the Ramsey witness set for arbitrary finite graphs holds by classical finite Ramsey existence $R(G) \le R(K_n) < \infty$, while for graphs with no adjacent vertices of degree $\ge 3$ it is witnessed constructively in this repository by $N = 524288 n$), and deduces the linear bound $\mathrm{multicolourRamsey}\ G\ 2 \le C n$ under the same degree hypothesis.

## Specification Alignment & Verification Summary

- **`FormalConjectures` Adaptation & Intra-Repository Checks:** Because `Challenge.lean` and `Solution.lean` import stock Mathlib exclusively (`0` dependency on `FormalConjecturesUtil`), `IsEdgeColouring`, `graphRamsey`, `diagonalGraphRamsey`, and `multicolourRamsey` are inlined with identical mathematical bodies inside `namespace Erdos800Challenge` (and `namespace Erdos800` in `Erdos800/Basic.lean`) rather than `namespace SimpleGraph`, omitting `FormalConjectures`' custom `@[category ...]` attributes. The private `rfl` lemmas in `Solution.lean` verify **intra-repository** definitional equality between `Solution.lean` (`Erdos800Challenge`) and `Erdos800/Basic.lean` (`Erdos800`), `Audit.lean` runs `#print axioms` on the four exported theorems (`[propext, Classical.choice, Quot.sound]` only), and `lake comparator` compares `Solution` against `Challenge`.
- **Kernel Replay & Palomar CI Verification:**
  - *Local replay (`six_kernel_receipt.log`):* Verified locally with `lake build` + `Audit.lean`, `leanchecker` in both standard and `--paranoid` modes (two modes of the same `leanchecker` tool driving Lean's default kernel, run outside `bwrap`), `lake comparator` (the only local step executed inside `bwrap`, replaying through Lean's default kernel, `nanoda_bin` / NanoDa, and `con-ron`), and `leanexport` piped outside `bwrap` to `con-leche --verified` and `lean4lean --import` (covering five distinct kernel implementations in total).
  - *Independent Palomar verification:* Palomar GitHub Actions workflow `50512945304` independently replayed `comparator.json` and recorded acceptance by **Lean's default kernel**, **`con-ron`**, and **`NanoDa`**.

## Repository Architecture

- `Challenge.lean`: Self-contained stock-Mathlib challenge specification (`0` project imports, `0` `sorry`s in definitions).
- `Erdos800/Basic.lean`: Ramsey definitions (`IsEdgeColouring`, `graphRamsey`, `diagonalGraphRamsey`, `multicolourRamsey`), `n = 0` empty-graph base case, `diagonalGraphRamsey = multicolourRamsey · 2`, and non-dependent `PartialCopy` extension API.
- `Erdos800/Coloring.lean`: Component-free fixed-$H$ $3$-colouring induction, Golden Embedding Lemma, Sparse-Subset Corollary, potential-function minimum-internal-degree peeling, and $2$-path bridge-degree sum bound $\le 2n$.
- `Erdos800/DependentRandomChoice.lean`: Majority-colour high-degree pool $V^*$, discrete Cauchy–Schwarz, single DRC + Markov pruning step (`step_drc`), and multi-scale nested DRC hierarchy (`DRCHierarchy` with $Q_k = 96^k$).
- `Erdos800/Embedding.lean`: Three-stage embedding ($V_1 \to A_1$ top-down across degree strata $S_k$, $V_2' \to A_1$, and $V_{2,\mathrm{bridge}} \cup V_3 \to \mathrm{Fin}\ N$) and assembly of all main theorems.
- `Solution.lean` & `Audit.lean`: Comparator-aligned solution module (`0` dependency on `Challenge.lean`) and axiom audit (`[propext, Classical.choice, Quot.sound]` only).
- `PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md`: Companion public mathematical exposition and specification audit.

## Acknowledgements

This research was supported by the Israel Science Foundation within the MAPATZ program (Grant No. 399/23).
