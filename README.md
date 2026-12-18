# Erdős Problem 800 (`JSP-000657`): Alon's Linear Ramsey Theorem for Subdivided Graphs in Lean 4

**Authors:** Tyler Wildberger ([ORCID: `0009-0004-8896-0539`](https://orcid.org/0009-0004-8896-0539)) and Anugya Sood (*Department of Philosophy, The Hebrew University of Jerusalem*, [ORCID: `0009-0007-0497-5998`](https://orcid.org/0009-0007-0497-5998))  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · `0` `sorry`s · `0` custom axioms · `0` `native_decide`

Complete, unconditional Lean `4.36.0` formalization and public mathematical exposition of [Erdős Problem #800](https://www.erdosproblems.com/800) (`JSP-000657`), conjectured by Stefan A. Burr and Paul Erdős (1975) and proved by Noga Alon (*"Subdivided graphs have linear Ramsey numbers"*, *Journal of Graph Theory* **18**(4) (1994), 343–347):

> *Every $n$-vertex simple graph $G$ with no two adjacent vertices of degree $\ge 3$ satisfies $R(G) \le C n$ for an absolute constant $C > 0$.*

## Main Proved Theorems (`Solution.lean` / `Challenge.lean`)

1. **Erdős Problem #800 (`Erdos800Challenge.erdos_800`):** Exact token-for-token formalization of `FormalConjectures/ErdosProblems/800.lean` proving $\exists C > 0,\ \forall n\ V\ G,\ |V| = n \to (\forall u\ v,\ G.\mathrm{Adj}\ u\ v \to \neg(3 \le \deg_G(u) \land 3 \le \deg_G(v))) \to R(G) \le C n$.
2. **Explicit Natural-Number Linear Ramsey Bound (`Erdos800Challenge.alon_1994_explicit`):** Unconditional explicit bound $\mathrm{diagonalGraphRamsey}\ G \le 524288 \cdot n$ ($524288 = 2^{19}$) for all $n \ge 0$.
3. **Complement-Pair & 2-Edge-Partition Equivalence (`Erdos800Challenge.diagonalGraphRamsey_eq_multicolourRamsey_two`, `erdos_800_multicolour_two`):** Proves $\mathrm{diagonalGraphRamsey}\ G = \mathrm{multicolourRamsey}\ G\ 2$ for all finite simple graphs $G$, establishing the linear Ramsey bound in both standard 2-colouring formalisms.

## Repository Architecture

- `Challenge.lean` (`106` lines): Self-contained stock-Mathlib challenge specification (`0` project imports, `0` `sorry`s in definitions).
- `Erdos800/Basic.lean` (`219` lines): Ramsey definitions (`IsEdgeColouring`, `graphRamsey`, `diagonalGraphRamsey`, `multicolourRamsey`), `n = 0` empty-graph base case, `diagonalGraphRamsey = multicolourRamsey · 2`, and non-dependent `PartialCopy` extension API.
- `Erdos800/Coloring.lean` (`691` lines): Component-free fixed-$H$ $3$-colouring induction, Golden Embedding Lemma, Sparse-Subset Corollary, potential-function minimum-internal-degree peeling, and $2$-path bridge-degree sum bound $\le 2n$.
- `Erdos800/DependentRandomChoice.lean` (`557` lines): Majority-colour high-degree pool $V^*$, discrete Cauchy–Schwarz, single DRC + Markov pruning step (`step_drc`), and multi-scale nested DRC hierarchy (`DRCHierarchy` with $Q_k = 96^k$).
- `Erdos800/Embedding.lean` (`935` lines): Three-stage embedding ($V_1 \to A_1$ top-down across degree strata $S_k$, $V_2' \to A_1$, and $V_{2,\mathrm{bridge}} \cup V_3 \to \mathrm{Fin}\ N$) and assembly of all main theorems.
- `Solution.lean` (`101` lines) & `Audit.lean` (`16` lines): Comparator-aligned solution module (`0` dependency on `Challenge.lean`) and axiom audit (`[propext, Classical.choice, Quot.sound]` only).
- `PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md` (`181` lines): Companion public mathematical exposition and specification audit.

## Acknowledgements

This research was supported by the Israel Science Foundation within the MAPATZ program (Grant No. 399/23).
