module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Order.Lattice.Nat

/-!
# Erdős Problem #800 (`JSP-000657`) — Challenge Specification

Unconditional challenge statements for [Erdős Problem #800](https://www.erdosproblems.com/800)
(`JSP-000657`, *Linear Ramsey numbers of graphs with no two adjacent vertices of degree ≥ 3*,
conjectured by Burr and Erdős 1975 and proved by Noga Alon 1994):

> *If $G$ is a graph on $n$ vertices which has no two adjacent vertices of degree $\ge 3$, then*
> $$R(G) \ll n,$$
> *where the implied constant is absolute.*

Resolved completely in the affirmative by **Noga Alon (1994)**, *"Subdivided graphs have linear
Ramsey numbers"*, *Journal of Graph Theory* **18**(4), 343–347.

### Specification Fidelity & Non-Vacuity Notes
- **Exact `FormalConjectures` Fidelity (`ErdosProblems/800.lean` & `SimpleGraph/Ramsey.lean`):**
  `IsEdgeColouring`, `graphRamsey`, `diagonalGraphRamsey`, and `multicolourRamsey` reproduce
  `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.EdgeColouring` and
  `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey` verbatim against stock Mathlib's
  `SimpleGraph.Copy` (`SimpleGraph.IsContained`, `G ⊑ H`), and `erdos_800` matches
  `FormalConjectures/ErdosProblems/800.lean` token-for-token.
- **Boundary & Well-Definedness Audit (`n = 0` and `sInf` on `ℕ`):**
  For any finite graph `G` on `n` vertices, the set of `N : ℕ` for which every 2-colouring of `K_N`
  contains a monochromatic copy of `G` is nonempty (e.g. `N = 524288 * n`, and `N = 0` when `n = 0`
  since `IsEmpty V` implies `G ⊑ C` on `Fin 0`), so `sInf` never evaluates to the empty-set junk
  value `0` on a vacuous predicate.

This challenge specification imports stock Mathlib exclusively (`0` project imports, `0` `sorry`s
in definitions).
-/

@[expose] public section

open scoped SimpleGraph

namespace Erdos800Challenge

/-- `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` is a partition of the edges of `H`:
the colour classes cover `H` (`H = ⨆ i, c i`) and are pairwise disjoint. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- The two-colour Ramsey number `graphRamsey G H` is the minimum `n : ℕ` such that every
2-colouring `(C, Cᶜ)` of the complete graph on `Fin n` contains a copy of `G` in `C` or a copy of
`H` in `Cᶜ`. -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The diagonal two-colour graph Ramsey number `R(G) = R(G, G)`. -/
noncomputable def diagonalGraphRamsey {α : Type*} [Fintype α] (G : SimpleGraph α) : ℕ :=
  graphRamsey G G

/-- The `k`-colour Ramsey number of a graph `G`: the least `N : ℕ` such that every `k`-edge-colouring
`c : Fin k → SimpleGraph (Fin N)` of `(⊤ : SimpleGraph (Fin N))` contains a monochromatic copy
`G ⊑ c i`. -/
noncomputable def multicolourRamsey {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin k → SimpleGraph (Fin N),
    IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c → ∃ i, G ⊑ c i}

/-- **Erdős Problem #800 (`FormalConjectures/ErdosProblems/800.lean`, Burr–Erdős 1975 / Alon 1994):**
There exists an absolute constant `C > 0` such that every `n`-vertex simple graph `G` with no two
adjacent vertices of degree `≥ 3` satisfies `R(G) ≤ C * n`. -/
theorem erdos_800 :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      (diagonalGraphRamsey G : ℝ) ≤ C * n := by
  sorry

/-- **Alon (1994) Explicit-Constant Linear Ramsey Bound (`R(G) ≤ 524288 * n`):**
For every `n`-vertex simple graph `G` with no two adjacent vertices of degree `≥ 3`,
`diagonalGraphRamsey G ≤ 524288 * n` (`524288 = 2 ^ 19`). -/
theorem alon_1994_explicit :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      diagonalGraphRamsey G ≤ 524288 * n := by
  sorry

/-- **Equivalence of Complement-Pair and 2-Edge-Partition Diagonal Ramsey Numbers:**
For every finite simple graph `G`, `diagonalGraphRamsey G = multicolourRamsey G 2`. -/
theorem diagonalGraphRamsey_eq_multicolourRamsey_two :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      diagonalGraphRamsey G = multicolourRamsey G 2 := by
  sorry

/-- **Erdős Problem #800 (`multicolourRamsey G 2` Edge-Partition Formulation):**
There exists an absolute constant `C > 0` such that every `n`-vertex simple graph `G` with no two
adjacent vertices of degree `≥ 3` satisfies `multicolourRamsey G 2 ≤ C * n`. -/
theorem erdos_800_multicolour_two :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      (multicolourRamsey G 2 : ℝ) ≤ C * n := by
  sorry

end Erdos800Challenge
