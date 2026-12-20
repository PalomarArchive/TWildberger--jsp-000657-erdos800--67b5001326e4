module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Order.Lattice.Nat
import Erdos800

/-!
# Proof of Erdős Problem #800 (`JSP-000657`) — Palomar Solution Module

Authors: Tyler Wildberger (ORCID: 0009-0004-8896-0539) and Anugya Sood (Department of Philosophy,
The Hebrew University of Jerusalem, ORCID: 0009-0007-0497-5998)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

The public definitions and theorem statements below match `Challenge.lean` (`0` dependency on
`Challenge`, as required by `lake comparator`); the private `rfl` lemmas verify intra-repository
definitional equality between these `Erdos800Challenge` definitions and `Erdos800/Basic.lean`'s
`Erdos800` definitions, and all four theorems are discharged unconditionally (`0` `sorry`s,
`0` custom axioms, `0` `native_decide`) via `Erdos800`.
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

private lemma isEdgeColouring_eq : @IsEdgeColouring = @Erdos800.IsEdgeColouring :=
  rfl

private lemma graphRamsey_eq : @graphRamsey = @Erdos800.graphRamsey :=
  rfl

private lemma diagonalGraphRamsey_eq : @diagonalGraphRamsey = @Erdos800.diagonalGraphRamsey :=
  rfl

private lemma multicolourRamsey_eq : @multicolourRamsey = @Erdos800.multicolourRamsey :=
  rfl

/-- **Erdős Problem #800 (adapted from `FormalConjectures/ErdosProblems/800.lean` @ `eba4bb653e77d345ced35adab1a25d20ca460701`, Burr–Erdős 1975 / Alon 1994):**
There exists an absolute constant `C > 0` such that every `n`-vertex simple graph `G` with no two
adjacent vertices of degree `≥ 3` satisfies `R(G) ≤ C * n`. -/
theorem erdos_800 :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      (diagonalGraphRamsey G : ℝ) ≤ C * n :=
  Erdos800.erdos_800

/-- **Quantitative Explicit-Constant Linear Ramsey Bound (`R(G) ≤ 524288 * n`):**
For every `n`-vertex simple graph `G` with no two adjacent vertices of degree `≥ 3`,
`diagonalGraphRamsey G ≤ 524288 * n`, where `524288 = 2 ^ 19` is the explicit constant derived by
this formalization's quantitative implementation of Alon's 1994 method (Alon's Theorem 1.1 proves
existence of `c(Δ)` without stating `524288`). -/
theorem alon_1994_explicit :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      diagonalGraphRamsey G ≤ 524288 * n :=
  Erdos800.alon_1994_explicit

/-- **Equivalence of Complement-Pair and 2-Edge-Partition Diagonal Ramsey Numbers:**
For every finite simple graph `G`, `diagonalGraphRamsey G = multicolourRamsey G 2`. -/
theorem diagonalGraphRamsey_eq_multicolourRamsey_two :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      diagonalGraphRamsey G = multicolourRamsey G 2 :=
  Erdos800.diagonalGraphRamsey_eq_multicolourRamsey_two

/-- **Erdős Problem #800 (`multicolourRamsey G 2` Edge-Partition Formulation):**
There exists an absolute constant `C > 0` such that every `n`-vertex simple graph `G` with no two
adjacent vertices of degree `≥ 3` satisfies `multicolourRamsey G 2 ≤ C * n`. -/
theorem erdos_800_multicolour_two :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      (multicolourRamsey G 2 : ℝ) ≤ C * n :=
  Erdos800.erdos_800_multicolour_two

end Erdos800Challenge
