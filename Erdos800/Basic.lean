module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Basic Ramsey Definitions, Equivalence Lemmas, and Partial Graph Copies

Core definitions (`IsEdgeColouring`, `graphRamsey`, `diagonalGraphRamsey`, `multicolourRamsey`)
adapted standalone over stock Mathlib from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/EdgeColouring.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean` (commit
`eba4bb653e77d345ced35adab1a25d20ca460701`), equivalence of `diagonalGraphRamsey G` and
`multicolourRamsey G 2`, the `n = 0` empty-graph base case, and a non-dependent `PartialCopy`
extension API used throughout the 3-stage embedding proof.
-/

@[expose] public section

open scoped SimpleGraph

namespace Erdos800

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

/-- Upper-bound criterion for `diagonalGraphRamsey G`. -/
lemma diagonalGraphRamsey_le_of_forall {V : Type*} [Fintype V]
    (G : SimpleGraph V) (N : ℕ)
    (hN : ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ G.IsContained Cᶜ) :
    diagonalGraphRamsey G ≤ N :=
  Nat.sInf_le hN

/-- When `V` has `0` vertices, `diagonalGraphRamsey G = 0`. -/
lemma diagonalGraphRamsey_eq_zero_of_card_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h0 : Fintype.card V = 0) :
    diagonalGraphRamsey G = 0 := by
  have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
  apply Nat.eq_zero_of_le_zero
  apply diagonalGraphRamsey_le_of_forall G 0
  intro C
  exact Or.inl SimpleGraph.IsContained.of_isEmpty

private lemma iSup_fin_two {W : Type*} (c : Fin 2 → SimpleGraph W) :
    (⨆ i : Fin 2, c i) = c 0 ⊔ c 1 := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le (le_iSup c 0) (le_iSup c 1)

/-- For every finite simple graph `G`, the complement-pair Ramsey number `diagonalGraphRamsey G`
coincides with the 2-edge-partition Ramsey number `multicolourRamsey G 2`. -/
theorem diagonalGraphRamsey_eq_multicolourRamsey_two
    (V : Type*) [Fintype V] (G : SimpleGraph V) :
    diagonalGraphRamsey G = multicolourRamsey G 2 := by
  unfold diagonalGraphRamsey graphRamsey multicolourRamsey
  congr 1
  ext N
  constructor
  · intro hN c hc
    rcases hN (c 0) with h0 | h0c
    · exact ⟨0, h0⟩
    · refine ⟨1, h0c.mono_right ?_⟩
      intro u v huv
      rw [SimpleGraph.compl_adj] at huv
      have htop : (⊤ : SimpleGraph (Fin N)).Adj u v := huv.1
      rw [hc.1, iSup_fin_two, SimpleGraph.sup_adj] at htop
      exact htop.resolve_left huv.2
  · intro hN C
    let c : Fin 2 → SimpleGraph (Fin N) := fun i => if i = 0 then C else Cᶜ
    have hc : IsEdgeColouring (⊤ : SimpleGraph (Fin N)) c := by
      refine ⟨?_, ?_⟩
      · rw [iSup_fin_two]
        change (⊤ : SimpleGraph (Fin N)) = C ⊔ Cᶜ
        exact sup_compl_eq_top.symm
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact disjoint_compl_right
        · exact disjoint_compl_left
        · exact (hij rfl).elim
    obtain ⟨i, hi⟩ := hN c hc
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi

/-!
### Non-Dependent Partial Copies (`PartialCopy`)
-/

/-- A partial copy of `G` in `Γ` defined on `dom : Finset V`, represented by a total map
`toFun : V → W` that is injective and adjacency-preserving on `dom`. -/
structure PartialCopy {V W : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Γ : SimpleGraph W) (dom : Finset V) where
  toFun : V → W
  injOn : Set.InjOn toFun (dom : Set V)
  adj_preserve : ∀ ⦃u v : V⦄, u ∈ dom → v ∈ dom → G.Adj u v → Γ.Adj (toFun u) (toFun v)

namespace PartialCopy

variable {V W : Type*} [DecidableEq V] {G : SimpleGraph V} {Γ : SimpleGraph W}

/-- The empty partial copy on `∅ : Finset V` given any default target vertex `w₀ : W`. -/
def empty (G : SimpleGraph V) (Γ : SimpleGraph W) (w₀ : W) : PartialCopy G Γ ∅ where
  toFun _ := w₀
  injOn := by simp [Set.InjOn]
  adj_preserve := by simp

/-- Restrict a partial copy to a smaller domain `dom' ⊆ dom`. -/
def mono {dom dom' : Finset V} (hsub : dom' ⊆ dom) (p : PartialCopy G Γ dom) :
    PartialCopy G Γ dom' where
  toFun := p.toFun
  injOn := p.injOn.mono (Finset.coe_subset.mpr hsub)
  adj_preserve _ _ hu hv := p.adj_preserve (hsub hu) (hsub hv)

/-- Reindex the domain along a `Finset` equality `dom = dom'` while keeping `toFun` definitionally
unchanged. -/
def castDom {dom dom' : Finset V} (heq : dom = dom') (p : PartialCopy G Γ dom) :
    PartialCopy G Γ dom' where
  toFun := p.toFun
  injOn := heq ▸ p.injOn
  adj_preserve := heq ▸ p.adj_preserve

@[simp]
lemma castDom_toFun {dom dom' : Finset V} (heq : dom = dom') (p : PartialCopy G Γ dom) :
    (p.castDom heq).toFun = p.toFun :=
  rfl

/-- Extend `p : PartialCopy G Γ dom` by mapping a fresh vertex `u ∉ dom` to `y : W`, provided `y`
is distinct from `p.toFun v` for all `v ∈ dom` and adjacent in `Γ` to `p.toFun v` for every
`v ∈ dom` with `G.Adj u v`. -/
def insertVertex [DecidableEq W] {dom : Finset V} (p : PartialCopy G Γ dom)
    {u : V} (hu : u ∉ dom) (y : W)
    (hfresh : ∀ v ∈ dom, y ≠ p.toFun v)
    (hadj : ∀ v ∈ dom, G.Adj u v → Γ.Adj y (p.toFun v)) :
    PartialCopy G Γ (insert u dom) where
  toFun := Function.update p.toFun u y
  injOn := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exfalso
      rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hb hu)] at hab
      exact hfresh b hb hab
    · exfalso
      rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu), Function.update_self] at hab
      exact hfresh a ha hab.symm
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu),
          Function.update_of_ne (ne_of_mem_of_not_mem hb hu)] at hab
      exact p.injOn ha hb hab
  adj_preserve := by
    intro a b ha hb hedge
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (G.ne_of_adj hedge rfl).elim
    · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hb hu)]
      exact hadj b hb hedge
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu), Function.update_self]
      exact (hadj a ha hedge.symm).symm
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu),
          Function.update_of_ne (ne_of_mem_of_not_mem hb hu)]
      exact p.adj_preserve ha hb hedge

@[simp]
lemma insertVertex_apply_self [DecidableEq W] {dom : Finset V} (p : PartialCopy G Γ dom)
    {u : V} (hu : u ∉ dom) (y : W)
    (hfresh : ∀ v ∈ dom, y ≠ p.toFun v)
    (hadj : ∀ v ∈ dom, G.Adj u v → Γ.Adj y (p.toFun v)) :
    (p.insertVertex hu y hfresh hadj).toFun u = y := by
  simp [insertVertex]

lemma insertVertex_apply_of_mem [DecidableEq W] {dom : Finset V} (p : PartialCopy G Γ dom)
    {u : V} (hu : u ∉ dom) (y : W)
    (hfresh : ∀ v ∈ dom, y ≠ p.toFun v)
    (hadj : ∀ v ∈ dom, G.Adj u v → Γ.Adj y (p.toFun v))
    {v : V} (hv : v ∈ dom) :
    (p.insertVertex hu y hfresh hadj).toFun v = p.toFun v := by
  simp [insertVertex, Function.update_of_ne (ne_of_mem_of_not_mem hv hu)]

/-- Convert a full-domain `PartialCopy G Γ Finset.univ` into `G.IsContained Γ`. -/
lemma toIsContained [Fintype V] (p : PartialCopy G Γ Finset.univ) : G.IsContained Γ := by
  refine ⟨SimpleGraph.Hom.toCopy ⟨p.toFun, ?_⟩ ?_⟩
  · intro u v huv
    exact p.adj_preserve (Finset.mem_univ u) (Finset.mem_univ v) huv
  · intro u v huv
    exact p.injOn (Finset.mem_coe.mpr (Finset.mem_univ u))
      (Finset.mem_coe.mpr (Finset.mem_univ v)) huv

end PartialCopy

end Erdos800
