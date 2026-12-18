module

public import Erdos800.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod

/-!
# Fixed-`H` 3-Colouring, Golden Embedding, Density Peeling, and Bridge-Degree Bounds

This module establishes four purely deterministic graph-theoretic ingredients for Erdős Problem #800:
1. **Component-Free Fixed-`H` 3-Colouring (`exists_three_coloring_erdos800`):** Every simple graph `G`
   with no two adjacent vertices of degree `≥ 3` admits a proper 3-colouring `c : V → Fin 3` such
   that every vertex of colour `1` or `2` (`c v ≠ 0`) has total degree `G.degree v ≤ 2` in `G`.
2. **Golden Embedding Lemma (`isContained_of_bounded_compl_deg`):** If `W ⊆ Fin N` has size
   `≥ 2 * k + n` and every `x ∈ W` has at most `k` non-neighbours inside `W` in `Γ`, then `G ⊑ Γ`.
3. **Sparse-Subset Corollary & Potential-Function Peeling (`twelve_mul_internalDegSum_gt_sq`,
   `exists_subset_min_internalDeg`):** If `¬ G.IsContained Γᶜ` and `W.card ≥ 6 * n` (`n ≥ 1`), then
   `12 * internalDegSum Γ W > W.card ^ 2`, and peeling low-internal-degree vertices produces
   `A₁ ⊆ W` with `12 * A₁.card > W.card` and `∀ x ∈ A₁, 24 * internalDeg Γ A₁ x > W.card`.
4. **Bridge-Graph Degree Sum (`sum_bridgeDeg_le_two_mul_card`):** On colour class `V₁ = {c = 0}`,
   the auxiliary 2-path bridge relation `bridgeAdj G c` has degree sum `≤ 2 * Fintype.card V`.
-/

@[expose] public section

open scoped SimpleGraph BigOperators

namespace Erdos800

/-!
### 1. Component-Free Fixed-`H` 3-Colouring
-/

private lemma exists_three_coloring_on_subset {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (S H : Finset V),
      (S \ H).card = m →
      H ⊆ S →
      (∀ u ∈ H, ∀ v ∈ H, ¬ G.Adj u v) →
      (∀ w ∈ S \ H, ((G.neighborFinset w) ∩ S).card ≤ 2) →
      ∃ c : V → Fin 3,
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) ∧
        (∀ u ∈ H, c u = 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S H hm hHS hind hdeg
    rcases (S \ H).eq_empty_or_nonempty with hempty | hne
    · refine ⟨fun _ => 0, ?_, fun _ _ => rfl⟩
      intro u hu v hv huv
      have hSH : S ⊆ H := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact (hind u (hSH hu) v (hSH hv) huv).elim
    · by_cases hleaf : ∃ w ∈ S \ H, ((G.neighborFinset w) ∩ (S \ H)).card ≤ 1
      · obtain ⟨w, hwSH, hw1⟩ := hleaf
        have hwS : w ∈ S := (Finset.mem_sdiff.mp hwSH).1
        have hwH : w ∉ H := (Finset.mem_sdiff.mp hwSH).2
        let S' : Finset V := S.erase w
        have hS'diff : S' \ H = (S \ H).erase w := by
          ext x
          simp [S', Finset.mem_sdiff, Finset.mem_erase, and_assoc]
        have hm' : (S' \ H).card < m := by
          rw [hS'diff, Finset.card_erase_of_mem hwSH, hm]
          have hpos : 0 < (S \ H).card := Finset.Nonempty.card_pos hne
          omega
        have hHS' : H ⊆ S' := by
          intro u hu
          exact Finset.mem_erase.mpr ⟨fun h => hwH (h ▸ hu), hHS hu⟩
        have hdeg' : ∀ u ∈ S' \ H, ((G.neighborFinset u) ∩ S').card ≤ 2 := by
          intro u hu
          have huSH : u ∈ S \ H := by
            rw [hS'diff] at hu
            exact Finset.mem_of_mem_erase hu
          refine le_trans (Finset.card_le_card ?_) (hdeg u huSH)
          exact Finset.inter_subset_inter_left (Finset.erase_subset w S)
        obtain ⟨c, hc_prop, hc_H⟩ := ih (S' \ H).card hm' S' H rfl hHS' hind hdeg'
        let usedCols : Finset (Fin 3) := ((G.neighborFinset w) ∩ (S \ H)).image c
        have hused_le : usedCols.card ≤ 1 :=
          le_trans Finset.card_image_le hw1
        let availCols : Finset (Fin 3) := ({1, 2} : Finset (Fin 3)) \ usedCols
        have havail_pos : 0 < availCols.card := by
          dsimp [availCols]
          have h12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
          have hsub := Finset.card_sdiff_add_card_inter ({1, 2} : Finset (Fin 3)) usedCols
          have hinter : (({1, 2} : Finset (Fin 3)) ∩ usedCols).card ≤ usedCols.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨col, hcol⟩ := Finset.card_pos.mp havail_pos
        have hcol_in : col ∈ ({1, 2} : Finset (Fin 3)) := (Finset.mem_sdiff.mp hcol).1
        have hcol_not_used : col ∉ usedCols := (Finset.mem_sdiff.mp hcol).2
        have hcol_ne_zero : col ≠ 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcol_in
          rcases hcol_in with rfl | rfl <;> decide
        refine ⟨Function.update c w col, ?_, ?_⟩
        · intro u hu v hv huv
          by_cases huw : u = w
          · subst huw
            have hvw : v ≠ u := fun h => G.ne_of_adj huv h.symm
            rw [Function.update_self, Function.update_of_ne hvw]
            by_cases hvH : v ∈ H
            · rw [hc_H v hvH]
              exact hcol_ne_zero
            · intro hceq
              apply hcol_not_used
              refine Finset.mem_image.mpr ⟨v, ?_, hceq.symm⟩
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr huv,
                Finset.mem_sdiff.mpr ⟨hv, hvH⟩⟩
          · by_cases hvw : v = w
            · subst hvw
              rw [Function.update_of_ne huw, Function.update_self]
              by_cases huH : u ∈ H
              · rw [hc_H u huH]
                exact hcol_ne_zero.symm
              · intro hceq
                apply hcol_not_used
                refine Finset.mem_image.mpr ⟨u, ?_, hceq⟩
                exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u).mpr huv.symm,
                  Finset.mem_sdiff.mpr ⟨hu, huH⟩⟩
            · rw [Function.update_of_ne huw, Function.update_of_ne hvw]
              exact hc_prop u (Finset.mem_erase.mpr ⟨huw, hu⟩)
                v (Finset.mem_erase.mpr ⟨hvw, hv⟩) huv
        · intro u hu
          have huw : u ≠ w := fun h => hwH (h ▸ hu)
          rw [Function.update_of_ne huw]
          exact hc_H u hu
      · push Not at hleaf
        obtain ⟨w₀, hw₀SH⟩ := hne
        have hw₀S : w₀ ∈ S := (Finset.mem_sdiff.mp hw₀SH).1
        have hw₀H : w₀ ∉ H := (Finset.mem_sdiff.mp hw₀SH).2
        have h_ge2 : 2 ≤ ((G.neighborFinset w₀) ∩ (S \ H)).card := hleaf w₀ hw₀SH
        have h_le2 : ((G.neighborFinset w₀) ∩ S).card ≤ 2 := hdeg w₀ hw₀SH
        have h_sub : (G.neighborFinset w₀) ∩ (S \ H) ⊆ (G.neighborFinset w₀) ∩ S :=
          Finset.inter_subset_inter_left Finset.sdiff_subset
        have h_eq : (G.neighborFinset w₀) ∩ (S \ H) = (G.neighborFinset w₀) ∩ S :=
          Finset.eq_of_subset_of_card_le h_sub (le_trans h_le2 h_ge2)
        have h_no_H : ∀ u ∈ H, ¬ G.Adj w₀ u := by
          intro u hu hadj
          have hmemS : u ∈ (G.neighborFinset w₀) ∩ S :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w₀ u).mpr hadj, hHS hu⟩
          rw [← h_eq] at hmemS
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hmemS).2).2 hu
        let H' : Finset V := insert w₀ H
        have hH'diff : S \ H' = (S \ H).erase w₀ := by
          ext x
          simp [H', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, and_left_comm]
        have hm' : (S \ H').card < m := by
          rw [hH'diff, Finset.card_erase_of_mem hw₀SH, hm]
          have hpos : 0 < (S \ H).card := Finset.Nonempty.card_pos ⟨w₀, hw₀SH⟩
          omega
        have hH'S : H' ⊆ S := Finset.insert_subset_iff.mpr ⟨hw₀S, hHS⟩
        have hind' : ∀ u ∈ H', ∀ v ∈ H', ¬ G.Adj u v := by
          intro u hu v hv
          simp only [H', Finset.mem_insert] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · exact fun h => G.ne_of_adj h rfl
          · exact h_no_H v hv
          · exact fun h => h_no_H u hu h.symm
          · exact hind u hu v hv
        have hdeg' : ∀ w ∈ S \ H', ((G.neighborFinset w) ∩ S).card ≤ 2 := by
          intro w hw
          apply hdeg w
          rw [hH'diff] at hw
          exact Finset.mem_of_mem_erase hw
        obtain ⟨c, hc_prop, hc_H'⟩ := ih (S \ H').card hm' S H' rfl hH'S hind' hdeg'
        exact ⟨c, hc_prop, fun u hu => hc_H' u (Finset.mem_insert_of_mem hu)⟩

/-- **Component-Free 3-Colouring Lemma for Erdős #800 Graphs:**
Every finite simple graph `G` with no two adjacent vertices of degree `≥ 3` admits a proper
3-colouring `c : V → Fin 3` such that every vertex `w` with `c w ≠ 0` satisfies `G.degree w ≤ 2`. -/
theorem exists_three_coloring_erdos800 {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno3 : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) :
    ∃ c : V → Fin 3,
      (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
      (∀ w : V, c w ≠ 0 → G.degree w ≤ 2) := by
  let H₀ : Finset V := Finset.univ.filter (fun v => 3 ≤ G.degree v)
  have hind : ∀ u ∈ H₀, ∀ v ∈ H₀, ¬ G.Adj u v := by
    intro u hu v hv hadj
    exact hno3 u v hadj ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
  have hdeg : ∀ w ∈ Finset.univ \ H₀, ((G.neighborFinset w) ∩ Finset.univ).card ≤ 2 := by
    intro w hw
    have hwnot : w ∉ H₀ := (Finset.mem_sdiff.mp hw).2
    simp only [H₀, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hwnot
    rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨c, hc_prop, hc_H₀⟩ :=
    exists_three_coloring_on_subset G (Finset.univ \ H₀).card Finset.univ H₀ rfl
      (Finset.subset_univ H₀) hind hdeg
  refine ⟨c, ?_, ?_⟩
  · intro u v huv
    exact hc_prop u (Finset.mem_univ u) v (Finset.mem_univ v) huv
  · intro w hcw
    by_contra hgt
    push Not at hgt
    have hwH₀ : w ∈ H₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
    exact hcw (hc_H₀ w hwH₀)

/-!
### 2. Greedy Independent-Class Extension & Golden Embedding Lemma
-/

/-- Extend a `PartialCopy G Γ dom` mapping `dom` into `W` across an independent set `I` disjoint
from `dom`, provided each `u ∈ I` has at most `2` neighbours in `dom` and every `x ∈ W` has at most
`k` non-neighbours inside `W` in `Γ` (where `2 * k + (dom ∪ I).card ≤ W.card`). -/
lemma extend_independent_into_pool {V Wα : Type*} [DecidableEq V] [Fintype V] [DecidableEq Wα]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Γ : SimpleGraph Wα) [DecidableRel Γ.Adj]
    (W : Finset Wα) (k : ℕ)
    (hcompl : ∀ x ∈ W, (W.filter (fun y => Γᶜ.Adj x y)).card ≤ k)
    {dom I : Finset V}
    (hdisj : Disjoint dom I)
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hdeg2 : ∀ u ∈ I, ((G.neighborFinset u) ∩ dom).card ≤ 2)
    (hcap : 2 * k + (dom ∪ I).card ≤ W.card)
    (p : PartialCopy G Γ dom)
    (hpW : ∀ v ∈ dom, p.toFun v ∈ W) :
    ∃ p' : PartialCopy G Γ (dom ∪ I),
      (∀ v ∈ dom ∪ I, p'.toFun v ∈ W) ∧
      (∀ v ∈ dom, p'.toFun v = p.toFun v) := by
  have hstep :
      ∀ (J : Finset V), J ⊆ I →
        ∃ p' : PartialCopy G Γ (dom ∪ J),
          (∀ v ∈ dom ∪ J, p'.toFun v ∈ W) ∧
          (∀ v ∈ dom, p'.toFun v = p.toFun v) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨p.castDom (by simp), ?_, fun _ _ => rfl⟩
      intro v hv
      simp only [Finset.union_empty] at hv
      exact hpW v hv
    | @insert u J huJ ih =>
      intro hJI
      have huI : u ∈ I := hJI (Finset.mem_insert_self u J)
      have hJsub : J ⊆ I := le_trans (Finset.subset_insert u J) hJI
      obtain ⟨pJ, hpJW, hpJdom⟩ := ih hJsub
      have hudom : u ∉ dom := Finset.disjoint_right.mp hdisj huI
      have hudomJ : u ∉ dom ∪ J := by
        simp [Finset.mem_union, hudom, huJ]
      let nbrs : Finset V := (G.neighborFinset u) ∩ dom
      have hnbrs_eq : (G.neighborFinset u) ∩ (dom ∪ J) = nbrs := by
        ext v
        simp only [nbrs, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨huv, hvdom | hvJ⟩
          · exact ⟨huv, hvdom⟩
          · have hadj : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp huv
            exact (hind u huI v (hJsub hvJ) hadj).elim
        · rintro ⟨huv, hvdom⟩
          exact ⟨huv, Or.inl hvdom⟩
      have hnbrs_le2 : nbrs.card ≤ 2 := hdeg2 u huI
      let used : Finset Wα := (dom ∪ J).image pJ.toFun
      let badOf : V → Finset Wα := fun v => W.filter (fun y => Γᶜ.Adj (pJ.toFun v) y)
      let forbidden : Finset Wα := used ∪ nbrs.biUnion badOf
      have hused_card : used.card ≤ (dom ∪ J).card := Finset.card_image_le
      have hbad_card : (nbrs.biUnion badOf).card ≤ 2 * k := by
        have h1 : (nbrs.biUnion badOf).card ≤ ∑ v ∈ nbrs, (badOf v).card := Finset.card_biUnion_le
        have h2 : ∑ v ∈ nbrs, (badOf v).card ≤ nbrs.card * k := by
          calc ∑ v ∈ nbrs, (badOf v).card
              ≤ ∑ _v ∈ nbrs, k := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvdomJ : v ∈ dom ∪ J := Finset.mem_union_left J (Finset.mem_inter.mp hv).2
                exact hcompl (pJ.toFun v) (hpJW v hvdomJ)
            _ = nbrs.card * k := by simp
        have h3 : nbrs.card * k ≤ 2 * k := Nat.mul_le_mul_right k hnbrs_le2
        exact le_trans h1 (le_trans h2 h3)
      have hdomJ_lt : (dom ∪ J).card < (dom ∪ I).card := by
        apply Finset.card_lt_card
        refine ⟨Finset.union_subset_union_right hJsub, ?_⟩
        intro hrev
        exact hudomJ (hrev (Finset.mem_union_right dom huI))
      have hforb_lt : forbidden.card < W.card := by
        have h1 : forbidden.card ≤ used.card + (nbrs.biUnion badOf).card := Finset.card_union_le _ _
        omega
      have havail_pos : 0 < (W \ forbidden).card := by
        have hsub := Finset.card_sdiff_add_card_inter W forbidden
        have hinter : (W ∩ forbidden).card ≤ forbidden.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp havail_pos
      have hyW : y ∈ W := (Finset.mem_sdiff.mp hy).1
      have hy_not_forb : y ∉ forbidden := (Finset.mem_sdiff.mp hy).2
      have hy_not_used : y ∉ used := fun h => hy_not_forb (Finset.mem_union_left _ h)
      have hy_not_bad : y ∉ nbrs.biUnion badOf := fun h => hy_not_forb (Finset.mem_union_right _ h)
      have hfresh : ∀ v ∈ dom ∪ J, y ≠ pJ.toFun v := by
        intro v hv heq
        apply hy_not_used
        exact Finset.mem_image.mpr ⟨v, hv, heq.symm⟩
      have hadj : ∀ v ∈ dom ∪ J, G.Adj u v → Γ.Adj y (pJ.toFun v) := by
        intro v hv huv
        have hvnbr : v ∈ nbrs := by
          rw [← hnbrs_eq]
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr huv, hv⟩
        have hnot_badv : y ∉ badOf v := fun h =>
          hy_not_bad (Finset.mem_biUnion.mpr ⟨v, hvnbr, h⟩)
        simp only [badOf, Finset.mem_filter, hyW, true_and, SimpleGraph.compl_adj] at hnot_badv
        push Not at hnot_badv
        exact (hnot_badv (hfresh v hv).symm).symm
      let pIns := pJ.insertVertex hudomJ y hfresh hadj
      have hdom_eq : insert u (dom ∪ J) = dom ∪ insert u J := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_union]
        tauto
      refine ⟨pIns.castDom hdom_eq, ?_, ?_⟩
      · intro v hv
        rw [← hdom_eq] at hv
        simp only [PartialCopy.castDom_toFun]
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp [pIns, hyW]
        · rw [PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hv']
          exact hpJW v hv'
      · intro v hv
        simp only [PartialCopy.castDom_toFun]
        have hv' : v ∈ dom ∪ J := Finset.mem_union_left J hv
        rw [PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hv']
        exact hpJdom v hv
  exact hstep I (Finset.Subset.refl I)

/-- **Golden Embedding Lemma:**
Let `G` be an `n`-vertex simple graph with no two adjacent vertices of degree `≥ 3`. If a subset
`W ⊆ Wα` of vertices in `Γ : SimpleGraph Wα` satisfies `2 * k + n ≤ W.card` and every `x ∈ W` has
at most `k` `Γᶜ`-neighbours in `W`, then `G.IsContained Γ`. -/
theorem isContained_of_bounded_compl_deg {V Wα : Type*} [DecidableEq V] [Fintype V] [DecidableEq Wα]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno3 : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v))
    (Γ : SimpleGraph Wα) [DecidableRel Γ.Adj]
    (W : Finset Wα) (k : ℕ)
    (hWcard : 2 * k + Fintype.card V ≤ W.card)
    (hcompl : ∀ x ∈ W, (W.filter (fun y => Γᶜ.Adj x y)).card ≤ k) :
    G.IsContained Γ := by
  by_cases hn0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    exact SimpleGraph.IsContained.of_isEmpty
  · have hWpos : 0 < W.card := by omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hWpos
    obtain ⟨c, hc_prop, hc_deg2⟩ := exists_three_coloring_erdos800 G hno3
    let V₁ : Finset V := Finset.univ.filter (fun v => c v = 0)
    let V₂ : Finset V := Finset.univ.filter (fun v => c v = 1)
    let V₃ : Finset V := Finset.univ.filter (fun v => c v = 2)
    have hindc : ∀ col : Fin 3,
        ∀ u ∈ Finset.univ.filter (fun v => c v = col),
        ∀ v ∈ Finset.univ.filter (fun v => c v = col), ¬ G.Adj u v := by
      intro col u hu v hv hadj
      have hcu : c u = col := (Finset.mem_filter.mp hu).2
      have hcv : c v = col := (Finset.mem_filter.mp hv).2
      exact hc_prop hadj (hcu.trans hcv.symm)
    -- Stage A: embed V₁ from ∅
    have hcap₁ : 2 * k + (∅ ∪ V₁).card ≤ W.card := by
      have : (∅ ∪ V₁).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    obtain ⟨p₁, hp₁W, _⟩ := extend_independent_into_pool G Γ W k hcompl
      (Finset.disjoint_empty_left V₁) (hindc 0)
      (fun u _ => by simp) hcap₁ (PartialCopy.empty G Γ w₀) (by simp)
    let p₁' : PartialCopy G Γ V₁ := p₁.castDom (Finset.empty_union V₁)
    have hp₁'W : ∀ v ∈ V₁, p₁'.toFun v ∈ W := fun v hv =>
      hp₁W v (Finset.mem_union_right ∅ hv)
    -- Stage B: embed V₂ on top of V₁
    have hdisj₁₂ : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 : c v = 0 := (Finset.mem_filter.mp hv1).2
      have h2 : c v = 1 := (Finset.mem_filter.mp hv2).2
      have : (0 : Fin 3) = 1 := h1.symm.trans h2
      revert this; decide
    have hdeg₂ : ∀ u ∈ V₂, ((G.neighborFinset u) ∩ V₁).card ≤ 2 := by
      intro u hu
      have hcu : c u ≠ 0 := by
        rw [(Finset.mem_filter.mp hu).2]
        decide
      calc ((G.neighborFinset u) ∩ V₁).card
          ≤ (G.neighborFinset u).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree u := SimpleGraph.card_neighborFinset_eq_degree G u
        _ ≤ 2 := hc_deg2 u hcu
    have hcap₂ : 2 * k + (V₁ ∪ V₂).card ≤ W.card := by
      have : (V₁ ∪ V₂).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    obtain ⟨p₂, hp₂W, _⟩ := extend_independent_into_pool G Γ W k hcompl
      hdisj₁₂ (hindc 1) hdeg₂ hcap₂ p₁' hp₁'W
    -- Stage C: embed V₃ on top of V₁ ∪ V₂
    have hdisj₁₂₃ : Disjoint (V₁ ∪ V₂) V₃ := by
      rw [Finset.disjoint_left]
      intro v hv12 hv3
      have h3 : c v = 2 := (Finset.mem_filter.mp hv3).2
      rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · have h1 : c v = 0 := (Finset.mem_filter.mp hv1).2
        have : (0 : Fin 3) = 2 := h1.symm.trans h3
        revert this; decide
      · have h2 : c v = 1 := (Finset.mem_filter.mp hv2).2
        have : (1 : Fin 3) = 2 := h2.symm.trans h3
        revert this; decide
    have hdeg₃ : ∀ u ∈ V₃, ((G.neighborFinset u) ∩ (V₁ ∪ V₂)).card ≤ 2 := by
      intro u hu
      have hcu : c u ≠ 0 := by
        rw [(Finset.mem_filter.mp hu).2]
        decide
      calc ((G.neighborFinset u) ∩ (V₁ ∪ V₂)).card
          ≤ (G.neighborFinset u).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree u := SimpleGraph.card_neighborFinset_eq_degree G u
        _ ≤ 2 := hc_deg2 u hcu
    have huniv : (V₁ ∪ V₂) ∪ V₃ = Finset.univ := by
      ext v
      simp only [V₁, V₂, V₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have hval : (c v).val < 3 := (c v).isLt
      have h0 : c v = 0 ↔ (c v).val = 0 := Fin.ext_iff
      have h1 : c v = 1 ↔ (c v).val = 1 := Fin.ext_iff
      have h2 : c v = 2 ↔ (c v).val = 2 := Fin.ext_iff
      rw [h0, h1, h2]
      omega
    have hcap₃ : 2 * k + ((V₁ ∪ V₂) ∪ V₃).card ≤ W.card := by
      rw [huniv, Finset.card_univ]
      exact hWcard
    obtain ⟨p₃, _, _⟩ := extend_independent_into_pool G Γ W k hcompl
      hdisj₁₂₃ (hindc 2) hdeg₃ hcap₃ p₂ hp₂W
    exact (p₃.castDom huniv).toIsContained

/-!
### 3. Internal Degree Sum, Sparse-Subset Corollary, and Potential-Function Peeling
-/

/-- Number of `Γ`-neighbours of `x` inside `S`. -/
def internalDeg {α : Type*} [DecidableEq α] (Γ : SimpleGraph α) [DecidableRel Γ.Adj]
    (S : Finset α) (x : α) : ℕ :=
  (S.filter (fun y => Γ.Adj x y)).card

/-- Sum of `Γ`-internal degrees over `x ∈ S` (`= 2 * |E(Γ[S])|`). -/
def internalDegSum {α : Type*} [DecidableEq α] (Γ : SimpleGraph α) [DecidableRel Γ.Adj]
    (S : Finset α) : ℕ :=
  ∑ x ∈ S, internalDeg Γ S x

lemma internalDeg_le_card {α : Type*} [DecidableEq α] (Γ : SimpleGraph α) [DecidableRel Γ.Adj]
    (S : Finset α) (x : α) : internalDeg Γ S x ≤ S.card :=
  Finset.card_filter_le S _

lemma internalDegSum_le_sq {α : Type*} [DecidableEq α] (Γ : SimpleGraph α) [DecidableRel Γ.Adj]
    (S : Finset α) : internalDegSum Γ S ≤ S.card ^ 2 := by
  calc internalDegSum Γ S
      ≤ ∑ _x ∈ S, S.card := Finset.sum_le_sum (fun x _ => internalDeg_le_card Γ S x)
    _ = S.card * S.card := by simp
    _ = S.card ^ 2 := (sq S.card).symm

/-- Deleting `x₀ ∈ S` reduces `internalDegSum Γ S` by `2 * internalDeg Γ S x₀`. -/
lemma internalDegSum_erase {α : Type*} [DecidableEq α] (Γ : SimpleGraph α) [DecidableRel Γ.Adj]
    (S : Finset α) {x₀ : α} (hx₀ : x₀ ∈ S) :
    internalDegSum Γ S = internalDegSum Γ (S.erase x₀) + 2 * internalDeg Γ S x₀ := by
  unfold internalDegSum
  rw [← Finset.add_sum_erase S _ hx₀]
  have hpoint : ∀ x ∈ S.erase x₀,
      internalDeg Γ S x = internalDeg Γ (S.erase x₀) x + (if Γ.Adj x₀ x then 1 else 0) := by
    intro x hx
    unfold internalDeg
    by_cases hadj : Γ.Adj x₀ x
    · simp only [hadj, ↓reduceIte]
      have hsplit : S.filter (fun y => Γ.Adj x y) =
          insert x₀ ((S.erase x₀).filter (fun y => Γ.Adj x y)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hyS, hxy⟩
          by_cases hy0 : y = x₀
          · exact Or.inl hy0
          · exact Or.inr ⟨⟨hy0, hyS⟩, hxy⟩
        · rintro (rfl | ⟨⟨_, hyS⟩, hxy⟩)
          · exact ⟨hx₀, hadj.symm⟩
          · exact ⟨hyS, hxy⟩
      rw [hsplit, Finset.card_insert_of_notMem]
      simp [Finset.mem_filter, Finset.mem_erase]
    · simp only [hadj, ↓reduceIte, add_zero]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hyS, hxy⟩
        refine ⟨⟨?_, hyS⟩, hxy⟩
        rintro rfl
        exact hadj hxy.symm
      · rintro ⟨⟨_, hyS⟩, hxy⟩
        exact ⟨hyS, hxy⟩
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
  have hsum_ind : (∑ x ∈ S.erase x₀, if Γ.Adj x₀ x then 1 else 0) = internalDeg Γ S x₀ := by
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hyS⟩, hadj⟩
      exact ⟨hyS, hadj⟩
    · rintro ⟨hyS, hadj⟩
      refine ⟨⟨?_, hyS⟩, hadj⟩
      rintro rfl
      exact Γ.ne_of_adj hadj rfl
  rw [hsum_ind]
  omega

/-- **Sparse-Subset Corollary:**
If `1 ≤ Fintype.card V`, `¬ G.IsContained Γᶜ`, and `6 * Fintype.card V ≤ W.card`, then
`W.card ^ 2 < 12 * internalDegSum Γ W`. -/
theorem twelve_mul_internalDegSum_gt_sq {V Wα : Type*} [DecidableEq V] [Fintype V] [DecidableEq Wα]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno3 : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v))
    (hn1 : 1 ≤ Fintype.card V)
    (Γ : SimpleGraph Wα) [DecidableRel Γ.Adj]
    (hnot : ¬ G.IsContained Γᶜ)
    (W : Finset Wα)
    (hW6 : 6 * Fintype.card V ≤ W.card) :
    W.card ^ 2 < 12 * internalDegSum Γ W := by
  classical
  let M : ℕ := W.card
  let k : ℕ := M / 6
  have hnk : Fintype.card V ≤ k := by
    dsimp [k, M]
    omega
  let W' : Finset Wα := W.filter (fun x => internalDeg Γ W x ≤ k)
  have hW'lt : W'.card < 2 * k + Fintype.card V := by
    by_contra hge
    push Not at hge
    apply hnot
    refine isContained_of_bounded_compl_deg G hno3 Γᶜ W' k hge ?_
    intro x hx
    have hx_le : internalDeg Γ W x ≤ k := (Finset.mem_filter.mp hx).2
    refine le_trans (Finset.card_le_card ?_) hx_le
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨(Finset.mem_filter.mp hy.1).1, by simpa [compl_compl] using hy.2⟩
  let Wgood : Finset Wα := W \ W'
  have hpart : Wgood.card + W'.card = M :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W)
  have h2Wgood : M < 2 * Wgood.card := by
    dsimp [k] at hW'lt hnk
    omega
  have h6k1 : M < 6 * (k + 1) := by
    dsimp [k]
    omega
  have hsum_ge : Wgood.card * (k + 1) ≤ internalDegSum Γ W := by
    unfold internalDegSum
    calc Wgood.card * (k + 1)
        = ∑ _x ∈ Wgood, (k + 1) := by simp
      _ ≤ ∑ x ∈ Wgood, internalDeg Γ W x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxnot : x ∉ W' := (Finset.mem_sdiff.mp hx).2
          have hxW : x ∈ W := (Finset.mem_sdiff.mp hx).1
          simp only [W', Finset.mem_filter, hxW, true_and, not_le] at hxnot
          exact hxnot
      _ ≤ ∑ x ∈ W, internalDeg Γ W x :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hprod : M ^ 2 < (2 * Wgood.card) * (6 * (k + 1)) := by
    have hle : (M + 1) * (M + 1) ≤ (2 * Wgood.card) * (6 * (k + 1)) :=
      Nat.mul_le_mul h2Wgood h6k1
    nlinarith
  have h12 : (2 * Wgood.card) * (6 * (k + 1)) = 12 * (Wgood.card * (k + 1)) := by ring
  calc W.card ^ 2
      < (2 * Wgood.card) * (6 * (k + 1)) := hprod
    _ = 12 * (Wgood.card * (k + 1)) := h12
    _ ≤ 12 * internalDegSum Γ W := Nat.mul_le_mul_left 12 hsum_ge

/-- **Potential-Function Minimum-Internal-Degree Peeling:**
From any finite vertex set `U` satisfying `U.card ^ 2 < 12 * internalDegSum Γ U`, iterative
deletion of vertices with `24 * internalDeg Γ S x ≤ U.card` extracts a subset `A₁ ⊆ U` with
`U.card < 12 * A₁.card` and `∀ x ∈ A₁, U.card < 24 * internalDeg Γ A₁ x`. -/
theorem exists_subset_min_internalDeg {α : Type*} [DecidableEq α]
    (Γ : SimpleGraph α) [DecidableRel Γ.Adj]
    (U : Finset α)
    (hdense : U.card ^ 2 < 12 * internalDegSum Γ U) :
    ∃ A₁ : Finset α,
      A₁ ⊆ U ∧
      U.card < 12 * A₁.card ∧
      ∀ x ∈ A₁, U.card < 24 * internalDeg Γ A₁ x := by
  let M : ℕ := U.card
  have hrec :
      ∀ (m : ℕ) (S : Finset α),
        S.card = m →
        S ⊆ U →
        M ^ 2 < 12 * internalDegSum Γ S + M * (M - S.card) →
        ∃ A₁ : Finset α,
          A₁ ⊆ U ∧
          M < 12 * A₁.card ∧
          ∀ x ∈ A₁, M < 24 * internalDeg Γ A₁ x := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hSm hSU hpot
      by_cases hbad : ∃ x₀ ∈ S, 24 * internalDeg Γ S x₀ ≤ M
      · obtain ⟨x₀, hx₀S, hx₀deg⟩ := hbad
        let S' : Finset α := S.erase x₀
        have hScard_le : S.card ≤ M := Finset.card_le_card hSU
        have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x₀, hx₀S⟩
        have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem hx₀S
        have hm' : S'.card < m := by omega
        have hS'U : S' ⊆ U := le_trans (Finset.erase_subset x₀ S) hSU
        have herase := internalDegSum_erase Γ S hx₀S
        have hpot' : M ^ 2 < 12 * internalDegSum Γ S' + M * (M - S'.card) := by
          have hsub : M - S'.card = (M - S.card) + 1 := by omega
          rw [hsub]
          have hmul : M * ((M - S.card) + 1) = M * (M - S.card) + M := by ring
          rw [hmul]
          calc M ^ 2
              < 12 * internalDegSum Γ S + M * (M - S.card) := hpot
            _ = 12 * internalDegSum Γ S' + 24 * internalDeg Γ S x₀ + M * (M - S.card) := by
                rw [herase]; ring
            _ ≤ 12 * internalDegSum Γ S' + M + M * (M - S.card) := by omega
            _ = 12 * internalDegSum Γ S' + (M * (M - S.card) + M) := by ring
        exact ih S'.card hm' S' rfl hS'U hpot'
      · push Not at hbad
        refine ⟨S, hSU, ?_, hbad⟩
        have hScard_le : S.card ≤ M := Finset.card_le_card hSU
        have hD_le : internalDegSum Γ S ≤ S.card ^ 2 := internalDegSum_le_sq Γ S
        have h1 : M * S.card < 12 * S.card ^ 2 := by
          have hident : M ^ 2 = M * (M - S.card) + M * S.card := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hScard_le, sq]
          nlinarith
        have hSpos : 0 < S.card := by
          by_contra h0
          have hs0 : S.card = 0 := by omega
          rw [hs0] at h1
          simp at h1
        nlinarith
  exact hrec U.card U rfl (Finset.Subset.refl U) (by simpa [M] using hdense)

/-!
### 4. Auxiliary 2-Path Bridge Relation on `V₁ = {c = 0}`
-/

/-- Two distinct colour-`0` vertices `u₁, u₂` are `bridgeAdj` if they share a common neighbour `z`
with `c z ≠ 0` in `G`. -/
def bridgeAdj {V : Type*} (G : SimpleGraph V) (c : V → Fin 3) (u₁ u₂ : V) : Prop :=
  c u₁ = 0 ∧ c u₂ = 0 ∧ u₁ ≠ u₂ ∧ ∃ z : V, c z ≠ 0 ∧ G.Adj z u₁ ∧ G.Adj z u₂

lemma bridgeAdj_symm {V : Type*} (G : SimpleGraph V) (c : V → Fin 3) {u₁ u₂ : V}
    (h : bridgeAdj G c u₁ u₂) : bridgeAdj G c u₂ u₁ := by
  rcases h with ⟨h1, h2, hne, z, hz, hzu1, hzu2⟩
  exact ⟨h2, h1, hne.symm, z, hz, hzu2, hzu1⟩

/-- Number of `bridgeAdj`-neighbours of `u` inside `V₁ = Finset.univ.filter (fun v => c v = 0)`. -/
noncomputable def bridgeDeg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : V → Fin 3) (u : V) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun v => c v = 0)).filter (fun v => bridgeAdj G c u v)).card

/-- Because every vertex `z` with `c z ≠ 0` has `G.degree z ≤ 2`, each such `z` contributes at most
`2` ordered pairs `(u₁, u₂)` to `bridgeAdj`, so `∑ u ∈ V₁, bridgeDeg G c u ≤ 2 * Fintype.card V`. -/
theorem sum_bridgeDeg_le_two_mul_card {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Fin 3)
    (hc_deg2 : ∀ w : V, c w ≠ 0 → G.degree w ≤ 2) :
    (∑ u ∈ Finset.univ.filter (fun v => c v = 0), bridgeDeg G c u) ≤ 2 * Fintype.card V := by
  classical
  let V₁ : Finset V := Finset.univ.filter (fun v => c v = 0)
  let L : Finset V := Finset.univ.filter (fun z => c z ≠ 0)
  let P : Finset (V × V) := (V₁ ×ˢ V₁).filter (fun p => bridgeAdj G c p.1 p.2)
  have hsum_eq : (∑ u ∈ V₁, bridgeDeg G c u) = P.card := by
    have hcardP : P.card = ∑ u ∈ V₁, (V₁.filter (fun v => bridgeAdj G c u v)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rw [hcardP]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold bridgeDeg
    congr 1
  let pairsOf : V → Finset (V × V) := fun z => ((G.neighborFinset z) ∩ V₁).offDiag
  have hP_sub : P ⊆ L.biUnion pairsOf := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, _, _, hne, z, hz, hzp1, hzp2⟩
    refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩, ?_⟩
    refine Finset.mem_offDiag.mpr ⟨?_, ?_, hne⟩
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z p.1).mpr hzp1, hp1⟩
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z p.2).mpr hzp2, hp2⟩
  have hpairs_le2 : ∀ z ∈ L, (pairsOf z).card ≤ 2 := by
    intro z hz
    have hcz : c z ≠ 0 := (Finset.mem_filter.mp hz).2
    have hcard_le2 : ((G.neighborFinset z) ∩ V₁).card ≤ 2 := by
      calc ((G.neighborFinset z) ∩ V₁).card
          ≤ (G.neighborFinset z).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree z := SimpleGraph.card_neighborFinset_eq_degree G z
        _ ≤ 2 := hc_deg2 z hcz
    dsimp [pairsOf]
    rw [Finset.offDiag_card]
    have hcases : ((G.neighborFinset z) ∩ V₁).card = 0 ∨
        ((G.neighborFinset z) ∩ V₁).card = 1 ∨
        ((G.neighborFinset z) ∩ V₁).card = 2 := by omega
    rcases hcases with h | h | h <;> simp [h]
  rw [hsum_eq]
  calc P.card
      ≤ (L.biUnion pairsOf).card := Finset.card_le_card hP_sub
    _ ≤ ∑ z ∈ L, (pairsOf z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ L, 2 := Finset.sum_le_sum hpairs_le2
    _ = L.card * 2 := by simp
    _ ≤ Fintype.card V * 2 := Nat.mul_le_mul_right 2 (Finset.card_le_univ L)
    _ = 2 * Fintype.card V := Nat.mul_comm _ _

end Erdos800
