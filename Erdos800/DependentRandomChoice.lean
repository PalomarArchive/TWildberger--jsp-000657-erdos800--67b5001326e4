module

public import Erdos800.Coloring

/-!
# Majority Colour Selection and Multi-Scale Dependent Random Choice (`C₀ = 524288`)

Given `1 ≤ n`, `N = 524288 * n`, and any 2-colouring `(R, Rᶜ)` of `K_N` (`Fin N`), this module:
1. Selects the majority colour `Γ ∈ {R, Rᶜ}` with `N ^ 2 ≤ 4 * ∑ x, Γ.degree x` and extracts the
   high-degree vertex pool `Vstar` (`N ≤ 8 * Vstar.card` and `∀ x ∈ Vstar, N ≤ 8 * Γ.degree x`).
2. Proves the discrete Cauchy–Schwarz inequality and a single Dependent Random Choice + Markov
   pruning step (`step_drc`) with zero probability-space overhead.
3. Combines `step_drc` (`Q₀ = 1 → Q₁ = 1000`), the Sparse-Subset Corollary, potential-function
   peeling (`A''₁ → A₁`), and iterated `step_drc` (`Q_k = 96 ^ k`) to construct the complete
   multi-scale nested chain `Ã : ℕ → Finset (Fin N)` inside `A₁` (assuming `¬ G.IsContained Γᶜ`).
-/

@[expose] public section

open scoped SimpleGraph BigOperators

namespace Erdos800

/-!
### 1. Discrete Cauchy–Schwarz on `Finset`
-/

/-- Discrete Cauchy–Schwarz inequality over `ℕ`: `(∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  have hnonneg :
      (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      (∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
        2 * (s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
    have hinner : ∀ x ∈ s,
        (∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
          (s.card : ℤ) * (f x : ℤ) ^ 2 + (∑ y ∈ s, (f y : ℤ) ^ 2) -
            2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)) := by
      intro x _
      have hsub : ∀ y ∈ s,
          ((f x : ℤ) - (f y : ℤ)) ^ 2 =
            (f x : ℤ) ^ 2 + (f y : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) := by
        intro y _; ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp [Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmul :
        (∑ x ∈ s, 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ))) =
          2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
      calc (∑ x ∈ s, 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)))
          = ∑ x ∈ s, (2 * ∑ y ∈ s, (f y : ℤ)) * (f x : ℤ) := by
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = (2 * ∑ y ∈ s, (f y : ℤ)) * (∑ x ∈ s, (f x : ℤ)) := (Finset.mul_sum _ _ _).symm
        _ = 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by ring
    rw [hmul]
    ring
  rw [hexpand] at hnonneg
  zify
  linarith

/-!
### 2. Majority Colour and High-Degree Vertex Pool `Vstar`
-/

/-- In any 2-colouring `(R, Rᶜ)` of `Fin N` with `2 ≤ N`, either `R` or `Rᶜ` has degree sum at least
`N ^ 2 / 4`, yielding a high-degree vertex pool `Vstar` with `N ≤ 8 * Vstar.card` and
`∀ x ∈ Vstar, N ≤ 8 * Γ.degree x`. -/
lemma exists_majority_color_high_degree_pool {N : ℕ} (hN2 : 2 ≤ N)
    (R : SimpleGraph (Fin N)) :
    ∃ (Γ : SimpleGraph (Fin N)) (_ : DecidableRel Γ.Adj) (Vstar : Finset (Fin N)),
      (Γ = R ∨ Γ = Rᶜ) ∧
      N ≤ 8 * Vstar.card ∧
      ∀ x ∈ Vstar, N ≤ 8 * Γ.degree x := by
  classical
  have hpoint : ∀ x : Fin N, R.degree x + Rᶜ.degree x = N - 1 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (R.neighborFinset x) (Rᶜ.neighborFinset x) := by
      rw [Finset.disjoint_left]
      intro y hyR hyRc
      rw [SimpleGraph.mem_neighborFinset] at hyR hyRc
      exact (SimpleGraph.compl_adj R x y |>.mp hyRc).2 hyR
    have hunion : R.neighborFinset x ∪ Rᶜ.neighborFinset x = Finset.univ.erase x := by
      ext y
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
        Finset.mem_univ, and_true, SimpleGraph.compl_adj]
      constructor
      · rintro (hxy | ⟨hne, _⟩)
        · exact (R.ne_of_adj hxy).symm
        · exact hne.symm
      · intro hyx
        by_cases hxy : R.Adj x y
        · exact Or.inl hxy
        · exact Or.inr ⟨hyx.symm, hxy⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ x : Fin N, R.degree x) + (∑ x : Fin N, Rᶜ.degree x) = N * (N - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun x _ => hpoint x)]
    simp
  have hmaj : N ^ 2 ≤ 4 * (∑ x : Fin N, R.degree x) ∨ N ^ 2 ≤ 4 * (∑ x : Fin N, Rᶜ.degree x) := by
    by_contra hboth
    push Not at hboth
    have h2N : N ^ 2 ≤ 2 * (N * (N - 1)) := by
      rcases Nat.exists_eq_add_of_le hN2 with ⟨m, rfl⟩
      have hsub : 2 + m - 1 = m + 1 := by omega
      rw [hsub]
      nlinarith
    omega
  have extractPool : ∀ (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj],
      N ^ 2 ≤ 4 * (∑ x : Fin N, Γ.degree x) →
      ∃ Vstar : Finset (Fin N), N ≤ 8 * Vstar.card ∧ ∀ x ∈ Vstar, N ≤ 8 * Γ.degree x := by
    intro Γ _ hdegsum
    let Vstar : Finset (Fin N) := Finset.univ.filter (fun x => N ≤ 8 * Γ.degree x)
    refine ⟨Vstar, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
    let Vlow : Finset (Fin N) := Finset.univ \ Vstar
    have hsplit : (∑ x : Fin N, 8 * Γ.degree x) =
        (∑ x ∈ Vstar, 8 * Γ.degree x) + (∑ x ∈ Vlow, 8 * Γ.degree x) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      exact (Finset.union_sdiff_of_subset (Finset.subset_univ Vstar)).symm
    have hhigh : (∑ x ∈ Vstar, 8 * Γ.degree x) ≤ Vstar.card * (8 * N) := by
      calc (∑ x ∈ Vstar, 8 * Γ.degree x)
          ≤ ∑ _x ∈ Vstar, 8 * N := by
              refine Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left 8 ?_
              exact le_trans (Γ.degree_lt_card_verts x).le (by simp)
        _ = Vstar.card * (8 * N) := by simp
    have hlow : (∑ x ∈ Vlow, 8 * Γ.degree x) ≤ Vlow.card * N := by
      calc (∑ x ∈ Vlow, 8 * Γ.degree x)
          ≤ ∑ _x ∈ Vlow, N := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hxnot : x ∉ Vstar := (Finset.mem_sdiff.mp hx).2
              simp only [Vstar, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hxnot
              exact hxnot.le
        _ = Vlow.card * N := by simp
    have hcards : Vlow.card + Vstar.card = N := by
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Vstar)
    have h8sum : 2 * N ^ 2 ≤ ∑ x : Fin N, 8 * Γ.degree x := by
      rw [← Finset.mul_sum]
      nlinarith
    nlinarith
  rcases hmaj with hR | hRc
  · obtain ⟨Vstar, h1, h2⟩ := extractPool R hR
    exact ⟨R, inferInstance, Vstar, Or.inl rfl, h1, h2⟩
  · obtain ⟨Vstar, h1, h2⟩ := extractPool Rᶜ hRc
    exact ⟨Rᶜ, inferInstance, Vstar, Or.inr rfl, h1, h2⟩

/-!
### 3. Single Dependent Random Choice + Markov Pruning Step (`step_drc`)
-/

/-- Two vertices `x, y : Fin N` form a `Bad` pair in `Γ` at threshold `n` if they have fewer than
`n` common neighbours in `Γ`. -/
def isBad {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj] (n : ℕ) (x y : Fin N) : Prop :=
  ((Γ.neighborFinset x) ∩ (Γ.neighborFinset y)).card < n

instance instDecidableIsBad {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (n : ℕ) (x y : Fin N) : Decidable (isBad Γ n x y) := by
  unfold isBad
  infer_instance

/-- Ordered count of `isBad Γ n` pairs inside `U`. -/
def badPairs {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (n : ℕ) (U : Finset (Fin N)) : ℕ :=
  ∑ x ∈ U, (U.filter (fun y => isBad Γ n x y)).card

lemma badPairs_le_sq {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (n : ℕ) (U : Finset (Fin N)) :
    badPairs Γ n U ≤ U.card ^ 2 := by
  unfold badPairs
  calc (∑ x ∈ U, (U.filter (fun y => isBad Γ n x y)).card)
      ≤ ∑ _x ∈ U, U.card := Finset.sum_le_sum (fun x _ => Finset.card_filter_le U _)
    _ = U.card * U.card := by simp
    _ = U.card ^ 2 := (sq U.card).symm

lemma badPairs_mono {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (n : ℕ) {U₁ U₂ : Finset (Fin N)} (hsub : U₁ ⊆ U₂) :
    badPairs Γ n U₁ ≤ badPairs Γ n U₂ := by
  unfold badPairs
  calc (∑ x ∈ U₁, (U₁.filter (fun y => isBad Γ n x y)).card)
      ≤ ∑ x ∈ U₁, (U₂.filter (fun y => isBad Γ n x y)).card := by
          refine Finset.sum_le_sum fun x _ => Finset.card_le_card ?_
          exact Finset.filter_subset_filter _ hsub
    _ ≤ ∑ x ∈ U₂, (U₂.filter (fun y => isBad Γ n x y)).card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- **Single DRC + Markov Pruning Step:**
Given `U ⊆ Fin N` nonempty with `∀ x ∈ U, N ≤ 8 * Γ.degree x` and `Q₀ * badPairs Γ n U ≤ U.card ^ 2`,
for any `1 ≤ Q₁` satisfying `512 * Q₁ * n ≤ Q₀ * N` (`1 ≤ Q₀`, `0 < N`), there exists a cleaned
common-neighbourhood subset `Uclean ⊆ U` with `U.card ≤ 24 * Uclean.card`,
`Q₁ * badPairs Γ n Uclean ≤ Uclean.card ^ 2`, and bounded `isBad`-degree `≤ Uclean.card / Q₁`
for every `x ∈ Uclean`. -/
theorem step_drc {N n : ℕ} (hNpos : 0 < N)
    (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    {U : Finset (Fin N)} (hUne : U.Nonempty)
    (hdegU : ∀ x ∈ U, N ≤ 8 * Γ.degree x)
    {Q₀ Q₁ : ℕ} (hQ₀ : 1 ≤ Q₀) (_hQ₁ : 1 ≤ Q₁)
    (hbadU : Q₀ * badPairs Γ n U ≤ U.card ^ 2)
    (hscale : 512 * Q₁ * n ≤ Q₀ * N) :
    ∃ Uclean : Finset (Fin N),
      Uclean ⊆ U ∧
      Uclean.Nonempty ∧
      U.card ≤ 24 * Uclean.card ∧
      Q₁ * badPairs Γ n Uclean ≤ Uclean.card ^ 2 ∧
      ∀ x ∈ Uclean, Q₁ * (Uclean.filter (fun y => isBad Γ n x y)).card ≤ Uclean.card := by
  let Uz : Fin N → Finset (Fin N) := fun z => U.filter (fun x => Γ.Adj z x)
  -- (a) First moment: N * U.card ≤ 8 * ∑ z, (Uz z).card
  have hsum1 : (∑ z : Fin N, (Uz z).card) = ∑ x ∈ U, Γ.degree x := by
    have hpoint : ∀ z : Fin N, (Uz z).card = ∑ x ∈ U, (if Γ.Adj z x then 1 else 0) := by
      intro z
      dsimp [Uz]
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun z _ => hpoint z), Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
    rw [← Finset.sum_filter]
    congr 1
    ext z
    simp [SimpleGraph.mem_neighborFinset, Γ.adj_comm]
  have hmom1 : N * U.card ≤ 8 * ∑ z : Fin N, (Uz z).card := by
    rw [hsum1, Finset.mul_sum]
    calc N * U.card
        = ∑ _x ∈ U, N := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ U, 8 * Γ.degree x := Finset.sum_le_sum hdegU
  -- (b) Second moment via Cauchy-Schwarz: N * U.card ^ 2 ≤ 64 * ∑ z, (Uz z).card ^ 2
  have hmom2 : N * U.card ^ 2 ≤ 64 * ∑ z : Fin N, (Uz z).card ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin N)) (fun z => (Uz z).card)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hsq1 : (N * U.card) ^ 2 ≤ (8 * ∑ z : Fin N, (Uz z).card) ^ 2 :=
      Nat.pow_le_pow_left hmom1 2
    have hcomb : N * (N * U.card ^ 2) ≤ N * (64 * ∑ z : Fin N, (Uz z).card ^ 2) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left hcomb hNpos
  -- (c) Bad-pair sum: ∑ z, badPairs Γ n (Uz z) ≤ n * badPairs Γ n U
  have hbadsum : (∑ z : Fin N, badPairs Γ n (Uz z)) ≤ n * badPairs Γ n U := by
    have hexp : ∀ z : Fin N,
        badPairs Γ n (Uz z) =
          ∑ x ∈ U, ∑ y ∈ U, (if Γ.Adj z x ∧ Γ.Adj z y ∧ isBad Γ n x y then 1 else 0) := by
      intro z
      unfold badPairs
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hzx
      · rw [← Finset.card_filter]
        congr 1
        ext y
        simp [Uz, hzx, and_assoc]
      · symm
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [hzx]
    rw [Finset.sum_congr rfl (fun z _ => hexp z), Finset.sum_comm]
    have hswap :
        (∑ x ∈ U, ∑ z : Fin N, ∑ y ∈ U,
            (if Γ.Adj z x ∧ Γ.Adj z y ∧ isBad Γ n x y then 1 else 0)) =
          ∑ x ∈ U, ∑ y ∈ U, ∑ z : Fin N,
            (if Γ.Adj z x ∧ Γ.Adj z y ∧ isBad Γ n x y then 1 else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hswap]
    have hinner_le : ∀ x ∈ U, ∀ y ∈ U,
        (∑ z : Fin N, (if Γ.Adj z x ∧ Γ.Adj z y ∧ isBad Γ n x y then 1 else 0)) ≤
          if isBad Γ n x y then n else 0 := by
      intro x _ y _
      by_cases hxy : isBad Γ n x y
      · simp only [hxy, ↓reduceIte]
        have hcnt :
            (∑ z : Fin N, (if Γ.Adj z x ∧ Γ.Adj z y ∧ True then 1 else 0)) =
              ((Γ.neighborFinset x) ∩ (Γ.neighborFinset y)).card := by
          rw [← Finset.card_filter]
          congr 1
          ext z
          simp [SimpleGraph.mem_neighborFinset, Γ.adj_comm]
        rw [hcnt]
        exact (hxy : _ < n).le
      · simp [hxy]
    calc (∑ x ∈ U, ∑ y ∈ U, ∑ z : Fin N,
            (if Γ.Adj z x ∧ Γ.Adj z y ∧ isBad Γ n x y then 1 else 0))
        ≤ ∑ x ∈ U, ∑ y ∈ U, (if isBad Γ n x y then n else 0) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hinner_le x hx y hy
      _ = n * badPairs Γ n U := by
          unfold badPairs
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have : (∑ y ∈ U, if isBad Γ n x y then n else 0) =
              ∑ _y ∈ U.filter (fun y => isBad Γ n x y), n :=
            (Finset.sum_filter _ _).symm
          rw [this, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  -- (d) Averaging: find z₀ with U.card ≤ 12 * (Uz z₀).card and 4 * Q₁ * badPairs ≤ (Uz z₀).card ^ 2
  have hexists_z : ∃ z₀ : Fin N,
      U.card ≤ 12 * (Uz z₀).card ∧ 4 * Q₁ * badPairs Γ n (Uz z₀) ≤ (Uz z₀).card ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hpoint_lt : ∀ z ∈ (Finset.univ : Finset (Fin N)),
        144 * (Uz z).card ^ 2 < U.card ^ 2 + 576 * Q₁ * badPairs Γ n (Uz z) := by
      intro z _
      by_cases h12 : U.card ≤ 12 * (Uz z).card
      · have hlt := hnone z h12
        nlinarith
      · push Not at h12
        nlinarith
    have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty := by
      have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
      exact Finset.univ_nonempty
    have hsum_lt := Finset.sum_lt_sum_of_nonempty huniv_ne hpoint_lt
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum_lt
    have hQbad : Q₀ * (∑ z : Fin N, badPairs Γ n (Uz z)) ≤ n * U.card ^ 2 := by
      calc Q₀ * (∑ z : Fin N, badPairs Γ n (Uz z))
          ≤ Q₀ * (n * badPairs Γ n U) := Nat.mul_le_mul_left Q₀ hbadsum
        _ = n * (Q₀ * badPairs Γ n U) := by ring
        _ ≤ n * U.card ^ 2 := Nat.mul_le_mul_left n hbadU
    have hmul_lt :
        64 * Q₀ * (144 * ∑ z : Fin N, (Uz z).card ^ 2) <
          64 * Q₀ * (N * U.card ^ 2 + 576 * Q₁ * ∑ z : Fin N, badPairs Γ n (Uz z)) :=
      Nat.mul_lt_mul_of_pos_left hsum_lt (by omega)
    have hlower :
        144 * Q₀ * (N * U.card ^ 2) ≤ 64 * Q₀ * (144 * ∑ z : Fin N, (Uz z).card ^ 2) := by
      calc 144 * Q₀ * (N * U.card ^ 2)
          ≤ 144 * Q₀ * (64 * ∑ z : Fin N, (Uz z).card ^ 2) :=
            Nat.mul_le_mul_left (144 * Q₀) hmom2
        _ = 64 * Q₀ * (144 * ∑ z : Fin N, (Uz z).card ^ 2) := by ring
    have hupper :
        64 * Q₀ * (N * U.card ^ 2 + 576 * Q₁ * ∑ z : Fin N, badPairs Γ n (Uz z)) ≤
          64 * Q₀ * (N * U.card ^ 2) + 80 * (Q₀ * N) * U.card ^ 2 := by
      have h1 : 36864 * Q₁ * (Q₀ * ∑ z : Fin N, badPairs Γ n (Uz z)) ≤
          36864 * Q₁ * (n * U.card ^ 2) :=
        Nat.mul_le_mul_left _ hQbad
      have h2 : 80 * (512 * Q₁ * n) * U.card ^ 2 ≤ 80 * (Q₀ * N) * U.card ^ 2 :=
        Nat.mul_le_mul_right (U.card ^ 2) (Nat.mul_le_mul_left 80 hscale)
      nlinarith
    nlinarith
  obtain ⟨z₀, hz₀card, hz₀bad⟩ := hexists_z
  -- (e) Markov pruning of U' = Uz z₀
  let U' : Finset (Fin N) := Uz z₀
  have hU'card12 : U.card ≤ 12 * U'.card := hz₀card
  have hU'sub : U' ⊆ U := Finset.filter_subset _ U
  have hU'pos : 1 ≤ U'.card := by
    have : 1 ≤ U.card := Finset.Nonempty.card_pos hUne
    omega
  let Uclean : Finset (Fin N) :=
    U'.filter (fun x => 2 * Q₁ * (U'.filter (fun y => isBad Γ n x y)).card ≤ U'.card)
  let Ubad : Finset (Fin N) := U' \ Uclean
  have hpart : Ubad.card + Uclean.card = U'.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U')
  have hUbad_mul : Ubad.card * U'.card ≤ 2 * Q₁ * badPairs Γ n U' := by
    calc Ubad.card * U'.card
        = ∑ _x ∈ Ubad, U'.card := by simp
      _ ≤ ∑ x ∈ Ubad, 2 * Q₁ * (U'.filter (fun y => isBad Γ n x y)).card := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxnot : x ∉ Uclean := (Finset.mem_sdiff.mp hx).2
          have hxU' : x ∈ U' := (Finset.mem_sdiff.mp hx).1
          simp only [Uclean, Finset.mem_filter, hxU', true_and, not_le] at hxnot
          exact hxnot.le
      _ ≤ ∑ x ∈ U', 2 * Q₁ * (U'.filter (fun y => isBad Γ n x y)).card :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
      _ = 2 * Q₁ * badPairs Γ n U' := by
          unfold badPairs
          rw [Finset.mul_sum]
  have h2Uclean : U'.card ≤ 2 * Uclean.card := by
    have : 2 * Ubad.card * U'.card ≤ U'.card * U'.card := by
      calc 2 * Ubad.card * U'.card
          = 2 * (Ubad.card * U'.card) := by ring
        _ ≤ 2 * (2 * Q₁ * badPairs Γ n U') := Nat.mul_le_mul_left 2 hUbad_mul
        _ = 4 * Q₁ * badPairs Γ n U' := by ring
        _ ≤ U'.card ^ 2 := hz₀bad
        _ = U'.card * U'.card := sq U'.card
    have h2bad : 2 * Ubad.card ≤ U'.card := Nat.le_of_mul_le_mul_right this hU'pos
    omega
  have h24 : U.card ≤ 24 * Uclean.card := by omega
  have hUclean_ne : Uclean.Nonempty := by
    apply Finset.card_pos.mp
    have : 1 ≤ U.card := Finset.Nonempty.card_pos hUne
    omega
  refine ⟨Uclean, le_trans (Finset.filter_subset _ U') hU'sub, hUclean_ne, h24, ?_, ?_⟩
  · have hmono : badPairs Γ n Uclean ≤ badPairs Γ n U' :=
      badPairs_mono Γ n (Finset.filter_subset _ U')
    have hz₀bad' : 4 * Q₁ * badPairs Γ n U' ≤ U'.card ^ 2 := hz₀bad
    nlinarith
  · intro x hx
    have hx_le : 2 * Q₁ * (U'.filter (fun y => isBad Γ n x y)).card ≤ U'.card :=
      (Finset.mem_filter.mp hx).2
    have hsub_deg : (Uclean.filter (fun y => isBad Γ n x y)).card ≤
        (U'.filter (fun y => isBad Γ n x y)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ U'))
    nlinarith

/-!
### 4. Multi-Scale Nested DRC Hierarchy (`A₁` and `Ã : ℕ → Finset (Fin N)`)
-/

/-- Complete multi-scale DRC structure in `Γ` for `N = 524288 * n` (`n ≥ 1`, `¬ G.IsContained Γᶜ`). -/
structure DRCHierarchy {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj] (n : ℕ) where
  M : ℕ
  A₁ : Finset (Fin N)
  chain : ℕ → Finset (Fin N)
  hM_lower : 2730 * n ≤ M
  hA₁_lower : 227 * n ≤ A₁.card
  hA₁_deg : ∀ x ∈ A₁, n ≤ Γ.degree x
  hA₁_internal : ∀ x ∈ A₁, M < 24 * internalDeg Γ A₁ x
  hA₁_bad : ∀ x ∈ A₁, 1000 * (A₁.filter (fun y => isBad Γ n x y)).card ≤ M
  hchain_zero : chain 0 = A₁
  hchain_anti : ∀ k : ℕ, chain (k + 1) ⊆ chain k
  hchain_size : ∀ k : ℕ, A₁.card ≤ 24 ^ k * (chain k).card
  hchain_bad : ∀ k : ℕ, 1 ≤ k →
    ∀ x ∈ chain k, 96 ^ k * ((chain k).filter (fun y => isBad Γ n x y)).card ≤ (chain k).card

lemma DRCHierarchy.chain_subset_A₁ {N : ℕ} {Γ : SimpleGraph (Fin N)} [DecidableRel Γ.Adj]
    {n : ℕ} (H : DRCHierarchy Γ n) : ∀ k : ℕ, H.chain k ⊆ H.A₁ := by
  intro k
  induction k with
  | zero => rw [H.hchain_zero]
  | succ k ih => exact le_trans (H.hchain_anti k) ih

lemma DRCHierarchy.chain_subset_le {N : ℕ} {Γ : SimpleGraph (Fin N)} [DecidableRel Γ.Adj]
    {n : ℕ} (H : DRCHierarchy Γ n) {j k : ℕ} (hjk : j ≤ k) : H.chain k ⊆ H.chain j := by
  induction hjk with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact le_trans (H.hchain_anti m) ih

lemma DRCHierarchy.eight_mul_le_pow_card {N : ℕ} {Γ : SimpleGraph (Fin N)} [DecidableRel Γ.Adj]
    {n : ℕ} (H : DRCHierarchy Γ n) {k : ℕ} (hk : 1 ≤ k) :
    8 * n ≤ 24 ^ (k - 1) * (H.chain k).card := by
  have h1 : 24 * (8 * n) ≤ 24 ^ k * (H.chain k).card := by
    calc 24 * (8 * n) = 192 * n := by ring
      _ ≤ 227 * n := by omega
      _ ≤ H.A₁.card := H.hA₁_lower
      _ ≤ 24 ^ k * (H.chain k).card := H.hchain_size k
  have hpow : 24 ^ k = 24 * 24 ^ (k - 1) := by
    rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
    simp only [Nat.add_sub_cancel_left]
    rw [pow_add, pow_one]
  rw [hpow, mul_assoc] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

structure ChainState {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (n : ℕ) (A₁ : Finset (Fin N)) (k : ℕ) where
  U : Finset (Fin N)
  hsub : U ⊆ A₁
  hne : U.Nonempty
  hsize : A₁.card ≤ 24 ^ k * U.card
  hbadPairs : 96 ^ k * badPairs Γ n U ≤ U.card ^ 2
  hbadDeg : 1 ≤ k → ∀ x ∈ U, 96 ^ k * (U.filter (fun y => isBad Γ n x y)).card ≤ U.card

/-- Build a `DRCHierarchy Γ n` whenever `1 ≤ n`, `N = 524288 * n`, `Vstar` is the high-degree pool
in `Γ`, and `¬ G.IsContained Γᶜ`. -/
noncomputable def buildDRCHierarchy {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno3 : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v))
    {N n : ℕ} (hn : 1 ≤ n) (hcardV : Fintype.card V = n) (hN : N = 524288 * n)
    (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (Vstar : Finset (Fin N))
    (hVstar_card : N ≤ 8 * Vstar.card)
    (hVstar_deg : ∀ x ∈ Vstar, N ≤ 8 * Γ.degree x)
    (hnot : ¬ G.IsContained Γᶜ) :
    DRCHierarchy Γ n := by
  have hNpos : 0 < N := by omega
  have hVstar_ne : Vstar.Nonempty := by
    apply Finset.card_pos.mp
    omega
  -- Step 1: Initial DRC step (Q₀ = 1 → Q₁ = 1000) from Vstar to A1pp
  have hstep0 := step_drc (n := n) hNpos Γ hVstar_ne hVstar_deg (Q₀ := 1) (Q₁ := 1000)
    (by omega) (by omega)
    (by simpa using badPairs_le_sq Γ n Vstar)
    (by omega)
  let A1pp : Finset (Fin N) := Classical.choose hstep0
  have hA1pp_spec := Classical.choose_spec hstep0
  have hA1pp_sub : A1pp ⊆ Vstar := hA1pp_spec.1
  have hA1pp_24 : Vstar.card ≤ 24 * A1pp.card := hA1pp_spec.2.2.1
  have hA1pp_bad : ∀ x ∈ A1pp, 1000 * (A1pp.filter (fun y => isBad Γ n x y)).card ≤ A1pp.card :=
    hA1pp_spec.2.2.2.2
  have hM_lower : 2730 * n ≤ A1pp.card := by
    have : 524288 * n ≤ 192 * A1pp.card := by omega
    omega
  -- Step 2: Sparse-Subset Corollary + Potential-Function Peeling (A1pp → A₁)
  have hdense : A1pp.card ^ 2 < 12 * internalDegSum Γ A1pp := by
    apply twelve_mul_internalDegSum_gt_sq G hno3 (by omega) Γ hnot A1pp
    omega
  have hpeel := exists_subset_min_internalDeg Γ A1pp hdense
  let A₁ : Finset (Fin N) := Classical.choose hpeel
  have hA₁_spec := Classical.choose_spec hpeel
  have hA₁_sub : A₁ ⊆ A1pp := hA₁_spec.1
  have hA₁_12 : A1pp.card < 12 * A₁.card := hA₁_spec.2.1
  have hA₁_int : ∀ x ∈ A₁, A1pp.card < 24 * internalDeg Γ A₁ x := hA₁_spec.2.2
  have hA₁_lower : 227 * n ≤ A₁.card := by omega
  have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp (by omega)
  have hA₁_deg8 : ∀ x ∈ A₁, N ≤ 8 * Γ.degree x := fun x hx =>
    hVstar_deg x (hA1pp_sub (hA₁_sub hx))
  have hA₁_deg : ∀ x ∈ A₁, n ≤ Γ.degree x := by
    intro x hx
    have := hA₁_deg8 x hx
    omega
  have hA₁_bad : ∀ x ∈ A₁, 1000 * (A₁.filter (fun y => isBad Γ n x y)).card ≤ A1pp.card := by
    intro x hx
    have hsubf : (A₁.filter (fun y => isBad Γ n x y)).card ≤
        (A1pp.filter (fun y => isBad Γ n x y)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hA₁_sub)
    exact le_trans (Nat.mul_le_mul_left 1000 hsubf) (hA1pp_bad x (hA₁_sub hx))
  -- Step 3: Iterated nested DRC chain Ã : ℕ → Finset (Fin N) starting at Ã 0 = A₁
  let nextStep : ∀ (k : ℕ) (prev : ChainState Γ n A₁ k),
      ∃ Uclean : Finset (Fin N),
        Uclean ⊆ prev.U ∧
        Uclean.Nonempty ∧
        prev.U.card ≤ 24 * Uclean.card ∧
        96 ^ (k + 1) * badPairs Γ n Uclean ≤ Uclean.card ^ 2 ∧
        ∀ x ∈ Uclean, 96 ^ (k + 1) * (Uclean.filter (fun y => isBad Γ n x y)).card ≤ Uclean.card :=
    fun k prev =>
      step_drc (n := n) hNpos Γ prev.hne
        (fun x hx => hA₁_deg8 x (prev.hsub hx))
        (Q₀ := 96 ^ k) (Q₁ := 96 ^ (k + 1))
        (Nat.one_le_pow k 96 (by omega))
        (Nat.one_le_pow (k + 1) 96 (by omega))
        prev.hbadPairs
        (by
          have hpow : 96 ^ (k + 1) = 96 ^ k * 96 := pow_succ 96 k
          have h49 : 512 * 96 * n ≤ N := by omega
          calc 512 * 96 ^ (k + 1) * n
              = 96 ^ k * (512 * 96 * n) := by rw [hpow]; ring
            _ ≤ 96 ^ k * N := Nat.mul_le_mul_left (96 ^ k) h49)
  let state : ∀ k : ℕ, ChainState Γ n A₁ k :=
    Nat.rec
      (motive := ChainState Γ n A₁)
      { U := A₁
        hsub := Finset.Subset.refl A₁
        hne := hA₁_ne
        hsize := by simp
        hbadPairs := by simpa using badPairs_le_sq Γ n A₁
        hbadDeg := fun hk => (Nat.not_succ_le_zero 0 hk).elim }
      (fun k prev =>
        let hstep := nextStep k prev
        let Unext := Classical.choose hstep
        let hspec := Classical.choose_spec hstep
        { U := Unext
          hsub := le_trans hspec.1 prev.hsub
          hne := hspec.2.1
          hsize := by
            calc A₁.card
                ≤ 24 ^ k * prev.U.card := prev.hsize
              _ ≤ 24 ^ k * (24 * Unext.card) := Nat.mul_le_mul_left (24 ^ k) hspec.2.2.1
              _ = 24 ^ (k + 1) * Unext.card := by rw [pow_succ]; ring
          hbadPairs := hspec.2.2.2.1
          hbadDeg := fun _ => hspec.2.2.2.2 })
  refine
    { M := A1pp.card
      A₁ := A₁
      chain := fun k => (state k).U
      hM_lower := hM_lower
      hA₁_lower := hA₁_lower
      hA₁_deg := hA₁_deg
      hA₁_internal := hA₁_int
      hA₁_bad := hA₁_bad
      hchain_zero := rfl
      hchain_anti := fun k => (Classical.choose_spec (nextStep k (state k))).1
      hchain_size := fun k => (state k).hsize
      hchain_bad := fun k hk => (state k).hbadDeg hk }

end Erdos800
