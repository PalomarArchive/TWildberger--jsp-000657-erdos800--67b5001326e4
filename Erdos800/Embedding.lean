module

public import Erdos800.DependentRandomChoice

/-!
# Three-Stage Multi-Scale Embedding and Proof of Erdős Problem #800

Given `G : SimpleGraph V` on `n ≥ 1` vertices with no two adjacent vertices of degree `≥ 3`, its
fixed-`H` proper 3-colouring `c : V → Fin 3` (`∀ w, c w ≠ 0 → G.degree w ≤ 2`), and a multi-scale
`DRCHierarchy Γ n` on `Fin N` (`N = 524288 * n`), this module embeds `G` into `Γ` in three stages:
1. **Stage 1 (`stage1_embed_V1`):** Top-down multi-scale placement of `V₁ = {c = 0}` across the
   degree levels `S k = {u ∈ V₁ | 24 ^ (k - 1) ≤ bridgeDeg G c u}` into the nested DRC chain
   `H.chain k ⊆ H.A₁`, guaranteeing that every `bridgeAdj`-linked pair in `V₁` maps to a
   non-`isBad` pair (`≥ n` common neighbours in `Γ`).
2. **Stage 2 (`stage2_embed_V2prime`):** Greedy placement of
   `V₂' = {v ∈ V₂ | |N_G(v) ∩ V₁| ≤ 1}` into `H.A₁`, preserving `Γ`-adjacency to `V₁` via
   `H.hA₁_internal` (`24 * internalDeg Γ H.A₁ x > H.M`) while avoiding `isBad` pairs with all
   2-path partners through `V₃` (`1000 * badDeg_{H.A₁} ≤ H.M`).
3. **Stage 3 (`stage3_embed_rest`):** Greedy completion of the independent degree-`≤ 2` remainder
   `V₂_bridge ∪ V₃` into `Fin N` using common-neighbourhood pools of size `≥ n`.

Finally, `alon_1994_explicit`, `erdos_800`, and `erdos_800_multicolour_two` assemble the `n = 0`
base case and the `n ≥ 1` dichotomy (`G ⊑ Γᶜ` vs `G ⊑ Γ`).
-/

@[expose] public section

open scoped SimpleGraph BigOperators

namespace Erdos800

lemma isBad_symm {N : ℕ} (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj] (n : ℕ) (x y : Fin N) :
    isBad Γ n x y ↔ isBad Γ n y x := by
  unfold isBad
  rw [Finset.inter_comm]

private lemma lt_pow_24 : ∀ m : ℕ, m < 24 ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := lt_pow_24 m
      have hpos : 1 ≤ 24 ^ m := Nat.one_le_pow m 24 (by omega)
      rw [pow_succ]
      omega

private lemma four_mul_pow_24_le_pow_96 : ∀ k : ℕ, 1 ≤ k → 4 * 24 ^ k ≤ 96 ^ k
  | 0, hk => (by omega : False).elim
  | 1, _ => by norm_num
  | k + 2, _ => by
      have ih := four_mul_pow_24_le_pow_96 (k + 1) (by omega)
      calc 4 * 24 ^ (k + 2)
          = 24 * (4 * 24 ^ (k + 1)) := by rw [pow_succ]; ring
        _ ≤ 96 * (4 * 24 ^ (k + 1)) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 96 * 96 ^ (k + 1) := Nat.mul_le_mul_left 96 ih
        _ = 96 ^ (k + 2) := by rw [pow_succ]; ring

/-!
### Stage 1: Top-Down Multi-Scale Placement of `V₁` into `H.A₁`
-/

theorem stage1_embed_V1 {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {N n : ℕ} (hn : 1 ≤ n) (hcardV : Fintype.card V = n) (hN : N = 524288 * n)
    (c : V → Fin 3)
    (hc_prop : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
    (hc_deg2 : ∀ w : V, c w ≠ 0 → G.degree w ≤ 2)
    (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (H : DRCHierarchy Γ n) :
    let V₁ : Finset V := Finset.univ.filter (fun v => c v = 0)
    ∃ p₁ : PartialCopy G Γ V₁,
      (∀ u ∈ V₁, p₁.toFun u ∈ H.A₁) ∧
      (∀ u₁ ∈ V₁, ∀ u₂ ∈ V₁, bridgeAdj G c u₁ u₂ →
        ¬ isBad Γ n (p₁.toFun u₁) (p₁.toFun u₂)) := by
  intro V₁
  classical
  have hNpos : 0 < N := by omega
  let w₀ : Fin N := ⟨0, hNpos⟩
  let S : ℕ → Finset V := fun k => V₁.filter (fun u => 24 ^ (k - 1) ≤ bridgeDeg G c u)
  have hS_sub_V₁ : ∀ k : ℕ, S k ⊆ V₁ := fun _ => Finset.filter_subset _ V₁
  have hS_anti : ∀ k : ℕ, 1 ≤ k → S (k + 1) ⊆ S k := by
    intro k hk u hu
    simp only [S, Finset.mem_filter] at hu ⊢
    refine ⟨hu.1, le_trans ?_ hu.2⟩
    have hpow : 24 ^ (k - 1) ≤ 24 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hpow
  have hsum_bdeg : (∑ u ∈ V₁, bridgeDeg G c u) ≤ 2 * n := by
    rw [← hcardV]
    exact sum_bridgeDeg_le_two_mul_card G c hc_deg2
  have hS_cap : ∀ k : ℕ, 1 ≤ k → 4 * (S k).card ≤ (H.chain k).card := by
    intro k hk
    have hmarkov : 24 ^ (k - 1) * (S k).card ≤ 2 * n := by
      calc 24 ^ (k - 1) * (S k).card
          = ∑ _u ∈ S k, 24 ^ (k - 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ u ∈ S k, bridgeDeg G c u :=
            Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
        _ ≤ ∑ u ∈ V₁, bridgeDeg G c u :=
            Finset.sum_le_sum_of_subset_of_nonneg (hS_sub_V₁ k) (fun _ _ _ => Nat.zero_le _)
        _ ≤ 2 * n := hsum_bdeg
    have hchain8 := H.eight_mul_le_pow_card hk
    have hmul : 24 ^ (k - 1) * (4 * (S k).card) ≤ 24 ^ (k - 1) * (H.chain k).card := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero (by positivity))
  -- Cutoff K = 2 * n + 2 where S K = ∅
  let K : ℕ := 2 * n + 2
  have hSK_empty : S K = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have hge : 24 ^ (2 * n + 1) ≤ bridgeDeg G c u := by
      simpa [S, K] using (Finset.mem_filter.mp hu).2
    have hle : bridgeDeg G c u ≤ 2 * n := by
      have huV₁ : u ∈ V₁ := (Finset.mem_filter.mp hu).1
      calc bridgeDeg G c u
          ≤ ∑ w ∈ V₁, bridgeDeg G c w :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) huV₁
        _ ≤ 2 * n := hsum_bdeg
    have hlt := lt_pow_24 (2 * n + 1)
    omega
  -- Single downward layer step: given embedding of S (k + 1) into H.chain k, extend to S k
  have hlayer_step :
      ∀ (k : ℕ), 1 ≤ k →
        ∀ f : V → Fin N,
          Set.InjOn f (S (k + 1) : Set V) →
          (∀ u ∈ S (k + 1), f u ∈ H.chain k) →
          (∀ u₁ ∈ S (k + 1), ∀ u₂ ∈ S (k + 1), bridgeAdj G c u₁ u₂ → ¬ isBad Γ n (f u₁) (f u₂)) →
          ∃ f' : V → Fin N,
            Set.InjOn f' (S k : Set V) ∧
            (∀ u ∈ S k, f' u ∈ H.chain k) ∧
            (∀ u₁ ∈ S k, ∀ u₂ ∈ S k, bridgeAdj G c u₁ u₂ → ¬ isBad Γ n (f' u₁) (f' u₂)) := by
    intro k hk f hinj hmem hgood
    let Layer : Finset V := S k \ S (k + 1)
    have hLayer_ext :
        ∀ (J : Finset V), J ⊆ Layer →
          ∃ fJ : V → Fin N,
            Set.InjOn fJ ((S (k + 1) ∪ J : Finset V) : Set V) ∧
            (∀ u ∈ S (k + 1) ∪ J, fJ u ∈ H.chain k) ∧
            (∀ u₁ ∈ S (k + 1) ∪ J, ∀ u₂ ∈ S (k + 1) ∪ J,
              bridgeAdj G c u₁ u₂ → ¬ isBad Γ n (fJ u₁) (fJ u₂)) := by
      intro J
      induction J using Finset.induction_on with
      | empty =>
          intro _
          refine ⟨f, ?_, ?_, ?_⟩
          · simpa using hinj
          · intro u hu; exact hmem u (by simpa using hu)
          · intro u₁ hu₁ u₂ hu₂; exact hgood u₁ (by simpa using hu₁) u₂ (by simpa using hu₂)
      | @insert u J huJ ih =>
          intro hJLayer
          have huLayer : u ∈ Layer := hJLayer (Finset.mem_insert_self u J)
          have hJsub : J ⊆ Layer := le_trans (Finset.subset_insert u J) hJLayer
          obtain ⟨fJ, hJinj, hJmem, hJgood⟩ := ih hJsub
          let dom : Finset V := S (k + 1) ∪ J
          have hu_in_Sk : u ∈ S k := (Finset.mem_sdiff.mp huLayer).1
          have hu_not_Sk1 : u ∉ S (k + 1) := (Finset.mem_sdiff.mp huLayer).2
          have hu_not_dom : u ∉ dom := by
            simp [dom, Finset.mem_union, hu_not_Sk1, huJ]
          have hdom_sub_Sk : insert u dom ⊆ S k := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hu_in_Sk
            · rcases Finset.mem_union.mp hw' with hw1 | hw2
              · exact hS_anti k hk hw1
              · exact (Finset.mem_sdiff.mp (hJsub hw2)).1
          have hdom_card : dom.card + 1 ≤ (S k).card := by
            have := Finset.card_le_card hdom_sub_Sk
            rwa [Finset.card_insert_of_notMem hu_not_dom] at this
          -- bridgeDeg G c u < 24 ^ k since u ∉ S (k + 1)
          have hbdeg_lt : bridgeDeg G c u < 24 ^ k := by
            have huV₁ : u ∈ V₁ := hS_sub_V₁ k hu_in_Sk
            by_contra hge
            push Not at hge
            apply hu_not_Sk1
            refine Finset.mem_filter.mpr ⟨huV₁, ?_⟩
            simpa using hge
          let bnbrs : Finset V := dom.filter (fun v => bridgeAdj G c u v)
          have hbnbrs_le : bnbrs.card ≤ 24 ^ k := by
            have hsub_b : bnbrs ⊆ V₁.filter (fun v => bridgeAdj G c u v) := by
              intro v hv
              have hvdom : v ∈ dom := (Finset.mem_filter.mp hv).1
              have hbv : bridgeAdj G c u v := (Finset.mem_filter.mp hv).2
              exact Finset.mem_filter.mpr
                ⟨hS_sub_V₁ k (hdom_sub_Sk (Finset.mem_insert_of_mem hvdom)), hbv⟩
            have hcard_b : (V₁.filter (fun v => bridgeAdj G c u v)).card = bridgeDeg G c u := by
              unfold bridgeDeg
              congr 1
            exact le_trans (Finset.card_le_card hsub_b) (by omega)
          let used : Finset (Fin N) := dom.image fJ
          let badOf : V → Finset (Fin N) :=
            fun v => (H.chain k).filter (fun y => isBad Γ n (fJ v) y)
          let forb : Finset (Fin N) := used ∪ bnbrs.biUnion badOf
          have hused_le : used.card ≤ dom.card := Finset.card_image_le
          have hbad_sum : 96 ^ k * (bnbrs.biUnion badOf).card ≤ 24 ^ k * (H.chain k).card := by
            calc 96 ^ k * (bnbrs.biUnion badOf).card
                ≤ 96 ^ k * ∑ v ∈ bnbrs, (badOf v).card :=
                  Nat.mul_le_mul_left _ Finset.card_biUnion_le
              _ = ∑ v ∈ bnbrs, 96 ^ k * (badOf v).card := Finset.mul_sum _ _ _
              _ ≤ ∑ _v ∈ bnbrs, (H.chain k).card := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvdom : v ∈ dom := (Finset.mem_filter.mp hv).1
                  exact H.hchain_bad k hk (fJ v) (hJmem v hvdom)
              _ = bnbrs.card * (H.chain k).card := by simp
              _ ≤ 24 ^ k * (H.chain k).card :=
                  Nat.mul_le_mul_right _ hbnbrs_le
          have hforb_lt : forb.card < (H.chain k).card := by
            have hcap_k := hS_cap k hk
            have h4used : 4 * (used.card + 1) ≤ (H.chain k).card := by omega
            have hpow96_pos : 1 ≤ 96 ^ k := Nat.one_le_pow k 96 (by omega)
            have h4pow : 4 * 24 ^ k ≤ 96 ^ k := four_mul_pow_24_le_pow_96 k hk
            have hunion : forb.card ≤ used.card + (bnbrs.biUnion badOf).card :=
              Finset.card_union_le _ _
            have h1 : 4 * (96 ^ k * (used.card + 1)) ≤ 96 ^ k * (H.chain k).card := by nlinarith
            have h2 : 4 * (96 ^ k * (bnbrs.biUnion badOf).card) ≤ 96 ^ k * (H.chain k).card := by
              calc 4 * (96 ^ k * (bnbrs.biUnion badOf).card)
                  ≤ 4 * (24 ^ k * (H.chain k).card) := Nat.mul_le_mul_left 4 hbad_sum
                _ = (4 * 24 ^ k) * (H.chain k).card := by ring
                _ ≤ 96 ^ k * (H.chain k).card := Nat.mul_le_mul_right _ h4pow
            nlinarith
          have havail_pos : 0 < ((H.chain k) \ forb).card := by
            have hsub := Finset.card_sdiff_add_card_inter (H.chain k) forb
            have hinter : ((H.chain k) ∩ forb).card ≤ forb.card :=
              Finset.card_le_card Finset.inter_subset_right
            omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp havail_pos
          have hy_in : y ∈ H.chain k := (Finset.mem_sdiff.mp hy).1
          have hy_not_forb : y ∉ forb := (Finset.mem_sdiff.mp hy).2
          have hy_not_used : y ∉ used := fun h => hy_not_forb (Finset.mem_union_left _ h)
          have hy_not_bad : y ∉ bnbrs.biUnion badOf :=
            fun h => hy_not_forb (Finset.mem_union_right _ h)
          have hdom_eq : S (k + 1) ∪ insert u J = insert u dom := by
            ext x
            simp only [dom, Finset.mem_union, Finset.mem_insert]
            tauto
          refine ⟨Function.update fJ u y, ?_, ?_, ?_⟩
          · rw [hdom_eq]
            intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · rfl
            · exfalso
              rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hb hu_not_dom)] at hab
              exact hy_not_used (Finset.mem_image.mpr ⟨b, hb, hab.symm⟩)
            · exfalso
              rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu_not_dom), Function.update_self] at hab
              exact hy_not_used (Finset.mem_image.mpr ⟨a, ha, hab⟩)
            · rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu_not_dom),
                  Function.update_of_ne (ne_of_mem_of_not_mem hb hu_not_dom)] at hab
              exact hJinj ha hb hab
          · intro w hw
            rw [hdom_eq] at hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · simp [hy_in]
            · rw [Function.update_of_ne (ne_of_mem_of_not_mem hw' hu_not_dom)]
              exact hJmem w hw'
          · intro u₁ hu₁ u₂ hu₂ hbr
            rw [hdom_eq] at hu₁ hu₂
            rcases Finset.mem_insert.mp hu₁ with rfl | hu₁' <;>
              rcases Finset.mem_insert.mp hu₂ with rfl | hu₂'
            · exact (hbr.2.2.1 rfl).elim
            · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hu₂' hu_not_dom)]
              rw [isBad_symm]
              intro hbad
              apply hy_not_bad
              refine Finset.mem_biUnion.mpr ⟨u₂, Finset.mem_filter.mpr ⟨hu₂', hbr⟩, ?_⟩
              exact Finset.mem_filter.mpr ⟨hy_in, hbad⟩
            · rw [Function.update_of_ne (ne_of_mem_of_not_mem hu₁' hu_not_dom), Function.update_self]
              intro hbad
              apply hy_not_bad
              refine Finset.mem_biUnion.mpr
                ⟨u₁, Finset.mem_filter.mpr ⟨hu₁', bridgeAdj_symm G c hbr⟩, ?_⟩
              exact Finset.mem_filter.mpr ⟨hy_in, hbad⟩
            · rw [Function.update_of_ne (ne_of_mem_of_not_mem hu₁' hu_not_dom),
                  Function.update_of_ne (ne_of_mem_of_not_mem hu₂' hu_not_dom)]
              exact hJgood u₁ hu₁' u₂ hu₂' hbr
    obtain ⟨fL, hfLinj, hfLmem, hfLgood⟩ := hLayer_ext Layer (Finset.Subset.refl Layer)
    have hunion : S (k + 1) ∪ Layer = S k :=
      Finset.union_sdiff_of_subset (hS_anti k hk)
    rw [hunion] at hfLinj hfLmem hfLgood
    exact ⟨fL, hfLinj, hfLmem, hfLgood⟩
  -- Downward induction from m = K - 1 down to 0 (k = K - m)
  have hdown :
      ∀ m : ℕ, m ≤ K - 1 →
        ∃ f : V → Fin N,
          Set.InjOn f (S (K - m) : Set V) ∧
          (∀ u ∈ S (K - m), f u ∈ H.chain (K - m)) ∧
          (∀ u₁ ∈ S (K - m), ∀ u₂ ∈ S (K - m),
            bridgeAdj G c u₁ u₂ → ¬ isBad Γ n (f u₁) (f u₂)) := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨fun _ => w₀, ?_, ?_, ?_⟩
        · simp [hSK_empty, Set.InjOn]
        · simp [hSK_empty]
        · simp [hSK_empty]
    | succ m ih =>
        intro hm
        obtain ⟨f, hfinj, hfmem, hfgood⟩ := ih (by omega)
        have hk : 1 ≤ K - (m + 1) := by dsimp [K] at hm ⊢; omega
        have hsucc : K - m = (K - (m + 1)) + 1 := by omega
        rw [hsucc] at hfinj hfmem hfgood
        have hfmem' : ∀ u ∈ S ((K - (m + 1)) + 1), f u ∈ H.chain (K - (m + 1)) := fun u hu =>
          H.hchain_anti (K - (m + 1)) (hfmem u hu)
        exact hlayer_step (K - (m + 1)) hk f hfinj hfmem' hfgood
  have hK1 : K - (K - 1) = 1 := by dsimp [K]; omega
  obtain ⟨f₁, hf₁inj, hf₁mem, hf₁good⟩ := hdown (K - 1) (le_refl _)
  rw [hK1] at hf₁inj hf₁mem hf₁good
  -- Extend f₁ from S 1 to all of V₁ = S 1 ∪ (V₁ \ S 1) inside H.A₁
  have hf₁A₁ : ∀ u ∈ S 1, f₁ u ∈ H.A₁ := fun u hu =>
    H.chain_subset_A₁ 1 (hf₁mem u hu)
  let Rest₁ : Finset V := V₁ \ S 1
  have hrest_ext :
      ∀ (J : Finset V), J ⊆ Rest₁ →
        ∃ fJ : V → Fin N,
          Set.InjOn fJ ((S 1 ∪ J : Finset V) : Set V) ∧
          (∀ u ∈ S 1 ∪ J, fJ u ∈ H.A₁) ∧
          (∀ u ∈ S 1, fJ u = f₁ u) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨f₁, by simpa using hf₁inj, ?_, fun _ _ => rfl⟩
        intro u hu; exact hf₁A₁ u (by simpa using hu)
    | @insert u J huJ ih =>
        intro hJRest
        have huRest : u ∈ Rest₁ := hJRest (Finset.mem_insert_self u J)
        have hJsub : J ⊆ Rest₁ := le_trans (Finset.subset_insert u J) hJRest
        obtain ⟨fJ, hJinj, hJA₁, hJeq⟩ := ih hJsub
        have hu_not_S1 : u ∉ S 1 := (Finset.mem_sdiff.mp huRest).2
        have hu_not_dom : u ∉ S 1 ∪ J := by simp [Finset.mem_union, hu_not_S1, huJ]
        have hdom_lt : (S 1 ∪ J).card < H.A₁.card := by
          have h1 : (S 1 ∪ J).card < n := by
            rw [← hcardV]
            calc (S 1 ∪ J).card
                < (insert u (S 1 ∪ J)).card := by rw [Finset.card_insert_of_notMem hu_not_dom]; omega
              _ ≤ Finset.univ.card := Finset.card_le_univ _
          have := H.hA₁_lower
          omega
        let used : Finset (Fin N) := (S 1 ∪ J).image fJ
        have hused_lt : used.card < H.A₁.card := lt_of_le_of_lt Finset.card_image_le hdom_lt
        have havail : 0 < (H.A₁ \ used).card := by
          have hsub := Finset.card_sdiff_add_card_inter H.A₁ used
          have hinter : (H.A₁ ∩ used).card ≤ used.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp havail
        have hyA₁ : y ∈ H.A₁ := (Finset.mem_sdiff.mp hy).1
        have hy_not_used : y ∉ used := (Finset.mem_sdiff.mp hy).2
        have hdom_eq : S 1 ∪ insert u J = insert u (S 1 ∪ J) := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        refine ⟨Function.update fJ u y, ?_, ?_, ?_⟩
        · rw [hdom_eq]
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · rfl
          · exfalso
            rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hb hu_not_dom)] at hab
            exact hy_not_used (Finset.mem_image.mpr ⟨b, hb, hab.symm⟩)
          · exfalso
            rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu_not_dom), Function.update_self] at hab
            exact hy_not_used (Finset.mem_image.mpr ⟨a, ha, hab⟩)
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hu_not_dom),
                Function.update_of_ne (ne_of_mem_of_not_mem hb hu_not_dom)] at hab
            exact hJinj ha hb hab
        · intro w hw
          rw [hdom_eq] at hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · simp [hyA₁]
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem hw' hu_not_dom)]
            exact hJA₁ w hw'
        · intro w hw
          have hne : w ≠ u := fun h => hu_not_S1 (h ▸ hw)
          simp [Function.update_of_ne hne, hJeq w hw]
  obtain ⟨fV₁, hfV₁inj, hfV₁A₁, hfV₁eq⟩ := hrest_ext Rest₁ (Finset.Subset.refl Rest₁)
  have hunion₁ : S 1 ∪ Rest₁ = V₁ := Finset.union_sdiff_of_subset (hS_sub_V₁ 1)
  rw [hunion₁] at hfV₁inj hfV₁A₁
  have hindV₁ : ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₁ → G.Adj u v → Γ.Adj (fV₁ u) (fV₁ v) := by
    intro u v hu hv hadj
    have hcu : c u = 0 := (Finset.mem_filter.mp hu).2
    have hcv : c v = 0 := (Finset.mem_filter.mp hv).2
    exact (hc_prop hadj (hcu.trans hcv.symm)).elim
  refine ⟨⟨fV₁, hfV₁inj, hindV₁⟩, hfV₁A₁, ?_⟩
  intro u₁ hu₁ u₂ hu₂ hbr
  dsimp only
  have hu₁S1 : u₁ ∈ S 1 := by
    refine Finset.mem_filter.mpr ⟨hu₁, ?_⟩
    simp only [Nat.sub_self, pow_zero]
    unfold bridgeDeg
    refine Finset.card_pos.mpr ⟨u₂, Finset.mem_filter.mpr ⟨?_, hbr⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, (Finset.mem_filter.mp hu₂).2⟩
  have hu₂S1 : u₂ ∈ S 1 := by
    refine Finset.mem_filter.mpr ⟨hu₂, ?_⟩
    simp only [Nat.sub_self, pow_zero]
    unfold bridgeDeg
    refine Finset.card_pos.mpr ⟨u₁, Finset.mem_filter.mpr ⟨?_, bridgeAdj_symm G c hbr⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, (Finset.mem_filter.mp hu₁).2⟩
  rw [hfV₁eq u₁ hu₁S1, hfV₁eq u₂ hu₂S1]
  exact hf₁good u₁ hu₁S1 u₂ hu₂S1 hbr

/-!
### Stage 2: Greedy Placement of `V₂'` into `H.A₁`
-/

theorem stage2_embed_V2prime {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {N n : ℕ} (hn : 1 ≤ n) (hcardV : Fintype.card V = n)
    (c : V → Fin 3)
    (hc_prop : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
    (hc_deg2 : ∀ w : V, c w ≠ 0 → G.degree w ≤ 2)
    (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (H : DRCHierarchy Γ n)
    (p₁ : PartialCopy G Γ (Finset.univ.filter (fun v => c v = 0)))
    (hp₁A₁ : ∀ u ∈ Finset.univ.filter (fun v => c v = 0), p₁.toFun u ∈ H.A₁)
    (hp₁good : ∀ u₁ ∈ Finset.univ.filter (fun v => c v = 0),
      ∀ u₂ ∈ Finset.univ.filter (fun v => c v = 0),
      bridgeAdj G c u₁ u₂ → ¬ isBad Γ n (p₁.toFun u₁) (p₁.toFun u₂)) :
    let V₁ : Finset V := Finset.univ.filter (fun v => c v = 0)
    let V₂ : Finset V := Finset.univ.filter (fun v => c v = 1)
    let V₂' : Finset V := V₂.filter (fun v => ((G.neighborFinset v) ∩ V₁).card ≤ 1)
    let V₂_bridge : Finset V := V₂.filter (fun v => 2 ≤ ((G.neighborFinset v) ∩ V₁).card)
    let V₃ : Finset V := Finset.univ.filter (fun v => c v = 2)
    ∃ p₂ : PartialCopy G Γ (V₁ ∪ V₂'),
      (∀ u ∈ V₁ ∪ V₂', p₂.toFun u ∈ H.A₁) ∧
      (∀ z ∈ V₂_bridge ∪ V₃,
        ∀ u₁ ∈ (G.neighborFinset z) ∩ (V₁ ∪ V₂'),
        ∀ u₂ ∈ (G.neighborFinset z) ∩ (V₁ ∪ V₂'),
        u₁ ≠ u₂ → ¬ isBad Γ n (p₂.toFun u₁) (p₂.toFun u₂)) := by
  intro V₁ V₂ V₂' V₂_bridge V₃
  have hstep :
      ∀ (J : Finset V), J ⊆ V₂' →
        ∃ pJ : PartialCopy G Γ (V₁ ∪ J),
          (∀ u ∈ V₁ ∪ J, pJ.toFun u ∈ H.A₁) ∧
          (∀ z ∈ V₂_bridge ∪ V₃,
            ∀ u₁ ∈ (G.neighborFinset z) ∩ (V₁ ∪ J),
            ∀ u₂ ∈ (G.neighborFinset z) ∩ (V₁ ∪ J),
            u₁ ≠ u₂ → ¬ isBad Γ n (pJ.toFun u₁) (pJ.toFun u₂)) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨p₁.castDom (Finset.union_empty V₁).symm, ?_, ?_⟩
        · intro u hu
          rw [Finset.union_empty] at hu
          exact hp₁A₁ u hu
        · intro z hz u₁ hu₁ u₂ hu₂ hne
          simp only [Finset.union_empty, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
          have hcz : c z ≠ 0 := by
            rcases Finset.mem_union.mp hz with hz2 | hz3
            · have : c z = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).2
              rw [this]; decide
            · have : c z = 2 := (Finset.mem_filter.mp hz3).2
              rw [this]; decide
          have hcu₁ : c u₁ = 0 := (Finset.mem_filter.mp hu₁.2).2
          have hcu₂ : c u₂ = 0 := (Finset.mem_filter.mp hu₂.2).2
          exact hp₁good u₁ hu₁.2 u₂ hu₂.2 ⟨hcu₁, hcu₂, hne, z, hcz, hu₁.1, hu₂.1⟩
    | @insert v J hvJ ih =>
        intro hJV₂'
        have hvV₂' : v ∈ V₂' := hJV₂' (Finset.mem_insert_self v J)
        have hJsub : J ⊆ V₂' := le_trans (Finset.subset_insert v J) hJV₂'
        obtain ⟨pJ, hpJA₁, hpJready⟩ := ih hJsub
        let dom : Finset V := V₁ ∪ J
        have hvV₂ : v ∈ V₂ := (Finset.mem_filter.mp hvV₂').1
        have hcv : c v = 1 := (Finset.mem_filter.mp hvV₂).2
        have hv_not_V₁ : v ∉ V₁ := by
          intro h; have := (Finset.mem_filter.mp h).2; rw [hcv] at this; revert this; decide
        have hv_not_dom : v ∉ dom := by
          simp [dom, Finset.mem_union, hv_not_V₁, hvJ]
        -- v has no neighbours in J ⊆ V₂' ⊆ V₂
        have hv_no_J : ∀ w ∈ J, ¬ G.Adj v w := by
          intro w hw hadj
          have hcw : c w = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hJsub hw)).1).2
          exact hc_prop hadj (hcv.trans hcw.symm)
        -- Direct neighbours of v in dom lie in V₁ and have size ≤ 1
        let N₁ : Finset V := (G.neighborFinset v) ∩ V₁
        have hN₁_le1 : N₁.card ≤ 1 := (Finset.mem_filter.mp hvV₂').2
        -- Construct candidate pool Cand ⊆ H.A₁ with H.M < 24 * Cand.card
        have hCand_exists :
            ∃ Cand : Finset (Fin N),
              Cand ⊆ H.A₁ ∧
              H.M < 24 * Cand.card ∧
              (∀ y ∈ Cand, ∀ u ∈ dom, G.Adj v u → Γ.Adj y (pJ.toFun u)) := by
          rcases N₁.eq_empty_or_nonempty with hN₁empty | ⟨u₀, hu₀⟩
          · refine ⟨H.A₁, Finset.Subset.refl H.A₁, ?_, ?_⟩
            · have hA₁ne : H.A₁.Nonempty := Finset.card_pos.mp (by have := H.hA₁_lower; omega)
              obtain ⟨x₀, hx₀⟩ := hA₁ne
              have hint := H.hA₁_internal x₀ hx₀
              have hle := internalDeg_le_card Γ H.A₁ x₀
              omega
            · intro y _ u hu hadj
              rcases Finset.mem_union.mp hu with huV₁ | huJ
              · exfalso
                have : u ∈ N₁ := Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G v u).mpr hadj, huV₁⟩
                rw [hN₁empty] at this
                exact Finset.notMem_empty u this
              · exact (hv_no_J u huJ hadj).elim
          · have hN₁_eq : N₁ = {u₀} := by
              apply Finset.eq_singleton_iff_unique_mem.mpr
              refine ⟨hu₀, fun w hw => ?_⟩
              by_contra hne
              have h2 : ({w, u₀} : Finset V) ⊆ N₁ := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hw
                · rw [Finset.mem_singleton.mp hx']; exact hu₀
              have hcard2 : ({w, u₀} : Finset V).card = 2 := Finset.card_pair hne
              have := Finset.card_le_card h2
              omega
            have hu₀dom : u₀ ∈ dom := Finset.mem_union_left J (Finset.mem_inter.mp hu₀).2
            let Cand : Finset (Fin N) := H.A₁.filter (fun y => Γ.Adj (pJ.toFun u₀) y)
            refine ⟨Cand, Finset.filter_subset _ H.A₁, ?_, ?_⟩
            · exact H.hA₁_internal (pJ.toFun u₀) (hpJA₁ u₀ hu₀dom)
            · intro y hy u hu hadj
              rcases Finset.mem_union.mp hu with huV₁ | huJ
              · have huN₁ : u ∈ N₁ := Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G v u).mpr hadj, huV₁⟩
                rw [hN₁_eq, Finset.mem_singleton] at huN₁
                subst huN₁
                exact ((Finset.mem_filter.mp hy).2).symm
              · exact (hv_no_J u huJ hadj).elim
        obtain ⟨Cand, hCand_sub, hCand_size, hCand_adj⟩ := hCand_exists
        -- Link partners of v through V₂_bridge ∪ V₃ (only V₃ can be adjacent to v ∈ V₂)
        let W₃ : Finset V := (G.neighborFinset v) ∩ V₃
        have hW₃_le2 : W₃.card ≤ 2 := by
          have hcv0 : c v ≠ 0 := by rw [hcv]; decide
          calc W₃.card
              ≤ (G.neighborFinset v).card := Finset.card_le_card Finset.inter_subset_left
            _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree G v
            _ ≤ 2 := hc_deg2 v hcv0
        let linkNbrs : Finset V := W₃.biUnion (fun z => (G.neighborFinset z) ∩ dom)
        have hlink_le2 : linkNbrs.card ≤ 2 := by
          have hper_z : ∀ z ∈ W₃, ((G.neighborFinset z) ∩ dom).card ≤ 1 := by
            intro z hz
            have hzV₃ : z ∈ V₃ := (Finset.mem_inter.mp hz).2
            have hcz0 : c z ≠ 0 := by rw [(Finset.mem_filter.mp hzV₃).2]; decide
            have hdegz : (G.neighborFinset z).card ≤ 2 := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hc_deg2 z hcz0
            have hv_in_nz : v ∈ G.neighborFinset z := by
              have := (Finset.mem_inter.mp hz).1
              rw [SimpleGraph.mem_neighborFinset] at this ⊢
              exact this.symm
            have hsub_er : (G.neighborFinset z) ∩ dom ⊆ (G.neighborFinset z).erase v := by
              intro u hu
              refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hu).1⟩
              rintro rfl
              exact hv_not_dom (Finset.mem_inter.mp hu).2
            have her := Finset.card_erase_of_mem hv_in_nz
            have hle := Finset.card_le_card hsub_er
            omega
          calc linkNbrs.card
              ≤ ∑ z ∈ W₃, ((G.neighborFinset z) ∩ dom).card := Finset.card_biUnion_le
            _ ≤ ∑ _z ∈ W₃, 1 := Finset.sum_le_sum hper_z
            _ = W₃.card := by simp
            _ ≤ 2 := hW₃_le2
        let used : Finset (Fin N) := dom.image pJ.toFun
        let badOf : V → Finset (Fin N) :=
          fun u => H.A₁.filter (fun y => isBad Γ n (pJ.toFun u) y)
        let forb : Finset (Fin N) := used ∪ linkNbrs.biUnion badOf
        have hdom_lt_n : dom.card < n := by
          rw [← hcardV]
          calc dom.card
              < (insert v dom).card := by rw [Finset.card_insert_of_notMem hv_not_dom]; omega
            _ ≤ Finset.univ.card := Finset.card_le_univ _
        have hbad_1000 : 1000 * (linkNbrs.biUnion badOf).card ≤ 2 * H.M := by
          calc 1000 * (linkNbrs.biUnion badOf).card
              ≤ 1000 * ∑ u ∈ linkNbrs, (badOf u).card :=
                Nat.mul_le_mul_left 1000 Finset.card_biUnion_le
            _ = ∑ u ∈ linkNbrs, 1000 * (badOf u).card := Finset.mul_sum _ _ _
            _ ≤ ∑ _u ∈ linkNbrs, H.M := by
                refine Finset.sum_le_sum fun u hu => ?_
                obtain ⟨z, _, huz⟩ := Finset.mem_biUnion.mp hu
                have hudom : u ∈ dom := (Finset.mem_inter.mp huz).2
                exact H.hA₁_bad (pJ.toFun u) (hpJA₁ u hudom)
            _ = linkNbrs.card * H.M := by simp
            _ ≤ 2 * H.M := Nat.mul_le_mul_right H.M hlink_le2
        have hforb_lt : forb.card < Cand.card := by
          have hunion : forb.card ≤ used.card + (linkNbrs.biUnion badOf).card :=
            Finset.card_union_le _ _
          have hused_le : used.card ≤ dom.card := Finset.card_image_le
          have hM_low := H.hM_lower
          nlinarith
        have havail_pos : 0 < (Cand \ forb).card := by
          have hsub := Finset.card_sdiff_add_card_inter Cand forb
          have hinter : (Cand ∩ forb).card ≤ forb.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp havail_pos
        have hyCand : y ∈ Cand := (Finset.mem_sdiff.mp hy).1
        have hyA₁ : y ∈ H.A₁ := hCand_sub hyCand
        have hy_not_forb : y ∉ forb := (Finset.mem_sdiff.mp hy).2
        have hy_not_used : y ∉ used := fun h => hy_not_forb (Finset.mem_union_left _ h)
        have hy_not_bad : y ∉ linkNbrs.biUnion badOf :=
          fun h => hy_not_forb (Finset.mem_union_right _ h)
        have hfresh : ∀ u ∈ dom, y ≠ pJ.toFun u := by
          intro u hu heq
          exact hy_not_used (Finset.mem_image.mpr ⟨u, hu, heq.symm⟩)
        have hadj : ∀ u ∈ dom, G.Adj v u → Γ.Adj y (pJ.toFun u) :=
          hCand_adj y hyCand
        let pIns := pJ.insertVertex hv_not_dom y hfresh hadj
        have hdom_eq : insert v dom = V₁ ∪ insert v J := by
          ext x; simp only [dom, Finset.mem_insert, Finset.mem_union]; tauto
        refine ⟨pIns.castDom hdom_eq, ?_, ?_⟩
        · intro u hu
          rw [← hdom_eq] at hu
          simp only [PartialCopy.castDom_toFun]
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · simp [pIns, hyA₁]
          · rw [PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hu']
            exact hpJA₁ u hu'
        · intro z hz u₁ hu₁ u₂ hu₂ hne
          rw [← hdom_eq] at hu₁ hu₂
          simp only [PartialCopy.castDom_toFun]
          have hz_not_adj_v_of_bridge : z ∈ V₂_bridge → ¬ G.Adj z v := by
            intro hzb hadjz
            have hcz : c z = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hzb).1).2
            exact hc_prop hadjz (hcz.trans hcv.symm)
          have hlink_mem : ∀ u ∈ dom, G.Adj z v → G.Adj z u → u ∈ linkNbrs := by
            intro u hudom hzv hzu
            have hzV₃ : z ∈ V₃ := by
              rcases Finset.mem_union.mp hz with hzb | hz3
              · exact (hz_not_adj_v_of_bridge hzb hzv).elim
              · exact hz3
            have hzW₃ : z ∈ W₃ := Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G v z).mpr hzv.symm, hzV₃⟩
            exact Finset.mem_biUnion.mpr ⟨z, hzW₃,
              Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z u).mpr hzu, hudom⟩⟩
          have hu₁n : G.Adj z u₁ := (SimpleGraph.mem_neighborFinset G z u₁).mp (Finset.mem_inter.mp hu₁).1
          have hu₂n : G.Adj z u₂ := (SimpleGraph.mem_neighborFinset G z u₂).mp (Finset.mem_inter.mp hu₂).1
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hu₁).2 with rfl | hu₁' <;>
            rcases Finset.mem_insert.mp (Finset.mem_inter.mp hu₂).2 with rfl | hu₂'
          · exact (hne rfl).elim
          · simp only [pIns, PartialCopy.insertVertex_apply_self,
              PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hu₂']
            rw [isBad_symm]
            intro hbad
            apply hy_not_bad
            exact Finset.mem_biUnion.mpr
              ⟨u₂, hlink_mem u₂ hu₂' hu₁n hu₂n, Finset.mem_filter.mpr ⟨hyA₁, hbad⟩⟩
          · simp only [pIns, PartialCopy.insertVertex_apply_self,
              PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hu₁']
            intro hbad
            apply hy_not_bad
            exact Finset.mem_biUnion.mpr
              ⟨u₁, hlink_mem u₁ hu₁' hu₂n hu₁n, Finset.mem_filter.mpr ⟨hyA₁, hbad⟩⟩
          · simp only [pIns, PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hu₁',
              PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hu₂']
            exact hpJready z hz
              u₁ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu₁).1, hu₁'⟩)
              u₂ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu₂).1, hu₂'⟩)
              hne
  exact hstep V₂' (Finset.Subset.refl V₂')

/-!
### Stage 3: Greedy Completion of `V₂_bridge ∪ V₃` into `Fin N`
-/

theorem stage3_embed_rest {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {N n : ℕ} (_hn : 1 ≤ n) (hcardV : Fintype.card V = n) (hN : N = 524288 * n)
    (c : V → Fin 3)
    (hc_prop : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v)
    (hc_deg2 : ∀ w : V, c w ≠ 0 → G.degree w ≤ 2)
    (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj]
    (H : DRCHierarchy Γ n)
    (p₂ : PartialCopy G Γ
      ((Finset.univ.filter (fun v => c v = 0)) ∪
        ((Finset.univ.filter (fun v => c v = 1)).filter
          (fun v => ((G.neighborFinset v) ∩ (Finset.univ.filter (fun w => c w = 0))).card ≤ 1))))
    (hp₂A₁ : ∀ u ∈ (Finset.univ.filter (fun v => c v = 0)) ∪
        ((Finset.univ.filter (fun v => c v = 1)).filter
          (fun v => ((G.neighborFinset v) ∩ (Finset.univ.filter (fun w => c w = 0))).card ≤ 1)),
      p₂.toFun u ∈ H.A₁)
    (hp₂ready : ∀ z ∈ ((Finset.univ.filter (fun v => c v = 1)).filter
          (fun v => 2 ≤ ((G.neighborFinset v) ∩ (Finset.univ.filter (fun w => c w = 0))).card)) ∪
          (Finset.univ.filter (fun v => c v = 2)),
      ∀ u₁ ∈ (G.neighborFinset z) ∩ ((Finset.univ.filter (fun v => c v = 0)) ∪
          ((Finset.univ.filter (fun v => c v = 1)).filter
            (fun v => ((G.neighborFinset v) ∩ (Finset.univ.filter (fun w => c w = 0))).card ≤ 1))),
      ∀ u₂ ∈ (G.neighborFinset z) ∩ ((Finset.univ.filter (fun v => c v = 0)) ∪
          ((Finset.univ.filter (fun v => c v = 1)).filter
            (fun v => ((G.neighborFinset v) ∩ (Finset.univ.filter (fun w => c w = 0))).card ≤ 1))),
      u₁ ≠ u₂ → ¬ isBad Γ n (p₂.toFun u₁) (p₂.toFun u₂)) :
    G.IsContained Γ := by
  let V₁ : Finset V := Finset.univ.filter (fun v => c v = 0)
  let V₂ : Finset V := Finset.univ.filter (fun v => c v = 1)
  let V₂' : Finset V := V₂.filter (fun v => ((G.neighborFinset v) ∩ V₁).card ≤ 1)
  let V₂_bridge : Finset V := V₂.filter (fun v => 2 ≤ ((G.neighborFinset v) ∩ V₁).card)
  let V₃ : Finset V := Finset.univ.filter (fun v => c v = 2)
  let base : Finset V := V₁ ∪ V₂'
  let R₃ : Finset V := V₂_bridge ∪ V₃
  -- Every vertex in V₂_bridge has all its G-neighbours inside V₁
  have hbridge_nbrs : ∀ z ∈ V₂_bridge, G.neighborFinset z ⊆ V₁ := by
    intro z hz
    have hzV₂ : z ∈ V₂ := (Finset.mem_filter.mp hz).1
    have hcz0 : c z ≠ 0 := by rw [(Finset.mem_filter.mp hzV₂).2]; decide
    have hge2 : 2 ≤ ((G.neighborFinset z) ∩ V₁).card := (Finset.mem_filter.mp hz).2
    have hle2 : (G.neighborFinset z).card ≤ 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hc_deg2 z hcz0
    have heq : (G.neighborFinset z) ∩ V₁ = G.neighborFinset z :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_trans hle2 hge2)
    rw [← heq]
    exact Finset.inter_subset_right
  -- R₃ is an independent set in G
  have hindR₃ : ∀ z₁ ∈ R₃, ∀ z₂ ∈ R₃, ¬ G.Adj z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂ hadj
    rcases Finset.mem_union.mp hz₁ with hb₁ | h3₁ <;>
      rcases Finset.mem_union.mp hz₂ with hb₂ | h3₂
    · have c1 : c z₁ = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).2
      have c2 : c z₂ = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).2
      exact hc_prop hadj (c1.trans c2.symm)
    · have hz₂V₁ : z₂ ∈ V₁ := hbridge_nbrs z₁ hb₁
        ((SimpleGraph.mem_neighborFinset G z₁ z₂).mpr hadj)
      have c0 : c z₂ = 0 := (Finset.mem_filter.mp hz₂V₁).2
      have c2 : c z₂ = 2 := (Finset.mem_filter.mp h3₂).2
      have : (0 : Fin 3) = 2 := c0.symm.trans c2
      revert this; decide
    · have hz₁V₁ : z₁ ∈ V₁ := hbridge_nbrs z₂ hb₂
        ((SimpleGraph.mem_neighborFinset G z₂ z₁).mpr hadj.symm)
      have c0 : c z₁ = 0 := (Finset.mem_filter.mp hz₁V₁).2
      have c2 : c z₁ = 2 := (Finset.mem_filter.mp h3₁).2
      have : (0 : Fin 3) = 2 := c0.symm.trans c2
      revert this; decide
    · have c1 : c z₁ = 2 := (Finset.mem_filter.mp h3₁).2
      have c2 : c z₂ = 2 := (Finset.mem_filter.mp h3₂).2
      exact hc_prop hadj (c1.trans c2.symm)
  have hdisj_base_R₃ : Disjoint base R₃ := by
    rw [Finset.disjoint_left]
    intro v hvbase hvR₃
    rcases Finset.mem_union.mp hvbase with hv1 | hv2' <;>
      rcases Finset.mem_union.mp hvR₃ with hvb | hv3
    · have c0 : c v = 0 := (Finset.mem_filter.mp hv1).2
      have c1 : c v = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hvb).1).2
      have : (0 : Fin 3) = 1 := c0.symm.trans c1
      revert this; decide
    · have c0 : c v = 0 := (Finset.mem_filter.mp hv1).2
      have c2 : c v = 2 := (Finset.mem_filter.mp hv3).2
      have : (0 : Fin 3) = 2 := c0.symm.trans c2
      revert this; decide
    · have hle1 : ((G.neighborFinset v) ∩ V₁).card ≤ 1 := (Finset.mem_filter.mp hv2').2
      have hge2 : 2 ≤ ((G.neighborFinset v) ∩ V₁).card := (Finset.mem_filter.mp hvb).2
      omega
    · have c1 : c v = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv2').1).2
      have c2 : c v = 2 := (Finset.mem_filter.mp hv3).2
      have : (1 : Fin 3) = 2 := c1.symm.trans c2
      revert this; decide
  have hstep :
      ∀ (K : Finset V), K ⊆ R₃ →
        ∃ pK : PartialCopy G Γ (base ∪ K),
          ∀ u ∈ base, pK.toFun u = p₂.toFun u := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨p₂.castDom (Finset.union_empty base).symm, fun _ _ => rfl⟩
    | @insert z K hzK ih =>
        intro hKR₃
        have hzR₃ : z ∈ R₃ := hKR₃ (Finset.mem_insert_self z K)
        have hKsub : K ⊆ R₃ := le_trans (Finset.subset_insert z K) hKR₃
        obtain ⟨pK, hpKeq⟩ := ih hKsub
        have hz_not_base : z ∉ base := Finset.disjoint_right.mp hdisj_base_R₃ hzR₃
        have hz_not_dom : z ∉ base ∪ K := by simp [Finset.mem_union, hz_not_base, hzK]
        let T : Finset V := (G.neighborFinset z) ∩ base
        have hcz0 : c z ≠ 0 := by
          rcases Finset.mem_union.mp hzR₃ with hzb | hz3
          · rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hzb).1).2]; decide
          · rw [(Finset.mem_filter.mp hz3).2]; decide
        have hT_le2 : T.card ≤ 2 := by
          calc T.card
              ≤ (G.neighborFinset z).card := Finset.card_le_card Finset.inter_subset_left
            _ = G.degree z := SimpleGraph.card_neighborFinset_eq_degree G z
            _ ≤ 2 := hc_deg2 z hcz0
        -- Build candidate Pool ⊆ Finset.univ with n ≤ Pool.card
        have hPool_exists :
            ∃ Pool : Finset (Fin N),
              n ≤ Pool.card ∧
              (∀ y ∈ Pool, ∀ u ∈ T, Γ.Adj y (p₂.toFun u)) := by
          rcases T.eq_empty_or_nonempty with hT0 | ⟨u₁, hu₁⟩
          · refine ⟨Finset.univ, ?_, ?_⟩
            · simp only [Finset.card_univ, Fintype.card_fin]; omega
            · intro y _ u hu; rw [hT0] at hu; exact (Finset.notMem_empty u hu).elim
          · rcases (T.erase u₁).eq_empty_or_nonempty with hT1 | ⟨u₂, hu₂⟩
            · refine ⟨Γ.neighborFinset (p₂.toFun u₁), ?_, ?_⟩
              · rw [SimpleGraph.card_neighborFinset_eq_degree]
                exact H.hA₁_deg (p₂.toFun u₁) (hp₂A₁ u₁ (Finset.mem_inter.mp hu₁).2)
              · intro y hy u hu
                by_cases huu₁ : u = u₁
                · subst huu₁
                  exact ((SimpleGraph.mem_neighborFinset Γ (p₂.toFun u) y).mp hy).symm
                · exfalso
                  have : u ∈ T.erase u₁ := Finset.mem_erase.mpr ⟨huu₁, hu⟩
                  rw [hT1] at this
                  exact Finset.notMem_empty u this
            · have hu₂ne : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂).1
              have hu₂T : u₂ ∈ T := (Finset.mem_erase.mp hu₂).2
              let Pool : Finset (Fin N) :=
                (Γ.neighborFinset (p₂.toFun u₁)) ∩ (Γ.neighborFinset (p₂.toFun u₂))
              refine ⟨Pool, ?_, ?_⟩
              · have hnotbad := hp₂ready z hzR₃ u₁ hu₁ u₂ hu₂T hu₂ne.symm
                unfold isBad at hnotbad
                dsimp [Pool]
                omega
              · intro y hy u hu
                by_cases huu₁ : u = u₁
                · subst huu₁
                  exact ((SimpleGraph.mem_neighborFinset Γ (p₂.toFun u) y).mp
                    (Finset.mem_inter.mp hy).1).symm
                · by_cases huu₂ : u = u₂
                  · subst huu₂
                    exact ((SimpleGraph.mem_neighborFinset Γ (p₂.toFun u) y).mp
                      (Finset.mem_inter.mp hy).2).symm
                  · exfalso
                    have hmem2 : u ∈ (T.erase u₁).erase u₂ :=
                      Finset.mem_erase.mpr ⟨huu₂, Finset.mem_erase.mpr ⟨huu₁, hu⟩⟩
                    have hpos2 : 1 ≤ ((T.erase u₁).erase u₂).card :=
                      Finset.card_pos.mpr ⟨u, hmem2⟩
                    have hc1 := Finset.card_erase_of_mem hu₁
                    have hc2 := Finset.card_erase_of_mem hu₂
                    omega
        obtain ⟨Pool, hPool_card, hPool_adj⟩ := hPool_exists
        let used : Finset (Fin N) := (base ∪ K).image pK.toFun
        have hdom_lt_n : (base ∪ K).card < n := by
          rw [← hcardV]
          calc (base ∪ K).card
              < (insert z (base ∪ K)).card := by rw [Finset.card_insert_of_notMem hz_not_dom]; omega
            _ ≤ Finset.univ.card := Finset.card_le_univ _
        have hused_lt : used.card < Pool.card :=
          lt_of_le_of_lt Finset.card_image_le (lt_of_lt_of_le hdom_lt_n hPool_card)
        have havail : 0 < (Pool \ used).card := by
          have hsub := Finset.card_sdiff_add_card_inter Pool used
          have hinter : (Pool ∩ used).card ≤ used.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp havail
        have hyPool : y ∈ Pool := (Finset.mem_sdiff.mp hy).1
        have hy_not_used : y ∉ used := (Finset.mem_sdiff.mp hy).2
        have hfresh : ∀ u ∈ base ∪ K, y ≠ pK.toFun u := by
          intro u hu heq
          exact hy_not_used (Finset.mem_image.mpr ⟨u, hu, heq.symm⟩)
        have hadj : ∀ u ∈ base ∪ K, G.Adj z u → Γ.Adj y (pK.toFun u) := by
          intro u hu hadj
          rcases Finset.mem_union.mp hu with hubase | huK
          · rw [hpKeq u hubase]
            exact hPool_adj y hyPool u
              (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z u).mpr hadj, hubase⟩)
          · exact (hindR₃ z hzR₃ u (hKsub huK) hadj).elim
        let pIns := pK.insertVertex hz_not_dom y hfresh hadj
        have hdom_eq : insert z (base ∪ K) = base ∪ insert z K := by
          ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
        refine ⟨pIns.castDom hdom_eq, ?_⟩
        intro u hubase
        simp only [PartialCopy.castDom_toFun]
        have hu' : u ∈ base ∪ K := Finset.mem_union_left K hubase
        rw [PartialCopy.insertVertex_apply_of_mem _ _ _ _ _ hu']
        exact hpKeq u hubase
  obtain ⟨pFull, _⟩ := hstep R₃ (Finset.Subset.refl R₃)
  have huniv : base ∪ R₃ = Finset.univ := by
    ext v
    simp only [base, R₃, V₁, V₂', V₂_bridge, V₂, V₃, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    have hval : (c v).val < 3 := (c v).isLt
    have h0 : c v = 0 ↔ (c v).val = 0 := Fin.ext_iff
    have h1 : c v = 1 ↔ (c v).val = 1 := Fin.ext_iff
    have h2 : c v = 2 ↔ (c v).val = 2 := Fin.ext_iff
    rw [h0, h1, h2]
    omega
  exact (pFull.castDom huniv).toIsContained

/-!
### Main Assembly: Quantitative Explicit Linear Bound (`C = 524288`) & Erdős Problem #800
-/

/-- **Quantitative Explicit-Constant Linear Ramsey Bound (`R(G) ≤ 524288 * n`):**
Every `n`-vertex simple graph `G` with no two adjacent vertices of degree `≥ 3` satisfies
`diagonalGraphRamsey G ≤ 524288 * n` (where `524288 = 2 ^ 19` is derived by this formalization's
quantitative implementation of Alon's 1994 method). -/
theorem alon_1994_explicit :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      diagonalGraphRamsey G ≤ 524288 * n := by
  intro n V _ G _ hcardV hno3
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [diagonalGraphRamsey_eq_zero_of_card_eq_zero G hcardV]
  · have hn1 : 1 ≤ n := hn_pos
    let N : ℕ := 524288 * n
    apply diagonalGraphRamsey_le_of_forall G N
    intro R
    have hN2 : 2 ≤ N := by dsimp [N]; omega
    obtain ⟨Γ, _, Vstar, hΓchoice, hVstar_card, hVstar_deg⟩ :=
      exists_majority_color_high_degree_pool hN2 R
    have hdichot : G.IsContained Γ ∨ G.IsContained Γᶜ := by
      by_cases hcompl : G.IsContained Γᶜ
      · exact Or.inr hcompl
      · left
        let H : DRCHierarchy Γ n :=
          buildDRCHierarchy G hno3 hn1 hcardV rfl Γ Vstar hVstar_card hVstar_deg hcompl
        obtain ⟨c, hc_prop, hc_deg2⟩ := exists_three_coloring_erdos800 G hno3
        obtain ⟨p₁, hp₁A₁, hp₁good⟩ :=
          stage1_embed_V1 G hn1 hcardV rfl c hc_prop hc_deg2 Γ H
        obtain ⟨p₂, hp₂A₁, hp₂ready⟩ :=
          stage2_embed_V2prime G hn1 hcardV c hc_prop hc_deg2 Γ H p₁ hp₁A₁ hp₁good
        exact stage3_embed_rest G hn1 hcardV rfl c hc_prop hc_deg2 Γ H p₂ hp₂A₁ hp₂ready
    rcases hΓchoice with rfl | rfl
    · exact hdichot
    · rcases hdichot with h1 | h2
      · exact Or.inr h1
      · rw [compl_compl] at h2
        exact Or.inl h2

/-- **Erdős Problem #800 (Burr–Erdős 1975 / Alon 1994):**
There exists an absolute constant `C > 0` such that every `n`-vertex simple graph `G` with no two
adjacent vertices of degree `≥ 3` satisfies `(diagonalGraphRamsey G : ℝ) ≤ C * n`. -/
theorem erdos_800 :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      (diagonalGraphRamsey G : ℝ) ≤ C * n := by
  refine ⟨(524288 : ℝ), by norm_num, ?_⟩
  intro n V _ G _ hcardV hno3
  have hnat := alon_1994_explicit n V G hcardV hno3
  exact_mod_cast hnat

/-- **Erdős Problem #800 (`multicolourRamsey G 2` Formulation):**
There exists an absolute constant `C > 0` such that every `n`-vertex simple graph `G` with no two
adjacent vertices of degree `≥ 3` satisfies `(multicolourRamsey G 2 : ℝ) ≤ C * n`. -/
theorem erdos_800_multicolour_two :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      (multicolourRamsey G 2 : ℝ) ≤ C * n := by
  obtain ⟨C, hCpos, hC⟩ := erdos_800
  refine ⟨C, hCpos, ?_⟩
  intro n V _ G _ hcardV hno3
  rw [← diagonalGraphRamsey_eq_multicolourRamsey_two V G]
  exact hC n V G hcardV hno3

end Erdos800
