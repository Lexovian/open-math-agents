import OMAStatements.S_mo_342035
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342035.main := by
  intro G _ _ H _ _
  classical
  have : Fintype G := Fintype.ofFinite G
  let P : Finset (Finset G) :=
    Finset.univ.powerset.filter fun S =>
      2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G))
  have hempty : (∅ : Finset G) ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and,
      Finset.card_empty, pow_zero]
    exact Nat.card_pos
  obtain ⟨S, hSP, hSmax⟩ := Finset.exists_max_image P Finset.card ⟨∅, hempty⟩
  have hSbound : 2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G)) :=
    (Finset.mem_filter.mp hSP).2
  have hSgen : Subgroup.closure (S : Set G) = ⊤ := by
    by_contra hne
    have hlt : Subgroup.closure (S : Set G) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨g, _, hg⟩ := SetLike.exists_of_lt hlt
    have hgS : g ∉ S := fun h => hg (Subgroup.subset_closure h)
    let S' : Finset G := insert g S
    let K : Subgroup G := Subgroup.closure (S : Set G)
    let K' : Subgroup G := Subgroup.closure (S' : Set G)
    have hKK' : K ≤ K' := Subgroup.closure_mono (by simp [S'])
    have hgK' : g ∈ K' := Subgroup.subset_closure (by simp [S'])
    have hKlt : K < K' := lt_of_le_of_ne hKK' (fun heq => hg (show g ∈ K from heq ▸ hgK'))
    have hcard_lt : Nat.card K < Nat.card K' := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_not_surjective (Subgroup.inclusion hKK')
        (Subgroup.inclusion_injective hKK') fun hsurj => by
          obtain ⟨⟨y, hyK⟩, hy⟩ := hsurj ⟨g, hgK'⟩
          have hyeq : y = g := congrArg Subtype.val hy
          exact hg (hyeq ▸ hyK)
    have hdvd : Nat.card K ∣ Nat.card K' := Subgroup.card_dvd_of_le hKK'
    obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by
      by_contra hqlt
      have hq1 : q ≤ 1 := by omega
      have hle : Nat.card K' ≤ Nat.card K := by
        calc Nat.card K' = Nat.card K * q := hq
          _ ≤ Nat.card K * 1 := Nat.mul_le_mul_left _ hq1
          _ = Nat.card K := mul_one _
      omega
    have hS'bound : 2 ^ S'.card ≤ Nat.card K' := by
      rw [Finset.card_insert_of_notMem hgS, pow_succ', hq]
      calc 2 * 2 ^ S.card ≤ 2 * Nat.card K := Nat.mul_le_mul_left 2 hSbound
        _ = Nat.card K * 2 := mul_comm _ _
        _ ≤ Nat.card K * q := Nat.mul_le_mul_left _ hq2
    have hS'P : S' ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact hS'bound
    have hle := hSmax S' hS'P
    rw [Finset.card_insert_of_notMem hgS] at hle
    omega
  have hlog : S.card ≤ Nat.log 2 (Nat.card G) := by
    have htop_card : Nat.card (⊤ : Subgroup G) = Nat.card G :=
      Nat.card_congr Subgroup.topEquiv.toEquiv
    have hpow : 2 ^ S.card ≤ Nat.card G := by
      rw [← htop_card, ← hSgen]
      exact hSbound
    exact Nat.le_log_of_pow_le (by norm_num) hpow
  refine ⟨S, hlog, fun f => ?_⟩
  constructor
  · intro hf
    refine ⟨?_, fun x s _ => hf x s⟩
    have h1 : f 1 * f 1 = f 1 * 1 := by rw [← hf 1 1, mul_one, mul_one]
    exact mul_left_cancel h1
  · rintro ⟨hf1, hfS⟩
    let K : Subgroup G :=
      { carrier := {y : G | ∀ x : G, f (x * y) = f x * f y}
        one_mem' := fun x => by simp [hf1]
        mul_mem' := fun {y z} hy hz x => by
          rw [← mul_assoc, hz (x * y), hy x, mul_assoc, ← hz y]
        inv_mem' := fun {y} hy x => by
          have hinv : f y⁻¹ = (f y)⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [← hy y⁻¹, inv_mul_cancel, hf1]
          have hmul : f (x * y⁻¹) * f y = f x := by
            rw [← hy (x * y⁻¹), mul_assoc, inv_mul_cancel, mul_one]
          rw [hinv, ← hmul, mul_inv_cancel_right] }
    have hSK : (S : Set G) ⊆ (K : Set G) := fun s hs x => hfS x s hs
    have htop : (⊤ : Subgroup G) ≤ K := hSgen ▸ (Subgroup.closure_le K).mpr hSK
    intro x y
    exact htop (Subgroup.mem_top y) x
