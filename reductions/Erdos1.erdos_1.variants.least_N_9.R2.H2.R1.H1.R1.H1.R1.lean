import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H1.R1.H1 (exact maximum 152)
into two balanced slices by second-largest element (at most 149 vs 150..151). -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1

open Finset

/-- Nine-element candidates of exact maximum 152 with all other elements at most 149. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → (∀ y ∈ A.erase 152, y ≤ 149) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 152 with second-largest element 150 or 151. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → (∃ y ∈ A.erase 152, 150 ≤ y) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 A hA hm hc hsq hsum htwo
  by_cases hb : ∃ y ∈ A.erase 152, 150 ≤ y
  · exact h2 A hA hm hb hc hsq hsum htwo
  · refine h1 A hA hm (fun y hy => ?_) hc hsq hsum htwo
    by_contra hgt; exact hb ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1
