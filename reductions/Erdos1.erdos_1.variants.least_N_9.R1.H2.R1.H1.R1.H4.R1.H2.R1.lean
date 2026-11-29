import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H4.R1.H2 (largest element 155)
along the second-largest element into four balanced slices. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-- Largest element 155, second-largest 143 through 150. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 155 ≤ a → a ≤ 155 → 143 ≤ b → b ≤ 150 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Largest element 155, second-largest 151 through 152. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 155 ≤ a → a ≤ 155 → 151 ≤ b → b ≤ 152 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Largest element 155, second-largest 153. -/
def H3 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 155 ≤ a → a ≤ 155 → 153 ≤ b → b ≤ 153 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Largest element 155, second-largest 154. -/
def H4 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 155 ≤ a → a ≤ 155 → 154 ≤ b → b ≤ 154 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 a b C ha1 ha2 hb1 hb2 hba hC hsub hx hsq hsum
  by_cases c1 : b ≤ 150
  · exact h1 a b C ha1 ha2 hb1 c1 hba hC hsub hx hsq hsum
  by_cases c2 : b ≤ 152
  · exact h2 a b C ha1 ha2 (by omega) c2 hba hC hsub hx hsq hsum
  by_cases c3 : b ≤ 153
  · exact h3 a b C ha1 ha2 (by omega) c3 hba hC hsub hx hsq hsum
  · exact h4 a b C ha1 ha2 (by omega) hb2 hba hC hsub hx hsq hsum

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H2_R1
