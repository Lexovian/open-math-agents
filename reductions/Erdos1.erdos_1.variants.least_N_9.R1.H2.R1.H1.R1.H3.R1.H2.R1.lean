import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H3_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H3.R1.H2 (largest element 153)
along the second-largest element into 143..149, 150, 151, and 152. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-- Largest element 153, second-largest 143 through 149. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 153 ≤ a → a ≤ 153 → 143 ≤ b → b ≤ 149 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Largest element 153, second-largest 150. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 153 ≤ a → a ≤ 153 → 150 ≤ b → b ≤ 150 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Largest element 153, second-largest 151. -/
def H3 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 153 ≤ a → a ≤ 153 → 151 ≤ b → b ≤ 151 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Largest element 153, second-largest 152. -/
def H4 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 153 ≤ a → a ≤ 153 → 152 ≤ b → b ≤ 152 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 a b C ha1 ha2 hb1 hb2 hba hC hsub hx hsq hsum
  by_cases c1 : b ≤ 149
  · exact h1 a b C ha1 ha2 hb1 c1 hba hC hsub hx hsq hsum
  by_cases c2 : b ≤ 150
  · exact h2 a b C ha1 ha2 (by omega) c2 hba hC hsub hx hsq hsum
  by_cases c3 : b ≤ 151
  · exact h3 a b C ha1 ha2 (by omega) c3 hba hC hsub hx hsq hsum
  · exact h4 a b C ha1 ha2 (by omega) hb2 hba hC hsub hx hsq hsum

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H3_R1_H2_R1
