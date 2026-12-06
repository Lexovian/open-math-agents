import OMAStatements.S_mo_260997
import Mathlib

open scoped Kronecker Matrix

theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  let π : G → Matrix ((I × J) × K) ((I × J) × K) ℂ := fun g => (ρ g ⊗ₖ τ g) ⊗ₖ υ g
  have hπ_mul : ∀ g h : G, π (g * h) = π g * π h := by
    intro g h
    simp only [π, map_mul, Matrix.mul_kronecker_mul]
  let P : Matrix ((I × J) × K) ((I × J) × K) ℂ := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, π g
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hπP : ∀ g : G, π g * P = P := by
    intro g
    dsimp only [P]
    rw [Matrix.mul_smul, Finset.mul_sum]
    congr 1
    calc ∑ h : G, π g * π h = ∑ h : G, π (g * h) :=
            Finset.sum_congr rfl fun h _ => (hπ_mul g h).symm
      _ = ∑ h : G, π h := Equiv.sum_comp (Equiv.mulLeft g) π
  have hPP : P * P = P := by
    conv_lhs => dsimp only [P]
    rw [Matrix.smul_mul, Finset.sum_mul]
    have hsum : (∑ g : G, π g * P) = (Fintype.card G : ℂ) • P := by
      calc (∑ g : G, π g * P) = ∑ _g : G, P := Finset.sum_congr rfl fun g _ => hπP g
        _ = (Fintype.card G : ℕ) • P := by simp
        _ = (Fintype.card G : ℂ) • P := by rw [← Nat.cast_smul_eq_nsmul ℂ]
    rw [hsum, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  refine ⟨P, ?_, hPP, ?_⟩
  · intro v
    constructor
    · rintro ⟨w, rfl⟩ g
      change π g *ᵥ (P *ᵥ w) = P *ᵥ w
      rw [Matrix.mulVec_mulVec, hπP g]
    · intro hv
      refine ⟨v, ?_⟩
      dsimp only [P]
      rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
      have hsum : (∑ g : G, π g *ᵥ v) = (Fintype.card G : ℂ) • v := by
        calc (∑ g : G, π g *ᵥ v) = ∑ _g : G, v := Finset.sum_congr rfl fun g _ => hv g
          _ = (Fintype.card G : ℕ) • v := by simp
          _ = (Fintype.card G : ℂ) • v := by rw [← Nat.cast_smul_eq_nsmul ℂ]
      rw [hsum, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro h k
    dsimp only [P]
    rw [Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have hmul : π g * ((1 ⊗ₖ τ h) ⊗ₖ υ k) = (ρ g ⊗ₖ τ (g * h)) ⊗ₖ υ (g * k) := by
      dsimp only [π]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, map_mul, map_mul]
    rw [hmul, Matrix.trace_kronecker, Matrix.trace_kronecker]
