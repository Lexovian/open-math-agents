import OMAStatements.S_mo_89044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_89044.main := by
  dsimp only
  set c : ℝ := 1 / Real.sqrt 2
  have hdu : ∀ x : ℝ, HasDerivAt (fun t : ℝ => c / Real.cosh t) (-c * Real.sinh x / Real.cosh x ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun _ : ℝ => c) 0 x := hasDerivAt_const x c
    have h2 : HasDerivAt Real.cosh (Real.sinh x) x := Real.hasDerivAt_cosh x
    have hne : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
    have hd := h1.div h2 hne
    have heq : (0 * Real.cosh x - c * Real.sinh x) / Real.cosh x ^ 2 = -c * Real.sinh x / Real.cosh x ^ 2 := by
      ring
    rwa [heq] at hd
  have hdu_eq : deriv (fun t : ℝ => c / Real.cosh t) = fun x => -c * Real.sinh x / Real.cosh x ^ 2 := by
    funext x
    exact (hdu x).deriv
  have hddu : HasDerivAt (deriv (fun t : ℝ => c / Real.cosh t)) (-c) 0 := by
    rw [hdu_eq]
    have hnum : HasDerivAt (fun x : ℝ => -c * Real.sinh x) (-c * Real.cosh 0) 0 :=
      (Real.hasDerivAt_sinh 0).const_mul (-c)
    have hden : HasDerivAt (fun x : ℝ => Real.cosh x ^ 2) (2 * Real.cosh 0 ^ 1 * Real.sinh 0) 0 :=
      (Real.hasDerivAt_cosh 0).pow 2
    have hne : Real.cosh 0 ^ 2 ≠ 0 := by simp
    have hd := hnum.div hden hne
    have heq : (-c * Real.cosh 0 * Real.cosh 0 ^ 2 - -c * Real.sinh 0 * (2 * Real.cosh 0 ^ 1 * Real.sinh 0)) /
        (Real.cosh 0 ^ 2) ^ 2 = -c := by
      simp [Real.cosh_zero, Real.sinh_zero]
    rwa [heq] at hd
  have hd2 : deriv (deriv (fun t : ℝ => c / Real.cosh t)) 0 = -c := hddu.deriv
  rw [hd2, Real.cosh_zero, div_one]
  have hc_pos : 0 < c := by
    dsimp only [c]
    positivity
  have hc_sq : c ^ 2 = 1 / 2 := by
    dsimp only [c]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hc_cube : c ^ 3 = c / 2 := by
    calc
      c ^ 3 = c * c ^ 2 := by ring
      _ = c * (1 / 2) := by rw [hc_sq]
      _ = c / 2 := by ring
  rw [hc_cube]
  linarith
