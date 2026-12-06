import OMAStatements.S_mo_396623
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by
  intro E _ _ _ f g φ D x t hφ0 hφD hDinv hx hint
  let F : ℝ → E := fun s => φ (x s, t - s)
  have hFderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt F (D (x s, t - s) (g (x s), 0)) s := by
    intro s hs
    have hp : HasDerivAt (fun r : ℝ => (x r, t - r)) (f (x s) + g (x s), -1) s :=
      (hx s hs).prodMk ((hasDerivAt_id s).const_sub t)
    have hcomp : HasDerivAt F (D (x s, t - s) (f (x s) + g (x s), -1)) s :=
      (hφD (x s, t - s)).comp_hasDerivAt s hp
    have hval : D (x s, t - s) (f (x s) + g (x s), -1) = D (x s, t - s) (g (x s), 0) := by
      have hsplit : ((f (x s) + g (x s), (-1 : ℝ)) : E × ℝ) =
          (f (x s), 0) + (g (x s), 0) - (0, 1) := by
        ext <;> simp
      rw [hsplit, map_sub, map_add, hDinv (x s) (t - s)]
      abel
    exact hval ▸ hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hint
  have hFt : F t = x t := by simp [F, hφ0]
  have hF0 : F 0 = φ (x 0, t) := by simp [F]
  rw [hFt, hF0] at hftc
  rw [hftc, add_sub_cancel]
