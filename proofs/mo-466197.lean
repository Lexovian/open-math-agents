import OMAStatements.S_mo_466197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466197.main := by
  intro k A _ _ _ d a ha s hs
  let f := MvPolynomial.aeval (R := k) a
  let _ : Algebra (MvPolynomial (Fin d) k) A := f.toRingHom.toAlgebra
  have hinj : Function.Injective f := ha
  constructor
  · rintro ⟨_, hfin⟩ x _
    exact Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) k) x
  · intro hint
    refine ⟨hinj, ?_⟩
    have hadj : Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin k (s : Set A) := by rw [hs]; trivial
      refine Algebra.adjoin_induction (p := fun y _ => y ∈ Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A))
        (fun y hy => Algebra.subset_adjoin hy)
        (fun r => ?_)
        (fun _ _ _ _ hx hy => Subalgebra.add_mem _ hx hy)
        (fun _ _ _ _ hx hy => Subalgebra.mul_mem _ hx hy)
        hx
      have hr : algebraMap k A r = algebraMap (MvPolynomial (Fin d) k) A (MvPolynomial.C r) := by
        change algebraMap k A r = f (MvPolynomial.C r)
        simp [f]
      rw [hr]
      exact Subalgebra.algebraMap_mem _ _
    have hfg : (Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A)).toSubmodule.FG :=
      fg_adjoin_of_finite s.finite_toSet hint
    have htop : (⊤ : Subalgebra (MvPolynomial (Fin d) k) A).toSubmodule = ⊤ := by
      ext x; simp
    rw [hadj, htop] at hfg
    exact ⟨hfg⟩
