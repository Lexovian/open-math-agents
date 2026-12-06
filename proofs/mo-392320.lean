import OMAStatements.S_mo_392320
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hfdeg hgdeg hg
  have : Fact (Irreducible g) := ⟨hg⟩
  have hf_ne : f ≠ 0 := by
    intro h0; simp [h0] at hfdeg
  have hf_map_deg : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ (AdjoinRoot g))), hfdeg]
  have hf_map_not_unit : ¬ IsUnit (f.map (algebraMap ℚ (AdjoinRoot g))) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  constructor
  · intro hred
    by_cases hf : Irreducible f
    · right
      have : Fact (Irreducible f) := ⟨hf⟩
      have hroot_exists : ∃ α : AdjoinRoot g, aeval α f = 0 := by
        rw [irreducible_iff] at hred
        push Not at hred
        obtain ⟨a, b, hab, ha, hb⟩ := hred hf_map_not_unit
        have ha_ne : a ≠ 0 := by
          intro h0; subst h0; simp at hab
          have : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree = 0 := by rw [hab]; simp
          omega
        have hb_ne : b ≠ 0 := by
          intro h0; subst h0; simp at hab
          have : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree = 0 := by rw [hab]; simp
          omega
        have hdeg_add : a.natDegree + b.natDegree = 3 := by
          rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab]
          exact hf_map_deg
        have ha_pos : 0 < a.natDegree := by
          by_contra h0
          have hd0 : a.natDegree = 0 := by omega
          exact ha (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (Polynomial.degree_eq_natDegree ha_ne |>.trans (by simp [hd0])))
        have hb_pos : 0 < b.natDegree := by
          by_contra h0
          have hd0 : b.natDegree = 0 := by omega
          exact hb (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (Polynomial.degree_eq_natDegree hb_ne |>.trans (by simp [hd0])))
        have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        have get_root : ∀ p : (AdjoinRoot g)[X], p.natDegree = 1 →
            p ∣ f.map (algebraMap ℚ (AdjoinRoot g)) → ∃ α : AdjoinRoot g, aeval α f = 0 := by
          intro p hp hdvd
          let α : AdjoinRoot g := -(p.coeff 0) / p.coeff 1
          have hp_ne : p ≠ 0 := by
            intro h0
            rw [h0, Polynomial.natDegree_zero] at hp
            exact Nat.zero_ne_one hp
          have hp1 : p.coeff 1 ≠ 0 := by
            have hlc := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
            rw [Polynomial.leadingCoeff, hp] at hlc
            exact hlc
          have hp_eval : p.eval α = 0 := by
            have hp_eq := Polynomial.eq_X_add_C_of_degree_le_one
              (Polynomial.degree_le_of_natDegree_le (le_of_eq hp))
            rw [hp_eq]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, α]
            field_simp [hp1]
            ring
          refine ⟨α, ?_⟩
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, Polynomial.eval_mul, hp_eval, zero_mul]
        rcases hlin with ha1 | hb1
        · exact get_root a ha1 ⟨b, hab⟩
        · exact get_root b hb1 ⟨a, by rw [mul_comm]; exact hab⟩
      obtain ⟨α, hα⟩ := hroot_exists
      let φ : AdjoinRoot f →ₐ[ℚ] AdjoinRoot g :=
        { AdjoinRoot.lift (algebraMap ℚ (AdjoinRoot g)) α (by simpa [Polynomial.aeval_def] using hα) with
          commutes' := fun q => AdjoinRoot.lift_of _ }
      have hinj : Function.Injective φ := RingHom.injective φ.toRingHom
      have hfin_f : Module.finrank ℚ (AdjoinRoot f) = 3 := by
        rw [(AdjoinRoot.powerBasis (f := f) hf_ne).finrank, AdjoinRoot.powerBasis_dim, hfdeg]
      have hfin_g : Module.finrank ℚ (AdjoinRoot g) = 3 := by
        have hg_ne : g ≠ 0 := hg.ne_zero
        rw [(AdjoinRoot.powerBasis (f := g) hg_ne).finrank, AdjoinRoot.powerBasis_dim, hgdeg]
      have hfin_eq : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ (AdjoinRoot g) := by
        rw [hfin_f, hfin_g]
      have : FiniteDimensional ℚ (AdjoinRoot f) :=
        Module.finite_of_finrank_pos (by omega)
      have : FiniteDimensional ℚ (AdjoinRoot g) :=
        Module.finite_of_finrank_pos (by omega)
      have hsurj : Function.Surjective φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq (f := φ.toLinearMap)).mp hinj
      exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
    · exact Or.inl hf
  · intro hor
    rcases hor with hnotirred | hne
    · have hf_not_unit : ¬ IsUnit f := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      rw [irreducible_iff] at hnotirred
      push Not at hnotirred
      obtain ⟨a, b, hab, ha, hb⟩ := hnotirred hf_not_unit
      have ha_ne : a ≠ 0 := by intro h0; subst h0; simp at hab; exact hf_ne hab
      have hb_ne : b ≠ 0 := by intro h0; subst h0; simp at hab; exact hf_ne hab
      have ha_pos : 0 < a.natDegree := by
        by_contra h0
        have hd0 : a.natDegree = 0 := by omega
        exact ha (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (Polynomial.degree_eq_natDegree ha_ne |>.trans (by simp [hd0])))
      have hb_pos : 0 < b.natDegree := by
        by_contra h0
        have hd0 : b.natDegree = 0 := by omega
        exact hb (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (Polynomial.degree_eq_natDegree hb_ne |>.trans (by simp [hd0])))
      intro hirr
      have hfac : f.map (algebraMap ℚ (AdjoinRoot g)) =
          a.map (algebraMap ℚ (AdjoinRoot g)) * b.map (algebraMap ℚ (AdjoinRoot g)) := by
        rw [hab, Polynomial.map_mul]
      rcases hirr.isUnit_or_isUnit hfac with hua | hub
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hua
        rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ (AdjoinRoot g)))] at h0
        omega
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hub
        rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ (AdjoinRoot g)))] at h0
        omega
    · obtain ⟨e⟩ := hne
      let α : AdjoinRoot g := e (AdjoinRoot.root f)
      have hroot : (f.map (algebraMap ℚ (AdjoinRoot g))).IsRoot α := by
        rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
        have h0 : aeval (AdjoinRoot.root f) f = 0 := by
          rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
        calc aeval α f
            = aeval (e.toAlgHom (AdjoinRoot.root f)) f := rfl
          _ = e.toAlgHom (aeval (AdjoinRoot.root f) f) :=
                Polynomial.aeval_algHom_apply e.toAlgHom (AdjoinRoot.root f) f
          _ = e.toAlgHom 0 := by rw [h0]
          _ = 0 := map_zero e.toAlgHom
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      intro hirr
      rcases hirr.isUnit_or_isUnit hq with hu1 | huq
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu1
        simp at h0
      · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit huq
        have hq_ne : q ≠ 0 := huq.ne_zero
        have hX_ne : (X - C α : (AdjoinRoot g)[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero α
        have hdeg := congrArg Polynomial.natDegree hq
        rw [hf_map_deg, Polynomial.natDegree_mul hX_ne hq_ne, Polynomial.natDegree_X_sub_C, hq0] at hdeg
        omega
