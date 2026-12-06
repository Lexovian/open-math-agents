import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R3

-- Credit: @Lexovian

private lemma unitary_prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  set U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
  have hmem_n : n ∈ U := by
    simp [U, Nat.mem_divisors, hn0, Nat.div_self hpos]
  have hproper : Erdos1052.properUnitaryDivisors n = U.erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_Ico, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, hdlt⟩, hdvd, hcop⟩
      exact ⟨hdlt.ne, ⟨hdvd, hn0⟩, hcop⟩
    · rintro ⟨hdne, ⟨hdvd, _⟩, hcop⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hpos
      have hdle : d ≤ n := Nat.le_of_dvd hpos hdvd
      exact ⟨⟨hdpos, lt_of_le_of_ne hdle hdne⟩, hdvd, hcop⟩
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    have h1 := Finset.add_sum_erase U (fun d => d) hmem_n
    rw [← hproper, hn.1] at h1
    omega
  -- Bijection between powerset of n.primeFactors and U
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  have hf_mem : ∀ S ∈ n.primeFactors.powerset, f S ∈ U := by
    intro S hS
    have hSsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hfac : f S * f (n.primeFactors \ S) = n := by
      dsimp only [f]
      rw [Finset.prod_mul_prod_compl S (f := fun p => p ^ n.factorization p)]
      exact Nat.factorization_prod_pow_eq_self hn0
    have hdvd : f S ∣ n := ⟨f (n.primeFactors \ S), hfac.symm⟩
    have hfpos : 0 < f S := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hSsub hp)).pos _
    have hdiv : n / f S = f (n.primeFactors \ S) := by
      rw [← hfac, Nat.mul_div_cancel_left _ hfpos]
    have hcop : (f S).Coprime (n / f S) := by
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp' := Nat.prime_of_mem_primeFactors (hSsub hp)
      have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
      have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
      exact ((hp'.coprime_iff_not_dvd).mpr fun h => hne ((hq'.dvd_iff_eq hp'.ne_one).mp h).symm).pow _ _
    simp [U, Nat.mem_divisors, hdvd, hn0, hcop]
  have hf_pf : ∀ S, S ⊆ n.primeFactors → (f S).primeFactors = S := by
    intro S hS
    ext p
    have hf0 : f S ≠ 0 := (Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (hS hq)).pos _).ne'
    simp only [Nat.mem_primeFactors, ne_eq, hf0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      obtain ⟨q, hqS, hq⟩ := hp.prime.exists_mem_finset_dvd hdvd
      have hqp : p ∣ q := hp.dvd_of_dvd_pow hq
      have hqprime := Nat.prime_of_mem_primeFactors (hS hqS)
      have heq : p = q := (hqprime.dvd_iff_eq hp.ne_one).mp hqp
      exact heq ▸ hqS
    · intro hpS
      have hp := Nat.prime_of_mem_primeFactors (hS hpS)
      have hpos_e : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn0
        (Nat.dvd_of_mem_primeFactors (hS hpS))
      refine ⟨hp, dvd_trans (dvd_pow_self p hpos_e.ne') (Finset.dvd_prod_of_mem _ hpS)⟩
  have hf_inj : ∀ S₁ ∈ n.primeFactors.powerset, ∀ S₂ ∈ n.primeFactors.powerset,
      f S₁ = f S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ h
    rw [← hf_pf S₁ (Finset.mem_powerset.mp hS₁), ← hf_pf S₂ (Finset.mem_powerset.mp hS₂), h]
  have hf_surj : ∀ d ∈ U, ∃ S ∈ n.primeFactors.powerset, f S = d := by
    intro d hd
    simp only [U, Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdvd, _⟩, hcop⟩
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hpos)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0), ?_⟩
    dsimp only [f]
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hq0 : n / d ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hn0 hmul.symm
    have hcongr : ∀ p ∈ d.primeFactors, p ^ n.factorization p = p ^ d.factorization p := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpnd : ¬ p ∣ n / d := fun h => hp'.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      have hfeq : n.factorization p = d.factorization p := by
        rw [← hmul, Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero]
      rw [hfeq]
    rw [Finset.prod_congr rfl hcongr]
    exact Nat.factorization_prod_pow_eq_self hd0
  have hbij : ∑ S ∈ n.primeFactors.powerset, f S = ∑ d ∈ U, d :=
    Finset.sum_nbij f hf_mem hf_inj hf_surj (fun _ _ => rfl)
  rw [← hsumU, ← hbij]
  have hpoa := Finset.prod_one_add (s := n.primeFactors) (f := fun p => p ^ n.factorization p)
  simpa [f, add_comm] using hpoa

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R3.H3 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    unitary_prod_eq_two_mul hn
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2
    have hall_even : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpne : p ≠ 2 := fun h => h2 (h ▸ hp)
      have hpodd : Odd p := hp'.odd_of_ne_two hpne
      exact (Odd.add_odd odd_one (hpodd.pow)).two_dvd
    have hcard_lt : n.primeFactors.card < 2 := by
      by_contra hge
      push Not at hge
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
      have hpair : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdvd_pair : (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣
          ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
        rw [← Finset.prod_pair hpq]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hpair
      have h4dvd : 4 ∣ 2 * n := by
        rw [← hprod]
        exact dvd_trans (mul_dvd_mul (hall_even p hp) (hall_even q hq)) hdvd_pair
      have h2n : 2 ∣ n := by omega
      exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩)
    rcases Nat.lt_succ_iff.mp hcard_lt with hlt | h1
    · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hempty, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      have hpmem : p ∈ n.primeFactors := hp ▸ Finset.mem_singleton_self p
      have hpow : p ^ n.factorization p = n := by
        have h := Nat.factorization_prod_pow_eq_self hn0
        rw [hp, Finset.prod_singleton] at h
        exact h
      rw [hp, Finset.prod_singleton, hpow] at hprod
      have hp' := Nat.prime_of_mem_primeFactors hpmem
      have hgt1 : 1 < n := by
        have hge : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hp' hn0
          (Nat.dvd_of_mem_primeFactors hpmem)
        calc 1 < p := hp'.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp'.pos hge
          _ = n := hpow
      omega
  have h1le : 1 ≤ n.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 (Nat.dvd_of_mem_primeFactors h2mem)
  refine ⟨h1le, ?_⟩
  have hsplit : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [Finset.mul_prod_erase _ _ h2mem, hprod]
  have hdvd2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [add_comm]
    exact ⟨_, hsplit.symm⟩
  have h2pow_dvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hmul_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow_dvd]
  rw [hmul_eq] at hdvd2n
  have hodd : Odd (2 ^ n.factorization 2 + 1) := by
    have hev : Even (2 ^ n.factorization 2) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    exact hev.add_one
  have hcop : (2 ^ n.factorization 2 + 1).Coprime (2 ^ (n.factorization 2 + 1)) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd.not_two_dvd |>.symm.pow_right _
  exact hcop.dvd_of_dvd_mul_left hdvd2n
