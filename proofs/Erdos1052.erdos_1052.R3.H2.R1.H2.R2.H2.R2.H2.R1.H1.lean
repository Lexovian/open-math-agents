import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro n hn
  set m := n / 2 ^ padicValNat 2 n
  have hdvd2 : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hmul : 2 ^ padicValNat 2 n * m = n := Nat.mul_div_cancel' hdvd2
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    omega
  have hsub : n.primeFactors.erase 2 ⊆ m.primeFactors := by
    intro p hp
    rw [Finset.mem_erase] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.2
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp.2
    have hcop : Nat.Coprime p (2 ^ padicValNat 2 n) :=
      ((Nat.coprime_primes hpp Nat.prime_two).mpr hp.1).pow_right _
    have hpm : p ∣ m := hcop.dvd_of_dvd_mul_left (by rwa [hmul])
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpm, hm_ne⟩
  have hle : (n.primeFactors.erase 2).card ≤ m.primeFactors.card := Finset.card_le_card hsub
  by_cases h2 : 2 ∈ n.primeFactors
  · have := Finset.card_erase_add_one h2
    omega
  · rw [Finset.erase_eq_of_notMem h2] at hle
    omega
