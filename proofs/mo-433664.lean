import OMAStatements.S_mo_433664
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have h1 : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) := by
      fun_prop
    have h0 : Real.pi * Real.sqrt ((0 : ℝ) * (1 - 0)) = 0 := by simp
    have ht : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < Real.pi * Real.sqrt (t * (1 - t)) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with t ht
    exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2)))
  have hgt : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos
  have hinv : Tendsto (fun t : ℝ => (Real.pi * Real.sqrt (t * (1 - t)))⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hgt
  simpa only [one_div] using hinv
