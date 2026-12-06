import OMAStatements.S_mo_428212
import Mathlib

namespace OMA_mo_428212_proof

private lemma regular_of_perfect_matching_decomp
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (M : Fin k → G.Subgraph)
    (hM : ∀ i, (M i).IsPerfectMatching)
    (hpart : ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v) :
    G.IsRegularOfDegree k := by
  intro u
  classical
  let e : G.neighborFinset u ≃ Fin k :=
    { toFun := fun v =>
        Classical.choose (hpart u v.1 ((G.mem_neighborFinset u v.1).mp v.2))
      invFun := fun i =>
        let h := (hM i).1 ((hM i).2 u)
        ⟨Classical.choose h, (G.mem_neighborFinset u _).mpr ((M i).adj_sub (Classical.choose_spec h).1)⟩
      left_inv := fun v => by
        apply Subtype.ext
        set i := Classical.choose (hpart u v.1 ((G.mem_neighborFinset u v.1).mp v.2))
        have hi : (M i).Adj u v.1 := (Classical.choose_spec (hpart u v.1 ((G.mem_neighborFinset u v.1).mp v.2))).1
        exact ((Classical.choose_spec ((hM i).1 ((hM i).2 u))).2 v.1 hi).symm
      right_inv := fun i => by
        set w := Classical.choose ((hM i).1 ((hM i).2 u))
        have hw : (M i).Adj u w := (Classical.choose_spec ((hM i).1 ((hM i).2 u))).1
        have hG : G.Adj u w := (M i).adj_sub hw
        exact ((Classical.choose_spec (hpart u w hG)).2 i hw).symm }
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Fintype.card_coe]
  exact (Fintype.card_congr e).trans (Fintype.card_fin k)

private lemma exists_perfect_matching_of_regular_bipartite
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring (Fin 2)) (d : ℕ) (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  set A : Finset V := Finset.univ.filter (fun v => col v = 0)
  set B : Finset V := Finset.univ.filter (fun v => col v = 1)
  have hcol_adj : ∀ u v, G.Adj u v → (col u = 0 → col v = 1) ∧ (col u = 1 → col v = 0) := by
    intro u v huv
    have hne := col.valid huv
    constructor <;> intro h
    · have := (col v).isLt
      exact Fin.ext (by
        have h1 : (col u).val ≠ (col v).val := fun hc => hne (Fin.ext hc)
        have h2 : (col u).val = 0 := congrArg Fin.val h
        omega)
    · have := (col v).isLt
      exact Fin.ext (by
        have h1 : (col u).val ≠ (col v).val := fun hc => hne (Fin.ext hc)
        have h2 : (col u).val = 1 := congrArg Fin.val h
        omega)
  have hhall : ∀ S : Finset A,
      S.card ≤ (S.biUnion (fun a : A => G.neighborFinset a.1)).card := by
    intro S
    set T : Finset V := S.biUnion (fun a : A => G.neighborFinset a.1)
    set E : Finset (A × V) := (S ×ˢ T).filter (fun p => G.Adj p.1.1 p.2)
    have hleft : E.card = d * S.card := by
      have h1 : E.card = ∑ a ∈ S, (T.filter (fun v => G.Adj a.1 v)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        congr 1
        funext a
        rw [Finset.card_filter]
      rw [h1]
      have h2 : ∀ a ∈ S, (T.filter (fun v => G.Adj a.1 v)).card = d := by
        intro a ha
        have hsub : T.filter (fun v => G.Adj a.1 v) = G.neighborFinset a.1 := by
          ext v
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
          intro huv
          exact Finset.mem_biUnion.mpr ⟨a, ha, (G.mem_neighborFinset a.1 v).mpr huv⟩
        rw [hsub, SimpleGraph.card_neighborFinset_eq_degree, hreg a.1]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hright : E.card ≤ d * T.card := by
      have h1 : E.card = ∑ v ∈ T, (S.filter (fun a => G.Adj a.1 v)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        congr 1
        funext v
        rw [Finset.card_filter]
      rw [h1]
      have h2 : ∀ v ∈ T, (S.filter (fun a => G.Adj a.1 v)).card ≤ d := by
        intro v _
        have hcard : (S.filter (fun a => G.Adj a.1 v)).card ≤ (G.neighborFinset v).card := by
          have hinj : Set.InjOn (fun a : A => a.1) (S.filter (fun a => G.Adj a.1 v) : Set A) :=
            fun _ _ _ _ h => Subtype.ext h
          rw [← Finset.card_image_of_injOn hinj]
          apply Finset.card_le_card
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
          exact (G.mem_neighborFinset v a.1).mpr (G.adj_symm (Finset.mem_filter.mp ha).2)
        simpa [SimpleGraph.card_neighborFinset_eq_degree, hreg v] using hcard
      calc ∑ v ∈ T, (S.filter (fun a => G.Adj a.1 v)).card
          ≤ ∑ _v ∈ T, d := Finset.sum_le_sum h2
        _ = d * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hle : d * S.card ≤ d * T.card := hleft ▸ hright
    exact Nat.le_of_mul_le_mul_left hle hd
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun a : A => G.neighborFinset a.1)).mp hhall
  have hf_adj : ∀ a : A, G.Adj a.1 (f a) := fun a => (G.mem_neighborFinset a.1 (f a)).mp (hf_mem a)
  have hf_B : ∀ a : A, f a ∈ B := fun a => by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hcol_adj a.1 (f a) (hf_adj a)).1 (Finset.mem_filter.mp a.2).2
  -- Show A.card = B.card by counting edges between A and B
  have hAB_card : A.card = B.card := by
    set EAB : Finset (V × V) := (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)
    have hL : EAB.card = d * A.card := by
      rw [Finset.card_filter, Finset.sum_product]
      have h2 : ∀ a ∈ A, (∑ b ∈ B, if G.Adj a b then 1 else 0) = d := by
        intro a ha
        rw [← Finset.card_filter]
        have hsub : B.filter (fun b => G.Adj a b) = G.neighborFinset a := by
          ext b
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
            and_iff_right_iff_imp]
          intro hab
          exact (hcol_adj a b hab).1 (Finset.mem_filter.mp ha).2
        rw [hsub, SimpleGraph.card_neighborFinset_eq_degree, hreg a]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hR : EAB.card = d * B.card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      have h2 : ∀ b ∈ B, (∑ a ∈ A, if G.Adj a b then 1 else 0) = d := by
        intro b hb
        rw [← Finset.card_filter]
        have hsub : A.filter (fun a => G.Adj a b) = G.neighborFinset b := by
          ext a
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
            G.adj_comm, and_iff_right_iff_imp]
          intro hba
          exact (hcol_adj b a hba).2 (Finset.mem_filter.mp hb).2
        rw [hsub, SimpleGraph.card_neighborFinset_eq_degree, hreg b]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hd (hL.symm.trans hR)
  let fB : A → B := fun a => ⟨f a, hf_B a⟩
  have hfB_inj : Function.Injective fB := fun a1 a2 h => hf_inj (congrArg Subtype.val h)
  have hfB_bij : Function.Bijective fB :=
    (Fintype.bijective_iff_injective_and_card fB).mpr ⟨hfB_inj, by simp [hAB_card]⟩
  let eAB : A ≃ B := Equiv.ofBijective fB hfB_bij
  -- Build the matching subgraph M
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v =>
        (∃ ha : u ∈ A, f ⟨u, ha⟩ = v) ∨ (∃ hb : v ∈ A, f ⟨v, hb⟩ = u)
      adj_sub := by
        intro u v h
        rcases h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
        · exact hf_adj ⟨u, ha⟩
        · exact G.adj_symm (hf_adj ⟨v, hb⟩)
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        intro u v h
        rcases h with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2⟩ }
  refine ⟨M, ?_, ?_⟩
  · -- IsMatching: every vertex in M.verts has a unique neighbor
    intro u _
    by_cases huA : u ∈ A
    · refine ⟨f ⟨u, huA⟩, Or.inl ⟨huA, rfl⟩, fun w hw => ?_⟩
      rcases hw with ⟨_, hEq⟩ | ⟨hwA, hEq⟩
      · exact hEq.symm
      · exfalso
        have huB : u ∈ B := hEq ▸ hf_B ⟨w, hwA⟩
        have h0 : col u = 0 := (Finset.mem_filter.mp huA).2
        have h1 : col u = 1 := (Finset.mem_filter.mp huB).2
        rw [h0] at h1
        exact absurd h1 (by decide)
    · have huB : u ∈ B := by
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at huA ⊢
        have := (col u).isLt
        exact Fin.ext (by
          have hne : (col u).val ≠ 0 := fun h0 => huA (Fin.ext h0)
          omega)
      let a := eAB.symm ⟨u, huB⟩
      have hfa : f a = u := congrArg Subtype.val (eAB.apply_symm_apply ⟨u, huB⟩)
      refine ⟨a.1, Or.inr ⟨a.2, hfa⟩, fun w hw => ?_⟩
      rcases hw with ⟨huA', _⟩ | ⟨hwA, hfw⟩
      · exact absurd huA' huA
      · have : (⟨w, hwA⟩ : A) = a := hf_inj (hfw.trans hfa.symm)
        exact congrArg Subtype.val this
  · -- IsSpanning
    intro u
    exact Set.mem_univ u

private lemma decomp_of_regular_bipartite :
    ∀ (d : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Colorable 2 → G.IsRegularOfDegree d →
      ∃ (M : Fin d → G.Subgraph), (∀ i, (M i).IsPerfectMatching) ∧
        ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v := by
  intro d
  induction d with
  | zero =>
    intro V _ _ G _ _ hreg
    refine ⟨Fin.elim0, fun i => i.elim0, fun u v huv => ?_⟩
    exfalso
    have hdeg0 : G.degree u = 0 := hreg u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hdeg0
    have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    rw [hdeg0] at hmem
    exact Finset.notMem_empty v hmem
  | succ d' ih =>
    intro V _ _ G _ hcol hreg
    classical
    obtain ⟨col⟩ := hcol
    obtain ⟨M0, hM0⟩ :=
      exists_perfect_matching_of_regular_bipartite G col (d' + 1) (Nat.succ_pos d') hreg
    let G' : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧ ¬ M0.Adj u v
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨G.adj_symm h1, fun h => h2 (M0.adj_symm h)⟩⟩
        loopless := ⟨fun _ ⟨h1, _⟩ => G.ne_of_adj h1 rfl⟩ }
    let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
    have hcol' : G'.Colorable 2 :=
      ⟨{ toFun := col
         map_rel' := fun {_ _} h => col.valid h.1 }⟩
    have hreg' : G'.IsRegularOfDegree d' := by
      intro u
      obtain ⟨w, hw, hw_uniq⟩ := hM0.1 (hM0.2 u)
      have hwG : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr (M0.adj_sub hw)
      have hset : G'.neighborFinset u = (G.neighborFinset u).erase w := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, G']
        constructor
        · rintro ⟨hG, hnotM⟩
          refine ⟨fun hvw => hnotM (hvw ▸ hw), hG⟩
        · rintro ⟨hne, hG⟩
          exact ⟨hG, fun hM => hne (hw_uniq v hM)⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem hwG,
        SimpleGraph.card_neighborFinset_eq_degree, hreg u]
      omega
    obtain ⟨M', hM'_perf, hM'_part⟩ := ih G' hcol' hreg'
    let liftSub (H : G'.Subgraph) : G.Subgraph :=
      { verts := H.verts
        Adj := H.Adj
        adj_sub := fun h => (H.adj_sub h).1
        edge_vert := H.edge_vert
        symm := H.symm }
    let M : Fin (d' + 1) → G.Subgraph := Fin.cons M0 (fun i => liftSub (M' i))
    refine ⟨M, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hM0
      · intro j
        exact hM'_perf j
    · intro u v huv
      by_cases h0 : M0.Adj u v
      · refine ⟨0, h0, fun i hi => ?_⟩
        exact Fin.cases (fun _ => rfl) (fun j hj => absurd h0 ((M' j).adj_sub hj).2) i hi
      · obtain ⟨j, hj, hj_uniq⟩ := hM'_part u v ⟨huv, h0⟩
        refine ⟨j.succ, hj, fun i hi => ?_⟩
        exact Fin.cases (fun h => absurd h h0) (fun j' hj' => congrArg Fin.succ (hj_uniq j' hj')) i hi

end OMA_mo_428212_proof

theorem OMA.solution : type_of% @OMA.S_mo_428212.main := by
  intro V _ _ G _ hcol
  constructor
  · rintro ⟨d, hreg⟩
    obtain ⟨M, hM, hpart⟩ := OMA_mo_428212_proof.decomp_of_regular_bipartite d G hcol hreg
    exact ⟨d, M, hM, hpart⟩
  · rintro ⟨k, M, hM, hpart⟩
    exact ⟨k, OMA_mo_428212_proof.regular_of_perfect_matching_decomp G k M hM hpart⟩
