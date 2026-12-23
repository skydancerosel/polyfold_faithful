import GWMemoir.P1Kk1
import GWMemoir.P1CCa9

/-!
# The section spaces of two tree charts on the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), for the space
`E_c` of sections on the chain of three spheres with two tree charts `C`, `C'` with the same
weights.

* `p1kkKap`: the cut-off `κ`, `1` where the height from every node is `≤ 9/10` and `0` where it is
  `≥ 19/20` from a node; its support lies in the discs of every tree chart (`p1kkKap_tsupport`)
  and it is `0` on the necks (`p1kkKap_neck`);
* `p1kk_exists_far`: the change of atlas `η ↦ κ η` between the blocks of the two charts, as an
  sc-operator;
* **`p1kk_exists_C`**: an sc-operator `E_c → E_{c'}` which keeps the sections, composed of the
  change of atlas `κ η` and of the operators `p1kk_exists_one` at the two nodes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-off -/

section Cut

variable {m : ℕ} (T : SphTree m)

/-- `κ = 1 - ∑ⱼ χⱼ`, with the cut-offs of heights `9/10`, `19/20` at the nodes. -/
def p1kkKap : T.X.S → ℝ := fun y => 1 - ntSumCut T (9 / 10) (19 / 20) y

variable {T}

theorem p1kkKap_contMDiff : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1kkKap T) :=
  contMDiff_const.sub (ntSumCut_contMDiff _ _)

/-- `κ = 0` on a cap of height `h ≥ 19/20` at a nodal end. -/
theorem p1kkKap_of_cap {h : ℝ} (hh : 19 / 20 ≤ h) {vb : Fin (T.k + 1) × Bool}
    (hn : T.endPt vb ∈ T.X.nodalPts) {y : T.X.S} (hy : y ∈ ntCap T h vb) : p1kkKap T y = 0 := by
  rw [p1kkKap, ntSumCut_of_cap (by norm_num) hh (by linarith) hn hy, sub_self]

/-- `κ = 0` at the nodal points. -/
theorem p1kkKap_nodal {x : T.X.S} (hx : x ∈ T.X.nodalPts) : p1kkKap T x = 0 := by
  obtain ⟨j, b, rfl⟩ := T.mem_nodalPts_iff.1 hx
  exact p1kkKap_of_cap (by norm_num) hx (nt_endPt_mem_cap _)

/-- `κ` vanishes near the points of height `> 19/20` from a nodal point. -/
theorem p1kkKap_eventually_zero {vb : Fin (T.k + 1) × Bool} (hn : T.endPt vb ∈ T.X.nodalPts)
    {z : S2} (hz : 19 / 20 < ntHt vb.2 z) : p1kkKap T =ᶠ[𝓝 (NTSph.comp T.k vb.1 z)] 0 := by
  have hU : IsOpen (NTSph.comp T.k vb.1 '' {z | 19 / 20 < ntHt vb.2 z}) :=
    (NTSph.isOpenEmbedding_comp T.k vb.1).isOpenMap _
      (isOpen_lt continuous_const (contMDiff_ntHt vb.2).continuous)
  filter_upwards [hU.mem_nhds ⟨z, hz, rfl⟩]
  rintro _ ⟨z', hz', rfl⟩
  exact p1kkKap_of_cap le_rfl hn (mem_ntCap_comp.2 ⟨rfl, le_of_lt hz'⟩)

/-- `κ = 1` at the points off the caps of height `9/10` at the nodal ends. -/
theorem p1kkKap_one {y : T.X.S} (hy : ∀ vb, T.endPt vb ∈ T.X.nodalPts → y ∉ ntCap T (9 / 10) vb) :
    p1kkKap T y = 1 := by
  rw [p1kkKap, sub_eq_self]
  by_contra h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rcases tsupport_ntNodeCut (by norm_num) j (subset_tsupport _ hj) with h1 | h1
  · exact hy _ (nt_endPt_ends_nodal j false) h1
  · exact hy _ (nt_endPt_ends_nodal j true) h1

/-- **The necks lie above the height `19/20`** from their nodal point, when `s₀ ≥ 1`. -/
theorem p1kk_neck_ht {A : SectionAtlas (E := E2) T.X (fun _ => (pt 2 : S2))} (hA : T.IsStdNeck A)
    (hs0 : ∀ j, 1 ≤ A.s0 j) {vb : Fin (T.k + 1) × Bool} (j : Fin A.nn)
    (hj : A.node j = T.endPt vb) (p : ℝ × ℝ) (hp : A.s0 j ≤ p.1) :
    ∃ z, T.X.polar (A.hol j) p = NTSph.comp T.k vb.1 z ∧ 19 / 20 < ntHt vb.2 z := by
  refine ⟨(ntSgnHol vb.2).symm (expPolar p), ?_, ?_⟩
  · rw [NodalSurface.polar_eq, hA j, hj, SphTree.nodeChart_endPt, NTSph.liftChart_symm]
    rfl
  · rw [ntHt_sgnHol_symm]
    have hn : Complex.normSq (expPolar p) = Real.exp (-4 * Real.pi * p.1) := by
      rw [Complex.normSq_eq_norm_sq, norm_expPolar_sq]
    rw [hn]
    have h1 := hs0 j
    have ht : Real.exp (-4 * Real.pi * p.1) ≤ Real.exp (-12) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
    have h6 := Real.add_one_le_exp (6 : ℝ)
    have e12 : Real.exp (-12) * (Real.exp 6 * Real.exp 6) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hpos := Real.exp_pos (-12)
    have h36 : (49 : ℝ) ≤ Real.exp 6 * Real.exp 6 := by nlinarith
    have h19 : Real.exp (-12) ≤ 1 / 49 := by nlinarith
    have ht0 := Real.exp_pos (-4 * Real.pi * p.1)
    rw [lt_div_iff₀ (by linarith)]
    linarith

variable {c : NTCentre T} (C : NTChart T c)

/-- `κ = 0` on the necks. -/
theorem p1kkKap_neck (j : Fin C.A.nn) (p : ℝ × ℝ) (hp : C.A.s0 j ≤ p.1) :
    p1kkKap T (T.X.polar (C.A.hol j) p) = 0 := by
  obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
  obtain ⟨z, hz, hh⟩ := p1kk_neck_ht C.hA C.hs0 j hvb p hp
  rw [hz]
  exact p1kkKap_of_cap le_rfl (hvb ▸ C.node_nodal j) (mem_ntCap_comp.2 ⟨rfl, hh.le⟩)

/-- **The support of `κ` lies in the discs of `A`.** -/
theorem p1kkKap_tsupport {x : T.X.S} (hx : x ∈ tsupport (p1kkKap T)) :
    ∃ i, x ∈ discSet (C.A.center i) (C.A.ε i) := by
  rcases C.A.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact ⟨i, nt_discPt_mem_discSet i hp⟩
  · obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
    refine absurd hx (notMem_tsupport_iff_eventuallyEq.2 ?_)
    rw [hvb]
    exact p1kkKap_eventually_zero (hvb ▸ C.node_nodal j) (by rw [ntHt_signPt]; norm_num)
  · obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
    obtain ⟨z, hz, hh⟩ := p1kk_neck_ht C.hA C.hs0 j hvb p (by linarith)
    refine absurd hx (notMem_tsupport_iff_eventuallyEq.2 ?_)
    rw [hz]
    exact p1kkKap_eventually_zero (hvb ▸ C.node_nodal j) hh

end Cut

/-! ## 2. The change of atlas away from the nodes -/

section Far

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C C₀ : NTChart T c)

/-- **The change of atlas `η ↦ κ η`** from the chart `C` to the chart `C₀`, for the weights of
`C`. -/
theorem p1kk_exists_far : ∃ K : ScOperator (blocks C.A C.δ C.h0 C.hmono)
    (blocks C₀.A C.δ C.h0 C.hmono), ∀ (η : Section E2 T.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v →
      IsRep (A := C₀.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (fun y => p1kkKap T y • η y) (K 0 v) := by
  set B := C.ntAtlas with hB
  set A := C₀.ntAtlas with hA
  have hT : ChartsOnto T.X := T.chartsOnto
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2)
    (isClosed_tsupport (p1kkKap T))
    (fun j : Fin B.nd => discSet (B.center j) (B.ε j)) (fun j => isOpen_discSet _ _)
    (fun x hx => mem_iUnion.2 (p1kkKap_tsupport C hx))
  set ρf : Fin B.nd → T.X.S → ℝ := fun j x => p1kkKap T x * ρ j x with hρfdef
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ρf j) := fun j =>
    p1kkKap_contMDiff.mul (ρ j).contMDiff
  have hρf : ∀ j, tsupport (ρf j) ⊆ discSet (B.center j) (B.ε j) := fun j =>
    (tsupport_mul_subset_right).trans (hρ j)
  have hsum : ∀ x, ∑ j, ρf j x = p1kkKap T x := fun x => by
    simp only [hρfdef]
    rw [← Finset.mul_sum]
    by_cases hx : x ∈ tsupport (p1kkKap T)
    · have h := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h
      rw [h, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  choose D hDK hDψ using fun (i : Fin A.nd) (j : Fin B.nd) =>
    exists_chartChange hT (ρ := ρf j) (z := A.center i) (A.ε_pos i).ne' (B.ε_pos j).ne' (hρf j)
  have hc : ∀ o t, ContDiff ℝ ∞ (aSec A B ρf o t) := fun o t =>
    contDiff_aSec hT c.contMDiff_fold (nt_discsInCharts C₀) (fun j => ⟨ρf j, hsm j⟩) hρf o t
  have hs : ∀ o t, tsupport (aSec A B ρf o t) ⊆ (D o.1 t.1).K := fun o t =>
    (tsupport_aSec hT ρf o t).trans (hDK o.1 t.1).symm.subset
  let K : ScOperator (blocks B C.δ C.h0 C.hmono) (blocks A C.δ C.h0 C.hmono) :=
    ⟨fun n => tOp C.δ C.h0 C.hmono D (aSec A B ρf) hc hs n, fun n v => by
      apply (blocks A C.δ C.h0 C.hmono).toBase_injective n
      rw [← ScScale.toBase_succ, toBase_tOp_neck D _ hc hs (n + 1) v,
        toBase_tOp_neck D _ hc hs n, ScScale.toBase_succ]⟩
  refine ⟨K, fun η v hv => ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩⟩
  · have h1 : ∀ᵐ x ∂cyl, ∀ t : SIx B, aSec A B ρf (i, k) t x *
        H.val (v.1 t) ((D i t.1).ψ x) =
          aSec A B ρf (i, k) t x * discRep B t.1 t.2 η ((D i t.1).ψ x) :=
      ae_all_iff.2 fun t => ChartChange.comp_congr (hs (i, k) t) (hv.1 t.1 t.2)
    filter_upwards [coeFn_tOp D _ hc hs v (i, k), h1] with x hx1 hx2
    refine hx1.trans ?_
    simp only [hx2]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun j _ =>
        sec_piece_eq (ρ := ρf) hT (hρf j) (hDK i j) (hDψ i j) k η x,
      ← Finset.sum_mul, ← Finset.mul_sum, hsum]
    change _ = discCut x * crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
      (p1kkKap T (T.X.discPt (A.center i) (A.ε i) x) •
        η (T.X.discPt (A.center i) (A.ε i) x)))
    rw [map_smul, map_smul, smul_eq_mul]
    change _ * _ * crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _ _) = _
    ring
  · change (0 : ℝ) = crd k (p1kkKap T (C₀.A.node j) • η (C₀.A.node j))
    rw [p1kkKap_nodal (C₀.node_nodal j), zero_smul, map_zero]
  · have e : neckRep A j k (fun y => p1kkKap T y • η y) = 0 := by
      funext p
      by_cases hp : 0 ≤ p.1
      · have hκy : p1kkKap T (T.X.polar (C₀.A.hol j) (p.1 + C₀.A.s0 j, p.2)) = 0 :=
          p1kkKap_neck C₀ j _ (by change C₀.A.s0 j ≤ p.1 + C₀.A.s0 j; linarith)
        change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
          (p1kkKap T (T.X.polar (C₀.A.hol j) (p.1 + C₀.A.s0 j, p.2)) •
            η (T.X.polar (C₀.A.hol j) (p.1 + C₀.A.s0 j, p.2)))) -
          crd k (p1kkKap T (C₀.A.node j) • η (C₀.A.node j))) = 0
        rw [hκy, p1kkKap_nodal (C₀.node_nodal j)]
        simp
      · have h0' : Real.smoothTransition p.1 = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [neckRep, h0']
    change (H.val (0 : H 3 (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    exact val_zero_ae.trans (EventuallyEq.of_eq e.symm)

end Far

/-! ## 3. The chain -/

section Chain

/-- The product of a continuous section and a continuous function is a continuous section. -/
lemma p1kk_cont_smul {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {η : Section E2 X} {f : X.S → ℝ}
    (hf : Continuous f) (h : IsContSection u η) : IsContSection u fun y => f y • η y := fun x => by
  refine (hf.continuousAt.smul (h x)).congr (Eventually.of_forall fun y => ?_)
  exact (map_smul (tangentCoordChange 𝓘(ℝ, E2) (u y) (u x) (u y)) (f y) (η y)).symm

lemma p1kk_sub_inl (ζ ζ' : Section E2 twoSpheres) (y : S2) :
    (ζ - ζ') (Sum.inl y) = ζ (Sum.inl y) - ζ' (Sum.inl y) := rfl

lemma p1kk_sub_inr (ζ ζ' : Section E2 twoSpheres) (y : S2) :
    (ζ - ζ') (Sum.inr y) = ζ (Sum.inr y) - ζ' (Sum.inr y) := rfl

/-- `κ = 1` on the sphere `A` below the height `9/10`. -/
lemma p1kkKap_A {y : S2} (hy : p1nsHt y < 9 / 10) :
    p1kkKap chain3 (NTSph.comp chain3.k 0 y) = 1 := by
  refine p1kkKap_one fun vb hn hm => ?_
  obtain ⟨h1, h2⟩ := mem_ntCap_comp.1 hm
  obtain ⟨v, b⟩ := vb
  dsimp only at h1 h2
  subst h1
  cases b
  · rcases p1cs_nodal_cases hn with h | h | h | h
    all_goals
      have h' := (NTSph.comp_inj).1 h
      first
        | exact absurd h'.1 (by decide)
        | exact absurd h'.2 (fun h => p1cs_pt2_ne h.symm)
  · rw [ntHt_true, ← p1nsHt_eq] at h2
    exact absurd h2 (not_le.2 hy)

/-- `κ = 1` on the sphere `B` between the heights `-9/10` and `9/10`. -/
lemma p1kkKap_B {y : S2} (hy : p1nsHt y < 9 / 10) (hy' : -(9 / 10) < p1nsHt y) :
    p1kkKap chain3 (NTSph.comp chain3.k 1 y) = 1 := by
  refine p1kkKap_one fun vb hn hm => ?_
  obtain ⟨h1, h2⟩ := mem_ntCap_comp.1 hm
  cases hb : vb.2
  · rw [hb, ntHt_false, ← p1nsHt_eq] at h2
    linarith
  · rw [hb, ntHt_true, ← p1nsHt_eq] at h2
    exact absurd h2 (not_le.2 hy)

variable {C C₀ : NTChart chain3 ntCentre3}

set_option hygiene false in
local notation "C'" => p1kkRe C C₀

/-- The part `κ η` of a section, between the two charts. -/
theorem p1kk_exists_Y (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (hσ' : ∃ e : (C').s = 2, (C').σ = ntSig3 ∘ Fin.cast e) :
    ∃ Y : ScOperator (ntEuSc C) (ntEuSc C'), ∀ x,
      ntocEta C' (Y 0 x) = fun y => p1kkKap chain3 y • ntocEta C x y := by
  obtain ⟨K, hK⟩ := p1kk_exists_far C C'
  have hc : ∀ x : (ntEuSc C) 0, IsContSection ntCentre3.fold
      fun y => p1kkKap chain3 y • ntocEta C x y := fun x =>
    p1kk_cont_smul p1kkKap_contMDiff.continuous (ntocEta_spec C x).1
  have hr : ∀ x : (ntEuSc C) 0, IsRep (A := (C').ntAtlas) (δ := C.δ) (h0 := C.h0)
      (hmono := C.hmono) (fun y => p1kkKap chain3 y • ntocEta C x y) (K 0 x.1) := fun x =>
    hK _ _ (ntocEta_spec C x).2.2.1
  have hmem : ∀ x, (K.comp (p1ccIn C)) 0 x ∈ ntEu C' := fun x => by
    obtain ⟨e0, e1⟩ := p1cc_eta_sig hσ x
    refine p1cc_mem_ntEu hσ' (hc x) (fun a b hab => ?_) (hr x) ?_ ?_
    · rw [p1kkKap_nodal ⟨_, hab, Sym2.mem_mk_left a b⟩,
        p1kkKap_nodal ⟨_, hab, Sym2.mem_mk_right a b⟩, zero_smul, zero_smul]
    · rw [e0, smul_zero]
    · rw [e1, smul_zero]
  exact ⟨p1ccCod (K.comp (p1ccIn C)) (nt_isScSubspace_Eu C') hmem, fun x =>
    p1cc_eta_eq (hc x) (hr x)⟩

/-- An operator corrected at the two nodes. -/
def p1kkSum {E F G₁ G₂ : ScBanach} (Y : ScOperator E F) (X₁ : ScOperator G₁ F)
    (X₂ : ScOperator G₂ F) (P₁ : ScOperator E G₁) (P₂ : ScOperator E G₂) (O₁ : ScOperator F G₁)
    (O₂ : ScOperator F G₂) : ScOperator E F where
  lvl n := Y n + (X₁ n).comp (P₁ n - (O₁ n).comp (Y n)) + (X₂ n).comp (P₂ n - (O₂ n).comp (Y n))
  incl_comm n x := by
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply, map_add,
      map_sub, ScOperator.incl_comm]

lemma p1kkSum_apply {E F G₁ G₂ : ScBanach} (Y : ScOperator E F) (X₁ : ScOperator G₁ F)
    (X₂ : ScOperator G₂ F) (P₁ : ScOperator E G₁) (P₂ : ScOperator E G₂) (O₁ : ScOperator F G₁)
    (O₂ : ScOperator F G₂) (x : E 0) : p1kkSum Y X₁ X₂ P₁ P₂ O₁ O₂ 0 x =
      Y 0 x + X₁ 0 (P₁ 0 x - O₁ 0 (Y 0 x)) + X₂ 0 (P₂ 0 x - O₂ 0 (Y 0 x)) := rfl

/-- **The section spaces of two tree charts on the chain**: an sc-operator which keeps the
sections. -/
theorem p1kk_exists_C (h1 : ∀ j, C.A.s0 j = 1) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (h1' : ∀ j, (C').A.s0 j = 1) (hσ' : ∃ e : (C').s = 2, (C').σ = ntSig3 ∘ Fin.cast e)
    {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) :
    ∃ S : ScOperator (ntEuSc C) (ntEuSc C'), ∀ x, ntocEta C' (S 0 x) = ntocEta C x := by
  obtain ⟨Y, hY⟩ := p1kk_exists_Y hσ hσ'
  obtain ⟨T₁, hT₁⟩ := p1kk_exists_one (p1csA1_isStdNeck C) (p1csA1_isStdNeck C') C.h0 C.hmono
    (p1ccD1 C) (p1ccD1 C') (p1csA1_glueCharts C) (p1csA1_glueCharts C') (p1cc_s0A1 h1)
    (p1cc_s0A1 h1') C.hδ0 C.hδ hW
  obtain ⟨T₂, hT₂⟩ := p1kk_exists_one (p1csA2_isStdNeck C) (p1csA2_isStdNeck C') C.h0 C.hmono
    (p1ccD2 C) (p1ccD2 C') (p1csA2_glueCharts C) (p1csA2_glueCharts C') (p1cc_s0A2 h1)
    (p1cc_s0A2 h1') C.hδ0 C.hδ hW
  refine ⟨p1kkSum Y (p1ccXA h1' hσ') (p1ccXB h1' hσ') (T₁.comp (p1ccOA hσ)) (T₂.comp (p1ccOB h1))
    (p1ccOA hσ') (p1ccOB h1'), fun x => ?_⟩
  set η := ntocEta C x with hη
  have eA : p1ccEt1 C' ((T₁.comp (p1ccOA hσ)) 0 x - p1ccOA hσ' 0 (Y 0 x)) =
      p1ccZA η - p1ccZA (fun y => p1kkKap chain3 y • η y) := by
    refine (p1cc_eta_sub _ _ _ _ _ _ _).trans (congrArg₂ (· - ·) ?_ ?_)
    · exact (hT₁ _).trans (p1ccOA_eta hσ x)
    · exact (p1ccOA_eta hσ' _).trans (congrArg p1ccZA (hY x))
  have eB : p1ccEt2 C' ((T₂.comp (p1ccOB h1)) 0 x - p1ccOB h1' 0 (Y 0 x)) =
      p1ccZB η - p1ccZB (fun y => p1kkKap chain3 y • η y) := by
    refine (p1cc_eta_sub _ _ _ _ _ _ _).trans (congrArg₂ (· - ·) ?_ ?_)
    · exact (hT₂ _).trans (p1ccOB_eta h1 x)
    · exact (p1ccOB_eta h1' _).trans (congrArg p1ccZB (hY x))
  rw [p1kkSum_apply, p1cc_eta_add, p1cc_eta_add, p1ccXA_eta, p1ccXB_eta, eA, eB, hY]
  funext z
  obtain ⟨v, y, rfl⟩ := NTSph.exists_comp z
  set κ := p1kkKap chain3 with hκ
  simp only [Pi.add_apply, ← hη]
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · rw [p1ccSB_A, add_zero, p1ccSA_A, p1kk_sub_inl, p1ccZA_inl, p1ccZA_inl]
    rcases lt_or_ge (p1nsHt y) (9 / 10) with h | h
    · rw [hκ, p1kkKap_A h, one_smul, sub_self, smul_zero, add_zero]
    · rw [p1ccTh_one h, one_smul, add_sub_cancel]
  · rw [p1ccSB_B, p1ccSA_B, p1kk_sub_inl, p1kk_sub_inr, p1ccZA_inr, p1ccZA_inr, p1ccZB_inl,
      p1ccZB_inl, gwIso_R_R]
    rcases le_or_gt 0 (p1nsHt y) with h | h
    · rw [p1nsChit_one h, p1csTh1_one (by linarith), sub_self, zero_smul, add_zero, one_smul,
        one_smul, one_smul, add_sub_cancel]
    rcases le_or_gt (p1nsHt y) (-(9 / 10)) with h' | h'
    · have hR : 9 / 10 ≤ p1nsHt (gwIso_R y) := by rw [p1cc_R_ht]; linarith
      have hs : gwIso_R y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
        p1ns_mem_source_pt2 (by linarith)
      rw [p1nsChit_zero (by linarith), zero_smul, add_zero, sub_zero, one_smul,
        p1nsChit_one (by linarith), one_smul, p1ccTh_one hR, one_smul, one_smul,
        p1csTh1_one (by linarith), one_smul, one_smul, map_sub,
        tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩, tangentCoordChange_self hs,
        tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩, tangentCoordChange_self hs,
        add_sub_cancel]
    · rw [hκ, p1kkKap_B (by linarith) h', one_smul, sub_self, sub_self, map_zero, smul_zero,
        smul_zero, smul_zero, add_zero, add_zero]
  · rw [p1ccSA_C, add_zero, p1ccSB_C, p1kk_sub_inr, p1ccZB_inr, p1ccZB_inr, add_sub_cancel]

end Chain

end GWMemoir
