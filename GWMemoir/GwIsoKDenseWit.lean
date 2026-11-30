import GWMemoir.GwIsoKDense
import GWMemoir.GwIsoKSc
import GWMemoir.SphereStability

/-!
# Density of the smooth sections at the self-node, and the splicing with that density

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68), for the
sphere with one nodal pair `{e₂, -e₂}` (`sphereNode`), `Q = E`, and the atlases of
`gwIsoKW_exists_atlas`: stereographic neck charts at `±e₂` with `s₀ = 0` (`gwIso2_IsStd`) and the
conditions `gwIsoKI_Far`.

* `gwIsoKD_normSq_mul`: `|σ_s(y)|² |σ_{-s}(y)|² = 1` for the two stereographic charts.
* `gwIsoKD_charts_of_std`: such an atlas satisfies `gwIsoKD_Charts`; its nodal points lie in one
  nodal pair (`gwIsoKD_nodes_of_std`).
* `gwIsoKD_atlas0`: the same atlas read at the constant map `0` (the charts of `E` are global);
  it has the same space of sections (`gwIsoKD_sectionSpace_eq`).
* **`gwIsoKD_sectionsDense`**: for every `u : S² → E` and every such atlas, `SectionsDense`, i.e.
  `H^{3,δ₀}_c(S², u*TQ)` is an sc-subspace of the block space.
* **`gwIsoKD_witness`**: for every `u` and `e ≠ 0`, an atlas with an `R`-symmetry and a neck `j`
  such that for every weight sequence with `0 < δ₀ < 2π` and every cut-off, with the density
  above, the sc-smooth splicing `gwIsoKS_splicing` has its core over every `|a| < a₁` containing
  a vector `v ≠ 0` with `R v = -v ≠ v`, together with `R v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff Van van_of_ae van_reflH)

/-! ## 1. The two stereographic charts -/

lemma gwIsoKD_normSq_stereo (s : ℝ) (hs : s ^ 2 = 1) (y : S2) (h1 : s * (y : E3) 2 ≠ 1) :
    Complex.normSq (stereoC s y) = (1 + s * (y : E3) 2) / (1 - s * (y : E3) 2) := by
  have hd : 1 - s * (y : E3) 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hS := S2_sq y
  have key : (y : E3) 0 ^ 2 + s ^ 2 * (y : E3) 1 ^ 2 =
      (1 + s * (y : E3) 2) * (1 - s * (y : E3) 2) := by
    linear_combination hS + ((y : E3) 1 ^ 2 + (y : E3) 2 ^ 2) * hs
  rw [Complex.normSq_apply, stereoC_re, stereoC_im, eq_div_iff hd]
  field_simp
  linear_combination key

lemma gwIsoKD_normSq_mul (s : ℝ) (hs : s ^ 2 = 1) (y : S2) (h1 : s * (y : E3) 2 ≠ 1)
    (h2 : -s * (y : E3) 2 ≠ 1) :
    Complex.normSq (stereoC s y) * Complex.normSq (stereoC (-s) y) = 1 := by
  have hs' : (-s) ^ 2 = 1 := by rw [neg_sq]; exact hs
  rw [gwIsoKD_normSq_stereo s hs y h1, gwIsoKD_normSq_stereo (-s) hs' y h2]
  have hd1 : 1 - s * (y : E3) 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hd2 : 1 - -s * (y : E3) 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hd1 hd2)]
  ring

/-! ## 2. The conditions on the atlas -/

section Charts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E}

omit [FiniteDimensional ℝ E] in
/-- The nodal points of the atlas lie in the one nodal pair. -/
lemma gwIsoKD_nodes_of_std (A : SectionAtlas (E := E) sphereNode u) (j j' : Fin A.nn) :
    A.node j = A.node j' ∨ s(A.node j, A.node j') ∈ sphereNode.nodes := by
  have hmem : s(pt 2, -pt 2) ∈ sphereNode.nodes := rfl
  rcases gwIsoKI_node_cases (A := A) j with h | h <;>
    rcases gwIsoKI_node_cases (A := A) j' with h' | h'
  · exact Or.inl (h.trans h'.symm)
  · exact Or.inr (by rw [h, h']; exact hmem)
  · exact Or.inr (by rw [Sym2.eq_swap, h, h']; exact hmem)
  · exact Or.inl (h.trans h'.symm)

/-- **The stereographic neck charts satisfy `gwIsoKD_Charts`**: onto `ℂ`, smooth with smooth
inverses, and the neck function of one neck vanishes on the part `s ≥ 0` of the other, since
`|σ_s| |σ_{-s}| = 1` and `e^{-π} < 1`. -/
theorem gwIsoKD_charts_of_std {q : E} {A : SectionAtlas (E := E) sphereNode (fun _ => q)}
    (hF : gwIsoKI_Far A) (hS : gwIso2_IsStd A) : gwIsoKD_Charts A where
  target := hF.target
  smooth j y hy := by
    obtain ⟨⟨s, hs, hj⟩, -⟩ := hS j
    rw [hj] at hy ⊢
    exact contMDiffAt_holChart s hs hy
  smooth_symm j := by
    obtain ⟨⟨s, hs, hj⟩, -⟩ := hS j
    rw [hj]
    exact contMDiff_holChart_symm s hs
  avoid := hF.avoid
  sep j j' hne p hp hz := by
    obtain ⟨⟨s, hs, hj⟩, h0j⟩ := hS j
    obtain ⟨⟨s', hs', hj'⟩, h0j'⟩ := hS j'
    have hss : s' = -s := by
      have h : (s' - s) * (s' + s) = 0 := by linear_combination hs' - hs
      rcases mul_eq_zero.1 h with h | h
      · exfalso
        have e : s' = s := sub_eq_zero.1 h
        subst e
        refine hF.apart j j' hne ?_
        have h1 := (A.isHol j').1
        rw [hj'] at h1
        rw [hj]
        exact h1
      · linarith
    subst hss
    have ht : expPolar p ∈ (A.hol j).target := by rw [hF.target j]; trivial
    have hyj : sphereNode.polar (A.hol j) p ∈ (A.hol j).source := sphereNode.polar_mem_source ht
    have hval : A.hol j (sphereNode.polar (A.hol j) p) = expPolar p := by
      rw [NodalSurface.polar_eq, (A.hol j).right_inv ht]
    have hyj' := zSet_sub (hF.target j') hz
    have hn' := norm_le_of_mem_zSet (hF.target j') hz
    rw [h0j'] at hn'
    set y := sphereNode.polar (A.hol j) p
    rw [hj] at hyj hval
    rw [hj'] at hyj' hn'
    set Y : E3 := (show S2 from y).1 with hY
    have h1 : s * Y 2 ≠ 1 := hyj
    have h2 : -s * Y 2 ≠ 1 := hyj'
    have hprod := gwIsoKD_normSq_mul s hs (show S2 from y) h1 h2
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hprod
    change ‖stereoC s Y‖ ^ 2 * ‖stereoC (-s) Y‖ ^ 2 = 1 at hprod
    have ha : ‖stereoC s Y‖ ≤ 1 := by
      have hv : ‖stereoC s Y‖ = ‖expPolar p‖ := congrArg norm hval
      rw [hv, norm_expPolar, Real.exp_le_one_iff]
      rw [h0j] at hp
      nlinarith [Real.pi_pos]
    have hb : ‖stereoC (-s) Y‖ < 1 := by
      have hr : rN 0 < 1 := by rw [rN, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
      exact lt_of_le_of_lt hn' hr
    have ha0 := norm_nonneg (stereoC s Y)
    have hb0 := norm_nonneg (stereoC (-s) Y)
    have hab : ‖stereoC s Y‖ * ‖stereoC (-s) Y‖ < 1 := by nlinarith
    nlinarith [mul_nonneg ha0 hb0]
  sepN j j' hne hz := hF.apart j' j (Ne.symm hne) (zSet_sub (hF.target j') hz)

end Charts

/-! ## 3. The atlas at the constant map -/

section Atlas0

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E}

lemma gwIsoKD_tcc (a b c : E) :
    tangentCoordChange 𝓘(ℝ, E) a b c = ContinuousLinearMap.id ℝ E := by
  rw [tangentCoordChange_def]
  simp [fderivWithin_univ, chartAt_self_eq]

lemma gwIsoKD_mem_source (a b : E) : a ∈ (extChartAt 𝓘(ℝ, E) b).source := by
  simp [chartAt_self_eq]

/-- The atlas `A` along `u`, read along the constant map `0`; the charts of `E` are global. -/
def gwIsoKD_atlas0 (A : SectionAtlas (E := E) sphereNode u) :
    SectionAtlas (E := E) sphereNode (fun _ => (0 : E)) where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p hp := ⟨(A.disc_chart i p hp).1, gwIsoKD_mem_source _ _⟩
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart j p hp := ⟨(A.neck_chart j p hp).1, gwIsoKD_mem_source _ _⟩
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

variable (A : SectionAtlas (E := E) sphereNode u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

lemma gwIsoKD_isRep_iff (η : Section E sphereNode) (v : (blocks A δ h0 hmono) 0) :
    IsRep (A := gwIsoKD_atlas0 A) η v ↔ IsRep (A := A) η v := by
  have hd : ∀ i k, discRep (gwIsoKD_atlas0 A) i k η = discRep A i k η := fun i k => by
    funext p; simp only [discRep, gwIsoKD_tcc]; rfl
  have hn : ∀ j k, neckRep (gwIsoKD_atlas0 A) j k η = neckRep A j k η := fun j k => by
    funext p; simp only [neckRep, gwIsoKD_tcc]; rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i k => (h1 i k).trans (EventuallyEq.of_eq (hd i k)),
      fun j k => ⟨(h2 j k).1, (h2 j k).2.trans (EventuallyEq.of_eq (hn j k))⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i k => (h1 i k).trans (EventuallyEq.of_eq (hd i k).symm),
      fun j k => ⟨(h2 j k).1, (h2 j k).2.trans (EventuallyEq.of_eq (hn j k).symm)⟩⟩

lemma gwIsoKD_isContSection_iff (η : Section E sphereNode) :
    IsContSection u η ↔ IsContSection (fun _ : sphereNode.S => (0 : E)) η := by
  unfold IsContSection
  simp only [gwIsoKD_tcc]

/-- **The space of sections along `u` is the one along `0`** (`Q = E`, `TQ` trivial). -/
theorem gwIsoKD_sectionSpace_eq :
    sectionSpace A δ h0 hmono = sectionSpace (gwIsoKD_atlas0 A) δ h0 hmono := by
  have h : sectionsSub A δ h0 hmono = sectionsSub (gwIsoKD_atlas0 A) δ h0 hmono := by
    ext v
    constructor
    · rintro ⟨η, hc, hm, hr⟩
      exact ⟨η, (gwIsoKD_isContSection_iff η).1 hc, hm,
        (gwIsoKD_isRep_iff A δ h0 hmono η v).2 hr⟩
    · rintro ⟨η, hc, hm, hr⟩
      exact ⟨η, (gwIsoKD_isContSection_iff η).2 hc, hm,
        (gwIsoKD_isRep_iff A δ h0 hmono η v).1 hr⟩
  unfold sectionSpace; rw [h]; rfl

/-- **The smooth sections are dense at the self-node** (Memoir p. 66, `H^{3,δ₀}_c(S², u*TQ)` is
an sc-subspace of the block space): for every `u : S² → E` and every atlas with the
stereographic neck charts and `gwIsoKI_Far`, e.g. those of `gwIsoKW_exists_atlas`. -/
theorem gwIsoKD_sectionsDense (hF : gwIsoKI_Far A) (hS : gwIso2_IsStd A) :
    SectionsDense A δ h0 hmono := by
  unfold SectionsDense
  rw [gwIsoKD_sectionSpace_eq]
  have hF0 : gwIsoKI_Far (gwIsoKD_atlas0 A) := ⟨hF.target, hF.avoid, hF.apart⟩
  have hS0 : gwIso2_IsStd (gwIsoKD_atlas0 A) := hS
  exact gwIsoKD_sectionsDense_of (gwIsoKD_charts_of_std hF0 hS0) S2_target
    (gwIsoKD_nodes_of_std _) δ h0 hmono

end Atlas0

/-! ## 4. The splicing with the density -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The vectors of `gwIsoKW_witness` on a given atlas with the stereographic neck charts. -/
theorem gwIsoKD_moved_of {u : S2 → E} (A : SectionAtlas (E := E) sphereNode u) (S : gwIso_Sym A)
    (j : Fin A.nn) (hA : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (e : E) (he : e ≠ 0)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : δ 0 < 2 * Real.pi)
    {β : ℝ → ℝ} (hβ : IsCutoff β) : ∃ v, v ∈ sectionSpace A δ h0 hmono ∧ v ≠ 0 ∧
      gwIso_Tlvl A S δ h0 hmono 0 v = -v ∧ gwIso_Tlvl A S δ h0 hmono 0 v ≠ v ∧
      ∀ a : ℂ, ‖a‖ < gwIsoKP_a1 A hF → gwIsoKP_proj S j hβ hF a v = v ∧
        gwIsoKP_proj S j hβ hF a (gwIso_Tlvl A S δ h0 hmono 0 v) =
          gwIso_Tlvl A S δ h0 hmono 0 v := by
  obtain ⟨hξ, hm⟩ := gwIso_mem_sec_iff.1 (gwIsoK_xi_mem e)
  have hrep := gwIso2_isRep_smoothBlocks hA hξ δ h0 hmono hδ
  set v := gwIso2_smoothBlocks hA hξ δ h0 hmono hδ
  have hv : v ∈ sectionSpace A δ h0 hmono := gwIso2_smoothBlocks_mem hA hξ δ h0 hmono hδ hm
  have hT : gwIso_Tlvl A S δ h0 hmono 0 v = -v := by
    have h1 := gwIso_isRep_pull (S := S) hrep
    rw [gwIsoK_xi_R] at h1
    rw [gwIso_isRep_unique h1 (hrep.smul (-1)), neg_one_smul]
  have hv0 : v ≠ 0 := by
    intro h0v
    obtain ⟨k, hk⟩ : ∃ k, crd k e ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine he ((Module.finBasis ℝ E).ext_elem fun k => ?_)
      simp only [map_zero]
      exact hcon k
    have h1 : neckRep A j k (gwIsoK_xi e) =ᵐ[cyl] 0 := by
      refine (hrep.2 j k).2.symm.trans ?_
      rw [h0v]
      exact val_zero_ae
    have hle : (volume : Measure (ℝ × ℝ)).restrict openStrip ≤ cyl := by
      rw [cyl_eq_vol_restrict]; exact Measure.restrict_mono openStrip_sub le_rfl
    have h3 := Measure.eqOn_open_of_ae_eq (h1.filter_mono (ae_mono hle))
      (isOpen_univ.prod isOpen_Ioo) (gwIso2_continuous_neckRep hA hξ j k).continuousOn
      continuousOn_const
    exact gwIsoK_neckRep_xi_ne hA e j hk (h3 (show ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∈ openStrip from
      ⟨mem_univ _, by norm_num, by norm_num⟩))
  have hne : gwIso_Tlvl A S δ h0 hmono 0 v ≠ v := fun h => hv0 (by
    have h2 : -v = v := hT.symm.trans h
    have h3 : (2 : ℝ) • v = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel v
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero)
  have hfar : ∀ j' k, Van (Ioi 1) (valCLM _ _ (v.2 (j', k)).2) := fun j' k =>
    van_of_ae (hrep.2 j' k).2 fun x hx => gwIsoK_neckRep_xi_far hA e j' k (le_of_lt hx)
  refine ⟨v, hv, hv0, hT, hne, fun a ha => ?_⟩
  have hK : (a, v) ∈ gwIsoK_K S j δ h0 hmono hβ := by
    by_cases ha0 : a = 0
    · subst ha0; exact (gwIsoK_K_zero S j hβ v).2 hv
    refine (gwIsoK_K_iff_anti S j hβ ha0 (gwIsoKP_a1_half hF ha) v).2 ⟨hv, fun k => ?_⟩
    rw [gwIsoK_pair_apply]
    exact gwIsoK_anti_far hβ _ (Neck.four_lt_glLength ha0 (gwIsoKP_a1_half hF ha)).le _ _
      (hfar j k) (van_reflH (hfar (S.πn j) k) 0 0 fun s hs => by
        simp only [mem_Iio] at hs; simp only [mem_Ioi]; linarith)
  exact ⟨((gwIsoKP_K_iff S j hβ hF ha v).1 hK).2,
    ((gwIsoKP_K_iff S j hβ hF ha _).1 (gwIsoK_K_T S j hβ hK)).2⟩

/-- **Witness for the splicing at the self-node, with the density of the smooth sections**: for
every `u` and every `e ≠ 0` there are an `R`-symmetric atlas with the stereographic neck charts
and `gwIsoKI_Far`, and a neck `j`, such that for every weight sequence with `0 < δ₀ < 2π` and
every cut-off the smooth sections are dense (`gwIsoKD_sectionsDense`) and the sc-smooth splicing
`gwIsoKS_splicing` has its core over every `|a| < a₁` containing a vector `v ≠ 0` with
`R v = -v ≠ v`, together with `R v`. -/
theorem gwIsoKD_witness (u : S2 → E) (e : E) (he : e ≠ 0) :
    ∃ A : SectionAtlas (E := E) sphereNode u, ∃ S : gwIso_Sym A, ∃ j : Fin A.nn,
      ∃ hF : gwIsoKI_Far A, gwIso2_IsStd A ∧
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ0 : 0 < δ 0),
      δ 0 < 2 * Real.pi → ∀ {β : ℝ → ℝ} (hβ : IsCutoff β),
      ∃ hD : SectionsDense A δ h0 hmono, ∃ v : (sectionSc A δ h0 hmono hD) 0, v ≠ 0 ∧
        gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v = -v ∧
        gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v ≠ v ∧
        ∀ a : ℂ, ‖a‖ < gwIsoKP_a1 A hF →
          (a, v) ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core ∧
          (a, gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v) ∈
            (gwIsoKS_splicing S j hβ hF hD hδ0).core := by
  obtain ⟨A, -, ⟨S⟩, hA, hF⟩ := gwIsoKW_exists_atlas (E := E) u
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  refine ⟨A, S, j, hF, hA, fun δ h0 hmono hδ0 hδ β hβ => ?_⟩
  have hD := gwIsoKD_sectionsDense A δ h0 hmono hF hA
  refine ⟨hD, ?_⟩
  obtain ⟨v, hv, hv0, hT, hTne, hP⟩ := gwIsoKD_moved_of A S j hA hF e he δ h0 hmono hδ hβ
  let x : (sectionSc A δ h0 hmono hD) 0 := ⟨v, (ScBanach.mem_levelSub _).2 hv⟩
  have hg : ∀ y : (sectionSc A δ h0 hmono hD) 0,
      (gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 y).1 =
        gwIso_Tlvl A S δ h0 hmono 0 y.1 := fun y => by
    rcases gwIso_actG_cases A S δ h0 hmono (Multiplicative.ofAdd 1) 0 with ⟨h1, -⟩ | ⟨-, eg⟩
    · exact absurd h1 gwIso_one_ne_zero
    · rw [eg]
      change gwIso_TSc A S δ h0 hmono 0 y.1 = _
      rw [gwIso_TSc_zero]
  have hTx : gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 x = -x :=
    Subtype.ext ((hg x).trans hT)
  refine ⟨x, fun h => hv0 (congrArg Subtype.val h), hTx, fun h => hTne ?_, fun a ha => ⟨?_, ?_⟩⟩
  · rw [← hg x, h]
  · refine ⟨ha, Subtype.ext ?_⟩
    change (gwIsoKS_proj S j hβ hF hD a x).1 = v
    rw [gwIsoKS_proj_val]
    exact (hP a ha).1
  · refine ⟨ha, Subtype.ext ?_⟩
    change (gwIsoKS_proj S j hβ hF hD a _).1 = _
    rw [gwIsoKS_proj_val, hg]
    exact (hP a ha).2

end Witness

end GWMemoir
