import GWMemoir.S2QJ2Prop

/-!
# `S² × S²` with `J₁ ⊕ J₂ = Ψ₁^* j ⊕ Ψ₂^* j` at nonconstant centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
Proposition 4.25 (p. 121) and Proposition 4.8 (p. 104), for `Q = S² × S²` with
`Ψ₁^* j ⊕ Ψ₂^* j` and a centre `u = (u₁, u₂)` with `P_{k_i} = P₂ ∘ Ψ_i ∘ u_i`.  The index
theorem for `Ψ^* j` (`GWMemoir.S2DegLin.S2J.s2_derivOpAt_etaP`) needs the discs of the atlas of
`u_i` in the charts at `Ψ_i ∘ u_i`; the atlas of `u` built here has that property for both
projections.

* **`exists_atlas_pair`**: for continuous `u₁, u₂, v₁, v₂ : S² → S²`, an atlas of `u = (u₁, u₂)`
  with discs in the charts whose projections have discs in the charts at `v₁` and at `v₂`;
* `S2IdxAtlasJ`, `s2IdxAtlasJ_pull`: the index of `f_{u_i}` for `Ψ^* j` on one atlas;
* **`derivOpAt_j3F_index`**, `prop_4_23_j3F`, `prop_4_8_j3F`, **`prop_4_8_j3_memoir`**: index
  `(2 + 2k₁) + (2 + 2k₂)` and Propositions 4.23, 4.25 and 4.8;
* **`prop_4_8_j3_frozen_memoir`**: a witness with `Ψ = Ψ_κ` (`Ψ_κ^* j ≠ j`) at the nonconstant
  centre `(Ψ_κ⁻¹, Ψ_κ⁻¹)`, whose image lies in no chart; index `6 + 6`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

/-! ## 1. The atlas -/

/-- **An atlas of `u = (u₁, u₂)` whose projections have discs in the charts at `v₁` and `v₂`.** -/
theorem exists_atlas_pair {u₁ u₂ v₁ v₂ : sphere3.S → S2} (hu₁ : Continuous u₁)
    (hu₂ : Continuous u₂) (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) :
    ∃ B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂), DiscsInCharts B ∧
      DiscsInChartsAt v₁ (pkFst B) ∧ DiscsInChartsAt v₂ (pkSnd B) := by
  have hW : ∀ z : sphere3.S, ∃ ε > 0, ∀ w ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
      w ∈ (extChartAt 𝓘(ℝ, E2) z).target ∧
        (u₁ ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (u₁ z)).source ∧
          u₂ ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (u₂ z)).source) ∧
        v₁ ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (v₁ z)).source ∧
        v₂ ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (v₂ z)).source := by
    intro z
    have h1 : (extChartAt 𝓘(ℝ, E2) z).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) :=
      extChartAt_target_mem_nhds z
    have h2 : ∀ v : sphere3.S → S2, Continuous v →
        (fun w => v ((extChartAt 𝓘(ℝ, E2) z).symm w)) ⁻¹' (extChartAt 𝓘(ℝ, E2) (v z)).source
          ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := fun v hv => by
      have hc : ContinuousAt (fun w => v ((extChartAt 𝓘(ℝ, E2) z).symm w))
          (extChartAt 𝓘(ℝ, E2) z z) :=
        hv.continuousAt.comp (continuousAt_extChartAt_symm z)
      refine hc.preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact extChartAt_source_mem_nhds (v z)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem h1 (Filter.inter_mem (Filter.inter_mem (h2 u₁ hu₁) (h2 u₂ hu₂))
        (Filter.inter_mem (h2 v₁ hv₁) (h2 v₂ hv₂))))
    exact ⟨ε, hε, fun w hw => hball hw⟩
  choose ε hε hball using hW
  set U : sphere3.S → Set sphere3.S := fun z => (extChartAt 𝓘(ℝ, E2) z).source ∩
    (extChartAt 𝓘(ℝ, E2) z) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z / 4) with hU
  have hUo : ∀ z, IsOpen (U z) := fun z =>
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  have hUz : ∀ z, z ∈ U z := fun z =>
    ⟨mem_extChartAt_source z, Metric.mem_ball_self (by linarith [hε z])⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun y _ => mem_iUnion.2 ⟨y, hUz y⟩)
  have hplace : ∀ z (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 →
      sphere3.place z (ε z) p ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z) := by
    intro z p hp
    rw [Metric.mem_ball, NodalSurface.place, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hε z).le]
    have hn :
        ‖EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single 1 (p.2 - 1 / 2)‖ < 1 := by
      have := norm_sq_single_add_single p.1 (p.2 - 1 / 2)
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) p.1 +
        EuclideanSpace.single 1 (p.2 - 1 / 2))]
    have := hε z
    nlinarith
  have hKP : ∀ p ∈ KP, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 := fun p hp => by
    simp only [KP, mem_ofPred_eq] at hp; linarith
  refine ⟨{
    nd := t.card
    center := fun i => (t.equivFin.symm i).1
    ε := fun i => ε (t.equivFin.symm i).1
    ε_pos := fun i => hε _
    disc_chart := fun i p hp => ⟨(hball _ _ (hplace _ p (by linarith))).1,
      uPair_mem_source.2 (hball _ _ (hplace _ p (by linarith))).2.1⟩
    disc_avoid := fun i p _ q hq => absurd hq (notMem_empty q)
    nn := 0
    node := Fin.elim0
    hol := Fin.elim0
    s0 := Fin.elim0
    isHol := fun j => j.elim0
    neck_chart := fun j => j.elim0
    node_nodal := fun j => j.elim0
    nodal_node := fun q hq => absurd hq (notMem_empty q)
    cover := fun y => Or.inl ?_ },
    fun i p hp => uPair_mem_source.2 (hball _ _ (hplace _ p (hKP p hp))).2.1,
    fun i p hp => (hball _ _ (hplace _ p (hKP p hp))).2.2.1,
    fun i p hp => (hball _ _ (hplace _ p (hKP p hp))).2.2.2⟩
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  obtain ⟨hys, hyb⟩ := hyz
  refine ⟨t.equivFin ⟨z, hzt⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  set w : E2 := (ε z)⁻¹ • (extChartAt 𝓘(ℝ, E2) z y - extChartAt 𝓘(ℝ, E2) z z) with hw
  have hεz := hε z
  have hwn : ‖w‖ < 1 / 4 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hεz.le), ← dist_eq_norm]
    rw [mem_preimage, Metric.mem_ball] at hyb
    rw [inv_mul_lt_iff₀ hεz]; linarith
  refine ⟨(w 0, w 1 + 1 / 2), ?_, ?_⟩
  · have h := norm_sq_single_add_single (w 0) (w 1)
    rw [single_add_single_eq] at h
    simp only [add_sub_cancel_right]
    nlinarith [norm_nonneg w]
  · have hpl : sphere3.place z (ε z) (w 0, w 1 + 1 / 2) = extChartAt 𝓘(ℝ, E2) z y := by
      rw [NodalSurface.place]
      simp only [add_sub_cancel_right]
      rw [single_add_single_eq, hw, smul_smul, mul_inv_cancel₀ hεz.ne', one_smul,
        add_sub_cancel]
    rw [NodalSurface.discPt, hpl, (extChartAt 𝓘(ℝ, E2) z).left_inv hys]

/-! ## 2. The index of a factor on one atlas -/

/-- **The index of `f_u` for `J` on the atlas `A` is `n`.** -/
def S2IdxAtlasJ (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
    (hA : DiscsInCharts A) (n : ℤ) : Prop :=
  ∀ (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 →
    ∀ (x : (S2DegLin.s2SecSc hu hA δ h0 hmono) 1)
      (hx : x ∈ (S2DegLin.s2SecSc hu hA δ h0 hmono).lvlSet
        (ball 0 (S2DegLin.s2EtaRad J hu hA)) 1)
      (hs : x ∈ (S2DegLin.s2SecSc hu hA δ h0 hmono).smoothLvl 1),
      IsScFredholm (derivOpAt (S2DegLin.S2J.isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) hx hs) ∧
        scIndex (derivOpAt (S2DegLin.S2J.isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) hx hs) = n

/-- **`J = Ψ^* j`** on an atlas with discs in the charts at `Ψ ∘ u`: index `2 + 2k` when
`P_k = P₂ ∘ Ψ ∘ u`. -/
theorem s2IdxAtlasJ_pull (Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) {u : sphere3.S → S2}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
    (hA : DiscsInCharts A) (hD : DiscsInChartsAt (S2DegLin.S2J.s2Pv Ψ u) A) {k : ℕ}
    (hk : ∀ y : sphere3.S, projK k y = P2 (Ψ (u y))) :
    S2IdxAtlasJ (nodeKT_pullJ Ψ jStd) hu hA (2 + 2 * k) := by
  intro G δ h0 hmono hδ x hx hs
  obtain ⟨G'⟩ := exists_glueData sphere3_chartsOnto (reAtlasD (S2DegLin.S2J.s2Pv Ψ u) A hD) rfl
  exact S2DegLin.S2J.s2_derivOpAt_etaP Ψ hu hA G hD G' δ h0 hmono hk hδ hx hs

/-! ## 3. The index on `S² × S²` -/

section Index

variable (J₁ J₂ : AlmostComplexStructure E2 S2) {u₁ u₂ : sphere3.S → S2}
  (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁) (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂)
  {B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)} (hB : DiscsInCharts B) (G : GlueData B)
  (G₁ : GlueData (pkFst B)) (G₂ : GlueData (pkSnd B))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0) {n₁ n₂ : ℤ}
  (h₁ : S2IdxAtlasJ J₁ hu₁ (pkFst_dic hB) n₁) (h₂ : S2IdxAtlasJ J₂ hu₂ (pkSnd_dic hB) n₂)

include hδ G₁ G₂ h₁ h₂ in
/-- **Proposition 4.23 (1) on `S² × S²` at `u = (u₁, u₂)`**: index `n₁ + n₂`. -/
theorem derivOpAt_j3F_index {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) 1)
    (hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) hx hs) ∧
      scIndex (derivOpAt (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) hx hs) = n₁ + n₂ := by
  obtain ⟨e1, e2⟩ := h₁ G₁ δ h0 hmono hδ _ (j2_split_lvlSet hx).1
    (j2_split_smooth hs).1
  obtain ⟨e3, e4⟩ := h₂ G₂ δ h0 hmono hδ _ (j2_split_lvlSet hx).2
    (j2_split_smooth hs).2
  obtain ⟨h5, h6⟩ := ineg_prodMap_isScFredholm e1 e3
  obtain ⟨h7, h8⟩ := S2DegLin.S2J.isScFredholm_comp_scIso' h5 (pkSecIso hu₁ hu₂ hB δ h0 hmono)
  obtain ⟨h9, h10⟩ := isScFredholm_scIso_comp h7 (j2FibIso J₁ J₂ hu₁ hu₂ hB δ h0 hmono).symm
  rw [derivOpAt_j2F J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hx hs]
  exact ⟨h9, by rw [h10, h8, h6, e2, e4]⟩

include hδ G₁ G₂ h₁ h₂ in
theorem j3F_fderiv_isFredholm (m : ℕ) (p₀ : (pkSec4 hu₁ hu₂ hB δ h0 hmono) m)
    (hp : (pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase m p₀ ∈ ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono))
    (hsm : (pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase m p₀ ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smooth) :
    (fderiv ℝ (levelMap (j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) m) p₀).IsFredholm := by
  obtain ⟨x, hx1⟩ := ((pkSec4 hu₁ hu₂ hB δ h0 hmono).mem_smooth_iff.1 hsm) 1
  have hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0
      (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) 1 :=
    by rw [ScBanach.mem_lvlSet, hx1]; exact hp
  have hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1 := by
    change (pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase 1 x ∈
      ((pkSec4 hu₁ hu₂ hB δ h0 hmono).smooth : Set ((pkSec4 hu₁ hu₂ hB δ h0 hmono) 0))
    rw [hx1]; exact hsm
  rw [ncLoc_fderiv_levelMap (mapsTo_level_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono)
    (contDiff_levelMap_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono)
    isOpen_ball (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) hx hs m hx1.symm]
  obtain ⟨s⟩ := (derivOpAt_j3F_index J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx hs).1
  exact s.isFredholm m

include hδ G₁ G₂ h₁ h₂ in
/-- **Memoir Proposition 4.23 on `S² × S²` at `u = (u₁, u₂)`**, on the ball; index
`n₁ + n₂`. -/
theorem prop_4_23_j3F :
    Prop_4_23 (ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) (j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) ⊥ ⊤
      (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) := by
  refine ⟨⟨fun x hx hs => (derivOpAt_j3F_index J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx
      hs).1, fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 (contDiff_levelMap_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono),
    ncLoc_prop_4_23_3_of (mapsTo_level_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono)
      (contDiff_levelMap_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono)
      isOpen_ball (j3F_fderiv_isFredholm J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂)⟩
  rw [(derivOpAt_j3F_index J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx hs).2,
    (derivOpAt_j3F_index J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx' hs').2]

include hδ G₁ G₂ h₁ h₂ in
/-- **Memoir Proposition 4.8 on `S² × S²` at `u = (u₁, u₂)`**, on the ball. -/
theorem prop_4_8_j3F :
    Prop_4_8 (ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) (j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) :=
  ncLoc_prop_4_8 isOpen_ball (mem_ball_self (j2Rad_pos J₁ J₂ hu₁ hu₂ hB δ h0 hmono))
    (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono)
    (prop_4_23_j3F J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂)
    (prop_4_25_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono)


end Index

/-! ## 4. The statements in memoir form -/

/-- **Propositions 4.23, 4.25 and 4.8 on `S² × S²` for `Ψ₁^* j ⊕ Ψ₂^* j`, in memoir form**, at
`u = (u₁, u₂)` with `P_{k_i} = P₂ ∘ Ψ_i ∘ u_i`: an atlas of `u` with discs in the charts and glue
data exist, and for every weight sequence with `δ₀ > 0` there is a ball of positive radius on
which `f_u` represents the section, its linearization at every smooth point is sc-Fredholm of
index `(2 + 2k₁) + (2 + 2k₂)`, and Propositions 4.23, 4.25 and 4.8 hold. -/
theorem prop_4_8_j3_memoir {u₁ u₂ : sphere3.S → S2}
    (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁) (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂)
    {Ψ₁ Ψ₂ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} {J₁ J₂ : AlmostComplexStructure E2 S2}
    (hJ₁ : J₁ = nodeKT_pullJ Ψ₁ jStd) (hJ₂ : J₂ = nodeKT_pullJ Ψ₂ jStd) {k₁ k₂ : ℕ}
    (hk₁ : ∀ y : sphere3.S, projK k₁ y = P2 (Ψ₁ (u₁ y)))
    (hk₂ : ∀ y : sphere3.S, projK k₂ y = P2 (Ψ₂ (u₂ y))) :
    ∃ (A : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)) (hA : DiscsInCharts A) (G : GlueData A),
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 → ∃ r > 0,
        (∀ x ∈ ball (0 : (qSecSc (contMDiff_uPair hu₁ hu₂) hA δ h0 hmono) 0) r,
          ∃ η : Section E4 sphere3, IsContSection (uPair u₁ u₂) η ∧ IsRep η x.1 ∧
            IsFormRep (qFu (q2J J₁ J₂) q4LocalAddition (uPair u₁ u₂) η)
              (qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono x).1) ∧
        ∃ hf : IsScSmooth (ball 0 r)
            (qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono),
          (∀ (x : (qSecSc (contMDiff_uPair hu₁ hu₂) hA δ h0 hmono) 1)
            (hx : x ∈ (qSecSc (contMDiff_uPair hu₁ hu₂) hA δ h0 hmono).lvlSet (ball 0 r) 1)
            (hs : x ∈ (qSecSc (contMDiff_uPair hu₁ hu₂) hA δ h0 hmono).smoothLvl 1),
            IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) =
              (2 + 2 * k₁) + (2 + 2 * k₂)) ∧
          Prop_4_23 (ball 0 r)
            (qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono) ⊥ ⊤ hf ∧
          Prop_4_25 (ball 0 r)
            (qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono) ⊥ ⊤ ∧
          Prop_4_8 (ball 0 r)
            (qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono) := by
  obtain ⟨B, hB, hD₁, hD₂⟩ := exists_atlas_pair hu₁.continuous hu₂.continuous
    (Ψ₁.continuous.comp hu₁.continuous) (Ψ₂.continuous.comp hu₂.continuous)
  have h₁ : S2IdxAtlasJ J₁ hu₁ (pkFst_dic hB) (2 + 2 * k₁) := by
    rw [hJ₁]; exact s2IdxAtlasJ_pull Ψ₁ hu₁ (pkFst_dic hB) hD₁ hk₁
  have h₂ : S2IdxAtlasJ J₂ hu₂ (pkSnd_dic hB) (2 + 2 * k₂) := by
    rw [hJ₂]; exact s2IdxAtlasJ_pull Ψ₂ hu₂ (pkSnd_dic hB) hD₂ hk₂
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto B rfl
  obtain ⟨G₁⟩ := exists_glueData sphere3_chartsOnto (pkFst B) rfl
  obtain ⟨G₂⟩ := exists_glueData sphere3_chartsOnto (pkSnd B) rfl
  refine ⟨B, hB, G, fun δ h0 hmono hδ => ⟨j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono,
      j2Rad_pos J₁ J₂ hu₁ hu₂ hB δ h0 hmono,
      fun x hx => qF_exists_rep_ball (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0
        hmono (mem_ball_zero_iff.2 (j2Rad_spec J₁ J₂ hu₁ hu₂ hB δ h0 hmono hx).1),
      isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono,
      fun x hx hs => derivOpAt_j3F_index J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx hs,
      prop_4_23_j3F J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂,
      prop_4_25_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono,
      prop_4_8_j3F J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂⟩⟩


/-- **A witness with `Ψ ≠ id` at a nonconstant centre**: for the frozen `Ψ = Ψ_κ` (`κ ≠ κ₀`,
so `Ψ^* j ≠ j`) and `J₁ = J₂ = Ψ^* j`, at `u = (Ψ⁻¹, Ψ⁻¹)`, whose image lies in no chart of
`S² × S²`, the conclusions of `prop_4_8_j3_memoir` hold with index `6 + 6`
(`P₂ ∘ Ψ ∘ Ψ⁻¹ = P₂`). -/
theorem prop_4_8_j3_frozen_memoir {κ₀ : ℂ} {h0 : κ₀ ≠ 0} {h1 : κ₀ ≠ 1} {κ : ℂ}
    (hκ : ‖κ - κ₀‖ < nodeKT_eps h0 h1) (hne : κ ≠ κ₀) :
    nodeKT_jFrozen hκ ≠ jStd ∧
    (∀ x : Q4, ¬ range (uPair ((nodeKT_PsiD hκ).symm : S2 → S2) (nodeKT_PsiD hκ).symm) ⊆
      (chartAt E4 x).source) ∧
    ∃ (A : SectionAtlas (E := E4) sphere3
        (uPair ((nodeKT_PsiD hκ).symm : S2 → S2) (nodeKT_PsiD hκ).symm))
      (hA : DiscsInCharts A) (G : GlueData A),
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 → ∃ r > 0,
        ∃ hf : IsScSmooth (ball 0 r) (qF (q2J (nodeKT_jFrozen hκ) (nodeKT_jFrozen hκ))
            q4LocalAddition (contMDiff_uPair (nodeKT_PsiD hκ).symm.contMDiff
              (nodeKT_PsiD hκ).symm.contMDiff) hA G δ h0 hmono),
          (∀ (x : (qSecSc (contMDiff_uPair (nodeKT_PsiD hκ).symm.contMDiff
              (nodeKT_PsiD hκ).symm.contMDiff) hA δ h0 hmono) 1)
            (hx : x ∈ (qSecSc (contMDiff_uPair (nodeKT_PsiD hκ).symm.contMDiff
              (nodeKT_PsiD hκ).symm.contMDiff) hA δ h0 hmono).lvlSet (ball 0 r) 1)
            (hs : x ∈ (qSecSc (contMDiff_uPair (nodeKT_PsiD hκ).symm.contMDiff
              (nodeKT_PsiD hκ).symm.contMDiff) hA δ h0 hmono).smoothLvl 1),
            IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = 6 + 6) ∧
          Prop_4_23 (ball 0 r) (qF (q2J (nodeKT_jFrozen hκ) (nodeKT_jFrozen hκ))
            q4LocalAddition (contMDiff_uPair (nodeKT_PsiD hκ).symm.contMDiff
              (nodeKT_PsiD hκ).symm.contMDiff) hA G δ h0 hmono) ⊥ ⊤ hf ∧
          Prop_4_8 (ball 0 r) (qF (q2J (nodeKT_jFrozen hκ) (nodeKT_jFrozen hκ))
            q4LocalAddition (contMDiff_uPair (nodeKT_PsiD hκ).symm.contMDiff
              (nodeKT_PsiD hκ).symm.contMDiff) hA G δ h0 hmono) := by
  set Ψ := nodeKT_PsiD hκ
  have hk : ∀ y : sphere3.S, projK 2 y = P2 (Ψ (Ψ.symm y)) := fun y =>
    Eq.trans rfl (congrArg P2 (Ψ.apply_symm_apply y).symm)
  refine ⟨S2DegLin.S2J.nodeKT_jFrozen_ne_jStd hκ hne,
    pk_range_not_chart (Or.inl Ψ.symm.surjective), ?_⟩
  obtain ⟨A, hA, G, hP⟩ := prop_4_8_j3_memoir Ψ.symm.contMDiff Ψ.symm.contMDiff
    (J₁ := nodeKT_jFrozen hκ) (J₂ := nodeKT_jFrozen hκ) rfl rfl hk hk
  refine ⟨A, hA, G, fun δ h0 hmono hδ => ?_⟩
  obtain ⟨r, hr, -, hf, h2, h3, -, h4⟩ := hP δ h0 hmono hδ
  exact ⟨r, hr, hf, h2, h3, h4⟩

end S2Q

end GWMemoir
