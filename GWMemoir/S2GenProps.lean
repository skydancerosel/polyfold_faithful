import GWMemoir.S2GenIso
import GWMemoir.S2RegMain
import GWMemoir.AtlasSecGW

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 for `f_u` at a rotation `u = ρ` of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Proposition 4.7 (p. 102), Proposition 4.8 (p. 104), Proposition 4.23 (p. 118) and
Proposition 4.25 (p. 121), on `sphere3`, `Q = S²` with `J = jStd` and the radial local addition,
at the centre `u = ρ = rotS R` for a rotation `R` of `ℝ³` (`IsRot`), a smooth map `S² → S²` of
degree `1` which is holomorphic for `jStd`.  Here `ρ*TS² ≅ TS² ≅ O(2)` and the index is
`2 + 4 · 1 = 6`.

The tangent map `dρ : TS² → ρ*TS²` is a bundle isomorphism which is smooth in the charts
(`bunSmooth_rot`, through `contMDiffAt_tcMat`) and intertwines `jStd` (`jStd_rot`).  By
`GWMemoir.exists_bunSecIso` and `GWMemoir.exists_bunFibIso` it gives sc-isomorphisms `I` of the
section spaces and `K` of the fibres at `u = id` and at `u = ρ`, and by `s2Fu_rot`,
`f_ρ(dρ ∘ η) = dρ ∘ f_id(η)`.  So `K ∘ s2F ∘ I⁻¹` (with `s2F` the map of `GWMemoir.S2BlkSc` at
`u = id`) represents `f_ρ` on `I(ball)`, and the propositions at `u = id`
(`GWMemoir.S2RegMain`) carry over through the conjugation lemmas of `GWMemoir.AtlasSecTransfer`.

* `bunCharts_rot`, `bunCharts_rot_symm`, `bunSmooth_rot`, `bunSmooth_rot_symm`: the bundle maps
  `dρ` and `dρ⁻¹`;
* `rotAtlas`, `rotSecSc`, `rotFibSc`: the atlas of `ρ` with the disc charts of `A`, the section
  space and the fibre at `ρ`; `exists_rotSecIso`, `exists_rotFibIso`;
* `RotCentreProps`: the statement at the centre `ρ`; **`s2Gen_rot`**: it holds for every rotation;
* **`s2Gen_rot_witness`**: with the half-turn `ρ ≠ id`, an atlas with discs in the charts, glue
  data and `δ_n = n + 1`, the statement holds on a ball of positive radius.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The bundle map `dρ` -/

variable (R : E3 ≃ₗᵢ[ℝ] E3)

lemma bunCharts_rot : BunCharts ncMU (rotS R) := fun _ _ h => (rotS_mem_chart_iff R).2 h

lemma bunCharts_rot_symm : BunCharts (rotS R) ncMU := fun _ _ h => (rotS_mem_chart_iff R).1 h

/-- `dρ` is smooth in the charts. -/
lemma bunSmooth_rot : BunSmooth ncMU (rotS R) (rotD R) := fun _ _ h =>
  contMDiffAt_tcMat (contMDiff_rotS R) h ((rotS_mem_chart_iff R).2 h)

lemma bunMat_rot_symm (c y : S2) :
    bunMat (rotS R) ncMU (fun y => rotD R.symm (rotS R y)) c y =
      tcMat (rotS R.symm) (rotS R c) (rotS R y) := by
  unfold tcMat
  rw [rotS_symm_rotS, rotS_symm_rotS]
  rfl

/-- `dρ⁻¹` is smooth in the charts. -/
lemma bunSmooth_rot_symm : BunSmooth (rotS R) ncMU fun y => rotD R.symm (rotS R y) :=
  fun c y₁ h => by
    have h2 := (rotS_mem_chart_iff R.symm (c := rotS R c) (y := rotS R y₁)).2 h
    refine ContMDiffAt.congr_of_eventuallyEq
      (f := fun y : S2 => tcMat (rotS R.symm) (rotS R c) (rotS R y)) ?_
      (Eventually.of_forall fun y => bunMat_rot_symm R c y)
    exact (contMDiffAt_tcMat (contMDiff_rotS R.symm) h h2).comp y₁ (contMDiff_rotS R y₁)

/-- `ρ ≠ id` for the half-turn. -/
theorem rotS_halfTurn_ne_id : rotS halfTurn ≠ id := fun h => by
  have := congrArg (fun f : S2 → S2 => ((f (pt 0) : S2) : E3) 0) h
  simp [halfTurn_apply, pt] at this
  norm_num at this

/-! ## 2. The spaces at `ρ` -/

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The atlas of `ρ` with the disc charts of `A`. -/
abbrev rotAtlas (A : SectionAtlas (E := E2) sphere3 ncMU) :
    SectionAtlas (E := E2) sphere3 (rotS R) :=
  reAtlas (rotS R) A (bunCharts_rot R)

/-- `H^{3,δ₀}_c(S², ρ*TS²)`. -/
abbrev rotSecSc : ScBanach :=
  sectionSc (rotAtlas R A) δ h0 hmono (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto
    (contMDiff_rotS R) (rotAtlas R A) (discsInCharts_reAtlas hA) δ h0 hmono)

/-- The fibre of `W` over `ρ`. -/
abbrev rotFibSc : ScBanach :=
  fibreSc jStd (rotAtlas R A) δ h0 hmono (formsDense_of_discsInCharts rfl sphere3_chartsOnto
    (contMDiff_rotS R) jStd (rotAtlas R A) (discsInCharts_reAtlas hA) δ h0 hmono)

/-- **`H^{3,δ₀}_c(S², TS²) ≅ H^{3,δ₀}_c(S², ρ*TS²)`** by `η ↦ dρ ∘ η`. -/
theorem exists_rotSecIso :
    ∃ I : ScIso (s2SecSc hA δ h0 hmono) (rotSecSc R hA δ h0 hmono),
      ∀ (η : Section E2 sphere3) (v : (s2SecSc hA δ h0 hmono) 0), IsRep η v.1 →
        IsRep (A := rotAtlas R A) (fun y => rotD R y (η y)) (I 0 v).1 :=
  exists_bunSecIso contMDiff_ncMU (contMDiff_rotS R) (bunSmooth_rot R) (bunSmooth_rot_symm R)
    (rotD_symm_rotD R) (rotD_rotD_symm R) (bunCharts_rot_symm R) hA δ h0 hmono _ _

variable {R}

/-- **The fibres over `id` and over `ρ` are sc-isomorphic** by `ξ ↦ dρ ∘ ξ`. -/
theorem exists_rotFibIso (hR : IsRot R) :
    ∃ K : ScIso (s2FibSc jStd hA δ h0 hmono) (rotFibSc R hA δ h0 hmono),
      ∀ (ξ : Form E2 sphere3) (v : (s2FibSc jStd hA δ h0 hmono) 0), IsFormRep ξ v.1 →
        IsFormRep (A := rotAtlas R A) (fun y => (rotD R y).comp (ξ y)) (K 0 v).1 :=
  exists_bunFibIso contMDiff_ncMU (contMDiff_rotS R) (bunSmooth_rot R) (bunSmooth_rot_symm R)
    (rotD_symm_rotD R) (rotD_rotD_symm R) (bunCharts_rot_symm R) hA δ h0 hmono
    (fun y v => jStd_rot hR y v) (fun y v => jStd_rot_symm hR y v) _ _

/-! ## 3. The propositions at `ρ` -/

variable (R) (G : GlueData A)

/-- **The statement at the centre `ρ`**: sc-isomorphisms `I` of the section spaces and `K` of the
fibres at `id` and `ρ`, mapping the representatives of `η` and `ξ` to those of `dρ ∘ η` and
`dρ ∘ ξ`, such that on the open set `U = I(ball(0, s2RegRad A))`, which contains `0`, the map
`g = K ∘ s2F ∘ I⁻¹` vanishes at `0`, represents `f_ρ` (every point of `U` represents a continuous
section `η` of `ρ*TS²` and `g` takes it to the representative of `f_ρ(η)`), and satisfies
Proposition 4.7, Proposition 4.23 with index `6` at every smooth point of `U`, Proposition 4.25
and Proposition 4.8. -/
def RotCentreProps : Prop :=
  ∃ (I : ScIso (s2SecSc hA δ h0 hmono) (rotSecSc R hA δ h0 hmono))
    (K : ScIso (s2FibSc jStd hA δ h0 hmono) (rotFibSc R hA δ h0 hmono))
    (hg : IsScSmooth ((I 0).symm ⁻¹' ball 0 (s2RegRad A))
      (scIsoConjMap I K (s2F jStd hA G δ h0 hmono))),
    (∀ (η : Section E2 sphere3) (v : (s2SecSc hA δ h0 hmono) 0), IsRep η v.1 →
      IsRep (A := rotAtlas R A) (fun y => rotD R y (η y)) (I 0 v).1) ∧
    (∀ (ξ : Form E2 sphere3) (v : (s2FibSc jStd hA δ h0 hmono) 0), IsFormRep ξ v.1 →
      IsFormRep (A := rotAtlas R A) (fun y => (rotD R y).comp (ξ y)) (K 0 v).1) ∧
    IsOpen ((I 0).symm ⁻¹' ball 0 (s2RegRad A)) ∧
    (0 : (rotSecSc R hA δ h0 hmono) 0) ∈ (I 0).symm ⁻¹' ball 0 (s2RegRad A) ∧
    scIsoConjMap I K (s2F jStd hA G δ h0 hmono) 0 = 0 ∧
    (∀ w ∈ (I 0).symm ⁻¹' ball 0 (s2RegRad A), ∃ η : Section E2 sphere3,
      IsContSection (rotS R) η ∧ IsRep (A := rotAtlas R A) η w.1 ∧
      IsFormRep (A := rotAtlas R A) (s2Fu jStd (rotS R) η)
        (scIsoConjMap I K (s2F jStd hA G δ h0 hmono) w).1) ∧
    Prop_4_7 ((I 0).symm ⁻¹' ball 0 (s2RegRad A)) (scIsoConjMap I K (s2F jStd hA G δ h0 hmono)) ∧
    Prop_4_23 ((I 0).symm ⁻¹' ball 0 (s2RegRad A)) (scIsoConjMap I K (s2F jStd hA G δ h0 hmono))
      ⊥ ⊤ hg ∧
    (∀ (x : (rotSecSc R hA δ h0 hmono) 1)
      (hx : x ∈ (rotSecSc R hA δ h0 hmono).lvlSet ((I 0).symm ⁻¹' ball 0 (s2RegRad A)) 1)
      (hs : x ∈ (rotSecSc R hA δ h0 hmono).smoothLvl 1),
      IsScFredholm (derivOpAt hg hx hs) ∧ scIndex (derivOpAt hg hx hs) = 6) ∧
    Prop_4_25 ((I 0).symm ⁻¹' ball 0 (s2RegRad A)) (scIsoConjMap I K (s2F jStd hA G δ h0 hmono))
      ⊥ ⊤ ∧
    Prop_4_8 ((I 0).symm ⁻¹' ball 0 (s2RegRad A)) (scIsoConjMap I K (s2F jStd hA G δ h0 hmono))

variable {R}

/-- On `I(ball)`, the conjugate represents `f_ρ`. -/
lemma rot_rep_ball (hR : IsRot R)
    (I : ScIso (s2SecSc hA δ h0 hmono) (rotSecSc R hA δ h0 hmono))
    (K : ScIso (s2FibSc jStd hA δ h0 hmono) (rotFibSc R hA δ h0 hmono))
    (hI : ∀ (η : Section E2 sphere3) (v : (s2SecSc hA δ h0 hmono) 0), IsRep η v.1 →
      IsRep (A := rotAtlas R A) (fun y => rotD R y (η y)) (I 0 v).1)
    (hK : ∀ (ξ : Form E2 sphere3) (v : (s2FibSc jStd hA δ h0 hmono) 0), IsFormRep ξ v.1 →
      IsFormRep (A := rotAtlas R A) (fun y => (rotD R y).comp (ξ y)) (K 0 v).1)
    (w : (rotSecSc R hA δ h0 hmono) 0) (hw : w ∈ (I 0).symm ⁻¹' ball 0 (s2RegRad A)) :
    ∃ η : Section E2 sphere3, IsContSection (rotS R) η ∧ IsRep (A := rotAtlas R A) η w.1 ∧
      IsFormRep (A := rotAtlas R A) (s2Fu jStd (rotS R) η)
        (scIsoConjMap I K (s2F jStd hA G δ h0 hmono) w).1 := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hA δ h0 hmono ((I 0).symm w)
  have hv : (I 0).symm w ∈ ball 0 (s2RegRad A) := hw
  have hrw : IsRep (A := rotAtlas R A) (fun y => rotD R y (η y)) w.1 := by
    have h := hI η _ hr
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  refine ⟨_, isCont_bun contMDiff_ncMU.continuous (bunSmooth_rot R) hc, hrw, ?_⟩
  have h2 := hK _ _ (s2F_rep_ball jStd hA G δ h0 hmono hc
    (ball_subset_ball (s2RegRad_le_rad A) hv) hr)
  have e : (fun y : sphere3.S => (rotD R y).comp (s2Fu jStd ncMU η y)) =
      s2Fu jStd (rotS R) (fun y : sphere3.S => rotD R y (η y)) :=
    funext fun y => (s2Fu_rot hR η y).symm
  exact e ▸ h2

/-- The conjugate vanishes at `0`. -/
lemma rot_conj_zero (I : ScIso (s2SecSc hA δ h0 hmono) (rotSecSc R hA δ h0 hmono))
    (K : ScIso (s2FibSc jStd hA δ h0 hmono) (rotFibSc R hA δ h0 hmono)) :
    scIsoConjMap I K (s2F jStd hA G δ h0 hmono) 0 = 0 := by
  change K 0 (s2F jStd hA G δ h0 hmono ((I 0).symm 0)) = 0
  rw [map_zero, s2F_zero, map_zero]

section Conj

variable (I : ScIso (s2SecSc hA δ h0 hmono) (rotSecSc R hA δ h0 hmono))
  (K : ScIso (s2FibSc jStd hA δ h0 hmono) (rotFibSc R hA δ h0 hmono))

lemma rot_conj_47 :
    Prop_4_7 ((I 0).symm ⁻¹' ball 0 (s2RegRad A)) (scIsoConjMap I K (s2F jStd hA G δ h0 hmono)) :=
  prop_4_7_conj I K isOpen_ball (prop_4_7_s2F_reg hA G δ h0 hmono)

lemma rot_conj_423 (hδ : 0 < δ 0) :
    Prop_4_23 ((I 0).symm ⁻¹' ball 0 (s2RegRad A)) (scIsoConjMap I K (s2F jStd hA G δ h0 hmono))
      ⊥ ⊤ (rot_conj_47 hA δ h0 hmono G I K).1 := by
  have h := prop_4_23_conj I K isOpen_ball (isScSmooth_s2F_reg hA G δ h0 hmono)
    (rot_conj_47 hA δ h0 hmono G I K).1 (prop_4_23_s2F_reg hA G δ h0 hmono hδ)
  rwa [cSub_bot, cSub_top] at h

lemma rot_conj_index (hδ : 0 < δ 0) (x : (rotSecSc R hA δ h0 hmono) 1)
    (hx : x ∈ (rotSecSc R hA δ h0 hmono).lvlSet ((I 0).symm ⁻¹' ball 0 (s2RegRad A)) 1)
    (hs : x ∈ (rotSecSc R hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (rot_conj_47 hA δ h0 hmono G I K).1 hx hs) ∧
      scIndex (derivOpAt (rot_conj_47 hA δ h0 hmono G I K).1 hx hs) = 6 := by
  obtain ⟨hF, hInd⟩ := s2_derivOpAt_reg hA G δ h0 hmono hδ (mem_lvlSet_conj.1 hx)
    (symm_mem_smoothLvl hs)
  have H := derivOpAt_conj_fredholm I K isOpen_ball (isScSmooth_s2F_reg hA G δ h0 hmono)
    (rot_conj_47 hA δ h0 hmono G I K).1 hx hs
  exact ⟨(H.1 hF).1, (H.1 hF).2.trans hInd⟩

lemma rot_conj_425 :
    Prop_4_25 ((I 0).symm ⁻¹' ball 0 (s2RegRad A)) (scIsoConjMap I K (s2F jStd hA G δ h0 hmono))
      ⊥ ⊤ := by
  have h := prop_4_25_conj I K isOpen_ball (isScSmooth_s2F_reg hA G δ h0 hmono)
    (prop_4_25_s2F_reg hA G δ h0 hmono)
  rwa [cSub_bot, cSub_top] at h

lemma rot_conj_48 (hδ : 0 < δ 0) :
    Prop_4_8 ((I 0).symm ⁻¹' ball 0 (s2RegRad A)) (scIsoConjMap I K (s2F jStd hA G δ h0 hmono)) :=
  prop_4_8_conj I K isOpen_ball (prop_4_8_s2F_reg hA G δ h0 hmono hδ)

lemma rot_conj_mem :
    (0 : (rotSecSc R hA δ h0 hmono) 0) ∈ (I 0).symm ⁻¹' ball 0 (s2RegRad A) := by
  rw [Set.mem_preimage, map_zero]
  exact mem_ball_self (s2RegRad_pos A)

end Conj

/-- **Memoir Propositions 4.7, 4.8, 4.23 and 4.25 at a rotated centre**: for every rotation `R`,
`RotCentreProps` holds (with `0 < δ₀`). -/
theorem s2Gen_rot (hR : IsRot R) (hδ : 0 < δ 0) : RotCentreProps R hA δ h0 hmono G := by
  obtain ⟨I, hI⟩ := exists_rotSecIso R hA δ h0 hmono
  obtain ⟨K, hK⟩ := exists_rotFibIso hA δ h0 hmono hR
  exact ⟨I, K, (rot_conj_47 hA δ h0 hmono G I K).1, hI, hK,
    isOpen_ball.preimage (I 0).symm.continuous, rot_conj_mem hA δ h0 hmono I,
    rot_conj_zero hA δ h0 hmono G I K, rot_rep_ball hA δ h0 hmono G hR I K hI hK,
    rot_conj_47 hA δ h0 hmono G I K, rot_conj_423 hA δ h0 hmono G I K hδ,
    rot_conj_index hA δ h0 hmono G I K hδ, rot_conj_425 hA δ h0 hmono G I K,
    rot_conj_48 hA δ h0 hmono G I K hδ⟩

/-- **The statement at a rotated centre is not vacuous**: for the half-turn `ρ ≠ id`, an atlas
with discs in the charts and glue data exist, the ball has positive radius, and with
`δ_n = n + 1` the statement `RotCentreProps` holds. -/
theorem s2Gen_rot_witness :
    rotS halfTurn ≠ id ∧ ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A)
      (G : GlueData A), 0 < s2RegRad A ∧
      RotCentreProps halfTurn hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono G := by
  obtain ⟨A, hA⟩ := ncM_discsInCharts_atlas
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hδ : 0 < s2EtaW8 0 := by norm_num [s2EtaW8]
  exact ⟨rotS_halfTurn_ne_id, A, hA, G, s2RegRad_pos A,
    s2Gen_rot hA _ _ _ G isRot_halfTurn hδ⟩

end GWMemoir
