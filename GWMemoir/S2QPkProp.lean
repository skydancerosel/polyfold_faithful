import GWMemoir.S2QPkFu
import GWMemoir.S2QIdxProp

/-!
# Propositions 4.23, 4.25 and 4.8 on `S² × S²` at the product centres `(P_k, P_l)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
Proposition 4.25 (p. 121) and Proposition 4.8 (p. 104), for `Q = S² × S²` with `j ⊕ j`, the
product of the radial local additions and a centre `u = (u₁, u₂)` with smooth `u₁, u₂ : S² → S²`.

On a ball the section `f_u` is the direct sum of the sections at `u₁` and at `u₂`, conjugated by
the sc-isomorphisms of the section spaces and of the fibres (`GWMemoir.S2Q.pkSecIso`,
`GWMemoir.S2Q.pkFibIso`).  So the linearization at a smooth point of the ball is the conjugate of
the direct sum of the linearizations of the factors.  When `P₂ ∘ u₁ = P_{k₁}` and
`P₂ ∘ u₂ = P_{k₂}`, the factors have index `2 + 2k₁` and `2 + 2k₂`.

* `pkRad`: a radius on which the conjugation holds;
* **`pkF_split`**: `f_u = Ψ⁻¹ ∘ (f_{u₁} × f_{u₂}) ∘ Φ` on the ball;
* **`derivOpAt_pkF`**: the linearizations are conjugate;
* **`derivOpAt_pkF_index`**: index `(2 + 2k₁) + (2 + 2k₂)` at every smooth point of the ball;
* **`prop_4_23_pkF`**, **`prop_4_25_pkF`**, **`prop_4_8_pkF`**: Propositions 4.23, 4.25 and 4.8
  on the ball;
* `pkMap k`: the constant map `c₀` for `k = 0` and `z ↦ z^k` for `k ≥ 1`, with
  `P₂ ∘ pkMap k = P_{2k}`;
* **`pk_range_not_chart`**: for `k ≥ 1` or `l ≥ 1` the image of `(pkMap k, pkMap l)` lies in no
  chart of `S² × S²`;
* **`prop_4_8_pair_memoir`**, **`prop_4_8_pk_memoir`**: the statements in memoir form, with an
  atlas and glue data; at `(pkMap k, pkMap l)` the index is `(2 + 4k) + (2 + 4l)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

section Ball

variable {u₁ u₂ : sphere3.S → S2} (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁)
  (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂) {B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)}
  (hB : DiscsInCharts B) (G : GlueData B) (G₁ : GlueData (pkFst B)) (G₂ : GlueData (pkSnd B))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `f_u` at `u = (u₁, u₂)`. -/
abbrev pkF : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0 → (pkFib4 hu₁ hu₂ hB δ h0 hmono) 0 :=
  qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono

/-- `f_u` at `u₁`. -/
abbrev pk1F : (pkSec1 hu₁ hB δ h0 hmono) 0 → (pkFib1 hu₁ hB δ h0 hmono) 0 :=
  S2DegLin.s2F jStd hu₁ (pkFst_dic hB) G₁ δ h0 hmono

/-- `f_u` at `u₂`. -/
abbrev pk2F : (pkSec2 hu₂ hB δ h0 hmono) 0 → (pkFib2 hu₂ hB δ h0 hmono) 0 :=
  S2DegLin.s2F jStd hu₂ (pkSnd_dic hB) G₂ δ h0 hmono

/-- The radius of `GWMemoir.S2DegLin.isScSmooth_s2F_eta` at `u₁`. -/
abbrev rad1 : ℝ := S2DegLin.s2EtaRad jStd hu₁ (pkFst_dic hB)

/-- The radius of `GWMemoir.S2DegLin.isScSmooth_s2F_eta` at `u₂`. -/
abbrev rad2 : ℝ := S2DegLin.s2EtaRad jStd hu₂ (pkSnd_dic hB)

/-- The radius of `GWMemoir.S2Q.qF_rep_ball` at `u = (u₁, u₂)`. -/
abbrev radP : ℝ := qRad (contMDiff_uPair hu₁ hu₂) hB q4J q4LocalAddition

lemma exists_pkRad : ∃ r > 0, ∀ x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0, ‖x‖ < r →
    ‖x‖ < radP hu₁ hu₂ hB ∧ ‖(pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).1‖ < rad1 hu₁ hB ∧
      ‖(pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).2‖ < rad2 hu₂ hB := by
  set Φ := (pkSecIso hu₁ hu₂ hB δ h0 hmono 0).toContinuousLinearMap
  have hS : IsOpen {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0 |
      ‖x‖ < radP hu₁ hu₂ hB ∧ ‖(Φ x).1‖ < rad1 hu₁ hB ∧ ‖(Φ x).2‖ < rad2 hu₂ hB} :=
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp Φ.continuous)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp Φ.continuous)) continuous_const))
  have hz : (0 : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0) ∈ {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0 |
      ‖x‖ < radP hu₁ hu₂ hB ∧ ‖(Φ x).1‖ < rad1 hu₁ hB ∧ ‖(Φ x).2‖ < rad2 hu₂ hB} := by
    simp only [mem_ofPred_eq, map_zero, Prod.fst_zero, Prod.snd_zero, norm_zero]
    exact ⟨qRad_pos _ _ _ _, S2DegLin.s2EtaRad_pos _ _ _, S2DegLin.s2EtaRad_pos _ _ _⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hS 0 hz
  exact ⟨r, hr, fun x hx => hb (mem_ball_zero_iff.2 hx)⟩

/-- **A radius of the conjugation.** -/
def pkRad : ℝ := (exists_pkRad hu₁ hu₂ hB δ h0 hmono).choose

lemma pkRad_pos : 0 < pkRad hu₁ hu₂ hB δ h0 hmono :=
  (exists_pkRad hu₁ hu₂ hB δ h0 hmono).choose_spec.1

lemma pkRad_spec {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0}
    (hx : x ∈ ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) :
    ‖x‖ < radP hu₁ hu₂ hB ∧ ‖(pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).1‖ < rad1 hu₁ hB ∧
      ‖(pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).2‖ < rad2 hu₂ hB :=
  (exists_pkRad hu₁ hu₂ hB δ h0 hmono).choose_spec.2 x (mem_ball_zero_iff.1 hx)

/-- **On the ball, `f_u = Ψ⁻¹ ∘ (f_{u₁} × f_{u₂}) ∘ Φ`**, in the form
`Ψ (f_u x) = (f_{u₁} (Φ x)₁, f_{u₂} (Φ x)₂)`. -/
theorem pkF_split {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0}
    (hx : x ∈ ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) :
    pkFibIso hu₁ hu₂ hB δ h0 hmono 0 (pkF hu₁ hu₂ hB G δ h0 hmono x) =
      (pk1F hu₁ hB G₁ δ h0 hmono (pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).1,
        pk2F hu₂ hB G₂ δ h0 hmono (pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).2) := by
  obtain ⟨h4, h1, h2⟩ := pkRad_spec hu₁ hu₂ hB δ h0 hmono hx
  obtain ⟨η, hc, hr⟩ := sec4_exists_repP hu₁ hu₂ hB δ h0 hmono x
  have hf := pkFibIso_isFormRep hu₁ hu₂ hB δ h0 hmono
    (pk_isFormRep_split hu₁ hu₂ hB G δ h0 hmono hc (mem_ball_zero_iff.2 h4) hr)
  rw [fsec1_fsecJ, fsec2_fsecJ] at hf
  have hs := pkSecIso_isRep hu₁ hu₂ hB δ h0 hmono hr
  have k1 := S2DegLin.s2F_rep_ball jStd hu₁ (pkFst_dic hB) G₁ δ h0 hmono
    (isCont_sec1P hu₁.continuous hu₂.continuous hc)
    (mem_ball_zero_iff.2 (h1.trans_le (S2DegLin.s2EtaRad_le _ _ _))) hs.1
  have k2 := S2DegLin.s2F_rep_ball jStd hu₂ (pkSnd_dic hB)
    G₂ δ h0 hmono (isCont_sec2P hu₁.continuous hu₂.continuous hc)
    (mem_ball_zero_iff.2 (h2.trans_le (S2DegLin.s2EtaRad_le _ _ _))) hs.2
  exact Prod.ext (Subtype.ext (hf.1.unique k1)) (Subtype.ext (hf.2.unique k2))

theorem pkF_eq {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0}
    (hx : x ∈ ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) :
    pkF hu₁ hu₂ hB G δ h0 hmono x = (pkFibIso hu₁ hu₂ hB δ h0 hmono 0).symm
      (pk1F hu₁ hB G₁ δ h0 hmono (pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).1,
        pk2F hu₂ hB G₂ δ h0 hmono (pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).2) := by
  rw [← pkF_split hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hx, ContinuousLinearEquiv.symm_apply_apply]

/-- **`f_u` is sc-smooth on the ball.** -/
theorem isScSmooth_pkF :
    IsScSmooth (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) (pkF hu₁ hu₂ hB G δ h0 hmono) :=
  ncLoc_isScSmooth (mapsTo_level_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB
      G δ h0 hmono)
    (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB
      G δ h0 hmono) isOpen_ball

/-! ### Level-one points -/

variable {hu₁ hu₂ hB δ h0 hmono}

lemma toBase_pkSecIso (m : ℕ) (x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) m) :
    (pkSec1 hu₁ hB δ h0 hmono).toBase m (pkSecIso hu₁ hu₂ hB δ h0 hmono m x).1 =
        (pkSecIso hu₁ hu₂ hB δ h0 hmono 0 ((pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase m x)).1 ∧
      (pkSec2 hu₂ hB δ h0 hmono).toBase m (pkSecIso hu₁ hu₂ hB δ h0 hmono m x).2 =
        (pkSecIso hu₁ hu₂ hB δ h0 hmono 0 ((pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase m x)).2 := by
  have e := (pkSecIso hu₁ hu₂ hB δ h0 hmono).toBase_comm m x
  rw [ScBanach.prod_toBase] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

lemma pk_split_lvlSet {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) 1) :
    (pkSecIso hu₁ hu₂ hB δ h0 hmono 1 x).1
      ∈ (pkSec1 hu₁ hB δ h0 hmono).lvlSet (ball 0 (rad1 hu₁ hB)) 1 ∧
      (pkSecIso hu₁ hu₂ hB δ h0 hmono 1 x).2
        ∈ (pkSec2 hu₂ hB δ h0 hmono).lvlSet (ball 0 (rad2 hu₂ hB)) 1 := by
  obtain ⟨-, h1, h2⟩ := pkRad_spec hu₁ hu₂ hB δ h0 hmono hx
  obtain ⟨e1, e2⟩ := toBase_pkSecIso 1 x
  rw [ScBanach.mem_lvlSet, ScBanach.mem_lvlSet, e1, e2]
  exact ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩

lemma pk_split_smooth {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1) :
    (pkSecIso hu₁ hu₂ hB δ h0 hmono 1 x).1 ∈ (pkSec1 hu₁ hB δ h0 hmono).smoothLvl 1 ∧
      (pkSecIso hu₁ hu₂ hB δ h0 hmono 1 x).2 ∈ (pkSec2 hu₂ hB δ h0 hmono).smoothLvl 1 := by
  have hs' : (pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase 1 x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smooth := hs
  obtain ⟨e1, e2⟩ := toBase_pkSecIso 1 x
  refine ⟨?_, ?_⟩
  · change (pkSec1 hu₁ hB δ h0 hmono).toBase 1 (pkSecIso hu₁ hu₂ hB δ h0 hmono 1 x).1 ∈
      (pkSec1 hu₁ hB δ h0 hmono).smooth
    rw [e1]
    refine (pkSec1 hu₁ hB δ h0 hmono).mem_smooth_iff.2 fun m => ?_
    obtain ⟨y, hy⟩ := (pkSec4 hu₁ hu₂ hB δ h0 hmono).mem_smooth_iff.1 hs' m
    exact ⟨(pkSecIso hu₁ hu₂ hB δ h0 hmono m y).1, by rw [(toBase_pkSecIso m y).1, hy]⟩
  · change (pkSec2 hu₂ hB δ h0 hmono).toBase 1 (pkSecIso hu₁ hu₂ hB δ h0 hmono 1 x).2 ∈
      (pkSec2 hu₂ hB δ h0 hmono).smooth
    rw [e2]
    refine (pkSec2 hu₂ hB δ h0 hmono).mem_smooth_iff.2 fun m => ?_
    obtain ⟨y, hy⟩ := (pkSec4 hu₁ hu₂ hB δ h0 hmono).mem_smooth_iff.1 hs' m
    exact ⟨(pkSecIso hu₁ hu₂ hB δ h0 hmono m y).2, by rw [(toBase_pkSecIso m y).2, hy]⟩

/-! ### The linearization -/

variable (hu₁ hu₂ hB δ h0 hmono)

/-- The linearization of `f_{u₁}` at the first component of `x`. -/
abbrev pkD1 {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) 1)
    (hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1) :=
  derivOpAt (S2DegLin.isScSmooth_s2F_eta hu₁ (pkFst_dic hB) G₁ δ h0 hmono)
    (pk_split_lvlSet hx).1 (pk_split_smooth hs).1

/-- The linearization of `f_{u₂}` at the second component of `x`. -/
abbrev pkD2 {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) 1)
    (hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1) :=
  derivOpAt (S2DegLin.isScSmooth_s2F_eta hu₂ (pkSnd_dic hB) G₂ δ h0 hmono)
    (pk_split_lvlSet hx).2 (pk_split_smooth hs).2

/-- **The linearization of `f_u` is the conjugate of the direct sum of the linearizations of
the factors.** -/
theorem derivOpAt_pkF {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) 1)
    (hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1) :
    derivOpAt (isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono) hx hs =
      (pkFibIso hu₁ hu₂ hB δ h0 hmono).symm.toScOperator.comp
        (((pkD1 hu₁ hu₂ hB G₁ δ h0 hmono hx hs).prodMap (pkD2 hu₁ hu₂ hB G₂ δ h0 hmono hx hs)).comp
          (pkSecIso hu₁ hu₂ hB δ h0 hmono).toScOperator) := by
  set p := (pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase 1 x
  set Φ := (pkSecIso hu₁ hu₂ hB δ h0 hmono 0).toContinuousLinearMap
  set Ψi := (pkFibIso hu₁ hu₂ hB δ h0 hmono 0).symm.toContinuousLinearMap
  obtain ⟨e1, e2⟩ := toBase_pkSecIso 1 x
  have hp : p ∈ ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono) := hx
  have E4 := ncLoc_fderiv_levelMap (mapsTo_level_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono)
    (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB
      G δ h0 hmono) isOpen_ball (isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono) hx hs 0 (p₀ := p) rfl
  have E1 := ncLoc_fderiv_levelMap (S2DegLin.mapsTo_level_s2F jStd hu₁ (pkFst_dic hB) G₁ δ h0 hmono)
    (S2DegLin.contDiff_levelMap_s2F jStd hu₁ (pkFst_dic hB) G₁ δ h0 hmono) isOpen_ball
    (S2DegLin.isScSmooth_s2F_eta hu₁ (pkFst_dic hB) G₁ δ h0 hmono) (pk_split_lvlSet hx).1
    (pk_split_smooth hs).1 0 (p₀ := (Φ p).1) e1.symm
  have E2 := ncLoc_fderiv_levelMap (S2DegLin.mapsTo_level_s2F jStd hu₂ (pkSnd_dic hB) G₂ δ h0 hmono)
    (S2DegLin.contDiff_levelMap_s2F jStd hu₂ (pkSnd_dic hB)
      G₂ δ h0 hmono) isOpen_ball
    (S2DegLin.isScSmooth_s2F_eta hu₂ (pkSnd_dic hB) G₂ δ h0
      hmono) (pk_split_lvlSet hx).2 (pk_split_smooth hs).2 0 (p₀ := (Φ p).2) e2.symm
  rw [funext (levelMap_zero _)] at E4 E1 E2
  have hF1 := hasFDerivAt_s2F δ h0 hmono hu₁ (pkFst_dic hB) G₁ (Φ p).1
  have hF2 := hasFDerivAt_s2F δ h0 hmono hu₂ (pkSnd_dic hB)
    G₂ (Φ p).2
  have hg := Ψi.hasFDerivAt.comp p
    ((hF1.comp p (hasFDerivAt_fst.comp p Φ.hasFDerivAt)).prodMk
      (hF2.comp p (hasFDerivAt_snd.comp p Φ.hasFDerivAt)))
  have heq : pkF hu₁ hu₂ hB G δ h0 hmono =ᶠ[𝓝 p] fun y =>
      Ψi (pk1F hu₁ hB G₁ δ h0 hmono (Φ y).1, pk2F hu₂ hB G₂ δ h0 hmono (Φ y).2) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with y hy
    exact pkF_eq hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hy
  refine ScOperator.ext_base ?_
  rw [← E4, (hg.congr_of_eventuallyEq heq).fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  change Ψi ((fderiv ℝ (pk1F hu₁ hB G₁ δ h0 hmono) (Φ p).1) (Φ v).1,
      (fderiv ℝ (pk2F hu₂ hB G₂ δ h0 hmono) (Φ p).2) (Φ v).2) =
    Ψi ((pkD1 hu₁ hu₂ hB G₁ δ h0 hmono hx hs 0) (Φ v).1,
      (pkD2 hu₁ hu₂ hB G₂ δ h0 hmono hx hs 0) (Φ v).2)
  rw [E1, E2]

end Ball

/-! ## The index -/

section Index

variable {u₁ u₂ : sphere3.S → S2} (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁)
  (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂) {B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)}
  (hB : DiscsInCharts B) (G : GlueData B) (G₁ : GlueData (pkFst B)) (G₂ : GlueData (pkSnd B))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0) {k₁ k₂ : ℕ}
  (hk₁ : ∀ y : sphere3.S, projK k₁ y = P2 (u₁ y)) (hk₂ : ∀ y : sphere3.S, projK k₂ y = P2 (u₂ y))

include hδ G₁ G₂ hk₁ hk₂ in
/-- **Proposition 4.23 (1) on `S² × S²` at `u = (u₁, u₂)`**: at every smooth point of the ball
the linearization of `f_u` is sc-Fredholm of index `(2 + 2k₁) + (2 + 2k₂)`. -/
theorem derivOpAt_pkF_index {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) 1)
    (hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono) hx hs) ∧
      scIndex (derivOpAt (isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono) hx hs) =
        (2 + 2 * k₁) + (2 + 2 * k₂) := by
  obtain ⟨h1, h2⟩ := S2DegLin.s2_derivOpAt_eta hu₁ (pkFst_dic hB) G₁ δ h0 hmono
    hk₁ hδ (pk_split_lvlSet hx).1 (pk_split_smooth hs).1
  obtain ⟨h3, h4⟩ := S2DegLin.s2_derivOpAt_eta hu₂ (pkSnd_dic hB) G₂ δ h0 hmono
    hk₂ hδ (pk_split_lvlSet hx).2 (pk_split_smooth hs).2
  obtain ⟨h5, h6⟩ := ineg_prodMap_isScFredholm h1 h3
  obtain ⟨h7, h8⟩ := S2DegLin.S2J.isScFredholm_comp_scIso' h5 (pkSecIso hu₁ hu₂ hB δ h0 hmono)
  obtain ⟨h9, h10⟩ := isScFredholm_scIso_comp h7 (pkFibIso hu₁ hu₂ hB δ h0 hmono).symm
  rw [derivOpAt_pkF hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hx hs]
  exact ⟨h9, by rw [h10, h8, h6, h2, h4]⟩

include hδ G₁ G₂ hk₁ hk₂ in
/-- The level derivatives of `f_u` are Fredholm at the smooth points of the ball. -/
theorem pkF_fderiv_isFredholm (m : ℕ) (p₀ : (pkSec4 hu₁ hu₂ hB δ h0 hmono) m)
    (hp : (pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase m p₀ ∈ ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono))
    (hsm : (pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase m p₀ ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smooth) :
    (fderiv ℝ (levelMap (pkF hu₁ hu₂ hB G δ h0 hmono) m) p₀).IsFredholm := by
  obtain ⟨x, hx1⟩ := ((pkSec4 hu₁ hu₂ hB δ h0 hmono).mem_smooth_iff.1 hsm) 1
  have hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) 1 :=
    by rw [ScBanach.mem_lvlSet, hx1]; exact hp
  have hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1 := by
    change (pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase 1 x ∈
      ((pkSec4 hu₁ hu₂ hB δ h0 hmono).smooth : Set ((pkSec4 hu₁ hu₂ hB δ h0 hmono) 0))
    rw [hx1]; exact hsm
  rw [ncLoc_fderiv_levelMap (mapsTo_level_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono)
    (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono)
    isOpen_ball (isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono) hx hs m hx1.symm]
  obtain ⟨s⟩ := (derivOpAt_pkF_index hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ hk₁ hk₂ hx hs).1
  exact s.isFredholm m

include hδ G₁ G₂ hk₁ hk₂ in
/-- **Memoir Proposition 4.23, p. 118, on `S² × S²` at `u = (u₁, u₂)`**, on the ball
(`A = 0`, `H` the section space); the index in bullet (1) is `(2 + 2k₁) + (2 + 2k₂)`. -/
theorem prop_4_23_pkF :
    Prop_4_23 (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) (pkF hu₁ hu₂ hB G δ h0 hmono) ⊥ ⊤
      (isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono) := by
  refine ⟨⟨fun x hx hs => (derivOpAt_pkF_index hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ hk₁ hk₂ hx
      hs).1, fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono),
    ncLoc_prop_4_23_3_of (mapsTo_level_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono)
      (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono)
      isOpen_ball (pkF_fderiv_isFredholm hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ hk₁ hk₂)⟩
  rw [(derivOpAt_pkF_index hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ hk₁ hk₂ hx hs).2,
    (derivOpAt_pkF_index hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ hk₁ hk₂ hx' hs').2]

/-- **Memoir Proposition 4.25, p. 121, on the ball.** -/
theorem prop_4_25_pkF :
    Prop_4_25 (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) (pkF hu₁ hu₂ hB G δ h0 hmono) ⊥ ⊤ :=
  ncLoc_prop_4_25 (mapsTo_level_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono)
    (contDiff_levelMap_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono)
    isOpen_ball
    (prop_4_25_qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono)

include hδ G₁ G₂ hk₁ hk₂ in
/-- **Memoir Proposition 4.8, p. 104, on `S² × S²` at `u = (u₁, u₂)`**, on the ball, through
memoir Proposition 4.26. -/
theorem prop_4_8_pkF :
    Prop_4_8 (ball 0 (pkRad hu₁ hu₂ hB δ h0 hmono)) (pkF hu₁ hu₂ hB G δ h0 hmono) :=
  ncLoc_prop_4_8 isOpen_ball (mem_ball_self (pkRad_pos hu₁ hu₂ hB δ h0 hmono))
    (isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono)
    (prop_4_23_pkF hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ hk₁ hk₂)
    (prop_4_25_pkF hu₁ hu₂ hB G δ h0 hmono)

end Index

/-! ## The centres `P_k` -/

/-- **`P_k`**: the constant map `c₀` for `k = 0`, and `z ↦ z^k` for `k ≥ 1`. -/
def pkMap : ℕ → sphere3.S → S2
  | 0 => fun _ => c0
  | k + 1 => S2Deg.powS (k + 1)

theorem contMDiff_pkMap : ∀ k, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (pkMap k)
  | 0 => contMDiff_const
  | k + 1 => S2Deg.contMDiff_powS (k + 1) k.succ_ne_zero

/-- `P₂ ∘ pkMap k = P_{2k}`. -/
theorem projK_pkMap : ∀ (k : ℕ) (y : sphere3.S), projK (2 * k) y = P2 (pkMap k y)
  | 0, y => by rw [Nat.mul_zero]; exact projK_zero_const y
  | k + 1, y => S2Deg.projK_powS (k + 1) k.succ_ne_zero y

/-- `z ↦ z^d` is onto for `d ≥ 1`. -/
theorem surjective_powS {d : ℕ} (hd : d ≠ 0) : Surjective (S2Deg.powS d) := fun z => by
  by_cases hz : z = pt 2
  · exact ⟨pt 2, by rw [hz, S2Deg.powS_pt2]⟩
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (sig z) (Nat.pos_of_ne_zero hd)
  have hy : sig.symm w ≠ pt 2 := (mem_sig_source_iff _).1 (sig_symm_mem _)
  refine ⟨sig.symm w, ?_⟩
  rw [S2Deg.powS, if_neg hy, sig_sig_symm, hw]
  exact sig.left_inv ((mem_sig_source_iff z).2 hz)

theorem surjective_pkMap {k : ℕ} (hk : k ≠ 0) : Surjective (pkMap k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact surjective_powS k.succ_ne_zero

/-- **No chart domain of `Q4` contains the image of `(u₁, u₂)`** when one factor is onto. -/
theorem pk_range_not_chart {u₁ u₂ : sphere3.S → S2} (h : Surjective u₁ ∨ Surjective u₂)
    (x : Q4) : ¬ range (uPair u₁ u₂) ⊆ (chartAt E4 x).source := by
  intro hr
  rcases h with h | h
  · obtain ⟨y, hy⟩ := h (-(p1 x))
    have := (chartAt_Q4_source_mem (hr ⟨y, rfl⟩)).1
    exact ncM_neg_not_mem_chart (p1 x) (by rw [← hy]; exact this)
  · obtain ⟨y, hy⟩ := h (-(p2 x))
    have := (chartAt_Q4_source_mem (hr ⟨y, rfl⟩)).2
    exact ncM_neg_not_mem_chart (p2 x) (by rw [← hy]; exact this)

/-! ## The statements in memoir form -/

/-- **Propositions 4.23, 4.25 and 4.8 on `S² × S²` at `u = (u₁, u₂)`, in memoir form**, when
`P₂ ∘ u₁ = P_{k₁}` and `P₂ ∘ u₂ = P_{k₂}`.  An atlas of `u` with discs in the charts and glue data
exist, and for every weight sequence with `δ₀ > 0` there is a ball of positive radius on which
`f_u` represents the section, its linearization at every smooth point is sc-Fredholm of index
`(2 + 2k₁) + (2 + 2k₂)`, and Propositions 4.23, 4.25 and 4.8 hold. -/
theorem prop_4_8_pair_memoir {u₁ u₂ : sphere3.S → S2} (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁)
    (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂) {k₁ k₂ : ℕ}
    (hk₁ : ∀ y : sphere3.S, projK k₁ y = P2 (u₁ y))
    (hk₂ : ∀ y : sphere3.S, projK k₂ y = P2 (u₂ y)) :
    ∃ (A : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)) (hA : DiscsInCharts A) (G : GlueData A),
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 → ∃ r > 0,
        (∀ x ∈ ball (0 : (qSecSc (contMDiff_uPair hu₁ hu₂) hA δ h0 hmono) 0) r,
          ∃ η : Section E4 sphere3, IsContSection (uPair u₁ u₂) η ∧ IsRep η x.1 ∧
            IsFormRep (qFu q4J q4LocalAddition (uPair u₁ u₂) η)
              (qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono x).1) ∧
        ∃ hf : IsScSmooth (ball 0 r)
            (qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono),
          (∀ (x : (qSecSc (contMDiff_uPair hu₁ hu₂) hA δ h0 hmono) 1)
            (hx : x ∈ (qSecSc (contMDiff_uPair hu₁ hu₂) hA δ h0 hmono).lvlSet (ball 0 r) 1)
            (hs : x ∈ (qSecSc (contMDiff_uPair hu₁ hu₂) hA δ h0 hmono).smoothLvl 1),
            IsScFredholm (derivOpAt hf hx hs) ∧
              scIndex (derivOpAt hf hx hs) = (2 + 2 * k₁) + (2 + 2 * k₂)) ∧
          Prop_4_23 (ball 0 r)
            (qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono) ⊥ ⊤ hf ∧
          Prop_4_25 (ball 0 r)
            (qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono) ⊥ ⊤ ∧
          Prop_4_8 (ball 0 r)
            (qF q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono) := by
  obtain ⟨B, hB, -⟩ :=
    exists_sectionAtlas_frameGood (E := E4) (J := q4J) (contMDiff_uPair hu₁ hu₂)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto B rfl
  obtain ⟨G₁⟩ := exists_glueData sphere3_chartsOnto (pkFst B) rfl
  obtain ⟨G₂⟩ := exists_glueData sphere3_chartsOnto (pkSnd B) rfl
  refine ⟨B, hB, G, fun δ h0 hmono hδ => ⟨pkRad hu₁ hu₂ hB δ h0 hmono,
      pkRad_pos hu₁ hu₂ hB δ h0 hmono,
      fun x hx => qF_exists_rep_ball q4J q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0
        hmono (mem_ball_zero_iff.2 (pkRad_spec hu₁ hu₂ hB δ h0 hmono hx).1),
      isScSmooth_pkF hu₁ hu₂ hB G δ h0 hmono,
      fun x hx hs => derivOpAt_pkF_index hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ hk₁ hk₂ hx hs,
      prop_4_23_pkF hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ hk₁ hk₂,
      prop_4_25_pkF hu₁ hu₂ hB G δ h0 hmono,
      prop_4_8_pkF hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ hk₁ hk₂⟩⟩

/-- **Propositions 4.23, 4.25 and 4.8 on `S² × S²` at `u = (P_k, P_l)`, in memoir form.**  For
`k ≥ 1` or `l ≥ 1` the image of `u` lies in no chart of `S² × S²`; an atlas of `u` with discs in
the charts and glue data exist, and for every weight sequence with `δ₀ > 0` there is a ball of
positive radius on which `f_u` represents the section, its linearization at every smooth point is
sc-Fredholm of index `(2 + 4k) + (2 + 4l)`, and Propositions 4.23, 4.25 and 4.8 hold. -/
theorem prop_4_8_pk_memoir (k l : ℕ) :
    (k ≠ 0 ∨ l ≠ 0 → ∀ x : Q4, ¬ range (uPair (pkMap k) (pkMap l)) ⊆ (chartAt E4 x).source) ∧
    ∃ (A : SectionAtlas (E := E4) sphere3 (uPair (pkMap k) (pkMap l))) (hA : DiscsInCharts A)
      (G : GlueData A),
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 → ∃ r > 0,
        (∀ x ∈ ball (0 : (qSecSc (contMDiff_uPair (contMDiff_pkMap k) (contMDiff_pkMap l)) hA
            δ h0 hmono) 0) r,
          ∃ η : Section E4 sphere3, IsContSection (uPair (pkMap k) (pkMap l)) η ∧ IsRep η x.1 ∧
            IsFormRep (qFu q4J q4LocalAddition (uPair (pkMap k) (pkMap l)) η)
              (qF q4J q4LocalAddition (contMDiff_uPair (contMDiff_pkMap k) (contMDiff_pkMap l))
                hA G δ h0 hmono x).1) ∧
        ∃ hf : IsScSmooth (ball 0 r) (qF q4J q4LocalAddition
            (contMDiff_uPair (contMDiff_pkMap k) (contMDiff_pkMap l)) hA G δ h0 hmono),
          (∀ (x : (qSecSc (contMDiff_uPair (contMDiff_pkMap k) (contMDiff_pkMap l)) hA
              δ h0 hmono) 1)
            (hx : x ∈ (qSecSc (contMDiff_uPair (contMDiff_pkMap k) (contMDiff_pkMap l)) hA
              δ h0 hmono).lvlSet (ball 0 r) 1)
            (hs : x ∈ (qSecSc (contMDiff_uPair (contMDiff_pkMap k) (contMDiff_pkMap l)) hA
              δ h0 hmono).smoothLvl 1),
            IsScFredholm (derivOpAt hf hx hs) ∧
              scIndex (derivOpAt hf hx hs) = (2 + 4 * k) + (2 + 4 * l)) ∧
          Prop_4_23 (ball 0 r) (qF q4J q4LocalAddition
            (contMDiff_uPair (contMDiff_pkMap k) (contMDiff_pkMap l)) hA G δ h0 hmono) ⊥ ⊤ hf ∧
          Prop_4_25 (ball 0 r) (qF q4J q4LocalAddition
            (contMDiff_uPair (contMDiff_pkMap k) (contMDiff_pkMap l)) hA G δ h0 hmono) ⊥ ⊤ ∧
          Prop_4_8 (ball 0 r) (qF q4J q4LocalAddition
            (contMDiff_uPair (contMDiff_pkMap k) (contMDiff_pkMap l)) hA G δ h0 hmono) := by
  refine ⟨fun h => pk_range_not_chart (h.imp surjective_pkMap surjective_pkMap), ?_⟩
  obtain ⟨A, hA, G, hP⟩ := prop_4_8_pair_memoir (contMDiff_pkMap k) (contMDiff_pkMap l)
    (projK_pkMap k) (projK_pkMap l)
  refine ⟨A, hA, G, fun δ h0 hmono hδ => ?_⟩
  obtain ⟨r, hr, h1, hf, h2, h3⟩ := hP δ h0 hmono hδ
  refine ⟨r, hr, h1, hf, fun x hx hs => ⟨(h2 x hx hs).1, ?_⟩, h3⟩
  rw [(h2 x hx hs).2]
  push_cast
  ring

end S2Q

end GWMemoir
