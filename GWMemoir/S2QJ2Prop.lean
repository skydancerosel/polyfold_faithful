import GWMemoir.S2QJ2Sec
import GWMemoir.S2QCIdx
import GWMemoir.S2JFredOri
import GWMemoir.S2JMain

/-!
# Propositions 4.23, 4.25 and 4.8 on `S² × S²` for a product structure `J₁ ⊕ J₂`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
Proposition 4.25 (p. 121) and Proposition 4.8 (p. 104), for `Q = S² × S²` with `J₁ ⊕ J₂`, the
product of the radial local additions and a centre `u = (u₁, u₂)`.  On a ball `f_u` is conjugate
to `f_{u₁} × f_{u₂}` (for `J₁` and `J₂`) by `GWMemoir.S2Q.pkSecIso` and
`GWMemoir.S2Q.j2FibIso`, so the index is the sum of the indices of the factors.

* `qFu_j2_split`, `j2_isFormRep_split`: `f_u(η) = (f_{u₁}(l₁ η), f_{u₂}(l₂ η))` on the ball;
* `j2F_split`, `derivOpAt_j2F`: the conjugation of the section and of its linearizations;
* `S2IdxCentreJ J hu n`: `f_u` for `J` has index `n` at every atlas, glue data and weights;
  witnessed by `s2IdxCentreJ_fred` (`P_k = P₂ ∘ u`, `½(1 − jJ)` invertible, index `2 + 2k`),
  `s2IdxCentreJ_pullConst` (`J = Ψ^* j`, `u` constant with `Ψ(u) = c₀`, index `2`) and
  `s2IdxCentreJ_jStd` (from `GWMemoir.S2Q.S2IdxCentre`);
* **`derivOpAt_j2F_index`**, `prop_4_23_j2F`, `prop_4_25_j2F`, `prop_4_8_j2F`,
  **`prop_4_8_j2_memoir`**: index `n₁ + n₂` and Propositions 4.23, 4.25 and 4.8;
* **`prop_4_8_j2_frozen_memoir`**: a witness with `J₁ = Ψ_κ^* j ≠ j`, `J₂ = j`, at `(P_k, c)`,
  `k ≥ 1`, whose image lies in no chart; index `(2 + 4k) + 2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

/-! ## 1. The section, factor by factor -/

section Fu

variable (J₁ J₂ : AlmostComplexStructure E2 S2) {u₁ u₂ : sphere3.S → S2}

/-- **`f_u(η) = (f_{u₁}(l₁ η), f_{u₂}(l₂ η))`** at a point `y` where `x ↦ ex(u(x), η(x))` is
differentiable and `Γ(u(y), η(y))` is invertible. -/
theorem qFu_j2_split (η : Section E4 sphere3) (y : sphere3.S)
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E4)
      (fun x => q4LocalAddition.ex ⟨uPair u₁ u₂ x, η x⟩) y)
    (hU : IsUnit (q4LocalAddition.transport (q2J J₁ J₂) (uPair u₁ u₂ y) (η y))) :
    qFu (q2J J₁ J₂) q4LocalAddition (uPair u₁ u₂) η y =
      fsecJ (s2Fu J₁ u₁ (sec1 η)) (s2Fu J₂ u₂ (sec2 η)) y := by
  set g₁ : sphere3.S → S2 := fun x => ncM_localAddition.ex ⟨u₁ x, sec1 η x⟩
  set g₂ : sphere3.S → S2 := fun x => ncM_localAddition.ex ⟨u₂ x, sec2 η x⟩
  have h₁ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g₁ y :=
    ((contMDiff_p1 _).mdifferentiableAt (by simp)).comp (I' := 𝓘(ℝ, E4)) y hd
  have h₂ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g₂ y :=
    ((contMDiff_p2 _).mdifferentiableAt (by simp)).comp (I' := 𝓘(ℝ, E4)) y hd
  rw [transport_q2 J₁ J₂] at hU
  have e : (fun x => q4LocalAddition.ex ⟨uPair u₁ u₂ x, η x⟩) = fun x => toQ4 (g₁ x, g₂ x) :=
    rfl
  unfold qFu
  rw [e, transport_q2 J₁ J₂, inverse_blk (isUnit_blk_fst hU) (isUnit_blk_snd hU),
    dbar_q2_split J₁ J₂ g₁ g₂ y h₁ h₂]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, blk_hE]
  rfl


end Fu

section Rep

variable (J₁ J₂ : AlmostComplexStructure E2 S2) {u₁ u₂ : sphere3.S → S2}
  (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁) (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂)
  {B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)} (hB : DiscsInCharts B) (G : GlueData B)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **On the ball, `f_u` at `u = (u₁, u₂)` represents the joined form**
`(f_{u₁}(l₁ η), f_{u₂}(l₂ η))`. -/
theorem j2_isFormRep_split {η : Section E4 sphere3} (hc : IsContSection (uPair u₁ u₂) η)
    {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0}
    (hx : x ∈ ball 0 (qRad (contMDiff_uPair hu₁ hu₂) hB (q2J J₁ J₂) q4LocalAddition))
    (hr : IsRep η x.1) :
    IsFormRep (fsecJ (s2Fu J₁ u₁ (sec1 η)) (s2Fu J₂ u₂ (sec2 η)))
      (qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono x).1 := by
  have hu := contMDiff_uPair hu₁ hu₂
  have h1 := qF_rep_ball (q2J J₁ J₂) q4LocalAddition hu hB G δ h0 hmono hc hx hr
  have hx' := hx
  rw [mem_ball, dist_zero_right] at hx'
  have hsm := q_small_of_norm_lt hu hB (q2J J₁ J₂) q4LocalAddition hc hr hx'
  have hε := qBlkEps_pos (q2J J₁ J₂) q4LocalAddition hu hB
  have hnn : IsEmpty (Fin B.nn) := isEmpty_neck_of_nodes_empty rfl B
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [h1.1 i d k, ae_disc_or_ext] with p hp1 hp2
  rw [hp1]
  rcases hp2 with ⟨-, hpD | hpE⟩
  · have D := fun l => (exists_discC1U sphere3_chartsOnto hu hB δ h0 hmono hc hr i l).some
    obtain ⟨hmd, hun⟩ := q_disc_good (q2J J₁ J₂) q4LocalAddition hu hB η i hpD
      ((hsm i p (discD_sub_KP hpD)).trans (by linarith)) fun l => ((D l).cU_deriv hpD).1
    simp only [formDiscRep, formAt]
    rw [qFu_j2_split J₁ J₂ η _ hmd hun]
  · have hcl := not_mem_closedDisc_of_extD hpE
    simp only [formDiscRep, discCut_eq_zero hcl, zero_mul]


end Rep

/-! ## 2. The ball -/

section Ball

variable (J₁ J₂ : AlmostComplexStructure E2 S2) {u₁ u₂ : sphere3.S → S2}
  (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁) (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂)
  {B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)} (hB : DiscsInCharts B) (G : GlueData B)
  (G₁ : GlueData (pkFst B)) (G₂ : GlueData (pkSnd B))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

omit J₂ in
lemma hasFDerivAt_s2FJ {u : sphere3.S → S2} (J : AlmostComplexStructure E2 S2)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G' : GlueData A)
    (p : (S2DegLin.s2SecSc hu hA δ h0 hmono) 0) :
    HasFDerivAt (S2DegLin.s2F J hu hA G' δ h0 hmono)
      (fderiv ℝ (S2DegLin.s2F J hu hA G' δ h0 hmono) p) p := by
  have h := ((S2DegLin.contDiff_levelMap_s2F J hu hA G' δ h0 hmono 0).differentiable
    (by simp)) p
  rw [funext (levelMap_zero _)] at h
  exact h.hasFDerivAt

/-- `f_u` at `u = (u₁, u₂)`. -/
abbrev j2F : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0 → (j2Fib4 J₁ J₂ hu₁ hu₂ hB δ h0 hmono) 0 :=
  qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono

/-- `f_u` at `u₁`. -/
abbrev j21F : (pkSec1 hu₁ hB δ h0 hmono) 0 → (j2Fib1 J₁ hu₁ hB δ h0 hmono) 0 :=
  S2DegLin.s2F J₁ hu₁ (pkFst_dic hB) G₁ δ h0 hmono

/-- `f_u` at `u₂`. -/
abbrev j22F : (pkSec2 hu₂ hB δ h0 hmono) 0 → (j2Fib2 J₂ hu₂ hB δ h0 hmono) 0 :=
  S2DegLin.s2F J₂ hu₂ (pkSnd_dic hB) G₂ δ h0 hmono

/-- The radius of `GWMemoir.S2DegLin.isScSmooth_s2F_eta` at `u₁`. -/
abbrev j2rad1 : ℝ := S2DegLin.s2EtaRad J₁ hu₁ (pkFst_dic hB)

/-- The radius of `GWMemoir.S2DegLin.isScSmooth_s2F_eta` at `u₂`. -/
abbrev j2rad2 : ℝ := S2DegLin.s2EtaRad J₂ hu₂ (pkSnd_dic hB)

/-- The radius of `GWMemoir.S2Q.qF_rep_ball` at `u = (u₁, u₂)`. -/
abbrev j2radP : ℝ := qRad (contMDiff_uPair hu₁ hu₂) hB (q2J J₁ J₂) q4LocalAddition

lemma exists_j2Rad : ∃ r > 0, ∀ x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0, ‖x‖ < r →
    ‖x‖ < j2radP J₁ J₂ hu₁ hu₂ hB ∧ ‖(pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).1‖ < j2rad1 J₁ hu₁ hB ∧
      ‖(pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).2‖ < j2rad2 J₂ hu₂ hB := by
  set Φ := (pkSecIso hu₁ hu₂ hB δ h0 hmono 0).toContinuousLinearMap
  have hS : IsOpen {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0 |
      ‖x‖ < j2radP J₁ J₂ hu₁ hu₂ hB ∧ ‖(Φ x).1‖ < j2rad1 J₁ hu₁ hB ∧
          ‖(Φ x).2‖ < j2rad2 J₂ hu₂ hB} :=
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp Φ.continuous)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp Φ.continuous)) continuous_const))
  have hz : (0 : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0) ∈ {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0 |
      ‖x‖ < j2radP J₁ J₂ hu₁ hu₂ hB ∧ ‖(Φ x).1‖ < j2rad1 J₁ hu₁ hB ∧
          ‖(Φ x).2‖ < j2rad2 J₂ hu₂ hB} := by
    simp only [mem_ofPred_eq, map_zero, Prod.fst_zero, Prod.snd_zero, norm_zero]
    exact ⟨qRad_pos _ _ _ _, S2DegLin.s2EtaRad_pos _ _ _, S2DegLin.s2EtaRad_pos _ _ _⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hS 0 hz
  exact ⟨r, hr, fun x hx => hb (mem_ball_zero_iff.2 hx)⟩

/-- **A radius of the conjugation.** -/
def j2Rad : ℝ := (exists_j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono).choose

lemma j2Rad_pos : 0 < j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono :=
  (exists_j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono).choose_spec.1

lemma j2Rad_spec {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0}
    (hx : x ∈ ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) :
    ‖x‖ < j2radP J₁ J₂ hu₁ hu₂ hB ∧ ‖(pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).1‖ < j2rad1 J₁ hu₁ hB ∧
      ‖(pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).2‖ < j2rad2 J₂ hu₂ hB :=
  (exists_j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono).choose_spec.2 x (mem_ball_zero_iff.1 hx)

/-- **On the ball, `f_u = Ψ⁻¹ ∘ (f_{u₁} × f_{u₂}) ∘ Φ`**, in the form
`Ψ (f_u x) = (f_{u₁} (Φ x)₁, f_{u₂} (Φ x)₂)`. -/
theorem j2F_split {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0}
    (hx : x ∈ ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) :
    j2FibIso J₁ J₂ hu₁ hu₂ hB δ h0 hmono 0 (j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono x) =
      (j21F J₁ hu₁ hB G₁ δ h0 hmono (pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).1,
        j22F J₂ hu₂ hB G₂ δ h0 hmono (pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).2) := by
  obtain ⟨h4, h1, h2⟩ := j2Rad_spec J₁ J₂ hu₁ hu₂ hB δ h0 hmono hx
  obtain ⟨η, hc, hr⟩ := sec4_exists_repP hu₁ hu₂ hB δ h0 hmono x
  have hf := j2FibIso_isFormRep J₁ J₂ hu₁ hu₂ hB δ h0 hmono
    (j2_isFormRep_split J₁ J₂ hu₁ hu₂ hB G δ h0 hmono hc (mem_ball_zero_iff.2 h4) hr)
  rw [fsec1_fsecJ, fsec2_fsecJ] at hf
  have hs := pkSecIso_isRep hu₁ hu₂ hB δ h0 hmono hr
  have k1 := S2DegLin.s2F_rep_ball J₁ hu₁ (pkFst_dic hB) G₁ δ h0 hmono
    (isCont_sec1P hu₁.continuous hu₂.continuous hc)
    (mem_ball_zero_iff.2 (h1.trans_le (S2DegLin.s2EtaRad_le _ _ _))) hs.1
  have k2 := S2DegLin.s2F_rep_ball J₂ hu₂ (pkSnd_dic hB)
    G₂ δ h0 hmono (isCont_sec2P hu₁.continuous hu₂.continuous hc)
    (mem_ball_zero_iff.2 (h2.trans_le (S2DegLin.s2EtaRad_le _ _ _))) hs.2
  exact Prod.ext (Subtype.ext (hf.1.unique k1)) (Subtype.ext (hf.2.unique k2))

theorem j2F_eq {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 0}
    (hx : x ∈ ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) :
    j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono x = (j2FibIso J₁ J₂ hu₁ hu₂ hB δ h0 hmono 0).symm
      (j21F J₁ hu₁ hB G₁ δ h0 hmono (pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).1,
        j22F J₂ hu₂ hB G₂ δ h0 hmono (pkSecIso hu₁ hu₂ hB δ h0 hmono 0 x).2) := by
  rw [← j2F_split J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hx, ContinuousLinearEquiv.symm_apply_apply]

/-- **`f_u` is sc-smooth on the ball.** -/
theorem isScSmooth_j2F :
    IsScSmooth (ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) (j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) :=
  ncLoc_isScSmooth (mapsTo_level_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB
      G δ h0 hmono)
    (contDiff_levelMap_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB
      G δ h0 hmono) isOpen_ball

/-! ### Level-one points -/

variable {J₁ J₂ hu₁ hu₂ hB δ h0 hmono}

lemma j2_split_lvlSet {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0
        (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) 1) :
    (pkSecIso hu₁ hu₂ hB δ h0 hmono 1 x).1
      ∈ (pkSec1 hu₁ hB δ h0 hmono).lvlSet (ball 0 (j2rad1 J₁ hu₁ hB)) 1 ∧
      (pkSecIso hu₁ hu₂ hB δ h0 hmono 1 x).2
        ∈ (pkSec2 hu₂ hB δ h0 hmono).lvlSet (ball 0 (j2rad2 J₂ hu₂ hB)) 1 := by
  obtain ⟨-, h1, h2⟩ := j2Rad_spec J₁ J₂ hu₁ hu₂ hB δ h0 hmono hx
  obtain ⟨e1, e2⟩ := toBase_pkSecIso 1 x
  rw [ScBanach.mem_lvlSet, ScBanach.mem_lvlSet, e1, e2]
  exact ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩

lemma j2_split_smooth {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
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

variable (J₁ J₂ hu₁ hu₂ hB δ h0 hmono)

/-- The linearization of `f_{u₁}` at the first component of `x`. -/
abbrev j2D1 {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) 1)
    (hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1) :=
  derivOpAt (S2DegLin.S2J.isScSmooth_s2F_etaJ J₁ hu₁ (pkFst_dic hB) G₁ δ h0 hmono)
    (j2_split_lvlSet hx).1 (j2_split_smooth hs).1

/-- The linearization of `f_{u₂}` at the second component of `x`. -/
abbrev j2D2 {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) 1)
    (hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1) :=
  derivOpAt (S2DegLin.S2J.isScSmooth_s2F_etaJ J₂ hu₂ (pkSnd_dic hB) G₂ δ h0 hmono)
    (j2_split_lvlSet hx).2 (j2_split_smooth hs).2

/-- **The linearization of `f_u` is the conjugate of the direct sum of the linearizations of
the factors.** -/
theorem derivOpAt_j2F {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) 1)
    (hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1) :
    derivOpAt (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) hx hs =
      (j2FibIso J₁ J₂ hu₁ hu₂ hB δ h0 hmono).symm.toScOperator.comp
        (((j2D1 J₁ J₂ hu₁ hu₂ hB G₁ δ h0 hmono hx hs).prodMap
            (j2D2 J₁ J₂ hu₁ hu₂ hB G₂ δ h0 hmono hx hs)).comp
          (pkSecIso hu₁ hu₂ hB δ h0 hmono).toScOperator) := by
  set p := (pkSec4 hu₁ hu₂ hB δ h0 hmono).toBase 1 x
  set Φ := (pkSecIso hu₁ hu₂ hB δ h0 hmono 0).toContinuousLinearMap
  set Ψi := (j2FibIso J₁ J₂ hu₁ hu₂ hB δ h0 hmono 0).symm.toContinuousLinearMap
  obtain ⟨e1, e2⟩ := toBase_pkSecIso 1 x
  have hp : p ∈ ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono) := hx
  have E4 := ncLoc_fderiv_levelMap (mapsTo_level_qF (q2J J₁ J₂) q4LocalAddition
      (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono)
    (contDiff_levelMap_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB
      G δ h0 hmono) isOpen_ball (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) hx hs 0 (p₀ := p) rfl
  have E1 := ncLoc_fderiv_levelMap (S2DegLin.mapsTo_level_s2F J₁ hu₁ (pkFst_dic hB) G₁ δ h0 hmono)
    (S2DegLin.contDiff_levelMap_s2F J₁ hu₁ (pkFst_dic hB) G₁ δ h0 hmono) isOpen_ball
    (S2DegLin.S2J.isScSmooth_s2F_etaJ J₁ hu₁ (pkFst_dic hB) G₁ δ h0 hmono) (j2_split_lvlSet hx).1
    (j2_split_smooth hs).1 0 (p₀ := (Φ p).1) e1.symm
  have E2 := ncLoc_fderiv_levelMap (S2DegLin.mapsTo_level_s2F J₂ hu₂ (pkSnd_dic hB) G₂ δ h0 hmono)
    (S2DegLin.contDiff_levelMap_s2F J₂ hu₂ (pkSnd_dic hB)
      G₂ δ h0 hmono) isOpen_ball
    (S2DegLin.S2J.isScSmooth_s2F_etaJ J₂ hu₂ (pkSnd_dic hB) G₂ δ h0
      hmono) (j2_split_lvlSet hx).2 (j2_split_smooth hs).2 0 (p₀ := (Φ p).2) e2.symm
  rw [funext (levelMap_zero _)] at E4 E1 E2
  have hF1 := hasFDerivAt_s2FJ δ h0 hmono J₁ hu₁ (pkFst_dic hB) G₁ (Φ p).1
  have hF2 := hasFDerivAt_s2FJ δ h0 hmono J₂ hu₂ (pkSnd_dic hB)
    G₂ (Φ p).2
  have hg := Ψi.hasFDerivAt.comp p
    ((hF1.comp p (hasFDerivAt_fst.comp p Φ.hasFDerivAt)).prodMk
      (hF2.comp p (hasFDerivAt_snd.comp p Φ.hasFDerivAt)))
  have heq : j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono =ᶠ[𝓝 p] fun y =>
      Ψi (j21F J₁ hu₁ hB G₁ δ h0 hmono (Φ y).1, j22F J₂ hu₂ hB G₂ δ h0 hmono (Φ y).2) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with y hy
    exact j2F_eq J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hy
  refine ScOperator.ext_base ?_
  rw [← E4, (hg.congr_of_eventuallyEq heq).fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  change Ψi ((fderiv ℝ (j21F J₁ hu₁ hB G₁ δ h0 hmono) (Φ p).1) (Φ v).1,
      (fderiv ℝ (j22F J₂ hu₂ hB G₂ δ h0 hmono) (Φ p).2) (Φ v).2) =
    Ψi ((j2D1 J₁ J₂ hu₁ hu₂ hB G₁ δ h0 hmono hx hs 0) (Φ v).1,
      (j2D2 J₁ J₂ hu₁ hu₂ hB G₂ δ h0 hmono hx hs 0) (Φ v).2)
  rw [E1, E2]


end Ball

/-! ## 3. The index -/

/-- **The index of `f_u` for `J` at the centre `u` is `n`**: for every atlas with discs in the
charts, glue data and weights with `δ₀ > 0`, at every smooth point of the ball of radius
`s2EtaRad` the linearization is sc-Fredholm of index `n`. -/
def S2IdxCentreJ (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (n : ℤ) : Prop :=
  ∀ (A : SectionAtlas (E := E2) sphere3 u) (hA : DiscsInCharts A) (G : GlueData A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 →
    ∀ (x : (S2DegLin.s2SecSc hu hA δ h0 hmono) 1)
      (hx : x ∈ (S2DegLin.s2SecSc hu hA δ h0 hmono).lvlSet
        (ball 0 (S2DegLin.s2EtaRad J hu hA)) 1)
      (hs : x ∈ (S2DegLin.s2SecSc hu hA δ h0 hmono).smoothLvl 1),
      IsScFredholm (derivOpAt (S2DegLin.S2J.isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) hx hs) ∧
        scIndex (derivOpAt (S2DegLin.S2J.isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) hx hs) = n

/-- `j` itself. -/
theorem s2IdxCentreJ_jStd {u : sphere3.S → S2} {hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u} {n : ℤ}
    (h : S2IdxCentre hu n) : S2IdxCentreJ jStd hu n := h

/-- **`½(1 − jJ)` invertible** (`GWMemoir.S2DegLin.S2J.s2_derivOpAt_etaJ`): index `2 + 2k`
when `P_k = P₂ ∘ u`. -/
theorem s2IdxCentreJ_fred (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))
    (hΘ : S2DegLin.S2J.S2ThUnit J) : S2IdxCentreJ J hu (2 + 2 * k) :=
  fun _ hA G δ h0 hmono hδ _ hx hs =>
    S2DegLin.S2J.s2_derivOpAt_etaJ J hu hA G δ h0 hmono hk hΘ hδ hx hs

/-- **`J = Ψ^* j` at a constant centre `c` with `Ψ(c) = c₀`**
(`GWMemoir.S2DegLin.S2J.s2_derivOpAt_etaP`): index `2`. -/
theorem s2IdxCentreJ_pullConst (Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) {c : S2}
    (hc : Ψ c = c0) : S2IdxCentreJ (nodeKT_pullJ Ψ jStd) (contMDiff_const (c := c)) 2 := by
  intro A hA G δ h0 hmono hδ x hx hs
  have hD : DiscsInChartsAt (S2DegLin.S2J.s2Pv Ψ (fun _ => c)) A :=
    fun _ _ _ => mem_extChartAt_source (I := 𝓘(ℝ, E2)) (Ψ c)
  obtain ⟨G'⟩ := exists_glueData sphere3_chartsOnto
    (reAtlasD (S2DegLin.S2J.s2Pv Ψ (fun _ => c)) A hD) rfl
  have hk : ∀ y : sphere3.S, projK 0 y = P2 (S2DegLin.S2J.s2Pv Ψ (fun _ => c) y) :=
    fun y => (projK_zero_const y).trans (congrArg P2 hc.symm)
  have H := S2DegLin.S2J.s2_derivOpAt_etaP Ψ contMDiff_const hA G hD G' δ h0 hmono hk hδ hx hs
  exact ⟨H.1, by rw [H.2]; norm_num⟩

section Index

variable (J₁ J₂ : AlmostComplexStructure E2 S2) {u₁ u₂ : sphere3.S → S2}
  (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁) (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂)
  {B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)} (hB : DiscsInCharts B) (G : GlueData B)
  (G₁ : GlueData (pkFst B)) (G₂ : GlueData (pkSnd B))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0) {n₁ n₂ : ℤ}
  (h₁ : S2IdxCentreJ J₁ hu₁ n₁) (h₂ : S2IdxCentreJ J₂ hu₂ n₂)

/-- **Memoir Proposition 4.25, p. 121, on the ball.** -/
theorem prop_4_25_j2F :
    Prop_4_25 (ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) (j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono)
      ⊥ ⊤ :=
  ncLoc_prop_4_25 (mapsTo_level_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono)
    (contDiff_levelMap_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0
      hmono) isOpen_ball
    (prop_4_25_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono)

include hδ G₁ G₂ h₁ h₂ in
/-- **Proposition 4.23 (1) on `S² × S²` at `u = (u₁, u₂)`**: index `n₁ + n₂`. -/
theorem derivOpAt_j2F_index {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet (ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) 1)
    (hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) hx hs) ∧
      scIndex (derivOpAt (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) hx hs) = n₁ + n₂ := by
  obtain ⟨e1, e2⟩ := h₁ (pkFst B) (pkFst_dic hB) G₁ δ h0 hmono hδ _ (j2_split_lvlSet hx).1
    (j2_split_smooth hs).1
  obtain ⟨e3, e4⟩ := h₂ (pkSnd B) (pkSnd_dic hB) G₂ δ h0 hmono hδ _ (j2_split_lvlSet hx).2
    (j2_split_smooth hs).2
  obtain ⟨h5, h6⟩ := ineg_prodMap_isScFredholm e1 e3
  obtain ⟨h7, h8⟩ := S2DegLin.S2J.isScFredholm_comp_scIso' h5 (pkSecIso hu₁ hu₂ hB δ h0 hmono)
  obtain ⟨h9, h10⟩ := isScFredholm_scIso_comp h7 (j2FibIso J₁ J₂ hu₁ hu₂ hB δ h0 hmono).symm
  rw [derivOpAt_j2F J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hx hs]
  exact ⟨h9, by rw [h10, h8, h6, e2, e4]⟩

include hδ G₁ G₂ h₁ h₂ in
theorem j2F_fderiv_isFredholm (m : ℕ) (p₀ : (pkSec4 hu₁ hu₂ hB δ h0 hmono) m)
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
  obtain ⟨s⟩ := (derivOpAt_j2F_index J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx hs).1
  exact s.isFredholm m

include hδ G₁ G₂ h₁ h₂ in
/-- **Memoir Proposition 4.23 on `S² × S²` at `u = (u₁, u₂)`**, on the ball; index
`n₁ + n₂`. -/
theorem prop_4_23_j2F :
    Prop_4_23 (ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) (j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) ⊥ ⊤
      (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) := by
  refine ⟨⟨fun x hx hs => (derivOpAt_j2F_index J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx
      hs).1, fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 (contDiff_levelMap_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono),
    ncLoc_prop_4_23_3_of (mapsTo_level_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂)
      hB G δ h0 hmono)
      (contDiff_levelMap_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono)
      isOpen_ball (j2F_fderiv_isFredholm J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂)⟩
  rw [(derivOpAt_j2F_index J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx hs).2,
    (derivOpAt_j2F_index J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx' hs').2]

include hδ G₁ G₂ h₁ h₂ in
/-- **Memoir Proposition 4.8 on `S² × S²` at `u = (u₁, u₂)`**, on the ball. -/
theorem prop_4_8_j2F :
    Prop_4_8 (ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) (j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) :=
  ncLoc_prop_4_8 isOpen_ball (mem_ball_self (j2Rad_pos J₁ J₂ hu₁ hu₂ hB δ h0 hmono))
    (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono)
    (prop_4_23_j2F J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂)
    (prop_4_25_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono)


end Index

/-! ## 4. The statements in memoir form -/

/-- **Propositions 4.23, 4.25 and 4.8 on `S² × S²` at `u = (u₁, u₂)`, in memoir form**, when
the factors have index `n₁` and `n₂`: an atlas of `u` with discs in the charts and glue data
exist, and for every weight sequence with `δ₀ > 0` there is a ball of positive radius on which
`f_u` represents the section, its linearization at every smooth point is sc-Fredholm of index
`n₁ + n₂`, and Propositions 4.23, 4.25 and 4.8 hold. -/
theorem prop_4_8_j2_memoir {u₁ u₂ : sphere3.S → S2}
    (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁) (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂)
    {J₁ J₂ : AlmostComplexStructure E2 S2} {n₁ n₂ : ℤ} (h₁ : S2IdxCentreJ J₁ hu₁ n₁)
        (h₂ : S2IdxCentreJ J₂ hu₂ n₂) :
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
            IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = n₁ + n₂) ∧
          Prop_4_23 (ball 0 r)
            (qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono) ⊥ ⊤ hf ∧
          Prop_4_25 (ball 0 r)
            (qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono) ⊥ ⊤ ∧
          Prop_4_8 (ball 0 r)
            (qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hA G δ h0 hmono) := by
  obtain ⟨B, hB, -⟩ :=
    exists_sectionAtlas_frameGood (E := E4) (J := (q2J J₁ J₂)) (contMDiff_uPair hu₁ hu₂)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto B rfl
  obtain ⟨G₁⟩ := exists_glueData sphere3_chartsOnto (pkFst B) rfl
  obtain ⟨G₂⟩ := exists_glueData sphere3_chartsOnto (pkSnd B) rfl
  refine ⟨B, hB, G, fun δ h0 hmono hδ => ⟨j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono,
      j2Rad_pos J₁ J₂ hu₁ hu₂ hB δ h0 hmono,
      fun x hx => qF_exists_rep_ball (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0
        hmono (mem_ball_zero_iff.2 (j2Rad_spec J₁ J₂ hu₁ hu₂ hB δ h0 hmono hx).1),
      isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono,
      fun x hx hs => derivOpAt_j2F_index J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂ hx hs,
      prop_4_23_j2F J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂,
      prop_4_25_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono,
      prop_4_8_j2F J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hδ h₁ h₂⟩⟩


/-- **A witness with `J₁ ≠ j`**: for the frozen structure `J₁ = Ψ_κ^* j ≠ j`
(`GWMemoir.nodeKT_jFrozen`, `κ ≠ κ₀`) and `J₂ = j`, at `u = (P_k, c)` with `k ≥ 1`, whose image
lies in no chart of `S² × S²`, the conclusions of `prop_4_8_j2_memoir` hold with index
`(2 + 4k) + 2`. -/
theorem prop_4_8_j2_frozen_memoir {κ₀ : ℂ} {h0 : κ₀ ≠ 0} {h1 : κ₀ ≠ 1} {κ : ℂ}
    (hκ : ‖κ - κ₀‖ < nodeKT_eps h0 h1) (hne : κ ≠ κ₀) {k : ℕ} (hk : k ≠ 0) (c : S2) :
    nodeKT_jFrozen hκ ≠ jStd ∧
    (∀ x : Q4, ¬ range (uPair (pkMap k) (fun _ => c)) ⊆ (chartAt E4 x).source) ∧
    ∃ (A : SectionAtlas (E := E4) sphere3 (uPair (pkMap k) (fun _ => c)))
      (hA : DiscsInCharts A) (G : GlueData A),
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), 0 < δ 0 → ∃ r > 0,
        ∃ hf : IsScSmooth (ball 0 r) (qF (q2J (nodeKT_jFrozen hκ) jStd) q4LocalAddition
            (contMDiff_uPair (contMDiff_pkMap k) contMDiff_const) hA G δ h0 hmono),
          (∀ (x : (qSecSc (contMDiff_uPair (contMDiff_pkMap k) contMDiff_const) hA
              δ h0 hmono) 1)
            (hx : x ∈ (qSecSc (contMDiff_uPair (contMDiff_pkMap k) contMDiff_const) hA
              δ h0 hmono).lvlSet (ball 0 r) 1)
            (hs : x ∈ (qSecSc (contMDiff_uPair (contMDiff_pkMap k) contMDiff_const) hA
              δ h0 hmono).smoothLvl 1),
            IsScFredholm (derivOpAt hf hx hs) ∧
              scIndex (derivOpAt hf hx hs) = (2 + 4 * k) + 2) ∧
          Prop_4_23 (ball 0 r) (qF (q2J (nodeKT_jFrozen hκ) jStd) q4LocalAddition
            (contMDiff_uPair (contMDiff_pkMap k) contMDiff_const) hA G δ h0 hmono) ⊥ ⊤ hf ∧
          Prop_4_8 (ball 0 r) (qF (q2J (nodeKT_jFrozen hκ) jStd) q4LocalAddition
            (contMDiff_uPair (contMDiff_pkMap k) contMDiff_const) hA G δ h0 hmono) := by
  refine ⟨S2DegLin.S2J.nodeKT_jFrozen_ne_jStd hκ hne,
    pk_range_not_chart (Or.inl (surjective_pkMap hk)), ?_⟩
  obtain ⟨A, hA, G, hP⟩ := prop_4_8_j2_memoir (contMDiff_pkMap k) contMDiff_const
    (s2IdxCentreJ_fred (nodeKT_jFrozen hκ) (contMDiff_pkMap k) (projK_pkMap k)
      (S2DegLin.S2J.s2ThUnit_jFrozen hκ))
    (s2IdxCentreJ_jStd (s2IdxCentre_const c))
  refine ⟨A, hA, G, fun δ h0 hmono hδ => ?_⟩
  obtain ⟨r, hr, -, hf, h2, h3, -, h4⟩ := hP δ h0 hmono hδ
  refine ⟨r, hr, hf, fun x hx hs => ⟨(h2 x hx hs).1, ?_⟩, h3, h4⟩
  rw [(h2 x hx hs).2]
  push_cast
  ring

end S2Q

end GWMemoir
