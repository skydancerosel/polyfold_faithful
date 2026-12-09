import GWMemoir.Torus4NodeB
import GWMemoir.Torus4NodeFibProps
import GWMemoir.SaFredNeGerm
import GWMemoir.IndexAtLocal
import GWMemoir.Index46FBridge
import Polyfold.Chapter3.ParamPerturbation
import Polyfold.Chapter3.RestrictOpenGerms

/-!
# Pulled-back strong bundle charts over `O_q`, centred at a smooth point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.23,
4.25 (pp. 102–121), on the strong bundle `ι*K → O_q` of `GWMemoir.Torus4NodeB` (`K → O` the
strong bundle of `GWMemoir.SaFredBundle`, `ι : O_q → O` the inclusion), read through the 2021
book, Proposition 2.6.8 (pull-backs of strong bundles), Definitions 2.5.1 (re-centring) and 3.1.4
(fillings).

At a smooth point `x₀ ∈ O_q`, `e = x₀`, the chart of `ι*K` is pulled back from the chart of
`K → O` re-centred at `e` (`saCentred`) along the chart of `O_q` re-centred at `e`; its base
retraction is the one of `saCentred` restricted to the open set `{v : ‖(v + e)₂‖ < r_q}`
(`t4nfRZ`), whose image is `O_q − e`.  Since the base retraction `r` of `K → O` keeps the
coordinate `a` and the fibre retraction `ρ_a` depends on `a` only, the pulled-back strong bundle
retraction agrees with the one of `saCentred` on its domain (`t4nf_pullbackR_eq`), so the filled
section `v ↦ fGlue(v + e)` of `saCentred` is a filling there as well.

* `t4nfFillingGerm_congrR` (generic): a filling germ only depends on the strong bundle
  retraction over its domain.
* `t4nfC`, `t4nfψ`, `t4nfRZ`, **`t4nfD`**: the chart data; `t4nfD_g`: the transition
  `g = φ ∘ ι ∘ ψ⁻¹` is the identity on `O_q − e`.
* `t4nfSec`: the section `p ↦ (p, fGlue p)` of `ι*K → O_q`, the pull-back of `saSec`.
* **`t4nf_fill`**: `v ↦ fGlue(v + e)` is a 2021 filling of the principal part of `t4nfSec` in the
  pulled-back chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongRetr
open Neck (isCutoff_stdCutoff)

/-! ### 1. Fillings depend on the strong bundle retraction over the domain only -/

section CongrR

variable {E F : ScBanach} {C U : Set (E 0)} {R R' : E 0 × F 0 → E 0 × F 0}

/-- **A filling germ depends on the strong bundle retraction only over `U ◁ F`**: if `R = R'`
on `U × F`, a filling for `R` is a filling for `R'`. -/
theorem t4nfFillingGerm_congrR (hU : IsRelOpenInQuadrant E C U)
    (hR : IsStrongBundleRetraction U R) (hR' : IsStrongBundleRetraction U R')
    (h0 : (0 : E 0) ∈ U) {fb g : E 0 → F 0} (hRR : ∀ u ∈ U, ∀ k : F 0, R (u, k) = R' (u, k))
    (h : IsFillingGerm hU hR h0 fb g) : IsFillingGerm hU hR' h0 fb g := by
  have hr : ∀ u ∈ U, r R u = r R' u := fun u hu => congrArg Prod.fst (hRR u hu 0)
  have himg : r R '' U = r R' '' U := image_congr hr
  have hρ : ∀ y ∈ U, ρ R (r R y) (g y) = ρ R' (r R' y) (g y) := fun y hy => by
    rw [hr y hy]
    exact congrArg Prod.snd (hRR _ (r_mem hR' hy) _)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h.eq_on] with x hx hxO
    rw [← himg] at hxO
    exact hx hxO
  · filter_upwards [h.mem_of_fixed] with y hy hyU hfix
    rw [← himg]
    exact hy hyU (by rw [hρ y hyU]; exact hfix)
  · obtain ⟨G, hGU, hgs, Dk, hDk, Φ, hΦ⟩ := h.germ
    have hD : scDeriv U (r R) 0 = scDeriv U (r R') 0 :=
      scDeriv_eq_of_eqOn_relOpen hU (hR.baseRetraction hU).isSc1 (hR'.baseRetraction hU).isSc1
        subset_rfl subset_rfl hr (by rw [ScBanach.mem_lvlSet, map_zero]; exact h0)
    have hρ0 : ρCLM hR h0 = ρCLM hR' h0 :=
      ContinuousLinearMap.ext fun k => congrArg Prod.snd (hRR 0 h0 k)
    refine ⟨G, hGU, hgs, Dk, hDk.congr fun y hy => ?_, ?_⟩
    · simp only [fillDefect]
      rw [hρ y (hGU hy)]
    · rw [← hD, ← hρ0]
      exact ⟨Φ, hΦ⟩

end CongrR

/-! ### 2. The chart data at a smooth point of `O_q` -/

section Chart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "OQS" => saQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "OO" => saO J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "EE" => linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)
local notation "CC" => saChart J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "BB" => saBundle J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PP" => saP J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FG" => fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "QP" => saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "ψQ" => saURetractChart (saQ_isScRetract q J hsm G δ h0 hmono hA hδ hδ0 hG
  isCutoff_stdCutoff) (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff)
local notation "ιQ" => t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG

/-- The presentation `C = univ` of the quadrant of `ℂ ⊕ H^{3,δ₀}_c`. -/
abbrev t4nfT := TrivialBundle.univPres (linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG))

lemma t4nf_hTc : (CC).φ.model.C = (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG) 0 ⁻¹'
    quadrant 0 (linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) 0 :=
  TrivialBundle.univ_eq_univPres _

lemma t4nf_hTq : (ψQ).model.C = (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG) 0 ⁻¹'
    quadrant 0 (linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) 0 :=
  (univ_prod_univ (α := ℂ) (β := (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0)).trans
    (TrivialBundle.univ_eq_univPres (linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)))

lemma t4nf_N (e : EE 0) : recentreNbhd (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG) e = univ :=
  recentreNbhd_eq_univ_of (TrivialBundle.univ_eq_univPres _) e

variable {e : (linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) 0}
  (he : e ∈ (linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)).smooth)

/-- The chart of `K → O` re-centred at `e`. -/
abbrev t4nfC : StrongBundleChart (saBase J hsm G δ h0 hmono hA hδ hδ0 hG)
    (saP J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  saCentred J hsm G δ h0 hmono hA hδ hδ0 hG (t4nf_hTc q J hsm G δ h0 hmono hA hδ hδ0 hG) he

/-- The chart of `O_q` re-centred at `e`. -/
abbrev t4nfψ : MChart (ULift.{1} OQ) :=
  (ψQ).recentre (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG)
    (t4nf_hTq q J hsm G δ h0 hmono hA hδ hδ0 hG) e he

variable (e) in
/-- The ball `‖(v + e)₂‖ < r_q` of the re-centred coordinates. -/
def t4nfBall : Set (EE 0) := {v | ‖(v + e).2‖ < saQRad (E := E) q}

variable (e) in
lemma isOpen_t4nfBall : IsOpen (t4nfBall q J hsm G δ h0 hmono hA hδ hδ0 hG e) :=
  isOpen_lt (continuous_norm.comp (continuous_snd.comp (continuous_id.add continuous_const)))
    continuous_const

/-- The base retraction of the re-centred chart of `K → O`, restricted to the ball: a retraction
onto `O_q − e`. -/
abbrev t4nfRZ : ScRetraction (linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG))
    (partialQuadrantAtWith (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG) e) :=
  ((t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he).isRetraction.baseRetraction
    (t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he).relOpen).restrictIn
    (isOpen_t4nfBall q J hsm G δ h0 hmono hA hδ hδ0 hG e)

/-- `O ∩ {‖v‖ < r_q} = O_q`. -/
lemma t4nf_mem_OQ {w : EE 0} (hw : w ∈ OO) (hb : ‖w.2‖ < saQRad (E := E) q) : w ∈ OQS := by
  have h := (mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG w).1 hw
  rw [t4nb_saA2_eq hG] at h
  exact ⟨⟨h.1, h.2⟩, hb⟩

lemma t4nfC_retract :
    ((t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he).isRetraction.baseRetraction
      (t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he).relOpen).retract = (fun v => v - e) '' OO := by
  refine (t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he).base_retract.trans ?_
  refine (MChart.recentre_model_O (CC).φ (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG)
    (t4nf_hTc q J hsm G δ h0 hmono hA hδ hδ0 hG) e he).trans ?_
  change (fun v : EE 0 => v - e) '' (OO ∩ recentreNbhd (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG)
    e) = _
  rw [t4nf_N q, inter_univ]

lemma t4nfψ_model_O :
    (t4nfψ q J hsm G δ h0 hmono hA hδ hδ0 hG he).model.O = (fun v => v - e) '' OQS := by
  refine (MChart.recentre_model_O (ψQ) (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG)
    (t4nf_hTq q J hsm G δ h0 hmono hA hδ hδ0 hG) e he).trans ?_
  change (fun v : EE 0 => v - e) '' (OQS ∩ recentreNbhd (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG)
    e) = _
  rw [t4nf_N q, inter_univ]

lemma t4nfRZ_retract :
    (t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he).retract = (fun v => v - e) '' OQS := by
  refine (ScRetraction.restrictIn_retract _ _).trans ?_
  refine (congrArg (fun S : Set (EE 0) => S ∩ t4nfBall q J hsm G δ h0 hmono hA hδ hδ0 hG e)
    (t4nfC_retract q J hsm G δ h0 hmono hA hδ hδ0 hG he)).trans ?_
  ext v
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hb⟩
    refine ⟨w, t4nf_mem_OQ q J hsm G δ h0 hmono hA hδ hδ0 hG hw ?_, rfl⟩
    have : ‖(w - e + e).2‖ < saQRad (E := E) q := hb
    rwa [sub_add_cancel] at this
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨w, t4nb_subset_saO q J hsm G δ h0 hmono hA hδ hδ0 hG hw, rfl⟩, ?_⟩
    change ‖(w - e + e).2‖ < saQRad (E := E) q
    rw [sub_add_cancel]
    exact hw.2

/-- `ψ⁻¹(w) = w + e` on `O_q − e`. -/
lemma t4nfψ_symm {w : EE 0} (hw : w + e ∈ OQS) :
    (t4nfψ q J hsm G δ h0 hmono hA hδ hδ0 hG he).symm w = ULift.up ⟨w + e, hw⟩ := by
  classical
  change (if h : w + e ∈ OQS then ULift.up.{1} (⟨w + e, h⟩ : OQ) else _) = _
  rw [dif_pos hw]

/-- **The transition `g = φ ∘ ι ∘ ψ⁻¹` is the identity on `O_q − e`.** -/
lemma t4nf_g {w : EE 0} (hw : w + e ∈ OQS) :
    (t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he).φ
      (ιQ ((t4nfψ q J hsm G δ h0 hmono hA hδ hδ0 hG he).symm w)) = w := by
  rw [t4nfψ_symm q J hsm G δ h0 hmono hA hδ hδ0 hG he hw]
  change w + e - e = w
  exact add_sub_cancel_right w e

lemma t4nf_mem_RZ_retract {w : EE 0}
    (hw : w ∈ (t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he).retract) : w + e ∈ OQS := by
  rw [t4nfRZ_retract] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  rwa [sub_add_cancel]

lemma isChart_ψQ : (QP).IsChart (ψQ) := (QP).isChart_of_mem (mem_singleton _)

/-- **The pull-back chart data** at `e`: the chart of `K → O` and the chart of `O_q`, both
re-centred at `e`, with the base retraction `t4nfRZ` onto `O_q − e`. -/
def t4nfD : PullbackChartData (saBase J hsm G δ h0 hmono hA hδ hδ0 hG)
    (saP J hsm G δ h0 hmono hA hδ hδ0 hG) (QP) ιQ where
  c := t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he
  ψ := t4nfψ q J hsm G δ h0 hmono hA hδ hδ0 hG he
  isChart := MChart.recentre_isChart _ _ _ _ _ (isChart_ψQ q J hsm G δ h0 hmono hA hδ hδ0 hG)
  mapsTo z _ := by
    refine ⟨mem_univ _, ?_⟩
    change _ ∈ recentreNbhd (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG) e
    rw [t4nf_N q]
    exact mem_univ _
  RZ := t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he
  RZ_retract := (t4nfRZ_retract q J hsm G δ h0 hmono hA hδ hδ0 hG he).trans
    (t4nfψ_model_O q J hsm G δ h0 hmono hA hδ hδ0 hG he).symm
  smooth := by
    have hO := (t4nfψ q J hsm G δ h0 hmono hA hδ hδ0 hG he).model.isScRetract
    rw [isScSmoothRetractMap_iff_exists hO]
    set RZ := t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he
    have hRZ : RZ.retract = (t4nfψ q J hsm G δ h0 hmono hA hδ hδ0 hG he).model.O :=
      (t4nfRZ_retract q J hsm G δ h0 hmono hA hδ hδ0 hG he).trans
        (t4nfψ_model_O q J hsm G δ h0 hmono hA hδ hδ0 hG he).symm
    refine ⟨fun w hw => ?_, RZ, hRZ, ?_⟩
    · rw [← hRZ] at hw
      have h1 := t4nf_mem_RZ_retract q J hsm G δ h0 hmono hA hδ hδ0 hG he hw
      change (t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he).φ
        (ιQ ((t4nfψ q J hsm G δ h0 hmono hA hδ hδ0 hG he).symm w)) ∈ _
      rw [t4nf_g q J hsm G δ h0 hmono hA hδ hδ0 hG he h1,
        ← (t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he).base_retract]
      exact ((ScRetraction.restrictIn_retract _ _).subset hw).1
    · refine RZ.isScSmooth.congr RZ.isScDomain fun y hy => ?_
      have h1 := t4nf_mem_RZ_retract q J hsm G δ h0 hmono hA hδ hδ0 hG he (RZ.apply_mem_retract hy)
      exact (t4nf_g q J hsm G δ h0 hmono hA hδ hδ0 hG he h1).symm

/-- The section `p ↦ (p, fGlue p)` of `ι*K → O_q`: the pull-back of `saSec`. -/
abbrev t4nfSec : ULift.{1} OQ → pullbackSpace (saP J hsm G δ h0 hmono hA hδ hδ0 hG) ιQ :=
  pullbackLift ιQ (saSec J hsm G δ h0 hmono hA hδ hδ0 hG ∘ ιQ)
    fun z => (saSec_isScSmoothSection J hsm G δ h0 hmono hA hδ hδ0 hG).1 (ιQ z)

/-- `r_e(0) = 0` at a point `e ∈ O`. -/
lemma t4nf_r_zero (heO : e ∈ OO) :
    r (t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he).R 0 = 0 := by
  have hRR := saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG
  have h2 := saRe_r_add J hsm G δ h0 hmono hA hδ hδ0 hG
    (t4nf_hTc q J hsm G δ h0 hmono hA hδ hδ0 hG) he 0
  rw [zero_add, r_eq_self hRR heO] at h2
  exact add_eq_right.1 h2

lemma t4nf_zero_mem_RZ (heq : e ∈ OQS) :
    (0 : EE 0) ∈ (t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he).U := by
  have heO := t4nb_subset_saO q J hsm G δ h0 hmono hA hδ hδ0 hG heq
  have hb : (0 : EE 0) ∈ t4nfBall q J hsm G δ h0 hmono hA hδ hδ0 hG e := by
    change ‖((0 : EE 0) + e).2‖ < _
    rw [zero_add]
    exact heq.2
  refine ⟨⟨zero_mem_saUe_of J hsm G δ h0 hmono hA hδ hδ0 hG
    (t4nf_hTc q J hsm G δ h0 hmono hA hδ hδ0 hG) he heO, ?_⟩, hb⟩
  exact (congrArg (fun x : EE 0 => x ∈ t4nfBall q J hsm G δ h0 hmono hA hδ hδ0 hG e)
    (t4nf_r_zero q J hsm G δ h0 hmono hA hδ hδ0 hG he heO)).mpr hb

/-- **The pulled-back strong bundle retraction is the re-centred one** on `U_Z × F`: the base
retraction keeps `a` and `ρ_a` depends on `a` only. -/
lemma t4nf_pullbackR_eq (q₀ : pullbackSpace (saP J hsm G δ h0 hmono hA hδ hδ0 hG) ιQ)
    {u : EE 0} (hu : u ∈ (t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he).U) (k : SF 0) :
    (t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he).R (u, k) =
      ((t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG he).toChart q₀).R (u, k) := by
  set RZ := t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he
  have hR := saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG
    (t4nf_hTc q J hsm G δ h0 hmono hA hδ hδ0 hG) he
  have hw := t4nf_mem_RZ_retract q J hsm G δ h0 hmono hA hδ hδ0 hG he (RZ.apply_mem_retract hu)
  have hg : (t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG he).g (RZ u) = RZ u :=
    t4nf_g q J hsm G δ h0 hmono hA hδ hδ0 hG he hw
  change _ = (RZ u, ((t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he).R
    ((t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG he).g (RZ u), k)).2)
  rw [hg]
  refine Prod.ext (hR.fst_independent u hu.1.1 k 0) ?_
  exact (saRe_ρ J hsm G δ h0 hmono hA hδ hδ0 hG (t4nf_hTc q J hsm G δ h0 hmono hA hδ hδ0 hG) he
    u k).trans (saRe_ρ_r J hsm G δ h0 hmono hA hδ hδ0 hG
      (t4nf_hTc q J hsm G δ h0 hmono hA hδ hδ0 hG) he u k).symm

/-- The principal part of `t4nfSec` in the pulled-back chart is `v ↦ fGlue(v + e)` on
`O_q − e`. -/
lemma t4nf_principal (q₀ : pullbackSpace (saP J hsm G δ h0 hmono hA hδ hδ0 hG) ιQ)
    {w : EE 0} (hw : w ∈ (t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he).retract) :
    ((t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG he).toChart q₀).principal
      (t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG) w = FG (w + e) := by
  set d := t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG he
  have hwO : w ∈ d.ψ.model.O := by rw [← d.RZ_retract]; exact hw
  have h1 := t4nf_mem_RZ_retract q J hsm G δ h0 hmono hA hδ hδ0 hG he hw
  have h := congrArg Prod.snd (d.toChart_pullbackLift_comp q₀
    (saSec_isScSmoothSection J hsm G δ h0 hmono hA hδ hδ0 hG).1 hwO)
  refine h.trans ?_
  change (t4nfC q J hsm G δ h0 hmono hA hδ hδ0 hG he).principal
    (saSec J hsm G δ h0 hmono hA hδ hδ0 hG) (d.g w) = _
  rw [show d.g w = w from t4nf_g q J hsm G δ h0 hmono hA hδ hδ0 hG he h1]
  exact saPe_apply J hsm G δ h0 hmono hA hδ hδ0 hG (t4nf_hTc q J hsm G δ h0 hmono hA hδ hδ0 hG) he
    (t4nb_subset_saO q J hsm G δ h0 hmono hA hδ hδ0 hG h1)

/-- **The filled version in the pulled-back chart**: `v ↦ fGlue(v + e)` is a 2021 filling
(Definition 3.1.6 of the book) of the principal part of `t4nfSec` in `t4nfD.toChart`, at a point
`e ∈ O_q`. -/
theorem t4nf_fill (heq : e ∈ OQS)
    (q₀ : pullbackSpace (saP J hsm G δ h0 hmono hA hδ hδ0 hG) ιQ) :
    IsFilling2021 ((t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG he).toChart q₀).relOpen
      ((t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG he).toChart q₀).isRetraction
      (t4nf_zero_mem_RZ q J hsm G δ h0 hmono hA hδ hδ0 hG he heq)
      (((t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG he).toChart q₀).principal
        (t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG)) (fun v : EE 0 => FG (v + e)) := by
  have heO := t4nb_subset_saO q J hsm G δ h0 hmono hA hδ hδ0 hG heq
  set hT := t4nf_hTc q J hsm G δ h0 hmono hA hδ hδ0 hG
  set d := t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG he
  set RZ := t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he
  have hU := saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hR := saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have h0e := zero_mem_saUe_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO
  have hFV : IsFilledVersion hU hR h0e (saPe J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
      (fun v => FG (v + e)) := by
    by_cases h1 : e.1 = 0
    · exact saCentred_isFilledVersion J hsm G δ h0 hmono hA hδ hδ0 hG hT he h1
    · exact saCentred_isFilledVersion_ne J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO h1
  have h0Z := t4nf_zero_mem_RZ q J hsm G δ h0 hmono hA hδ hδ0 hG he heq
  have hRZ : IsStrongBundleRetraction RZ.U
      (saRe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) :=
    hR.restrictIn hU (isOpen_t4nfBall q J hsm G δ h0 hmono hA hδ hδ0 hG e)
  have hG1 := (hFV.isFillingGerm hU hR h0e).of_subset hU hR (d.toChart q₀).relOpen hRZ
    (fun u hu => hu.1.1) h0e h0Z
  have hG2 := t4nfFillingGerm_congrR (d.toChart q₀).relOpen hRZ (d.toChart q₀).isRetraction h0Z
    (fun u hu k => t4nf_pullbackR_eq q J hsm G δ h0 hmono hA hδ hδ0 hG he q₀ hu k) hG1
  have hG3 := hG2.congr (d.toChart q₀).relOpen (d.toChart q₀).isRetraction h0Z
    (fb' := (d.toChart q₀).principal (t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG))
    (fun x hx => by
      replace hx : x ∈ RZ.retract := hx
      have h1 := t4nf_mem_RZ_retract q J hsm G δ h0 hmono hA hδ hδ0 hG he hx
      rw [t4nf_principal q J hsm G δ h0 hmono hA hδ hδ0 hG he q₀ hx]
      exact saPe_apply J hsm G δ h0 hmono hA hδ hδ0 hG hT he
        (t4nb_subset_saO q J hsm G δ h0 hmono hA hδ hδ0 hG h1))
    (fun _ _ => rfl)
  refine hG3.isFilling2021 ⟨0, h0Z, ?_⟩
  exact t4nf_r_zero q J hsm G δ h0 hmono hA hδ hδ0 hG he heO

lemma isOpen_t4nfRZ : IsOpen (t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he).U := by
  obtain ⟨O, hO, hUeq⟩ := (t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he).relOpen.relOpen
  have hC : partialQuadrantAtWith (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG) e = univ :=
    ia_partialQuadrantAtWith_eq (TrivialBundle.univ_eq_univPres _) e
  rw [hUeq, hC, inter_univ]
  exact hO

lemma t4nf_mapsTo : MapsTo (fun v => v + e) (t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he).U
    (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) := fun v hv =>
  saBU_subset_glueU J hsm G δ h0 hmono hA hδ hδ0 hG
    ((mem_saUe_iff_add J hsm G δ h0 hmono hA hδ hδ0 hG
      (t4nf_hTc q J hsm G δ h0 hmono hA hδ hδ0 hG) he v).1 hv.1.1)

end Chart

/-! ### 3. `ChartProps` and the filling index at the smooth points of `O_q` -/

section Props

open Polyfold.StrongBundle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "EE" => linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)
local notation "FG" => fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "QP" => saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "ψQ" => saURetractChart (saQ_isScRetract q J hsm G δ h0 hmono hA hδ hδ0 hG
  isCutoff_stdCutoff) (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff)
local notation "ιQ" => t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "BQ" => StrongBundle.pullback (saBundle J hsm G δ h0 hmono hA hδ hδ0 hG)
  (t4nbι_isScSmoothMap q J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- A smooth point of `O_q` is a smooth vector of `ℂ ⊕ H^{3,δ₀}_c`. -/
lemma t4nf_smooth {x₀ : ULift.{1} OQ} (hx : x₀ ∈ (QP).smoothSet) :
    (x₀.down.1 : EE 0) ∈ (EE).smooth :=
  (MPolyfold.mem_smoothSet_iff (isChart_ψQ q J hsm G δ h0 hmono hA hδ hδ0 hG) (mem_univ _)).1 hx

/-- The pulled-back chart at a smooth point `x₀`, centred at `x₀`. -/
lemma t4nf_chart {x₀ : ULift.{1} OQ} (hx : x₀ ∈ (QP).smoothSet)
    (q₀ : pullbackSpace (saP J hsm G δ h0 hmono hA hδ hδ0 hG) ιQ) :
    (BQ).IsChart ((t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG
        (t4nf_smooth q J hsm G δ h0 hmono hA hδ hδ0 hG hx)).toChart q₀) ∧
      x₀ ∈ ((t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG
        (t4nf_smooth q J hsm G δ h0 hmono hA hδ hδ0 hG hx)).toChart q₀).φ.source ∧
      ((t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG
        (t4nf_smooth q J hsm G δ h0 hmono hA hδ hδ0 hG hx)).toChart q₀).φ x₀ = 0 := by
  have he := t4nf_smooth q J hsm G δ h0 hmono hA hδ hδ0 hG hx
  refine ⟨(t4nfD q J hsm G δ h0 hmono hA hδ hδ0 hG he).isChart_toChart _ _
    ((isChart_saChart J hsm G δ h0 hmono hA hδ hδ0 hG).recentre _
      (t4nf_hTc q J hsm G δ h0 hmono hA hδ hδ0 hG) _ he) q₀, ?_, ?_⟩
  · exact MChart.mem_recentre_source (ψQ) (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG)
      (t4nf_hTq q J hsm G δ h0 hmono hA hδ hδ0 hG) _ he (mem_univ _) rfl
  · exact MChart.recentre_apply_self (ψQ) (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG)
      (t4nf_hTq q J hsm G δ h0 hmono hA hδ hδ0 hG) _ he rfl

/-- **Memoir Propositions 4.7, 4.23, 4.25 on the nodal chart of the four-point family**
(pp. 102–121): `ChartProps` for the pulled-back section `p ↦ (p, fGlue p)` of `ι*K → O_q` at every
smooth point, in the pulled-back chart centred there, with the filling `v ↦ fGlue(v + e)`,
`A = ℂ ⊕ 0`, `H = 0 ⊕ H^{3,δ₀}_c`. -/
theorem t4nf_chartProps (x₀ : ULift.{1} OQ) (hx : x₀ ∈ (QP).smoothSet) :
    ChartProps (B := BQ) (t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG) x₀ := by
  have he := t4nf_smooth q J hsm G δ h0 hmono hA hδ hδ0 hG hx
  have heq := x₀.down.2
  set q₀ := t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG x₀
  obtain ⟨hc, hxs, hx0⟩ := t4nf_chart q J hsm G δ h0 hmono hA hδ hδ0 hG hx q₀
  have hUo := isOpen_t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he
  have hmaps := t4nf_mapsTo q J hsm G δ h0 hmono hA hδ hδ0 hG he
  have h0U := t4nf_zero_mem_RZ q J hsm G δ h0 hmono hA hδ hδ0 hG he heq
  have h47 := t4nf_prop_4_7 J hsm G δ h0 hmono hA hδ hδ0 hG he hUo hmaps
  obtain ⟨B', X', hsp, hfin, hAB, hXH, hker⟩ :=
    t4nf_split J hsm G δ h0 hmono hA hδ hδ0 hG he hUo hmaps h0U
  have hC : partialQuadrantAtWith (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG) (x₀.down.1 : EE 0) =
      univ := ia_partialQuadrantAtWith_eq (TrivialBundle.univ_eq_univPres _) _
  have hAf : FiniteDimensional ℝ (linFamA (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) :=
    instFiniteDimensionalRealSubtypeLvlLinFamDomOfNatNatMemSubmoduleLinFamA
  refine ⟨_, hc, hxs, hx0, h0U, hUo, fun v : EE 0 => FG (v + x₀.down.1),
    t4nf_fill q J hsm G δ h0 hmono hA hδ hδ0 hG he heq q₀, linFamA _, linFamH _, h47,
    t4nf_prop_4_23 J hsm G δ h0 hmono hA hδ hδ0 hG he hUo hmaps,
    t4nf_prop_4_25 J hsm G δ h0 hmono hA hδ hδ0 hG he hUo hmaps, isScSplitting_linFam,
    hAf, B', X', hsp, hfin, hAB, hXH, hker, ?_⟩
  change (0 : EE 0) ∈ interior (partialQuadrantAtWith (t4nfT q J hsm G δ h0 hmono hA hδ hδ0 hG)
    (x₀.down.1 : EE 0))
  rw [hC, interior_univ]
  exact mem_univ _

/-- **The filling index on the nodal chart is `dim E + 2`** at every smooth point of `O_q`
(memoir Theorem 4.6, p. 101, with `g = 0`, `A = 0`, `k = 4`). -/
theorem t4nf_fillerIndex (x₀ : ULift.{1} OQ) (hx : x₀ ∈ (QP).smoothSet) :
    Index46FFillerIndex (BQ) (t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG) x₀
      (Module.finrank ℝ E + 2 : ℕ) := by
  have he := t4nf_smooth q J hsm G δ h0 hmono hA hδ hδ0 hG hx
  have heq := x₀.down.2
  set q₀ := t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG x₀
  obtain ⟨hc, hxs, hx0⟩ := t4nf_chart q J hsm G δ h0 hmono hA hδ hδ0 hG hx q₀
  have hUo := isOpen_t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he
  have hmaps := t4nf_mapsTo q J hsm G δ h0 hmono hA hδ hδ0 hG he
  have h0U := t4nf_zero_mem_RZ q J hsm G δ h0 hmono hA hδ hδ0 hG he heq
  obtain ⟨hF, hi⟩ := t4nf_index J hsm G δ h0 hmono hA hδ hδ0 hG he hUo hmaps h0U
  refine ⟨_, hc, hxs, hx0, h0U, fun v : EE 0 => FG (v + x₀.down.1),
    t4nf_fill q J hsm G δ h0 hmono hA hδ hδ0 hG he heq q₀,
    t4nf_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG he hUo hmaps, hF, ?_⟩
  push_cast
  exact hi

end Props

end GWMemoir
