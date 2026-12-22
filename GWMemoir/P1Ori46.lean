import GWMemoir.P1Ori45

/-!
# Local data for the evaluations on the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `p1olLu`, `p1olJu`: the operators `D_ξ` and the structures `j ⊕ C_ξ⁻¹ j C_ξ` as functions of the
  point `u = (c, ξ)` of a chart of `O_sm`; `p1olLu_seg`, `p1olJu_seg`: their continuity along
  segments;
* `p1ol_sm_local`: the complex linear operators over a ball of the chart;
* `p1ol_sm_fderiv`, `p1ol_sm_inj`, `p1ol_sm_dJ`: the evaluations in the chart;
* **`p1ol_sm_md`**: the local data `P1olMd` exist at every smooth point of `O_sm`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

/-! ## 1. The operators as functions of the point of the chart -/

/-- `u = (c, ξ)` with `ξ` smooth and in the ball of radius `s2EtaRad`. -/
def P1olGd (u : (p1SmX hA δ h0 hmono) 0) : Prop :=
  p1SmP hA δ h0 hmono 0 u ∈ (s2SecSc hA δ h0 hmono).smooth ∧
    ‖(p1SmP hA δ h0 hmono 0 u).1‖ < s2EtaRad jStd A

open Classical in
/-- **`u ↦ D_ξ`**, `u = (c, ξ)`. -/
def p1olLu (u : (p1SmX hA δ h0 hmono) 0) :
    (p1SmX hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0 :=
  if h : P1olGd hA δ h0 hmono u then p1okDD hA G δ h0 hmono h.1 h.2 else 0

open Classical in
/-- **`u ↦ j ⊕ C_ξ⁻¹ j C_ξ`**, `u = (c, ξ)`. -/
def p1olJu (q : p1Conf3) (u : (p1SmX hA δ h0 hmono) 0) :
    (p1SmX hA δ h0 hmono) 0 →L[ℝ] (p1SmX hA δ h0 hmono) 0 :=
  if h : P1olGd hA δ h0 hmono u then p1okJT hA δ h0 hmono h.1 h.2 q else 0

theorem p1olLu_of {u : (p1SmX hA δ h0 hmono) 0} (h : P1olGd hA δ h0 hmono u) :
    p1olLu hA G δ h0 hmono u = p1okDD hA G δ h0 hmono h.1 h.2 := dif_pos h

theorem p1olJu_of (q : p1Conf3) {u : (p1SmX hA δ h0 hmono) 0} (h : P1olGd hA δ h0 hmono u) :
    p1olJu hA δ h0 hmono q u = p1okJT hA δ h0 hmono h.1 h.2 q := dif_pos h

theorem p1olP_smooth {u : (p1SmX hA δ h0 hmono) 0} (h : u ∈ (p1SmX hA δ h0 hmono).smooth) :
    p1SmP hA δ h0 hmono 0 u ∈ (s2SecSc hA δ h0 hmono).smooth := by
  rw [ScScale.mem_smooth_iff] at h ⊢
  intro m
  obtain ⟨w, hw⟩ := h m
  exact ⟨p1SmP hA δ h0 hmono m w, ((p1SmP hA δ h0 hmono).toBase_comm m w).trans
    (congrArg (p1SmP hA δ h0 hmono 0) hw)⟩

theorem p1olSo_norm {q : p1Conf3} {u : (p1SmX hA δ h0 hmono) 0}
    (hu : u ∈ p1olSo hA δ h0 hmono hr q) : ‖(p1SmP hA δ h0 hmono 0 u).1‖ < r :=
  mem_ball_zero_iff.1 hu.2

include hrS in
theorem p1olGd_of {q : p1Conf3} {u : (p1SmX hA δ h0 hmono) 0}
    (hu : u ∈ p1olSo hA δ h0 hmono hr q) (hs : u ∈ (p1SmX hA δ h0 hmono).smooth) :
    P1olGd hA δ h0 hmono u :=
  ⟨p1olP_smooth hA δ h0 hmono hs,
    (p1olSo_norm hA δ h0 hmono hr hu).trans_le (hrS.trans (min_le_left _ _))⟩

/-! ## 2. Continuity along segments -/

section Seg

variable {u₁ u₂ : (p1SmX hA δ h0 hmono) 0}
  (hg : ∀ s, P1olGd hA δ h0 hmono (u₁ + AffOrient.bet s • (u₂ - u₁)))
  (h₁ : u₁ ∈ (p1SmX hA δ h0 hmono).smooth) (h₂ : u₂ ∈ (p1SmX hA δ h0 hmono).smooth)
include hg h₁ h₂

/-- **`s ↦ C_{ξ_s}` is continuous** as a function with values in the operators. -/
theorem p1ol_C_cont : Continuous fun s : ℝ =>
    (p1okC hA δ h0 hmono (hg s).1 (hg s).2 0 :
      (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2SecSc hA δ h0 hmono) 0) := by
  refine continuous_iff_continuousAt.2 fun s₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have h := p1olC_seg_cont hA δ h0 hmono (p1olP_smooth hA δ h0 hmono h₁)
    (p1olP_smooth hA δ h0 hmono h₂) AffOrient.contDiff_bet
    (X := fun s => p1SmP hA δ h0 hmono 0 (u₁ + AffOrient.bet s • (u₂ - u₁)))
    (fun s => by rw [map_add, map_smul, map_sub]) (fun s => (hg s).1) (fun s => (hg s).2) s₀
    (half_pos hε)
  filter_upwards [h] with s hs
  rw [dist_eq_norm]
  exact (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le hs).trans_lt (half_lt_self hε)

theorem p1ol_JC_cont : Continuous fun s : ℝ =>
    p1okJC hA δ h0 hmono (hg s).1 (hg s).2 := by
  have hC := p1ol_C_cont hA δ h0 hmono hg h₁ h₂
  have hCi : Continuous fun s : ℝ => ((p1okC hA δ h0 hmono (hg s).1 (hg s).2 0).symm :
      (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2SecSc hA δ h0 hmono) 0) := by
    refine continuous_iff_continuousAt.2 fun s₀ => ?_
    have h1 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0)
      (p1okC hA δ h0 hmono (hg s₀).1 (hg s₀).2 0)).continuousAt
    have h2 := ContinuousAt.comp (f := fun s : ℝ =>
      (p1okC hA δ h0 hmono (hg s).1 (hg s).2 0 :
        (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2SecSc hA δ h0 hmono) 0)) (x := s₀) h1 hC.continuousAt
    exact h2.congr (Eventually.of_forall fun s => ContinuousLinearMap.inverse_equiv _)
  exact hCi.clm_comp (continuous_const.clm_comp hC)

/-- **`s ↦ D_{ξ_s}` is continuous.** -/
theorem p1olLu_seg : Continuous fun s : ℝ =>
    p1olLu hA G δ h0 hmono (u₁ + AffOrient.bet s • (u₂ - u₁)) := by
  have hC := p1ol_C_cont hA δ h0 hmono hg h₁ h₂
  exact (continuous_const.clm_comp (hC.clm_comp continuous_const)).congr fun s =>
    (p1olLu_of hA G δ h0 hmono (hg s)).symm

/-- **`s ↦ j ⊕ C⁻¹ j C` is continuous.** -/
theorem p1olJu_seg (q : p1Conf3) : Continuous fun s : ℝ =>
    p1olJu hA δ h0 hmono q (u₁ + AffOrient.bet s • (u₂ - u₁)) := by
  have hC := p1ol_JC_cont hA δ h0 hmono hg h₁ h₂
  refine continuous_iff_continuousAt.2 fun s₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 (continuous_iff_continuousAt.1 hC s₀) (ε / 2)
    (half_pos hε)] with s hs
  rw [dist_eq_norm] at hs ⊢
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v => ?_).trans_lt
    (half_lt_self hε)
  rw [p1olJu_of hA δ h0 hmono q (hg s), p1olJu_of hA δ h0 hmono q (hg s₀)]
  have e1 : ((p1okJT hA δ h0 hmono (hg s).1 (hg s).2 q -
      p1okJT hA δ h0 hmono (hg s₀).1 (hg s₀).2 q) v) =
      ((p1okMT q v.1 - p1okMT q v.1, p1okJH hA δ h0 hmono (hg s).1 (hg s).2 v.2 -
        p1okJH hA δ h0 hmono (hg s₀).1 (hg s₀).2 v.2) : (p1SmX hA δ h0 hmono) 0) := rfl
  rw [e1, sub_self]
  refine (Prod.norm_def _).trans_le (max_le (by
    rw [norm_zero]; positivity) ?_)
  have h3 := ContinuousLinearMap.le_of_opNorm_le _ hs.le v.2.1
  exact h3.trans (mul_le_mul_of_nonneg_left (norm_snd_le v) (half_pos hε).le)

end Seg

/-! ## 3. The operators over a ball -/

include hδ hrS in
/-- **The operators `D_ξ` over a ball of the chart of `O_sm` at `q`.** -/
theorem p1ol_sm_local (q : p1Conf3) {u₀ : (p1SmX hA δ h0 hmono) 0} {ρ : ℝ}
    (hρ : ball u₀ ρ ⊆ p1olSo hA δ h0 hmono hr q) :
    ∃ D : P1olLocal (p1OrC hA δ h0 hmono hr hrR d q) (p1OrSec hA G δ h0 hmono hr hrR d) u₀ ρ,
      D.J = p1olJu hA δ h0 hmono q ∧ D.I = fun _ => -p1ordJF δ h0 hmono hA := by
  have hgd : ∀ u ∈ ball u₀ ρ, u ∈ (p1SmX hA δ h0 hmono).smooth → P1olGd hA δ h0 hmono u :=
    fun u hu hs => p1olGd_of hA δ h0 hmono hr hrS (hρ hu) hs
  have hseg : ∀ u₁ ∈ ball u₀ ρ, u₁ ∈ (p1SmX hA δ h0 hmono).smooth → ∀ u₂ ∈ ball u₀ ρ,
      u₂ ∈ (p1SmX hA δ h0 hmono).smooth → ∀ s : ℝ,
        P1olGd hA δ h0 hmono (u₁ + AffOrient.bet s • (u₂ - u₁)) := fun u₁ h₁ s₁ u₂ h₂ s₂ s =>
    hgd _ ((convex_ball u₀ ρ).add_smul_sub_mem h₁ h₂ (AffOrient.bet_mem s))
      (Submodule.add_mem _ s₁ (Submodule.smul_mem _ _ (Submodule.sub_mem _ s₂ s₁)))
  have hF : ContDiff ℝ ∞ (p1SmF hA G δ h0 hmono) := by
    have h1 := contDiff_levelMap_s2F jStd hA G δ h0 hmono 0
    rw [funext (levelMap_zero _)] at h1
    exact h1.comp (p1SmP hA δ h0 hmono 0).contDiff
  refine ⟨{
    full := fun z _ k => rfl
    ball_sub := hρ
    G := p1SmF hA G δ h0 hmono
    principal := fun u hu => p1OrC_principal hA G δ h0 hmono hr hrR d q (hρ hu)
    G' := fderiv ℝ (p1SmF hA G δ h0 hmono)
    deriv := fun u _ => (hF.differentiable (by simp) u).hasFDerivAt
    deriv_cont := (hF.continuous_fderiv (by simp)).continuousOn
    L := p1olLu hA G δ h0 hmono
    L_surj := fun u hu hs => by
      rw [p1olLu_of hA G δ h0 hmono (hgd u hu hs)]
      exact p1okDD_onto hA G δ h0 hmono _ _ hδ
    L_eq := fun u hu hs => ?_
    J := p1olJu hA δ h0 hmono q
    J_sq := fun u hu hs v => by
      rw [p1olJu_of hA δ h0 hmono q (hgd u hu hs)]
      exact p1okJT_sq hA δ h0 hmono _ _ q v
    I := fun _ => -p1ordJF δ h0 hmono hA
    I_sq := fun _ _ _ v => p1ok_negJF_sq hA δ h0 hmono v
    lin := fun u hu hs v => by
      rw [p1olJu_of hA δ h0 hmono q (hgd u hu hs), p1olLu_of hA G δ h0 hmono (hgd u hu hs)]
      exact p1okDD_J hA G δ h0 hmono _ _ q v
    L_seg := fun u₁ h₁ s₁ u₂ h₂ s₂ =>
      p1olLu_seg hA G δ h0 hmono (hseg u₁ h₁ s₁ u₂ h₂ s₂) s₁ s₂
    J_seg := fun u₁ h₁ s₁ u₂ h₂ s₂ =>
      p1olJu_seg hA δ h0 hmono (hseg u₁ h₁ s₁ u₂ h₂ s₂) s₁ s₂ q }, rfl, rfl⟩
  have hb : p1SmP hA δ h0 hmono 0 u ∈ ball 0 (s2Rad jStd A) :=
    mem_ball_zero_iff.2 ((hgd u hu hs).2.trans_le (s2EtaRad_le _ _))
  obtain ⟨S, hS⟩ := p1okC_scPlus hA G δ h0 hmono (hgd u hu hs).1 (hgd u hu hs).2 hb
  have hd : HasFDerivAt (p1SmF hA G δ h0 hmono)
      ((s2DFv jStd hA G δ h0 hmono hb).comp (p1SmP hA δ h0 hmono 0)) u :=
    (hasFDerivAt_s2F_at jStd hA G δ h0 hmono hb).comp u (p1SmP hA δ h0 hmono 0).hasFDerivAt
  refine ⟨S.comp (p1SmP hA δ h0 hmono), fun v => ?_⟩
  rw [p1olLu_of hA G δ h0 hmono (hgd u hu hs)]
  exact (hS (p1SmP hA δ h0 hmono 0 v)).trans (congrArg (fun T : (p1SmX hA δ h0 hmono) 0 →L[ℝ]
    (s2FibSc jStd hA δ h0 hmono) 0 => T v + S.toScOperator 0 (p1SmP hA δ h0 hmono 0 v))
      hd.fderiv.symm)

/-! ## 4. The evaluations in the chart -/

section Pt

variable {x : p1SmO hA δ h0 hmono r} (q : p1Conf3)
  (hq : x ∈ (p1SmChart hA δ h0 hmono hr q).source)
  (hs : x ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet)

local notation "PT" => p1okPt hA δ h0 hmono hr hrR d q hq hs

/-- The derivative of `T_z` at `x ∈ O_sm` is the classical derivative in the chart. -/
theorem p1ol_sm_fderiv (z : S2) : P1olEv (PT) (p1olSmT hA δ h0 hmono z) fun v =>
    fderiv ℝ (p1olSmR hA δ h0 hmono q z) (p1SmChart hA δ h0 hmono hr q x) v.1 := by
  have hOo : IsOpen (p1olSo hA δ h0 hmono hr q) := p1SmChart_isOpen_O hA δ h0 hmono hr q
  set u₀ : (p1SmX hA δ h0 hmono) 0 := p1SmChart hA δ h0 hmono hr q x with hu₀
  have hu0 : u₀ ∈ p1olSo hA δ h0 hmono hr q := (p1SmChart hA δ h0 hmono hr q).mapsTo_model _ hq
  have hd := ((p1ol_smR_smooth hA δ h0 hmono hr q z).contDiffAt (hOo.mem_nhds hu0)).differentiableAt
    (by simp)
  have hz0 : (PT).c.φ.model.E.toBase 1 (PT).z = u₀ := (PT).toBase_z
  have hz : (PT).z ∈ (p1SmX hA δ h0 hmono).lvlSet (p1olSo hA δ h0 hmono hr q) 1 :=
    (congrArg (fun a => a ∈ p1olSo hA δ h0 hmono hr q) hz0).mpr hu0
  have hsc : IsScSmooth (F := ScBanach.const E3) (p1olSo hA δ h0 hmono hr q)
      (p1olSmR hA δ h0 hmono q z) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (p1o2_relOpen hA δ h0 hmono hr q).isScDomain
      (p1ol_smR_smooth hA δ h0 hmono hr q z)
  have he : EqOn (p1olSmR hA δ h0 hmono q z)
      (fun u => p1olSmT hA δ h0 hmono z ((PT).c.φ.symm (StrongRetr.r (PT).c.R u)))
      (p1olSo hA δ h0 hmono hr q) := fun u hu => (p1ol_smR_eq hA δ h0 hmono hr q z hu).symm
  refine ⟨p1olSo hA δ h0 hmono hr q, p1o2_relOpen hA δ h0 hmono hr q, subset_rfl, hz,
    hsc.isSc1.congr he, fun v => ?_⟩
  have h1 := scDeriv_eq_of_hasFDerivAt (p1o2_relOpen hA δ h0 hmono hr q) (hsc.isSc1.congr he)
    (z := (PT).z) hz (D := fderiv ℝ (p1olSmR hA δ h0 hmono q z) u₀) (by
      have h2 : HasFDerivAt (fun u : (p1SmX hA δ h0 hmono) 0 =>
          p1olSmT hA δ h0 hmono z ((PT).c.φ.symm (StrongRetr.r (PT).c.R u)))
          (fderiv ℝ (p1olSmR hA δ h0 hmono q z) u₀) u₀ := by
        refine hd.hasFDerivAt.congr_of_eventuallyEq ?_
        filter_upwards [hOo.mem_nhds hu0] with u hu
        exact p1ol_smR_eq hA δ h0 hmono hr q z hu
      exact hz0 ▸ h2)
  exact congrArg (fun T : (p1SmX hA δ h0 hmono) 0 →L[ℝ] E3 => T v.1) h1.symm

include hrS hq hs in
theorem p1ol_sm_inj {v v' : (p1SmX hA δ h0 hmono) 0}
    (h : ∀ z, fderiv ℝ (p1olSmR hA δ h0 hmono q z) (p1SmChart hA δ h0 hmono hr q x) v =
      fderiv ℝ (p1olSmR hA δ h0 hmono q z) (p1SmChart hA δ h0 hmono hr q x) v') : v = v' := by
  have k := p1ol_sm_sep hA δ h0 hmono hr hrR d hrS q hq hs
    (w := ⟨v, p1okPt_T hA δ h0 hmono hr hrR d q hq hs v⟩)
    (w' := ⟨v', p1okPt_T hA δ h0 hmono hr hrR d q hq hs v'⟩) fun z L hL => by
      rw [hL.unique (p1ol_sm_fderiv hA δ h0 hmono hr hrR d q hq hs z)]
      exact h z
  exact congrArg Subtype.val k

include hrS hq hs in
theorem p1ol_sm_dJ (z : S2) (v : (p1SmX hA δ h0 hmono) 0) :
    fderiv ℝ (p1olSmR hA δ h0 hmono q z) (p1SmChart hA δ h0 hmono hr q x)
      (p1olJu hA δ h0 hmono q (p1SmChart hA δ h0 hmono hr q x) v) =
      crossL (p1olSmT hA δ h0 hmono z x)
        (fderiv ℝ (p1olSmR hA δ h0 hmono q z) (p1SmChart hA δ h0 hmono hr q x) v) := by
  have k := p1ol_sm_isJ hA δ h0 hmono hr hrR d hrS q hq hs z
    (p1ol_sm_fderiv hA δ h0 hmono hr hrR d q hq hs z)
    ⟨v, p1okPt_T hA δ h0 hmono hr hrR d q hq hs v⟩
  have hg : P1olGd hA δ h0 hmono (p1SmChart hA δ h0 hmono hr q x) :=
    ⟨p1okX0_smooth hA δ h0 hmono hr hrR d hs, p1okX0_eta hA δ h0 hmono hrS (x := x)⟩
  have e : (p1okTe hA δ h0 hmono hr hrR d hrS q hq hs 1
      ⟨v, p1okPt_T hA δ h0 hmono hr hrR d q hq hs v⟩).1 =
      p1olJu hA δ h0 hmono q (p1SmChart hA δ h0 hmono hr q x) v := by
    rw [p1olJu_of hA δ h0 hmono q hg, p1okTe, one_smul]
    rfl
  rw [← e]
  exact k

end Pt

/-- The structure `ζ ↦ j ∘ ζ = -ζ ∘ j` on the fibres of `O_sm × F₀`, read in the chart at `y₁`. -/
def p1olJF0 (y : (p1SmUnif hA δ h0 hmono hr hrR d).O)
    (w : (p1BunData_sm hA δ h0 hmono (p1SmUnif hA δ h0 hmono hr hrR d)).p ⁻¹' {y}) :
    (p1BunData_sm hA δ h0 hmono (p1SmUnif hA δ h0 hmono hr hrR d)).p ⁻¹' {y} :=
  open Classical in if hy : y ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet then
    (p1ohFK (p1okPt hA δ h0 hmono hr hrR d y.1 (mem_p1SmChart_source hA δ h0 hmono hr y) hy)).symm
      (p1okKe hA δ h0 hmono hr hrR d y.1 (mem_p1SmChart_source hA δ h0 hmono hr y) hy 1
        (p1ohFK (p1okPt hA δ h0 hmono hr hrR d y.1 (mem_p1SmChart_source hA δ h0 hmono hr y) hy)
          w)) else w

include hδ hrS in
/-- **Local data for the evaluations at every smooth point of `O_sm`.** -/
theorem p1ol_sm_md (x₀ : p1SmO hA δ h0 hmono r)
    (_hs₀ : x₀ ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet) :
    Nonempty (P1olMd (p1OrBun hA δ h0 hmono hr hrR d) (p1OrSec hA G δ h0 hmono hr hrR d)
      (fun w v => crossL w v) (p1olSmT hA δ h0 hmono) (p1olJF0 hA δ h0 hmono hr hrR d) x₀) := by
  have hq₀ := mem_p1SmChart_source hA δ h0 hmono hr x₀
  have hOo : IsOpen (p1olSo hA δ h0 hmono hr x₀.1) := p1SmChart_isOpen_O hA δ h0 hmono hr x₀.1
  have hu0 : p1SmChart hA δ h0 hmono hr x₀.1 x₀ ∈ p1olSo hA δ h0 hmono hr x₀.1 :=
    (p1SmChart hA δ h0 hmono hr x₀.1).mapsTo_model _ hq₀
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hOo _ hu0
  obtain ⟨D, hDJ, hDI⟩ := p1ol_sm_local hA G δ h0 hmono hr hrR d hδ hrS x₀.1 hb
  refine ⟨⟨p1OrC hA δ h0 hmono hr hrR d x₀.1, p1OrC_isChart hA δ h0 hmono hr hrR d x₀.1, hq₀, ρ, hρ,
    D, fun z u v => fderiv ℝ (p1olSmR hA δ h0 hmono x₀.1 z) u v, ?_, ?_, ?_, ?_⟩⟩
  · exact fun z y hy hs _ => p1ol_sm_fderiv hA δ h0 hmono hr hrR d x₀.1 hy hs z
  · exact fun y hy hs _ v v' h => p1ol_sm_inj hA δ h0 hmono hr hrR d hrS x₀.1 hy hs h
  · intro z y hy hs _ v
    rw [hDJ]
    exact p1ol_sm_dJ hA δ h0 hmono hr hrR d hrS x₀.1 hy hs z v
  · intro y hy hs _ v
    rw [hDI]
    have e : p1olJF0 hA δ h0 hmono hr hrR d y v = _ := dif_pos hs
    have k := congrArg (fun a => (a : (s2FibSc jStd hA δ h0 hmono) 0)) (congrArg Subtype.val
      ((congrArg (p1ohFK (p1okPt hA δ h0 hmono hr hrR d y.1
        (mem_p1SmChart_source hA δ h0 hmono hr y) hs)) e).trans
          (ContinuousLinearEquiv.apply_symm_apply _ _)))
    refine Eq.trans k ?_
    exact one_smul ℝ _

end Sm

end GWMemoir
