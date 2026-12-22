import GWMemoir.P1OrjB4

/-!
# Continuity of the complex linear operators at a smooth centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101), the
paths of linearizations, for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

For smooth points `ξ₁, ξ₂` of the section space at a centre `u` the operators `C_ξ`, `L_ξ`, `J_ξ`
of `GWMemoir.P1OrjB4` depend continuously, in the operator norm, on the point
`ξ_s = ξ₁ + β(s)(ξ₂ - ξ₁)` of the segment.

* `P1olbFamS`, `p1olbCf`, **`p1olbCf_smooth`**: a smooth family `σ_s` of sections of `u*TS²`, the
  coefficients of `C_{σ_s}` and their smoothness in `(s, p)`;
* **`p1olbC_norm_cont`**, **`p1olbC_seg_cont`**: continuity of `s ↦ C_{ξ_s}`;
* **`p1olbL_seg`**, **`p1olbJ_seg`**: continuity of `s ↦ L_{ξ_s}`, `J_{ξ_s}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.ChartChange GWMemoir.Reparam255

noncomputable section

namespace GWMemoir

variable (C : P1ggCentre)

/-! ## 1. The coefficients of `C_{σ_s}` -/

section Mat

variable {σ : ℝ → Section E2 sphere3}

/-- **The sections `σ_s` of `u*TS²` depend smoothly on `(s, y)`**, read in the charts of `S²`. -/
def P1olbFamS (σ : ℝ → Section E2 sphere3) : Prop :=
  ∀ z : S2, ContDiffOn ℝ ∞ (fun w : ℝ × E2 => S2DegLin.s2C C.u z (σ w.1) w.2)
    (Prod.snd ⁻¹' S2DegLin.s2UDom C.u z)

/-- The coefficients of the multiplication by `s2KM σ_s`. -/
def p1olbCf (σ : ℝ → Section E2 sphere3) (i : Fin (s2AtlasC (p1olbA0 C)).nd)
    (k l : Fin (Module.finrank ℝ C2)) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  mulCoef (s2AtlasC (p1olbA0 C)) (S2DegLin.s2KM C.u (σ z.1)) i k l z.2

theorem p1olbCf_supp (i k l) (z : ℝ × (ℝ × ℝ)) (hz : z.2 ∉ idCC.K) :
    p1olbCf C σ i k l z = 0 :=
  image_eq_zero_of_notMem_tsupport
    (f := mulCoef (s2AtlasC (p1olbA0 C)) (S2DegLin.s2KM C.u (σ z.1)) i k l) fun h =>
      hz (tsupport_mulCoef (s2AtlasC (p1olbA0 C)) _ i k l h)

variable {C}

/-- **The coefficients are smooth in `(s, p)`.** -/
theorem p1olbCf_smooth (hσ : P1olbFamS C σ)
    (hs : ∀ s, S2DegLin.S2EtaSmall jStd C.hu C.hA (σ s)) (i k l) :
    ContDiff ℝ ∞ (p1olbCf C σ i k l) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨s₀, p₀⟩ => ?_
  by_cases hp : p₀ ∈ tsupport chiP
  · have hpK : p₀ ∈ KP := tsupport_chiP hp
    set z : S2 := C.A.center i with hz
    set pl : ℝ × ℝ → E2 := sphere3.place (C.A.center i) (C.A.ε i) with hpl
    have hplc : ContDiff ℝ ∞ pl := contDiff_place _ _
    have hg : (pl p₀, S2DegLin.s2C C.u z (σ s₀) (pl p₀)) ∈ S2DegLin.s2Good jStd C.u z :=
      S2DegLin.s2Good2_sub (hs s₀ i p₀ hpK).1
    have hU : pl p₀ ∈ S2DegLin.s2UDom C.u z := hg.1.1
    have hUo := S2DegLin.isOpen_s2UDom C.hu.continuous z
    have hpl2 : ContDiffAt ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => pl w.2) (s₀, p₀) :=
      (hplc.comp contDiff_snd).contDiffAt
    have hYs : ContDiffAt ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => S2DegLin.s2C C.u z (σ w.1) (pl w.2))
        (s₀, p₀) :=
      ContDiffAt.comp (g := fun w : ℝ × E2 => S2DegLin.s2C C.u z (σ w.1) w.2)
        (f := fun w : ℝ × (ℝ × ℝ) => (w.1, pl w.2)) (s₀, p₀)
        ((hσ z).contDiffAt ((hUo.preimage continuous_snd).mem_nhds hU))
        (contDiffAt_fst.prodMk hpl2)
    have hUs : ContDiffAt ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => S2DegLin.s2U C.u z (pl w.2)) (s₀, p₀) :=
      ContDiffAt.comp (g := S2DegLin.s2U C.u z) (f := fun w : ℝ × (ℝ × ℝ) => pl w.2) (s₀, p₀)
        ((S2DegLin.contDiffOn_s2U C.hu z).contDiffAt (hUo.mem_nhds hU)) hpl2
    let Y : ℝ × (ℝ × ℝ) → E2 × E2 := fun w =>
      (S2DegLin.s2U C.u z (pl w.2), S2DegLin.s2C C.u z (σ w.1) (pl w.2))
    have hY : ContDiffAt ℝ ∞ Y (s₀, p₀) := hUs.prodMk hYs
    have hY0 : Y (s₀, p₀) ∈ s2Good jStd (C.u z) := hg.2
    have h1 : ContDiffAt ℝ ∞ (fun w => Ring.inverse (s2Gam jStd (C.u z) (Y w))) (s₀, p₀) :=
      ContDiffAt.comp (g := fun xc => Ring.inverse (s2Gam jStd (C.u z) xc)) (s₀, p₀)
        ((contDiffOn_s2GamInv jStd (C.u z)).contDiffAt (isOpen_s2Good.mem_nhds hY0)) hY
    have h2 : ContDiffAt ℝ ∞ (fun w => s2D2 (C.u z) (Y w)) (s₀, p₀) :=
      ContDiffAt.comp (g := s2D2 (C.u z)) (s₀, p₀)
        ((contDiffOn_s2D2 (C.u z)).contDiffAt ((isOpen_s2Dom (C.u z)).mem_nhds
          (s2Good_sub jStd (C.u z) hY0))) hY
    have k1 : ContDiffAt ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => S2DegLin.s2PsiU C.u z (pl w.2)) (s₀, p₀) :=
      ContDiffAt.comp (g := S2DegLin.s2PsiU C.u z) (f := fun w : ℝ × (ℝ × ℝ) => pl w.2) (s₀, p₀)
        ((S2DegLin.contDiffOn_s2PsiU C.hu z).contDiffAt (hUo.mem_nhds hU)) hpl2
    have k2 : ContDiffAt ℝ ∞ (fun w : ℝ × (ℝ × ℝ) =>
        s2PsiInvC (C.u z) (S2DegLin.s2U C.u z (pl w.2))) (s₀, p₀) :=
      ContDiffAt.comp (g := s2PsiInvC (C.u z)) (s₀, p₀)
        (contDiff_s2PsiInvC (C.u z)).contDiffAt hUs
    have h3 : ContDiffAt ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => S2DegLin.s2PsiU C.u z (pl w.2) ∘L
        (Ring.inverse (s2Gam jStd (C.u z) (Y w)) ∘L s2D2 (C.u z) (Y w)) ∘L
          s2PsiInvC (C.u z) (S2DegLin.s2U C.u z (pl w.2))) (s₀, p₀) :=
      k1.clm_comp ((h1.clm_comp h2).clm_comp k2)
    have h4 : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ) =>
        P2 (C.u (sphere3.discPt (C.A.center i) (C.A.ε i) w.2)) :=
      (contMDiff_iff_contDiff.1 ((S2DegLin.isSmoothMat_P2u C.hu).comp
        (contMDiff_discPt sphere3_chartsOnto _ _))).comp contDiff_snd
    have h5 := (contDiff_chiP.comp contDiff_snd).contDiffAt.mul
      ((crdL k).contDiff.contDiffAt.comp (s₀, p₀) ((h3.add h4.contDiffAt).clm_apply
        (contDiffAt_const (c := Module.finBasis ℝ C2 l))))
    refine h5.congr_of_eventuallyEq ?_
    have hgn : ∀ᶠ w : ℝ × (ℝ × ℝ) in 𝓝 (s₀, p₀),
        (pl w.2, S2DegLin.s2C C.u z (σ w.1) (pl w.2)) ∈ S2DegLin.s2Good jStd C.u z :=
      (hpl2.continuousAt.prodMk hYs.continuousAt).preimage_mem_nhds
        ((S2DegLin.isOpen_s2Good C.hu).mem_nhds hg)
    filter_upwards [hgn] with w hw
    have key := S2DegLin.s2KM_chart (η := σ w.1) z hw
    have e : S2DegLin.s2KM C.u (σ w.1) (sphere3.discPt (C.A.center i) (C.A.ε i) w.2) =
        S2DegLin.s2PsiU C.u z (pl w.2) ∘L
          (Ring.inverse (s2Gam jStd (C.u z) (Y w)) ∘L s2D2 (C.u z) (Y w)) ∘L
            s2PsiInvC (C.u z) (S2DegLin.s2U C.u z (pl w.2)) +
        P2 (C.u (sphere3.discPt (C.A.center i) (C.A.ε i) w.2)) :=
      congrArg (· + P2 (C.u (sphere3.discPt (C.A.center i) (C.A.ε i) w.2))) key
    change chiP w.2 * Jc (S2DegLin.s2KM C.u (σ w.1)
      (sphere3.discPt (C.A.center i) (C.A.ε i) w.2)) k l = _
    rw [e]
    rfl
  · have h0 : p1olbCf C σ i k l =ᶠ[𝓝 (s₀, p₀)] fun _ => 0 := by
      have h1 : ∀ᶠ w : ℝ × (ℝ × ℝ) in 𝓝 (s₀, p₀), w.2 ∉ tsupport chiP :=
        (continuous_snd (X := ℝ) (Y := ℝ × ℝ)).continuousAt.preimage_mem_nhds
          ((isClosed_tsupport chiP).isOpen_compl.mem_nhds (show (s₀, p₀).2 ∈ (tsupport chiP)ᶜ from
            hp))
      filter_upwards [h1] with w hw
      change chiP w.2 * _ = 0
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h0

end Mat

/-! ## 2. Norm continuity of `C` -/

section CNorm

variable {C}

/-- **`s ↦ C_{ξ_s}` is continuous in the operator norm**, for points `ξ_s` of the ball which are
represented by a smooth family of sections. -/
theorem p1olbC_norm_cont {σ : ℝ → Section E2 sphere3} (hσ : P1olbFamS C σ) {X : ℝ → C.W 0}
    (hXs : ∀ s, X s ∈ C.W.smooth) (hXn : ∀ s, ‖(X s).1‖ < p1olbRad C)
    (hE : ∀ s, p1olbEt C (hXs s) = σ s) (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∀ v, ‖p1olbCz C (hXs s) (hXn s) 0 v - p1olbCz C (hXs s₀) (hXn s₀) 0 v‖ ≤
      ε * ‖v‖ := by
  have hsm : ∀ s, S2DegLin.S2EtaSmall jStd C.hu C.hA (σ s) := fun s => by
    rw [← hE]; exact p1olbEt_small C (hXs s) (hXn s)
  set a := ‖((S2Deg.degSSc C.hu C.hA C.δ C.h0 C.hmono) 0 :
    (secSc (S2Deg.cAtlas C.A) C.δ C.h0 C.hmono) 0 →L[ℝ] _)‖ with ha
  set b := ‖((S2Deg.degTSc C.hu C.hA C.δ C.h0 C.hmono) 0 : C.W 0 →L[ℝ] _)‖ with hb
  set c : ℝ := ((Fintype.card (Fin (Module.finrank ℝ C2)) : ℕ) : ℝ) with hc
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set ε' := ε / (a * c * b + 1) with hε'
  have hd : 0 < a * c * b + 1 := by positivity
  have hε'0 : 0 < ε' := div_pos hε hd
  have h1 : ∀ᶠ s in 𝓝 s₀, ∀ i k l, ∀
      (ha : ContDiff ℝ ∞ fun x => p1olbCf C σ i k l (s, x) - p1olbCf C σ i k l (s₀, x))
      (haK : tsupport (fun x => p1olbCf C σ i k l (s, x) - p1olbCf C σ i k l (s₀, x)) ⊆ idCC.K),
      ‖ChartChange.op idCC (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) ha haK
        (Neck.δ_nonneg C.δ C.h0 C.hmono 0)‖ ≤ ε' :=
    eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun l =>
      p1ok_op_small (p1olbCf_smooth hσ hsm i k l) (p1olbCf_supp C i k l) s₀ (3 + 0) _ _ hε'0
  filter_upwards [h1] with s hs v
  have key : ∀ (η₁ η₂ : Section E2 sphere3) (e₁ : η₁ = σ s) (e₂ : η₂ = σ s₀)
      (g₁ : ∀ z : S2, ContDiffOn ℝ ∞ (S2DegLin.s2C C.u z η₁) (S2DegLin.s2UDom C.u z))
      (g₂ : ∀ z : S2, ContDiffOn ℝ ∞ (S2DegLin.s2C C.u z η₂) (S2DegLin.s2UDom C.u z))
      (n₁ : S2DegLin.S2EtaSmall jStd C.hu C.hA η₁) (n₂ : S2DegLin.S2EtaSmall jStd C.hu C.hA η₂),
      ‖S2DegLin.s2MIso C.hu C.hA C.δ C.h0 C.hmono g₁ n₁ 0 v -
        S2DegLin.s2MIso C.hu C.hA C.δ C.h0 C.hmono g₂ n₂ 0 v‖ ≤ ε * ‖v‖ := by
    rintro _ _ rfl rfl g₁ g₂ n₁ n₂
    set w := (S2Deg.degTSc C.hu C.hA C.δ C.h0 C.hmono) 0 v with hw
    have h2 := p1ok_mulSec_sub (A := p1olbA0 C) C.δ C.h0 C.hmono
      (S2DegLin.isSmoothMat_s2KM C.hu C.hA g₁ n₁) (S2DegLin.isSmoothMat_s2KM C.hu C.hA g₂ n₂)
      hε'0.le (fun i k l ha haK => hs i k l ha haK) w.1
    set m₁ := mulSc (S2Deg.cAtlas C.A) C.δ C.h0 C.hmono (S2DegLin.isSmoothMat_s2KM C.hu C.hA g₁ n₁)
      (S2DegLin.isSmoothMat_s2KMi C.hu C.hA g₁ n₁) (S2DegLin.s2KMi_s2KM C.hu C.hA n₁)
      (S2DegLin.s2KM_s2KMi C.hu C.hA n₁) 0 w with hm₁
    set m₂ := mulSc (S2Deg.cAtlas C.A) C.δ C.h0 C.hmono (S2DegLin.isSmoothMat_s2KM C.hu C.hA g₂ n₂)
      (S2DegLin.isSmoothMat_s2KMi C.hu C.hA g₂ n₂) (S2DegLin.s2KMi_s2KM C.hu C.hA n₂)
      (S2DegLin.s2KM_s2KMi C.hu C.hA n₂) 0 w with hm₂
    have h3 : S2DegLin.s2MIso C.hu C.hA C.δ C.h0 C.hmono g₁ n₁ 0 v -
        S2DegLin.s2MIso C.hu C.hA C.δ C.h0 C.hmono g₂ n₂ 0 v =
        (S2Deg.degSSc C.hu C.hA C.δ C.h0 C.hmono) 0 (m₁ - m₂) := by
      rw [map_sub]; rfl
    rw [h3]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h4 : ‖w‖ ≤ b * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    have h5 : ‖m₁ - m₂‖ ≤ c * ε' * ‖w‖ := h2
    have h6 : c * ε' * ‖w‖ ≤ c * ε' * (b * ‖v‖) :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg hc0 hε'0.le)
    refine (mul_le_mul_of_nonneg_left (h5.trans h6) ha0).trans ?_
    have h7 : a * (c * ε' * (b * ‖v‖)) = (a * c * b) * ε' * ‖v‖ := by ring
    have h8 : (a * c * b) * ε' ≤ ε := by
      rw [hε', mul_div_assoc', div_le_iff₀ hd]
      nlinarith
    rw [h7]
    exact mul_le_mul_of_nonneg_right h8 (norm_nonneg v)
  exact key _ _ (hE s) (hE s₀) _ _ _ _

/-- **Continuity along segments.** -/
theorem p1olbC_seg_cont {x₁ x₂ : C.W 0} (h₁ : x₁ ∈ C.W.smooth) (h₂ : x₂ ∈ C.W.smooth)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {X : ℝ → C.W 0} (hX : ∀ s, X s = x₁ + β s • (x₂ - x₁))
    (hXs : ∀ s, X s ∈ C.W.smooth) (hXn : ∀ s, ‖(X s).1‖ < p1olbRad C) (s₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∀ v, ‖p1olbCz C (hXs s) (hXn s) 0 v - p1olbCz C (hXs s₀) (hXn s₀) 0 v‖ ≤
      ε * ‖v‖ := by
  refine p1olbC_norm_cont (σ := fun s => p1olbEt C h₁ + β s • (p1olbEt C h₂ - p1olbEt C h₁))
    (fun z => ?_) hXs hXn (fun s => ?_) s₀ hε
  · have e : (fun w : ℝ × E2 => S2DegLin.s2C C.u z (p1olbEt C h₁ +
        β w.1 • (p1olbEt C h₂ - p1olbEt C h₁)) w.2) =
        fun w : ℝ × E2 => S2DegLin.s2C C.u z (p1olbEt C h₁) w.2 +
          β w.1 • (S2DegLin.s2C C.u z (p1olbEt C h₂) w.2 -
            S2DegLin.s2C C.u z (p1olbEt C h₁) w.2) := funext fun w => by
      set T := tangentCoordChange 𝓘(ℝ, E2) (C.u ((extChartAt 𝓘(ℝ, E2) z).symm w.2)) (C.u z)
        (C.u ((extChartAt 𝓘(ℝ, E2) z).symm w.2))
      change T (_ + β w.1 • (_ - _)) = T _ + β w.1 • (T _ - T _)
      rw [map_add, map_smul, map_sub]
    rw [e]
    have k₁ := (p1olbEt_smooth C h₁ z).comp (contDiff_snd (E := ℝ) (F := E2)).contDiffOn
      (s := Prod.snd ⁻¹' S2DegLin.s2UDom C.u z) fun _ h => h
    have k₂ := (p1olbEt_smooth C h₂ z).comp (contDiff_snd (E := ℝ) (F := E2)).contDiffOn
      (s := Prod.snd ⁻¹' S2DegLin.s2UDom C.u z) fun _ h => h
    exact k₁.add ((hβ.comp contDiff_fst).contDiffOn.smul (k₂.sub k₁))
  · funext y
    have h := congrArg (p1olbEv C y) (hX s)
    rw [map_add, map_smul, map_sub] at h
    have k := p1olbEt_ev C (hXs s) y
    have k₁ := p1olbEt_ev C h₁ y
    have k₂ := p1olbEt_ev C h₂ y
    exact k.symm.trans (h.trans (congrArg₂ (fun a b : E2 => a + β s • (b - a)) k₁ k₂))

end CNorm

/-! ## 3. The operators as functions of the point -/

section Fun

variable (Γ : P1olbGg C)

/-- `ξ` is smooth and in the ball of radius `p1olbRad`. -/
def P1olbGd (x : C.W 0) : Prop := x ∈ C.W.smooth ∧ ‖x.1‖ < p1olbRad C

open Classical in
/-- **`ξ ↦ L_ξ`.** -/
def p1olbLu (x : C.W 0) : C.W 0 →L[ℝ] (p1olbFb C) 0 :=
  if h : P1olbGd C x then p1olbL C h.1 h.2 Γ else 0

open Classical in
/-- **`ξ ↦ J_ξ`.** -/
def p1olbJu (x : C.W 0) : C.W 0 →L[ℝ] C.W 0 :=
  if h : P1olbGd C x then p1olbJ C h.1 h.2 Γ else 0

theorem p1olbLu_of {x : C.W 0} (h : P1olbGd C x) : p1olbLu C Γ x = p1olbL C h.1 h.2 Γ := dif_pos h

theorem p1olbJu_of {x : C.W 0} (h : P1olbGd C x) : p1olbJu C Γ x = p1olbJ C h.1 h.2 Γ := dif_pos h

variable {C} {u₁ u₂ : C.W 0} (hg : ∀ s, P1olbGd C (u₁ + AffOrient.bet s • (u₂ - u₁)))
  (h₁ : u₁ ∈ C.W.smooth) (h₂ : u₂ ∈ C.W.smooth)
include hg h₁ h₂

theorem p1olbAl_seg : Continuous fun s : ℝ =>
    (p1olbAl C (hg s).1 (hg s).2 Γ : C.W 0 →L[ℝ] (p1olbW0 C) 0) := by
  have h : Continuous fun s : ℝ => (p1olbCz C (hg s).1 (hg s).2 0 : C.W 0 →L[ℝ] C.W 0) := by
    refine continuous_iff_continuousAt.2 fun s₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    have h := p1olbC_seg_cont h₁ h₂ AffOrient.contDiff_bet
      (X := fun s => u₁ + AffOrient.bet s • (u₂ - u₁)) (fun s => rfl) (fun s => (hg s).1)
      (fun s => (hg s).2) s₀ (half_pos hε)
    filter_upwards [h] with s hs
    rw [dist_eq_norm]
    exact (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le hs).trans_lt (half_lt_self hε)
  exact (continuous_const (y := (Γ.I 0 : C.W 0 →L[ℝ] (p1olbW0 C) 0))).clm_comp h

/-- **`s ↦ L_{ξ_s}` is continuous.** -/
theorem p1olbL_seg : Continuous fun s : ℝ => p1olbLu C Γ (u₁ + AffOrient.bet s • (u₂ - u₁)) :=
  (continuous_const.clm_comp (continuous_const.clm_comp (p1olbAl_seg Γ hg h₁ h₂))).congr fun s =>
    (p1olbLu_of C Γ (hg s)).symm

/-- **`s ↦ J_{ξ_s}` is continuous.** -/
theorem p1olbJ_seg : Continuous fun s : ℝ => p1olbJu C Γ (u₁ + AffOrient.bet s • (u₂ - u₁)) := by
  have hC := p1olbAl_seg Γ hg h₁ h₂
  have hCi : Continuous fun s : ℝ => ((p1olbAl C (hg s).1 (hg s).2 Γ).symm :
      (p1olbW0 C) 0 →L[ℝ] C.W 0) := by
    refine continuous_iff_continuousAt.2 fun s₀ => ?_
    have h1 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0)
      (p1olbAl C (hg s₀).1 (hg s₀).2 Γ)).continuousAt
    have h2 := ContinuousAt.comp (f := fun s : ℝ =>
      (p1olbAl C (hg s).1 (hg s).2 Γ : C.W 0 →L[ℝ] (p1olbW0 C) 0)) (x := s₀) h1 hC.continuousAt
    exact h2.congr (Eventually.of_forall fun s => ContinuousLinearMap.inverse_equiv _)
  exact (hCi.clm_comp (continuous_const.clm_comp hC)).congr fun s =>
    (p1olbJu_of C Γ (hg s)).symm

end Fun

end GWMemoir
