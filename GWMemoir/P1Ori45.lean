import GWMemoir.P1Ori44

/-!
# Norm continuity of `C_ξ` along smooth families of sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` near the
stable maps `(p, ξ)` of the smooth chart.

* `P1olFamS σ`: the sections `σ_s` depend smoothly on `(s, y)` in every chart of `S²`;
* `p1olB`, `p1olB_smooth`: the coefficients of the multiplications by `C_{σ_s}` are smooth in
  `(s, p)`;
* **`p1olC_norm_cont`**: `s ↦ C_{ξ_s}` is continuous in the operator norm on `H^{3,δ₀}_c`, for
  points `ξ_s` represented by such a family;
* **`p1olC_seg_cont`**: this holds along the segments between two smooth points of the ball.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.ChartChange GWMemoir.Reparam255

noncomputable section

namespace GWMemoir

/-! ## 1. Small coefficients -/

/-! ## 1. The coefficients of `C_{σ_s}` -/

section Mat

variable {A : SectionAtlas (E := E2) sphere3 ncMU} {σ : ℝ → Section E2 sphere3}

/-- **The sections `σ_s` depend smoothly on `(s, y)`**, read in the charts of `S²`. -/
def P1olFamS (σ : ℝ → Section E2 sphere3) : Prop :=
  ∀ z : S2, ContDiff ℝ ∞ fun w : ℝ × E2 => s2C z (σ w.1) w.2

/-- The coefficients of the multiplication by `s2KM σ_s`. -/
def p1olB (A : SectionAtlas (E := E2) sphere3 ncMU) (σ : ℝ → Section E2 sphere3)
    (i : Fin (s2AtlasC A).nd) (k l : Fin (Module.finrank ℝ C2)) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  mulCoef (s2AtlasC A) (s2KM (σ z.1)) i k l z.2

theorem p1olB_supp (i k l) (z : ℝ × (ℝ × ℝ)) (hz : z.2 ∉ idCC.K) :
    p1olB A σ i k l z = 0 :=
  image_eq_zero_of_notMem_tsupport (f := mulCoef (s2AtlasC A) (s2KM (σ z.1)) i k l) fun h =>
    hz (tsupport_mulCoef (s2AtlasC A) _ i k l h)

/-- **The coefficients are smooth in `(s, p)`.** -/
theorem p1olB_smooth (hσ : P1olFamS σ)
    (hs : ∀ s, S2EtaSmall jStd (A := A) (σ s)) (i k l) :
    ContDiff ℝ ∞ (p1olB A σ i k l) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨s₀, p₀⟩ => ?_
  by_cases hp : p₀ ∈ tsupport chiP
  · have hpK : p₀ ∈ KP := tsupport_chiP hp
    set z : S2 := A.center i with hz
    set pl : ℝ × ℝ → E2 := sphere3.place (A.center i) (A.ε i) with hpl
    have hplc : ContDiff ℝ ∞ pl := contDiff_place _ _
    have hg : (pl p₀, s2C z (σ s₀) (pl p₀)) ∈ s2Good2 jStd z := (hs s₀ i p₀ hpK).1
    let Y : ℝ × (ℝ × ℝ) → E2 × E2 := fun w => (pl w.2, s2C z (σ w.1) (pl w.2))
    have hYs : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ) => s2C z (σ w.1) (pl w.2) :=
      ContDiff.comp (g := fun w : ℝ × E2 => s2C z (σ w.1) w.2)
        (f := fun w : ℝ × (ℝ × ℝ) => (w.1, pl w.2)) (hσ z)
        (contDiff_fst.prodMk (hplc.comp contDiff_snd))
    have hY : ContDiff ℝ ∞ Y := (hplc.comp contDiff_snd).prodMk
      hYs
    have hY0 : Y (s₀, p₀) ∈ s2Good2 jStd z := hg
    have h1 : ContDiffAt ℝ ∞ (fun w => Ring.inverse (s2Gam jStd z (Y w))) (s₀, p₀) :=
      ((contDiffOn_s2GamInv jStd z).contDiffAt (isOpen_s2Good.mem_nhds hY0.1)).comp
        (g := fun xc => Ring.inverse (s2Gam jStd z xc)) (s₀, p₀) hY.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun w => s2D2 z (Y w)) (s₀, p₀) :=
      ((contDiffOn_s2D2 z).contDiffAt ((isOpen_s2Dom z).mem_nhds (s2Good_sub jStd z hY0.1))).comp
        (g := s2D2 z) (s₀, p₀) hY.contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => s2PsiC z (pl w.2) ∘L
        (Ring.inverse (s2Gam jStd z (Y w)) ∘L s2D2 z (Y w)) ∘L s2PsiInvC z (pl w.2)) (s₀, p₀) :=
      ((contDiff_s2PsiC z).comp (hplc.comp contDiff_snd)).contDiffAt.clm_comp
        ((h1.clm_comp h2).clm_comp
          ((contDiff_s2PsiInvC z).comp (hplc.comp contDiff_snd)).contDiffAt)
    have h4 : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ) =>
        P2 (sphere3.discPt ((s2AtlasC A).center i) ((s2AtlasC A).ε i) w.2) :=
      (contMDiff_iff_contDiff.1 ((isHoloProj_projK 2).smooth.comp
        (contMDiff_discPt sphere3_chartsOnto _ _))).comp contDiff_snd
    have h5 := (contDiff_chiP.comp contDiff_snd).contDiffAt.mul
      ((crdL k).contDiff.contDiffAt.comp (s₀, p₀) ((h3.add h4.contDiffAt).clm_apply
        (contDiffAt_const (c := Module.finBasis ℝ C2 l))))
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [hY.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_s2Dom z).mem_nhds (s2Good_sub jStd z hY0.1))] with w hw
    have hdom : (pl w.2, s2C z (σ w.1) (pl w.2)) ∈ s2Dom z := by
      exact hw
    have key := s2KM_chart (η := σ w.1) z hdom
    have e : s2KM (σ w.1) (sphere3.discPt ((s2AtlasC A).center i) ((s2AtlasC A).ε i) w.2) =
        s2PsiC z (pl w.2) ∘L (Ring.inverse (s2Gam jStd z (Y w)) ∘L s2D2 z (Y w)) ∘L
          s2PsiInvC z (pl w.2) +
        P2 (sphere3.discPt ((s2AtlasC A).center i) ((s2AtlasC A).ε i) w.2) := by
      refine congrArg (· + P2 (sphere3.discPt ((s2AtlasC A).center i) ((s2AtlasC A).ε i) w.2))
        (key.trans ?_)
      rfl
    change chiP w.2 * Jc (s2KM (σ w.1) _) k l = _
    rw [e]
    rfl
  · have h0 : p1olB A σ i k l =ᶠ[𝓝 (s₀, p₀)] fun _ => 0 := by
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

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **`s ↦ C_{ξ_s}` is continuous in the operator norm** on `H^{3,δ₀}_c`, for points `ξ_s` of the
ball of radius `s2EtaRad` which are represented by a smooth family of sections. -/
theorem p1olC_norm_cont {σ : ℝ → Section E2 sphere3} (hσ : P1olFamS σ)
    {X : ℝ → (s2SecSc hA δ h0 hmono) 0}
    (hXs : ∀ s, X s ∈ (s2SecSc hA δ h0 hmono).smooth) (hXn : ∀ s, ‖(X s).1‖ < s2EtaRad jStd A)
    (hE : ∀ s, p1okEt hA δ h0 hmono (X s) (hXs s) = σ s) (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∀ v, ‖p1okC hA δ h0 hmono (hXs s) (hXn s) 0 v -
      p1okC hA δ h0 hmono (hXs s₀) (hXn s₀) 0 v‖ ≤ ε * ‖v‖ := by
  have hsm : ∀ s, S2EtaSmall jStd (A := A) (σ s) := fun s => by
    rw [← hE]; exact p1okEt_small hA δ h0 hmono (hXs s) (hXn s)
  set a := ‖((s2SSc hA δ h0 hmono) 0 : (secSc (s2AtlasC A) δ h0 hmono) 0 →L[ℝ] _)‖ with ha
  set b := ‖((s2TSc hA δ h0 hmono) 0 : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] _)‖ with hb
  set c : ℝ := ((Fintype.card (Fin (Module.finrank ℝ C2)) : ℕ) : ℝ) with hc
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set ε' := ε / (a * c * b + 1) with hε'
  have hd : 0 < a * c * b + 1 := by positivity
  have hε'0 : 0 < ε' := div_pos hε hd
  have h1 : ∀ᶠ s in 𝓝 s₀, ∀ i k l, ∀
      (ha : ContDiff ℝ ∞ fun x => p1olB A σ i k l (s, x) - p1olB A σ i k l (s₀, x))
      (haK : tsupport (fun x => p1olB A σ i k l (s, x) - p1olB A σ i k l (s₀, x)) ⊆ idCC.K),
      ‖ChartChange.op idCC (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) ha haK
        (Neck.δ_nonneg δ h0 hmono 0)‖ ≤ ε' :=
    eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun l =>
      p1ok_op_small (p1olB_smooth hσ hsm i k l) (p1olB_supp i k l) s₀ (3 + 0) _ _ hε'0
  filter_upwards [h1] with s hs v
  have key : ∀ (η₁ η₂ : Section E2 sphere3) (e₁ : η₁ = σ s) (e₂ : η₂ = σ s₀)
      (g₁ : ∀ z : S2, ContDiff ℝ ∞ (s2C z η₁)) (g₂ : ∀ z : S2, ContDiff ℝ ∞ (s2C z η₂))
      (n₁ : S2EtaSmall jStd (A := A) η₁) (n₂ : S2EtaSmall jStd (A := A) η₂),
      ‖s2MIso hA δ h0 hmono g₁ n₁ 0 v - s2MIso hA δ h0 hmono g₂ n₂ 0 v‖ ≤ ε * ‖v‖ := by
    rintro _ _ rfl rfl g₁ g₂ n₁ n₂
    set w := (s2TSc hA δ h0 hmono) 0 v with hw
    have h2 := p1ok_mulSec_sub (A := A) δ h0 hmono (isSmoothMat_s2KM g₁ n₁)
      (isSmoothMat_s2KM g₂ n₂) hε'0.le (fun i k l ha haK => hs i k l ha haK) w.1
    have h3 : s2MIso hA δ h0 hmono g₁ n₁ 0 v - s2MIso hA δ h0 hmono g₂ n₂ 0 v =
        (s2SSc hA δ h0 hmono) 0 (mulSc (s2AtlasC A) δ h0 hmono (isSmoothMat_s2KM g₁ n₁)
          (isSmoothMat_s2KMi g₁ n₁) (s2KMi_s2KM n₁) (s2KM_s2KMi n₁) 0 w -
          mulSc (s2AtlasC A) δ h0 hmono (isSmoothMat_s2KM g₂ n₂)
          (isSmoothMat_s2KMi g₂ n₂) (s2KMi_s2KM n₂) (s2KM_s2KMi n₂) 0 w) := by
      rw [map_sub]; rfl
    rw [h3]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h4 : ‖w‖ ≤ b * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    have h5 : ‖mulSc (s2AtlasC A) δ h0 hmono (isSmoothMat_s2KM g₁ n₁)
          (isSmoothMat_s2KMi g₁ n₁) (s2KMi_s2KM n₁) (s2KM_s2KMi n₁) 0 w -
          mulSc (s2AtlasC A) δ h0 hmono (isSmoothMat_s2KM g₂ n₂)
          (isSmoothMat_s2KMi g₂ n₂) (s2KMi_s2KM n₂) (s2KM_s2KMi n₂) 0 w‖ ≤ c * ε' * ‖w‖ := h2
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

/-- **Continuity along segments**: for smooth `x₁, x₂` in the ball, `s ↦ C_{x₁ + β(s)(x₂ - x₁)}` is
continuous in the operator norm. -/
theorem p1olC_seg_cont {x₁ x₂ : (s2SecSc hA δ h0 hmono) 0}
    (h₁ : x₁ ∈ (s2SecSc hA δ h0 hmono).smooth) (h₂ : x₂ ∈ (s2SecSc hA δ h0 hmono).smooth)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    {X : ℝ → (s2SecSc hA δ h0 hmono) 0} (hX : ∀ s, X s = x₁ + β s • (x₂ - x₁))
    (hXs : ∀ s, X s ∈ (s2SecSc hA δ h0 hmono).smooth) (hXn : ∀ s, ‖(X s).1‖ < s2EtaRad jStd A)
    (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∀ v, ‖p1okC hA δ h0 hmono (hXs s) (hXn s) 0 v -
      p1okC hA δ h0 hmono (hXs s₀) (hXn s₀) 0 v‖ ≤ ε * ‖v‖ := by
  refine p1olC_norm_cont hA δ h0 hmono (σ := fun s => p1okEt hA δ h0 hmono x₁ h₁ +
    β s • (p1okEt hA δ h0 hmono x₂ h₂ - p1okEt hA δ h0 hmono x₁ h₁)) (fun z => ?_) hXs hXn
    (fun s => ?_) s₀ hε
  · have e : (fun w : ℝ × E2 => s2C z (p1okEt hA δ h0 hmono x₁ h₁ +
        β w.1 • (p1okEt hA δ h0 hmono x₂ h₂ - p1okEt hA δ h0 hmono x₁ h₁)) w.2) =
        fun w : ℝ × E2 => s2C z (p1okEt hA δ h0 hmono x₁ h₁) w.2 +
          β w.1 • (s2C z (p1okEt hA δ h0 hmono x₂ h₂) w.2 -
            s2C z (p1okEt hA δ h0 hmono x₁ h₁) w.2) := funext fun w => by
      set T := tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm w.2) z
        ((extChartAt 𝓘(ℝ, E2) z).symm w.2)
      change T (_ + β w.1 • (_ - _)) = T _ + β w.1 • (T _ - T _)
      rw [map_add, map_smul, map_sub]
    rw [e]
    have k₁ := (p1okEt_smooth hA δ h0 hmono h₁ z).comp (contDiff_snd (E := ℝ) (F := E2))
    have k₂ := (p1okEt_smooth hA δ h0 hmono h₂ z).comp (contDiff_snd (E := ℝ) (F := E2))
    exact k₁.add ((hβ.comp contDiff_fst).smul (k₂.sub k₁))
  · rw [p1okEt_eq, p1okEt_eq, p1okEt_eq]
    funext y
    have h := congrArg (p1H0Ev hA δ h0 hmono y) (hX s)
    rw [map_add, map_smul, map_sub] at h
    exact h

end CNorm

end GWMemoir
