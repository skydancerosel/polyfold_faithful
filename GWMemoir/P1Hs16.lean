import GWMemoir.P1Hs9
import GWMemoir.P1Hs11
import GWMemoir.P1Hs13
import GWMemoir.P1Hs15
import GWMemoir.P1BunSm

/-!
# The section `∂̄` over the smooth charts is sc-Fredholm of index `6`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101) and
Propositions 4.7, 4.23, 4.25, for the strong bundle `p1hsB K hR d` over the chart `Ψ_u`
(`GWMemoir.P1Hs9`) at an arbitrary smooth centre `u` of the class `[ℙ¹]` and an arbitrary radius.

* **`p1hs_prop_4_7`**, `p1hsSec_prop_4_7`: sc-smooth and regularizing on the whole ball;
* `p1hs_exists_localIso`, `p1hs_chartProps_transfer`, `p1hs_filler_transfer`: a comparison of
  strong bundles which carries one section to the other carries the chart data at a point;
* `p1hsU_smooth`: `ex(u, η)` is smooth for a smooth point `η`;
* **`p1hsSec_chartProps`**, **`p1hsSec_fillerIndex`**: the chart data and the index `6` at every
  smooth point: near `η₀` the chart at `u` is compared with the chart centred at `ex(u, η₀)`;
* **`p1hsSec_isScFredholm`**.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.StrongBundle Polyfold.CylinderSobolev

noncomputable section

universe u w

namespace GWMemoir

/-! ## 1. Proposition 4.7 -/

section Reg

variable (K : P1hsCen) {R : ℝ} (hR : 0 < R)

/-- **Memoir Proposition 4.7, p. 102, on the ball of any radius.** -/
theorem p1hs_prop_4_7 :
    Prop_4_7 (E := K.C.W) (F := p1olbFb K.C) (ball 0 R) (p1hsK K hR) := by
  refine ⟨(p1hsK_smooth K hR).of_subset (relOpen_of_isOpen isOpen_ball).isScDomain (subset_univ _),
    fun m x hx hfx => ?_⟩
  refine S2DegLin.p1hsReg_regularizing K.C.hu K.C.hA (p1hsBd_pos K hR) (p1hs_eps K.hem _)
    (p1hsGd K) K.C.δ K.C.h0 K.C.hmono m x ?_ hfx
  have h1 : ‖K.C.W.toBase m x‖ < R := mem_ball_zero_iff.1 hx
  have h0 := S2DegLin.s2SupK_nonneg K.C.hu K.C.A K.C.hA
  have h2 := norm_nonneg (K.C.W.toBase m x)
  change _ * ‖K.C.W.toBase m x‖ ≤ _
  unfold p1hsBd
  nlinarith

/-- **The section `∂̄` over `Ψ_u` is sc-smooth and regularizing.** -/
theorem p1hsSec_prop_4_7 : Prop_4_7_section (p1olbBun K.C hR) (p1hsSec K hR) := by
  have h := cp_prop_4_7_section_filled (Ψ := p1ollUni (p1ggcPoly K.C.W hR)) (E := K.C.W)
    (F := p1olbFb K.C) (fun x : p1ggcO K.C.W R => p1hsK K hR x.down.1) fun z =>
      ⟨p1olbPs K.C hR 0 R, p1olbPs_isChart K.C hR 0 R, rfl, ?_, p1hsK K hR, ?_, ?_, fun v hv => ?_⟩
  · exact h
  · exact (p1olbPs_O K.C hR (x₀ := 0) (ρ := R) Subset.rfl).symm ▸ isOpen_ball
  · exact (p1olbPs_O K.C hR (x₀ := 0) (ρ := R) Subset.rfl).symm ▸ p1hs_prop_4_7 K hR
  · exact z.down.2
  · rw [p1olbPs_O K.C hR (x₀ := 0) (ρ := R) Subset.rfl] at hv
    exact congrArg (p1hsK K hR) (p1olbPs_symm K.C hR Subset.rfl hv)

/-- The section is sc-smooth. -/
theorem p1hsSec_smooth : (p1olbBun K.C hR).IsScSmoothSection (p1hsSec K hR) :=
  (p1hsSec_prop_4_7 K hR).1

end Reg

/-! ## 2. Transfer along a comparison -/

section Transfer

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type w} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type w} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {B : StrongBundle PX P} {B' : StrongBundle PX' P'}

/-- A local strong bundle isomorphism, linear on the fibres, with its inverses chosen. -/
theorem p1hs_exists_localIso {τ : X → X'} {Θ : Y → Y'} {V : Set X} {V' : Set X'}
    (hl : MBLocIso B B' τ Θ V V')
    (ht : ∀ x ∈ V, ∃ t : P ⁻¹' {x} →ₗ[ℝ] P' ⁻¹' {τ x}, ∀ k, (t k : Y') = Θ k) :
    ∃ L : LocalIso B B' V V', L.ϕ = τ ∧ L.Φ = Θ := by
  obtain ⟨g, hg⟩ := hl.base
  obtain ⟨Ψ, hΨ⟩ := hl.zero
  obtain ⟨Φ₁, Ψ₁, h1, hd⟩ := hl.one
  refine ⟨{
    ϕ := τ
    g := g
    Φ := Θ
    Ψ := Ψ
    Φ₁ := Φ₁
    Ψ₁ := Ψ₁
    base := hg
    zero := hΨ
    one := hd
    covers := hl.covers
    oneVal_Φ₁ := h1
    fiber_linear := fun x x' hx hx' => ?_ }, rfl, rfl⟩
  subst hx'
  obtain ⟨t, ht⟩ := ht x hx
  exact ⟨fun a b => Subtype.ext (by
      change Θ (a + b : P ⁻¹' {x}) = _
      rw [← ht, map_add]
      exact congrArg Subtype.val (congrArg₂ (· + ·) (Subtype.ext (ht a)) (Subtype.ext (ht b)))),
    fun c a => Subtype.ext (by
      change Θ (c • a : P ⁻¹' {x}) = _
      rw [← ht, map_smul]
      exact congrArg Subtype.val (congrArg (c • ·) (Subtype.ext (ht a))))⟩

variable {V : Set X} {V' : Set X'} (L : LocalIso B B' V V') {f : X → Y} {f' : X' → Y'}
  (hf : IsSection P f) (hf' : IsSection P' f') (hc : ∀ x ∈ V, L.Φ (f x) = f' (L.ϕ x))

include hf hc in
lemma p1hs_pull_eq : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) V := fun x hx => by
  change f x = L.Ψ (f' (L.ϕ x))
  rw [← hc x hx, L.zero.left_inv _ (show P (f x) ∈ V by rw [hf]; exact hx)]

variable {c' : StrongBundleChart PX' P'} (hc' : B'.IsChart c') (hsub : c'.φ.source ⊆ V') {x₀ : X}
  (hx : x₀ ∈ V) (hxs : L.ϕ x₀ ∈ c'.φ.source) (hx0 : c'.φ (L.ϕ x₀) = 0)
  (h0 : (0 : c'.φ.model.E 0) ∈ c'.U) (hUo : IsOpen c'.U) (hUO : c'.U ⊆ c'.φ.model.O)
  (hRe : ∀ p, c'.R p = p) (hC : c'.φ.model.C = univ) {g : c'.φ.model.E 0 → c'.F 0}
  (hprinc : ∀ v ∈ c'.U, c'.principal f' v = g v)

include hf hf' hc hc' hsub hx hxs hx0 h0 hUo hUO hRe hC hprinc in
/-- **Transfer of the chart data** of a filled chart along a local strong bundle isomorphism which
carries `f` to `f'`. -/
theorem p1hs_chartProps_transfer (h47 : Prop_4_7 c'.U g) (h423 : Prop_4_23 c'.U g ⊥ ⊤ h47.1)
    (h425 : Prop_4_25 c'.U g ⊥ ⊤) : ChartProps (B := B) f x₀ :=
  chartProps_of_filled (c := L.transportChart c' hsub) (L.isChart_transportChart c' hsub hc')
    ⟨hx, hxs⟩ hx0 h0 hUo hRe hC h47 h423 h425 fun v hv =>
      (L.principal_transportChart c' hsub (p1hs_pull_eq L hf hc) hf' (hUO hv)).trans (hprinc v hv)

include hf hf' hc hc' hsub hx hxs hx0 h0 hUO hRe hprinc in
/-- **Transfer of the filling index.** -/
theorem p1hs_filler_transfer (hgs : IsScSmooth c'.U g) {i : ℤ}
    (hF : IsScFredholm (derivOpAt hgs (filled_zero_lvl h0) (filled_zero_smooth _)))
    (hi : scIndex (derivOpAt hgs (filled_zero_lvl h0) (filled_zero_smooth _)) = i) :
    Index46FFillerIndex B f x₀ i :=
  fillerIndex_of_filled (c := L.transportChart c' hsub) (L.isChart_transportChart c' hsub hc')
    ⟨hx, hxs⟩ hx0 h0 hRe hgs hF hi fun v hv =>
      (L.principal_transportChart c' hsub (p1hs_pull_eq L hf hc) hf' (hUO hv)).trans (hprinc v hv)

end Transfer

/-! ## 3. The map `ex(u, η)` at a smooth point -/

/-- **`ex(u, η)` is smooth for a smooth point `η`.** -/
theorem p1hsU_smooth (C : P1ggCentre) {x : C.W 0} (hx : x ∈ C.W.smooth) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1hsU C x) := fun y₀ => by
  have he : ∀ y : S2, p1hsU C x y = ncM_localAddition.ex ⟨C.u y, p1olbEt C hx y⟩ :=
    p1hsU_eq C (p1olbEt_cont C hx) (p1olbEt_isRep C hx)
  set ψ := extChartAt 𝓘(ℝ, E2) y₀
  have hdom : ψ y₀ ∈ S2DegLin.s2UDom C.u y₀ := by
    change C.u (ψ.symm (ψ y₀)) ∈ (extChartAt 𝓘(ℝ, E2) (C.u y₀)).source
    have h5 : ψ.symm (ψ y₀) = y₀ := ψ.left_inv (mem_extChartAt_source y₀)
    exact (congrArg (fun a : S2 => C.u a ∈ (extChartAt 𝓘(ℝ, E2) (C.u y₀)).source) h5).mpr
      (mem_extChartAt_source _)
  have hn := (S2DegLin.isOpen_s2UDom C.hu.continuous y₀).mem_nhds hdom
  have h1 : ContDiffAt ℝ ∞ (fun v : E2 => (S2DegLin.s2U C.u y₀ v,
      S2DegLin.s2C C.u y₀ (p1olbEt C hx) v)) (ψ y₀) :=
    ((S2DegLin.contDiffOn_s2U C.hu y₀).contDiffAt hn).prodMk
      ((p1olbEt_smooth C hx y₀).contDiffAt hn)
  have h2 := ContMDiffAt.comp (g := s2Ex (C.u y₀)) (ψ y₀) (contMDiff_s2Ex (C.u y₀) _)
    h1.contMDiffAt
  have h3 := ContMDiffAt.comp y₀ h2 (contMDiffAt_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞))
  refine h3.congr_of_eventuallyEq ?_
  have hc : ∀ᶠ y in 𝓝 y₀, ψ y ∈ S2DegLin.s2UDom C.u y₀ :=
    (continuousAt_extChartAt (I := 𝓘(ℝ, E2)) y₀).eventually hn
  filter_upwards [hc, extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₀] with y hy hys
  refine (he y).trans ?_
  have h4 := S2DegLin.s2Ex_s2C (p1olbEt C hx) hy
  have h5 : ψ.symm (ψ y) = y := ψ.left_inv hys
  exact ((congrArg (fun a : S2 => ncM_localAddition.ex ⟨C.u a, p1olbEt C hx a⟩) h5).symm.trans
    h4.symm)

/-! ## 4. The chart data at the smooth points -/

section Main

/-- The principal part `η ↦ Γ(ex(u, η), u)⁻¹ ∂̄ ex(u, η)` near `0`. -/
def p1hsCf (K : P1hsCen) : K.C.W 0 → (p1olbFb K.C) 0 :=
  S2DegLin.s2F jStd K.C.hu K.C.hA (p1hsGd K) K.C.δ K.C.h0 K.C.hmono

/-- A radius on which Propositions 4.7 and 4.23 hold for `p1hsCf`. -/
def p1hsCr (K : P1hsCen) : ℝ := min (p1olbRad K.C) (S2DegLin.s2RegRad K.C.hu K.C.hA)

lemma p1hsCr_pos (K : P1hsCen) : 0 < p1hsCr K :=
  lt_min (p1olbRad_pos K.C) (S2DegLin.s2RegRad_pos K.C.hu K.C.hA)

lemma p1hsCf_smooth (K : P1hsCen) (ρ : ℝ) : IsScSmooth (E := K.C.W) (F := p1olbFb K.C)
    (ball 0 ρ) (p1hsCf K) := p1hs_smooth_on K.C (p1hsGd K) isOpen_ball

/-- **Proposition 4.7 at the centre**, on small balls. -/
theorem p1hsCf_47 (K : P1hsCen) {ρ : ℝ} (h : ρ ≤ p1hsCr K) :
    Prop_4_7 (E := K.C.W) (F := p1olbFb K.C) (ball 0 ρ) (p1hsCf K) :=
  ⟨p1hsCf_smooth K ρ, fun m x hx hfx =>
    S2DegLin.s2Reg_regularizing K.C.hu K.C.hA (p1hsGd K) K.C.δ K.C.h0 K.C.hmono m x
      ((mem_ball_zero_iff.1 hx).trans_le (h.trans (min_le_right _ _))) hfx⟩

/-- **Proposition 4.23 at the centre.** -/
theorem p1hsCf_423 (K : P1hsCen) (hδ : 0 < K.C.δ 0) {ρ : ℝ} (h : ρ ≤ p1hsCr K) :
    Prop_4_23 (E := K.C.W) (F := p1olbFb K.C) (ball 0 ρ) (p1hsCf K) ⊥ ⊤ (p1hsCf_smooth K ρ) :=
  p1hs_prop_4_23 K.C (p1hsGd K) K.cls hδ isOpen_ball
    (ball_subset_ball (h.trans (min_le_left _ _)))

/-- **Proposition 4.25 at the centre.** -/
theorem p1hsCf_425 (K : P1hsCen) (ρ : ℝ) :
    Prop_4_25 (E := K.C.W) (F := p1olbFb K.C) (ball 0 ρ) (p1hsCf K) ⊥ ⊤ :=
  ncLoc_prop_4_25 (S2DegLin.mapsTo_level_s2F jStd K.C.hu K.C.hA (p1hsGd K) K.C.δ K.C.h0 K.C.hmono)
    (S2DegLin.contDiff_levelMap_s2F jStd K.C.hu K.C.hA (p1hsGd K) K.C.δ K.C.h0 K.C.hmono)
    isOpen_ball (S2DegLin.prop_4_25_s2F jStd K.C.hu K.C.hA (p1hsGd K) K.C.δ K.C.h0 K.C.hmono)

/-- **The index at the centre.** -/
theorem p1hsCf_index (K : P1hsCen) (hδ : 0 < K.C.δ 0) {ρ : ℝ} (h : ρ ≤ p1hsCr K) {x : K.C.W 1}
    (hx : x ∈ K.C.W.lvlSet (ball 0 ρ) 1) (hs : x ∈ K.C.W.smoothLvl 1) :
    IsScFredholm (derivOpAt (p1hsCf_smooth K ρ) hx hs) ∧
      scIndex (derivOpAt (p1hsCf_smooth K ρ) hx hs) = 6 :=
  p1hs_derivOpAt K.C (p1hsGd K) K.cls hδ isOpen_ball
    (ball_subset_ball (h.trans (min_le_left _ _))) hx hs

/-- The four statements on a set equal to the ball. -/
theorem p1hsCf_all (K : P1hsCen) (hδ : 0 < K.C.δ 0) {ρ : ℝ} (h : ρ ≤ p1hsCr K)
    {U : Set (K.C.W 0)} (hU : U = ball 0 ρ) :
    ∃ h47 : Prop_4_7 (E := K.C.W) (F := p1olbFb K.C) U (p1hsCf K),
      Prop_4_23 (E := K.C.W) (F := p1olbFb K.C) U (p1hsCf K) ⊥ ⊤ h47.1 ∧
      Prop_4_25 (E := K.C.W) (F := p1olbFb K.C) U (p1hsCf K) ⊥ ⊤ ∧
      ∀ (x : K.C.W 1) (hx : x ∈ K.C.W.lvlSet U 1) (hs : x ∈ K.C.W.smoothLvl 1),
        IsScFredholm (derivOpAt h47.1 hx hs) ∧ scIndex (derivOpAt h47.1 hx hs) = 6 := by
  subst hU
  exact ⟨p1hsCf_47 K h, p1hsCf_423 K hδ h, p1hsCf_425 K ρ, fun x hx hs => p1hsCf_index K hδ h hx hs⟩

/-- A small ball at `0` lies in a neighbourhood of `0`. -/
lemma p1hs_exists_ball {W : ScBanach} {R : ℝ} (hR : 0 < R) {V : Set (p1ggcO W R)} (hV : IsOpen V)
    (h : (ULift.up ⟨0, mem_ball_self hR⟩ : p1ggcO W R) ∈ V) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ρ ≤ r ∧ ∀ x : p1ggcO W R, x.down.1 ∈ ball (0 : W 0) ρ → x ∈ V := by
  have h1 : IsOpen (ULift.up ⁻¹' V : Set (ball (0 : W 0) R)) := hV.preimage continuous_uliftUp
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 h1
  have h2 : (0 : W 0) ∈ O := by
    have : (⟨0, mem_ball_self hR⟩ : ball (0 : W 0) R) ∈ Subtype.val ⁻¹' O := hOV ▸ h
    exact this
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO 0 h2
  refine ⟨min ε r, lt_min hε hr, min_le_right _ _, fun x hx => ?_⟩
  have h3 : x.down ∈ (Subtype.val ⁻¹' O : Set (ball (0 : W 0) R)) :=
    hb (ball_subset_ball (min_le_left _ _) hx)
  rw [hOV] at h3
  exact h3

variable (K : P1hsCen) {R : ℝ} (hR : 0 < R)

/-- Both statements at a smooth point. -/
theorem p1hsSec_props (hδ : 0 < K.C.δ 0) {x₀ : p1ggcO K.C.W R}
    (hx₀ : x₀ ∈ (p1ggcPoly K.C.W hR).smoothSet) :
    ChartProps (B := p1olbBun K.C hR) (p1hsSec K hR) x₀ ∧
      Index46FFillerIndex (p1olbBun K.C hR) (p1hsSec K hR) x₀ 6 := by
  have hsx : x₀.down.1 ∈ K.C.W.smooth := p1olbBc_smooth K.C hR hx₀
  have hw := p1hsU_smooth K.C hsx
  have hcl : P1soClass sphere3 (p1hsU K.C x₀.down.1) :=
    (p1hsU_class K.C _).2 K.cls
  let K' : P1hsCen := p1hsAt hw hcl K.C.δ K.C.h0 K.C.hmono
  have hr' : 0 < p1olbRad K'.C := p1olbRad_pos K'.C
  let q' : p1ggcO K'.C.W (p1olbRad K'.C) := ULift.up ⟨0, mem_ball_self hr'⟩
  have hi : Nonempty ((p1hsMap K R 0 x₀).Iso (p1hsMap K' (p1olbRad K'.C) 0 q')) :=
    p1hsStable_iso_iff.2 (p1hsU_zero K'.C).symm
  obtain ⟨V, V', τ, Θ, hq, hqq, hl, hio, ht, hrep⟩ := p1hsB_loc K K' hR hr' 0 x₀ q' hi
  have hcomp := p1hsSec_compat (p1hsB_good (K := K') (hR := hr') (d := 0)) (p1hsSec_isSection K hR)
    (p1hsSec_isSection K' hr') (p1hsSec_rep K hR 0) (p1hsSec_rep K' hr' 0) hl hio hrep
  obtain ⟨L, hLϕ, hLΦ⟩ := p1hs_exists_localIso hl fun x hx =>
    (ht x hx).imp' ContinuousLinearMap.toLinearMap fun t h => h
  have hVq : q' ∈ V' := hqq ▸ hl.mapsTo hq
  obtain ⟨ρ, hρ, hρ1, hρV⟩ := p1hs_exists_ball hr' hl.isOpen' hVq (p1hsCr_pos K')
  have hb : ball (0 : K'.C.W 0) ρ ⊆ ball 0 (p1olbRad K'.C) :=
    ball_subset_ball (hρ1.trans (min_le_left _ _))
  have hU := p1olbBc_U K'.C hr' hb
  have hO := p1olbPs_O K'.C hr' hb
  have hc : ∀ x ∈ V, L.Φ (p1hsSec K hR x) = p1hsSec K' hr' (L.ϕ x) := by
    rw [hLϕ, hLΦ]; exact hcomp
  have hpr : ∀ v ∈ (p1olbBc K'.C hr' hb).U,
      (p1olbBc K'.C hr' hb).principal (p1hsSec K' hr') v = p1hsCf K' v := fun v hv => by
    rw [funext (p1hsSec_eq K' hr' (p1hsGd K') le_rfl)]
    exact congrArg (p1hsCf K') (p1olbPs_symm K'.C hr' hb (hU ▸ hv))
  have hz : (0 : K'.C.W 0) ∈ (p1olbBc K'.C hr' hb).U := hU.symm ▸ mem_ball_self hρ
  have hUo : IsOpen (p1olbBc K'.C hr' hb).U := hU.symm ▸ isOpen_ball
  have hsub : (p1olbBc K'.C hr' hb).φ.source ⊆ V' := fun x hx => hρV x hx
  have hxs : L.ϕ x₀ ∈ (p1olbBc K'.C hr' hb).φ.source := by
    rw [hLϕ, hqq]; exact mem_ball_self (x := (0 : K'.C.W 0)) hρ
  have hx0 : (p1olbBc K'.C hr' hb).φ (L.ϕ x₀) = 0 := by
    rw [hLϕ, hqq]; rfl
  have hUO : (p1olbBc K'.C hr' hb).U ⊆ (p1olbBc K'.C hr' hb).φ.model.O := subset_rfl
  have hch := p1olbBc_isChart K'.C hr' hb
  obtain ⟨h47, h423, h425, hind⟩ := p1hsCf_all K' hδ hρ1 hU
  have hsec := p1hsSec_isSection K hR
  have hsec' := p1hsSec_isSection K' hr'
  refine ⟨p1hs_chartProps_transfer L hsec hsec' hc hch hsub hq hxs hx0 hz hUo hUO
      (fun _ => rfl) rfl hpr h47 h423 h425,
    p1hs_filler_transfer L hsec hsec' hc hch hsub hq hxs hx0 hz hUO (fun _ => rfl) hpr h47.1
      (hind _ _ _).1 (hind _ _ _).2⟩

/-- **The chart data of Propositions 4.7, 4.23, 4.25 at every smooth point of `Ψ_u`.** -/
theorem p1hsSec_chartProps (hδ : 0 < K.C.δ 0) {x₀ : p1ggcO K.C.W R}
    (hx₀ : x₀ ∈ (p1ggcPoly K.C.W hR).smoothSet) :
    ChartProps (B := p1olbBun K.C hR) (p1hsSec K hR) x₀ := (p1hsSec_props K hR hδ hx₀).1

/-- **The filling index is `6` at every smooth point of `Ψ_u`.** -/
theorem p1hsSec_fillerIndex (hδ : 0 < K.C.δ 0) {x₀ : p1ggcO K.C.W R}
    (hx₀ : x₀ ∈ (p1ggcPoly K.C.W hR).smoothSet) :
    Index46FFillerIndex (p1olbBun K.C hR) (p1hsSec K hR) x₀ 6 := (p1hsSec_props K hR hδ hx₀).2

/-- **Theorem 4.6 of the memoir on the smooth charts**: the section `∂̄` of the strong bundle over
`Ψ_u` is an sc-Fredholm section, for every smooth centre `u` of the class `[ℙ¹]` and every radius,
with tame germs. -/
theorem p1hsSec_isScFredholm (hδ : 0 < K.C.δ 0) :
    (p1olbBun K.C hR).IsScFredholmSection (p1hsSec K hR) ∧
      (p1olbBun K.C hR).IsScFredholmSectionTame (p1hsSec K hR) :=
  isScFredholmSection_of_chartProps (p1hsSec_prop_4_7 K hR) fun _ h =>
    p1hsSec_chartProps K hR hδ h

/-- **Witness**: the centre `u = id` with the weights `nodeWeights`. -/
theorem p1hsStd_isScFredholm :
    (p1olbBun (p1hsStd nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1).C
      hR).IsScFredholmSection (p1hsSec _ hR) :=
  (p1hsSec_isScFredholm _ hR nodeWeights_spec.1).1

end Main

end GWMemoir
