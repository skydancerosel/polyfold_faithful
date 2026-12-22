import GWMemoir.P1Ori30

/-!
# The complex orientation on the smooth chart is continuous

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Proposition 4.23 (1) (p. 118), for the smooth chart of `Z_{0,3}(ℙ¹, [ℙ¹])`; 2021 book,
Definition 6.6.16 (orientations of a section).

At every smooth point `x = (p, ξ)` of `O_sm` the operator `D_ξ = D f_id(0) ∘ C_ξ ∘ P` belongs to
`Lin(f, x)`, is onto, has kernel `(T S²)³ × 0`, and is complex linear for `J_T = j ⊕ C_ξ⁻¹ j C_ξ`.
So the complex orientation of `DET(f, x)`, at `D_ξ`, is the ray of the same frame
`(ι₁w, ι₁jw, …)` for all `ξ`.

* **`p1okCx_rd`**: the complex orientation `p1okCx` at `x` is the ray of the frame `p1okFr` at
  `D_ξ`; `p1okCx_iff`: this property characterizes it;
* `p1ok_bij_ball`: operators near `D f_id(0) ∘ C_ξ` compose with `P` to operators which are onto
  with the kernel `(T S²)³ × 0`;
* `p1okPa_section`: the sc⁺-section which carries this to the points `(p, g(a) ξ)`;
* **`p1okRs_near`**: along `s ↦ (p, β(s) ξ)` a continuous orientation of the section of `O_sm` is
  the complex one at `s` iff it is at `s₀`, for `s` near `s₀`;
* **`p1ok_section_cx`**: an orientation of the section of `O_sm` with the value `p1OrMz p` at the
  points `(p, 0)` is the complex orientation at every smooth point; `p1ok_section_cx_exists`: there
  is one.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology TensorProduct
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

/-! ## 1. The complex orientation read as a frame -/

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

set_option quotPrecheck false in
local notation "OT" => (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection

variable {x : p1SmO hA δ h0 hmono r} (q : p1Conf3)
  (hq : x ∈ (p1SmChart hA δ h0 hmono hr q).source)
  (hs : x ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet) (e : ℝ) (he : e * e = 1)

local notation "PT" => p1okPt hA δ h0 hmono hr hrR d q hq hs
local notation "DT" => p1okDp hA G δ h0 hmono hr hrR d hrS q hq hs

/-- `(T S²)³ × 0` in the tangent space of the chart point. -/
def p1okN : Submodule ℝ ((PT).c.φ.model.E 0) := p1KerS hA G δ h0 hmono

/-- An operator `B ∘ P` with `B` injective on `H₀` and `B(H₀)` everything is onto with kernel
`(T S²)³ × 0`. -/
theorem p1ok_on_of_bij {T : ↥(PT).T →L[ℝ] ↥(PT).K}
    {B : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0}
    (hB : ∀ v, (T v).1 = B (p1SmP hA δ h0 hmono 0 v.1))
    (hb : Bijective fun w : (p1H0 hA δ h0 hmono) 0 => B w.1) :
    P1okOn (PT) (p1okN hA G δ h0 hmono hr hrR d q hq hs) T := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hb.2 k.1
    exact ⟨⟨((0 : E2 × E2 × E2), w), p1okPt_T hA δ h0 hmono hr hrR d q hq hs _⟩,
      Subtype.ext ((hB _).trans hw)⟩
  · ext v
    refine Iff.trans ?_ (p1_mem_kerS_iff hA G δ h0 hmono v).symm
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : B (p1SmP hA δ h0 hmono 0 u.1) = 0 := (hB u).symm.trans (congrArg Subtype.val hu)
      exact hb.1 (h1.trans (map_zero B).symm)
    · intro hv
      refine ⟨⟨v, p1okPt_T hA δ h0 hmono hr hrR d q hq hs v⟩, Subtype.ext ((hB _).trans ?_), rfl⟩
      exact (congrArg (fun w : (p1H0 hA δ h0 hmono) 0 => B w.1) hv).trans (map_zero B)

theorem p1ok_bij_of {B : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0}
    (h1 : ∀ w : (p1H0 hA δ h0 hmono) 0, B w.1 = 0 → w = 0)
    (h2 : ∀ k, ∃ w : (p1H0 hA δ h0 hmono) 0, B w.1 = k) :
    Bijective fun w : (p1H0 hA δ h0 hmono) 0 => B w.1 :=
  ⟨fun w w' h => sub_eq_zero.1 (h1 (w - w') ((map_sub B w.1 w'.1).trans (sub_eq_zero.2 h))), h2⟩

/-- **`D f_id(0) ∘ C_ξ`** on the section space. -/
def p1okBs (y : p1SmO hA δ h0 hmono r)
    (hy : y ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet) :
    (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0 :=
  (s2DF jStd hA G δ h0 hmono).comp (p1okC hA δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d hy)
    (p1okX0_eta hA δ h0 hmono hrS (x := y)) 0 : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] _)

include hδ in
theorem p1okDp_bij : Bijective fun w : (p1H0 hA δ h0 hmono) 0 =>
    p1okBs hA G δ h0 hmono hr hrR d hrS x hs w.1 :=
  p1ok_bij_of hA δ h0 hmono (fun w h => (p1okDD_eq_zero_iff hA G δ h0 hmono
      (p1okX0_smooth hA δ h0 hmono hr hrR d hs) (p1okX0_eta hA δ h0 hmono hrS (x := x))
        ((0 : E2 × E2 × E2), w)).1 h) fun k => by
    obtain ⟨v, hv⟩ := p1okDD_onto hA G δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d hs)
        (p1okX0_eta hA δ h0 hmono hrS (x := x)) hδ k
    exact ⟨v.2, hv⟩

include hδ in
/-- `D_ξ` is onto with kernel `(T S²)³ × 0`. -/
theorem p1okDp_on : P1okOn (PT) (p1okN hA G δ h0 hmono hr hrR d q hq hs) (DT) :=
  p1ok_on_of_bij hA G δ h0 hmono hr hrR d q hq hs (fun _ => rfl)
    (p1okDp_bij hA G δ h0 hmono hr hrR d hδ hrS hs)

/-- The vectors `(ι_i w, 0)` of `ker D_ξ`. -/
def p1okKv (i : Fin 3) : LinearMap.ker (DT : ↥(PT).T →ₗ[ℝ] ↥(PT).K) :=
  ⟨⟨p1okV hA δ h0 hmono (Pi.single i p1okW), p1okPt_T hA δ h0 hmono hr hrR d q hq hs _⟩,
    Subtype.ext ((p1okDD_eq_zero_iff hA G δ h0 hmono _ _ _).2 rfl)⟩

/-- The complex structure of `ker D_ξ` for `e J_T`. -/
def p1okKw : Module.End ℝ (LinearMap.ker (DT : ↥(PT).T →ₗ[ℝ] ↥(PT).K)) := p1orcKerJ
  (JE := (p1okTe hA δ h0 hmono hr hrR d hrS q hq hs e : ↥(PT).T →ₗ[ℝ] ↥(PT).T))
  (JF := (p1okKe hA δ h0 hmono hr hrR d q hq hs e : ↥(PT).K →ₗ[ℝ] ↥(PT).K))
  (DT : ↥(PT).T →ₗ[ℝ] ↥(PT).K) (p1okDp_Je hA G δ h0 hmono hr hrR d hrS q hq hs e)

theorem p1okKw_coe (v) : ((p1okKw hA G δ h0 hmono hr hrR d hrS q hq hs e v).1.1 :
      (p1SmX hA δ h0 hmono) 0) =
    e • p1okJT hA δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d hs)
      (p1okX0_eta hA δ h0 hmono hrS) q v.1.1 := rfl

theorem p1okJT_Vx (i : Fin 3) (w : E2) :
    e • p1okJT hA δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d hs)
      (p1okX0_eta hA δ h0 hmono hrS) q (p1okV hA δ h0 hmono (Pi.single i w)) =
    p1okV hA δ h0 hmono (Pi.single i (e • p1ordM (p1Pt q i) w)) := by
  refine Prod.ext ?_ ?_
  · refine (congrArg (e • ·) (p1okMT_single q i w)).trans ?_
    rw [← map_smul, ← Pi.single_smul]
    rfl
  · have h : p1okJH hA δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d hs)
        (p1okX0_eta hA δ h0 hmono hrS (x := x)) 0 = 0 := map_zero _
    change e • p1okJH hA δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d hs)
        (p1okX0_eta hA δ h0 hmono hrS (x := x)) 0 = 0
    rw [h, smul_zero]

theorem p1okKv_re (i : Fin 3) (a : Fin 2) :
    ((p1orcRe (p1okKw hA G δ h0 hmono hr hrR d hrS q hq hs e)
      (p1okKv hA G δ h0 hmono hr hrR d hrS q hq hs) (finProdFinEquiv (i, a))).1.1 :
        (p1SmX hA δ h0 hmono) 0) =
      (p1okFr hA G δ h0 hmono e q (finProdFinEquiv (i, a))).1 := by
  refine Eq.trans ?_ (p1okFr_coe hA G δ h0 hmono e q i a).symm
  refine (congrArg (fun v => v.1.1) (p1orcRe_apply (p1okKw hA G δ h0 hmono hr hrR d hrS q hq hs e)
    (p1okKv hA G δ h0 hmono hr hrR d hrS q hq hs) i a)).trans ?_
  revert a
  refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
  exact (p1okKw_coe hA G δ h0 hmono hr hrR d hrS q hq hs e _).trans
    (p1okJT_Vx hA δ h0 hmono hr hrR d hrS q hs e i p1okW)

theorem p1okFr_re (k : Fin (3 * 2)) : (p1okFr hA G δ h0 hmono e q k).1 =
    ((PT).T.subtypeL (p1orcRe (p1okKw hA G δ h0 hmono hr hrR d hrS q hq hs e)
      (p1okKv hA G δ h0 hmono hr hrR d hrS q hq hs) k).1) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 2)).surjective k
  exact (p1okKv_re hA G δ h0 hmono hr hrR d hrS q hq hs e i a).symm

instance p1okN_fd : FiniteDimensional ℝ (p1okN hA G δ h0 hmono hr hrR d q hq hs) :=
  p1o2KerS_fd hA G δ h0 hmono

/-- The frame `p1okFr` in `(T S²)³ × 0`. -/
def p1okFn : Fin 6 → p1okN hA G δ h0 hmono hr hrR d q hq hs := p1okFr hA G δ h0 hmono e q

theorem p1okFn_card : 6 = finrank ℝ (p1okN hA G δ h0 hmono hr hrR d q hq hs) :=
  (p1_finrank_kerS hA G δ h0 hmono).symm

include he in
theorem p1okFn_li : LinearIndependent ℝ (p1okFn hA G δ h0 hmono hr hrR d q hq hs e) :=
  p1okFr_li hA G δ h0 hmono e he q

include he hδ in
theorem p1okKv_basis : P1orcBasis (p1okKw hA G δ h0 hmono hr hrR d hrS q hq hs e)
    (p1okKv hA G δ h0 hmono hr hrR d hrS q hq hs) := by
  have hN := (p1okDp_on hA G δ h0 hmono hr hrR d hδ hrS q hq hs).2
  set E := kerEquivOfMap _ _ Subtype.val_injective hN with hE
  have h : (p1okFn hA G δ h0 hmono hr hrR d q hq hs e : Fin (3 * 2) → _) =
      E ∘ p1orcRe (p1okKw hA G δ h0 hmono hr hrR d hrS q hq hs e)
        (p1okKv hA G δ h0 hmono hr hrR d hrS q hq hs) :=
    funext fun k => Subtype.ext (p1okFr_re hA G δ h0 hmono hr hrR d hrS q hq hs e k)
  have hli := p1okFn_li hA G δ h0 hmono hr hrR d q hq hs e he
  refine ⟨LinearIndependent.of_comp E.toLinearMap (h ▸ hli), ?_⟩
  exact (p1okFn_card hA G δ h0 hmono hr hrR d q hq hs).trans E.finrank_eq.symm

/-- **The orientation `o` is, at `D_ξ`, the ray of the frame `p1okFr` at `q`.** -/
def P1okFrRd (o : (PT).Or (p1OrSec hA G δ h0 hmono hr hrR d) OT)
    (T : ↥(PT).T →L[ℝ] ↥(PT).K) : Prop :=
  P1okRd (PT) OT (p1okFn_card hA G δ h0 hmono hr hrR d q hq hs)
    (p1okFn_li hA G δ h0 hmono hr hrR d q hq hs e he) o T

set_option maxHeartbeats 1000000 in -- the chart point of the smooth chart is unfolded
/-- **The complex orientation of `DET(f, x)`, at `D_ξ`, is the ray of the frame `p1okFr`.** -/
theorem p1okCx_rd : P1okFrRd hA G δ h0 hmono hr hrR d hδ hrS q hq hs e he
    (p1okCx hA G δ h0 hmono hr hrR d hδ hrS q hq hs e he) (DT) := by
  have hon := p1okDp_on hA G δ h0 hmono hr hrR d hδ hrS q hq hs
  have hm := p1okDp_mem hA G δ h0 hmono hr hrR d hδ hrS q hq hs
  refine (p1okRd_iff (PT) OT _ _ _ hm hon.1 hon.2).2 ?_
  have h2 := p1ohOr_apply (PT) OT (p1okTe_sq hA δ h0 hmono hr hrR d hrS q hq hs e he)
    (p1okKe_sq hA δ h0 hmono hr hrR d q hq hs e he)
    ⟨_, hm, p1okDp_Je hA G δ h0 hmono hr hrR d hrS q hq hs e⟩ hm
    (p1okDp_Je hA G δ h0 hmono hr hrR d hrS q hq hs e)
  refine (congrArg _ h2).trans ?_
  exact p1ok_surjRay_det (p1okTe_sq hA δ h0 hmono hr hrR d hrS q hq hs e he)
    (p1okKe_sq hA δ h0 hmono hr hrR d q hq hs e he) ((PT).isFredholm_of_mem_linSet OT _ hm)
    (p1okDp_Je hA G δ h0 hmono hr hrR d hrS q hq hs e) hon.1 (PT).T.subtypeL
    Subtype.val_injective hon.2 (p1okKv_basis hA G δ h0 hmono hr hrR d hδ hrS q hq hs e he)
    (p1okFn_li hA G δ h0 hmono hr hrR d q hq hs e he)
    (p1okFr_re hA G δ h0 hmono hr hrR d hrS q hq hs e) _

/-- **This property characterizes the complex orientation.** -/
theorem p1okCx_iff (o : (PT).Or (p1OrSec hA G δ h0 hmono hr hrR d) OT) :
    P1okFrRd hA G δ h0 hmono hr hrR d hδ hrS q hq hs e he o (DT) ↔
      o = p1okCx hA G δ h0 hmono hr hrR d hδ hrS q hq hs e he := by
  have hon := p1okDp_on hA G δ h0 hmono hr hrR d hδ hrS q hq hs
  have hm := p1okDp_mem hA G δ h0 hmono hr hrR d hδ hrS q hq hs
  have hc := p1okCx_rd hA G δ h0 hmono hr hrR d hδ hrS q hq hs e he
  constructor
  · intro h
    have h1 := (p1okRd_iff (PT) OT _ _ _ hm hon.1 hon.2).1 h
    have h2 := (p1okRd_iff (PT) OT _ _ _ hm hon.1 hon.2).1 hc
    exact ((PT).orEquivRay OT hm).injective ((surjRay _ _ _ _).injective (h1.trans h2.symm))
  · rintro rfl
    exact hc

end Sm

/-! ## 2. The path `(p, g(a) ξ)` -/

section Path

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

set_option quotPrecheck false in
local notation "OT" => (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

variable {x : p1SmO hA δ h0 hmono r} (hs : x ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet)

/-- The path `a ↦ (p, g(a) ξ)`, `x = (p, ξ)`. -/
def p1okPa (x : p1SmO hA δ h0 hmono r) (g : ℝ → ℝ) (hg : ∀ t, g t ∈ Icc (0 : ℝ) 1)
    (a : Fin 1 → ℝ) : p1SmO hA δ h0 hmono r :=
  p1SmScale hA δ h0 hmono ⟨g (a 0), hg _⟩ x

variable {g : ℝ → ℝ} (hg : ∀ t, g t ∈ Icc (0 : ℝ) 1)

include hs in
theorem p1okPa_smooth (a : Fin 1 → ℝ) : p1okPa hA δ h0 hmono x g hg a ∈ (ΨS).P.smoothSet :=
  p1SmScale_mem_smoothSet hA δ h0 hmono hr _ hs

theorem p1okPa_source (a : Fin 1 → ℝ) :
    p1okPa hA δ h0 hmono x g hg a ∈ (p1SmChart hA δ h0 hmono hr x.1).source :=
  (p1SmScale_mem_source_iff hA δ h0 hmono hr _ _ _).2 (mem_p1SmChart_source hA δ h0 hmono hr x)

include hs in
/-- **The path is sc-smooth**, for `g` smooth. -/
theorem p1okPa_isScSmooth (hgs : ContDiff ℝ ∞ g) :
    (rnPolyfold 1).IsScSmoothMap (ΨS).P (p1okPa hA δ h0 hmono x g hg) := by
  set φ := p1SmChart hA δ h0 hmono hr x.1 with hφ
  have hφc := p1SmChart_isChart hA δ h0 hmono hr x.1
  have hx := mem_p1SmChart_source hA δ h0 hmono hr x
  set y₀ := p1SmScale hA δ h0 hmono 0 x with hy₀
  have hy₀s : y₀ ∈ (ΨS).P.smoothSet := p1SmScale_mem_smoothSet hA δ h0 hmono hr _ hs
  have hy₀q : y₀ ∈ φ.source := (p1SmScale_mem_source_iff hA δ h0 hmono hr _ _ _).2 hx
  have e₀ := (MPolyfold.mem_smoothSet_iff hφc hy₀q).1 hy₀s
  have e₁ := (MPolyfold.mem_smoothSet_iff hφc hx).1 hs
  have hd : IsScDomain (rnSc 1) univ := isScDomain_univ _
  have hq : IsScSmooth (E := rnSc 1) (F := ScBanach.const ℝ) univ fun a : Fin 1 → ℝ => g (a 0) :=
    Examples.OrbifoldSquareInf.isScSmooth_rn_of_contDiff (hgs.comp (contDiff_apply ℝ ℝ 0))
  have hform : ∀ a, φ y₀ + g (a 0) • (φ x - φ y₀) = φ (p1okPa hA δ h0 hmono x g hg a) := by
    intro a
    change φ (p1SmScale hA δ h0 hmono 0 x) + g (a 0) • (φ x - φ (p1SmScale hA δ h0 hmono 0 x)) =
      φ (p1SmScale hA δ h0 hmono ⟨g (a 0), hg _⟩ x)
    rw [p1SmChart_scale, p1SmChart_scale]
    refine Prod.ext ?_ ?_
    · change (φ x).1 + g (a 0) • ((φ x).1 - (φ x).1) = (φ x).1
      rw [sub_self, smul_zero, add_zero]
    · change ((0 : unitInterval) : ℝ) • (φ x).2 + g (a 0) • ((φ x).2 -
        ((0 : unitInterval) : ℝ) • (φ x).2) = g (a 0) • (φ x).2
      rw [Set.Icc.coe_zero, zero_smul, zero_add, sub_zero]
  have h1 := isScSmoothMap_rn_chart_symm hφc (IsScSmooth.add hd
    (isScSmooth_const_of_mem_smooth hd e₀) (IsScSmooth.smul hd hq
      (isScSmooth_const_of_mem_smooth hd (φ.model.E.smooth.sub_mem e₁ e₀)))) (fun a => by
        change φ y₀ + g (a 0) • (φ x - φ y₀) ∈ _
        rw [hform]
        exact φ.mapsTo_model _ (p1okPa_source hA δ h0 hmono hr hg a))
  have h2 : (fun a => φ.symm (φ y₀ + g (a 0) • (φ x - φ y₀))) = p1okPa hA δ h0 hmono x g hg :=
    funext fun a => by
      rw [hform]
      exact φ.symm_apply_apply (p1okPa_source hA δ h0 hmono hr hg a)
  exact h2 ▸ h1

/-- **`o` is the complex orientation at `y`** in the form of `P1okFrRd`, in the chart at `q`. -/
def P1okRs (o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d) OT y hy)
    (q : p1Conf3) (y : p1SmO hA δ h0 hmono r) : Prop :=
  ∀ (hq : y ∈ (p1SmChart hA δ h0 hmono hr q).source) (hy : y ∈ (ΨS).P.smoothSet),
    P1okFrRd hA G δ h0 hmono hr hrR d hδ hrS q hq hy 1 (one_mul 1)
      (toChartOr OT hy (p1OrC hA δ h0 hmono hr hrR d q) (p1OrC_isChart hA δ h0 hmono hr hrR d q) hq
        (o y hy)) (p1okDp hA G δ h0 hmono hr hrR d hrS q hq hy)

/-- **`D f_id(ξ)`** at the point `y = (p, ξ)`. -/
def p1okBf (y : p1SmO hA δ h0 hmono r) :
    (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0 :=
  s2DFv jStd hA G δ h0 hmono (p1okX0_ball hA δ h0 hmono hrS (x := y))

theorem p1okBf_hasFDerivAt (y : p1SmO hA δ h0 hmono r)
    {z : (p1SmX hA δ h0 hmono) 0} (hz : p1SmP hA δ h0 hmono 0 z = p1okX0 hA δ h0 hmono y) :
    HasFDerivAt (p1SmF hA G δ h0 hmono)
      ((p1okBf hA G δ h0 hmono hrS y).comp (p1SmP hA δ h0 hmono 0)) z := by
  have h2 : ∀ v, v = p1okX0 hA δ h0 hmono y → HasFDerivAt (s2F jStd hA G δ h0 hmono)
      (p1okBf hA G δ h0 hmono hrS y) v := by
    rintro _ rfl
    exact hasFDerivAt_s2F_at jStd hA G δ h0 hmono _
  exact (h2 _ hz).comp z (p1SmP hA δ h0 hmono 0).hasFDerivAt

theorem p1ok_scDeriv_of_ev {E F : ScBanach} {C U : Set (E 0)} (hU : IsRelOpenInQuadrant E C U)
    {f g : E 0 → F 0} (hf : IsSc1 U f) {z : E 1} (hz : z ∈ E.lvlSet U 1) {D : E 0 →L[ℝ] F 0}
    (hg : HasFDerivAt g D (E.toBase 1 z)) (hfg : f =ᶠ[𝓝[U] (E.toBase 1 z)] g) :
    scDeriv U f z = D := by
  refine ContinuousLinearMap.ext_of_comp_toBase_one (E := E)
    ((hU.isScDomain.uniqueDiffWithinAt 1 z hz).eq
      (hf.isSc1With_scDeriv.hasFDerivWithinAt z hz) ?_)
  have h1 := hg.comp_hasFDerivWithinAt (s := E.lvlSet U 1) z
    (E.toBase 1).hasFDerivAt.hasFDerivWithinAt
  have ht : Tendsto (E.toBase 1) (𝓝[E.lvlSet U 1] z) (𝓝[U] (E.toBase 1 z)) :=
    tendsto_nhdsWithin_iff.2 ⟨(E.toBase 1).continuous.continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ h => h⟩
  exact h1.congr_of_eventuallyEq (ht.eventually hfg) (hfg.eq_of_nhdsWithin hz)

/-- **The linearization in the chart `p1OrC q`** of a section with a known principal part. -/
theorem p1ok_lin_iff (q : p1Conf3) {y : p1SmO hA δ h0 hmono r}
    (hq : y ∈ (p1SmChart hA δ h0 hmono hr q).source) (hy : y ∈ (ΨS).P.smoothSet)
    {σ : (ΨS).O → (p1BunData_sm hA δ h0 hmono (ΨS)).K}
    (hσ : (p1OrBun hA δ h0 hmono hr hrR d).IsScSmoothSection σ)
    {G₁ : (p1SmX hA δ h0 hmono) 0 → (s2FibSc jStd hA δ h0 hmono) 0}
    {D : (p1SmX hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0}
    (hD : HasFDerivAt G₁ D (p1SmChart hA δ h0 hmono hr q y))
    (hev : ∀ᶠ u in 𝓝[(p1SmChart hA δ h0 hmono hr q).model.O] (p1SmChart hA δ h0 hmono hr q y),
      (p1OrC hA δ h0 hmono hr hrR d q).principal σ u = G₁ u)
    (T : ↥(p1okPt hA δ h0 hmono hr hrR d q hq hy).T →L[ℝ]
      ↥(p1okPt hA δ h0 hmono hr hrR d q hq hy).K) :
    P1okLin (p1okPt hA δ h0 hmono hr hrR d q hq hy) σ T ↔ ∀ v, (T v).1 = D v.1 := by
  have hz : (p1SmX hA δ h0 hmono).toBase 1 (p1okPt hA δ h0 hmono hr hrR d q hq hy).z =
      p1SmChart hA δ h0 hmono hr q y := (p1okPt hA δ h0 hmono hr hrR d q hq hy).toBase_z
  have key := p1ok_scDeriv_of_ev (p1OrC hA δ h0 hmono hr hrR d q).relOpen
    (hσ.isSc1_principal_comp_r (p1OrC_isChart hA δ h0 hmono hr hrR d q))
    (p1okPt hA δ h0 hmono hr hrR d q hq hy).mem_U (g := G₁) (D := D) (hz ▸ hD) (hz ▸ hev)
  refine forall_congr' fun v => ?_
  change (T v).1 = scDeriv _ _ _ v.1 ↔ _
  exact ⟨fun h => h.trans (DFunLike.congr_fun key v.1),
    fun h => h.trans (DFunLike.congr_fun key v.1).symm⟩

include hδ in
/-- **The sc⁺-section for the path**: with it the linearization at `y_a = (p, g(a) ξ)` is
`(D f_id(y_a) + D f_id(0) ∘ C_y - D f_id(y)) ∘ P`, for a reference point `y`. -/
theorem p1okPa_section (hgs : ContDiff ℝ ∞ g) {y : p1SmO hA δ h0 hmono r}
    (hy : y ∈ (ΨS).P.smoothSet)
    [ParacompactSpace ((Fin 1 → ℝ) × (ΨS).O)]
    [ParacompactSpace (pullbackSpace (p1BunData_sm hA δ h0 hmono (ΨS)).p
      (Prod.snd : (Fin 1 → ℝ) × (ΨS).O → (ΨS).O))] :
    ∃ S : (Fin 1 → ℝ) × (ΨS).O → pullbackSpace (p1BunData_sm hA δ h0 hmono (ΨS)).p
        (Prod.snd : (Fin 1 → ℝ) × (ΨS).O → (ΨS).O),
      ((p1OrBun hA δ h0 hmono hr hrR d).pullback
        (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) (ΨS).P)).IsScPlusSection S ∧
      (∀ a, IsZeroAt (p1BunData_sm hA δ h0 hmono (ΨS)).p
        (sectionAdd (p1BunData_sm hA δ h0 hmono (ΨS)).p
        (p1OrSec hA G δ h0 hmono hr hrR d) (Polyfold.pullbackSlice S a))
          (p1okPa hA δ h0 hmono x g hg a)) ∧
      ∀ a, ∀ T, P1okLin (p1okPt hA δ h0 hmono hr hrR d x.1 (p1okPa_source hA δ h0 hmono hr hg a)
        (p1okPa_smooth hA δ h0 hmono hr hrR d hs hg a))
          (sectionAdd (p1BunData_sm hA δ h0 hmono (ΨS)).p
          (p1OrSec hA G δ h0 hmono hr hrR d) (Polyfold.pullbackSlice S a)) T ↔
        ∀ v, (T v).1 = (p1okBf hA G δ h0 hmono hrS (p1okPa hA δ h0 hmono x g hg a) +
          p1okBs hA G δ h0 hmono hr hrR d hrS y hy - p1okBf hA G δ h0 hmono hrS y)
            (p1SmP hA δ h0 hmono 0 v.1) := by
  set c := p1OrC hA δ h0 hmono hr hrR d x.1 with hc
  have hcc := p1OrC_isChart hA δ h0 hmono hr hrR d x.1
  have hf := (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
  obtain ⟨S₀, hS₀⟩ := p1okC_scPlus hA G δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d hy)
    (p1okX0_eta hA δ h0 hmono hrS (x := y)) (p1okX0_ball hA δ h0 hmono hrS (x := y))
  have hsc : Continuous fun t : unitInterval => p1SmScale hA δ h0 hmono t x :=
    continuous_const.prodMk (continuous_uliftUp.comp
      ((continuous_subtype_val.smul continuous_const).subtype_mk _))
  obtain ⟨β, hβ, hβs, hβ1⟩ := exists_isScSmoothMap_eq_one_nhdsSet
    (p1Or_bump hA δ h0 hmono hr hrR d) (isCompact_range hsc) c.φ.isOpen_source
    (range_subset_iff.2 fun t => (p1SmScale_mem_source_iff hA δ h0 hmono hr _ _ _).2
      (mem_p1SmChart_source hA δ h0 hmono hr x))
  obtain ⟨S, hS, hv⟩ := p1ok_exists_section (B := p1OrBun hA δ h0 hmono hr hrR d) (n := 1)
    hf.isScSmooth (p1okPa_isScSmooth hA δ h0 hmono hr hrR d hs hg hgs) hcc
    (fun z hz k => ⟨(z, k), ⟨hz, mem_univ _⟩, rfl⟩)
    (fun a => p1okPa_source hA δ h0 hmono hr hg a)
    (S₀.comp (p1SmP hA δ h0 hmono) : ScOperator (p1SmX hA δ h0 hmono)
      (s2FibSc jStd hA δ h0 hmono).shift) hβ hβs
  have hβa : ∀ a, ∀ᶠ y' in 𝓝 (p1okPa hA δ h0 hmono x g hg a), β y' = 1 := fun a =>
    hβ1.filter_mono (nhds_le_nhdsSet (show p1okPa hA δ h0 hmono x g hg a ∈
      range fun t : unitInterval => p1SmScale hA δ h0 hmono t x from ⟨⟨g (a 0), hg _⟩, rfl⟩))
  refine ⟨S, hS, fun a => ?_, fun a T => ?_⟩
  · have hsec := hf.isScSmooth.1.sectionAdd (hS.1.pullbackSlice a)
    have hya := p1okPa_source hA δ h0 hmono hr (x := x) hg a
    refine (c.isZeroAt_iff hsec hya).2 ((hv a _ hya (hβa a).self_of_nhds).trans ?_)
    rw [sub_self, sub_self, zero_add, map_zero, map_zero]
  · have hya := p1okPa_source hA δ h0 hmono hr (x := x) hg a
    let D₀ : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0 :=
      S₀.toScOperator 0
    have hD : ∀ w, D₀ w = p1okBs hA G δ h0 hmono hr hrR d hrS y hy w -
        p1okBf hA G δ h0 hmono hrS y w := fun w => by
      refine eq_sub_of_add_eq' ?_
      exact (hS₀ w).symm
    let φ := p1SmChart hA δ h0 hmono hr x.1
    let u₀ : (p1SmX hA δ h0 hmono) 0 := φ (p1okPa hA δ h0 hmono x g hg a)
    let k₀ := p1SmF hA G δ h0 hmono u₀
    have hSa := hf.isScSmooth.sectionAdd (hS.pullbackSlice a)
    have hFd := (p1okBf_hasFDerivAt hA G δ h0 hmono hrS _
      (p1okX0_eq hA δ h0 hmono hr x.1 (p1okPa hA δ h0 hmono x g hg a))).sub_const k₀
    have hFe := hFd.add (((D₀.comp (p1SmP hA δ h0 hmono 0)).hasFDerivAt.comp u₀
          ((hasFDerivAt_id u₀).sub_const u₀)).congr_fderiv (ContinuousLinearMap.comp_id _))
    refine (p1ok_lin_iff hA δ h0 hmono hr hrR d x.1 hya
      (p1okPa_smooth hA δ h0 hmono hr hrR d hs hg a) hSa hFe ?_ T).trans ?_
    · have hcs : ContinuousWithinAt φ.symm φ.model.O u₀ :=
        φ.continuousOn_invFun u₀ (φ.mapsTo_model _ hya)
      have h3 : φ.symm u₀ = p1okPa hA δ h0 hmono x g hg a := φ.symm_apply_apply hya
      have hev : ∀ᶠ u in 𝓝[φ.model.O] u₀, β (φ.symm u) = 1 :=
        hcs.eventually (by rw [h3]; exact hβa a)
      filter_upwards [hev, self_mem_nhdsWithin] with u hu huO
      have h4 := hv a (φ.symm u) (φ.symm_mapsTo huO) hu
      have h5 : c.φ (φ.symm u) = u := φ.apply_symm_apply huO
      rw [h5] at h4
      refine h4.trans ?_
      exact congrArg₂ (fun a b => a - b +
          D₀ (p1SmP hA δ h0 hmono 0 ((show (p1SmX hA δ h0 hmono) 0 from u) - u₀)))
        (p1OrC_principal hA G δ h0 hmono hr hrR d x.1 huO)
        (p1OrC_principal hA G δ h0 hmono hr hrR d x.1 (φ.mapsTo_model _ hya))
    · refine forall_congr' fun v => ?_
      refine Eq.congr_right ?_
      change p1okBf hA G δ h0 hmono hrS _ _ + D₀ _ = _ + _ - _
      rw [hD, add_sub_assoc]
      rfl

/-! ## 3. Near a point of the path -/

theorem p1ok_add_sub_mem_ball {V : Type*} [SeminormedAddCommGroup V] {a b c : V} {ε : ℝ}
    (h : dist a c < ε) : a + b - c ∈ ball b ε := by
  rw [mem_ball_iff_norm, show a + b - c - b = a - c by abel, ← dist_eq_norm]
  exact h

/-- The operators `B` which are bijective on `H₀` contain a ball around each of them. -/
theorem p1ok_bij_ball {B₀ : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0}
    (hb : Bijective fun w : (p1H0 hA δ h0 hmono) 0 => B₀ w.1) :
    ∃ ε > 0, ∀ B ∈ ball B₀ ε, Bijective fun w : (p1H0 hA δ h0 hmono) 0 => B w.1 := by
  let ι : (p1H0 hA δ h0 hmono) 0 →L[ℝ] (s2SecSc hA δ h0 hmono) 0 := Submodule.subtypeL _
  let e : (p1H0 hA δ h0 hmono) 0 ≃L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0 :=
    ContinuousLinearEquiv.ofBijective (B₀.comp ι) (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2)
  have he : (e : (p1H0 hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0) = B₀.comp ι :=
    ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hn : range ((↑) : ((p1H0 hA δ h0 hmono) 0 ≃L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0) →
      (p1H0 hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0) ∈ 𝓝 (B₀.comp ι) :=
    he ▸ ContinuousLinearEquiv.nhds e
  have hc : Continuous fun B : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0 =>
    B.comp ι := continuous_id.clm_comp continuous_const
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds hn)
  refine ⟨ε, hε, fun B hB => ?_⟩
  obtain ⟨e', he'⟩ := h hB
  have h1 : (fun w : (p1H0 hA δ h0 hmono) 0 => B w.1) = e' :=
    funext fun w => (DFunLike.congr_fun he' w).symm
  rw [h1]
  exact e'.bijective

/-- The points `y_s = (p, β(s) ξ)`. -/
def p1okY (x : p1SmO hA δ h0 hmono r) (s : ℝ) : p1SmO hA δ h0 hmono r :=
  p1SmScale hA δ h0 hmono ⟨AffOrient.bet s, AffOrient.bet_mem s⟩ x

include hs in
theorem p1okY_smooth (s : ℝ) : p1okY hA δ h0 hmono x s ∈ (ΨS).P.smoothSet :=
  p1SmScale_mem_smoothSet hA δ h0 hmono hr _ hs

theorem p1okY_source (s : ℝ) :
    p1okY hA δ h0 hmono x s ∈ (p1SmChart hA δ h0 hmono hr x.1).source :=
  (p1SmScale_mem_source_iff hA δ h0 hmono hr _ _ _).2 (mem_p1SmChart_source hA δ h0 hmono hr x)

/-- **`D f_id(y_s)` depends continuously on `s`.** -/
theorem p1okBf_tendsto (s₀ : ℝ) :
    Tendsto (fun s => p1okBf hA G δ h0 hmono hrS (p1okY hA δ h0 hmono x s))
    (𝓝 s₀) (𝓝 (p1okBf hA G δ h0 hmono hrS (p1okY hA δ h0 hmono x s₀))) := by
  have h1 : ∀ s, p1okBf hA G δ h0 hmono hrS (p1okY hA δ h0 hmono x s) =
      fderiv ℝ (s2F jStd hA G δ h0 hmono) (AffOrient.bet s • p1okX0 hA δ h0 hmono x) := fun s =>
    (hasFDerivAt_s2F_at jStd hA G δ h0 hmono
      (p1okX0_ball hA δ h0 hmono hrS (x := p1okY hA δ h0 hmono x s))).fderiv.symm
  have hcd : ContDiff ℝ ∞ (s2F jStd hA G δ h0 hmono) := contDiff_s2Fn jStd hA G δ h0 hmono 0
  have h2 : Continuous fun s : ℝ =>
      fderiv ℝ (s2F jStd hA G δ h0 hmono) (AffOrient.bet s • p1okX0 hA δ h0 hmono x) :=
    (hcd.continuous_fderiv (by simp)).comp (AffOrient.contDiff_bet.continuous.smul continuous_const)
  simp only [h1]
  exact h2.continuousAt

/-- **`D f_id(0) ∘ C_{y_s}` depends continuously on `s`.** -/
theorem p1okBs_tendsto (s₀ : ℝ) :
    Tendsto (fun s => p1okBs hA G δ h0 hmono hr hrR d hrS (p1okY hA δ h0 hmono x s)
      (p1okY_smooth hA δ h0 hmono hr hrR d hs s)) (𝓝 s₀)
      (𝓝 (p1okBs hA G δ h0 hmono hr hrR d hrS (p1okY hA δ h0 hmono x s₀)
        (p1okY_smooth hA δ h0 hmono hr hrR d hs s₀))) := by
  set L := s2DF jStd hA G δ h0 hmono with hL
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0 < ε / (2 * (‖L‖ + 1)) := by positivity
  have h := p1okC_norm_cont hA δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d hs)
    AffOrient.contDiff_bet (X := fun s => p1okX0 hA δ h0 hmono (p1okY hA δ h0 hmono x s))
    (fun s => rfl) (fun s => p1okX0_smooth hA δ h0 hmono hr hrR d
      (p1okY_smooth hA δ h0 hmono hr hrR d hs s)) (fun s => p1okX0_eta hA δ h0 hmono hrS) s₀ hε'
  filter_upwards [h] with s hsv
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v => ?_)
    (half_lt_self hε)
  have h1 : (p1okBs hA G δ h0 hmono hr hrR d hrS (p1okY hA δ h0 hmono x s)
      (p1okY_smooth hA δ h0 hmono hr hrR d hs s) -
      p1okBs hA G δ h0 hmono hr hrR d hrS (p1okY hA δ h0 hmono x s₀)
        (p1okY_smooth hA δ h0 hmono hr hrR d hs s₀)) v = L (_ - _) := (map_sub L _ _).symm
  rw [h1]
  refine (L.le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_left (hsv v) (norm_nonneg _)).trans ?_
  have h2 : ‖L‖ * (ε / (2 * (‖L‖ + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg L]
  calc ‖L‖ * (ε / (2 * (‖L‖ + 1)) * ‖v‖) = ‖L‖ * (ε / (2 * (‖L‖ + 1))) * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- `(T S²)³ × 0` in the model of the chart `p1OrC q`. -/
def p1okNc (q : p1Conf3) : Submodule ℝ ((p1OrC hA δ h0 hmono hr hrR d q).φ.model.E 0) :=
  p1KerS hA G δ h0 hmono

instance p1okNc_fd (q : p1Conf3) : FiniteDimensional ℝ (p1okNc hA G δ h0 hmono hr hrR d q) :=
  p1o2KerS_fd hA G δ h0 hmono

/-- The frame `p1okFr` in `(T S²)³ × 0`, in the model of the chart. -/
def p1okFc (q : p1Conf3) : Fin 6 → p1okNc hA G δ h0 hmono hr hrR d q := p1okFr hA G δ h0 hmono 1 q

theorem p1okNc_card (q : p1Conf3) : 6 = finrank ℝ (p1okNc hA G δ h0 hmono hr hrR d q) :=
  (p1_finrank_kerS hA G δ h0 hmono).symm

theorem p1okFc_li (q : p1Conf3) : LinearIndependent ℝ (p1okFc hA G δ h0 hmono hr hrR d q) :=
  p1okFr_li hA G δ h0 hmono 1 (one_mul 1) q

/-- The operator `B ∘ P` between the tangent space and the fibre at `y`. -/
def p1okTB (q : p1Conf3) {y : p1SmO hA δ h0 hmono r}
    (hq : y ∈ (p1SmChart hA δ h0 hmono hr q).source) (hy : y ∈ (ΨS).P.smoothSet)
    (B : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0) :
    ↥(p1okPt hA δ h0 hmono hr hrR d q hq hy).T →L[ℝ]
      ↥(p1okPt hA δ h0 hmono hr hrR d q hq hy).K :=
  p1okRD (p1okPt hA δ h0 hmono hr hrR d q hq hy) (p1okPt_K hA δ h0 hmono hr hrR d q hq hy)
    (B.comp (p1SmP hA δ h0 hmono 0))

include hδ in
/-- `(D f_id(y) + D f_id(0) ∘ C_z - D f_id(z)) ∘ P` belongs to `Lin(f, y)`. -/
theorem p1okTB_mem (q : p1Conf3) {y z : p1SmO hA δ h0 hmono r}
    (hq : y ∈ (p1SmChart hA δ h0 hmono hr q).source) (hy : y ∈ (ΨS).P.smoothSet)
    (hz : z ∈ (ΨS).P.smoothSet) :
    p1okTB hA δ h0 hmono hr hrR d q hq hy (p1okBf hA G δ h0 hmono hrS y +
      p1okBs hA G δ h0 hmono hr hrR d hrS z hz - p1okBf hA G δ h0 hmono hrS z) ∈
    (p1okPt hA δ h0 hmono hr hrR d q hq hy).linSet (p1OrSec hA G δ h0 hmono hr hrR d) := by
  obtain ⟨S₀, hS₀⟩ := p1okC_scPlus hA G δ h0 hmono (p1okX0_smooth hA δ h0 hmono hr hrR d hz)
    (p1okX0_eta hA δ h0 hmono hrS (x := z)) (p1okX0_ball hA δ h0 hmono hrS (x := z))
  have hf := (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
  have hzb : (p1SmX hA δ h0 hmono).toBase 1 (p1okPt hA δ h0 hmono hr hrR d q hq hy).z =
      p1SmChart hA δ h0 hmono hr q y := (p1okPt hA δ h0 hmono hr hrR d q hq hy).toBase_z
  have key := p1ok_scDeriv_of_ev (p1OrC hA δ h0 hmono hr hrR d q).relOpen
    (hf.isScSmooth.isSc1_principal_comp_r (p1OrC_isChart hA δ h0 hmono hr hrR d q))
    (p1okPt hA δ h0 hmono hr hrR d q hq hy).mem_U
    (p1okBf_hasFDerivAt hA G δ h0 hmono hrS y
      ((congrArg _ hzb).trans (p1okX0_eq hA δ h0 hmono hr q y)))
    (eventually_nhdsWithin_of_forall fun u hu => p1OrC_principal hA G δ h0 hmono hr hrR d q hu)
  refine p1ok_mem_linSet (p1okPt hA δ h0 hmono hr hrR d q hq hy) hf hy
    (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough
    (D := (S₀.comp (p1SmP hA δ h0 hmono) : ScOperator _ _) 0)
    ((S₀.comp (p1SmP hA δ h0 hmono) : ScOperator _ _).isScOperator) fun v => ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (DFunLike.congr_fun key v.1).symm rfl)
  change p1okBf hA G δ h0 hmono hrS y _ + p1okBs hA G δ h0 hmono hr hrR d hrS z hz _ -
    p1okBf hA G δ h0 hmono hrS z _ = p1okBf hA G δ h0 hmono hrS y _ + _
  rw [add_sub_assoc]
  refine congrArg (_ + ·) (sub_eq_of_eq_add' ?_)
  exact hS₀ (p1SmP hA δ h0 hmono 0 v.1)

/-- **Inside a ball of operators which are bijective on `H₀`** the frame `p1okFr` has at `B ∘ P`
and at `D_ξ` the same ray. -/
theorem p1okFrRd_ball (q : p1Conf3) {y : p1SmO hA δ h0 hmono r}
    (hq : y ∈ (p1SmChart hA δ h0 hmono hr q).source) (hy : y ∈ (ΨS).P.smoothSet)
    (e : ℝ) (he : e * e = 1)
    (o : (p1okPt hA δ h0 hmono hr hrR d q hq hy).Or (p1OrSec hA G δ h0 hmono hr hrR d) OT)
    {B₀ B : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0} {ε : ℝ}
    (hb : ∀ B ∈ ball B₀ ε, Bijective fun w : (p1H0 hA δ h0 hmono) 0 => B w.1)
    (hB : B ∈ ball B₀ ε) (hB' : p1okBs hA G δ h0 hmono hr hrR d hrS y hy ∈ ball B₀ ε)
    (hT : p1okTB hA δ h0 hmono hr hrR d q hq hy B ∈
      (p1okPt hA δ h0 hmono hr hrR d q hq hy).linSet (p1OrSec hA G δ h0 hmono hr hrR d)) :
    P1okFrRd hA G δ h0 hmono hr hrR d hδ hrS q hq hy e he o
        (p1okTB hA δ h0 hmono hr hrR d q hq hy B) ↔
      P1okFrRd hA G δ h0 hmono hr hrR d hδ hrS q hq hy e he o
        (p1okDp hA G δ h0 hmono hr hrR d hrS q hq hy) := by
  refine p1okRd_seg _ _ _ _ o hT (p1okDp_mem hA G δ h0 hmono hr hrR d hδ hrS q hq hy)
    fun s hs => ?_
  exact p1ok_on_of_bij hA G δ h0 hmono hr hrR d q hq hy
    (B := B + s • (p1okBs hA G δ h0 hmono hr hrR d hrS y hy - B)) (fun v => rfl)
    (hb _ ((convex_ball B₀ ε).add_smul_sub_mem hB hB' hs))

/-- `P1okRs` at `y` from the ray at one operator `B ∘ P`. -/
theorem p1okRs_iff_ball (q : p1Conf3)
    {o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d) OT y hy}
    {y : p1SmO hA δ h0 hmono r}
    (hq : y ∈ (p1SmChart hA δ h0 hmono hr q).source) (hy : y ∈ (ΨS).P.smoothSet)
    {B₀ B : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (s2FibSc jStd hA δ h0 hmono) 0} {ε : ℝ}
    (hb : ∀ B ∈ ball B₀ ε, Bijective fun w : (p1H0 hA δ h0 hmono) 0 => B w.1)
    (hB : B ∈ ball B₀ ε) (hB' : p1okBs hA G δ h0 hmono hr hrR d hrS y hy ∈ ball B₀ ε)
    (hT : p1okTB hA δ h0 hmono hr hrR d q hq hy B ∈
      (p1okPt hA δ h0 hmono hr hrR d q hq hy).linSet (p1OrSec hA G δ h0 hmono hr hrR d)) :
    P1okFrRd hA G δ h0 hmono hr hrR d hδ hrS q hq hy 1 (one_mul 1)
        (toChartOr OT hy (p1OrC hA δ h0 hmono hr hrR d q) (p1OrC_isChart hA δ h0 hmono hr hrR d q)
          hq (o y hy)) (p1okTB hA δ h0 hmono hr hrR d q hq hy B) ↔
      P1okRs hA G δ h0 hmono hr hrR d hδ hrS o q y :=
  (p1okFrRd_ball hA G δ h0 hmono hr hrR d hδ hrS q hq hy 1 (one_mul 1) _ hb hB hB' hT).trans
    ⟨fun h _ _ => h, fun h => h hq hy⟩

theorem p1okY_continuous (x : p1SmO hA δ h0 hmono r) : Continuous (p1okY hA δ h0 hmono x) :=
  continuous_const.prodMk (continuous_uliftUp.comp
    ((AffOrient.contDiff_bet.continuous.smul continuous_const).subtype_mk _))

include hs in
set_option maxHeartbeats 400000 in -- the chart points along the path are unfolded
/-- **Near `s₀` the orientation is the complex one at `y_s` iff it is at `y_{s₀}`.** -/
theorem p1okRs_near
    {o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d) OT y hy}
    (ho : IsContOrOn (p1OrL hA G δ h0 hmono hr hrR d hδ hrS) univ o) (s₀ : ℝ) :
    ∀ᶠ s in 𝓝 s₀, (P1okRs hA G δ h0 hmono hr hrR d hδ hrS o x.1 (p1okY hA δ h0 hmono x s₀) ↔
      P1okRs hA G δ h0 hmono hr hrR d hδ hrS o x.1 (p1okY hA δ h0 hmono x s)) := by
  have := paracompactSpace_rn_prod (ΨS).P
  have := paracompactSpace_rn_pullback (p1OrBun hA δ h0 hmono hr hrR d)
  have := paracompactSpace_rn_rn_prod (ΨS).P
  have := paracompactSpace_rn_rn_pullback (p1OrBun hA δ h0 hmono hr hrR d)
  have hys := p1okY_smooth hA δ h0 hmono hr hrR d hs
  have hyq := p1okY_source hA δ h0 hmono hr (x := x)
  have hcc := p1OrC_isChart hA δ h0 hmono hr hrR d x.1
  obtain ⟨W, hG, hxW⟩ := (p1OrL hA G δ h0 hmono hr hrR d hδ hrS).exists_good _ (hys s₀)
  have hWo := (p1OrL hA G δ h0 hmono hr hrR d hδ hrS).isOpen hG
  have hoW : IsContOrOn (p1OrL hA G δ h0 hmono hr hrR d hδ hrS) W o :=
    ⟨hWo, fun γ hγ _ => ho.2 γ hγ fun _ _ => mem_univ _⟩
  have hIC := p1g_isContinuousOrientation (p1Or_isTame hA δ h0 hmono hr hrR d)
    (p1Or_bump hA δ h0 hmono hr hrR d) (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS)
    (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough hoW subset_rfl hG hcc
  obtain ⟨ε, hε, hb⟩ := p1ok_bij_ball hA δ h0 hmono
    (p1okDp_bij hA G δ h0 hmono hr hrR d hδ hrS (hys s₀))
  have e1 : ∀ᶠ s in 𝓝 s₀, p1okY hA δ h0 hmono x s ∈ W :=
    (p1okY_continuous hA δ h0 hmono x).continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
  have e2 := Metric.tendsto_nhds.1 (p1okBf_tendsto hA G δ h0 hmono hrS (x := x) s₀) ε hε
  have e3 := Metric.tendsto_nhds.1 (p1okBs_tendsto hA G δ h0 hmono hr hrR d hrS hs s₀) ε hε
  obtain ⟨η, hη, hall⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  filter_upwards [ball_mem_nhds s₀ hη] with s hsη
  have hst : ∀ t, dist (s₀ + AffOrient.bet t * (s - s₀)) s₀ < η := fun t => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) (mem_ball_iff_norm.1 hsη)
    rw [Real.norm_eq_abs, abs_of_nonneg (AffOrient.bet_mem t).1]
    exact (AffOrient.bet_mem t).2
  let g : ℝ → ℝ := fun t => AffOrient.bet (s₀ + AffOrient.bet t * (s - s₀))
  have hg : ∀ t, g t ∈ Icc (0 : ℝ) 1 := fun t => AffOrient.bet_mem _
  have hgs : ContDiff ℝ ∞ g := AffOrient.contDiff_bet.comp
    (contDiff_const.add (AffOrient.contDiff_bet.mul contDiff_const))
  obtain ⟨S, hS, hS0, hSl⟩ := p1okPa_section hA G δ h0 hmono hr hrR d hδ hrS hs hg hgs (hys s₀)
  have hψV : ∀ a, p1okPa hA δ h0 hmono x g hg a ∈ W ∩ (p1OrC hA δ h0 hmono hr hrR d x.1).φ.source :=
    fun a => ⟨(hall (hst (a 0))).1, p1okPa_source hA δ h0 hmono hr hg a⟩
  let Ba := fun a => p1okBf hA G δ h0 hmono hrS (p1okPa hA δ h0 hmono x g hg a) +
    p1okBs hA G δ h0 hmono hr hrR d hrS _ (hys s₀) -
      p1okBf hA G δ h0 hmono hrS (p1okY hA δ h0 hmono x s₀)
  have hBa : ∀ a, Ba a ∈ ball (p1okBs hA G δ h0 hmono hr hrR d hrS _ (hys s₀)) ε := fun a =>
    p1ok_add_sub_mem_ball (hall (hst (a 0))).2.1
  have hsa := p1okPa_smooth hA δ h0 hmono hr hrR d hs hg
  have hqa := p1okPa_source hA δ h0 hmono hr hg (x := x)
  have hTl : ∀ a, P1okLin (p1okPt hA δ h0 hmono hr hrR d x.1 (hqa a) (hsa a))
      (sectionAdd (p1BunData_sm hA δ h0 hmono (ΨS)).p (p1OrSec hA G δ h0 hmono hr hrR d)
        (Polyfold.pullbackSlice S a)) (p1okTB hA δ h0 hmono hr hrR d x.1 (hqa a) (hsa a) (Ba a)) :=
    fun a => (hSl a _).2 fun v => rfl
  have key := p1okRd_path OT (hUc := inter_subset_right) (hVU := subset_rfl) hIC
    (p1okPa_isScSmooth hA δ h0 hmono hr hrR d hs hg hgs) hψV hsa hS hS0
    (p1okNc_card hA G δ h0 hmono hr hrR d x.1) (p1okFc_li hA G δ h0 hmono hr hrR d x.1)
    (fun a _ T hT => p1ok_on_of_bij hA G δ h0 hmono hr hrR d x.1 (hqa a) (hsa a)
      ((hSl a T).1 hT) (hb _ (hBa a))) (hTl (pt1 0)) (hTl (pt1 1))
  have hend : ∀ a, P1okFrRd hA G δ h0 hmono hr hrR d hδ hrS x.1 (hqa a) (hsa a) 1 (one_mul 1)
      (toChartOr OT (hsa a) (p1OrC hA δ h0 hmono hr hrR d x.1) hcc (hqa a) (o _ (hsa a)))
        (p1okTB hA δ h0 hmono hr hrR d x.1 (hqa a) (hsa a) (Ba a)) ↔
      P1okRs hA G δ h0 hmono hr hrR d hδ hrS o x.1 (p1okPa hA δ h0 hmono x g hg a) := fun a =>
    p1okRs_iff_ball hA G δ h0 hmono hr hrR d hδ hrS x.1 (hqa a) (hsa a) hb (hBa a)
      (mem_ball.2 (hall (hst (a 0))).2.2)
      (p1okTB_mem hA G δ h0 hmono hr hrR d hδ hrS x.1 (hqa a) (hsa a) (hys s₀))
  have h0' : p1okPa hA δ h0 hmono x g hg (pt1 0) = p1okY hA δ h0 hmono x s₀ := by
    change p1okY hA δ h0 hmono x (s₀ + AffOrient.bet 0 * (s - s₀)) = _
    rw [AffOrient.bet_zero, zero_mul, add_zero]
  have h1' : p1okPa hA δ h0 hmono x g hg (pt1 1) = p1okY hA δ h0 hmono x s := by
    change p1okY hA δ h0 hmono x (s₀ + AffOrient.bet 1 * (s - s₀)) = _
    rw [AffOrient.bet_one, one_mul, add_sub_cancel]
  rw [← h0', ← h1']
  exact (hend (pt1 0)).symm.trans (key.trans (hend (pt1 1)))

/-! ## 4. The orientation of the smooth chart is the complex one -/

include hs in
/-- **Along `s ↦ (p, β(s) ξ)`** a continuous orientation is the complex one everywhere or
nowhere. -/
theorem p1okRs_all
    {o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d) OT y hy}
    (ho : IsContOrOn (p1OrL hA G δ h0 hmono hr hrR d hδ hrS) univ o) (s₀ s₁ : ℝ) :
    P1okRs hA G δ h0 hmono hr hrR d hδ hrS o x.1 (p1okY hA δ h0 hmono x s₀) ↔
      P1okRs hA G δ h0 hmono hr hrR d hδ hrS o x.1 (p1okY hA δ h0 hmono x s₁) := by
  have h : IsLocallyConstant fun s : ℝ =>
      P1okRs hA G δ h0 hmono hr hrR d hδ hrS o x.1 (p1okY hA δ h0 hmono x s) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s => by
      filter_upwards [p1okRs_near hA G δ h0 hmono hr hrR d hδ hrS hs ho s] with s' h'
      exact (propext h').symm
  exact iff_of_eq (h.apply_eq_of_preconnectedSpace s₀ s₁)

/-- An orientation of the section of `O_sm` is continuous over `O_sm`. -/
theorem p1ok_isContOrOn
    {o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d) OT y hy}
    (ho : P1SmIsSectionOr hA G δ h0 hmono hr hrR d hδ hrS o) :
    IsContOrOn (p1OrL hA G δ h0 hmono hr hrR d hδ hrS) univ o := by
  have := paracompactSpace_rn_prod (ΨS).P
  have := paracompactSpace_rn_pullback (p1OrBun hA δ h0 hmono hr hrR d)
  have := paracompactSpace_rn_rn_prod (ΨS).P
  have := paracompactSpace_rn_rn_pullback (p1OrBun hA δ h0 hmono hr hrR d)
  exact ((isSectionOrientation_iff_continuous (p1Or_isTame hA δ h0 hmono hr hrR d)
      (p1Or_bump hA δ h0 hmono hr hrR d) (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS)
      (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough o).trans
      (continuous_orSec_iff _ (p1Or_twoPointed hA G δ h0 hmono hr hrR d hδ hrS) o)).1 ho

/-- **The orientation of the smooth chart is the complex orientation at every smooth point**:
an orientation `o` of the section of `O_sm` with `o(p, 0) = p1OrMz p` is at every smooth
`x = (p, ξ)` the complex orientation of `DET(f, x)` for `J_T = j ⊕ C_ξ⁻¹ j C_ξ`,
`J_K ζ = -ζ ∘ j`. -/
theorem p1ok_section_cx
    {o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d) OT y hy}
    (ho : P1SmIsSectionOr hA G δ h0 hmono hr hrR d hδ hrS o)
    (hmz : ∀ (p : p1Conf3) (hp : p1Mz hA δ h0 hmono hr p ∈ (ΨS).P.smoothSet),
      o (p1Mz hA δ h0 hmono hr p) hp = p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p)
    (x : p1SmO hA δ h0 hmono r) (hs : x ∈ (ΨS).P.smoothSet) :
    toChartOr OT hs (p1OrC hA δ h0 hmono hr hrR d x.1) (p1OrC_isChart hA δ h0 hmono hr hrR d x.1)
      (mem_p1SmChart_source hA δ h0 hmono hr x) (o x hs) =
    p1okCx hA G δ h0 hmono hr hrR d hδ hrS x.1 (mem_p1SmChart_source hA δ h0 hmono hr x) hs 1
      (one_mul 1) := by
  have h0' : p1okY hA δ h0 hmono x 0 = p1Mz hA δ h0 hmono hr x.1 := by
    refine Prod.ext rfl (congrArg ULift.up (Subtype.ext ?_))
    change AffOrient.bet 0 • _ = _
    rw [AffOrient.bet_zero, zero_smul]
  have h1' : p1okY hA δ h0 hmono x 1 = x := by
    obtain ⟨p, ⟨ξ⟩⟩ := x
    simp [p1okY, p1SmScale, AffOrient.bet_one]
  have h := (p1okRs_all hA G δ h0 hmono hr hrR d hδ hrS hs (p1ok_isContOrOn hA G δ h0 hmono hr hrR
    d hδ hrS ho) 0 1).1 ?_
  · rw [h1'] at h
    exact (p1okCx_iff hA G δ h0 hmono hr hrR d hδ hrS x.1 _ hs 1 (one_mul 1) _).1 (h _ hs)
  · rw [h0']
    intro hq hp
    refine (p1okCx_iff hA G δ h0 hmono hr hrR d hδ hrS x.1 hq hp 1 (one_mul 1) _).2 ?_
    rw [hmz x.1 hp]
    let E := toChartOr OT hp (p1OrC hA δ h0 hmono hr hrR d x.1)
      (p1OrC_isChart hA δ h0 hmono hr hrR d x.1) hq
    have hE := p1okCx_mz hA G δ h0 hmono hr hrR d hδ hrS x.1 (E.symm (p1okCx hA G δ h0 hmono hr hrR
      d hδ hrS x.1 hq hp 1 (one_mul 1))) (E.apply_symm_apply _)
    exact (congrArg E hE).symm.trans (E.apply_symm_apply _)

/-- **There is an orientation of the section of `O_sm` which is the complex orientation at every
smooth point.** -/
theorem p1ok_section_cx_exists :
    ∃ o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d) OT y hy,
      P1SmIsSectionOr hA G δ h0 hmono hr hrR d hδ hrS o ∧
      (∀ (p : p1Conf3) (hp : p1Mz hA δ h0 hmono hr p ∈ (ΨS).P.smoothSet),
        o (p1Mz hA δ h0 hmono hr p) hp = p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p) ∧
      ∀ (x : p1SmO hA δ h0 hmono r) (hs : x ∈ (ΨS).P.smoothSet),
        toChartOr OT hs (p1OrC hA δ h0 hmono hr hrR d x.1)
          (p1OrC_isChart hA δ h0 hmono hr hrR d x.1)
          (mem_p1SmChart_source hA δ h0 hmono hr x) (o x hs) =
        p1okCx hA G δ h0 hmono hr hrR d hδ hrS x.1 (mem_p1SmChart_source hA δ h0 hmono hr x) hs 1
          (one_mul 1) := by
  obtain ⟨o, ho, hmz⟩ := p1_sm_sectionOr_exists hA G δ h0 hmono hr hrR d hδ hrS
  exact ⟨o, ho, hmz, p1ok_section_cx hA G δ h0 hmono hr hrR d hδ hrS ho hmz⟩

end Path

end GWMemoir
