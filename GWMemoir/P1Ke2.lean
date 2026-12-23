import GWMemoir.P1Kc2

/-!
# The bundle data over the charts at smooth centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8), Theorem 4.6
and Theorem 1.12, for the charts `η ↦ (S², ex(u, η))`, `‖η‖ < R`, at the smooth maps `u` of the
class `[ℙ¹]` (`GWMemoir.p1hsLift`), in the form `GWMemoir.P1hmBd` of the charts of a family.

* `p1ke_ae_disc`, **`p1ke_zero_of_rep`**: on a surface without nodes a form with closed zero set
  vanishes if its image under injective linear maps is represented by zero;
* **`p1keSmBd`**: the trivial bundle with fibre the `(0,1)`-forms along `u`, with the section
  `p1hsK`; `p1keSmBd_toB`: as a bundle chart with forms it is `GWMemoir.p1hsB`;
* `p1keSm_hz0`, **`p1keSm_hz1`**: the section vanishes exactly at the holomorphic objects, for
  every radius;
* **`p1keSmBd_ok`**: all conditions `P1hmBd.Ok` with the index `6`, for every radius, if `0 < δ₀`;
* **`p1keSmBd_isJ`**: the structure `ξ ↦ -ξ ∘ j` exists on every fibre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Forms represented by zero on a surface without nodes -/

section Zero

variable {m : ℕ} {X : NodalSurface m} {u₀ : X.S → S2} {A : SectionAtlas (E := E2) X u₀}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {F : Form E2 X}
  (h : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) F 0)
include h

/-- The disc blocks: `F = 0` almost everywhere on the discs. -/
lemma p1ke_ae_disc (i : Fin A.nd) : ∀ᵐ p ∂cyl, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 →
    F (X.discPt (A.center i) (A.ε i) p) = 0 := by
  have hall : ∀ᵐ p ∂cyl, ∀ d k, formDiscRep A i d k F p = 0 := by
    rw [ae_all_iff]; intro d
    rw [ae_all_iff]; intro k
    have h0 : (H.val (fDiscBlock (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
        0 i d k) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 :=
      val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)
    filter_upwards [h.1 i d k, h0] with p h1 h2
    rw [← h1, h2]; rfl
  filter_upwards [hall] with p hp hpU
  have hcut : discCut p ≠ 0 := (Real.smoothTransition.pos_of_pos (by linarith)).ne'
  have hdc := A.disc_chart i p hpU
  have hF : formAt u₀ (A.center i) F (X.discPt (A.center i) (A.ε i) p) = 0 := by
    refine E2_ext fun d => ?_
    refine (Module.finBasis ℝ E2).ext_elem fun k => ?_
    have h1 := hp d k
    change discCut p * crd k (formAt u₀ (A.center i) F
      (X.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single d 1)) = 0 at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left hcut
    simpa using h2
  exact eq_zero_of_formAt ((extChartAt 𝓘(ℝ, E2) (A.center i)).map_target hdc.1) hdc.2 hF

/-- **A form `ζ` with closed zero set vanishes if `R ζ` is represented by zero** for injective
linear maps `R(y)`, on a surface without nodes. -/
theorem p1ke_zero_of_rep (hX : X.nodes = ∅) (hch : ChartsOnto X) {ζ : Form E2 X}
    (hc : IsClosed {y | ζ y = 0}) {R : X.S → E2 →L[ℝ] E2} (hR : ∀ y v, R y v = 0 → v = 0)
    (hF : ∀ y, F y = (R y).comp (ζ y)) : ζ = 0 := by
  funext y₀
  by_contra hne
  rcases A.cover y₀ with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · have hψ : Continuous (X.discPt (A.center i) (A.ε i)) := continuous_discPt hch _ _
    have hW : X.discPt (A.center i) (A.ε i) ⁻¹' {y | ζ y = 0}ᶜ ∩
        {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8} ∈ 𝓝 p :=
      inter_mem ((hc.isOpen_compl.preimage hψ).mem_nhds hne)
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
          change p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8
          linarith))
    have hp2 : 1 / 4 ≤ p.2 ∧ p.2 ≤ 3 / 4 := by
      constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1 / 4), sq_nonneg (p.2 - 3 / 4)]
    obtain ⟨q, hq, hz⟩ := p1ht_exists_of_ae (p1ke_ae_disc h i) hW (by linarith) (by linarith)
    refine hq.1 (ContinuousLinearMap.ext fun v =>
      hR (X.discPt (A.center i) (A.ε i) q) _ ?_)
    have h1 := congrArg (fun T : E2 →L[ℝ] E2 => T v) (hz hq.2)
    rw [hF] at h1
    exact h1
  · obtain ⟨q, hq, -⟩ := A.node_nodal j
    rw [hX] at hq
    exact absurd hq (notMem_empty q)

end Zero

/-! ## 2. The bundle data -/

section Sm

variable (K : P1hsCen) {R : ℝ} (hR : 0 < R) {d : ℝ}

/-- `0` represents the form `0`. -/
lemma p1ke_rep_zero : IsFormRep (A := K.C.A) (δ := K.C.δ) (h0 := K.C.h0) (hmono := K.C.hmono)
    (0 : Form E2 sphere3) 0 := by
  obtain ⟨ζ, -, hr⟩ := p1olb_exists_form K.C 0
  have h1 := hr.sub hr
  rwa [sub_self, sub_self] at h1

/-- The section represents `Γ⁻¹ ∂̄` of the object. -/
lemma p1ke_sm_rep (x : p1ggcO K.C.W R) :
    IsFormRep (A := K.C.A) (δ := K.C.δ) (h0 := K.C.h0) (hmono := K.C.hmono)
      (s2Fu jStd K.C.u (p1g20Sec K.C x.down.1)) (p1hsK K hR x.down.1).1 :=
  p1hsK_isRep K hR (p1g20Sec_spec K.C x.down.1).1 (p1g20Sec_spec K.C x.down.1).2 (p1ggc_lt x)

/-- **A holomorphic object is a zero of the section.** -/
theorem p1keSm_hz0 (x : p1ggcO K.C.W R) (h : (p1hsMap K R d x).dbar jStd = 0) :
    p1hsK K hR x.down.1 = 0 := by
  have h1 := p1ke_sm_rep K hR x
  have e : s2Fu jStd K.C.u (p1g20Sec K.C x.down.1) = (0 : Form E2 sphere3) := funext fun y =>
    (congrArg (fun T : E2 →L[ℝ] E2 => (Ring.inverse (ncM_localAddition.transport jStd (K.C.u y)
      (p1g20Sec K.C x.down.1 y))).comp T) (congrFun h y)).trans (ContinuousLinearMap.comp_zero _)
  rw [e] at h1
  exact Subtype.ext (h1.unique (p1ke_rep_zero K))

/-- **A zero of the section with continuous `∂̄` is a holomorphic object**, for every radius. -/
theorem p1keSm_hz1 (x : p1ggcO K.C.W R) (h : p1hsK K hR x.down.1 = 0)
    (hc : IsContForm (p1hsMap K R d x).u ((p1hsMap K R d x).dbar jStd)) :
    (p1hsMap K R d x).dbar jStd = 0 := by
  have h1 := p1ke_sm_rep K hR x
  rw [h] at h1
  refine p1ke_zero_of_rep (X := sphere3) h1 rfl sphere3_chartsOnto
    (nodeFib_isClosed_zero (p1hsMap K R d x).continuous hc)
    (R := fun y => Ring.inverse (ncM_localAddition.transport jStd (K.C.u y)
      (p1g20Sec K.C x.down.1 y))) (fun y v hv => ?_) fun y => rfl
  have h2 := p1oll_tr_inv (K.C.u y) (p1g20Sec K.C x.down.1 y) v
  rw [hv, map_zero] at h2
  exact h2.symm

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs : p1hsOb K R d ⊆ ⋃ i, Ob i)

/-- **The bundle data over a chart at a smooth centre `u`**: the trivial bundle with fibre the
`(0,1)`-forms along `u`; a vector over `η` represents a form along `ex(u, η)`. -/
def p1keSmBd : P1hmBd (p1hsLift (haut := haut) K hR hs) where
  F := cpFF (p1olbFb K.C)
  D := cpData (p1hsLift (haut := haut) K hR hs) K.C.W (p1olbFb K.C)
  Rep := (p1hsB K hR d).Rep
  g x := ⟨ULift.up (p1hsK K hR (ULift.down x).1), Submodule.mem_top⟩

local notation "SS" => p1keSmBd (haut := haut) K hR hs

/-- **As a bundle chart with forms it is `p1hsB`.** -/
theorem p1keSmBd_toB : (SS).toB = p1hsB K hR d := rfl

/-- The section through the fibres is `p1hsSec`. -/
theorem p1keSmBd_sec : (SS).sec = p1hsSec K hR := by
  funext z
  exact (SS).D.ext ((SS).D.p_lift z _) ((SS).D.ι_lift z ((SS).g z))

/-- **All conditions on the bundle data hold, with the index `6`**, for every radius. -/
theorem p1keSmBd_ok (hδ : 0 < K.C.δ 0) : (SS).Ok 6 where
  good := p1hsB_good (K := K) (hR := hR) (d := d)
  rep x := by
    rw [p1keSmBd_sec]
    exact p1hsSec_rep K hR d x
  h47 := by
    rw [p1keSmBd_sec]
    exact p1hsSec_prop_4_7 K hR
  hch x hx := by
    rw [p1keSmBd_sec]
    exact p1hsSec_chartProps K hR hδ hx
  hfi x hx := by
    rw [p1keSmBd_sec]
    exact p1hsSec_fillerIndex K hR hδ hx
  hz0 x h := Subtype.ext (congrArg ULift.up (p1keSm_hz0 K hR x h))
  hz1 x h hc := p1keSm_hz1 K hR x (congrArg (fun v => (ULift.down (Subtype.val v))) h) hc
  chart := p1_chartGood_retract (p1ggc_isScRetract_ball K.C.W R) rfl
    (quadDominated_ofSubspace (quadDominated_blocks K.C.A K.C.δ K.C.h0 K.C.hmono) _) _
  ev := p1kc_ev_smooth K hR d

/-- **The structure `ξ ↦ -ξ ∘ j` on every fibre over a chart at a smooth centre.** -/
theorem p1keSmBd_isJ (x : (SS).toB.O) : ∃ L, P1hpIsJ (SS).toB x L :=
  (p1hp_smooth_isJ (d := d) K hR x).imp fun _ h => h.1

end Sm

end GWMemoir
