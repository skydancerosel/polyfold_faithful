import GWMemoir.P1Hs10
import GWMemoir.P1OrjB6
import GWMemoir.S2DegRegMain

/-!
# The section `∂̄` over the smooth charts at every smooth map, for every radius

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), Propositions
4.7, 4.23, 4.25 and Theorem 4.6, over the good uniformizing families
`Ψ_u(η) = (S², ex(u, η))` at the smooth maps `u : S² → S²` of the class `[ℙ¹]`.

* `p1hs_eps`: for an atlas whose discs are mapped into the hemispheres of the images of their
  centres, the blocks of `Γ(ex(u, η), u)⁻¹ ∂̄ ex(u, η)` are given by the block map of
  `GWMemoir.P1Hs10` with no condition on the size of `η`;
* `p1hsK`, **`p1hsSec K hR`**: the section `η ↦ Γ(ex(u, η), u)⁻¹ ∂̄ ex(u, η)` of the bundle over
  `Ψ_u`, `‖η‖ < R`, for every `R`; **`p1hsSec_rep`**: it represents `∂̄_J` of the stable map;
  `p1hsSec_isSection`, `p1hsK_smooth`; `p1hsSec_eq`: for small `R` it is `p1olbSec`;
* **`p1hsSec_compat`**: the comparisons of bundle charts carry sections which represent `∂̄` to
  each other.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. No condition on the size -/

lemma p1hs_hemi_opp {a b c : S2} (h : a ∈ ncM_hemi b) (h' : c ∈ ncM_hemi a) : c ≠ -b := fun e => by
  have h1 : 0 < inner ℝ (b : E3) (a : E3) := h
  have h2 : 0 < inner ℝ (a : E3) (c : E3) := h'
  rw [e, coe_neg_sphere, inner_neg_right, real_inner_comm] at h2
  linarith

/-- **Every `(place p, c)` is good**, when the discs are mapped into the hemispheres. -/
theorem p1hs_eps {u : sphere3.S → S2} {A : SectionAtlas (E := E2) sphere3 u}
    (hem : ∀ i, ∀ p ∈ KP, u (sphere3.discPt (A.center i) (A.ε i) p) ∈ ncM_hemi (u (A.center i)))
    (e : ℝ) : S2DegLin.P1hsEps jStd u A e := by
  intro i p hp c _
  have h1 := hem i p hp
  set z := A.center i
  set x := sphere3.place z (A.ε i) p with hx
  have hU : x ∈ S2DegLin.s2UDom u z := (p1g26_mem_source_iff _ _).2 (p1hs_hemi_ne h1)
  have hs := S2DegLin.s2U_symm (u := u) hU
  have hdom : (S2DegLin.s2U u z x, c) ∈ s2Dom (u z) := by
    change s2Ex (u z) (S2DegLin.s2U u z x, c) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source
    rw [s2Ex_eq, p1g26_mem_source_iff]
    refine p1hs_hemi_opp (a := (extChartAt 𝓘(ℝ, E2) (u z)).symm (S2DegLin.s2U u z x)) ?_
      (ncM_ex_mem_hemi _ _)
    rw [hs]; exact h1
  refine ⟨⟨hU, mem_univ _⟩, hdom, ?_⟩
  change IsUnit (s2Gam jStd (u z) (S2DegLin.s2U u z x, c))
  have hq := s2_symm_mem_source (u z) (S2DegLin.s2U u z x)
  have hes : s2Ex (u z) (S2DegLin.s2U u z x, c) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hdom
  have hG : s2Gam jStd (u z) (S2DegLin.s2U u z x, c) =
      (s2TccUnit (u z) _ hes : E2 →L[ℝ] E2) *
        ncM_localAddition.transport jStd ((extChartAt 𝓘(ℝ, E2) (u z)).symm (S2DegLin.s2U u z x))
          (tangentCoordChange 𝓘(ℝ, E2) (u z)
            ((extChartAt 𝓘(ℝ, E2) (u z)).symm (S2DegLin.s2U u z x))
            ((extChartAt 𝓘(ℝ, E2) (u z)).symm (S2DegLin.s2U u z x)) c) *
        (((s2TccUnit (u z) _ hq)⁻¹ : (E2 →L[ℝ] E2)ˣ)) := by
    rw [s2Gam_eq jStd (u z) hdom]; rfl
  rw [hG]
  exact ((Units.isUnit _).mul (p1bvg_isUnit_transport _ _)).mul (Units.isUnit _)

/-! ## 2. The section -/

section Sec

variable (K : P1hsCen) {R : ℝ} (hR : 0 < R)

/-- Glue data of the atlas of the centre. -/
def p1hsGd : GlueData K.C.A := (exists_glueData sphere3_chartsOnto K.C.A rfl).some

/-- A bound of the sections with `‖η‖ < R` in the discs, doubled. -/
def p1hsBd (R : ℝ) : ℝ := 2 * ((S2DegLin.s2SupK K.C.hu K.C.A K.C.hA + 1) * R)

lemma p1hsBd_pos {R : ℝ} (hR : 0 < R) : 0 < p1hsBd K R := by
  have := S2DegLin.s2SupK_nonneg K.C.hu K.C.A K.C.hA
  unfold p1hsBd; positivity

/-- **`η ↦ Γ(ex(u, η), u)⁻¹ ∂̄ ex(u, η)`** on the ball of radius `R`, as an sc-smooth map
of the whole section space. -/
def p1hsK (x : K.C.W 0) : (p1olbFb K.C) 0 :=
  S2DegLin.p1hsF jStd K.C.hu K.C.hA (p1hsBd_pos K hR) (p1hs_eps K.hem _) (p1hsGd K) K.C.δ K.C.h0
    K.C.hmono x

theorem p1hsK_smooth : IsScSmooth (E := K.C.W) (F := p1olbFb K.C) univ (p1hsK K hR) :=
  S2DegLin.isScSmooth_p1hsF _ _ _ _ _ _ _ _ _

/-- **It represents `Γ(ex(u, η), u)⁻¹ ∂̄ ex(u, η)` for all `‖η‖ < R`.** -/
theorem p1hsK_isRep {η : Section E2 sphere3} (hc : IsContSection K.C.u η) {x : K.C.W 0}
    (hr : IsRep η x.1) (hx : ‖x‖ < R) :
    IsFormRep (A := K.C.A) (δ := K.C.δ) (h0 := K.C.h0) (hmono := K.C.hmono)
      (s2Fu jStd K.C.u η) (p1hsK K hR x).1 := by
  refine S2DegLin.p1hsF_rep _ _ _ _ _ _ _ _ _ hc hr fun i p hp => ?_
  refine (S2DegLin.s2_sup_bound K.C.hu K.C.hA hc hr i hp).trans ?_
  have h0 := S2DegLin.s2SupK_nonneg K.C.hu K.C.A K.C.hA
  have h1 : ‖x.1‖ < R := hx
  have h2 := norm_nonneg x.1
  unfold p1hsBd
  nlinarith

/-- **The section `∂̄` over `Ψ_u`**, `‖η‖ < R`. -/
def p1hsSec (x : p1ggcO K.C.W R) : p1olbK K.C.W (p1olbFb K.C) R := p1olbMk x (p1hsK K hR x.down.1)

theorem p1hsSec_isSection : IsSection (p1olbP K.C.W (p1olbFb K.C) R) (p1hsSec K hR) := fun _ => rfl

theorem p1hs_mod_section {d : ℝ} {z : p1ggcO K.C.W R} {α : StableMap omS2 3 3 d}
    (h : p1ggcRep K.C R α z) :
    P1ollMod K.C z.down.1 (p1hsK K hR z.down.1) α (α.dbar jStd) := by
  obtain ⟨φ⟩ : Nonempty (α.dom.Iso sphere3) := ⟨h.2.choose⟩
  obtain ⟨η, hc, hr, he⟩ := p1oll_rep_any h φ
  have e : (φ.symm.pullbackForm (α.dbar jStd) : Form E2 sphere3) =
      sphere3.dbar jStd (α.u ∘ φ.symm.φ) := φ.symm.pullbackForm_dbar jStd α.u
  have e1 : (α.u ∘ φ.symm.φ : S2 → S2) = fun y => ncM_localAddition.ex ⟨K.C.u y, η y⟩ :=
    funext fun y => (he y).symm
  refine ⟨φ, η, hc, hr, he, fun y => ?_, ?_⟩
  · rw [e]
    exact NodalSurface.dbar_mem_antiLinearForms jStd sphere3 (α.u ∘ φ.symm.φ) y
  · have h1 := p1hsK_isRep K hR hc hr (p1ggc_lt z)
    rw [e]
    exact (congrArg (fun f : S2 → S2 => IsFormRep (A := K.C.A) (δ := K.C.δ) (h0 := K.C.h0)
      (hmono := K.C.hmono) (p1ollRd K.C.u η (sphere3.dbar jStd f))
      (p1hsK K hR z.down.1).1) e1).mpr h1

/-- **The section represents `∂̄` of the stable map.** -/
theorem p1hsSec_rep (d : ℝ) (x : p1ggcO K.C.W R) :
    (p1hsB K hR d).Rep (p1hsSec K hR x) ((p1hsMap K R d x).dbar jStd) :=
  p1hs_mod_section K hR (p1hs_rep x)

/-- On a small ball it is the section `p1olbSec`. -/
theorem p1hsSec_eq (G : GlueData K.C.A) (hRr : R ≤ p1olbRad K.C) (x : p1ggcO K.C.W R) :
    p1hsSec K hR x = p1olbSec K.C G x := by
  have h1 := p1hs_mod_section K hR (p1hs_rep (d := 0) x)
  have h2 := p1oll_mod_section (G := G) (p1hs_rep (K := K) (d := 0) x) hRr
  exact congrArg (p1olbMk x) (h1.uniq h2)

end Sec

/-! ## 3. Compatibility -/

/-- **Sections which represent `∂̄` correspond** under the comparisons of bundle charts. -/
theorem p1hsSec_compat {d : ℝ} {A B : P1zbB d} (hB : B.Good) {f : A.O → A.K} {f' : B.O → B.K}
    (hf : IsSection A.p f) (hf' : IsSection B.p f')
    (rf : ∀ x, A.Rep (f x) ((A.ob (A.p (f x))).dbar jStd))
    (rf' : ∀ x, B.Rep (f' x) ((B.ob (B.p (f' x))).dbar jStd)) {V : Set A.O} {τ : A.O → B.O}
    {Θ : A.K → B.K} {V' : Set B.O} (hl : MBLocIso A.B B.B τ Θ V V')
    (hi : ∀ x ∈ V, Nonempty ((A.ob x).Iso (B.ob (τ x))))
    (hr : ∀ k, A.p k ∈ V → ∀ g : (A.ob (A.p k)).Iso (B.ob (B.p (Θ k))),
      (∀ ξ, A.Rep k ξ → B.Rep (Θ k) (g.symm.φ.pullbackForm ξ)) ∧
        ∀ ξ, B.Rep (Θ k) ξ → A.Rep k (g.φ.pullbackForm ξ)) :
    ∀ x ∈ V, Θ (f x) = f' (τ x) := by
  intro x hx
  have e : A.p (f x) = x := hf x
  have hk : A.p (f x) ∈ V := by rw [e]; exact hx
  exact p1zb_sec hB hl hi hr hk (rf x) ((hf' _).trans (congrArg τ e.symm)) (rf' _)

end GWMemoir
