import GWMemoir.P1OrjB5
import GWMemoir.P1Cls1

/-!
# The local data at the smooth points of the model at a smooth centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation), (4.2) (p. 102), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `p1olbDe`, `p1olbT_deriv`: `T_z(η) = ex(u(z), η(z))` has the derivative
  `v ↦ ι_* d ex(η(z)) v(z)`; `p1olbDe_J`: it maps `J_η v` to `T_z × ·`; `p1olbDe_inj`: the
  derivatives separate the sections;
* `p1olbPs`: the chart of `O` over a ball around `x₀`;
* `p1olb_local`: the operators `L_η` as local data `P1olLocal`;
* **`p1olb_main`**: `P1olbMain` holds;
* `p1olb_main_id`: the local data at `u = id`; `p1olbSec_rep`: the forms represented by the
  section;
* **`p1olb_witness`**: the hypotheses hold at the centre `u = id`; **`p1olb_hemi_of_rep`**: they
  hold at the centres at the glued points of the nodal charts;
* **`p1olb_toAt`**: the local data `P1olAt` along a local isomorphism to the model.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable (C : P1ggCentre)

/-! ## 1. The derivatives of the evaluations -/

/-- `η ↦ ex(u(z), η(z))` on the section space. -/
def p1olbTr (z : S2) (x : C.W 0) : E3 := p1olX (C.u z) (p1olbEv C z x)

/-- The derivative of `T_z` at `x`. -/
def p1olbDe (z : S2) (x : C.W 0) : C.W 0 →L[ℝ] E3 :=
  ((incD (ncM_localAddition.ex ⟨C.u z, p1olbEv C z x⟩)).comp
    (ncM_localAddition.dex (C.u z) (p1olbEv C z x))).comp (p1olbEv C z)

theorem p1olbTr_smooth (z : S2) : ContDiff ℝ ∞ (p1olbTr C z) :=
  (p1olX_smooth (C.u z)).comp (p1olbEv C z).contDiff

theorem p1olbT_deriv (z : S2) (x : C.W 0) : HasFDerivAt (p1olbTr C z) (p1olbDe C z x) x :=
  (p1olX_deriv (C.u z) (p1olbEv C z x)).comp x (p1olbEv C z).hasFDerivAt

variable {C} (Γ : P1olbGg C) {x : C.W 0} (h : P1olbGd C x)

include h in
theorem p1olbDe_J (z : S2) (v : C.W 0) : p1olbDe C z x (p1olbJu C Γ x v) =
    crossL (p1olbTr C z x) (p1olbDe C z x v) := by
  rw [p1olbJu_of C Γ h]
  have h1 := p1olbJ_rep C h.1 h.2 Γ v z
  have e : p1olbEv C z x = p1olbEt C h.1 z := p1olbEt_ev C h.1 z
  have h2 : ncM_localAddition.dex (C.u z) (p1olbEv C z x)
      (p1olbEv C z (p1olbJ C h.1 h.2 Γ v)) =
      jStdMap (ncM_localAddition.ex ⟨C.u z, p1olbEv C z x⟩)
        (ncM_localAddition.dex (C.u z) (p1olbEv C z x) (p1olbEv C z v)) := by
    rw [e]
    exact p1ol_dex_J (η := fun _ => p1olbEt C h.1 z) (C.u z) h1
  change incD _ (ncM_localAddition.dex (C.u z) (p1olbEv C z x)
    (p1olbEv C z (p1olbJ C h.1 h.2 Γ v))) = _
  rw [h2]
  exact p1olb_incD_j _ _

include h in
theorem p1olbDe_inj {v v' : C.W 0} (hv : ∀ z, p1olbDe C z x v = p1olbDe C z x v') : v = v' := by
  refine p1olbEv_inj C fun z => ?_
  have h1 := p1olb_incD_inj _ (hv z)
  have e : p1olbEv C z x = p1olbEt C h.1 z := p1olbEt_ev C h.1 z
  have hu : IsUnit (S2DegLin.s2Cg jStd C.u (p1olbEt C h.1) z) :=
    S2DegLin.isUnit_s2Cg C.hu C.hA (p1olbEt_small C h.1 h.2) z
  have hi := p1ol_dex_inj (η := fun _ => p1olbEt C h.1 z) (C.u z) hu
  change ncM_localAddition.dex (C.u z) (p1olbEv C z x) (p1olbEv C z v) =
    ncM_localAddition.dex (C.u z) (p1olbEv C z x) (p1olbEv C z v') at h1
  rw [e] at h1
  exact hi h1

/-! ## 2. The chart over a ball -/

section Chart

variable (C) {R : ℝ} (hR : 0 < R)

/-- The points of `O` over the ball of radius `ρ` at `x₀`. -/
def p1olbV (R : ℝ) (x₀ : C.W 0) (ρ : ℝ) : Set (p1ggcO C.W R) := {x | x.down.1 ∈ ball x₀ ρ}

theorem p1olbV_open (x₀ : C.W 0) (ρ : ℝ) : IsOpen (p1olbV C R x₀ ρ) :=
  isOpen_ball.preimage (continuous_subtype_val.comp continuous_uliftDown)

/-- The chart `O → B_R`. -/
abbrev p1olbPs0 : MChart (p1ggcO C.W R) :=
  saURetractChart (p1ggc_isScRetract_ball C.W R) ⟨0, mem_ball_self hR⟩

theorem p1olbPs0_isChart : (p1ggcPoly C.W hR).IsChart (p1olbPs0 C hR) :=
  (p1ggcPoly C.W hR).isChart_of_mem (mem_singleton _)

/-- **The chart of `O` over the ball of radius `ρ` at `x₀`.** -/
def p1olbPs (x₀ : C.W 0) (ρ : ℝ) : MChart (p1ggcO C.W R) :=
  (p1olbPs0 C hR).restrict (subset_univ _) (p1olbV_open C (R := R) x₀ ρ)

theorem p1olbPs_isChart (x₀ : C.W 0) (ρ : ℝ) : (p1ggcPoly C.W hR).IsChart (p1olbPs C hR x₀ ρ) :=
  MPolyfold.IsChart.restrict _ (p1olbPs0_isChart C hR) _ _

variable {x₀ : C.W 0} {ρ : ℝ} (hb : ball x₀ ρ ⊆ ball (0 : C.W 0) R)

include hb in
theorem p1olbPs_O : (p1olbPs C hR x₀ ρ).model.O = ball x₀ ρ := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hu
    exact ⟨ULift.up ⟨u, hb hu⟩, hu, rfl⟩

include hb in
theorem p1olbPs_relOpen : IsRelOpenInQuadrant (p1olbPs C hR x₀ ρ).model.E
    (p1olbPs C hR x₀ ρ).model.C (p1olbPs C hR x₀ ρ).model.O := by
  rw [p1olbPs_O C hR hb]
  exact relOpen_of_isOpen isOpen_ball

include hb in
theorem p1olbPs_symm {u : C.W 0} (hu : u ∈ ball x₀ ρ) :
    ((p1olbPs C hR x₀ ρ).symm u).down.1 = u :=
  (p1olbPs C hR x₀ ρ).apply_symm_apply (by rw [p1olbPs_O C hR hb]; exact hu)

/-- The strong bundle chart over the ball. -/
def p1olbBc : StrongBundleChart (p1ggcPoly C.W hR) (p1olbP C.W (p1olbFb C) R) :=
  p1olbCh (p1olbFb C) (p1olbPs_isChart C hR x₀ ρ) (p1olbPs_relOpen C hR hb)

theorem p1olbBc_isChart : (p1olbBun C hR).IsChart (p1olbBc C hR hb) := p1olbCh_isChart _ _

theorem p1olbBc_U : (p1olbBc C hR hb).U = ball x₀ ρ := p1olbPs_O C hR hb

theorem p1olbBc_smooth {y : p1ggcO C.W R} (hs : y ∈ (p1ggcPoly C.W hR).smoothSet) :
    y.down.1 ∈ C.W.smooth :=
  (MPolyfold.mem_smoothSet_iff (p1olbPs0_isChart C hR) (mem_univ y)).1 hs

/-! ## 3. The operators over the ball -/

variable (G : GlueData C.A) (Γ : P1olbGg C) (hRr : R ≤ p1olbRad C)

include hRr hb in
theorem p1olbGd_of {u : C.W 0} (hu : u ∈ ball x₀ ρ) (hs : u ∈ C.W.smooth) : P1olbGd C u :=
  ⟨hs, lt_of_lt_of_le (mem_ball_zero_iff.1 (hb hu)) hRr⟩

theorem p1olb_contDiff_F : ContDiff ℝ ∞ (S2DegLin.s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) := by
  have h1 := S2DegLin.contDiff_levelMap_s2F jStd C.hu C.hA G C.δ C.h0 C.hmono 0
  rwa [funext (levelMap_zero _)] at h1

include hRr in
/-- **The operators `L_η` over the ball.** -/
theorem p1olb_local (hδ : 0 < C.δ 0) :
    ∃ D : P1olLocal (p1olbBc C hR hb) (p1olbSec C G (R := R)) x₀ ρ,
      D.J = p1olbJu C Γ ∧ D.I = fun _ => p1olbI C := by
  have hgd : ∀ u ∈ ball x₀ ρ, u ∈ C.W.smooth → P1olbGd C u :=
    fun u hu hs => p1olbGd_of C hb hRr hu hs
  have hseg : ∀ u₁ ∈ ball x₀ ρ, u₁ ∈ C.W.smooth → ∀ u₂ ∈ ball x₀ ρ, u₂ ∈ C.W.smooth →
      ∀ s : ℝ, P1olbGd C (u₁ + AffOrient.bet s • (u₂ - u₁)) := fun u₁ h₁ s₁ u₂ h₂ s₂ s =>
    hgd _ ((convex_ball x₀ ρ).add_smul_sub_mem h₁ h₂ (AffOrient.bet_mem s))
      (Submodule.add_mem _ s₁ (Submodule.smul_mem _ _ (Submodule.sub_mem _ s₂ s₁)))
  have hF := p1olb_contDiff_F C G
  refine ⟨{
    full := p1olbCh_full _ _
    ball_sub := (p1olbBc_U C hR hb).ge
    G := S2DegLin.s2F jStd C.hu C.hA G C.δ C.h0 C.hmono
    principal := fun u hu =>
      congrArg (S2DegLin.s2F jStd C.hu C.hA G C.δ C.h0 C.hmono) (p1olbPs_symm C hR hb hu)
    G' := fderiv ℝ (S2DegLin.s2F jStd C.hu C.hA G C.δ C.h0 C.hmono)
    deriv := fun u _ => (hF.differentiable (by simp) u).hasFDerivAt
    deriv_cont := (hF.continuous_fderiv (by simp)).continuousOn
    L := p1olbLu C Γ
    L_surj := fun u hu hs => by
      rw [p1olbLu_of C Γ (hgd u hu hs)]
      exact p1olbL_onto C _ _ Γ hδ
    L_eq := fun u hu hs => ?_
    J := p1olbJu C Γ
    J_sq := fun u hu hs v => by
      rw [p1olbJu_of C Γ (hgd u hu hs)]
      exact p1olbJ_sq C _ _ Γ v
    I := fun _ => p1olbI C
    I_sq := fun _ _ _ v => p1olbI_sq C v
    lin := fun u hu hs v => by
      rw [p1olbJu_of C Γ (hgd u hu hs), p1olbLu_of C Γ (hgd u hu hs)]
      exact p1olbL_J C _ _ Γ v
    L_seg := fun u₁ h₁ s₁ u₂ h₂ s₂ => p1olbL_seg Γ (hseg u₁ h₁ s₁ u₂ h₂ s₂) s₁ s₂
    J_seg := fun u₁ h₁ s₁ u₂ h₂ s₂ => p1olbJ_seg Γ (hseg u₁ h₁ s₁ u₂ h₂ s₂) s₁ s₂ }, rfl, rfl⟩
  have hg := hgd u hu hs
  obtain ⟨S, hS⟩ := p1olbL_scPlus C G hg.1 hg.2 Γ
  refine ⟨S, fun v => ?_⟩
  have hd := (S2DegLin.hasFDerivAt_s2F_at jStd C.hu C.hA G C.δ C.h0 C.hmono
    (p1olb_mem_ball C hg.2)).fderiv
  rw [p1olbLu_of C Γ hg]
  exact (hS v).trans (congrArg (fun T : C.W 0 →L[ℝ] (p1olbFb C) 0 =>
    T v + (p1olbFb C).toBase 1 (S 0 v)) hd.symm)

/-! ## 4. The evaluations in the chart -/

/-- **The derivative of `T_z`** at the smooth points of the ball. -/
theorem p1olb_ev (z : S2) (y : p1ggcO C.W R) (hy : y ∈ (p1olbBc C hR hb).φ.source)
    (hs : y ∈ (p1ggcPoly C.W hR).smoothSet) :
    P1olEv (chartPtOf (B := p1olbBun C hR) (p1olbBc C hR hb) (p1olbBc_isChart C hR hb) hy hs)
      (p1olbT C z) fun v => p1olbDe C z y.down.1 v.1 := by
  set p := chartPtOf (B := p1olbBun C hR) (p1olbBc C hR hb) (p1olbBc_isChart C hR hb) hy hs
  have hu0 : y.down.1 ∈ ball x₀ ρ := hy
  have hz0 : C.W.toBase 1 p.z = y.down.1 := p.toBase_z
  have hz : p.z ∈ C.W.lvlSet (ball x₀ ρ) 1 :=
    (congrArg (fun a => a ∈ ball x₀ ρ) hz0).mpr hu0
  have hW : IsRelOpenInQuadrant C.W univ (ball x₀ ρ) := relOpen_of_isOpen isOpen_ball
  have hsc : IsScSmooth (F := ScBanach.const E3) (ball x₀ ρ) (p1olbTr C z) :=
    IsScSmooth.of_contDiffOn_finiteDimensional hW.isScDomain (p1olbTr_smooth C z).contDiffOn
  have he : EqOn (p1olbTr C z)
      (fun u => p1olbT C z ((p1olbBc C hR hb).φ.symm (StrongRetr.r (p1olbBc C hR hb).R u)))
      (ball x₀ ρ) := fun u hu =>
    congrArg (p1olbTr C z) (p1olbPs_symm C hR hb hu).symm
  refine ⟨ball x₀ ρ, hW, (p1olbBc_U C hR hb).ge, hz, hsc.isSc1.congr he, fun v => ?_⟩
  have h1 := scDeriv_eq_of_hasFDerivAt hW (hsc.isSc1.congr he) (z := p.z) hz
    (D := p1olbDe C z y.down.1) (by
      have h2 : HasFDerivAt (fun u : C.W 0 =>
          p1olbT C z ((p1olbBc C hR hb).φ.symm (StrongRetr.r (p1olbBc C hR hb).R u)))
          (p1olbDe C z y.down.1) y.down.1 := by
        refine (p1olbT_deriv C z y.down.1).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hu0] with u hu
        exact (he hu).symm
      exact hz0 ▸ h2)
  exact congrArg (fun T : C.W 0 →L[ℝ] E3 => T v.1) h1.symm

end Chart

/-! ## 5. The local data -/

/-- **The local data at the smooth points of the model at a smooth centre** (`P1olbMain`): for a
centre `u = M_p ∘ G ∘ χ` with `χ` a holomorphic diffeomorphism and `G(z)` in the hemisphere of
`z`, `0 < δ₀` and a ball of radius at most `p1olbRad C`. -/
theorem p1olb_main : P1olbMain := by
  intro C G hδ hu R hR hRr x₀ hx₀ N hN hxN
  obtain ⟨Γ⟩ := p1olb_exists_gg C hu
  obtain ⟨N', hN', e⟩ := isOpen_induced_iff.1 (hN.preimage continuous_uliftUp)
  have hx1 : x₀.down.1 ∈ N' ∩ ball (0 : C.W 0) R := by
    refine ⟨?_, x₀.down.2⟩
    have h : x₀.down ∈ (Subtype.val ⁻¹' N' : Set (ball (0 : C.W 0) R)) := by
      rw [e]; exact hxN
    exact h
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hN'.inter isOpen_ball) _ hx1
  have hb : ball x₀.down.1 ρ ⊆ ball (0 : C.W 0) R := fun u hu => (hball hu).2
  obtain ⟨D, hDJ, hDI⟩ := p1olb_local C hR hb G Γ hRr hδ
  refine ⟨⟨p1olbBc C hR hb, p1olbBc_isChart C hR hb, mem_ball_self hρ, ρ, hρ, D,
    fun z u v => p1olbDe C z u v, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun z y hy hs _ => p1olb_ev C hR hb z y hy hs
  · exact fun y hy hs _ v v' h => p1olbDe_inj
      (p1olbGd_of C hb hRr (u := y.down.1) hy (p1olbBc_smooth C hR hs)) h
  · intro z y hy hs _ v
    rw [hDJ]
    exact p1olbDe_J (x := y.down.1) Γ (p1olbGd_of C hb hRr (u := y.down.1) hy
      (p1olbBc_smooth C hR hs)) z v
  · intro y hy hs _ v
    rw [hDI]
    rfl
  · intro y hy
    have h1 : y.down ∈ (Subtype.val ⁻¹' N' : Set (ball (0 : C.W 0) R)) :=
      (hball (show y.down.1 ∈ ball x₀.down.1 ρ from hy)).1
    rw [e] at h1
    exact h1

/-- **The hypotheses of `P1olbMain` hold at the centre `u = id`**, and `u = id` is represented at
the smooth point `0`. -/
theorem p1olb_witness (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    P1olbHemi (p1ggcStd δ h0 hmono) := by
  refine ⟨Diffeomorph.refl _ _ _, p1Std, fun y => ?_, fun y => ?_⟩
  · have h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) y =
        ContinuousLinearMap.id ℝ E2 := mfderiv_id
    rw [h]
    rfl
  · rw [p1cls_mobInv_std]
    have h : inner ℝ (y : E3) (y : E3) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    change 0 < inner ℝ (y : E3) (y : E3)
    rw [h]
    exact one_pos

/-- **The local data at `u = id`**, at the point `0` of a small ball (`0 < δ₀`). -/
theorem p1olb_main_id (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0)
    (G : GlueData (p1ggcStd δ h0 hmono).A) :
    ∃ (R : ℝ) (hR : 0 < R), Nonempty (P1olMd (p1olbBun (p1ggcStd δ h0 hmono) hR)
      (p1olbSec (p1ggcStd δ h0 hmono) G) (fun w v => crossL w v) (p1olbT (p1ggcStd δ h0 hmono))
      (p1olbJF (p1ggcStd δ h0 hmono)) (ULift.up ⟨0, mem_ball_self hR⟩)) := by
  have hR := p1olbRad_pos (p1ggcStd δ h0 hmono)
  refine ⟨_, hR, ?_⟩
  obtain ⟨M, -⟩ := p1olb_main (p1ggcStd δ h0 hmono) G hδ (p1olb_witness δ h0 hmono) hR le_rfl
    (ULift.up ⟨0, mem_ball_self hR⟩)
    ((MPolyfold.mem_smoothSet_iff (p1olbPs0_isChart _ hR) (mem_univ _)).2
      (Submodule.zero_mem _)) univ isOpen_univ (mem_univ _)
  exact ⟨M⟩

/-- **The section represents the Cauchy–Riemann operator**: at `x ∈ O` with continuous
representative `η`, `p1olbSec` is represented by `Γ(ex(u, η), u)⁻¹ ∂̄(ex(u, η))`. -/
theorem p1olbSec_rep (G : GlueData C.A) {R : ℝ} (hRr : R ≤ p1olbRad C) (x : p1ggcO C.W R)
    {η : Section E2 sphere3} (hc : IsContSection C.u η) (hr : IsRep η x.down.1.1) :
    IsFormRep (s2Fu jStd C.u η) (p1olbCo (p1olbSec C G x)).1 :=
  S2DegLin.s2F_rep_ball (J := jStd) (hu := C.hu) (hA := C.hA) (G := G) (δ := C.δ) (h0 := C.h0)
    (hmono := C.hmono) hc (x := x.down.1) (p1olb_mem_ball C ((p1ggc_lt x).trans_le hRr)) hr

/-- **The centres at the glued points**: if `α` is near `M_p ∘ χ` for a holomorphic `χ`
(`P1bvgNearAt`, `p1bvg_pt_N`, `p1bvg_pt_T`, `p1bvg_pt_C`) and is represented at the point `0` at
the centre `C`, then `P1olbHemi C`. -/
theorem p1olb_hemi_of_rep {d : ℝ} {α : StableMap omS2 3 3 d} (h : P1bvgNearAt α) {R : ℝ}
    (hR : 0 < R) (hr : p1ggcRep C R α (ULift.up ⟨0, mem_ball_self hR⟩)) : P1olbHemi C := by
  obtain ⟨χ, hχ, p, A', -, φ, hφ, -⟩ := h
  refine ⟨χ, p, hχ, fun y => ?_⟩
  have h1 := p1olbT_rep C hr y
  rw [p1olEvS_eq φ] at h1
  have h2 : p1olbT C y (ULift.up ⟨0, mem_ball_self hR⟩ : p1ggcO C.W R) = (C.u y : E3) := by
    have h3 : p1olbEv C y (0 : C.W 0) = 0 := map_zero _
    change ((ncM_localAddition.ex ⟨C.u y, p1olbEv C y (0 : C.W 0)⟩ : S2) : E3) = _
    rw [h3]
    exact congrArg Subtype.val (ncM_localAddition.ex_zero (C.u y))
  have h4 : α.u (φ.symm.φ y) = C.u y := Subtype.ext (h1.trans h2)
  have h5 := hφ y
  rw [← h4]
  exact h5

/-! ## 6. The local data at the points isomorphic to the model -/

section Pull

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}

/-- **The local data `P1olAt` along a local isomorphism to the model**: `Λ` is a local isomorphism
from the bundle `B` to `p1olbBun C hR` at the smooth point `x₀`, carrying the section `f`, the
functions `T_z` and the complex structures `J_x` of the fibres to those of the model. -/
theorem p1olb_toAt (C : P1ggCentre) (G : GlueData C.A) (hδ : 0 < C.δ 0) (hC : P1olbHemi C) {R : ℝ}
    (hR : 0 < R) (hRr : R ≤ p1olbRad C) {U : Set Obj} {U' : Set (p1ggcO C.W R)}
    (Λ : StrongBundle.LocalIso B (p1olbBun C hR) U U')
    {f : Obj → W} {T : S2 → Obj → E3} (J : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x}))
    (hf : EqOn f (Λ.Ψ ∘ p1olbSec C G ∘ Λ.ϕ) U) (hT : ∀ z, ∀ b ∈ U, T z b = p1olbT C z (Λ.ϕ b))
    (hJ : ∀ a ∈ U, ∀ (v : P ⁻¹' {a}) (w : p1olbP C.W (p1olbFb C) R ⁻¹' {Λ.ϕ a}),
      Λ.Φ v = w → Λ.Φ (J a v) = p1olbJF C _ w)
    {x₀ : Obj} (hx₀ : x₀ ∈ U) (hs : x₀ ∈ X.PObj.smoothSet) :
    Nonempty (P1olAt (B := B) (f := f) (fun w v => crossL w v) T (p1ohJKg B J) x₀) := by
  obtain ⟨M, hM⟩ := p1olb_main C G hδ hC hR hRr (Λ.ϕ x₀) ((Λ.mem_smoothSet_iff hx₀).1 hs) U' Λ.isOpen_U'
    (Λ.base.mapsTo hx₀)
  exact P1olMd.toAt Λ J Λ.isOpen_U hf (p1olbSec_isSection C G) hT hJ hx₀ M hM

end Pull

end GWMemoir
