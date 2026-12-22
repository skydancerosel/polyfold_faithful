import GWMemoir.P1Ori46
import GWMemoir.P1GlGl12
import GWMemoir.P1BunV10
import GWMemoir.LocAddMobIso
import GWMemoir.S2DegEtaIdx

/-!
# The strong bundle over the small sections at a smooth centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the section
spaces at smooth maps `u`), Theorem 1.11 = Theorem 4.6 (p. 101: the natural orientation), (4.2)
(p. 102), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Let `C` be a smooth centre (`P1ggCentre`): a smooth map `u : S² → S²` with an atlas and weights.
Over the ball `O = B_R ⊆ H^{3,δ₀}(S², u*TS²)`, the base `p1ggcO C.W R` of the charts of
`GWMemoir.P1GlGl4`, we take the trivial strong bundle with fibre the `(0,1)`-forms along `u`.
The domain `sphere3` is determined by its three marked points, so there is no condition on the
sections.

* `p1olbK`, `p1olbB`: the trivial strong bundle `O × F` over an M-polyfold; `p1olbCh`: its charts,
  with `p1olbCh_isChart`, `p1olbCh_principal`;
* `p1olbEv C z`: the evaluation `η ↦ η(z)`; `p1olbEv_eq`;
* `p1olbI C`: `ζ ↦ -ζ ∘ j = j ∘ ζ` on the fibre; `p1olbI_isRep`, `p1olbI_sq`;
* **`p1olbBun C hR`**, **`p1olbSec C G hR`** (`η ↦ Γ(ex(u, η), u)⁻¹ ∂̄ ex(u, η)`), **`p1olbT C`**
  (`T_z(η) = ex(u(z), η(z))`), **`p1olbJF C hR`**: the bundle, its section, the evaluations and
  the complex structures of the fibres; `p1olbT_rep`: `T_z` is the value of the stable map
  represented at `η`;
* `P1olbHemi C`: `M_p⁻¹ u(y)` lies in the hemisphere of `χ(y)` for a triple `p` and a holomorphic
  diffeomorphism `χ`;
* **`P1olbMain`**: the local data `P1olMd` exist at every smooth point of `O`, on charts with
  arbitrarily small domain.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The trivial strong bundle over a ball model -/

section Triv

variable (W F : ScBanach) (R : ℝ)

/-- The constant map `O → W₀` at `0`, `O = B_R`. -/
def p1olbF : p1ggcO W R → (univ : Set (W 0)) := fun _ => lmPt

/-- The total space `{(q, (0, v))} ≅ O × F₀`. -/
abbrev p1olbK : Type 1 :=
  pullbackSpace (LocalBundle.proj (U := (univ : Set (W 0))) (F := F)) (p1olbF W R)

instance p1olbK_paracompact : ParacompactSpace (p1olbK W F R) := by
  by_cases hR : 0 < R
  · exact (iaBundle W F).paracompactSpace_pullback (p1ggcPoly W hR) (p1olbF W R)
  · haveI : IsEmpty (p1olbK W F R) := ⟨fun q => hR (lt_of_le_of_lt (norm_nonneg _)
      (p1ggc_lt q.1.1))⟩
    exact ⟨fun α s _ _ => ⟨α, s, fun a => by
      rw [Set.eq_empty_of_isEmpty (s a)]; exact isOpen_empty,
      by ext x; exact isEmptyElim x, fun x => isEmptyElim x, fun a => ⟨a, subset_rfl⟩⟩⟩

/-- The projection. -/
abbrev p1olbP : p1olbK W F R → p1ggcO W R :=
  pullbackProj (LocalBundle.proj (U := (univ : Set (W 0))) (F := F)) (p1olbF W R)

variable {R}

theorem p1olb_smooth_f (hR : 0 < R) :
    (p1ggcPoly W hR).IsScSmoothMap (LocalBundle.basePolyfold
      (relOpen_of_isOpen (E := W) isOpen_univ) (lmPt (E := W))) (p1olbF W R) :=
  MPolyfold.isScSmoothMap_const ((LocalBundle.mem_smoothSet_iff _ _).2
    ((ScScale.mem_smooth_iff _).2 fun _ => ⟨0, map_zero _⟩))

/-- **The trivial strong bundle `O × F → O`.** -/
def p1olbB (hR : 0 < R) : StrongBundle (p1ggcPoly W hR) (p1olbP W F R) :=
  (iaBundle W F).pullback (p1olb_smooth_f W hR)

variable {W F}

/-- The point `v ∈ F₀` over `q`. -/
def p1olbMk (q : p1ggcO W R) (v : F 0) : p1olbK W F R := ⟨(q, (lmPt, v)), rfl⟩

/-- The `F₀`-coordinate of a point of the total space. -/
def p1olbCo (k : p1olbK W F R) : F 0 := k.1.2.2

theorem p1olbMk_co (k : p1olbK W F R) : p1olbMk k.1.1 (p1olbCo k) = k :=
  Subtype.ext (Prod.ext rfl (Prod.ext (show lmPt = k.1.2.1 from k.2.symm) rfl))

theorem p1olbCo_mk (q : p1ggcO W R) (v : F 0) : p1olbCo (p1olbMk q v) = v := rfl

theorem p1olbK_ext {k k' : p1olbK W F R} (h : k.1.1 = k'.1.1) (h' : p1olbCo k = p1olbCo k') :
    k = k' := by
  rw [← p1olbMk_co k, ← p1olbMk_co k', h, h']

variable (W F) in
/-- The chart of `O × F` over a chart `ψ` of `O` with relatively open model. -/
def p1olbChD {hR : 0 < R} (ψ : MChart (p1ggcO W R)) (hψ : (p1ggcPoly W hR).IsChart ψ)
    (hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O) :
    PullbackChartData (LocalBundle.basePolyfold (relOpen_of_isOpen (E := W) isOpen_univ)
      (lmPt (E := W))) (LocalBundle.proj (U := (univ : Set (W 0))) (F := F)) (p1ggcPoly W hR)
        (p1olbF W R) where
  c := LocalBundle.chart (relOpen_of_isOpen isOpen_univ) lmPt
  ψ := ψ
  isChart := hψ
  mapsTo _ _ := mem_univ _
  RZ := ScRetraction.id hO
  RZ_retract := image_id _
  smooth := by
    have hsm := (p1olb_smooth_f W hR).smooth ψ
      (LocalBundle.chart (F := F) (relOpen_of_isOpen (E := W) isOpen_univ) lmPt).φ hψ
      (LocalBundle.chart (F := F) (relOpen_of_isOpen (E := W) isOpen_univ) lmPt).isChart
      ψ.source ψ.isOpen_source (fun z hz => ⟨mem_univ _, hz⟩) (fun _ _ => mem_univ _)
    rwa [ψ.image_source] at hsm

variable {ψ : MChart (p1ggcO W R)}

variable (F) in
/-- **The strong bundle chart of `O × F` over `ψ`**, `(q, v) ↦ (ψ q, v)`. -/
def p1olbCh {hR : 0 < R} (hψ : (p1ggcPoly W hR).IsChart ψ)
    (hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O) :
    StrongBundleChart (p1ggcPoly W hR) (p1olbP W F R) :=
  (p1olbChD W F ψ hψ hO).toChart (p1olbMk (ULift.up ⟨0, mem_ball_self hR⟩) 0)

variable {hR : 0 < R} (hψ : (p1ggcPoly W hR).IsChart ψ)
  (hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O)

theorem p1olbCh_isChart : (p1olbB W F hR).IsChart (p1olbCh F hψ hO) :=
  (p1olbB W F hR).isChart_of_mem ⟨p1olbChD W F ψ hψ hO, _, mem_singleton _, rfl⟩

theorem p1olbCh_principal (k : p1ggcO W R → F 0) (v : ψ.model.E 0) :
    (p1olbCh F hψ hO).principal (fun q => p1olbMk q (k q)) v = k (ψ.symm v) := rfl

theorem p1olbCh_full : P1olFull (p1olbCh F hψ hO) := fun _ _ _ => rfl

theorem p1olbCh_apply (k : p1olbK W F R) :
    ((p1olbCh F hψ hO).toPartialEquiv k).2 = p1olbCo k := rfl

end Triv

/-! ## 2. Evaluations of the sections at a centre -/

section Ev

variable (C : P1ggCentre)

theorem p1olb_norm_le (y : S2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (η : Section E2 sphere3)
    (v : (blocks C.A C.δ C.h0 C.hmono) 0), IsContSection C.u η → IsRep η v → ‖η y‖ ≤ K * ‖v‖ := by
  rcases C.A.cover y with ⟨j, q, hq, hyq⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl C.A).elim j
  set T := tangentCoordChange 𝓘(ℝ, E2) (C.u (C.A.center j)) (C.u y) (C.u y)
  refine ⟨‖T‖ * S2DegLin.s2SupK C.hu C.A C.hA,
    mul_nonneg (norm_nonneg _) (S2DegLin.s2SupK_nonneg C.hu C.A C.hA), fun η v hc hr => ?_⟩
  have hqK : q ∈ KP := by
    show q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 3 / 16
    linarith
  have hb := S2DegLin.s2_sup_bound C.hu C.hA hc hr j hqK
  have hyj : C.u y ∈ (extChartAt 𝓘(ℝ, E2) (C.u (C.A.center j))).source := by
    rw [hyq]; exact C.hA j q hqK
  have hsj : S2DegLin.s2C C.u (C.A.center j) η (sphere3.place (C.A.center j) (C.A.ε j) q) =
      tangentCoordChange 𝓘(ℝ, E2) (C.u y) (C.u (C.A.center j)) (C.u y) (η y) := by
    rw [hyq]; rfl
  have hcomp := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := C.u y)
    (x := C.u (C.A.center j)) (y := C.u y) (z := C.u y) (v := η y)
    ⟨⟨mem_extChartAt_source _, hyj⟩, mem_extChartAt_source _⟩
  rw [tangentCoordChange_self (mem_extChartAt_source _)] at hcomp
  have e : η y = T (S2DegLin.s2C C.u (C.A.center j) η
      (sphere3.place (C.A.center j) (C.A.ε j) q)) := by
    rw [hsj]; exact hcomp.symm
  rw [e, mul_assoc]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

/-- **The continuous representative is unique.** -/
theorem p1olb_rep_eq {η η' : Section E2 sphere3} {v : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hc : IsContSection C.u η) (hr : IsRep η v) (hc' : IsContSection C.u η')
    (hr' : IsRep η' v) : η = η' := p1g10_rep_eq C.hu C.hA hc hr hc' hr'

/-- The continuous section represented by `x`. -/
def p1olbSn (x : C.W 0) : Section E2 sphere3 :=
  (S2DegLin.s2_exists_rep C.hu C.hA C.δ C.h0 C.hmono x).choose

theorem p1olbSn_spec (x : C.W 0) : IsContSection C.u (p1olbSn C x) ∧ IsRep (p1olbSn C x) x.1 :=
  (S2DegLin.s2_exists_rep C.hu C.hA C.δ C.h0 C.hmono x).choose_spec

theorem p1olbSn_eq {x : C.W 0} {η : Section E2 sphere3} (hc : IsContSection C.u η)
    (hr : IsRep η x.1) : p1olbSn C x = η :=
  p1olb_rep_eq C (p1olbSn_spec C x).1 (p1olbSn_spec C x).2 hc hr

theorem p1olbSn_add (x x' : C.W 0) : p1olbSn C (x + x') = p1olbSn C x + p1olbSn C x' :=
  p1olb_rep_eq C (p1olbSn_spec C (x + x')).1 (p1olbSn_spec C (x + x')).2
    ((p1olbSn_spec C x).1.add (p1olbSn_spec C x').1)
    ((p1olbSn_spec C x).2.add (p1olbSn_spec C x').2)

theorem p1olbSn_smul (c : ℝ) (x : C.W 0) : p1olbSn C (c • x) = c • p1olbSn C x :=
  p1olb_rep_eq C (p1olbSn_spec C (c • x)).1 (p1olbSn_spec C (c • x)).2
    ((p1olbSn_spec C x).1.smul c) ((p1olbSn_spec C x).2.smul c)

/-- **The evaluation `η ↦ η(y)`** on the section space at `C`. -/
def p1olbEv (y : S2) : C.W 0 →L[ℝ] E2 :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun x => p1olbSn C x y
      map_add' := fun x x' => congrFun (p1olbSn_add C x x') y
      map_smul' := fun c x => congrFun (p1olbSn_smul C c x) y }
    (by
      obtain ⟨K, -, hK⟩ := p1olb_norm_le C y
      exact ⟨K, fun x => hK _ _ (p1olbSn_spec C x).1 (p1olbSn_spec C x).2⟩)

theorem p1olbEv_apply (y : S2) (x : C.W 0) : p1olbEv C y x = p1olbSn C x y := rfl

/-- The value at `y` of any continuous section represented by `x`. -/
theorem p1olbEv_eq {x : C.W 0} {η : Section E2 sphere3} (hc : IsContSection C.u η)
    (hr : IsRep η x.1) (y : S2) : p1olbEv C y x = η y := by
  rw [p1olbEv_apply, p1olbSn_eq C hc hr]

theorem p1olbEv_inj {x x' : C.W 0} (h : ∀ y, p1olbEv C y x = p1olbEv C y x') : x = x' := by
  have k : p1olbSn C x = p1olbSn C x' := funext h
  have k1 := (p1olbSn_spec C x).2
  rw [k] at k1
  exact Subtype.ext (isRep_unique rfl k1 (p1olbSn_spec C x').2)

end Ev

/-! ## 3. The complex structure of the fibre -/

section Fib

variable (C : P1ggCentre)

/-- **The fibre**: the `(0,1)`-forms along `u`, of class `(2, δ₀)`. -/
abbrev p1olbFb : ScBanach := S2DegLin.s2FibSc jStd C.hu C.hA C.δ C.h0 C.hmono

variable {u : sphere3.S → S2} {A : SectionAtlas (E := E2) sphere3 u} (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable (A) in
/-- The coefficients of `j` in the disc chart `i`. -/
def p1olbC (i : Fin A.nd) (d d' : Fin 2) : ℝ := p1ordM (A.center i) (EuclideanSpace.single d 1) d'

/-- `ζ ↦ ζ ∘ j` on the fibre blocks. -/
def p1olbJ0 : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  (ContinuousLinearMap.pi fun o : Ix A =>
    p1olbC A o.1 o.2.1 0 •
        (ContinuousLinearMap.proj ((o.1, 0, o.2.2) : Ix A)).comp
          (ContinuousLinearMap.fst ℝ _ _) +
      p1olbC A o.1 o.2.1 1 •
        (ContinuousLinearMap.proj ((o.1, 1, o.2.2) : Ix A)).comp
          (ContinuousLinearMap.fst ℝ _ _)).prod 0

theorem p1olbJ0_disc (v : (fibreBlocks A δ h0 hmono) 0) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) :
    fDiscBlock (p1olbJ0 δ h0 hmono v) i d k =
      p1olbC A i d 0 • fDiscBlock v i 0 k + p1olbC A i d 1 • fDiscBlock v i 1 k := rfl

theorem p1olb_formAt_j (ξ : Form E2 sphere3) {z y : S2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    formAt u z (fun y => (ξ y).comp (sphere3.j.J y)) y = (formAt u z ξ y).comp (p1ordM z) := by
  rw [← p1ord_qJMat_eq hy]
  ext1 w
  simp only [formAt, qJMat, ContinuousLinearMap.comp_apply]
  congr 2
  have h := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := y) (x := z) (y := y) (z := y)
    (v := jStd.J y (tangentCoordChange 𝓘(ℝ, E2) z y y w))
    ⟨⟨mem_extChartAt_source _, hy⟩, mem_extChartAt_source _⟩
  exact (h.trans (tangentCoordChange_self (mem_extChartAt_source _))).symm

theorem p1olbJ0_isRep {ξ : Form E2 sphere3} {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : IsFormRep ξ v) :
    IsFormRep (fun y => (ξ y).comp (sphere3.j.J y)) (p1olbJ0 δ h0 hmono v) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  rw [p1olbJ0_disc]
  filter_upwards [val_add_ae (p1olbC A i d 0 • fDiscBlock v i 0 k)
      (p1olbC A i d 1 • fDiscBlock v i 1 k), val_smul_ae (p1olbC A i d 0) (fDiscBlock v i 0 k),
    val_smul_ae (p1olbC A i d 1) (fDiscBlock v i 1 k), hv.1 i 0 k, hv.1 i 1 k]
    with p h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  simp only [smul_eq_mul]
  rw [h4, h5]
  simp only [formDiscRep]
  by_cases hc : discCut p = 0
  · simp [hc]
  have hy : sphere3.discPt (A.center i) (A.ε i) p ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source :=
    discPt_mem_source sphere3_chartsOnto _ _ _
  rw [show formAt u (A.center i) (fun y => (ξ y).comp (sphere3.j.J y))
      (sphere3.discPt (A.center i) (A.ε i) p) = _ from p1olb_formAt_j ξ hy,
    ContinuousLinearMap.comp_apply,
    p1ord_vec (p1ordM (A.center i) (EuclideanSpace.single d 1))]
  simp only [map_add, map_smul, smul_eq_mul, p1olbC]
  ring

theorem p1olb_anti_j {ξ : Form E2 sphere3} (h : IsAntiOff jStd sphere3 u ξ) :
    IsAntiOff jStd sphere3 u (fun y => (ξ y).comp (sphere3.j.J y)) := by
  intro x hx
  have h' := h x hx
  rw [NodalSurface.mem_antiLinearForms] at h' ⊢
  intro w
  have hj := congrArg (fun L : E2 →L[ℝ] E2 => L w) (sphere3.j.sq x)
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply] at hj ⊢
  rw [h', hj, map_neg]

theorem p1olbJ0_mem (hu : Continuous u) {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    p1olbJ0 δ h0 hmono v ∈ fibreSpace jStd A δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at hv ⊢
  obtain ⟨ξ, ha, hr⟩ := hv
  exact ⟨_, p1olb_anti_j ha, p1olbJ0_isRep δ h0 hmono hr⟩

/-- **The complex structure `ζ ↦ -ζ ∘ j = j ∘ ζ` of the fibre.** -/
def p1olbI : (p1olbFb C) 0 →L[ℝ] (p1olbFb C) 0 :=
  -((p1olbJ0 C.δ C.h0 C.hmono).comp
    ((fibreBlocks C.A C.δ C.h0 C.hmono).levelSub (fibreSpace jStd C.A C.δ C.h0 C.hmono)
      0).subtypeL).codRestrict _ fun x => p1olbJ0_mem C.δ C.h0 C.hmono C.hu.continuous x.2

/-- **`p1olbI` represents `-ζ ∘ j`.** -/
theorem p1olbI_isRep {ζ : Form E2 sphere3} {w : (p1olbFb C) 0} (h : IsFormRep ζ w.1) :
    IsFormRep (fun y => -(ζ y).comp (sphere3.j.J y)) (p1olbI C w).1 := by
  have h1 := (p1olbJ0_isRep C.δ C.h0 C.hmono h).smul (-1)
  have e1 : ((-1 : ℝ) • (fun y => (ζ y).comp (sphere3.j.J y)) : Form E2 sphere3) =
      fun y => -(ζ y).comp (sphere3.j.J y) := funext fun y => neg_one_smul ℝ _
  have e2 : (p1olbI C w).1 = (-1 : ℝ) • p1olbJ0 C.δ C.h0 C.hmono w.1 :=
    (neg_one_smul ℝ _).symm
  rw [e2, ← e1]
  exact h1

theorem p1olb_exists_form (w : (p1olbFb C) 0) :
    ∃ ζ : Form E2 sphere3, IsAntiOff jStd sphere3 C.u ζ ∧ IsFormRep ζ w.1 := by
  have h : ∀ v ∈ fibreSpace jStd C.A C.δ C.h0 C.hmono,
      ∃ ζ : Form E2 sphere3, IsAntiOff jStd sphere3 C.u ζ ∧ IsFormRep ζ v := fun v hv => by
    rw [fibreSpace_eq_formsSub] at hv
    exact hv
  exact h w.1 w.2

theorem p1olbI_sq (w : (p1olbFb C) 0) : p1olbI C (p1olbI C w) = -w := by
  obtain ⟨ζ, -, hr⟩ := p1olb_exists_form C w
  have h2 := p1olbI_isRep C (p1olbI_isRep C hr)
  have e : (fun y => -(-(ζ y).comp (sphere3.j.J y)).comp (sphere3.j.J y)) =
      ((-1 : ℝ) • ζ : Form E2 sphere3) := by
    funext y
    rw [ContinuousLinearMap.neg_comp, neg_neg, ContinuousLinearMap.comp_assoc, sphere3.j.sq y]
    ext w; simp
  rw [e] at h2
  exact Subtype.ext ((h2.unique (hr.smul (-1))).trans (neg_one_smul ℝ _))

end Fib

/-! ## 4. The bundle at a centre -/

section Cen

variable (C : P1ggCentre) (G : GlueData C.A) {R : ℝ} (hR : 0 < R)

/-- **The strong bundle over `O = B_R ⊆ H^{3,δ₀}(S², u*TS²)`** with fibre the `(0,1)`-forms
along `u`. -/
abbrev p1olbBun : StrongBundle (p1ggcPoly C.W hR) (p1olbP C.W (p1olbFb C) R) :=
  p1olbB C.W (p1olbFb C) hR

/-- **The section** `η ↦ Γ(ex(u, η), u)⁻¹ ∂̄(ex(u, η))` (`S2DegLin.s2F_rep_ball`). -/
def p1olbSec (x : p1ggcO C.W R) : p1olbK C.W (p1olbFb C) R :=
  p1olbMk x (S2DegLin.s2F jStd C.hu C.hA G C.δ C.h0 C.hmono x.down.1)

theorem p1olbSec_isSection : IsSection (p1olbP C.W (p1olbFb C) R) (p1olbSec C G) := fun _ => rfl

/-- **The evaluations** `T_z(η) = ex(u(z), η(z))`, in `ℝ³`. -/
def p1olbT (z : S2) (x : p1ggcO C.W R) : E3 :=
  ((ncM_localAddition.ex ⟨C.u z, p1olbEv C z x.down.1⟩ : S2) : E3)

/-- **`T_z(η)` is the value at `z` of the stable map represented at `η`.** -/
theorem p1olbT_rep {d : ℝ} {α : StableMap omS2 3 3 d} {x : p1ggcO C.W R} (h : p1ggcRep C R α x)
    (z : S2) : p1olEvS α z = p1olbT C z x := by
  obtain ⟨⟨η, hc, hr⟩, φ, hφ⟩ := h
  have h1 := hφ η hc hr (φ.symm.φ z)
  rw [show φ.φ (φ.symm.φ z) = z from φ.φ.apply_symm_apply z] at h1
  rw [p1olEvS_eq φ, ← h1, p1olbT, p1olbEv_eq C hc hr]

/-- **The complex structures `ζ ↦ -ζ ∘ j` of the fibres.** -/
def p1olbJF (x : p1ggcO C.W R) (v : p1olbP C.W (p1olbFb C) R ⁻¹' {x}) :
    p1olbP C.W (p1olbFb C) R ⁻¹' {x} :=
  ⟨p1olbMk x (p1olbI C (p1olbCo v.1)), rfl⟩

theorem p1olbJF_co (x : p1ggcO C.W R) (v : p1olbP C.W (p1olbFb C) R ⁻¹' {x}) :
    p1olbCo (p1olbJF C x v).1 = p1olbI C (p1olbCo v.1) := rfl

/-- **`u = M_p ∘ G ∘ χ` with `χ` a holomorphic diffeomorphism of `S²` and `G(z)` in the hemisphere
of `z`.**  This holds for the maps of the glued points of the nodal charts. -/
def P1olbHemi : Prop :=
  ∃ (χ : S2D) (p : p1Conf3), P1BvgHol χ ∧ ∀ y, p1MobInv p (C.u y) ∈ ncM_hemi (χ y)

/-- The radius up to which the local data are given. -/
def p1olbRad : ℝ := S2DegLin.s2EtaRad jStd C.hu C.hA

theorem p1olbRad_pos : 0 < p1olbRad C := S2DegLin.s2EtaRad_pos jStd C.hu C.hA

end Cen

/-- **The local data at the smooth points of the model at a smooth centre**, on charts whose domain
lies in a given neighbourhood. -/
def P1olbMain : Prop :=
  ∀ (C : P1ggCentre) (G : GlueData C.A), 0 < C.δ 0 → P1olbHemi C →
    ∀ {R : ℝ} (hR : 0 < R), R ≤ p1olbRad C →
      ∀ x₀ : p1ggcO C.W R, x₀ ∈ (p1ggcPoly C.W hR).smoothSet →
        ∀ N : Set (p1ggcO C.W R), IsOpen N → x₀ ∈ N →
          ∃ M : P1olMd (p1olbBun C hR) (p1olbSec C G) (fun w v => crossL w v) (p1olbT C)
            (p1olbJF C) x₀, M.c.φ.source ⊆ N

end GWMemoir
