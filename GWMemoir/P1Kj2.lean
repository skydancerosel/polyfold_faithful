import GWMemoir.P1Kj1
import GWMemoir.P1Hk1
import GWMemoir.P1WId4
import GWMemoir.P1NGluReg

/-!
# The exponential map at a smooth centre, read along the centre of a nodal chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6 and 3.9
(pp. 65–68), one component of the domain.  Let `u` be a smooth map of the component, `exp` a local
addition of `S²`, affine in a chart `ψ` at the nodal value (Definition 3.6 (3)), and `Θ_y` a smooth
frame `T_{b(y)}S² → T_{u(y)}S²` along the component, `b` the centre of our chart; near a nodal point
`Θ_y` is the identity in the charts `φ` (at `e₂`) and `ψ`.  With a base section `e` along `b`, small
and smooth, with `φ(ex_b(e)) = ψ(u) - κ` near the nodal point, put

  `F_y(z) = exp_{u(y)}(Θ_y(ex_{b(y)}⁻¹(z) - e(y)))`.

Then `exp_u(Θη) = F(ex_b(η + e))`, and near the nodal point `F_y = ψ⁻¹(φ + κ)` does not depend on
`y`: the glueing of `ex_b(η + e)` in the chart `φ` is the glueing of `exp_u(Θη)` in the chart `ψ`.

* `P1kjCmp`: the data on one component; `P1kjCmp.F_smooth`, `P1kjCmp.F_ex`, `P1kjCmp.F_inj`,
  **`P1kjCmp.F_near`**;
* **`P1kjCmp.maps`**: for a twist `t`, smooth and constant near the nodal points, global smooth
  families `G`, `G'` with `t_y G_y = F_y` near the graph of `c = ex_b(e)`, inverse to each other
  there, each of which is one explicit map near a nodal point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Bundle

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Points of the tangent bundle and the inverse of `ex` -/

section Tot

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- **A tangent vector given by a vector of `ℝ³`** depends smoothly on the foot point and the
vector. -/
theorem p1kj_tot {q : M → S2} {W : M → E3} {x : M} (hq : ContMDiffAt IM 𝐈 ∞ q x)
    (hW : ContMDiffAt IM 𝓘(ℝ, E3) ∞ W x) : ContMDiffAt IM (𝐈.tangent) ∞
      (fun y => (⟨q y, retrD (q y) (W y)⟩ : TangentBundle 𝐈 S2)) x := by
  have hUo : IsOpen {y : E3 | y ≠ 0} := isOpen_ne
  have hs : ContMDiffOn 𝓘(ℝ, E3) 𝐈 ∞ retr {y : E3 | y ≠ 0} := fun y hy => by
    have : ContMDiffAt 𝓘(ℝ, E3) 𝐈 ∞ (fun y : U0 => retr y) ⟨y, hy⟩ := by
      refine (contMDiff_retrU ⟨y, hy⟩).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      change retr y = retrU y
      have hy : (y : E3) ≠ 0 := y.2
      rw [retr, dif_pos hy]
    exact (contMDiffAt_subtype_iff.1 this).contMDiffWithinAt
  have ht := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hUo.uniqueMDiffOn
  have hqx : ((q x : S2) : E3) ≠ 0 := ne_zero_of_mem_unit_sphere (q x)
  set p : M → TangentBundle 𝓘(ℝ, E3) E3 := fun y => ⟨(q y : E3), W y⟩ with hp
  have hpo : IsOpen (Bundle.TotalSpace.proj ⁻¹' {y : E3 | y ≠ 0} : Set (TangentBundle 𝓘(ℝ, E3) E3)) :=
    hUo.preimage (FiberBundle.continuous_proj E3 _)
  have hps : ContMDiffAt IM (𝓘(ℝ, E3).tangent) ∞ p x := by
    rw [contMDiffAt_totalSpace]
    refine ⟨(contMDiff_coe_sphere (m := ∞) (n := 2) (q x)).comp x hq, ?_⟩
    simpa [hp] using hW
  have h1 := (ht.contMDiffAt (hpo.mem_nhds (show p x ∈ _ from hqx))).comp x hps
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  have hy : ((q y : S2) : E3) ≠ 0 := ne_zero_of_mem_unit_sphere (q y)
  change _ = (⟨retr (q y : E3), mfderivWithin 𝓘(ℝ, E3) 𝐈 retr {y : E3 | y ≠ 0} (q y : E3) (W y)⟩ :
    TangentBundle 𝐈 S2)
  rw [mfderivWithin_of_isOpen hUo hy]
  have key : ∀ r : S2, r = q y → (⟨q y, retrD (q y) (W y)⟩ : TangentBundle 𝐈 S2) =
      ⟨r, mfderiv 𝓘(ℝ, E3) 𝐈 retr (q y : E3) (W y)⟩ := by
    rintro r rfl; rfl
  exact key _ (retr_coe (q y))

end Tot

lemma p1kj_chart_e2 : φ₂ (pt 2 : S2) = 0 := p1ng_phi_pt2

lemma p1kj_inv_smooth {q z : S2} (hz : z ∈ p1NLocImg q) :
    ContMDiffAt 𝐈 𝐈 ∞ (p1NLocInv q) z := by
  have h1 : ContMDiffAt 𝐈 𝓘(ℝ, E3 × E3) ∞ (fun w : S2 => ((q : E3), (w : E3))) z :=
    contMDiffAt_const.prodMk_space (contMDiff_coe_sphere (m := ∞) (n := 2) z)
  have h2 : ContMDiffAt 𝐈 𝓘(ℝ, E3) ∞ (fun w : S2 => p1hk1V ((q : E3), (w : E3))) z :=
    ContMDiffAt.comp (g := p1hk1V) z (p1hk1V_smooth hz).contMDiffAt h1
  exact ContMDiffAt.comp (g := fun v : E3 => (retrD q v : E2)) z
    (retrD q).contDiff.contDiffAt.contMDiffAt h2

lemma p1kj_isOpen_img (q : S2) : IsOpen (p1NLocImg q) :=
  p1hi_isOpen_dom.preimage (continuous_const.prodMk continuous_id)

lemma p1kj_inv_inj {q z : S2} (hz : z ∈ p1NLocImg q) :
    Injective (mfderiv 𝐈 𝐈 (p1NLocInv q) z) := by
  have h1 : MDifferentiableAt 𝐈 𝐈 (p1NLocInv q) z :=
    (p1kj_inv_smooth hz).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝐈 𝐈 (fun v : E2 => p1NLoc.ex ⟨q, v⟩) (p1NLocInv q z) := by
    have h3 : ContMDiffAt 𝐈 (𝐈.tangent) ∞ (fun v : E2 => (⟨q, retrD q (incD q v)⟩ :
        TangentBundle 𝐈 S2)) (p1NLocInv q z) :=
      p1kj_tot contMDiffAt_const (incD q).contDiff.contDiffAt.contMDiffAt
    have h4 := (contMDiff_p1NLocEx _).comp _ h3
    refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).mdifferentiableAt (by simp)
    change p1NLocEx ⟨q, v⟩ = p1NLocEx ⟨q, retrD q (incD q v)⟩
    rw [retrD_incD]
  have h3 := mfderiv_comp (I' := 𝐈) z h2 h1
  have h4 : ((fun v : E2 => p1NLoc.ex ⟨q, v⟩) ∘ p1NLocInv q) =ᶠ[𝓝 z] id := by
    filter_upwards [(p1kj_isOpen_img q).mem_nhds hz] with w hw using p1NLoc_ex_inv hw
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  intro v w hvw
  have h5 := fun v => congrArg (fun L : TangentSpace 𝐈 z →L[ℝ] TangentSpace 𝐈 z => L v) h3
  have hv := h5 v
  have hw := h5 w
  change v = mfderiv 𝐈 𝐈 (fun v : E2 => p1NLoc.ex ⟨q, v⟩) (p1NLocInv q z)
    (mfderiv 𝐈 𝐈 (p1NLocInv q) z v) at hv
  change w = mfderiv 𝐈 𝐈 (fun v : E2 => p1NLoc.ex ⟨q, v⟩) (p1NLocInv q z)
    (mfderiv 𝐈 𝐈 (p1NLocInv q) z w) at hw
  rw [hv, hw, hvw]

/-! ## 2. The data on one component -/

/-- **`L` is affine in the chart `ψ`** near the centre of `ψ`: `ψ(ex(p, V)) = ψ(p) + Tψ(p)V` for
small `ψ(p)` and `Tψ(p)V` (Definition 3.6 (3), where the bounds are `2`). -/
def P1kjAff (L : LocalAddition E2 S2) (ψ : OpenPartialHomeomorph S2 E2) : Prop :=
  ∃ r > 0, ∀ p ∈ ψ.source, ‖ψ p‖ < r → ∀ V : E2, ‖(mfderiv 𝐈 𝐈 ψ p V : E2)‖ < r →
    L.ex ⟨p, V⟩ ∈ ψ.source ∧ ψ (L.ex ⟨p, V⟩) = ψ p + (show E2 from mfderiv 𝐈 𝐈 ψ p V)

lemma p1kjAff_of {L : LocalAddition E2 S2} {ψ : OpenPartialHomeomorph S2 E2}
    (h : L.IsAffineIn ψ) : P1kjAff L ψ :=
  ⟨2, two_pos, fun p hp hp2 V hV => h p hp hp2 V hV.le⟩

/-- **The data of the memoir's chart on one component**: `b` the centre of our chart, `u` the smooth
centre of the memoir, `Θ` the frame, `e` the base section, `P` the nodal points, `ψ_p` the chart at
the nodal value, `κ_p` a constant. -/
structure P1kjCmp (L : LocalAddition E2 S2) (b u : S2 → S2) (Θ : S2 → E2 →L[ℝ] E2) (e : S2 → E2)
    (P : Finset S2) (ψ : S2 → OpenPartialHomeomorph S2 E2) (κ : S2 → E2) : Prop where
  b_smooth : ContMDiff 𝐈 𝐈 ∞ b
  u_smooth : ContMDiff 𝐈 𝐈 ∞ u
  frame_smooth : ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y => p1wiHat (b y) (u y) (Θ y)
  frame_inj : ∀ y, Injective (Θ y)
  sec_smooth : ContMDiff 𝐈 𝓘(ℝ, E3) ∞ fun y => incD (b y) (e y)
  node : ∀ p ∈ P, b p = pt 2
  chart : ∀ p ∈ P, u p ∈ (ψ p).source ∧ ψ p (u p) = 0
  affine : ∀ p ∈ P, P1kjAff L (ψ p)
  near : ∀ p ∈ P, ∀ᶠ y in 𝓝 p,
    (∀ v : E2, (mfderiv 𝐈 𝐈 (ψ p) (u y) (Θ y v) : E2) =
      tangentCoordChange 𝐈 (b y) (pt 2 : S2) (b y) v) ∧
    φ₂ (p1NLoc.ex ⟨b y, e y⟩) = ψ p (u y) - κ p

variable {L : LocalAddition E2 S2} {b u : S2 → S2} {Θ : S2 → E2 →L[ℝ] E2} {e : S2 → E2}
  {P : Finset S2} {ψ : S2 → OpenPartialHomeomorph S2 E2} {κ : S2 → E2}

variable (L b u Θ e) in
/-- **`exp_{u(y)}(Θ_y(ex_{b(y)}⁻¹(z) - e(y)))`.** -/
def p1kjF (y z : S2) : S2 := L.ex ⟨u y, Θ y (p1NLocInv (b y) z - e y)⟩

variable (b e) in
/-- The base map `c(y) = ex_{b(y)}(e(y))`. -/
def p1kjc (y : S2) : S2 := p1NLoc.ex ⟨b y, e y⟩

variable (L b u Θ e) in
/-- The domain of the family `F`. -/
def p1kjD : Set (S2 × S2) := {p | p.2 ∈ p1NLocImg (b p.1) ∧
  (⟨u p.1, Θ p.1 (p1NLocInv (b p.1) p.2 - e p.1)⟩ : TangentBundle 𝐈 S2) ∈ L.O}

/-- **`exp_u(Θη) = F(ex_b(η + e))`.** -/
theorem p1kjF_ex (y : S2) (v : E2) :
    p1kjF L b u Θ e y (p1NLoc.ex ⟨b y, v + e y⟩) = L.ex ⟨u y, Θ y v⟩ := by
  have h : p1NLocInv (b y) (p1NLoc.ex ⟨b y, v + e y⟩) = v + e y := p1NLocInv_ex _ _
  rw [p1kjF, h, add_sub_cancel_right]

lemma p1kjF_c (y : S2) : p1kjF L b u Θ e y (p1kjc b e y) = u y := by
  have h := p1kjF_ex (L := L) (b := b) (u := u) (Θ := Θ) (e := e) y 0
  rw [zero_add, map_zero] at h
  exact h.trans (L.ex_zero _)

lemma p1kjD_c (y : S2) : (y, p1kjc b e y) ∈ p1kjD L b u Θ e := by
  refine ⟨p1NLocEx_mem_img _ _, ?_⟩
  have h : p1NLocInv (b y) (p1kjc b e y) = e y := p1NLocInv_ex _ _
  change (⟨u y, Θ y (p1NLocInv (b y) (p1kjc b e y) - e y)⟩ : TangentBundle 𝐈 S2) ∈ L.O
  rw [h, sub_self, map_zero]
  exact L.zero_mem _

namespace P1kjCmp

variable (h : P1kjCmp L b u Θ e P ψ κ)
include h

/-- The tangent vector `(u(y), Θ_y(ex⁻¹(z) - e(y)))` depends smoothly on `(y, z)`. -/
lemma vec_smooth {p : S2 × S2} (hp : p.2 ∈ p1NLocImg (b p.1)) :
    ContMDiffAt (𝐈.prod 𝐈) (𝐈.tangent) ∞ (fun p : S2 × S2 =>
      (⟨u p.1, Θ p.1 (p1NLocInv (b p.1) p.2 - e p.1)⟩ : TangentBundle 𝐈 S2)) p := by
  have hb : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun p : S2 × S2 => (b p.1 : E3)) p :=
    ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp (h.b_smooth.comp contMDiff_fst)) p
  have hz : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun p : S2 × S2 => (p.2 : E3)) p :=
    ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp contMDiff_snd) p
  have hV : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞
      (fun p : S2 × S2 => p1hk1V ((b p.1 : E3), (p.2 : E3))) p :=
    ContMDiffAt.comp (g := p1hk1V) (f := fun p : S2 × S2 => ((b p.1 : E3), (p.2 : E3))) p
      (p1hk1V_smooth hp).contMDiffAt (hb.prodMk_space hz)
  have hE : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun p : S2 × S2 => incD (b p.1) (e p.1)) p :=
    (h.sec_smooth.comp contMDiff_fst) p
  have hM : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞
      (fun p : S2 × S2 => p1wiHat (b p.1) (u p.1) (Θ p.1)) p :=
    (h.frame_smooth.comp contMDiff_fst) p
  have hW := hM.clm_apply (hV.sub hE)
  refine (p1kj_tot ((h.u_smooth.comp contMDiff_fst) p) hW).congr_of_eventuallyEq
    (Eventually.of_forall fun r => ?_)
  have e1 : retrD (u r.1) (p1wiHat (b r.1) (u r.1) (Θ r.1)
      (p1hk1V ((b r.1 : E3), (r.2 : E3)) - incD (b r.1) (e r.1))) =
        Θ r.1 (p1NLocInv (b r.1) r.2 - e r.1) := by
    simp only [p1wiHat, ContinuousLinearMap.comp_apply]
    rw [retrD_incD, map_sub, retrD_incD]; rfl
  exact congrArg (fun v : E2 => (⟨u r.1, v⟩ : TangentBundle 𝐈 S2)) e1.symm

lemma isOpen_D : IsOpen (p1kjD L b u Θ e) := by
  have h1 : IsOpen {p : S2 × S2 | p.2 ∈ p1NLocImg (b p.1)} :=
    p1hi_isOpen_dom.preimage ((h.b_smooth.continuous.comp continuous_fst).prodMk continuous_snd)
  exact ContinuousOn.isOpen_inter_preimage
    (f := fun p : S2 × S2 => (⟨u p.1, Θ p.1 (p1NLocInv (b p.1) p.2 - e p.1)⟩ : TangentBundle 𝐈 S2))
    (fun p hp => (h.vec_smooth hp).continuousAt.continuousWithinAt) h1 L.isOpen

/-- **The family `F` is smooth near the graph of `c`.** -/
theorem F_smooth {p : S2 × S2} (hp : p ∈ p1kjD L b u Θ e) :
    ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => p1kjF L b u Θ e p.1 p.2) p :=
  ContMDiffAt.comp (g := L.ex) p (L.smooth.contMDiffAt (L.isOpen.mem_nhds hp.2)) (h.vec_smooth hp.1)

lemma c_smooth : ContMDiff 𝐈 𝐈 ∞ (p1kjc b e) := fun y => by
  refine ((contMDiff_p1NLocEx _).comp y (p1kj_tot (h.b_smooth y) (h.sec_smooth y))).congr_of_eventuallyEq
    (Eventually.of_forall fun r => ?_)
  change p1NLocEx ⟨b r, e r⟩ = p1NLocEx ⟨b r, retrD (b r) (incD (b r) (e r))⟩
  rw [retrD_incD]

/-- **The derivative of `F_y` at `c(y)` is injective.** -/
theorem F_inj (y : S2) : Injective (mfderiv 𝐈 𝐈 (p1kjF L b u Θ e y) (p1kjc b e y)) := by
  set z := p1kjc b e y with hz
  have hzi : z ∈ p1NLocImg (b y) := p1NLocEx_mem_img _ _
  have h0 : p1NLocInv (b y) z = e y := p1NLocInv_ex _ _
  set l : E2 → E2 := fun v => Θ y (v - e y) with hl
  have hld : HasFDerivAt l (Θ y) (p1NLocInv (b y) z) :=
    (Θ y).hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)
  have hl0 : l (p1NLocInv (b y) z) = 0 := by rw [hl]; simp only; rw [h0, sub_self, map_zero]
  set E : E2 → S2 := fun v => L.ex ⟨u y, v⟩ with hE
  have hEd : mfderiv 𝐈 𝐈 E 0 = ContinuousLinearMap.id ℝ E2 := L.deriv_zero (u y)
  have hEm : MDifferentiableAt 𝐈 𝐈 E 0 := mdifferentiableAt_of_mfderiv_injective (by
    rw [hEd]; exact injective_id)
  have hinv : MDifferentiableAt 𝐈 𝐈 (p1NLocInv (b y)) z :=
    (p1kj_inv_smooth hzi).mdifferentiableAt (by simp)
  have hlm : MDifferentiableAt 𝐈 𝐈 l (p1NLocInv (b y) z) :=
    hld.differentiableAt.mdifferentiableAt
  have h1 : mfderiv 𝐈 𝐈 (l ∘ p1NLocInv (b y)) z =
      (Θ y).comp (mfderiv 𝐈 𝐈 (p1NLocInv (b y)) z) := by
    rw [mfderiv_comp (I' := 𝐈) z hlm hinv, mfderiv_eq_fderiv, hld.fderiv]; rfl
  have h2 : mfderiv 𝐈 𝐈 (E ∘ (l ∘ p1NLocInv (b y))) z =
      (mfderiv 𝐈 𝐈 E 0).comp ((Θ y).comp (mfderiv 𝐈 𝐈 (p1NLocInv (b y)) z)) := by
    have hEm' : MDifferentiableAt 𝐈 𝐈 E ((l ∘ p1NLocInv (b y)) z) := by
      change MDifferentiableAt 𝐈 𝐈 E (l (p1NLocInv (b y) z)); rw [hl0]; exact hEm
    rw [mfderiv_comp (I' := 𝐈) z hEm' (hlm.comp z hinv), h1]
    change (mfderiv 𝐈 𝐈 E (l (p1NLocInv (b y) z))).comp _ = _
    rw [hl0]
  change Injective (mfderiv 𝐈 𝐈 (E ∘ (l ∘ p1NLocInv (b y))) z)
  rw [h2, hEd]
  exact fun v w hvw => p1kj_inv_inj hzi (h.frame_inj y hvw)

lemma c_node {p : S2} (hp : p ∈ P) : φ₂ (p1kjc b e p) = -κ p := by
  have h1 := (h.near p hp).self_of_nhds.2
  rw [(h.chart p hp).2, zero_sub] at h1
  exact h1

lemma c_source {p : S2} (hp : p ∈ P) : p1kjc b e p ∈ (φ₂).source := by
  have h1 : b p ∈ (φ₂).source := by rw [h.node p hp]; exact mem_extChartAt_source _
  have h2 : p1lCen (b p) = ((pt 2 : S2) : E3) := by
    refine p1lCen_of_chart_lt h1 ?_
    rw [h.node p hp, p1kj_chart_e2, norm_zero]; exact one_pos
  exact p1hi_img_source h2 (p1NLocEx_mem_img _ _) h1

/-- **Near a nodal point the family is one map**: `F_y(z) = ψ⁻¹(φ(z) + κ)`. -/
theorem F_near {p : S2} (hp : p ∈ P) : ∃ ρ > 0, ∀ᶠ y in 𝓝 p, ∀ z, dist z (p1kjc b e p) < ρ →
    z ∈ (φ₂).source ∧ p1kjF L b u Θ e y z = (ψ p).symm (φ₂ z + κ p) := by
  obtain ⟨hs, h0⟩ := h.chart p hp
  obtain ⟨r₀, hr₀, haff⟩ := h.affine p hp
  have hbp := h.node p hp
  have hc := h.c_smooth.continuous
  have hcs := h.c_source hp
  have hso : IsOpen (φ₂).source := isOpen_extChartAt_source _
  have hφc : ContinuousAt (φ₂) (p1kjc b e p) := continuousAt_extChartAt' hcs
  have hφb : ContinuousAt (φ₂) (b p) := by rw [hbp]; exact continuousAt_extChartAt _
  -- the points `z`
  have hz : ∀ᶠ z in 𝓝 (p1kjc b e p), z ∈ (φ₂).source ∧ ‖φ₂ z - φ₂ (p1kjc b e p)‖ < r₀ / 2 := by
    refine Filter.Eventually.and (hso.mem_nhds hcs) ?_
    have : ContinuousAt (fun z => ‖φ₂ z - φ₂ (p1kjc b e p)‖) (p1kjc b e p) :=
      (hφc.sub continuousAt_const).norm
    exact this.eventually (gt_mem_nhds (by simpa using hr₀))
  have himg : ∀ᶠ q : S2 × S2 in 𝓝 (p, p1kjc b e p), q.2 ∈ p1NLocImg (b q.1) := by
    have h1 : IsOpen {p : S2 × S2 | p.2 ∈ p1NLocImg (b p.1)} :=
      p1hi_isOpen_dom.preimage ((h.b_smooth.continuous.comp continuous_fst).prodMk continuous_snd)
    exact h1.mem_nhds (p1NLocEx_mem_img _ _)
  rw [nhds_prod_eq, eventually_prod_iff] at himg
  obtain ⟨pa, hpa, pb, hpb, himg⟩ := himg
  obtain ⟨ρ, hρ, hρz⟩ := Metric.eventually_nhds_iff.1 (hz.and hpb)
  refine ⟨ρ, hρ, ?_⟩
  -- the points `y`
  have hbs : b p ∈ (φ₂).source := by rw [hbp]; exact mem_extChartAt_source _
  have hy1 : ∀ᶠ y in 𝓝 p, b y ∈ (φ₂).source ∧ ‖φ₂ (b y)‖ < 1 := by
    have h1 : ∀ᶠ w in 𝓝 (b p), ‖φ₂ w‖ < 1 :=
      hφb.norm.eventually (gt_mem_nhds (by
        simp only [hbp, p1kj_chart_e2, norm_zero]; exact one_pos))
    have h2 := h.b_smooth.continuous.continuousAt.eventually h1
    have h3 := h.b_smooth.continuous.continuousAt.eventually (hso.mem_nhds hbs)
    filter_upwards [h2, h3] with y a1 a2 using ⟨a2, a1⟩
  have hy2 : ∀ᶠ y in 𝓝 p, u y ∈ (ψ p).source ∧ ‖ψ p (u y)‖ < r₀ := by
    have h1 : ∀ᶠ w in 𝓝 (u p), ‖ψ p w‖ < r₀ :=
      ((ψ p).continuousAt hs).norm.eventually (gt_mem_nhds (by
        simp only [h0, norm_zero]; exact hr₀))
    have h2 := h.u_smooth.continuous.continuousAt.eventually h1
    have h3 := h.u_smooth.continuous.continuousAt.eventually ((ψ p).open_source.mem_nhds hs)
    filter_upwards [h2, h3] with y a1 a2 using ⟨a2, a1⟩
  have hy3 : ∀ᶠ y in 𝓝 p, ‖φ₂ (p1kjc b e y) - φ₂ (p1kjc b e p)‖ < r₀ / 2 := by
    have : ContinuousAt (fun y => ‖φ₂ (p1kjc b e y) - φ₂ (p1kjc b e p)‖) p :=
      ((ContinuousAt.comp (g := φ₂) hφc hc.continuousAt).sub continuousAt_const).norm
    exact this.eventually (gt_mem_nhds (by simpa using hr₀))
  filter_upwards [h.near p hp, hy1, hy2, hy3, hpa] with y hn ⟨hb1, hb2⟩ ⟨hu1, hu2⟩ hc1 hya z hzd
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hρz hzd
  refine ⟨hz1, ?_⟩
  have hcen := p1lCen_of_chart_lt hb1 hb2
  have hzi : z ∈ p1NLocImg (b y) := himg hya hz3
  have t1 := p1hi_read_affine hb1 hcen hzi
  have t2 := p1hi_read_affine hb1 hcen (p1NLocEx_mem_img (b y) (e y))
  rw [p1NLocInv_ex] at t2
  set V : E2 := Θ y (p1NLocInv (b y) z - e y) with hV
  have hTV : (mfderiv 𝐈 𝐈 (ψ p) (u y) V : E2) = φ₂ z - φ₂ (p1kjc b e y) := by
    rw [hV, hn.1, map_sub, t1, t2]
    change _ - (φ₂ (p1kjc b e y) - _) = _
    abel
  have hTn' : ‖φ₂ z - φ₂ (p1kjc b e y)‖ < r₀ := by
    have : φ₂ z - φ₂ (p1kjc b e y) = (φ₂ z - φ₂ (p1kjc b e p)) -
        (φ₂ (p1kjc b e y) - φ₂ (p1kjc b e p)) := by abel
    rw [this]
    refine (norm_sub_le _ _).trans_lt ?_
    linarith [hz2, hc1]
  obtain ⟨a1, a2⟩ := haff (u y) hu1 hu2 V (by
    refine Eq.trans_lt ?_ hTn'
    rw [norm_tangentSpace_vectorSpace]
    exact congrArg (fun w : E2 => ‖w‖) hTV)
  have hn2 : φ₂ (p1kjc b e y) = ψ p (u y) - κ p := hn.2
  have a3 : ψ p (L.ex ⟨u y, V⟩) = φ₂ z + κ p := by
    refine a2.trans ((congrArg (fun w : E2 => ψ p (u y) + w) hTV).trans ?_)
    rw [hn2]; abel
  change L.ex ⟨u y, V⟩ = _
  rw [← a3, (ψ p).left_inv a1]

end P1kjCmp

/-! ## 3. The global families -/

/-- One radius for finitely many points. -/
lemma p1kj_fin_rad (P : Finset S2) {Q : S2 → ℝ → Prop}
    (hQ : ∀ p r r', r' ≤ r → Q p r → Q p r') (h : ∀ p ∈ P, ∃ r > 0, Q p r) :
    ∃ r > 0, ∀ p ∈ P, Q p r := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | insert a s _ ih =>
    obtain ⟨r, hr, h1⟩ := ih fun p hp => h p (Finset.mem_insert_of_mem hp)
    obtain ⟨r', hr', h2⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨min r r', lt_min hr hr', fun p hp => ?_⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hQ _ _ _ (min_le_right _ _) h2
    · exact hQ _ _ _ (min_le_left _ _) (h1 p hp)

/-- The map of `S²` which is `G_y` near a nodal point. -/
def p1kjg (ψ : OpenPartialHomeomorph S2 E2) (κ : E2) (t : p1Conf3) (ε : ℝ) (c₀ w : S2) : S2 :=
  p1Mob (p1hdInv t) (ψ.symm (φ₂ (p1kjR ε c₀ w) + κ))

/-- The map of `S²` which is `G'_y` near a nodal point. -/
def p1kjgi (ψ : OpenPartialHomeomorph S2 E2) (κ : E2) (t : p1Conf3) (ε : ℝ) (w₀ w : S2) : S2 :=
  (φ₂).symm (ψ (p1kjR ε w₀ (p1Mob t w)) - κ)

namespace P1kjCmp

variable (h : P1kjCmp L b u Θ e P ψ κ)
include h

/-- **The global families `G`, `G'`** for a twist `t` which is constant near the nodal points. -/
theorem maps {t : S2 → p1Conf3} (ht : ContMDiff 𝐈 p1I3 ∞ t)
    (htP : ∀ p ∈ P, ∀ᶠ y in 𝓝 p, t y = t p) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ G Gi : S2 → S2 → S2,
        ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => G p.1 p.2) ∧
        ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => Gi p.1 p.2) ∧
        (∃ r > 0,
          (∀ y z, dist z (p1kjc b e y) < r →
            p1Mob (t y) (G y z) = p1kjF L b u Θ e y z ∧ Gi y (G y z) = z) ∧
          ∀ y w, dist (p1Mob (t y) w) (u y) < r → G y (Gi y w) = w) ∧
        ∀ p ∈ P, ∀ᶠ y in 𝓝 p, ∀ w, G y w = p1kjg (ψ p) (κ p) (t p) ε (p1kjc b e p) w ∧
          Gi y w = p1kjgi (ψ p) (κ p) (t p) ε (u p) w := by
  set F := p1kjF L b u Θ e with hF
  set c := p1kjc b e with hc
  have hcc : Continuous c := h.c_smooth.continuous
  have huc : Continuous u := h.u_smooth.continuous
  have hFc : ∀ y, F y (c y) = u y := p1kjF_c
  obtain ⟨A, B, N, hA, hB, hAD, hcA, hAB, hBA, hNs⟩ := p1kj_fibInv hcc h.isOpen_D p1kjD_c
    (fun p hp => h.F_smooth hp) h.F_inj
  have huB : ∀ y, (y, u y) ∈ B := fun y => by
    have := (hAB y _ (hcA y)).1; rwa [← hF, hFc] at this
  have hNu : ∀ y, N y (u y) = c y := fun y => by
    have := (hAB y _ (hcA y)).2; rwa [← hF, hFc] at this
  -- the form near the nodal points
  obtain ⟨ρ₁, hρ₁, H₁⟩ := p1kj_fin_rad P
    (Q := fun p r => ∀ᶠ y in 𝓝 p, ∀ z, dist z (c p) < r →
      z ∈ (φ₂).source ∧ F y z = (ψ p).symm (φ₂ z + κ p))
    (fun p r r' hr h => h.mono fun y hy z hz => hy z (hz.trans_le hr)) fun p hp => h.F_near hp
  obtain ⟨ρ₂, hρ₂, H₂⟩ := p1kj_fin_rad P
    (Q := fun p r => ∀ᶠ y in 𝓝 p, ∀ w, dist w (u p) < r →
      N y w = (φ₂).symm (ψ p w - κ p))
    (fun p r r' hr h => h.mono fun y hy z hz => hy z (hz.trans_le hr)) fun p hp => by
      obtain ⟨hs, h0⟩ := h.chart p hp
      have hz0 : (φ₂).symm (ψ p (u p) - κ p) = c p := by
        rw [h0, zero_sub, ← h.c_node hp]; exact (φ₂).left_inv (h.c_source hp)
      have hzc : ContinuousAt (fun w => (φ₂).symm (ψ p w - κ p)) (u p) := by
        have h1 : ContinuousAt (φ₂).symm (ψ p (u p) - κ p) :=
          (continuousOn_extChartAt_symm (pt 2 : S2)).continuousAt (by
            rw [S2_target]; exact univ_mem)
        exact ContinuousAt.comp (g := (φ₂).symm) h1 (((ψ p).continuousAt hs).sub continuousAt_const)
      have hAn : ∀ᶠ q : S2 × S2 in 𝓝 (p, c p), q ∈ A := hA.mem_nhds (hcA p)
      rw [nhds_prod_eq, eventually_prod_iff] at hAn
      obtain ⟨pa, hpa, pb, hpb, hAn⟩ := hAn
      have e1 : ∀ᶠ w in 𝓝 (u p), pb ((φ₂).symm (ψ p w - κ p)) :=
        hzc.eventually (by simp only [hz0]; exact hpb)
      have e2 : ∀ᶠ w in 𝓝 (u p), dist ((φ₂).symm (ψ p w - κ p)) (c p) < ρ₁ :=
        hzc.eventually (by simp only [hz0]; exact ball_mem_nhds _ hρ₁)
      have e3 : ∀ᶠ w in 𝓝 (u p), w ∈ (ψ p).source := (ψ p).open_source.mem_nhds hs
      obtain ⟨r, hr, e4⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
      refine ⟨r, hr, ?_⟩
      filter_upwards [hpa, H₁ p hp] with y hy1 hy2 w hw
      obtain ⟨f1, f2, f3⟩ := e4 hw
      have f4 := (hAB y _ (hAn hy1 f1)).2
      rw [← hF, (hy2 _ f2).2, (φ₂).right_inv (by rw [S2_target]; trivial), sub_add_cancel,
        (ψ p).left_inv f3] at f4
      exact f4
  -- the twisted family
  have hts : ∀ x : S2, ContMDiffAt 𝐈 p1I3 ∞ (fun y => p1hdInv (t y)) x := fun x =>
    p1hdInv_smoothAt (ht x)
  set F' : S2 → S2 → S2 := fun y z => p1Mob (p1hdInv (t y)) (F y z) with hF'
  have hF's : ∀ p ∈ p1kjD L b u Θ e,
      ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => F' p.1 p.2) p := fun p hp =>
    ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
      (f := fun p : S2 × S2 => (p1hdInv (t p.1), F p.1 p.2)) p (contMDiff_p1Mob _)
      (((hts p.1).comp p contMDiffAt_fst).prodMk (h.F_smooth hp))
  obtain ⟨ε₁, hε₁, X₁⟩ := p1kj_ext hcc h.isOpen_D p1kjD_c hF's P hρ₁ fun p hp => by
    filter_upwards [H₁ p hp, htP p hp] with y hy hy' w hw
    change p1Mob (p1hdInv (t y)) (F y w) = p1Mob (p1hdInv (t p)) (F p w)
    rw [hy', (hy w hw).2, ((H₁ p hp).self_of_nhds w hw).2]
  obtain ⟨ε₂, hε₂, X₂⟩ := p1kj_ext huc hB huB hNs P hρ₂ fun p hp => by
    filter_upwards [H₂ p hp] with y hy w hw
    rw [hy w hw, (H₂ p hp).self_of_nhds w hw]
  refine ⟨min (min ε₁ ε₂) (min (1 / 4) (min (ρ₁ / 4) (ρ₂ / 4))), by positivity,
    fun ε hε hle => ?_⟩
  have l1 : ε ≤ ε₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : ε ≤ ε₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : ε ≤ 1 / 4 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : ε ≤ ρ₁ / 4 := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have l5 : ε ≤ ρ₂ / 4 := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  obtain ⟨G, hGs, hG1, hG2⟩ := X₁ ε hε l1
  obtain ⟨Gu, hGus, hGu1, hGu2⟩ := X₂ ε hε l2
  have tt : ∀ y w, p1Mob (t y) (p1Mob (p1hdInv (t y)) w) = w := fun y w => by
    rw [p1Mob_p1hdInv, p1Mob_p1MobInv]
  have tt' : ∀ y w, p1Mob (p1hdInv (t y)) (p1Mob (t y) w) = w := fun y w => by
    rw [p1Mob_p1hdInv, p1MobInv_p1Mob]
  -- the radii
  have hFcA : ContinuousOn (fun q : S2 × S2 => dist (F q.1 q.2) (u q.1)) A := fun q hq =>
    ContinuousAt.continuousWithinAt ((h.F_smooth (hAD hq)).continuousAt.dist
      (huc.comp continuous_fst).continuousAt)
  have hNcB : ContinuousOn (fun q : S2 × S2 => dist (N q.1 q.2) (c q.1)) B := fun q hq =>
    ContinuousAt.continuousWithinAt ((hNs q hq).continuousAt.dist
      (hcc.comp continuous_fst).continuousAt)
  obtain ⟨r₁, hr₁, R₁⟩ := p1kj_unif hcc (hFcA.isOpen_inter_preimage hA (isOpen_Iio (a := ε / 2)))
    fun y => ⟨hcA y, by change dist (F y (c y)) (u y) < _; rw [hFc, dist_self]; positivity⟩
  obtain ⟨r₂, hr₂, R₂⟩ := p1kj_unif huc (hNcB.isOpen_inter_preimage hB (isOpen_Iio (a := ε / 2)))
    fun y => ⟨huB y, by change dist (N y (u y)) (c y) < _; rw [hNu, dist_self]; positivity⟩
  refine ⟨G, fun y w => Gu y (p1Mob (t y) w), hGs, fun p => ?_,
    ⟨min (min r₁ r₂) (ε / 2), by positivity, fun y z hz => ?_, fun y w hw => ?_⟩,
    fun p hp => ?_⟩
  · exact ContMDiffAt.comp (g := fun p : S2 × S2 => Gu p.1 p.2)
      (f := fun p : S2 × S2 => (p.1, p1Mob (t p.1) p.2)) p (hGus _)
      (contMDiffAt_fst.prodMk (ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
        (f := fun p : S2 × S2 => (t p.1, p.2)) p (contMDiff_p1Mob _)
        (((ht p.1).comp p contMDiffAt_fst).prodMk contMDiffAt_snd)))
  · obtain ⟨s1, s2⟩ := R₁ y z (hz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have s3 : G y z = F' y z := hG1 y z (hz.trans_le (min_le_right _ _))
    have s4 : p1Mob (t y) (G y z) = F y z := by rw [s3]; exact tt y _
    refine ⟨s4, ?_⟩
    change Gu y (p1Mob (t y) (G y z)) = z
    rw [s4, hGu1 y _ s2]
    exact (hAB y z s1).2
  · obtain ⟨s1, s2⟩ := R₂ y _ (hw.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have s3 : Gu y (p1Mob (t y) w) = N y (p1Mob (t y) w) := hGu1 y _ (hw.trans_le (min_le_right _ _))
    change G y (Gu y (p1Mob (t y) w)) = w
    rw [s3, hG1 y _ s2]
    change p1Mob (p1hdInv (t y)) (F y (N y (p1Mob (t y) w))) = w
    have s4 : F y (N y (p1Mob (t y) w)) = p1Mob (t y) w := (hBA y _ s1).2
    rw [s4]; exact tt' y w
  · filter_upwards [hG2 p hp, hGu2 p hp, htP p hp] with y hy1 hy2 hy3 w
    refine ⟨?_, ?_⟩
    · rw [hy1 w]
      change p1Mob (p1hdInv (t p)) (F p _) = _
      rw [((H₁ p hp).self_of_nhds _ (by
        have := p1kjR_dist hε (by linarith) (c p) w; linarith)).2]
      rfl
    · rw [hy2, hy3, (H₂ p hp).self_of_nhds _ (by
        have := p1kjR_dist hε (by linarith) (u p) (p1Mob (t p) w); linarith)]
      rfl

end P1kjCmp

end GWMemoir
