import GWMemoir.General.TransitionNeckFactor
import SFT.Building.InterfaceTransitionLift

/-!
# Domain isomorphisms near the nodes and the transition at an interface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 18; HWZ, *Applications of Polyfold Theory I*, Section 3.

A family `ψ_t : S'_{c'(t)} → S_{c(t)}` of isomorphisms of glued surfaces is given near a node by functions `A`, `B`, `U` (`NeckFactorAt`).  We bring it into the
form which is used for the transition at an interface, and derive the transition for `ψ`.

* `IsNeckForm`: the normal form `(A^x, A^y, U)` of one map on both sides of the neck.
* **`exists_isNeckForm`**: every family has this form, with `c_x = c'_{x'} e^{A^x + A^y}`.  For `c'_{x'} ≠ 0` this follows from the form at one of the two points.
  For `c'_{x'} = 0` the two disks are not connected and the forms at `x'` and at the partner are compared in the limit `c'_{x'} → 0`; for this
  the parameters with `c'_{x'} ≠ 0` have to be dense.
* `HasNodeDeriv`, `IsImageAngle`: the differential of `ψ` at the two points of a node and its action on the angles; **`isImageAngle_iff`**: the angle has the
  real lift `ϑ̃ = ϑ + Im(A^x + A^y)/2π`.
* `IsIsoTransition`: the transformed element, described by `ψ` itself; `isIsoTransition_iff`: this agrees with `IsTransition`.
* `NeckFamily`, **`NeckFamily.interface_transition`**: the transition at one interface is sc-smooth, for a family of isomorphisms.
* `exists_neckFamily_id`: an example.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open Polyfold GWMemoir GWMemoir.Neck GWMemoir.General
open GWMemoir.General.SmallDiskStructure

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. The normal form on both sides of a node -/

section NormalForm

variable {m n : ℕ} {X : NodalSurface m} {X' : NodalSurface n} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'}

/-- The projection is injective on the points of a disk. -/
lemma pt_inj_of_proj {c : PlumbingPar X} {x : nodalPts X} {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (dz : 𝒟.pt x z ∈ 𝒟.dom c)
    (dw : 𝒟.pt x w ∈ 𝒟.dom c) (h : 𝒟.proj c (𝒟.pt x z) = 𝒟.proj c (𝒟.pt x w)) : z = w := by
  have e := injOn_annulus (𝒟 := 𝒟) (c := c) (x := x) ⟨dz, pt_mem_disk hz.le hz⟩ ⟨dw, pt_mem_disk hw.le hw⟩ h
  rw [← chart_pt (𝒟 := 𝒟) (x := x) hz.le, e, chart_pt hw.le]

/-- The point `z` of the disk at `x` is the point `c/z` of the disk at the partner. -/
lemma proj_pt_partner {c : PlumbingPar X} {x : nodalPts X} {z : ℂ} (h0 : c.at' x ≠ 0) (hz : ‖z‖ < 1) (hc : ‖c.at' x‖ < ‖z‖) :
    𝒟.pt (partner x) (c.at' x / z) ∈ 𝒟.dom c ∧ 𝒟.proj c (𝒟.pt x z) = 𝒟.proj c (𝒟.pt (partner x) (c.at' x / z)) := by
  have h := relAt_trans (𝒟 := 𝒟) h0 (pt_mem_disk (x := x) hz.le hz) (by rw [chart_pt hz.le]; exact hc)
  rw [SmallDiskStructure.trans, chart_pt hz.le] at h
  exact ⟨h.symm.mem_dom, h.proj_eq⟩

/-- **The normal form of a map `ψ : S'_{c'} → S_c` on both sides of a neck** (4.4): `c = c' e^{α + β}`; in the coordinates `z` at `x'`, `x` it is
`z ↦ z exp(α + V(z, c'/z))`, and in the coordinates `w` at the partners it is `w ↦ w exp(β - V(c'/w, w))`, for `|z| < ρ`, `|c'/z| < ρ`. -/
structure IsNeckForm (𝒟' : SmallDiskStructure X') (𝒟 : SmallDiskStructure X) {c' : PlumbingPar X'} {c : PlumbingPar X}
    (ψ : 𝒟'.Glued c' → 𝒟.Glued c) (x' : nodalPts X') (x : nodalPts X) (α β : ℂ) (V : ℂ × ℂ → ℂ) (ρ : ℝ) : Prop where
  par : c.at' x = c'.at' x' * Complex.exp (α + β)
  left : ∀ z : ℂ, ‖z‖ < ρ → (c'.at' x' ≠ 0 → ‖c'.at' x'‖ / ρ < ‖z‖) → 𝒟'.pt x' z ∈ 𝒟'.dom c' ∧
    ‖z * Complex.exp (α + V (z, c'.at' x' / z))‖ < 1 ∧ 𝒟.pt x (z * Complex.exp (α + V (z, c'.at' x' / z))) ∈ 𝒟.dom c ∧
    ψ (𝒟'.proj c' (𝒟'.pt x' z)) = 𝒟.proj c (𝒟.pt x (z * Complex.exp (α + V (z, c'.at' x' / z))))
  right : ∀ w : ℂ, ‖w‖ < ρ → (c'.at' x' ≠ 0 → ‖c'.at' x'‖ / ρ < ‖w‖) → 𝒟'.pt (partner x') w ∈ 𝒟'.dom c' ∧
    ‖w * Complex.exp (β - V (c'.at' x' / w, w))‖ < 1 ∧ 𝒟.pt (partner x) (w * Complex.exp (β - V (c'.at' x' / w, w))) ∈ 𝒟.dom c ∧
    ψ (𝒟'.proj c' (𝒟'.pt (partner x') w)) = 𝒟.proj c (𝒟.pt (partner x) (w * Complex.exp (β - V (c'.at' x' / w, w))))

variable {T : Type*} [TopologicalSpace T] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {θ : T → W} {c' : T → PlumbingPar X'} {c : T → PlumbingPar X} {ψ : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t)} {t₀ : T}
  {x' : nodalPts X'} {x : nodalPts X}

/-- **The normal form `(A^x, A^y, U)` of a family of isomorphisms on a neck** (4.4 (i), (ii)).  Let `ψ_t : S'_{c'(t)} → S_{c(t)}` have the form
`NeckFactorAt` at `x'` and at its partner, and let the parameters `t` with `c'_{x'}(t) ≠ 0` be dense near `t₀`.  Then there are smooth functions `A^x`, `A^y`
and `U`, `U(w, 0) = 0`, with `c_x = c'_{x'} e^{A^x + A^y}`, such that `ψ_t` is `z ↦ z exp(A^x + U(z, c'/z))` at `x'` and `w ↦ w exp(A^y - U(c'/w, w))` at
the partner, also for `c'_{x'}(t) = 0`. -/
theorem exists_isNeckForm (h : NeckFactorAt 𝒟' 𝒟 θ c' c ψ t₀ x' x) (hp : NeckFactorAt 𝒟' 𝒟 θ c' c ψ t₀ (partner x') (partner x))
    (hθ : ∀ᶠ t in 𝓝 t₀, ContinuousAt θ t) (hc : ∀ᶠ t in 𝓝 t₀, ContinuousAt (fun s => (c' s).at' x') t)
    (hd : ∀ᶠ t in 𝓝 t₀, (c' t).at' x' = 0 → ∃ᶠ s in 𝓝 t, (c' s).at' x' ≠ 0) :
    ∃ (Ax Ay : W → ℂ) (U : W × (ℂ × ℂ) → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ᶠ w in 𝓝 (θ t₀), ContDiffAt ℝ ∞ Ax w) ∧
      (∀ᶠ w in 𝓝 (θ t₀), ContDiffAt ℝ ∞ Ay w) ∧ (∀ᶠ z in 𝓝 (θ t₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) ∧ (∀ w, U (w, 0) = 0) ∧
      ∀ᶠ t in 𝓝 t₀, IsNeckForm 𝒟' 𝒟 (ψ t) x' x (Ax (θ t)) (Ay (θ t)) (fun q => U (θ t, q)) ρ := by
  obtain ⟨A, B, U, ρ₁, hρ₁, hρ₁', hA, hB, hU, hU0, h0, hF⟩ := h
  obtain ⟨A₂, B₂, U₂, ρ₂, hρ₂, hρ₂', hA₂, -, hU₂, hU0₂, -, hF₂⟩ := hp
  simp only [PlumbingPar.at_partner, neckFactor] at hF₂
  simp only [neckFactor] at hF
  -- a common polydisc on which `U`, `U₂` are smooth
  have hUU : {z : W × (ℂ × ℂ) | ContDiffAt ℝ ∞ U z ∧ ContDiffAt ℝ ∞ U₂ z} ∈ 𝓝 (θ t₀) ×ˢ 𝓝 (0 : ℂ × ℂ) := by
    rw [← nhds_prod_eq]; exact hU.and hU₂
  obtain ⟨O, hO, Q, hQ, hOQ⟩ := Filter.mem_prod_iff.1 hUU
  obtain ⟨ρ₃, hρ₃, hQ'⟩ := Metric.mem_nhds_iff.1 hQ
  have hs : ∀ w ∈ O, ∀ z : ℂ × ℂ, ‖z‖ < ρ₃ → ContDiffAt ℝ ∞ U (w, z) ∧ ContDiffAt ℝ ∞ U₂ (w, z) := fun w hw z hz =>
    hOQ (mk_mem_prod hw (hQ' (mem_ball_zero_iff.2 hz)))
  set ρ := min ρ₁ (min ρ₂ ρ₃) with hρ
  have r1 : ρ ≤ ρ₁ := min_le_left _ _
  have r2 : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : ρ ≤ ρ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hρ0 : 0 < ρ := lt_min hρ₁ (lt_min hρ₂ hρ₃)
  have mono : ∀ {a b ρ' : ℝ}, 0 ≤ a → ρ ≤ ρ' → a / ρ < b → a / ρ' < b := fun ha hr hb =>
    (div_le_div_of_nonneg_left ha hρ0 hr).trans_lt hb
  refine ⟨A, fun w => B w - A w, U, ρ, hρ0, r1.trans_lt hρ₁', hA, (hB.and hA).mono fun w hw => hw.1.sub hw.2, hU, hU0, ?_⟩
  -- the other side for `c' ≠ 0`
  have nz : ∀ᶠ t in 𝓝 t₀, (c' t).at' x' ≠ 0 → ∀ w : ℂ, ‖w‖ < ρ → ‖(c' t).at' x'‖ / ρ < ‖w‖ → 𝒟'.pt (partner x') w ∈ 𝒟'.dom (c' t) ∧
      ‖w * Complex.exp (B (θ t) - A (θ t) - U (θ t, ((c' t).at' x' / w, w)))‖ < 1 ∧
      𝒟.pt (partner x) (w * Complex.exp (B (θ t) - A (θ t) - U (θ t, ((c' t).at' x' / w, w)))) ∈ 𝒟.dom (c t) ∧
      ψ t (𝒟'.proj (c' t) (𝒟'.pt (partner x') w)) =
        𝒟.proj (c t) (𝒟.pt (partner x) (w * Complex.exp (B (θ t) - A (θ t) - U (θ t, ((c' t).at' x' / w, w))))) := by
    filter_upwards [hF] with t ⟨e1, e2⟩ hne w hw hw'
    set k := (c' t).at' x' with hk
    have k0 : 0 < ‖k‖ := norm_pos_iff.2 hne
    have w0 : 0 < ‖w‖ := (div_pos k0 hρ0).trans hw'
    have w1 : w ≠ 0 := norm_pos_iff.1 w0
    have z1 : ‖k / w‖ < ρ := by rw [norm_div, div_lt_comm₀ w0 hρ0]; exact hw'
    have z2 : ‖k‖ / ρ < ‖k / w‖ := by rw [norm_div]; exact div_lt_div_of_pos_left k0 w0 hw
    obtain ⟨d1, d2, d3, d4⟩ := e2 (k / w) (z1.trans_le r1) fun _ => mono k0.le r1 z2
    have ew : k / (k / w) = w := div_div_cancel₀ hne
    rw [ew] at d2 d3 d4
    have z3 : ‖k‖ < ‖k / w‖ := lt_of_le_of_lt (le_div_self k0.le hρ0 (r1.trans hρ₁'.le)) z2
    obtain ⟨p1, p2⟩ := proj_pt_partner (𝒟 := 𝒟') (c := c' t) hne (z1.trans_le (r1.trans hρ₁'.le)) z3
    rw [← hk, ew] at p1 p2
    have cne : (c t).at' x ≠ 0 := by rw [e1]; exact mul_ne_zero hne (Complex.exp_ne_zero _)
    have d5 := (mem_dom_iff (pt_mem_cdisk d2.le d2.le)).1 d3 cne
    rw [chart_pt d2.le] at d5
    obtain ⟨q1, q2⟩ := proj_pt_partner (𝒟 := 𝒟) cne d2 d5
    have e3 : (c t).at' x / (k / w * Complex.exp (A (θ t) + U (θ t, (k / w, w)))) =
        w * Complex.exp (B (θ t) - A (θ t) - U (θ t, (k / w, w))) := by
      rw [e1, sub_sub, Complex.exp_sub]
      field_simp
    have n3 : ‖w * Complex.exp (B (θ t) - A (θ t) - U (θ t, (k / w, w)))‖ < 1 := by
      rw [← e3, norm_div]; exact (div_lt_one ((norm_nonneg _).trans_lt d5)).2 d5
    rw [e3] at q1 q2
    exact ⟨p1, n3, q1, by rw [← p2, d4, q2]⟩
  -- the side of the partner for `c' = 0`
  filter_upwards [hF, hF₂, nz, nz.eventually_nhds, hF₂.eventually_nhds, hθ, hc, hd, hθ.self_of_nhds.eventually hO,
    hθ.self_of_nhds.eventually hA.eventually_nhds, hθ.self_of_nhds.eventually hB, hθ.self_of_nhds.eventually hA₂] with
    t f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  refine ⟨by rw [add_sub_cancel]; exact f1.1, fun z hz hz' => f1.2 z (hz.trans_le r1) fun h => mono (norm_nonneg _) r1 (hz' h), fun w hw hw' => ?_⟩
  by_cases hz : (c' t).at' x' = 0
  swap
  · exact f3 hz w hw (hw' hz)
  obtain ⟨g1, g2, g3, g4⟩ := f2.2 w (hw.trans_le r2) fun h => absurd hz h
  suffices e : w * Complex.exp (A₂ (θ t) + U₂ (θ t, (w, (c' t).at' x' / w))) =
      w * Complex.exp (B (θ t) - A (θ t) - U (θ t, ((c' t).at' x' / w, w))) by
    rw [e] at g2 g3 g4; exact ⟨g1, g2, g3, g4⟩
  by_cases w0 : w = 0
  · rw [w0, zero_mul, zero_mul]
  have w1 : 0 < ‖w‖ := norm_pos_iff.2 w0
  have cc : ContinuousAt (fun s => (c' s).at' x' / w) t := f7.div_const w
  have z1 : ‖(((c' t).at' x' / w, w) : ℂ × ℂ)‖ < ρ₃ := by
    rw [hz, zero_div]; exact max_lt (by simpa using hρ₃) (hw.trans_le r3)
  have z2 : ‖((w, (c' t).at' x' / w) : ℂ × ℂ)‖ < ρ₃ := by
    rw [hz, zero_div]; exact max_lt (hw.trans_le r3) (by simpa using hρ₃)
  have c1 : ContinuousAt (fun s => w * Complex.exp (A₂ (θ s) + U₂ (θ s, (w, (c' s).at' x' / w)))) t :=
    continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
      ((ContinuousAt.comp (g := A₂) f12.continuousAt f6).add
        (ContinuousAt.comp (g := U₂) (f := fun s => (θ s, (w, (c' s).at' x' / w))) (hs _ f9 _ z2).2.continuousAt
          (f6.prodMk (continuousAt_const.prodMk cc)))))
  have c2 : ContinuousAt (fun s => w * Complex.exp (B (θ s) - A (θ s) - U (θ s, ((c' s).at' x' / w, w)))) t :=
    continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
      (((ContinuousAt.comp (g := B) f11.continuousAt f6).sub (ContinuousAt.comp (g := A) f10.self_of_nhds.continuousAt f6)).sub
        (ContinuousAt.comp (g := U) (f := fun s => (θ s, ((c' s).at' x' / w, w))) (hs _ f9 _ z1).1.continuousAt
          (f6.prodMk (cc.prodMk continuousAt_const)))))
  refine tendsto_nhds_unique_of_frequently_eq c1 c2 ?_
  have small : ∀ᶠ s in 𝓝 t, ‖(c' s).at' x'‖ / ρ < ‖w‖ := by
    have : ContinuousAt (fun s => ‖(c' s).at' x'‖ / ρ) t := f7.norm.div_const ρ
    refine this.eventually (gt_mem_nhds ?_)
    beta_reduce; rw [hz, norm_zero, zero_div]; exact w1
  refine ((f8 hz).and_eventually (f4.and (f5.and small))).mono fun s ⟨s1, s2, s3, s4⟩ => ?_
  obtain ⟨a1, a2, a3, a4⟩ := s2 s1 w hw s4
  obtain ⟨b1, b2, b3, b4⟩ := s3.2 w (hw.trans_le r2) fun _ => mono (norm_nonneg _) r2 s4
  exact pt_inj_of_proj b2 a2 b3 a3 (b4.symm.trans a4)

/-- **The derivative of `ψ` at a node**, in the coordinates of the disks at `x'` and `x`. -/
def HasNodeDeriv (𝒟' : SmallDiskStructure X') (𝒟 : SmallDiskStructure X) {c' : PlumbingPar X'} {c : PlumbingPar X}
    (ψ : 𝒟'.Glued c' → 𝒟.Glued c) (x' : nodalPts X') (x : nodalPts X) (l : ℂ) : Prop :=
  ∃ κ : ℂ → ℂ, HasDerivAt κ l 0 ∧ ∀ᶠ z in 𝓝 0, ‖κ z‖ < 1 ∧ 𝒟.pt x (κ z) ∈ 𝒟.dom c ∧ ψ (𝒟'.proj c' (𝒟'.pt x' z)) = 𝒟.proj c (𝒟.pt x (κ z))

variable {c₁' : PlumbingPar X'} {c₁ : PlumbingPar X} {φ : 𝒟'.Glued c₁' → 𝒟.Glued c₁}

lemma HasNodeDeriv.unique {l l' : ℂ} (h : HasNodeDeriv 𝒟' 𝒟 φ x' x l) (h' : HasNodeDeriv 𝒟' 𝒟 φ x' x l') : l = l' := by
  obtain ⟨κ, h1, h2⟩ := h
  obtain ⟨κ', h1', h2'⟩ := h'
  refine h1.unique (h1'.congr_of_eventuallyEq ?_)
  filter_upwards [h2, h2'] with z ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  exact pt_inj_of_proj a1 b1 a2 b2 (a3.symm.trans b3)

lemma hasDerivAt_mul_exp {α : ℂ} {V : ℂ → ℂ} (hV : DifferentiableAt ℝ V 0) (h0 : V 0 = 0) :
    HasDerivAt (fun z : ℂ => z * Complex.exp (α + V z)) (Complex.exp α) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hc : ContinuousAt (fun z : ℂ => Complex.exp (α + V z)) 0 :=
    Complex.continuous_exp.continuousAt.comp (continuousAt_const.add hV.continuousAt)
  have e : Complex.exp (α + V 0) = Complex.exp α := by rw [h0, add_zero]
  refine ((e ▸ hc.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := hz
  simp [slope_def_field, hz']

/-- For `c' = 0` the derivatives at the two points of the node are `e^{α}` and `e^{β}`. -/
theorem IsNeckForm.hasNodeDeriv {α β : ℂ} {V : ℂ × ℂ → ℂ} {ρ : ℝ} (h : IsNeckForm 𝒟' 𝒟 φ x' x α β V ρ) (hρ : 0 < ρ)
    (h0 : c₁'.at' x' = 0) (hV : ContDiffAt ℝ ∞ V 0) (hV0 : V 0 = 0) :
    HasNodeDeriv 𝒟' 𝒟 φ x' x (Complex.exp α) ∧ HasNodeDeriv 𝒟' 𝒟 φ (partner x') (partner x) (Complex.exp β) := by
  have dV : DifferentiableAt ℝ V ((0 : ℂ), (0 : ℂ)) := hV.differentiableAt (by simp)
  have b : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < ρ := Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hρ) fun _ hz => mem_ball_zero_iff.1 hz
  constructor
  · refine ⟨fun z => z * Complex.exp (α + V (z, 0)), hasDerivAt_mul_exp (V := fun z => V (z, 0))
      (DifferentiableAt.comp (0 : ℂ) (g := V) (f := fun z : ℂ => (z, (0 : ℂ))) dV (by fun_prop)) hV0, b.mono fun z hz => ?_⟩
    have := (h.left z hz fun h' => absurd h0 h').2
    rwa [h0, zero_div] at this
  · refine ⟨fun z => z * Complex.exp (β + -V (0, z)), hasDerivAt_mul_exp (V := fun z => -V (0, z))
      (DifferentiableAt.comp (0 : ℂ) (g := V) (f := fun z : ℂ => ((0 : ℂ), z)) dV (by fun_prop)).neg (neg_eq_zero.2 hV0), b.mono fun z hz => ?_⟩
    have := (h.right z hz fun h' => absurd h0 h').2
    rwa [h0, zero_div, sub_eq_add_neg] at this

end NormalForm

/-! ## 2. The angles -/

section Angles

lemma exp_eq_norm_mul_cis (z : ℂ) : Complex.exp z = (‖Complex.exp z‖ : ℂ) * cis ((-(polL z).2 : ℝ) : S1) := by
  have h : 2 * Real.pi * -(polL z).2 = z.im := by
    rw [polL_snd]; field_simp
  rw [cis_coe, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h, Complex.norm_exp, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  exact (Complex.re_add_im z).symm

variable {m n : ℕ} {X : NodalSurface m} {X' : NodalSurface n} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'}
  {c' : PlumbingPar X'} {c : PlumbingPar X} {D D' : DiskPair}

/-- **The image of an angle at a node** (4.2, 4.4): the disks of the pairs `D'`, `D` are identified with the disks at `x'`, `x` and at the partners by the
coordinates `h_{x̂}` and `h_{ŷ}` of base decorations.  The angle `α'` is mapped to `α` by the differential of `ψ` at the two points: with the derivatives
`l_x`, `l_y` in the coordinates, `e^{2πi α} = l_x l_y / |l_x l_y| · e^{2πi α'}`. -/
def IsImageAngle (𝒟' : SmallDiskStructure X') (𝒟 : SmallDiskStructure X) (ψ : 𝒟'.Glued c' → 𝒟.Glued c) (x' : nodalPts X') (x : nodalPts X)
    (x₀' : D'.X.Dec) (y₀' : D'.Y.Dec) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (α' : D'.Angle) (α : D.Angle) : Prop :=
  ∃ lx ly : ℂ, HasNodeDeriv 𝒟' 𝒟 ψ x' x lx ∧ HasNodeDeriv 𝒟' 𝒟 ψ (partner x') (partner x) ly ∧
    (‖lx * ly‖ : ℂ) * cis (angleEquiv x₀ y₀ α) = lx * ly * cis (angleEquiv x₀' y₀' α')

/-- **The real lift of the angle** (4.4): if the old angle is `[x̂₀, (-ϑ) ∗ ŷ₀]`, the new one is `[x̂₀', (-ϑ̃) ∗ ŷ₀']` with the real number
`ϑ̃ = ϑ + Im(A^x + A^y)/2π`. -/
theorem isImageAngle_iff {ψ : 𝒟'.Glued c' → 𝒟.Glued c} {x' : nodalPts X'} {x : nodalPts X} {α β : ℂ} {V : ℂ × ℂ → ℂ} {ρ : ℝ}
    (h : IsNeckForm 𝒟' 𝒟 ψ x' x α β V ρ) (hρ : 0 < ρ) (h0 : c'.at' x' = 0) (hV : ContDiffAt ℝ ∞ V 0) (hV0 : V 0 = 0)
    (x₀' : D'.X.Dec) (y₀' : D'.Y.Dec) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (ϑ : ℝ) (α' : D'.Angle) :
    IsImageAngle 𝒟' 𝒟 ψ x' x x₀' y₀' x₀ y₀ α' (ang x₀ ((-(ϑ : S1)) +ᵥ y₀)) ↔
      α' = ang x₀' ((-((ϑ - (polL α).2 - (polL β).2 : ℝ) : S1)) +ᵥ y₀') := by
  obtain ⟨hx, hy⟩ := h.hasNodeDeriv hρ h0 hV hV0
  have key : (‖Complex.exp α * Complex.exp β‖ : ℂ) * cis (angleEquiv x₀ y₀ (ang x₀ ((-(ϑ : S1)) +ᵥ y₀))) =
      Complex.exp α * Complex.exp β * cis (angleEquiv x₀' y₀' α') ↔
        α' = ang x₀' ((-((ϑ - (polL α).2 - (polL β).2 : ℝ) : S1)) +ᵥ y₀') := by
    rw [← Complex.exp_add, exp_eq_norm_mul_cis (α + β), norm_mul, norm_cis, mul_one, Complex.norm_real, norm_norm, mul_assoc,
      mul_right_inj' (by exact_mod_cast (norm_pos_iff.2 (Complex.exp_ne_zero _)).ne'), ← cis_add, cis_injective.eq_iff,
      ← (angleEquiv x₀' y₀').injective.eq_iff, angleEquiv_ang, angleEquiv_ang, vsub_self, vsub_self, vadd_vsub, vadd_vsub, zero_add, zero_add,
      map_add]
    simp only [Prod.snd_add]
    simp only [AddCircle.coe_neg, AddCircle.coe_add, AddCircle.coe_sub]
    constructor
    · intro h; rw [eq_neg_add_iff_add_eq] at h; rw [← h]; abel
    · intro h; rw [h]; abel
  constructor
  · rintro ⟨lx, ly, h1, h2, h3⟩
    rw [h1.unique hx, h2.unique hy] at h3
    exact key.1 h3
  · exact fun h' => ⟨_, _, hx, hy, key.2 h'⟩

end Angles

/-! ## 3. The transformed element, described by the isomorphism -/

section Element

variable {m n N : ℕ} {F' : NodalSurface n} {F : NodalSurface m} {𝒟 : SmallDiskStructure F} {𝒟' : SmallDiskStructure F'}
  {c' : PlumbingPar F'} {c : PlumbingPar F} {o : WOrbitRN N} {X : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {D D' : DiskPair}

/-- The identification of the disk `D_x` of a pair with the disk at `x`, by the coordinates: `σ⁺_{x̂₀}(s, t)` is the point with the positive polar
coordinates `(s, t)`. -/
lemma pt_h_sigmaP (x : nodalPts F) (x₀ : D.X.Dec) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    𝒟.pt x (D.X.h x₀ (sigmaP x₀ (upP p)).1 : ℂ) = 𝒟.pos x p := by
  rw [SmallDiskStructure.pos, coe_h_sigmaP]
  refine congrArg (𝒟.pt x) ?_
  have e : ((upP p).1 : ℝ) = p.1 := max_eq_left hp
  rw [e, expPolar]
  change _ * cis (-((p.2 : ℝ) : S1)) = _
  rw [show (-((p.2 : ℝ) : S1)) = ((-p.2 : ℝ) : S1) by rfl, cis_coe, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `σ⁻_{ŷ₀}(-s, -t)` is the point with the positive polar coordinates `(s, t)` at the partner. -/
lemma pt_h_sigmaN (x : nodalPts F) (y₀ : D.Y.Dec) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    𝒟.pt x (D.Y.h y₀ (sigmaN y₀ (dnP p)).1 : ℂ) = 𝒟.pos x p := by
  rw [SmallDiskStructure.pos, coe_h_sigmaN]
  refine congrArg (𝒟.pt x) ?_
  have e : ((dnP p).1 : ℝ) = -p.1 := congrArg Neg.neg (max_eq_left hp)
  rw [e, expPolar]
  change _ * cis ((-p.2 : ℝ) : S1) = _
  rw [cis_coe, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (x₀' : D'.X.Dec) (y₀' : D'.Y.Dec) (d : TransData o X W)

/-- **The new element at a node** (12.2), described by the isomorphism `ψ : S'_{c'} → S_c`: the angle is mapped to the old one by the differential of `ψ`, and
`ũ'(p') = (-d₋) ∗ ũ^x(p)`, `(-d₊) ∗ ũ^y(p)` for the points `p' ` with `s̃ ≥ S₁`, `-s̃' ≥ S₁` and `ψ(p') = p`.  On the collars `s̃ ≤ S₂`, `-s̃' ≤ S₂` it has
the remainder `g`. -/
structure IsIsoNodeTransition (𝒟' : SmallDiskStructure F') (𝒟 : SmallDiskStructure F) (ψ : 𝒟'.Glued c' → 𝒟.Glued c) (x' : nodalPts F')
    (x : nodalPts F) (S₁ S₂ : ℝ) (g : (WeightedOrbit.sc o) 0) (ξ : X 0) (u : ZD D' o) : Prop where
  angle : IsImageAngle 𝒟' 𝒟 ψ x' x x₀' y₀' x₀ y₀ u.1.2.1 (oldPt hγ₀ x₀ y₀ d ξ).2.1.2.1
  neckX : ∀ p q : ℝ × ℝ, S₁ ≤ p.1 → 0 ≤ q.1 → ψ (𝒟'.proj c' (𝒟'.pos x' p)) = 𝒟.proj c (𝒟.pos x q) →
    u.1.1 (sigmaP x₀' (upP p)) = tShift (-d.dm ξ) ((oldPt hγ₀ x₀ y₀ d ξ).2.1.1 (sigmaP x₀ (upP q)))
  neckY : ∀ p q : ℝ × ℝ, S₁ ≤ p.1 → 0 ≤ q.1 → ψ (𝒟'.proj c' (𝒟'.pos (partner x') p)) = 𝒟.proj c (𝒟.pos (partner x) q) →
    u.1.2.2 (sigmaN y₀' (dnP p)) = tShift (-d.dp ξ) ((oldPt hγ₀ x₀ y₀ d ξ).2.1.2.2 (sigmaN y₀ (dnP q)))
  collarX : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S₂ → u.1.1 (sigmaP x₀' (upP p)) = stdEnd (loopR γ₀) o.T o.k (d.P' ξ).1 (d.P' ξ).2.2.1 p + valP g (upP p)
  collarY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S₂ → u.1.2.2 (sigmaN y₀' (dnP p)) =
    stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (d.P' ξ).2.1 ((d.P' ξ).2.2.1 + o.k * (d.P' ξ).2.2.2) p + valN g (dnP p)

variable (β) in
/-- **The new element on a neck** (12.2), described by the isomorphism `ψ : S'_{c'} → S_c`: an element `(a', w')` of `Ẋ_{D'}` with `c(a') = c'_{x'}` and
`w'(p') = (-d₋) ∗ w(p)` for the points `p'` with `S₁ ≤ s̃ ≤ R' - S₁` and `ψ(p') = p`.  On the collars it has the remainder `g`. -/
structure IsIsoGluedTransition (𝒟' : SmallDiskStructure F') (𝒟 : SmallDiskStructure F) (ψ : 𝒟'.Glued c' → 𝒟.Glued c) (x' : nodalPts F')
    (x : nodalPts F) (S₁ S₂ : ℝ) (g : (WeightedOrbit.sc o) 0) (ξ : X 0) (w : XDot D' o hβ') : Prop where
  par : gluingConst (GluePar.coord x₀' y₀' (XDot.par hβ' w)) = c'.at' x'
  neck : ∀ p q : ℝ × ℝ, S₁ ≤ p.1 → p.1 ≤ glLength (d.a' ξ) - S₁ → 0 ≤ q.1 → q.1 < glLength (d.a ξ) →
    ψ (𝒟'.proj c' (𝒟'.pos x' p)) = 𝒟.proj c (𝒟.pos x q) →
    XDot.map hβ' w (neckPt x₀' y₀' (d.a' ξ) p) = tShift (-d.dm ξ) (gluedFun β (oldPt hγ₀ x₀ y₀ d ξ) (neckPt x₀ y₀ (d.a ξ) q))
  collarX : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S₂ → XDot.map hβ' w (neckPt x₀' y₀' (d.a' ξ) p) =
    stdEnd (loopR γ₀) o.T o.k (d.P' ξ).1 (d.P' ξ).2.2.1 p + valP g (upP p)
  collarY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S₂ → XDot.map hβ' w (neckPt x₀' y₀' (d.a' ξ) (glLength (d.a' ξ) - p.1, glTwist (d.a' ξ) - p.2)) =
    tShift (expProfile (d.r' ξ)) (stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (d.P' ξ).2.1 ((d.P' ξ).2.2.1 + o.k * (d.P' ξ).2.2.2) p + valN g (dnP p))

variable (β) in
/-- **The transformed element** of `Y_{D'}` for the isomorphism `ψ`. -/
def IsIsoTransition (𝒟' : SmallDiskStructure F') (𝒟 : SmallDiskStructure F) (ψ : 𝒟'.Glued c' → 𝒟.Glued c) (x' : nodalPts F')
    (x : nodalPts F) (S₁ S₂ : ℝ) (g : (WeightedOrbit.sc o) 0) (ξ : X 0) (y' : YD D' o hβ') : Prop :=
  (d.r ξ = 0 → ∃ u, y' = YD.node hβ' u ∧ IsIsoNodeTransition hγ₀ x₀ y₀ x₀' y₀' d 𝒟' 𝒟 ψ x' x S₁ S₂ g ξ u) ∧
  (0 < d.r ξ → ∃ (r : Ioo (0 : ℝ) 1) (w : XDot D' o hβ'), (r : ℝ) = d.r' ξ ∧ y' = YD.glued hβ' (r, w) ∧
    IsIsoGluedTransition β hβ' hγ₀ x₀ y₀ x₀' y₀' d 𝒟' 𝒟 ψ x' x S₁ S₂ g ξ w)

lemma eq_of_expPolar {p q : ℝ × ℝ} (h : expPolar p = expPolar q) : upP p = upP q ∧ dnP p = dnP q ∧
    ∀ (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (a : ℂ), neckPt x₀ y₀ a p = neckPt x₀ y₀ a q := by
  obtain ⟨k, rfl⟩ := eq_add_int_of_expPolar_eq h
  have e0 : ((k : ℝ) : S1) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
  have e : ∀ t : ℝ, ((t + k : ℝ) : S1) = t := fun t => by rw [AddCircle.coe_add, e0, add_zero]
  have h1 : upP (q.1, q.2 + k) = upP q := Prod.ext rfl (e _)
  have h2 : ∀ t t' : ℝ, ((t' : ℝ) : S1) = t → ((-t' : ℝ) : S1) = ((-t : ℝ) : S1) := fun t t' h => by rw [AddCircle.coe_neg, AddCircle.coe_neg, h]
  refine ⟨h1, Prod.ext rfl (h2 _ _ (e _)), fun x₀ y₀ a => ?_⟩
  rw [neckPt, neckPt, h1]
  congr 1
  refine Prod.ext rfl (h2 _ _ ?_)
  rw [AddCircle.coe_sub, AddCircle.coe_sub, e]

/-- `c'_{x'}` is the gluing constant of the new gluing parameter. -/
lemma IsNeckForm.par_new {ψ : 𝒟'.Glued c' → 𝒟.Glued c} {x' : nodalPts F'} {x : nodalPts F} {ρ : ℝ} {ξ : X 0}
    (h : IsNeckForm 𝒟' 𝒟 ψ x' x (d.Ax (d.θ ξ)) (d.Ay (d.θ ξ)) (fun q => d.U (d.θ ξ, q)) ρ) (hr : 0 ≤ d.r ξ)
    (hrel : 0 < d.r ξ → NeckRel o.T o.k (d.r ξ) (d.dm ξ) (d.dp ξ) (d.P ξ) (polL (d.Ax (d.θ ξ))) (polL (d.Ay (d.θ ξ))))
    (hc : c.at' x = gluingConst (d.a ξ)) : c'.at' x' = gluingConst (d.a' ξ) := by
  refine mul_right_cancel₀ (Complex.exp_ne_zero (d.Ax (d.θ ξ) + d.Ay (d.θ ξ))) (h.par.symm.trans (hc.trans ?_))
  rcases hr.eq_or_lt with h0 | h0
  · have ha : d.a ξ = 0 := by rw [TransData.a, ← h0]; exact orbitGluing_zero _ _ _
    have hr' : d.r' ξ = 0 := by rw [TransData.r', ← h0, newR, orbitRho_zero]
    have ha' : d.a' ξ = 0 := by rw [TransData.a', hr']; exact orbitGluing_zero _ _ _
    rw [ha, ha', gluingConst_zero, zero_mul]
  · exact (hrel h0).gluingConst_rel o.T_pos

/-- The relation between the two descriptions. -/
theorem isIsoTransition_iff {ψ : 𝒟'.Glued c' → 𝒟.Glued c} {x' : nodalPts F'} {x : nodalPts F} {ρ : ℝ} {ξ : X 0}
    (h : IsNeckForm 𝒟' 𝒟 ψ x' x (d.Ax (d.θ ξ)) (d.Ay (d.θ ξ)) (fun q => d.U (d.θ ξ, q)) ρ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hV : ContDiffAt ℝ ∞ (fun q => d.U (d.θ ξ, q)) 0) (hV0 : d.U (d.θ ξ, 0) = 0) (hr : 0 ≤ d.r ξ)
    (hrel : 0 < d.r ξ → NeckRel o.T o.k (d.r ξ) (d.dm ξ) (d.dp ξ) (d.P ξ) (polL (d.Ax (d.θ ξ))) (polL (d.Ay (d.θ ξ))))
    (hc : c.at' x = gluingConst (d.a ξ)) {S₁ : ℝ} (hS : Real.exp (-2 * Real.pi * S₁) < ρ) (S₂ : ℝ) (g : (WeightedOrbit.sc o) 0) (y' : YD D' o hβ') :
    IsIsoTransition β hβ' hγ₀ x₀ y₀ x₀' y₀' d 𝒟' 𝒟 ψ x' x S₁ S₂ g ξ y' ↔ IsTransition β hβ' hγ₀ x₀ y₀ x₀' y₀' d S₁ S₂ g ξ y' := by
  have hcc := h.par_new d hr hrel hc
  have hpi := Real.two_pi_pos
  have hexp : ∀ p : ℝ × ℝ, S₁ ≤ p.1 → ‖expPolar p‖ < ρ := fun p hp => by
    rw [General.norm_expPolar']; exact (Real.exp_le_exp.2 (by nlinarith)).trans_lt hS
  have hpos : ∀ p : ℝ × ℝ, ‖expPolar p‖ < 1 → 0 < p.1 := fun p hp => by
    rw [General.norm_expPolar', Real.exp_lt_one_iff] at hp; nlinarith
  have hle : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ‖expPolar p‖ ≤ 1 := fun p hp => by
    rw [General.norm_expPolar', Real.exp_le_one_iff]; nlinarith
  -- points with the same image
  have inj : ∀ (z : nodalPts F) (p q : ℝ × ℝ), 0 ≤ q.1 → ‖expPolar p‖ < 1 → 𝒟.pos z p ∈ 𝒟.dom c → 𝒟.pos z q ∈ 𝒟.dom c →
      𝒟.proj c (𝒟.pos z p) = 𝒟.proj c (𝒟.pos z q) → expPolar q = expPolar p := fun z p q h0 h1 dp dq e => by
    have := lift_unique_in_disk (mem_lifts_proj dp) ⟨dq, e.symm⟩ (pt_mem_cdisk h1.le h1.le) (pt_mem_cdisk (hle q h0) (hle q h0))
    rw [← chart_pt (𝒟 := 𝒟) (x := z) (hle q h0), ← chart_pt (𝒟 := 𝒟) (x := z) h1.le]
    exact congrArg _ this.symm
  rcases hr.eq_or_lt with h0 | h0
  · -- `r = 0`
    have ha : d.a ξ = 0 := by rw [TransData.a, ← h0]; exact orbitGluing_zero _ _ _
    have hr' : d.r' ξ = 0 := by rw [TransData.r', ← h0, newR, orbitRho_zero]
    have ha' : d.a' ξ = 0 := by rw [TransData.a', hr']; exact orbitGluing_zero _ _ _
    have c0 : c.at' x = 0 := by rw [hc, ha, gluingConst_zero]
    have c0' : c'.at' x' = 0 := by
      have := h.par; rw [c0] at this; exact (mul_eq_zero.1 this.symm).resolve_right (Complex.exp_ne_zero _)
    have allx : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 𝒟.pos x q ∈ 𝒟.dom c := fun q hq =>
      (mem_dom_iff (pt_mem_cdisk (hle q hq) (hle q hq))).2 fun h' => absurd c0 h'
    have ally : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 𝒟.pos (partner x) q ∈ 𝒟.dom c := fun q hq =>
      (mem_dom_iff (pt_mem_cdisk (hle q hq) (hle q hq))).2 fun h' => absurd ((c.at_partner x).trans c0) h'
    have fx : ∀ p : ℝ × ℝ, S₁ ≤ p.1 → 0 ≤ (d.φx ξ 0 p).1 ∧ ‖expPolar (d.φx ξ 0 p)‖ < 1 ∧
        ψ (𝒟'.proj c' (𝒟'.pos x' p)) = 𝒟.proj c (𝒟.pos x (d.φx ξ 0 p)) := fun p hp => by
      obtain ⟨-, b2, -, b4⟩ := h.left (expPolar p) (hexp p hp) fun h' => absurd c0' h'
      rw [c0', ← gluingConst_zero, ← expPolar_endMap] at b2 b4
      exact ⟨(hpos _ b2).le, b2, b4⟩
    have fy : ∀ p : ℝ × ℝ, S₁ ≤ p.1 → 0 ≤ (d.φy ξ 0 p).1 ∧ ‖expPolar (d.φy ξ 0 p)‖ < 1 ∧
        ψ (𝒟'.proj c' (𝒟'.pos (partner x') p)) = 𝒟.proj c (𝒟.pos (partner x) (d.φy ξ 0 p)) := fun p hp => by
      obtain ⟨-, b2, -, b4⟩ := h.right (expPolar p) (hexp p hp) fun h' => absurd c0' h'
      have e := expPolar_endMap d.Ay (revU d.U) (d.θ ξ) 0 p
      rw [revU, ← sub_eq_add_neg, gluingConst_zero] at e
      rw [c0', ← e] at b2 b4
      exact ⟨(hpos _ b2).le, b2, b4⟩
    refine and_congr (imp_congr_right fun _ => exists_congr fun u => and_congr_right fun _ => ?_)
      ⟨fun _ h' => absurd h0 h'.ne, fun _ h' => absurd h0 h'.ne⟩
    have hang := isImageAngle_iff h hρ c0' hV hV0 x₀' y₀' x₀ y₀ (d.P ξ).2.2.2 u.1.2.1
    constructor
    · intro hu
      exact ⟨hang.1 hu.angle, fun p hp => hu.neckX p _ hp (fx p hp).1 (fx p hp).2.2, fun p hp => hu.neckY p _ hp (fy p hp).1 (fy p hp).2.2,
        hu.collarX, hu.collarY⟩
    · intro hu
      refine ⟨hang.2 hu.angle, fun p q hp hq e => ?_, fun p q hp hq e => ?_, hu.collarX, hu.collarY⟩
      · obtain ⟨b1, b2, b3⟩ := fx p hp
        rw [hu.neckX p hp, (eq_of_expPolar (D := D) (inj x _ q hq b2 (allx _ b1) (allx q hq) (b3.symm.trans e))).1]
      · obtain ⟨b1, b2, b3⟩ := fy p hp
        rw [hu.neckY p hp, (eq_of_expPolar (D := D) (inj _ _ q hq b2 (ally _ b1) (ally q hq) (b3.symm.trans e))).2.1]
  · -- `r > 0`
    have H := hrel h0
    have ha : d.a ξ ≠ 0 := H.ne
    have ha' : d.a' ξ ≠ 0 := H.ne'
    have cn : c.at' x ≠ 0 := by rw [hc]; exact fun h' => ha (gluingConst_eq_zero_iff.1 h')
    have cn' : c'.at' x' ≠ 0 := by rw [hcc]; exact fun h' => ha' (gluingConst_eq_zero_iff.1 h')
    have dq : ∀ q : ℝ × ℝ, 0 ≤ q.1 → (𝒟.pos x q ∈ 𝒟.dom c ↔ q.1 < glLength (d.a ξ)) := fun q hq => by
      rw [SmallDiskStructure.pos, mem_dom_iff (pt_mem_cdisk (hle q hq) (hle q hq)), chart_pt (hle q hq), hc, norm_gluingConst ha, General.norm_expPolar',
        Real.exp_lt_exp]
      constructor
      · intro h'; have := h' (by rw [← hc]; exact cn); nlinarith
      · intro h' _; nlinarith
    have fx : ∀ p : ℝ × ℝ, S₁ ≤ p.1 → p.1 ≤ glLength (d.a' ξ) - S₁ → 0 ≤ (d.φx ξ (d.a' ξ) p).1 ∧ ‖expPolar (d.φx ξ (d.a' ξ) p)‖ < 1 ∧
        𝒟.pos x (d.φx ξ (d.a' ξ) p) ∈ 𝒟.dom c ∧ ψ (𝒟'.proj c' (𝒟'.pos x' p)) = 𝒟.proj c (𝒟.pos x (d.φx ξ (d.a' ξ) p)) := fun p hp hp' => by
      obtain ⟨-, b2, b3, b4⟩ := h.left (expPolar p) (hexp p hp) fun _ => by
        rw [hcc, norm_gluingConst ha', General.norm_expPolar', div_lt_iff₀ hρ]
        refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hS (Real.exp_pos _))
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      rw [hcc, ← expPolar_endMap] at b2 b3 b4
      exact ⟨(hpos _ b2).le, b2, b3, b4⟩
    refine and_congr ⟨fun _ h' => absurd h' h0.ne', fun _ h' => absurd h' h0.ne'⟩ (imp_congr_right fun _ => exists_congr fun r =>
      exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ => ?_)
    constructor
    · intro hw
      refine ⟨gluingConst_inj (hw.par.trans hcc), fun p hp hp' => ?_, hw.collarX, hw.collarY⟩
      obtain ⟨b1, b2, b3, b4⟩ := fx p hp hp'
      exact hw.neck p _ hp hp' b1 ((dq _ b1).1 b3) b4
    · intro hw
      refine ⟨by rw [hw.par, hcc], fun p q hp hp' hq hq' e => ?_, hw.collarX, hw.collarY⟩
      obtain ⟨b1, b2, b3, b4⟩ := fx p hp hp'
      rw [hw.neck p hp hp', (eq_of_expPolar (D := D) (inj x _ q hq b2 b3 ((dq q hq).2 hq') (b4.symm.trans e))).2.2]

end Element

/-! ## 4. The transition for a family of isomorphisms -/

section Family

variable {m n N : ℕ} {F' : NodalSurface n} {F : NodalSurface m} {𝒟 : SmallDiskStructure F} {𝒟' : SmallDiskStructure F'}
  {o : WOrbitRN N} {X : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {D D' : DiskPair}

namespace InterfaceData

/-- The data `r`, `(c^x, c^y, m, ϑ)`, `h`, `θ`, `d₋`, `d₊` are sc-smooth on the open set `O`, and `r(ξ₀) = 0`. -/
structure SmoothAt (d : InterfaceData o X W) (O : Set (X 0)) (ξ₀ : X 0) : Prop where
  isOpen : IsOpen O
  mem : ξ₀ ∈ O
  r : IsScSmooth (F := ScBanach.const ℝ) O d.r
  P : IsScSmooth (F := ScBanach.const W4) O d.P
  h : IsScSmooth O d.h
  θ : IsScSmooth (F := ScBanach.const W) O d.θ
  dm : IsScSmooth (F := ScBanach.const ℝ) O d.dm
  dp : IsScSmooth (F := ScBanach.const ℝ) O d.dp
  r_zero : d.r ξ₀ = 0

/-- The old gluing parameter. -/
def a (d : InterfaceData o X W) (ξ : X 0) : ℂ := parGl o.T (d.r ξ, d.P ξ)

end InterfaceData

/-- **The hypotheses on the family of isomorphisms** `ψ_t : S'_{c'(t)} → S_{c(t)}`, `t ∈ T`, and on the map `τ` into its parameters: `ψ` has the form
`NeckFactorAt` at `x'` and at its partner (for core-smooth families of isomorphisms this is `IsoFamilyAt.exists_neckFactorAt`); the smooth parameter `θ` and
`c'_{x'}` are continuous; the parameters with `c'_{x'} ≠ 0` are dense near `t₀ = τ(ξ₀)`; `θ₀ = θ ∘ τ` on `O`; and `c_x(τ(ξ))` is the gluing constant of the old
gluing parameter `a(ξ)`, for `ξ ∈ O ∩ K`. -/
structure NeckFamily {T : Type*} [TopologicalSpace T] (θ₀ : X 0 → W) (a : X 0 → ℂ) (K O : Set (X 0)) (ξ₀ : X 0) (𝒟' : SmallDiskStructure F')
    (𝒟 : SmallDiskStructure F) (x' : nodalPts F') (x : nodalPts F) (θ : T → W) (c' : T → PlumbingPar F') (c : T → PlumbingPar F)
    (ψ : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t)) (τ : X 0 → T) : Prop where
  neck : NeckFactorAt 𝒟' 𝒟 θ c' c ψ (τ ξ₀) x' x
  neck_partner : NeckFactorAt 𝒟' 𝒟 θ c' c ψ (τ ξ₀) (partner x') (partner x)
  cont : ∀ᶠ t in 𝓝 (τ ξ₀), ContinuousAt θ t
  cont' : ∀ᶠ t in 𝓝 (τ ξ₀), ContinuousAt (fun s => (c' s).at' x') t
  dense : ∀ᶠ t in 𝓝 (τ ξ₀), (c' t).at' x' = 0 → ∃ᶠ s in 𝓝 t, (c' s).at' x' ≠ 0
  cont_τ : ContinuousAt τ ξ₀
  eq_θ : ∀ ξ ∈ O, θ₀ ξ = θ (τ ξ)
  par : ∀ ξ ∈ O, ξ ∈ K → (c (τ ξ)).at' x = gluingConst (a ξ)

theorem NeckFamily.mono {T : Type*} [TopologicalSpace T] {θ₀ : X 0 → W} {a : X 0 → ℂ} {K K' O : Set (X 0)} {ξ₀ : X 0} {x' : nodalPts F'} {x : nodalPts F}
    {θ : T → W} {c' : T → PlumbingPar F'} {c : T → PlumbingPar F} {ψ : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t)} {τ : X 0 → T}
    (H : NeckFamily θ₀ a K O ξ₀ 𝒟' 𝒟 x' x θ c' c ψ τ) (h : K' ⊆ K) : NeckFamily θ₀ a K' O ξ₀ 𝒟' 𝒟 x' x θ c' c ψ τ :=
  { H with par := fun ξ hξ hK => H.par ξ hξ (h hK) }

variable {T : Type*} [TopologicalSpace T] {d₀ : InterfaceData o X W} {O : Set (X 0)} {ξ₀ : X 0} {x' : nodalPts F'} {x : nodalPts F}
  {θ : T → W} {c' : T → PlumbingPar F'} {c : T → PlumbingPar F} {ψ : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t)} {τ : X 0 → T}
  {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (x₀' : D'.X.Dec) (y₀' : D'.Y.Dec)

/-- **The data of 12.2 for a family of isomorphisms.**  There are functions `A^x`, `A^y`, `U` such that near `ξ₀`, for `r ≥ 0`, the normal form holds with a
fixed `ρ`, and such that for `S₁ ≥ T₀` the transformed element for `ψ` is the transformed element of `interface_transition`.  The new parameters `r'`,
`P' = (c̃^x, c̃^y, m̃, ϑ̃)` of `d` satisfy `c(a') = c'_{x'}`. -/
theorem NeckFamily.exists_transData (H : NeckFamily d₀.θ d₀.a {ξ | 0 ≤ d₀.r ξ} O ξ₀ 𝒟' 𝒟 x' x θ c' c ψ τ) (hd : d₀.SmoothAt O ξ₀) :
    ∃ d : TransData o X W, d.toInterfaceData = d₀ ∧ d.SmoothAt O ξ₀ ∧ ∃ (ρ T₀ : ℝ) (O₀ : Set (X 0)), 0 < ρ ∧ IsOpen O₀ ∧ ξ₀ ∈ O₀ ∧ O₀ ⊆ O ∧
      ∀ ξ ∈ O₀, IsNeckForm 𝒟' 𝒟 (ψ (τ ξ)) x' x (d.Ax (d.θ ξ)) (d.Ay (d.θ ξ)) (fun q => d.U (d.θ ξ, q)) ρ ∧
        (0 ≤ d.r ξ → (c' (τ ξ)).at' x' = gluingConst (d.a' ξ) ∧ ∀ S₁, T₀ ≤ S₁ → ∀ (S₂ : ℝ) (g : (WeightedOrbit.sc o) 0) (y' : YD D' o hβ'),
          (IsIsoTransition β hβ' hγ₀ x₀ y₀ x₀' y₀' d 𝒟' 𝒟 (ψ (τ ξ)) x' x S₁ S₂ g ξ y' ↔ IsTransition β hβ' hγ₀ x₀ y₀ x₀' y₀' d S₁ S₂ g ξ y')) := by
  obtain ⟨Ax, Ay, U, ρ, hρ, hρ1, hAx, hAy, hU, hU0, hN⟩ := exists_isNeckForm H.neck H.neck_partner H.cont H.cont' H.dense
  have eθ : d₀.θ ξ₀ = θ (τ ξ₀) := H.eq_θ ξ₀ hd.mem
  let d : TransData o X W := { d₀ with Ax := Ax, Ay := Ay, U := U }
  have cr := continuousAt_of_isScSmooth hd.isOpen hd.mem hd.r
  have cP := continuousAt_of_isScSmooth hd.isOpen hd.mem hd.P
  have cθ := continuousAt_of_isScSmooth hd.isOpen hd.mem hd.θ
  have cdm := continuousAt_of_isScSmooth hd.isOpen hd.mem hd.dm
  have cdp := continuousAt_of_isScSmooth hd.isOpen hd.mem hd.dp
  have hds : d.SmoothAt O ξ₀ := ⟨hd.isOpen, hd.mem, hd.r, hd.P, hd.h, hd.θ, hd.dm, hd.dp, by rw [show d.θ ξ₀ = _ from eθ]; exact hAx,
    by rw [show d.θ ξ₀ = _ from eθ]; exact hAy, by rw [show d.θ ξ₀ = _ from eθ]; exact hU, Eventually.of_forall hU0, hd.r_zero⟩
  -- the neck relation near `ξ₀`
  have hr0 : d₀.r ξ₀ = 0 := hd.r_zero
  have zpar : ∀ q : W4, ((0 : ℝ), q) ∈ parOpen o.T := fun q => ⟨zero_mem_rhoDomain o.T_pos _, by simp⟩
  have e1 : ∀ᶠ ξ in 𝓝 ξ₀, (d₀.r ξ, d₀.dp ξ - d₀.dm ξ) ∈ rhoDomain 1 :=
    (cr.prodMk (cdp.sub cdm)).eventually ((isOpen_rhoDomain 1).mem_nhds (by beta_reduce; rw [hr0]; exact zero_mem_rhoDomain one_pos _))
  have e2 : ∀ᶠ ξ in 𝓝 ξ₀, (d₀.r ξ, d₀.P ξ) ∈ parOpen o.T :=
    (cr.prodMk cP).eventually ((isOpen_parOpen o.T).mem_nhds (by beta_reduce; rw [hr0]; exact zpar _))
  have cAx : ContinuousAt (fun ξ => polL (Ax (d₀.θ ξ))) ξ₀ :=
    polL.continuous.continuousAt.comp (ContinuousAt.comp (g := Ax) (by rw [eθ]; exact hAx.self_of_nhds.continuousAt) cθ)
  have cAy : ContinuousAt (fun ξ => polL (Ay (d₀.θ ξ))) ξ₀ :=
    polL.continuous.continuousAt.comp (ContinuousAt.comp (g := Ay) (by rw [eθ]; exact hAy.self_of_nhds.continuousAt) cθ)
  have cr' : ContinuousAt d.r' ξ₀ :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ => orbitRho 1 q.1 q.2) (f := fun ξ => (d₀.r ξ, d₀.dp ξ - d₀.dm ξ))
      (contDiffAt_orbitRho e1.self_of_nhds).continuousAt (cr.prodMk (cdp.sub cdm))
  have hr0' : d.r' ξ₀ = 0 := by
    change newR (d₀.r ξ₀) _ _ = 0; rw [hr0, newR, orbitRho_zero]
  have cP' : ContinuousAt d.P' ξ₀ := by
    have c1 : Continuous fun q : (W4 × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ × ℝ => newPar o.T o.k q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 := by
      unfold newPar; fun_prop
    exact c1.continuousAt.comp (f := fun ξ => ((d₀.P ξ, (polL (Ax (d₀.θ ξ)), polL (Ay (d₀.θ ξ)))), (d₀.dm ξ, d₀.dp ξ)))
      ((cP.prodMk (cAx.prodMk cAy)).prodMk (cdm.prodMk cdp))
  have e3 : ∀ᶠ ξ in 𝓝 ξ₀, (d.r' ξ, d.P' ξ) ∈ parOpen o.T :=
    (cr'.prodMk cP').eventually ((isOpen_parOpen o.T).mem_nhds (by beta_reduce; rw [hr0']; exact zpar _))
  have eU : ∀ᶠ ξ in 𝓝 ξ₀, ContDiffAt ℝ ∞ U (d₀.θ ξ, (0 : ℂ × ℂ)) := by
    have c1 : ContinuousAt (fun ξ => ((d₀.θ ξ, 0) : W × (ℂ × ℂ))) ξ₀ := cθ.prodMk continuousAt_const
    refine c1.eventually ?_
    beta_reduce; rw [eθ]; exact hU
  obtain ⟨O₀, hO₀s, hO₀, hξ₀⟩ := _root_.mem_nhds_iff.1 ((hd.isOpen.eventually_mem hd.mem).and (e1.and (e2.and (e3.and (eU.and (H.cont_τ.eventually hN))))))
  -- the number `T₀`
  have lim : Tendsto (fun S : ℝ => Real.exp (-2 * Real.pi * S)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds hρ))
  refine ⟨d, rfl, hds, ρ, T₀, O₀, hρ, hO₀, hξ₀, fun ξ hξ => (hO₀s hξ).1, fun ξ hξ => ?_⟩
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hO₀s hξ
  have hN' : IsNeckForm 𝒟' 𝒟 (ψ (τ ξ)) x' x (d.Ax (d.θ ξ)) (d.Ay (d.θ ξ)) (fun q => d.U (d.θ ξ, q)) ρ := by
    rw [show d.θ ξ = θ (τ ξ) from H.eq_θ ξ f0]; exact f5
  have hV : ContDiffAt ℝ ∞ (fun q => d.U (d.θ ξ, q)) 0 :=
    ContDiffAt.comp (0 : ℂ × ℂ) (g := U) (f := fun q : ℂ × ℂ => (d₀.θ ξ, q)) f4 (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨hN', fun h0 => ?_⟩
  have R : 0 < d.r ξ → NeckRel o.T o.k (d.r ξ) (d.dm ξ) (d.dp ξ) (d.P ξ) (polL (d.Ax (d.θ ξ))) (polL (d.Ay (d.θ ξ))) := fun hr =>
    ⟨hr, f1, f2.1, f3.1⟩
  exact ⟨hN'.par_new d h0 R (H.par ξ f0 h0), fun S₁ hS S₂ g y' =>
    isIsoTransition_iff hβ' hγ₀ x₀ y₀ x₀' y₀' d hN' hρ hρ1 hV (hU0 _) h0 R (H.par ξ f0 h0) (hT₀ S₁ hS) S₂ g y'⟩

universe u

include hβ in
/-- **The transition at one interface is sc-smooth, for a family of isomorphisms** (12.2, 12.3 for one interface, with 4.4).  Let
`ψ_t : S'_{c'(t)} → S_{c(t)}` be a family of isomorphisms as in `NeckFamily`, and let the data `r`, `(c^x, c^y, m, ϑ)`, `h` of the old element, the parameter
of the isomorphism and the shifts `d₋`, `d₊` be sc-smooth near `ξ₀`, `r(ξ₀) = 0`.  Then there are sc-smooth new parameters, given by the normal form
of `ψ`, with the following property.  Let `f` be an sc-smooth map from an open subset `U'` of an M-polyfold to these data, `r(f(z)) ≥ 0`, and let
`y'(z)` be the transformed element: on the necks it is `(-d₋) ∗ (w ∘ ψ)`, respectively `(-d₊) ∗ (w ∘ ψ)` on the upper disk for `r = 0`; its angle, for `r = 0`,
is mapped to the old one by the differential of `ψ`; near the boundary of the disks its remainder is the sc-smooth function `g`.  Then `y'`, and its
coretraction `K(y')`, are sc-smooth. -/
theorem NeckFamily.interface_transition (H : NeckFamily d₀.θ d₀.a {ξ | 0 ≤ d₀.r ξ} O ξ₀ 𝒟' 𝒟 x' x θ c' c ψ τ) (hd : d₀.SmoothAt O ξ₀)
    (hδ : ∀ m, o.δ m < 2 * Real.pi) (A : AveragingCoordinate (orbitLoop hγ₀)) :
    ∃ d : TransData o X W, d.toInterfaceData = d₀ ∧ d.SmoothAt O ξ₀ ∧ ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ S, T₁ ≤ S → ∃ O₁ : Set (X 0), IsOpen O₁ ∧ ξ₀ ∈ O₁ ∧ O₁ ⊆ O ∧
      (∀ ξ ∈ O₁, 0 ≤ d.r ξ → (c' (τ ξ)).at' x' = gluingConst (d.a' ξ)) ∧
      ∀ O' ⊆ O₁, IsOpen O' → ∀ g : X 0 → (WeightedOrbit.sc o) 0, IsScSmooth O' g → ∃ h' : X 0 → (WeightedOrbit.sc o) 0, IsScSmooth O' h' ∧
        ∀ {Z : Type u} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] (R : MPolyfold Z) (f : Z → X 0) (U' : Set Z),
          R.IsScSmoothOn (scPolyfold X) f U' → (∀ z ∈ U', f z ∈ O' ∧ 0 ≤ d.r (f z)) → ∀ y' : Z → YD D' o hβ',
          (∀ z ∈ U', IsIsoTransition β hβ' hγ₀ x₀ y₀ x₀' y₀' d 𝒟' 𝒟 (ψ (τ (f z))) x' x S (S + 1) (g (f z)) (f z) (y' z)) →
          R.IsScSmoothOn (yPolyfold D' o hβ') y' U' ∧
          R.IsScSmoothOn (izPolyfold D' o) (fun z => corK hβ' hγ₀ A (y' z)) (U' ∩ y' ⁻¹' wSet hβ' hγ₀ A) ∧
          (∀ z ∈ U', d.r (f z) = 0 → y' z ∈ wSet hβ' hγ₀ A) ∧
          ∀ z ∈ U', corK hβ' hγ₀ A (y' z) ∈ vSet D' o ∧ glueBar hβ' (corK hβ' hγ₀ A (y' z)) = y' z ∧
            corK hβ' hγ₀ A (y' z) = corK hβ' hγ₀ A (glueBar hβ' (newPt hγ₀ x₀' y₀' d (f z) (h' (f z)))) := by
  obtain ⟨d, hdd, hds, ρ, T₀, O₀, -, hO₀, hξ₀, hsub, key⟩ := H.exists_transData (β := β) hβ' hγ₀ x₀ y₀ x₀' y₀' hd
  obtain ⟨T₁, hT₁, main⟩ := SFT.interface_transition hβ hβ' hγ₀ x₀ y₀ x₀' y₀' d hδ hds A
  refine ⟨d, hdd, hds, max T₀ T₁, hT₁.trans (le_max_right _ _), fun S hS => ?_⟩
  obtain ⟨O₁, hO₁, hξ₁, hs₁, hg⟩ := main S ((le_max_right _ _).trans hS)
  refine ⟨O₁ ∩ O₀, hO₁.inter hO₀, ⟨hξ₁, hξ₀⟩, inter_subset_left.trans hs₁, fun ξ hξ h0 => ((key ξ hξ.2).2 h0).1, fun O' hs' hO' g hgs => ?_⟩
  obtain ⟨h', hh', hv⟩ := hg O' (hs'.trans inter_subset_left) hO' g hgs
  refine ⟨h', hh', fun {Z} _ _ _ R f U' hf hfO y' hy' => hv R f U' hf hfO y' fun z hz => ?_⟩
  exact (((key (f z) (hs' (hfO z hz).1).2).2 (hfO z hz).2).2 S ((le_max_left _ _).trans hS) _ _ _).1 (hy' z hz)

end Family

/-! ## 5. The hypotheses can be satisfied -/

section Witness

/-- If `c'_{x'}`, as a function of the parameter, is an open map near `t₀`, then the parameters with `c'_{x'} ≠ 0` are dense near `t₀`. -/
lemma frequently_ne_zero {T : Type*} [TopologicalSpace T] {f : T → ℂ} {t₀ : T} (h : ∀ᶠ t in 𝓝 t₀, 𝓝 (f t) ≤ Filter.map f (𝓝 t)) :
    ∀ᶠ t in 𝓝 t₀, f t = 0 → ∃ᶠ s in 𝓝 t, f s ≠ 0 := by
  refine h.mono fun t ht _ => ?_
  have h1 : ∃ᶠ z in 𝓝 (f t), z ≠ (0 : ℂ) := by
    rcases eq_or_ne (f t) 0 with h0 | h0
    · rw [h0]; exact frequently_iff_neBot.2 (NormedField.nhdsNE_neBot (0 : ℂ))
    · exact (isOpen_ne.eventually_mem h0).frequently
  exact Filter.frequently_map.1 (h1.filter_mono ht)

variable {m N : ℕ} {F : NodalSurface m} (𝒟 : SmallDiskStructure F) (o : WOrbitRN N)

/-- The gluing parameter with the same value at all nodes. -/
def constPar (F : NodalSurface m) (z : ℂ) : PlumbingPar F := ⟨fun _ => if ‖z‖ < 1 then z else 0, fun _ => by split_ifs with h <;> simp [h]⟩

lemma constPar_at {z : ℂ} (h : ‖z‖ < 1) (x : nodalPts F) : (constPar F z).at' x = z := if_pos h

/-- **Example** for `NeckFamily`: a nodal surface with a node, the gluing parameters `t ∈ ℂ`, `‖t‖ < 1`, the identity maps of the surfaces `S_t`; the data of the old
element are the coordinates of `ℝ × ℝ⁴ × H^{3,δ}`, and `d₋ = r`, `d₊ = c^x`.  Here `K` is the whole space. -/
theorem exists_neckFamily_id (x : nodalPts F) {ξ₀ : (rParSc o) 0} (h0 : ξ₀.1.1 = 0) :
    ∃ (d₀ : InterfaceData o (rParSc o) ℝ) (O : Set ((rParSc o) 0)) (τ : (rParSc o) 0 → ℂ), d₀.SmoothAt O ξ₀ ∧
      NeckFamily d₀.θ d₀.a univ O ξ₀ 𝒟 𝒟 x x (fun _ => (0 : ℝ)) (constPar F) (constPar F) (fun _ => id) τ := by
  have hu := isScDomain_univ (rParSc o)
  have h1 : IsScSmooth (F := ScBanach.const (ℝ × W4)) univ fun q : (rParSc o) 0 => q.1 := (fstSc _ _).isScSmooth hu
  have hc : ∀ {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'] {k : ℝ × W4 → P'}, ContDiff ℝ ∞ k →
      IsScSmooth (F := ScBanach.const P') univ fun q : (rParSc o) 0 => k q.1 := fun hk => isScSmooth_contDiff_comp hu h1 hk
  let τ : (rParSc o) 0 → ℂ := fun q => gluingConst (parGl o.T q.1)
  have hp0 : ξ₀.1 ∈ parOpen o.T := by
    have : ξ₀.1 = (0, ξ₀.1.2) := Prod.ext h0 rfl
    rw [this]; exact ⟨zero_mem_rhoDomain o.T_pos _, by simp⟩
  have τ0 : τ ξ₀ = 0 := by
    change gluingConst (orbitGluing o.T ξ₀.1.1 _ _) = 0
    rw [h0, orbitGluing_zero, gluingConst_zero]
  have cτ : ContinuousAt τ ξ₀ := continuous_gluingConst.continuousAt.comp
    (((contDiffOn_parGl o.T).continuousOn.continuousAt ((isOpen_parOpen o.T).mem_nhds hp0)).comp
      (continuousAt_of_isScSmooth isOpen_univ (mem_univ ξ₀) h1))
  obtain ⟨O, hOs, hO, hξ⟩ := _root_.mem_nhds_iff.1 (cτ.norm.eventually (gt_mem_nhds (show ‖τ ξ₀‖ < 1 by rw [τ0, norm_zero]; exact one_pos)))
  have hdO := isScDomain_open (X := rParSc o) hO
  have res : ∀ {G : ScBanach} {f : (rParSc o) 0 → G 0}, IsScSmooth univ f → IsScSmooth O f := fun hf => IsScSmooth.of_subset hdO (subset_univ _) hf
  have near : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < 1 := Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun _ hz => mem_ball_zero_iff.1 hz
  have nk : ∀ y : nodalPts F, NeckFactorAt 𝒟 𝒟 (fun _ : ℂ => (0 : ℝ)) (constPar F) (constPar F) (fun _ => id) (τ ξ₀) y y := fun y => by
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, 1 / 2, by norm_num, by norm_num, Eventually.of_forall fun _ => contDiffAt_const,
      Eventually.of_forall fun _ => contDiffAt_const, Eventually.of_forall fun _ => contDiffAt_const, fun _ => rfl, ?_,
      Eventually.of_forall fun t => ⟨by simp, fun z hz hz' => ?_⟩⟩
    · rw [τ0, constPar_at (by simp)]
    have h2 : ‖z‖ < 1 := hz.trans (by norm_num)
    have h3 : 𝒟.pt y z ∈ 𝒟.dom (constPar F t) := (mem_dom_iff (pt_mem_cdisk h2.le h2.le)).2 fun h4 => by
      rw [chart_pt h2.le]
      have := hz' h4
      have h5 := norm_nonneg ((constPar F t).at' y)
      rw [div_div_eq_mul_div, div_one] at this
      linarith
    simp only [neckFactor, add_zero, Complex.exp_zero, mul_one]
    exact ⟨h3, h2, h3, rfl⟩
  have ev : ∀ᶠ t in 𝓝 (0 : ℂ), (fun s => (constPar F s).at' x) =ᶠ[𝓝 t] id :=
    near.eventually_nhds.mono fun t ht => ht.mono fun s hs => constPar_at hs x
  refine ⟨⟨fun q => q.1.1, fun q => q.1.2, fun q => q.2, fun _ => 0, fun q => q.1.1, fun q => q.1.2.1⟩, O, τ,
    ⟨hO, hξ, res (hc contDiff_fst), res (hc contDiff_snd), res ((sndSc _ _).isScSmooth hu), res (hc contDiff_const), res (hc contDiff_fst),
      res (hc (contDiff_fst.comp contDiff_snd)), h0⟩,
    ⟨nk x, nk _, Eventually.of_forall fun _ => continuousAt_const, ?_, ?_, cτ, fun _ _ => rfl, fun ξ hξ' _ => constPar_at (hOs hξ') x⟩⟩
  · rw [τ0]; exact ev.mono fun t ht => continuousAt_id.congr ht.symm
  · refine frequently_ne_zero ?_
    rw [τ0]
    exact ev.mono fun t ht => by rw [Filter.map_congr ht, Filter.map_id]; exact (congrArg 𝓝 ht.self_of_nhds).le

end Witness

end SFT
