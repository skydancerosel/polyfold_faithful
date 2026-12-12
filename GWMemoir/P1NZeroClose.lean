import GWMemoir.P1NZeroReg

/-!
# `C¹`-closeness of `M ∘ exp_u(η)` to `M ∘ u` on the disc cores

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68).  Let
`u : S → Q` be smooth, `A` a section atlas along `u` with discs in charts, `L` a local addition
of `Q`, and `M : Q → Q'` smooth.  For a continuous section `η` represented by a block tuple `v`
write `V = φ_{q'} ∘ M ∘ exp_u(η)` and `V₀ = φ_{q'} ∘ M ∘ u`.

## The reading

For a disc centre `z` and a chart `φ_i` of the surface, near a point `x` of the chart,
`V ∘ φ_i⁻¹ = T(ã, c̃ ∘ τ)` and `V₀ ∘ φ_i⁻¹ = T(ã, 0)`, where `T = p1nzT (u z) M q'`,
`ã = p1nzcA u z i = φ_{u(z)} ∘ u ∘ φ_i⁻¹`, `τ = p1nzcTau z i = φ_z ∘ φ_i⁻¹` and
`c̃ = p1nzRd u z η` (`p1nzc_hasFDerivAt`, `p1nzc_hasFDerivAt_zero`, with the derivatives by the
chain rule).

## The statements

* **`p1nz_exists_close`**: for a compact set `K_p` of points of the core of the disc `k` whose
  points lie in the chart `φ_i`, with `M ∘ u` in the chart `φ_{q'}` there, and `ε > 0`, there is
  `r > 0` such that for `‖v‖ < r`, on `K_p`: `M ∘ exp_u(η)` lies in the chart `φ_{q'}`,
  `‖V - V₀‖ < ε`, `V ∘ φ_i⁻¹` is differentiable and `‖D(V ∘ φ_i⁻¹) - D(V₀ ∘ φ_i⁻¹)‖ < ε`.  The
  proof is the tube lemma for the continuous map
  `(x, c, B) ↦ (T(ã x, c), DT(ã x, c) ∘ (Dã(x), B))` and the `C¹` bound `p1nz_disc_bound`.
* **`p1nz_exists_close_neck`**: on a neck `s ≥ s₀ + 1` and at its nodal point, if `M ∘ u` lies
  in the chart `φ_{q'}` there: for `‖v‖ < r`, `M ∘ exp_u(η)` lies in the chart and
  `‖V - V₀‖ < 1` (`p1nz_exists_rad_neck`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

section Close

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (L : LocalAddition E Q)
  {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q']
variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. The reading in a chart of the surface -/

/-- `ã = φ_{u(z)} ∘ u ∘ φ_i⁻¹`: the map `u` read in the chart of the surface at `i` and the
chart of `Q` at `u(z)`. -/
def p1nzcA (u : X.S → Q) (z i : X.S) (x : E2) : E :=
  extChartAt 𝓘(ℝ, E) (u z) (u (X.areaPt i x))

/-- `τ = φ_z ∘ φ_i⁻¹`: the transition between the charts of the surface at `i` and at `z`. -/
def p1nzcTau (z i : X.S) (x : E2) : E2 := extChartAt 𝓘(ℝ, E2) z (X.areaPt i x)

lemma p1nzc_contMDiffAt_areaPt {i : X.S} {x : E2} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) i).target) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (X.areaPt i) x :=
  (contMDiffOn_extChartAt_symm (n := ∞) i).contMDiffAt ((isOpen_extChartAt_target i).mem_nhds hx)

lemma contDiffAt_p1nzcA {u : X.S → Q} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {z i : X.S} {x : E2}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hy : u (X.areaPt i x) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source) :
    ContDiffAt ℝ ∞ (p1nzcA (E := E) u z i) x := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) (u z)) (u (X.areaPt i x)) :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact hy)
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E) (u z))
    (f := fun x => u (X.areaPt i x)) (I' := 𝓘(ℝ, E)) x h1
    (ContMDiffAt.comp (g := u) (f := X.areaPt i) (I' := 𝓘(ℝ, E2)) x (hu _)
      (p1nzc_contMDiffAt_areaPt hx)))

lemma contDiffAt_p1nzcTau {z i : X.S} {x : E2} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hz : X.areaPt i x ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    ContDiffAt ℝ ∞ (p1nzcTau (X := X) z i) x := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z) (X.areaPt i x) :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact hz)
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) z)
    (f := X.areaPt i) x h1 (p1nzc_contMDiffAt_areaPt hx))

lemma p1nzc_continuousAt_areaPt {i : X.S} {x : E2} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) i).target) :
    ContinuousAt (X.areaPt i) x := (p1nzc_contMDiffAt_areaPt hx).continuousAt

variable {L}

/-- **The reading of `φ_{q'} ∘ M ∘ u`** in the chart at `i`: it is `T(ã, 0)` near `x`,
`T = p1nzT (u z) M q'`. -/
lemma p1nzc_hasFDerivAt_zero {u : X.S → Q} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {M : Q → Q'}
    (hM : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ M) {z i : X.S} {q' : Q'} {x : E2}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hy : u (X.areaPt i x) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source)
    (hdom : (p1nzcA (E := E) u z i x, (0 : E)) ∈ p1nzU (E' := E') L (u z) M q') :
    HasFDerivAt ((fun y => extChartAt 𝓘(ℝ, E') q' (M (u y))) ∘ X.areaPt i)
      ((fderiv ℝ (p1nzT (E' := E') L (u z) M q') (p1nzcA (E := E) u z i x, 0)).comp
        ((fderiv ℝ (p1nzcA (E := E) u z i) x).prod (0 : E2 →L[ℝ] E))) x := by
  have hA := contDiffAt_p1nzcA hu hx hy
  have hTd : DifferentiableAt ℝ (p1nzT (E' := E') L (u z) M q') (p1nzcA (E := E) u z i x, 0) :=
    (contDiffAt_p1nzT hM hdom).differentiableAt (by simp)
  have hAd : HasFDerivAt (p1nzcA (E := E) u z i) (fderiv ℝ (p1nzcA (E := E) u z i) x) x :=
    (hA.differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun x' => p1nzT (E' := E') L (u z) M q' (p1nzcA (E := E) u z i x', (0 : E)))
      ((fderiv ℝ (p1nzT (E' := E') L (u z) M q') (p1nzcA (E := E) u z i x, 0)).comp
        ((fderiv ℝ (p1nzcA (E := E) u z i) x).prod (0 : E2 →L[ℝ] E))) x :=
    HasFDerivAt.comp (g := p1nzT (E' := E') L (u z) M q') x hTd.hasFDerivAt
      (hAd.prodMk (hasFDerivAt_const (0 : E) x))
  refine h1.congr_of_eventuallyEq ?_
  have hsrc : ∀ᶠ x' in 𝓝 x, u (X.areaPt i x') ∈ (extChartAt 𝓘(ℝ, E) (u z)).source :=
    (ContinuousAt.comp (g := u) hu.continuous.continuousAt
      (p1nzc_continuousAt_areaPt hx)).preimage_mem_nhds
      ((isOpen_extChartAt_source _).mem_nhds hy)
  filter_upwards [hsrc] with x' h'
  simp only [Function.comp_apply, p1nzT, p1nzcA]
  rw [qE_zero L (u z) ((extChartAt 𝓘(ℝ, E) (u z)).map_source h'),
    (extChartAt 𝓘(ℝ, E) (u z)).left_inv h']

/-- **The reading of `φ_{q'} ∘ M ∘ exp_u(η)`** in the chart at `i`: it is `T(ã, c̃ ∘ τ)` near `x`,
`c̃ = p1nzRd u z η`. -/
lemma p1nzc_hasFDerivAt {u : X.S → Q} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {M : Q → Q'}
    (hM : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ M) (η : Section E X) {z i : X.S} {q' : Q'} {x : E2}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hz : X.areaPt i x ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hy : u (X.areaPt i x) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source)
    (hd : DifferentiableAt ℝ (p1nzRd u z η) (p1nzcTau (X := X) z i x))
    (hdom : (p1nzcA (E := E) u z i x, p1nzRd u z η (p1nzcTau (X := X) z i x)) ∈
      p1nzU (E' := E') L (u z) M q') :
    HasFDerivAt ((fun y => extChartAt 𝓘(ℝ, E') q' (M (L.ex ⟨u y, η y⟩))) ∘ X.areaPt i)
      ((fderiv ℝ (p1nzT (E' := E') L (u z) M q')
          (p1nzcA (E := E) u z i x, p1nzRd u z η (p1nzcTau (X := X) z i x))).comp
        ((fderiv ℝ (p1nzcA (E := E) u z i) x).prod
          ((fderiv ℝ (p1nzRd u z η) (p1nzcTau (X := X) z i x)).comp
            (fderiv ℝ (p1nzcTau (X := X) z i) x)))) x := by
  have hA := contDiffAt_p1nzcA hu hx hy
  have hτ := contDiffAt_p1nzcTau hx hz
  have hTd : DifferentiableAt ℝ (p1nzT (E' := E') L (u z) M q')
      (p1nzcA (E := E) u z i x, p1nzRd u z η (p1nzcTau (X := X) z i x)) :=
    (contDiffAt_p1nzT hM hdom).differentiableAt (by simp)
  have hAd : HasFDerivAt (p1nzcA (E := E) u z i) (fderiv ℝ (p1nzcA (E := E) u z i) x) x :=
    (hA.differentiableAt (by simp)).hasFDerivAt
  have hτd : HasFDerivAt (p1nzcTau (X := X) z i) (fderiv ℝ (p1nzcTau (X := X) z i) x) x :=
    (hτ.differentiableAt (by simp)).hasFDerivAt
  have hcd : HasFDerivAt (fun x' => p1nzRd u z η (p1nzcTau (X := X) z i x'))
      ((fderiv ℝ (p1nzRd u z η) (p1nzcTau (X := X) z i x)).comp
        (fderiv ℝ (p1nzcTau (X := X) z i) x)) x := hd.hasFDerivAt.comp x hτd
  have h1 : HasFDerivAt (fun x' => p1nzT (E' := E') L (u z) M q'
        (p1nzcA (E := E) u z i x', p1nzRd u z η (p1nzcTau (X := X) z i x')))
      ((fderiv ℝ (p1nzT (E' := E') L (u z) M q')
          (p1nzcA (E := E) u z i x, p1nzRd u z η (p1nzcTau (X := X) z i x))).comp
        ((fderiv ℝ (p1nzcA (E := E) u z i) x).prod
          ((fderiv ℝ (p1nzRd u z η) (p1nzcTau (X := X) z i x)).comp
            (fderiv ℝ (p1nzcTau (X := X) z i) x)))) x :=
    HasFDerivAt.comp (g := p1nzT (E' := E') L (u z) M q') x hTd.hasFDerivAt (hAd.prodMk hcd)
  refine h1.congr_of_eventuallyEq ?_
  have hcA := p1nzc_continuousAt_areaPt (X := X) hx
  have hsrc : ∀ᶠ x' in 𝓝 x, u (X.areaPt i x') ∈ (extChartAt 𝓘(ℝ, E) (u z)).source :=
    (ContinuousAt.comp (g := u) hu.continuous.continuousAt hcA).preimage_mem_nhds
      ((isOpen_extChartAt_source _).mem_nhds hy)
  have hsz : ∀ᶠ x' in 𝓝 x, X.areaPt i x' ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
    hcA.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds hz)
  have hpair : ContinuousAt (fun x' => (p1nzcA (E := E) u z i x',
      p1nzRd u z η (p1nzcTau (X := X) z i x'))) x :=
    hAd.continuousAt.prodMk hcd.continuousAt
  have hdm : ∀ᶠ x' in 𝓝 x, (p1nzcA (E := E) u z i x', p1nzRd u z η (p1nzcTau (X := X) z i x')) ∈
      S2Q.qDom L (u z) :=
    hpair.preimage_mem_nhds ((S2Q.isOpen_qDom L (u z)).mem_nhds hdom.1)
  filter_upwards [hsrc, hsz, hdm] with x' h1' h2' h3'
  have e : (p1nzcA (E := E) u z i x', p1nzRd u z η (p1nzcTau (X := X) z i x')) =
      p1nzG u z η (X.areaPt i x') := by
    simp only [p1nzcA, p1nzRd, p1nzcTau, p1nzG]
    rw [(extChartAt 𝓘(ℝ, E2) z).left_inv h2']
  simp only [Function.comp_apply]
  rw [p1nz_ex_eq L u z η h1', ← e, p1nzT_eq M q' h3']

/-! ## 2. The radius -/

/-- `A.prod B = inl ∘ A + inr ∘ B`. -/
lemma p1nzc_prod_eq {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : F →L[ℝ] G) (B : F →L[ℝ] H) :
    A.prod B = (ContinuousLinearMap.inl ℝ G H).comp A + (ContinuousLinearMap.inr ℝ G H).comp B := by
  ext x <;> simp

variable (L) (hT : ChartsOnto X) {u : X.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {A : SectionAtlas (E := E) X u}
  (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hT hu hA in
/-- **`C¹`-closeness on a compact part of a disc core.**  Let `K_p` be a compact set of points
`p` of the core of the disc `k` whose points `y_p` lie in the chart `φ_i` of the surface, with
`M(u(y_p))` in the chart `φ_{q'}`.  For `ε > 0` there is `r > 0` such that for every continuous
section `η` represented by `v` with `‖v‖ < r` and every `p ∈ K_p`: `M(exp_u(η)(y_p))` lies in
the chart `φ_{q'}`, the reading `V = φ_{q'} ∘ M ∘ exp_u(η)` is within `ε` of
`V₀ = φ_{q'} ∘ M ∘ u` at `y_p`, `V ∘ φ_i⁻¹` is differentiable at `φ_i(y_p)`, and
`‖D(V ∘ φ_i⁻¹) - D(V₀ ∘ φ_i⁻¹)‖ < ε` there. -/
theorem p1nz_exists_close {M : Q → Q'} (hM : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ M) (k : Fin A.nd)
    (i : X.S) (q' : Q') {Kp : Set (ℝ × ℝ)} (hKp : IsCompact Kp)
    (hKd : ∀ p ∈ Kp, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16)
    (hKi : ∀ p ∈ Kp, X.discPt (A.center k) (A.ε k) p ∈ (extChartAt 𝓘(ℝ, E2) i).source)
    (hKq : ∀ p ∈ Kp, M (u (X.discPt (A.center k) (A.ε k) p)) ∈
      (extChartAt 𝓘(ℝ, E') q').source) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsContSection u η →
      IsRep η v → ‖v‖ < r → ∀ p ∈ Kp,
        M (L.ex ⟨u (X.discPt (A.center k) (A.ε k) p), η (X.discPt (A.center k) (A.ε k) p)⟩) ∈
          (extChartAt 𝓘(ℝ, E') q').source ∧
        ‖extChartAt 𝓘(ℝ, E') q' (M (L.ex ⟨u (X.discPt (A.center k) (A.ε k) p),
            η (X.discPt (A.center k) (A.ε k) p)⟩)) -
          extChartAt 𝓘(ℝ, E') q' (M (u (X.discPt (A.center k) (A.ε k) p)))‖ < ε ∧
        DifferentiableAt ℝ ((fun y => extChartAt 𝓘(ℝ, E') q' (M (L.ex ⟨u y, η y⟩))) ∘ X.areaPt i)
          (extChartAt 𝓘(ℝ, E2) i (X.discPt (A.center k) (A.ε k) p)) ∧
        ‖fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E') q' (M (L.ex ⟨u y, η y⟩))) ∘ X.areaPt i)
            (extChartAt 𝓘(ℝ, E2) i (X.discPt (A.center k) (A.ε k) p)) -
          fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E') q' (M (u y))) ∘ X.areaPt i)
            (extChartAt 𝓘(ℝ, E2) i (X.discPt (A.center k) (A.ε k) p))‖ < ε := by
  obtain ⟨z, hz⟩ : ∃ z, z = A.center k := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = A.ε k := ⟨_, rfl⟩
  have hAk : ∀ p ∈ KP, u (X.discPt z ε' p) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source := by
    rw [hz, hε']; exact hA k
  obtain ⟨K, hK0, hK⟩ := p1nz_disc_bound hT hu hA δ h0 hmono
  have hK' : ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsContSection u η → IsRep η v →
      ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        DifferentiableAt ℝ (p1nzRd u z η) (X.place z ε' p) ∧
        ‖p1nzRd u z η (X.place z ε' p)‖ ≤ K * ‖v‖ ∧
        ‖fderiv ℝ (p1nzRd u z η) (X.place z ε' p)‖ ≤ K * ‖v‖ := by
    rw [hz, hε']; exact fun η v hc hr p hp => hK η v hc hr k p hp
  rw [← hz, ← hε'] at hKi hKq ⊢
  clear hK hz hε'
  set T := p1nzT (E' := E') L (u z) M q' with hTdef
  set a := p1nzcA (E := E) u z i with ha
  set τ := p1nzcTau (X := X) z i with hτ
  set xp : ℝ × ℝ → E2 := fun p => extChartAt 𝓘(ℝ, E2) i (X.discPt z ε' p) with hxp
  have hpt : ∀ p ∈ Kp, xp p ∈ (extChartAt 𝓘(ℝ, E2) i).target ∧
      X.areaPt i (xp p) = X.discPt z ε' p := fun p hp =>
    ⟨(extChartAt 𝓘(ℝ, E2) i).map_source (hKi p hp), (extChartAt 𝓘(ℝ, E2) i).left_inv (hKi p hp)⟩
  have hys : ∀ p ∈ Kp, u (X.areaPt i (xp p)) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source := fun p hp => by
    rw [(hpt p hp).2]; exact hAk p (closedDisc_sub_KP (p1sa_core_sub (hKd p hp)))
  have hzs : ∀ p ∈ Kp, X.areaPt i (xp p) ∈ (extChartAt 𝓘(ℝ, E2) z).source := fun p hp => by
    rw [(hpt p hp).2]; exact discPt_mem_source hT _ _ _
  have hτp : ∀ p ∈ Kp, τ (xp p) = X.place z ε' p := fun p hp => by
    simp only [hτ, p1nzcTau]
    rw [(hpt p hp).2, extChartAt_discPt hT]
  have hT0 : ∀ p ∈ Kp, T (a (xp p), 0) =
      extChartAt 𝓘(ℝ, E') q' (M (u (X.discPt z ε' p))) := fun p hp => by
    simp only [hTdef, p1nzT, ha, p1nzcA]
    rw [qE_zero L (u z) ((extChartAt 𝓘(ℝ, E) (u z)).map_source (hys p hp)),
      (extChartAt 𝓘(ℝ, E) (u z)).left_inv (hys p hp), (hpt p hp).2]
  have h0U : ∀ p ∈ Kp, (a (xp p), (0 : E)) ∈ p1nzU (E' := E') L (u z) M q' := fun p hp => by
    have ht := (extChartAt 𝓘(ℝ, E) (u z)).map_source (hys p hp)
    refine mem_p1nzU (zero_mem_qDom L _ ht) ?_
    have e1 : qEx L (u z) (a (xp p), 0) = u (X.discPt z ε' p) :=
      (qEx_zero L (u z) ht).trans (((extChartAt 𝓘(ℝ, E) (u z)).left_inv (hys p hp)).trans
        (congrArg u (hpt p hp).2))
    rw [e1]
    exact hKq p hp
  set Kx := xp '' Kp with hKxdef
  have hKx : IsCompact Kx := hKp.image_of_continuousOn fun p hp =>
    (ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E2) i) (continuousAt_extChartAt' (hKi p hp))
      (continuous_discPt hT z ε').continuousAt).continuousWithinAt
  set g : E2 × (E × (E2 →L[ℝ] E)) → E × E := fun t => (a t.1, t.2.1) with hg
  set Dg : E2 × (E × (E2 →L[ℝ] E)) → (E2 →L[ℝ] E × E) :=
    fun t => (fderiv ℝ a t.1).prod t.2.2 with hDg
  set Fd : E2 × (E × (E2 →L[ℝ] E)) → (E2 →L[ℝ] E') :=
    fun t => (fderiv ℝ T (g t)).comp (Dg t) with hFd
  set pr : E2 × (E × (E2 →L[ℝ] E)) → E2 × (E × (E2 →L[ℝ] E)) := fun t => (t.1, (0, 0)) with hpr
  set O : Set (E2 × (E × (E2 →L[ℝ] E))) := {t | g t ∈ p1nzU (E' := E') L (u z) M q' ∧
    ‖T (g t) - T (g (pr t))‖ < ε ∧ ‖Fd t - Fd (pr t)‖ < ε} with hO
  have hOn : ∀ x ∈ Kx, (x, ((0 : E), (0 : E2 →L[ℝ] E))) ∈ interior O := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_interior_iff_mem_nhds]
    have hax := contDiffAt_p1nzcA hu (hpt p hp).1 (hys p hp)
    have hac : ContinuousAt a (xp p) := hax.continuousAt
    have hfa : ContinuousAt (fderiv ℝ a) (xp p) :=
      (hax.fderiv_right (m := 0) (by simp)).continuousAt
    have hTx := contDiffAt_p1nzT hM (h0U p hp)
    have hgc : ContinuousAt g (xp p, ((0 : E), (0 : E2 →L[ℝ] E))) :=
      show ContinuousAt (fun t : E2 × (E × (E2 →L[ℝ] E)) => (a t.1, t.2.1)) _ from
        ContinuousAt.prodMk (ContinuousAt.comp (g := a) (f := Prod.fst) hac continuousAt_fst)
          (continuous_fst.comp continuous_snd).continuousAt
    have hDgc : ContinuousAt Dg (xp p, ((0 : E), (0 : E2 →L[ℝ] E))) := by
      have e : Dg = fun t => (ContinuousLinearMap.inl ℝ E E).comp (fderiv ℝ a t.1) +
          (ContinuousLinearMap.inr ℝ E E).comp t.2.2 := funext fun t => p1nzc_prod_eq _ _
      rw [e]
      exact (continuousAt_const.clm_comp
        (ContinuousAt.comp (g := fderiv ℝ a) (f := Prod.fst) hfa continuousAt_fst)).add
        (continuousAt_const.clm_comp (continuous_snd.comp continuous_snd).continuousAt)
    have hTc : ContinuousAt (fun t => T (g t)) (xp p, ((0 : E), (0 : E2 →L[ℝ] E))) :=
      ContinuousAt.comp (g := T) hTx.continuousAt hgc
    have hFc : ContinuousAt Fd (xp p, ((0 : E), (0 : E2 →L[ℝ] E))) :=
      (ContinuousAt.comp (g := fderiv ℝ T) (f := g)
        (x := (xp p, ((0 : E), (0 : E2 →L[ℝ] E))))
        (hTx.fderiv_right (m := 0) (by simp)).continuousAt hgc).clm_comp hDgc
    have hprc : ContinuousAt pr (xp p, ((0 : E), (0 : E2 →L[ℝ] E))) :=
      continuousAt_fst.prodMk continuousAt_const
    have hpr0 : pr (xp p, ((0 : E), (0 : E2 →L[ℝ] E))) = (xp p, (0, 0)) := rfl
    have h1 : ∀ᶠ t in 𝓝 (xp p, ((0 : E), (0 : E2 →L[ℝ] E))),
        g t ∈ p1nzU (E' := E') L (u z) M q' :=
      hgc.preimage_mem_nhds ((isOpen_p1nzU _ hM.continuous q').mem_nhds (h0U p hp))
    have h2 : ∀ᶠ t in 𝓝 (xp p, ((0 : E), (0 : E2 →L[ℝ] E))),
        ‖T (g t) - T (g (pr t))‖ < ε := by
      have hc : ContinuousAt (fun t => ‖T (g t) - T (g (pr t))‖)
          (xp p, ((0 : E), (0 : E2 →L[ℝ] E))) :=
        (hTc.sub (ContinuousAt.comp (g := fun t => T (g t)) (by rw [hpr0]; exact hTc) hprc)).norm
      exact hc.eventually_lt continuousAt_const (by simp [hpr0, hε])
    have h3 : ∀ᶠ t in 𝓝 (xp p, ((0 : E), (0 : E2 →L[ℝ] E))), ‖Fd t - Fd (pr t)‖ < ε := by
      have hc : ContinuousAt (fun t => ‖Fd t - Fd (pr t)‖)
          (xp p, ((0 : E), (0 : E2 →L[ℝ] E))) :=
        (hFc.sub (ContinuousAt.comp (g := Fd) (by rw [hpr0]; exact hFc) hprc)).norm
      exact hc.eventually_lt continuousAt_const (by simp [hpr0, hε])
    filter_upwards [h1, h2, h3] with t m1 m2 m3 using ⟨m1, m2, m3⟩
  obtain ⟨r₁, hr₁, htube⟩ := p1nz_tube hKx isOpen_interior hOn
  have hτc : ContinuousOn (fun x => fderiv ℝ τ x) Kx := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((contDiffAt_p1nzcTau (hpt p hp).1 (hzs p hp)).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hKx.exists_bound_of_continuousOn hτc
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  refine ⟨r₁ / (K * (1 + C') + 1), by positivity, fun η v hc hr hv p hp => ?_⟩
  obtain ⟨hd, hb0, hb1⟩ := hK' η v hc hr p (hKd p hp)
  have hx := (hpt p hp).1
  rw [← hτp p hp] at hd hb0 hb1
  have hKv : K * ‖v‖ * (1 + C') ≤ r₁ := by
    have h1 : ‖v‖ * (K * (1 + C') + 1) < r₁ := (lt_div_iff₀ (by positivity)).1 hv
    nlinarith [norm_nonneg v]
  have hKv0 : 0 ≤ K * ‖v‖ := mul_nonneg hK0 (norm_nonneg v)
  have hcn : ‖p1nzRd u z η (τ (xp p))‖ ≤ r₁ := by nlinarith
  have hBn : ‖(fderiv ℝ (p1nzRd u z η) (τ (xp p))).comp (fderiv ℝ τ (xp p))‖ ≤ r₁ := by
    calc ‖(fderiv ℝ (p1nzRd u z η) (τ (xp p))).comp (fderiv ℝ τ (xp p))‖
        ≤ ‖fderiv ℝ (p1nzRd u z η) (τ (xp p))‖ * ‖fderiv ℝ τ (xp p)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (K * ‖v‖) * C' := mul_le_mul hb1 ((hC _ ⟨p, hp, rfl⟩).trans (le_max_left _ _))
          (norm_nonneg _) hKv0
      _ ≤ r₁ := by nlinarith
  obtain ⟨m1, m2, m3⟩ := interior_subset (htube (xp p) ⟨p, hp, rfl⟩
    (p1nzRd u z η (τ (xp p)), (fderiv ℝ (p1nzRd u z η) (τ (xp p))).comp (fderiv ℝ τ (xp p)))
    (by rw [Prod.norm_def]; exact max_le hcn hBn))
  have hF := p1nzc_hasFDerivAt hu hM η hx (hzs p hp) (hys p hp) hd m1
  have hF0 := p1nzc_hasFDerivAt_zero hu hM hx (hys p hp) (h0U p hp)
  have hy' : u (X.discPt z ε' p) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source := by
    rw [← (hpt p hp).2]; exact hys p hp
  have e : (a (xp p), p1nzRd u z η (τ (xp p))) = p1nzG u z η (X.discPt z ε' p) := by
    simp only [ha, p1nzcA, p1nzRd, hτ, p1nzcTau, p1nzG]
    rw [(extChartAt 𝓘(ℝ, E2) z).left_inv (hzs p hp), (hpt p hp).2]
  have eV : T (a (xp p), p1nzRd u z η (τ (xp p))) = extChartAt 𝓘(ℝ, E') q'
      (M (L.ex ⟨u (X.discPt z ε' p), η (X.discPt z ε' p)⟩)) :=
    (p1nzT_eq M q' m1.1).trans (congrArg (fun w => extChartAt 𝓘(ℝ, E') q' (M w))
      ((congrArg (qEx L (u z)) e).trans (p1nz_ex_eq L u z η hy').symm))
  refine ⟨?_, ?_, hF.differentiableAt, ?_⟩
  · have := p1nzU_ex m1
    rw [p1nz_ex_eq L u z η hy', ← e]
    exact this
  · rw [← eV, ← hT0 p hp]
    exact m2
  · rw [hF.fderiv, hF0.fderiv]
    exact m3

include hu in
/-- **`C⁰`-closeness on a neck.**  If `M(u(y))` lies in the chart `φ_{q'}` for the nodal point
`y = x_j` and the points `y` of the neck `s ≥ s₀ + 1`, there is `r > 0` such that for every
continuous section `η` represented by `v` with `‖v‖ < r` and every such `y`:
`M(exp_u(η)(y))` lies in the chart `φ_{q'}` and `‖V(y) - V₀(y)‖ < 1`. -/
theorem p1nz_exists_close_neck {M : Q → Q'} (hM : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ M)
    (j : Fin A.nn) (q' : Q')
    (hq0 : M (u (A.node j)) ∈ (extChartAt 𝓘(ℝ, E') q').source)
    (hq : ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 →
      M (u (X.polar (A.hol j) p)) ∈ (extChartAt 𝓘(ℝ, E') q').source) :
    ∃ r > 0, ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsContSection u η →
      IsRep η v → ‖v‖ < r → ∀ y : X.S,
        (y = A.node j ∨ ∃ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 ∧ y = X.polar (A.hol j) p) →
        M (L.ex ⟨u y, η y⟩) ∈ (extChartAt 𝓘(ℝ, E') q').source ∧
        ‖extChartAt 𝓘(ℝ, E') q' (M (L.ex ⟨u y, η y⟩)) -
          extChartAt 𝓘(ℝ, E') q' (M (u y))‖ < 1 := by
  set z := A.node j with hz
  set T := p1nzT (E' := E') L (u z) M q' with hTdef
  set W : Set (E × E) := p1nzU (E' := E') L (u z) M q' ∩
    (fun xc : E × E => (xc.1, (0 : E))) ⁻¹' p1nzU (E' := E') L (u z) M q' with hW
  have hWo : IsOpen W := (isOpen_p1nzU _ hM.continuous q').inter
    ((isOpen_p1nzU _ hM.continuous q').preimage (by fun_prop))
  have hfc : ContinuousOn (fun xc : E × E => T xc - T (xc.1, 0)) W := fun xc hxc =>
    (((contDiffAt_p1nzT hM hxc.1).continuousAt).sub
      (ContinuousAt.comp (g := T) (f := fun xc : E × E => (xc.1, (0 : E)))
        (contDiffAt_p1nzT hM hxc.2).continuousAt (by fun_prop))).continuousWithinAt
  set O : Set (E × E) := W ∩ (fun xc : E × E => T xc - T (xc.1, 0)) ⁻¹' ball 0 1 with hO
  have hOo : IsOpen O := hfc.isOpen_inter_preimage hWo isOpen_ball
  have hsrc : ∀ y : X.S, (y = z ∨ ∃ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 ∧ y = X.polar (A.hol j) p) →
      u y ∈ (extChartAt 𝓘(ℝ, E) (u z)).source ∧ M (u y) ∈ (extChartAt 𝓘(ℝ, E') q').source := by
    rintro y (rfl | ⟨p, hp, rfl⟩)
    · exact ⟨mem_extChartAt_source _, hq0⟩
    · exact ⟨(A.neck_chart j p (by linarith)).2, hq p hp⟩
  have hT0 : ∀ y : X.S, u y ∈ (extChartAt 𝓘(ℝ, E) (u z)).source →
      T (extChartAt 𝓘(ℝ, E) (u z) (u y), 0) = extChartAt 𝓘(ℝ, E') q' (M (u y)) := fun y hy => by
    simp only [hTdef, p1nzT]
    rw [qE_zero L (u z) ((extChartAt 𝓘(ℝ, E) (u z)).map_source hy),
      (extChartAt 𝓘(ℝ, E) (u z)).left_inv hy]
  have hmem : ∀ y : X.S, (y = z ∨ ∃ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 ∧ y = X.polar (A.hol j) p) →
      (extChartAt 𝓘(ℝ, E) (u z) (u y), (0 : E)) ∈ O := fun y hy => by
    obtain ⟨h1, h2⟩ := hsrc y hy
    have ht := (extChartAt 𝓘(ℝ, E) (u z)).map_source h1
    have hU : (extChartAt 𝓘(ℝ, E) (u z) (u y), (0 : E)) ∈ p1nzU (E' := E') L (u z) M q' := by
      refine mem_p1nzU (zero_mem_qDom L _ ht) ?_
      rw [qEx_zero L _ ht, (extChartAt 𝓘(ℝ, E) (u z)).left_inv h1]
      exact h2
    refine ⟨⟨hU, hU⟩, ?_⟩
    simp only [mem_preimage, sub_self]
    exact mem_ball_self one_pos
  obtain ⟨r, hr, h⟩ := p1nz_exists_rad_neck hu δ h0 hmono j hOo (hmem z (Or.inl rfl))
    fun p hp => hmem _ (Or.inr ⟨p, hp, rfl⟩)
  refine ⟨r, hr, fun η v hc hrep hv y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hsrc y hy
  have hG : p1nzG u z η y ∈ O := by
    obtain ⟨g0, g1⟩ := h η v hc hrep hv
    rcases hy with rfl | ⟨p, hp, rfl⟩
    · exact g0
    · exact g1 p hp
  obtain ⟨⟨m1, -⟩, m2⟩ := hG
  have eV : T (p1nzG u z η y) = extChartAt 𝓘(ℝ, E') q' (M (L.ex ⟨u y, η y⟩)) :=
    (p1nzT_eq M q' m1.1).trans (congrArg (fun w => extChartAt 𝓘(ℝ, E') q' (M w))
      (p1nz_ex_eq L u z η h1).symm)
  refine ⟨?_, ?_⟩
  · have := p1nzU_ex m1
    rw [p1nz_ex_eq L u z η h1]
    exact this
  · rw [← eV, ← hT0 y h1]
    have := mem_ball_zero_iff.1 m2
    exact this

end Close

end GWMemoir
