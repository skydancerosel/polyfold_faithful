import GWMemoir.General.GluedLinearFamily
import GWMemoir.General.HolAtlasExists

/-!
# Smaller discs at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 and §4.4.  The estimates near the nodal points
are made on small discs, on which `u` is close to its value at the nodal point.  Replacing the holomorphic coordinate `z`
by `e^{2π s₀} z` replaces the positive polar coordinate `(s, t)` by `(s - s₀, t)`.  The spaces of sections and of forms do
not depend on the atlas, up to sc-isomorphism.

* **`HolAtlas.exists_shifted`**: an atlas whose necks are the given ones from `s₀` on, with the same charts of `Q`;
  `HolAtlas.IsShift`: this relation; `IsShift.nv`, `IsShift.neckU`, `IsShift.formVal`: the readings.
* **`IsCentre.exists_sectionsIso`**: the space of the sections does not depend on the atlas.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A A' : HolAtlas (E := E) X u} {δ : ℕ → ℝ}

/-- The translation `(s, t) ↦ (s + s₀, t)`. -/
def shiftPt (s₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + s₀, p.2)

namespace HolAtlas

/-- **The necks of `A'` are those of `A` from `s₀` on**, with the same charts of `Q`. -/
structure IsShift (A A' : HolAtlas (E := E) X u) (s₀ : ℝ) : Prop where
  nonneg : 0 ≤ s₀
  neckQ : A'.neckQ = A.neckQ
  neckPt : ∀ x p, A'.neckPt x p = A.neckPt x (shiftPt s₀ p)
  formVal : ∀ ξ x p, 0 ≤ p.1 → A'.formVal ξ x p = A.formVal ξ x (shiftPt s₀ p)
  sep : A'.IsSeparated
  disjoint : A'.DisjointNecks
  offNecks : ∀ y, A'.OffNecks y ↔ y ∉ nodalPts X ∧ ∀ x p, s₀ < p.1 → y ≠ A.neckPt x p

private lemma smul_expPolar (s₀ : ℝ) (p : ℝ × ℝ) :
    Real.exp (-2 * Real.pi * s₀) • expPolar p = expPolar (shiftPt s₀ p) := by
  rw [show shiftPt s₀ p = p + (s₀, 0) from Prod.ext rfl (by simp [shiftPt]), expPolar_add]
  have : expPolar ((s₀, 0) : ℝ × ℝ) = (Real.exp (-2 * Real.pi * s₀) : ℂ) := by
    simp [expPolar]
  rw [this, Complex.real_smul, mul_comm]

/-- **Atlases with smaller discs at the nodal points.** -/
theorem exists_shifted (hu : Continuous u) (hS : A.IsSeparated) (hD : A.DisjointNecks) {s₀ : ℝ}
    (hs : 0 ≤ s₀) : ∃ A' : HolAtlas (E := E) X u, A.IsShift A' s₀ := by
  set r := Real.exp (-2 * Real.pi * s₀) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have hball : ∀ (x : nodalPts X) (z : ℂ), ‖z‖ ≤ 1 → r • z ∈ (A.neck x).target := fun x z hz =>
    A.neck_target x (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
      exact mul_le_one₀ hr1 (norm_nonneg _) hz)
  obtain ⟨A', h1, h2, -⟩ := exists_extending (E := E) hu
    (fun x => scaledChart (A.neck x) r hr0 univ isOpen_univ)
    (fun x => isHol_scaledChart (A.neck_hol x))
    (fun x => by rw [scaledChart_source, inter_univ]; exact A.neck_mem x)
    (fun x => by rw [scaledChart_apply, A.neck_zero, smul_zero])
    (fun x z hz => mem_scaledChart_target.2 ⟨hball x z (mem_closedBall_zero_iff.1 hz), mem_univ _⟩)
    A.neckQ A.neckQ_mem
    (fun x y hy => A.neck_image x y (by rwa [scaledChart_source, inter_univ] at hy)) A.neckQ_pair
    (fun y => chartAt E (u y)) (fun y _ => ⟨IsManifold.chart_mem_maximalAtlas _, mem_chart_source E _⟩)
    (fun _ => univ) (fun _ _ => univ_mem)
  have hsrc : ∀ x, (A'.neck x).source = (A.neck x).source := fun x => by
    rw [h1, scaledChart_source, inter_univ]
  have happ : ∀ x y, A'.neck x y = r⁻¹ • A.neck x y := fun x y => by rw [h1]; rfl
  have hsym : ∀ x z, (A'.neck x).symm z = (A.neck x).symm (r • z) := fun x z => by
    rw [h1, scaledChart_symm]
  have hpt : ∀ x p, A'.neckPt x p = A.neckPt x (shiftPt s₀ p) := fun x p => by
    rw [HolAtlas.neckPt, hsym, smul_expPolar]; rfl
  refine ⟨A', hs, h2, hpt, fun ξ x p hp => ?_, fun x y hy => hS x y (hsrc x ▸ hy), fun x x' hx => ?_,
    fun y => and_congr_right fun _ => ⟨fun h x p hp e => ?_, fun h x p hp e => ?_⟩⟩
  · have hz : r • expPolar p = expPolar (shiftPt s₀ p) := smul_expPolar s₀ p
    have ht : expPolar (shiftPt s₀ p) ∈ (A.neck x).target :=
      A.mem_neck_target (by simp only [shiftPt]; linarith)
    have hd : GWMemoir.P1soHolChart.Dsymm (A'.neck x) (expPolar p) (dPolar p) =
        GWMemoir.P1soHolChart.Dsymm (A.neck x) (expPolar (shiftPt s₀ p)) (dPolar (shiftPt s₀ p)) := by
      have e : (A'.neck x).symm = (A.neck x).symm ∘ fun z : ℂ => r • z := funext fun z => hsym x z
      have m1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (A.neck x).symm (r • expPolar p) := by
        rw [hz]; exact ((A.neck_hol x).smooth_symm _ ht).mdifferentiableAt (by simp)
      have m2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => r • z) (expPolar p)
          (r • ContinuousLinearMap.id ℝ ℂ) :=
        (r • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ).hasMFDerivAt
      have m3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (A'.neck x).symm (expPolar p) =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (A.neck x).symm (r • expPolar p)).comp
            (r • ContinuousLinearMap.id ℝ ℂ) := by
        rw [e]; exact (m1.hasMFDerivAt.comp (expPolar p) m2).mfderiv
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (A'.neck x).symm (expPolar p) (dPolar p) = _
      rw [m3]
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (A.neck x).symm (r • expPolar p) (r • dPolar p) = _
      have hz' : r • dPolar p = dPolar (shiftPt s₀ p) := by
        rw [dPolar, dPolar, ← hz, mul_smul_comm]
      rw [hz, hz']; rfl
    rw [formVal_apply, formVal_apply, h2, hd, hpt]
  · refine (hD x x' hx).mono ?_ ?_ <;>
    · rintro y ⟨k1, k2⟩
      refine ⟨hsrc _ ▸ k1, ?_⟩
      rw [happ, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, mul_zero, Real.exp_zero,
        inv_mul_le_iff₀ hr0, mul_one] at k2
      rw [mul_zero, Real.exp_zero]; exact k2.trans hr1
  · refine h x (p.1 - s₀, p.2) (by simpa using hp) ?_
    rw [hpt, e]; congr 1; simp [shiftPt]
  · exact h x (shiftPt s₀ p) (by simp only [shiftPt]; linarith) (by rw [← hpt, e])

namespace IsShift

variable {s₀ : ℝ} (H : A.IsShift A' s₀)

include H

lemma neckU (x : nodalPts X) (p : ℝ × ℝ) : A'.neckU x p = A.neckU x (shiftPt s₀ p) := by
  rw [HolAtlas.neckU, HolAtlas.neckU, H.neckQ, H.neckPt]

lemma nv (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) : A'.nv η x p = A.nv η x (shiftPt s₀ p) := by
  rw [HolAtlas.nv, HolAtlas.nv, H.neckQ, H.neckPt]

/-- The centre over the other atlas. -/
lemma isCentre (h : IsCentre A δ) : IsCentre A' δ :=
  ⟨h.smooth, h.matching, H.sep, h.pos, h.mono, h.lt⟩

end IsShift

end HolAtlas

/-- **The space of the sections does not depend on the atlas.** -/
theorem IsCentre.exists_sectionsIso (h : IsCentre A δ) (h' : IsCentre A' δ) :
    ∃ (T : ScOperator h.sections h'.sections) (T' : ScOperator h'.sections h.sections),
      (∀ v, h'.sec (T 0 v) = h.sec v) ∧ (∀ v, h.sec (T' 0 v) = h'.sec v) := by
  obtain ⟨T, hT⟩ := h'.exists_opSections h.sec h.continuous_sec h.isMatching_sec
    fun n v => h.secClass_toBase v
  obtain ⟨T', hT'⟩ := h.exists_opSections h'.sec h'.continuous_sec h'.isMatching_sec
    fun n v => h'.secClass_toBase v
  exact ⟨T, T', hT, hT'⟩

end GWMemoir.General
