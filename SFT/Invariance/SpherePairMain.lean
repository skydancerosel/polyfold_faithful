import SFT.Invariance.SpherePairForm
import SFT.Invariance.SphereSpaces
import SFT.Invariance.SphereKernel

/-!
# The pair of charts for the replacement of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 15 and 18.

Let `X` be a chart which is adapted to the marked sphere `C`, and let `X_q` be the chart with the value `q` on `C`. The map `ρ_q` of the parameters and the operator `T`, which sets the forms to `0` on `C`, carry the bundle over `X` with the Cauchy–Riemann section to the bundle over `X_q` with its section.

* `cutU_sec`: `T` maps the Cauchy–Riemann form over `p` to the Cauchy–Riemann form over `ρ_q(p)`.
* **`spherePair`**: the pair of charts, in the sense of `ChartPair`.
* **`carries_spherePair`**: it carries the function `Λ ∘ r_q` to `Λ`, for all `Λ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open GWMemoir.Neck (expProfile IsCutoff fstSc sndSc)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle Building ChartData SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q]

/-- The form of the value of the section is the Cauchy–Riemann form. -/
theorem formOf_sec {X : ChartData δ} (D : X.CRData) (p : X.O) : D.formOf p (D.s p.1) (D.mem_fib p) = (glued p.1 p.2).cr := ULift.ext _ _ (Subtype.ext (D.cr p))

/-- **If the form of `ξ` is `0` on the image of `C`, then `ξ` is `0` on `C`.** Here `C` is a set of components without punctures and nodal points. -/
theorem evF_eq_zero_of_form {X : ChartData δ} (D : X.FormData) {C : Set X.Srf.S} (hC : X.IsFreeSet C) (p : X.O) (ξ : X.Fm 0) (hξ : ξ ∈ D.model.fib p) (h : ∀ y ∈ C, (D.formOf p ξ hξ).down.1 (ChartData.pr p.1 y) = 0) : ∀ y ∈ C, evF 0 y ξ = 0 := fun y hy => by
  ext1 w
  obtain ⟨v, rfl⟩ := LinearMap.surjective_of_injective (f := (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p.1)).j y).toLinearMap) ((D.good p.1 p.2).inj y) w
  have h1 := formOf_apply D p ξ hξ (hC.mem_mid p.2 hy) v
  rw [h y hy] at h1
  exact h1.symm.trans (map_zero _)

namespace ChartData.IsSphereChart

section

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i) {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)
  {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)

/-- **The section goes to the section.** -/
theorem cutU_sec (D : X.CRData) (D' : (hX.chartU hq u1 u2 u3 u4).CRData) {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.repU hq u1 u2 u3 u4 p ∈ (hX.chartU hq u1 u2 u3 u4).O) (hs : (glued p hp).sphereSet = ChartData.pr p '' X.sph) (h : (glued p hp).IsMarked) :
    hX.cutU hq u1 u2 u3 u4 0 (D.s p) = D'.s (hX.repU hq u1 u2 u3 u4 p) := by
  obtain ⟨f, -, hf⟩ := hX.exists_iso_formU hq u1 u2 u3 u4 D.toFormData D'.toFormData hp hp' hs h
  have h1 := hf (D.s p) (D.mem_fib ⟨p, hp⟩)
  rw [show D.formOf ⟨p, hp⟩ (D.s p) (D.mem_fib ⟨p, hp⟩) = (glued p hp).cr from formOf_sec D ⟨p, hp⟩, setSphereForm_cr, actCLE_cr] at h1
  exact D'.formOf_inj (h1.symm.trans (formOf_sec D' ⟨hX.repU hq u1 u2 u3 u4 p, hp'⟩).symm)

set_option maxHeartbeats 4000000 in
/-- `T` and the values on the marked sphere determine a form. -/
theorem eq_zero_of_cutU {ξ : X.Fm 0} (h : hX.cutU hq u1 u2 u3 u4 0 ξ = 0) (h0 : ∀ y ∈ X.sph, evF 0 y ξ = 0) : ξ = 0 :=
  (hX.levelPart.free.cutF_eq_self X.hB h0).symm.trans h

/-- The parameters near the centre whose building has a marked sphere, with constant areas of the parts, and whose image lies in the neighbourhood `U`. -/
def domU : Set (X.Sp 0) := interior {p | (∀ hp : p ∈ X.O, (glued p hp).IsMarked ∧ SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) ∧ hX.rep q p ∈ U}

include u1 u2 in
theorem center_mem_domU (F : X.IsFull) (hA : X.AreaNear) : X.center ∈ hX.domU hq (U := U) := by
  rw [domU, mem_interior_iff_mem_nhds]
  have h1 := F.eventually_class_mem isClopen_markedSet.isOpen (mem_markedSet.2 hX.marked)
  have h2 : ∀ᶠ p in 𝓝 X.center, hX.rep q p ∈ U := (hX.continuous_rep q).continuousAt.eventually_mem (u1.mem_nhds u2)
  filter_upwards [h1, h2, hA] with p a b c
  exact ⟨fun hp => ⟨mem_markedSet.1 (a hp), c hp⟩, b⟩

end

variable {i : CRChart δ fun _ => True} {j : Fin (i.X.B.top + 1)} (hX : i.X.IsSphereChart j) {q : Q} (hq : ∀ z ∈ i.X.P, (i.X.K.type z).lev = none → i.X.B.u z ≠ q)
  {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)
  (F : (hX.chartU hq u1 u2 u3 u4).IsFull) (D₂ : (hX.chartU hq u1 u2 u3 u4).CRData)

set_option maxHeartbeats 4000000 in
/-- **The pair of charts** from `X` to the chart with the value `q` on the marked sphere. -/
def spherePair (hA : i.X.AreaNear) : ChartPair i ⟨hX.chartU hq u1 u2 u3 u4, F, trivial, D₂⟩ i.X.sph where
  dom := hX.domU hq (U := U)
  isOpen_dom := isOpen_interior
  center_dom := hX.center_mem_domU hq u1 u2 i.full hA
  m := hX.repU hq u1 u2 u3 u4
  smooth := hX.isScSmooth_rep_chartU hq u1 u2 u3 u4
  center := rfl
  maps _ hp hd := hX.rep_mem_chartU hq u1 u2 u3 u4 hp (interior_subset hd).2
  T := hX.cutU hq u1 u2 u3 u4
  fib _ hp hd _ hξ := hX.cutU_mem hq u1 u2 u3 u4 i.D.toFormData D₂.toFormData hp (hX.rep_mem_chartU hq u1 u2 u3 u4 hp (interior_subset hd).2) hξ
  sec _ hp hd := hX.cutU_sec hq u1 u2 u3 u4 i.D D₂ hp (hX.rep_mem_chartU hq u1 u2 u3 u4 hp (interior_subset hd).2) (hX.sphereSet_glued hp ((interior_subset hd).1 hp).2) ((interior_subset hd).1 hp).1
  inj _ h h0 := hX.eq_zero_of_cutU hq u1 u2 u3 u4 h h0

set_option maxHeartbeats 4000000 in
/-- **The pair carries `Λ ∘ r_q` to `Λ`.** -/
theorem carries_spherePair (hA : i.X.AreaNear) (Λ : FormSpace δ → ℚ≥0) : (hX.spherePair hq u1 u2 u3 u4 F D₂ hA).Carries (viaSphere q Λ) Λ := by
  refine Eventually.of_forall fun p hp hd ξ hξ hpos => ?_
  obtain ⟨h, ha⟩ := (interior_subset hd).1 hp
  have hs := hX.sphereSet_glued hp ha
  have hp' := hX.rep_mem_chartU hq u1 u2 u3 u4 hp (interior_subset hd).2
  obtain ⟨f, -, hf⟩ := hX.exists_iso_formU hq u1 u2 u3 u4 i.D.toFormData D₂.toFormData hp hp' hs h
  have h1 : 0 < viaSphere q Λ (formClass (glued p hp) (i.D.formOf ⟨p, hp⟩ ξ hξ)) := hpos
  rw [viaSphere_formClass h] at h1
  split_ifs at h1 with h2
  · refine ⟨?_, evF_eq_zero_of_form i.D.toFormData ⟨hX.levelPart.free.clopen, hX.levelPart.free.punct, hX.levelPart.free.nodal⟩ ⟨p, hp⟩ ξ hξ fun y hy => ?_⟩
    · rw [← formClass_iso f, hf ξ hξ] at h1; exact h1
    · obtain ⟨x, hx, hxy⟩ := hs.superset ⟨y, hy, rfl⟩
      exact sphereZero_iff.1 h2 x hx _ hxy
  · exact absurd h1 (lt_irrefl _)

end ChartData.IsSphereChart

end SFT
