import SFT.Building.ConvergesNeckLimits

/-!
# The two readings of a glued neck

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10.

If the neck of `B_n` at a nodal pair `{x, y}` of the limit is glued with the parameter `c_n = e^{-2π(R + iϑ)} ≠ 0`, the point `(s, t)` of the disc of `x` is the point `(R - s, ϑ - t)` of the disc of `y`.

* `DomRep.eventually_strip_rev`: this relation in the domains of the `B_n`.
* `DomRep.cylA_rev`, `DomRep.cylU_rev`: the maps read from the two ends; the `ℝ`-components differ by the difference of the shifts of the two floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Fintype I] {X : I → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {δ₀ : OrbitsStar H → ℝ} {B : BuildingData H (NodedSurface.sigma X)} {P F₀ : Set (NodedSurface.sigma X).S}

namespace DomRep

variable {ι : Type} {𝒰 : Ultrafilter ι} {Z : ι → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} (R : DomRep Λ 𝓕)

/-- The neck of length `L` consists of the `(s, t)` with `0 ≤ s < L`. -/
theorem inNeck_iff {i : ι} {z : (NodedSurface.sigma X).S} {L ϑ : ℝ} (h : (R.cc i).at' z = expPolar (L, ϑ)) (p : ℝ × ℝ) : R.InNeck i z p ↔ 0 ≤ p.1 ∧ p.1 < L := by
  have h0 : (R.cc i).at' z ≠ 0 := by rw [h]; exact expPolar_ne_zero _
  have e : ‖(R.cc i).at' z‖ < ‖expPolar p‖ ↔ p.1 < L := by
    rw [h, GWMemoir.norm_expPolar, GWMemoir.norm_expPolar, Real.exp_lt_exp]
    exact ⟨fun h => by nlinarith [Real.pi_pos], fun h => by nlinarith [Real.pi_pos]⟩
  exact and_congr_right fun _ => ⟨fun h1 => e.1 (h1 h0), fun h1 _ => e.2 h1⟩

/-- Half-cylinders, if the parameter is `0`. -/
theorem inNeck_of_zero {i : ι} {z : (NodedSurface.sigma X).S} (h : (R.cc i).at' z = 0) (p : ℝ × ℝ) : R.InNeck i z p ↔ 0 ≤ p.1 := ⟨fun h1 => h1.1, fun h1 => ⟨h1, fun h2 => absurd h h2⟩⟩

/-- **The two readings of a glued neck.** -/
theorem eventually_strip_rev (hB : B.IsShape) : ∀ᶠ i in 𝒰, ∀ c (x : General.nodalPts (X c)) (L ϑ : ℝ), (R.cc i c).at' x = expPolar (L, ϑ) → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < L →
    R.strip i (inc X c x.1) p = R.strip i (inc X c (partner x).1) (L - p.1, ϑ - p.2) := by
  filter_upwards [R.exists_iso, eventually_all.2 fun c => (R.rep c).iso] with i h1 h2 c x L ϑ hL p hp hp'
  choose hk e' he' using h2
  obtain ⟨e, he⟩ := h1 (R.cc i) _ hk rfl rfl
  have hcx : ∀ x : General.nodalPts (X c), 𝓕.𝔅.chart (inc X c x.1) = sigmaChart c ((𝓕.𝔅.𝒟 c).chart x) := fun x => chart_iface hB 𝓕.𝔅 x
  have h3 := (MultiDisks.rel_polar_iff (𝒟 := 𝓕.𝔅.𝒟) x (s' := p.1 - L) (t' := p.2 - ϑ) (t := p.2) hL hp (by linarith)).2 ⟨by ring, 0, by push_cast; ring⟩
  have h4 := h3.proj_eq hk
  have e1 : (-(p.1 - L, p.2 - ϑ) : ℝ × ℝ) = (L - p.1, ϑ - p.2) := Prod.ext (neg_sub _ _) (neg_sub _ _)
  rw [e1] at h4
  have e2 : ∀ (x : General.nodalPts (X c)) (q : ℝ × ℝ), (NodedSurface.sigma X).polar (𝓕.𝔅.chart (inc X c x.1)) q = ⟨c, (𝓕.𝔅.𝒟 c).pt x (expPolar q)⟩ := fun x q => by rw [hcx]; rfl
  have e3 : ∀ y : (NodedSurface.sigma X).S, R.pnt i y = e.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk y) := fun y => (he y.1 y.2).1.symm
  rw [strip, strip, e2, e2]
  exact (e3 _).trans ((congrArg e.φ h4).trans (e3 _).symm)

theorem cylU_rev {i : ι} {z z' : (NodedSurface.sigma X).S} {p p' : ℝ × ℝ} (h : R.strip i z p = R.strip i z' p') : R.cylU i z p = R.cylU i z' p' := congrArg (Bn i).u h

theorem cylA_rev {i : ι} {z z' : (NodedSurface.sigma X).S} {p p' : ℝ × ℝ} (h : R.strip i z p = R.strip i z' p') : R.cylA i z p = R.cylA i z' p' + (Λ.s (B.floor z') i - Λ.s (B.floor z) i) := by
  rw [cylA, cylA, h]; ring

/-- The derivatives `a_s` read from the two ends. -/
theorem fderiv_cylA_rev {i : ι} {z z' : (NodedSurface.sigma X).S} {L ϑ : ℝ} (h : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < L → R.strip i z p = R.strip i z' (L - p.1, ϑ - p.2)) {p : ℝ × ℝ} (hp : 0 < p.1) (hp' : p.1 < L) :
    fderiv ℝ (R.cylA i z) p (1, 0) = -fderiv ℝ (R.cylA i z') (L - p.1, ϑ - p.2) (1, 0) := by
  have h1 : R.cylA i z =ᶠ[𝓝 p] fun q => R.cylA i z' ((L, ϑ) - q) + (Λ.s (B.floor z') i - Λ.s (B.floor z) i) := by
    filter_upwards [((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).mem_nhds (show p ∈ {q : ℝ × ℝ | 0 < q.1} ∩ {q : ℝ × ℝ | q.1 < L} from ⟨hp, hp'⟩)] with q hq
    exact R.cylA_rev (h q hq.1 hq.2)
  rw [h1.fderiv_eq, fderiv_add_const]
  have h2 := (ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)).comp_right_fderiv (f := fun q => R.cylA i z' ((L, ϑ) + q)) (x := p)
  have h3 := fderiv_comp_add_left (𝕜 := ℝ) (f := R.cylA i z') (x := -p) (L, ϑ)
  have e : (fun q => R.cylA i z' ((L, ϑ) - q)) = (fun q => R.cylA i z' ((L, ϑ) + q)) ∘ (ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)) := funext fun q => by
    change R.cylA i z' ((L, ϑ) - q) = R.cylA i z' ((L, ϑ) + -q); rw [sub_eq_add_neg]
  rw [e, h2]
  change fderiv ℝ (fun q => R.cylA i z' ((L, ϑ) + q)) (-p) (-(1, 0)) = _
  rw [h3, map_neg]; rfl

end DomRep

end SFT
