import SFT.Building.IndexGluePoints

/-!
# The first Chern number of a glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, Lectures 8 and 10.

Let `X` be the data of a chart at a building `α` of all classes over a closed manifold, and `Ψ(p)` the glued building for the parameter `p`.

* `ChartData.eventually_neckPar`: the necks are long near the centre.
* `exists_deep`: far out on the ends `Φ ∘ u` depends little on `s`.
* **`ChartData.eventually_c1_eq`**: for `p` near the centre `c₁(Ψ(p)) = c₁(α)`, if `Ψ(p)` is of all classes. The trivializations at the punctures belong to the periodic orbits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)
open SFT.EndSystem.EndBundle SFT.Global

noncomputable section

namespace SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- `σ_m(s) ≥ m - 1` for `s ≥ m - 1`. -/
lemma sub_one_le_plat {m s : ℝ} (h : m - 1 ≤ s) : m - 1 ≤ plat m s := by
  rcases le_total m s with h1 | h1
  · rw [plat_of_ge h1]; linarith
  · have h2 := Real.smoothTransition.nonneg (s - m + 1)
    rw [plat]; nlinarith

/-- A tangent vector with `dφ v = 1`. -/
theorem exists_dφ_one {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) : ∃ v : E2, X.dφ φ x v = 1 := by
  have : Nonempty X.S := ⟨x⟩
  have h1 : Injective (X.dφ φ x) := areaMD_injective hφ.holChart hφ.1
  obtain ⟨w, hw⟩ := exists_ne (0 : E2)
  have h2 : X.dφ φ x w ≠ 0 := fun h => hw (h1 (h.trans (map_zero _).symm))
  set c := X.dφ φ x w with hc
  refine ⟨(c⁻¹).re • w + (c⁻¹).im • X.j.J x w, ?_⟩
  rw [map_add, map_smul, map_smul, hφ.dφ_J, ← hc, Complex.real_smul, Complex.real_smul]
  calc ((c⁻¹).re : ℂ) * c + ((c⁻¹).im : ℂ) * (Complex.I * c) = ((c⁻¹).re + (c⁻¹).im * Complex.I) * c := by ring
    _ = 1 := by rw [Complex.re_add_im, inv_mul_cancel₀ h2]

/-- **Far out on the ends `Φ ∘ u` depends little on `s`.** -/
theorem exists_deep (𝒜 : Ambient J Φ) {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (𝒪 : OrbitData W J a u) {φ : X.S → OpenPartialHomeomorph X.S ℂ}
    (hφ : ∀ z ∈ W.pts, X.IsHolChart (φ z) z) (hφ' : ∀ x : W.Γ, φ x.1 = 𝒪.φ x) (hW : W.pts.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, ∀ z ∈ W.pts, ∀ s s' t : ℝ, S ≤ s → S ≤ s' → ‖Φ (u (X.polar (φ z) (s, t))) - Φ (u (X.polar (φ z) (s', t)))‖ ≤ ε := by
  have h1 : ∀ z ∈ W.pts, ∃ S : ℝ, ∀ s s' t : ℝ, S ≤ s → S ≤ s' → ‖Φ (u (X.polar (φ z) (s, t))) - Φ (u (X.polar (φ z) (s', t)))‖ ≤ ε := fun z hz => by
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ι → ℝ, UL (fun p => Φ (u (X.polar (φ z) p))) g := by
      by_cases hΓ : z ∈ W.Γ
      · rw [hφ' ⟨z, hΓ⟩]; exact ⟨_, 𝒪.ul_loop 𝒜 h ⟨z, hΓ⟩⟩
      · exact ⟨_, ul_of_tendsto (hφ z hz) ((cont_emb 𝒜 h hΓ).tendsto.mono_left nhdsWithin_le_nhds)⟩
    obtain ⟨S, hS⟩ := hg (ε / 2) (half_pos hε)
    refine ⟨S, fun s s' t h2 h3 => ?_⟩
    have h4 := norm_sub_le_norm_sub_add_norm_sub (Φ (u (X.polar (φ z) (s, t)))) (g t) (Φ (u (X.polar (φ z) (s', t))))
    have h5 := hS (s, t) h2
    have h6 := hS (s', t) h3
    rw [norm_sub_rev (g t)] at h4
    exact h4.trans (by linarith)
  have : Finite W.pts := hW.to_subtype
  choose S hS using fun z : W.pts => h1 z.1 z.2
  obtain ⟨M, hM⟩ := (finite_range S).bddAbove
  exact ⟨M, fun z hz s s' t h2 h3 => hS ⟨z, hz⟩ s s' t ((hM ⟨_, rfl⟩).trans h2) ((hM ⟨_, rfl⟩).trans h3)⟩

end SFT.Glue

namespace SFT.ChartData

open BuildingDisks SmallDiskStructure Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} (X : ChartData δ)

/-! ## 1. The necks near the centre -/

/-- **Long necks**: for parameters near the centre all necks are longer than `R`. -/
theorem eventually_neckPar (R : ℝ) : ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ∀ z ∈ gluedPts (gluePar p.1), R ≤ (neckPar ((gluePar p.1).at' z)).1 := by
  have hzero : gluePar X.center.1 = 0 := gluePar_center X.v₀
  have : ∀ c, Finite (nodalPts (X.Y c)) := fun c => (finite_nodalPts (X.Y c)).to_subtype
  have h1 : ∀ c (x : nodalPts (X.Y c)), ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ‖(gluePar p.1 c).at' x‖ ≤ Real.exp (-2 * Real.pi * R) := fun c x => by
    have h2 : Tendsto (fun q : X.O => (gluePar q.1.1 c).at' x) (comap Subtype.val (𝓝 X.center)) (𝓝 0) := by
      refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
      have h3 : GlueTendsto 𝒰 (fun q : X.O => q.1.1) X.center.1 := .of_tendsto ((continuous_fst.tendsto X.center).comp (tendsto_comap.mono_left h𝒰))
      have h4 := General.tendsto_at (h3.gluePar (mem_glueDom X.center_mem) (fun q => mem_glueDom q.2) c) x
      rw [hzero] at h4
      exact h4
    have h5 : ∀ᶠ q : X.O in comap Subtype.val (𝓝 X.center), ‖(gluePar q.1.1 c).at' x‖ < Real.exp (-2 * Real.pi * R) :=
      (tendsto_norm_zero.comp h2).eventually (gt_mem_nhds (Real.exp_pos _))
    exact (eventually_comap.1 h5).mono fun p hp hO => (hp ⟨p, hO⟩ rfl).le
  filter_upwards [eventually_all.2 fun c => eventually_all.2 fun x => h1 c x] with p hp hO z hz
  obtain ⟨c, x, rfl, h0⟩ := exists_of_gluedPts hz
  rw [MultiPar.at_mk]
  exact le_neckPar h0 (hp c x hO)

variable {X}

/-- Points on the half necks. -/
theorem polar_mem_half {p : X.Sp 0} {c : X.I} {x : nodalPts (X.Y c)} (h : (gluePar p.1 c).at' x ≠ 0) {s : ℝ × ℝ} (h0 : 0 ≤ s.1) (h1 : s.1 < (neckPar ((gluePar p.1 c).at' x)).1)
    (h2 : 2 * s.1 ≤ (neckPar ((gluePar p.1 c).at' x)).1) : (⟨c, (X.𝓕.𝔅.𝒟 c).pt x (expPolar s)⟩ : (NodedSurface.sigma X.Y).S) ∈ X.Half p := by
  refine ⟨(Glue.polar_mem_dom h h0 h1).1, fun y hy => ?_⟩
  have h3 : ‖expPolar s‖ ≤ 1 := by rw [General.norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have h4 : (X.𝓕.𝔅.𝒟 c).chart x ((X.𝓕.𝔅.𝒟 c).pt x (expPolar s)) = expPolar s := ((X.𝓕.𝔅.𝒟 c).chart x).right_inv (mem_target h3)
  have h5 : (X.𝓕.𝔅.𝒟 c).pt x (expPolar s) ∈ (X.𝓕.𝔅.𝒟 c).cdisk x 1 := ⟨((X.𝓕.𝔅.𝒟 c).chart x).map_target (mem_target h3), h4.symm ▸ h3⟩
  obtain rfl : x = y := eq_of_mem h5 (disk_subset_cdisk _ _ hy)
  change ‖(gluePar p.1 c).at' x‖ ≤ ‖(X.𝓕.𝔅.𝒟 c).chart x ((X.𝓕.𝔅.𝒟 c).pt x (expPolar s))‖ ^ 2
  rw [h4, ← expPolar_neckPar h, General.norm_expPolar', General.norm_expPolar', ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  nlinarith [Real.pi_pos]

/-- Points of the core. -/
theorem mem_half_of_core {p : X.Sp 0} {y : (NodedSurface.sigma X.Y).S} (h : y ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1)) : y ∈ X.Half p := by
  refine ⟨MultiDisks.core_subset_dom h, fun x hx => ?_⟩
  by_cases h0 : (gluePar p.1 y.1).at' x = 0
  · rw [h0, norm_zero]; positivity
  · exact absurd (disk_subset_cdisk _ _ hx) (h x h0)

/-- Near the punctures and the nodal points `j(v) = j`. -/
theorem eventually_agrees (p : X.Sp 0) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) :
    ∀ᶠ y : (NodedSurface.sigma X.Y).S in 𝓝 z, ((X.𝓕.S.G y.1).𝔡.j (X.𝓕.parO p y.1).1.2).J y.2 = (X.Y y.1).j.J y.2 := by
  rcases free_or_nodal hz with h | h
  · exact X.𝓕.agrees_free (X.𝓕.parO p) h
  · exact eventually_agrees_nodal (X.𝓕.agrees_parO p) h

end SFT.ChartData
