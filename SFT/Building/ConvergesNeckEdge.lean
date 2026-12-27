import SFT.Building.ConvergesNeckGlue

/-!
# The maps at bounded depth in the necks

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.3 and 10.2; HWZ, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002).

Let the map of the limit `B` be `(τ s + c, γ(κ t + m)) + h(s, t)` in the polar coordinates of the disc of a point `z`, with a remainder `h` which has a bounded gradient and tends to `0`.

* **`DomRep.exists_edge_ds`**: there is one bound for `|a_s|` of the maps `B_n` on the circle `{s}`, for every `s > 0` and all large `n`.
* **`DomRep.exists_edge_loop`**: on every circle `{s}` with `s` large the loops of the `B_n` are near `γ(κ t + m)`, for all large `n`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Fintype I] {X : I → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {B : BuildingData H (NodedSurface.sigma X)} {P F₀ : Set (NodedSurface.sigma X).S}
  {𝒰 : Ultrafilter ℕ} {Z : ℕ → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace DomRep

variable (R : DomRep Λ 𝓕) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hBn : ∀ n, (Bn n).IsBuilding 3 (δ.δ 0).δ)
  (hh₀ : ∀ x ∉ B.punct, x ∉ (NodedSurface.sigma X).nodalPts → ∀ v, (NodedSurface.sigma X).tmap B.a B.u x ((NodedSurface.sigma X).j.J x v) = J.Jtilde (B.u x) ((NodedSurface.sigma X).tmap B.a B.u x v))
  (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v))
  {N : ℕ} {Ψ : Q → RN N} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Ψ) {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts)
  {γ₀ : AddCircle (1 : ℝ) → RN N} (hγ : ContDiff ℝ ∞ (loopR γ₀)) {τ : ℝ} {κ : ℤ} {c m : ℝ} {g : ℝ × ℝ → Tgt N}
  (h0 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ((B.a ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p), Ψ (B.u ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p))) : Tgt N) = stdEnd (loopR γ₀) τ κ c m p + g p)
include h𝒰 hB hBn hh₀ hh hΨ hz h0

include hγ in
/-- **One bound for `|a_s|` on the circles at bounded depth.** -/
theorem exists_edge_ds {C : ℝ} (hC : 0 ≤ C) (hg : ∀ p : ℝ × ℝ, 0 < p.1 → DifferentiableAt ℝ g p ∧ ‖fderiv ℝ g p‖ ≤ C) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ i in (𝒰 : Filter ℕ), ∀ t, |fderiv ℝ (R.cylA i z) (s, t) (1, 0)| ≤ |τ| + C + 1 := by
  obtain ⟨η, hη, h⟩ := R.exists_strip_conv h𝒰 hB hBn hh₀ hh hΨ hz
  filter_upwards [eventually_uniform (S := {s}) isCompact_singleton (fun p hp => h p (by rw [mem_singleton_iff.1 hp]; linarith)) (fun i s t => by rw [NodedSurface.polar_add_one]) (fun s t => by rw [NodedSurface.polar_add_one]) 1 one_pos] with i hi t
  obtain ⟨h1, h2⟩ := hi (s, t) rfl
  have h3 := h2 1 le_rfl
  rw [norm_iteratedFDeriv_one] at h3
  set W₀ : ℝ × ℝ → Tgt N := fun p => (B.a ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p), Ψ (B.u ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p))) with hW₀
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), 0 < p.1 := (isOpen_lt continuous_const continuous_fst).mem_nhds hs
  have e1 : R.cylA i z =ᶠ[𝓝 (s, t)] fun p => (R.readS Ψ i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p)).1 := hpos.mono fun p hp => (congrArg Prod.fst (R.readS_strip hB.isShape hz Ψ i hp.le)).symm
  have e2 : W₀ =ᶠ[𝓝 (s, t)] fun p => stdEnd (loopR γ₀) τ κ c m p + g p := hpos.mono fun p hp => h0 p hp.le
  have d1 := (h1.differentiableAt (by simp)).hasFDerivAt
  have hsd : DifferentiableAt ℝ (stdEnd (loopR γ₀) τ κ c m) (s, t) := (contDiff_stdEnd hγ τ κ c m).contDiffAt.differentiableAt (by simp)
  have d2 : HasFDerivAt W₀ (fderiv ℝ (stdEnd (loopR γ₀) τ κ c m) (s, t) + fderiv ℝ g (s, t)) (s, t) := (hsd.hasFDerivAt.add (hg (s, t) hs).1.hasFDerivAt).congr_of_eventuallyEq e2
  have h4 : fderiv ℝ (R.cylA i z) (s, t) (1, 0) = (fderiv ℝ (fun p => R.readS Ψ i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p)) (s, t) (1, 0)).1 := by
    rw [e1.fderiv_eq, d1.fst.fderiv]; rfl
  have h5 : (fderiv ℝ (stdEnd (loopR γ₀) τ κ c m) (s, t) (1, 0)).1 = τ := by
    have h6 : HasFDerivAt (fun p => (stdEnd (loopR γ₀) τ κ c m p).1) (τ • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul τ).add_const c
    have h7 := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T (1, 0)) (hsd.hasFDerivAt.fst.unique h6)
    simpa using h7
  have n10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  replace h3 := (congrArg norm (d1.sub d2).fderiv).symm.trans_le h3
  have h6 := ((ContinuousLinearMap.le_opNorm _ ((1 : ℝ), (0 : ℝ))).trans (mul_le_mul h3 n10 (norm_nonneg _) one_pos.le))
  have h7 := ((ContinuousLinearMap.le_opNorm (fderiv ℝ g (s, t)) ((1 : ℝ), (0 : ℝ))).trans (mul_le_mul (hg (s, t) hs).2 n10 (norm_nonneg _) hC))
  have h8 := (norm_fst_le _).trans h6
  have h9 := (norm_fst_le _).trans h7
  rw [Real.norm_eq_abs] at h8 h9
  change |(fderiv ℝ (fun p => R.readS Ψ i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p)) (s, t) (1, 0)).1 - ((fderiv ℝ (stdEnd (loopR γ₀) τ κ c m) (s, t) (1, 0)).1 + (fderiv ℝ g (s, t) (1, 0)).1)| ≤ _ at h8
  rw [h5, ← h4] at h8
  have a1 := abs_le.1 h8
  have a2 := abs_le.1 h9
  exact abs_le.2 ⟨by linarith [neg_abs_le τ, a1.1, a2.1], by linarith [le_abs_self τ, a1.2, a2.2]⟩

/-- **The loops at large depth.** -/
theorem exists_edge_loop {ρ S : ℝ} (hρ : 0 < ρ) (hg : ∀ p : ℝ × ℝ, S ≤ p.1 → ‖g p‖ ≤ ρ / 2) {s : ℝ} (hs : 0 ≤ s) (hsS : S ≤ s) :
    ∀ᶠ i in (𝒰 : Filter ℕ), ∀ t, ‖Ψ (R.cylU i z (s, t)) - loopR γ₀ (κ * t + m)‖ ≤ ρ := by
  filter_upwards [R.eventually_strip_uniform h𝒰 hB hBn hh₀ hh hΨ hz (S := {s}) isCompact_singleton (fun s' hs' => by rw [mem_singleton_iff.1 hs']; exact hs) 0 (half_pos hρ)] with i hi t
  have h1 := hi (s, t) rfl 0 le_rfl
  rw [norm_iteratedFDeriv_zero, R.readS_strip hB.isShape hz Ψ i hs, h0 _ hs] at h1
  have h2 := (norm_snd_le _).trans h1
  have h3 := (norm_snd_le _).trans (hg (s, t) hsS)
  change ‖Ψ (R.cylU i z (s, t)) - (loopR γ₀ (κ * t + m) + (g (s, t)).2)‖ ≤ _ at h2
  calc _ = ‖Ψ (R.cylU i z (s, t)) - (loopR γ₀ (κ * t + m) + (g (s, t)).2) + (g (s, t)).2‖ := by congr 1; abel
    _ ≤ ρ / 2 + ρ / 2 := (norm_add_le _ _).trans (add_le_add h2 h3)
    _ = ρ := add_halves ρ

end DomRep

end SFT
