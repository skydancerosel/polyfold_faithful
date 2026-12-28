import SFT.Orientation.MapIso
import SFT.Orientation.NearbyMap
import SFT.Orientation.ChartIndep

/-!
# The orientation of a map which is near to a map composed with an isomorphism

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

`e : X → Y` is an isomorphism of surfaces, `(a', u')` a map on `Y`, `(a₁, u₁)` a map on `X` which is near to `(a', u') ∘ e` and has the same periodic orbits and the same markers at the punctures. For a point near a centre `e` is the rotation at the punctures which carries the markers of the point to those of the
centre.

* **`exists_mapOr_twist`**: the isomorphisms `r ↦ N(u₁, u' ∘ e) (r ∘ e)` of the sections and `ζ ↦ N(u₁, u' ∘ e) ∘ ζ(e(y)) ∘ De` of the forms take the orientation `mapOr` of `(a', u')` to that of `(a₁, u₁)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open EndSystem EndSystem.EndBundle Orientation SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X Y : NodedSurface} {e : X.Iso Y} {W : EndSystem X} {W' : EndSystem Y} (hc : CompatOn e W W') {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y))
  (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u') {a₁ : X.S → ℝ} {u₁ : X.S → Q} (h₁ : W.IsSmoothCylMap J.Jtilde a₁ u₁) {ℓ m : ℕ}

namespace OrbitData

/-- For the same orbits and the trivializations of `𝔉` the loops are the same. -/
theorem γ_eq_of_uses {𝒪₁ : OrbitData W J a₁ u₁} {𝒪' : OrbitData W' J a' u'} {d : WeightSelector J} {k : ℕ} {𝔉 : OrbitFrames d k} (hU₁ : 𝒪₁.Uses 𝔉 m) (hU' : 𝒪'.Uses 𝔉 m) {x : W.Γ} {x' : W'.Γ} (hP : 𝒪₁.P x = 𝒪'.P x') :
    𝒪₁.ψ x = 𝒪'.ψ x' ∧ 𝒪₁.γ x = 𝒪'.γ x' := by
  have e0 : 𝒪₁.at_ x = 𝒪'.at_ x' := Subtype.ext hP
  have e1 : 𝒪₁.ψ x = 𝒪'.ψ x' := by rw [hU₁.ψ_eq, hU'.ψ_eq, e0]
  refine ⟨e1, Subtype.ext ?_⟩
  rw [← 𝒪₁.hψ x, ← 𝒪'.hψ x', e1]

end OrbitData

namespace Orientation

variable [Fintype W.Γ] [DecidableEq W.Γ] [Fintype W'.Γ] [DecidableEq W'.Γ]

include hc hl ha hu h in
/-- **The orientation of a map near `(a', u') ∘ e`.** -/
theorem exists_mapOr_twist {𝒪' : OrbitData W' J a' u'} {𝒪₁ : OrbitData W J a₁ u₁} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hℓ : 2 ≤ ℓ) (hU' : 𝒪'.Uses 𝔉 m) (hU₁ : 𝒪₁.Uses 𝔉 m) (hn : IsNearMap 𝒜 W u u₁)
    (hP : ∀ x, 𝒪₁.P x = 𝒪'.P ((along_map hc 𝒜 hl ha hu h h').pt x)) (hε : ∀ x, 𝒪₁.ε x = 𝒪'.ε ((along_map hc 𝒜 hl ha hu h h').pt x)) (hϑ : ∀ x, Angle (𝒪₁.φ x) (e.chart (𝒪'.φ ((along_map hc 𝒜 hl ha hu h h').pt x))) 0)
    {l : List W.Γ} (hd : l.Nodup) (hd' : ∀ x, x ∈ l) {l' : List W'.Γ} (e₁ : l' = l.map (along_map hc 𝒜 hl ha hu h h').pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l') :
    ∃ (S : (sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec (isMatched_mapBundle 𝒜 h₁) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (T : ((mapBundle 𝒜 h').sp ℓ hℓ) m ≃L[ℝ] ((mapBundle 𝒜 h₁).sp ℓ hℓ) m)
      (hN : Near S T (floorSec 𝒜 h' 𝒪'.hasOrbitEnds hℓ m) (floorSec 𝒜 h₁ 𝒪₁.hasOrbitEnds hℓ m)),
      (∀ v y, sev (isMatched_mapBundle 𝒜 h₁) (hℓ.trans (Nat.le_succ ℓ)) m y (S v) = cxNear 𝒜 (Φ (u₁ y), Φ (u y)) (sev (isMatched_mapBundle 𝒜 h') (hℓ.trans (Nat.le_succ ℓ)) m (e.φ y) v)) ∧
      (∀ ξ y w, (mapBundle 𝒜 h₁).ev hℓ m y (T ξ) w = cxNear 𝒜 (Φ (u₁ y), Φ (u y)) ((mapBundle 𝒜 h').ev hℓ m (e.φ y) ξ (e.D y w))) ∧ Orientation.glue hN (mapOr 𝒜 h' hℓ hU' hm hm') = mapOr 𝒜 h₁ hℓ hU₁ hd hd' := by
  obtain ⟨S₁, T₁, n₁, s₁, t₁, -, g₁⟩ := exists_mapOr_iso hc hl ha hu h hℓ hU' hd hd' e₁ hm hm'
  -- the same periodic orbits in the coordinates composed with `e`
  set 𝒪 := 𝒪'.pull hc 𝒜 hl ha hu h h' with h𝒪
  have key : ∀ x, ∃ c', OrbitEndAt W J a₁ u₁ x.1 (𝒪.φ x) (𝒪₁.ε x) c' (𝒪₁.P x) (𝒪₁.γ x) := fun x => (𝒪₁.end_ x).chart (𝒪.end_ x).end_.hol (hϑ x) (j := 0) (by simp)
  choose c' hc' using key
  let 𝒪₂ : OrbitData W J a₁ u₁ := reChart 𝒪₁ 𝒪.φ c' 𝒪₁.γ hc' 𝒪₁.hψ
  have hU₂ : 𝒪₂.Uses 𝔉 m := ⟨hU₁.ψ_eq, hU₁.w_eq⟩
  have hs : 𝒪.SameOrbits 𝒪₂ := ⟨rfl, funext hε, funext hP, funext fun x => (OrbitData.γ_eq_of_uses hU₁ hU' (hP x)).2, funext fun x => (OrbitData.γ_eq_of_uses hU₁ hU' (hP x)).1⟩
  obtain ⟨S₂, T₂, n₂, s₂, t₂, g₂⟩ := exists_mapOr_near 𝒜 h h₁ hn hs hℓ (hU'.pull hc 𝒜 hl ha hu h h') hU₂ hd hd'
  have g₃ : mapOr 𝒜 h₁ hℓ hU₂ hd hd' = mapOr 𝒜 h₁ hℓ hU₁ hd hd' := mapOr_marker (𝒜 := 𝒜) (h := h₁) (hℓ := hℓ) hd hd' hU₁ hU₂ hϑ
  refine ⟨S₁.symm.trans S₂, T₁.symm.trans T₂, n₁.symm.trans n₂, fun v y => ?_, fun ξ y w => ?_, ?_⟩
  · have e2 := s₁ (S₁.symm v) y
    rw [S₁.apply_symm_apply] at e2
    exact (s₂ (S₁.symm v) y).trans (congrArg _ e2.symm)
  · have e2 := t₁ (T₁.symm ξ) y w
    rw [T₁.apply_symm_apply] at e2
    exact (congrArg (fun L : E2 →L[ℝ] ℝ × (ι → ℝ) => L w) (t₂ (T₁.symm ξ) y)).trans (congrArg (cxNear 𝒜 (Φ (u₁ y), Φ (u y))) e2.symm)
  · rw [← glue_glue n₁.symm n₂, ← g₁, glue_symm_glue, g₂]
    exact g₃

end Orientation

end SFT
