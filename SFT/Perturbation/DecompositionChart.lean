import SFT.Perturbation.DecompositionForm
import SFT.Building.StraightenSplitCyl
import SFT.Building.StraightenSplitRaw

/-!
# Charts at the free punctures of a glued building with a given coordinate

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 12.

* **`CenterFam.exists_scaledChart`**: if `g` is a homeomorphism of `ℂ`, holomorphic on `{|g| < ρ} ⊆ {|ζ| < 1}`, then `[h_z⁻¹(ζ)] ↦ g(ζ)/ρ` is a holomorphic chart of the glued surface at `[z]`, with the disc `{|g(ζ)| < ρ}` as its domain. It is the same set of `ζ` for all members `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The map `ζ ↦ g(ζ)/ρ` on `{|g| < ρ}`. -/
def scaledChart (g g' : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hg : Continuous g) (hg' : Continuous g') (h1 : ∀ ζ, g' (g ζ) = ζ) (h2 : ∀ w, g (g' w) = w) : OpenPartialHomeomorph ℂ ℂ where
  toFun ζ := g ζ / ρ
  invFun w := g' (ρ * w)
  source := {ζ | ‖g ζ‖ < ρ}
  target := ball 0 1
  map_source' ζ hζ := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]; exact hζ
  map_target' w hw := by
    rw [mem_ball_zero_iff] at hw
    change ‖g (g' (ρ * w))‖ < ρ
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hw
  left_inv' ζ _ := by
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne'), h1]
  right_inv' w _ := by
    rw [h2, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
  open_source := isOpen_lt hg.norm continuous_const
  open_target := isOpen_ball
  continuousOn_toFun := (hg.div_const _).continuousOn
  continuousOn_invFun := (hg'.comp (continuous_const.mul continuous_id)).continuousOn

/-- **The chart `g(h_z)/ρ` at a free puncture.** -/
theorem CenterFam.exists_scaledChart {A : CenterFam δ} (p : A.Sp 0) {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos) {g g' : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hg : Continuous g) (hg' : Continuous g')
    (h1 : ∀ ζ, g' (g ζ) = ζ) (h2 : ∀ w, g (g' w) = w) (h0 : g 0 = 0) (hd : ∀ ζ, ‖g ζ‖ < ρ → ‖ζ‖ < 1 ∧ DifferentiableAt ℂ g ζ) :
    ∃ φ : OpenPartialHomeomorph (CenterFam.surf A p).S ℂ, (CenterFam.surf A p).IsHolChart φ (A.pr p z) ∧ φ.source = {x | ∃ ζ, ‖g ζ‖ < ρ ∧ A.pr p ((A.𝓕.𝔅.free z hz).symm ζ) = x} ∧
      (∀ ζ, ‖g ζ‖ < ρ → φ (A.pr p ((A.𝓕.𝔅.free z hz).symm ζ)) = g ζ / ρ) ∧ ∀ w, φ.symm w = A.pr p ((A.𝓕.𝔅.free z hz).symm (g' (ρ * w))) := by
  have : Nonempty (NodedSurface.sigma A.Y).S := ⟨z⟩
  have : Nonempty (NodedSurface.sigma fun c => (markedPieces A.B A.P c).X).S := ⟨z⟩
  have hc := CenterFam.free_mem_core hz p
  have hh := A.𝓕.𝔅.free_hol z hz
  have ht : ∀ ζ : ℂ, ‖ζ‖ < 1 → ζ ∈ (A.𝓕.𝔅.free z hz).target := fun ζ hζ => A.𝓕.𝔅.free_target z hz (mem_closedBall_zero_iff.2 hζ.le)
  have hcore : ∀ ζ : ℂ, ‖ζ‖ < 1 → (A.𝓕.𝔅.free z hz).symm ζ ∈ MultiDisks.core A.𝓕.𝔅.𝒟 (gluePar p.1) := fun ζ hζ =>
    MultiDisks.subset_core_of_disjoint (A.𝓕.𝔅.free_nodal z hz) ⟨ζ, mem_closedBall_zero_iff.2 hζ.le, rfl⟩
  set φ₁ := (A.𝓕.𝔅.free z hz) ≫ₕ scaledChart g g' ρ hρ hg hg' h1 h2 with hφ₁
  have hs : ∀ y, y ∈ φ₁.source ↔ y ∈ (A.𝓕.𝔅.free z hz).source ∧ ‖g (A.𝓕.𝔅.free z hz y)‖ < ρ := fun y => by
    rw [hφ₁, OpenPartialHomeomorph.trans_source]; exact Iff.rfl
  have h3 : (NodedSurface.sigma A.Y).IsHolChart φ₁ z := by
    refine ⟨(hs z).2 ⟨hh.1, by rw [hh.2.1, h0, norm_zero]; exact hρ⟩, ?_, fun y hy => ?_⟩
    · change g (A.𝓕.𝔅.free z hz z) / ρ = 0
      rw [hh.2.1, h0, zero_div]
    · obtain ⟨a1, a2⟩ := (hs y).1 hy
      have b1 : HolFun (NodedSurface.sigma A.Y).j (A.𝓕.𝔅.free z hz) y := ⟨_, (hh.2.2 y a1).1.hasMFDerivAt, (hh.2.2 y a1).2⟩
      obtain ⟨T, c1, c2⟩ := b1.comp (g := fun ζ => g ζ / ρ) ((hd _ a2).2.div_const _)
      have c3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ₁ y T := c1
      refine ⟨c3.mdifferentiableAt, fun v => ?_⟩
      rw [c3.mfderiv]; exact c2 v
  have h4 := MultiDisks.isHolChart_withK (k := fun c => (A.𝓕.S.G c).𝔡.j (A.𝓕.parO p c).1.2) h3 fun y hy => by
    obtain ⟨a1, a2⟩ := (hs y).1 hy
    exact A.𝓕.free_agrees z hz y.1 y.2 ⟨_, mem_closedBall_zero_iff.2 (hd _ a2).1.le, (A.𝓕.𝔅.free z hz).left_inv a1⟩ _ ((A.𝓕.T.F y.1).v_mem (A.𝓕.parO p y.1))
  refine ⟨_, MultiDisks.pushChart_isHolChart (A.𝓕.agrees_parO p) hc h4, ?_, fun ζ hζ => ?_, fun w => rfl⟩
  · refine (MultiDisks.pushChart_source (A.𝓕.agrees_parO p)).trans ?_
    ext x
    constructor
    · rintro ⟨y, ⟨hy, -⟩, rfl⟩
      obtain ⟨a1, a2⟩ := (hs y).1 hy
      exact ⟨_, a2, congrArg (A.pr p) ((A.𝓕.𝔅.free z hz).left_inv a1)⟩
    · rintro ⟨ζ, hζ, rfl⟩
      have a := ht ζ (hd ζ hζ).1
      exact ⟨_, ⟨(hs _).2 ⟨(A.𝓕.𝔅.free z hz).map_target a, by rw [(A.𝓕.𝔅.free z hz).right_inv a]; exact hζ⟩, hcore ζ (hd ζ hζ).1⟩, rfl⟩
  · refine (MultiDisks.pushChart_proj (A.𝓕.agrees_parO p) (hcore ζ (hd ζ hζ).1)).trans ?_
    change g (A.𝓕.𝔅.free z hz ((A.𝓕.𝔅.free z hz).symm ζ)) / ρ = _
    rw [(A.𝓕.𝔅.free z hz).right_inv (ht ζ (hd ζ hζ).1)]

end SFT.Perturbation
