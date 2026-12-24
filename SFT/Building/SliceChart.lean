import SFT.Orbit.ProperRetraction
import SFT.Orbit.OrbitSpace

/-!
# Charts of the ambient space adapted to a submanifold of `Q` and to the retraction onto `Q`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.4: the constraints at the additional marked
points are given by submanifolds `H_z ⊂ Q` of codimension `2` or `1`. The maps of this library have values in `ℝ × ℝᴺ`, where `φ : Q → ℝᴺ` is a
proper embedding, and `ℛ : ℝᴺ → ℝᴺ` retracts a neighbourhood of `φ(Q)` onto `φ(Q)`. A chart of `Q` in which `H_z` is linear is not enough: the
modification of a map near the constraint must be defined for maps with values in `ℝᴺ`, preserve the maps with values in `Q`, and commute with `ℛ`.

* `Transversal`: a submanifold of codimension `d` near a point `q₀`, given as `{h = 0}` with `h : Q → ℝᵈ` a submersion at `q₀`.
* `SliceChart`: a chart `ψ` of `ℝᴺ` near `φ(q₀)` with `pr ∘ ψ ∘ φ = h` and `ψ ∘ ℛ = p ∘ ψ`, `p` and `pr` linear.
* **`exists_sliceChart`**: such a chart exists.
* `SliceChart.move`: `y ↦ ψ⁻¹(ψ(y) - c · sec(e))`, with its smoothness, `ℛ ∘ move = move ∘ ℛ`, and the preservation of `φ(Q)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open Polyfold

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ}

variable (E Q) in
/-- **A submanifold of codimension `d` near a point**: the set `{h = 0}` in the open set `dom ∋ q₀`, with `h(q₀) = 0` and `dh(q₀)` surjective. -/
structure Transversal (d : ℕ) where
  q₀ : Q
  dom : Set Q
  isOpen_dom : IsOpen dom
  mem : q₀ ∈ dom
  h : Q → RN d
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN d) ∞ h
  h_center : h q₀ = 0
  surj : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN d) h q₀)

/-- The submanifold itself. -/
def Transversal.carrier {d : ℕ} (T : Transversal E Q d) : Set Q := {q ∈ T.dom | T.h q = 0}

/-- **A chart of `ℝᴺ` adapted to a submanifold of `Q` and to the retraction `ℛ` onto `Q`.** -/
structure SliceChart {d : ℕ} (φ : Q → RN N) (ℛ : RN N → RN N) (T : Transversal E Q d) where
  ψ : OpenPartialHomeomorph (RN N) (RN N)
  smooth : ContDiffOn ℝ ∞ ψ ψ.source
  smooth_symm : ContDiffOn ℝ ∞ ψ.symm ψ.target
  center : φ T.q₀ ∈ ψ.source
  pr : RN N →L[ℝ] RN d
  sec : RN d →L[ℝ] RN N
  p : RN N →L[ℝ] RN N
  pr_sec : ∀ e, pr (sec e) = e
  pr_p : ∀ y, pr (p y) = pr y
  p_sec : ∀ e, p (sec e) = sec e
  ret : ∀ y ∈ ψ.source, ℛ y ∈ ψ.source ∧ ψ (ℛ y) = p (ψ y)
  ret_mem : ∀ y ∈ ψ.source, ℛ y ∈ range φ
  pr_emb : ∀ q, φ q ∈ ψ.source → q ∈ T.dom ∧ pr (ψ (φ q)) = T.h q

/-- **Existence of adapted charts.** -/
theorem exists_sliceChart [T2Space Q] {d : ℕ} {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {ℛ : RN N → RN N} {O₁ : Set (RN N)}
    (hℛ : ContDiff ℝ ∞ ℛ) (hO₁ : IsOpen O₁) (hφO : range φ ⊆ O₁) (hfix : ∀ x, ℛ (φ x) = φ x) (hret : ∀ y ∈ O₁, ℛ y ∈ range φ)
    (T : Transversal E Q d) : Nonempty (SliceChart φ ℛ T) := by
  obtain ⟨g₀, hg₀, hgφ⟩ := exists_contDiff_extension hφ T.smooth
  set y₀ := φ T.q₀
  have hy₀ : y₀ ∈ O₁ := hφO ⟨_, rfl⟩
  have hR₀ : ℛ y₀ = y₀ := hfix _
  have hRR : ∀ y ∈ O₁, ℛ (ℛ y) = ℛ y := fun y hy => by obtain ⟨q, hq⟩ := hret y hy; rw [← hq, hfix]
  let g : RN N → RN d := fun y => g₀ (ℛ y)
  have hg : ContDiff ℝ ∞ g := hg₀.comp hℛ
  have hgR : ∀ y ∈ O₁, g (ℛ y) = g y := fun y hy => congrArg g₀ (hRR y hy)
  have hg0 : g y₀ = 0 := by change g₀ (ℛ y₀) = 0; rw [hR₀, hgφ, T.h_center]
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set A := fderiv ℝ ℛ y₀
  have hA : HasFDerivAt ℛ A y₀ := (hℛ.differentiable h1 y₀).hasFDerivAt
  set Bg := fderiv ℝ g y₀
  have hB : HasFDerivAt g Bg y₀ := (hg.differentiable h1 y₀).hasFDerivAt
  have hA' : HasFDerivAt ℛ A (ℛ y₀) := by rw [hR₀]; exact hA
  have hB' : HasFDerivAt g Bg (ℛ y₀) := by rw [hR₀]; exact hB
  have hAA : A.comp A = A := (hA'.comp y₀ hA).unique
    (hA.congr_of_eventuallyEq (by filter_upwards [hO₁.mem_nhds hy₀] with y hy using hRR y hy))
  have hBA : Bg.comp A = Bg := (hB'.comp y₀ hA).unique
    (hB.congr_of_eventuallyEq (by filter_upwards [hO₁.mem_nhds hy₀] with y hy using hgR y hy))
  have hAA' : ∀ y, A (A y) = A y := fun y => DFunLike.congr_fun hAA y
  have hBA' : ∀ y, Bg (A y) = Bg y := fun y => DFunLike.congr_fun hBA y
  -- the derivative of `g` is surjective
  have hBs : Surjective Bg := by
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, RN N) φ T.q₀ := (hφ.contMDiff T.q₀).mdifferentiableAt h1
    have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN d) (g ∘ φ) T.q₀ = (mfderiv 𝓘(ℝ, RN N) 𝓘(ℝ, RN d) g y₀).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) φ T.q₀) :=
      mfderiv_comp T.q₀ (hg.contMDiff y₀ |>.mdifferentiableAt h1) h2
    have h4 : g ∘ φ = T.h := funext fun q => by change g₀ (ℛ (φ q)) = _; rw [hfix, hgφ]
    rw [h4, mfderiv_eq_fderiv] at h3
    intro e
    obtain ⟨v, hv⟩ := T.surj e
    exact ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) φ T.q₀ v, (DFunLike.congr_fun h3 v).symm.trans hv⟩
  obtain ⟨s₀, hs₀⟩ := (Bg : RN N →ₗ[ℝ] RN d).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hBs)
  let sec : RN d →L[ℝ] RN N := A.comp (LinearMap.toContinuousLinearMap s₀)
  have hsec : ∀ e, Bg (sec e) = e := fun e => (hBA' _).trans (LinearMap.congr_fun hs₀ e)
  have hAsec : ∀ e, A (sec e) = sec e := fun e => hAA' _
  let ψ₀ : RN N → RN N := fun y => sec (g y) + (A (ℛ y - y₀) - sec (Bg (ℛ y - y₀))) + ((y - ℛ y) - A (y - ℛ y))
  have hψ₀ : ContDiff ℝ ∞ ψ₀ := by
    have h2 : ContDiff ℝ ∞ fun y => ℛ y - y₀ := hℛ.sub contDiff_const
    have h3 : ContDiff ℝ ∞ fun y => y - ℛ y := contDiff_id.sub hℛ
    exact ((sec.contDiff.comp hg).add ((A.contDiff.comp h2).sub (sec.contDiff.comp (Bg.contDiff.comp h2)))).add
      (h3.sub (A.contDiff.comp h3))
  have hψd : HasFDerivAt ψ₀ ((ContinuousLinearEquiv.refl ℝ (RN N) : RN N ≃L[ℝ] RN N) : RN N →L[ℝ] RN N) y₀ := by
    have h2 : HasFDerivAt (fun y => ℛ y - y₀) A y₀ := hA.sub_const y₀
    have h3 : HasFDerivAt (fun y => y - ℛ y) (ContinuousLinearMap.id ℝ (RN N) - A) y₀ := (hasFDerivAt_id y₀).sub hA
    have h4 := ((sec.hasFDerivAt.comp y₀ hB).add ((A.hasFDerivAt.comp y₀ h2).sub
      (sec.hasFDerivAt.comp y₀ (Bg.hasFDerivAt.comp y₀ h2)))).add (h3.sub (A.hasFDerivAt.comp y₀ h3))
    refine h4.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change sec (Bg v) + (A (A v) - sec (Bg (A v))) + ((v - A v) - A (v - A v)) = v
    rw [hAA', hBA', map_sub, hAA']; abel
  have hprψ : ∀ y, Bg (ψ₀ y) = g y := fun y => by
    simp only [ψ₀, map_add, map_sub, hsec, hBA']; abel
  have hpψ : ∀ y ∈ O₁, ψ₀ (ℛ y) = A (ψ₀ y) := fun y hy => by
    simp only [ψ₀, hRR y hy, hgR y hy, map_add, map_sub, hAsec, hAA']; abel
  -- the chart
  let Ψ := (hψ₀.contDiffAt (x := y₀)).toOpenPartialHomeomorph ψ₀ hψd h1
  have hΨ : ⇑Ψ = ψ₀ := rfl
  obtain ⟨W, hW, hW'⟩ := hφ.isClosedEmbedding.isInducing.isOpen_iff.1 T.isOpen_dom
  let D : Set (RN N) := {y | fderiv ℝ ψ₀ y ∈ range ((↑) : (RN N ≃L[ℝ] RN N) → RN N →L[ℝ] RN N)}
  have hD : IsOpen D := ContinuousLinearEquiv.isOpen.preimage (hψ₀.continuous_fderiv h1)
  let S₁ : Set (RN N) := (Ψ.source ∩ O₁) ∩ (W ∩ D)
  have hS₁ : IsOpen S₁ := (Ψ.open_source.inter hO₁).inter (hW.inter hD)
  have hy₁ : y₀ ∈ S₁ := by
    refine ⟨⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ hψd h1, hy₀⟩, ?_, ?_⟩
    · change T.q₀ ∈ φ ⁻¹' W; rw [hW']; exact T.mem
    · exact ⟨_, hψd.fderiv.symm⟩
  let S₂ : Set (RN N) := S₁ ∩ ℛ ⁻¹' S₁
  have hS₂ : IsOpen S₂ := hS₁.inter (hS₁.preimage hℛ.continuous)
  let Φ := Ψ.restrOpen S₂ hS₂
  have hΦs : Φ.source = S₂ := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.2 fun y hy => hy.1.1.1
  have hΦ : ⇑Φ = ψ₀ := rfl
  refine ⟨⟨Φ, hψ₀.contDiffOn, fun y hy => ?_, ?_, Bg, sec, A, hsec, hBA', hAsec, fun y hy => ?_, fun y hy => ?_, fun q hq => ?_⟩⟩
  · have h2 : Φ.symm y ∈ S₂ := hΦs ▸ Φ.map_target hy
    obtain ⟨e, he⟩ := h2.1.2.2
    refine (Φ.contDiffAt_symm (f₀' := e) hy ?_ hψ₀.contDiffAt).contDiffWithinAt
    rw [he]
    exact (hψ₀.differentiable h1 _).hasFDerivAt
  · rw [hΦs]
    exact ⟨hy₁, show ℛ y₀ ∈ S₁ by rw [hR₀]; exact hy₁⟩
  · rw [hΦs] at hy ⊢
    exact ⟨⟨hy.2, show ℛ (ℛ y) ∈ S₁ by rw [hRR y hy.1.1.2]; exact hy.2⟩, hpψ y hy.1.1.2⟩
  · rw [hΦs] at hy
    exact hret y hy.1.1.2
  · rw [hΦs] at hq
    refine ⟨hW' ▸ hq.1.2.1, ?_⟩
    change Bg (ψ₀ (φ q)) = T.h q
    rw [hprψ]
    change g₀ (ℛ (φ q)) = _
    rw [hfix, hgφ]

namespace SliceChart

variable {d : ℕ} {φ : Q → RN N} {ℛ : RN N → RN N} {T : Transversal E Q d} (C : SliceChart φ ℛ T)

/-- `y ↦ ψ⁻¹(ψ(y) - c · sec(e))`. -/
def move (c : ℝ) (e : RN d) (y : RN N) : RN N := C.ψ.symm (C.ψ y - c • C.sec e)

/-- The set in which `move` is defined. -/
def moveDom : Set (RN d × ℝ × RN N) := {q | q.2.2 ∈ C.ψ.source ∧ C.ψ q.2.2 - q.2.1 • C.sec q.1 ∈ C.ψ.target}

theorem isOpen_moveDom : IsOpen C.moveDom := by
  have h1 : IsOpen {q : RN d × ℝ × RN N | q.2.2 ∈ C.ψ.source} := C.ψ.open_source.preimage (continuous_snd.comp continuous_snd)
  have h2 : ContinuousOn (fun q : RN d × ℝ × RN N => C.ψ q.2.2 - q.2.1 • C.sec q.1) {q | q.2.2 ∈ C.ψ.source} :=
    (C.ψ.continuousOn.comp (continuous_snd.comp continuous_snd).continuousOn fun _ h => h).sub
      ((continuous_fst.comp continuous_snd).smul (C.sec.continuous.comp continuous_fst)).continuousOn
  exact h2.isOpen_inter_preimage h1 C.ψ.open_target

theorem contDiffOn_move : ContDiffOn ℝ ∞ (fun q : RN d × ℝ × RN N => C.move q.2.1 q.1 q.2.2) C.moveDom := by
  refine C.smooth_symm.comp ?_ fun q hq => hq.2
  exact (C.smooth.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun q hq => hq.1).sub
    ((contDiff_fst.comp contDiff_snd).smul (C.sec.contDiff.comp contDiff_fst)).contDiffOn

variable {C} {c : ℝ} {e : RN d} {y : RN N}

theorem move_zero (hy : y ∈ C.ψ.source) : C.move 0 e y = y := by
  rw [move, zero_smul, sub_zero, C.ψ.left_inv hy]

theorem move_zero' (hy : y ∈ C.ψ.source) : C.move c 0 y = y := by
  rw [move, map_zero, smul_zero, sub_zero, C.ψ.left_inv hy]

theorem move_mem (h : (e, c, y) ∈ C.moveDom) : C.move c e y ∈ C.ψ.source := C.ψ.map_target h.2

theorem ψ_move (h : (e, c, y) ∈ C.moveDom) : C.ψ (C.move c e y) = C.ψ y - c • C.sec e := C.ψ.right_inv h.2

theorem pr_move (h : (e, c, y) ∈ C.moveDom) : C.pr (C.ψ (C.move c e y)) = C.pr (C.ψ y) - c • e := by
  rw [ψ_move h, map_sub, map_smul, C.pr_sec]

/-- **`move` commutes with the retraction onto `Q`.** -/
theorem move_ret (h : (e, c, y) ∈ C.moveDom) : (e, c, ℛ y) ∈ C.moveDom ∧ C.move c e (ℛ y) = ℛ (C.move c e y) := by
  have h1 := C.ret y h.1
  have h2 := C.ret _ (move_mem h)
  have h3 : C.ψ (ℛ y) - c • C.sec e = C.ψ (ℛ (C.move c e y)) := by
    rw [h1.2, h2.2, ψ_move h, map_sub, map_smul, C.p_sec]
  refine ⟨⟨h1.1, ?_⟩, ?_⟩
  · change C.ψ (ℛ y) - c • C.sec e ∈ _
    rw [h3]; exact C.ψ.map_source h2.1
  · rw [move, h3, C.ψ.left_inv h2.1]

/-- **`move` preserves `φ(Q)`.** -/
theorem move_mem_range (hfix : ∀ x, ℛ (φ x) = φ x) (h : (e, c, y) ∈ C.moveDom) (hy : y ∈ range φ) : C.move c e y ∈ range φ := by
  obtain ⟨q, rfl⟩ := hy
  have h1 := (move_ret h).2
  rw [hfix] at h1
  rw [h1]
  exact C.ret_mem _ (move_mem h)

/-- On `φ(Q)`: `y ∈ φ(H)` if and only if `pr ψ(y) = 0`. -/
theorem pr_eq_zero_iff (hφ : Injective φ) (hy : y ∈ C.ψ.source) (h : y ∈ range φ) : C.pr (C.ψ y) = 0 ↔ y ∈ φ '' T.carrier := by
  obtain ⟨q, rfl⟩ := h
  have h1 := C.pr_emb q hy
  rw [h1.2]
  exact ⟨fun h2 => ⟨q, ⟨h1.1, h2⟩, rfl⟩, fun ⟨q', h2, h3⟩ => hφ h3 ▸ h2.2⟩

end SliceChart

end SFT
