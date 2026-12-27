import Mathlib.Analysis.InnerProductSpace.Dual
import GWMemoir.P1FinalBd
import SFT.Building.BundleUniformizer
import Polyfold.Chapter5.ReflexiveFibres

/-!
# The model spaces of the charts of stable buildings: bump functions and reflexive fibres

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 5.1.4 (reflexive `(0, 1)`-fibres), Theorem 5.5.7 and Proposition 5.5.8 (sc-smooth bump functions); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), §18.3 (the spaces of maps and of forms).

The levels of the spaces of maps and of forms are closed subspaces of finite products of the Hilbert spaces `H^{k,δ}(ℝ × S¹)` and of finite-dimensional spaces, normed by the maximum of the norms. Such a norm is dominated by a
Hilbert norm (`QuadDominated`), and it is complete, so that it is equivalent to one.

* **`isReflexive_of_quadDominated`**: a complete normed space whose norm is dominated by a Hilbert norm is reflexive.
* `quadDominated_spR`, `quadDominated_endSp`, `quadDominated_endForms`: the levels of the spaces of maps and of forms for a system of ends.
* `ChartData.quadDominated_Sp`, `ChartData.quadDominated_Fm`: the levels of the space of the parameters and of the space of the forms of a chart of the space of stable buildings.
* **`ChartData.admitsBumpFunctions`**: the M-polyfold `O` of a chart admits sc-smooth bump functions; **`ChartData.FormData.hasReflexiveFibers`**: the strong bundle `K → O` has reflexive `(0, 1)`-fibres.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology
open scoped Manifold ContDiff
open GWMemoir Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Norms dominated by a Hilbert norm -/

section Reflexive

/-- A real Hilbert space is reflexive. -/
theorem isReflexive_of_hilbert (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] : IsReflexive V := by
  intro F
  let T : V →L[ℝ] StrongDual ℝ V := innerSL ℝ
  refine ⟨(InnerProductSpace.toDual ℝ V).symm (F.comp T), ContinuousLinearMap.ext fun φ => ?_⟩
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ V).surjective φ
  rw [NormedSpace.dual_def, InnerProductSpace.toDual_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  exact congrArg F (ContinuousLinearMap.ext fun w => rfl)

/-- Reflexivity passes along a continuous linear isomorphism. -/
theorem isReflexive_of_equiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W) (h : IsReflexive W) : IsReflexive V := by
  intro F
  let T : StrongDual ℝ W →L[ℝ] StrongDual ℝ V := (ContinuousLinearMap.compL ℝ V W ℝ).flip (e : V →L[ℝ] W)
  obtain ⟨w, hw⟩ := h (F.comp T)
  refine ⟨e.symm w, ContinuousLinearMap.ext fun φ => ?_⟩
  have h1 := congrArg (fun G : StrongDual ℝ (StrongDual ℝ W) => G (φ.comp (e.symm : W →L[ℝ] V))) hw
  rw [NormedSpace.dual_def]
  refine (h1 : φ (e.symm w) = F (T (φ.comp (e.symm : W →L[ℝ] V)))).trans (congrArg F (ContinuousLinearMap.ext fun v => ?_))
  change φ (e.symm (e v)) = φ v
  rw [e.symm_apply_apply]

/-- The vector space `V` without its norm. -/
def Unnormed (V : Type*) : Type _ := V

instance {V : Type*} [h : AddCommGroup V] : AddCommGroup (Unnormed V) := h

instance {V : Type*} [AddCommGroup V] [h : Module ℝ V] : Module ℝ (Unnormed V) := h

/-- **A complete normed space whose norm is dominated by a Hilbert norm is reflexive**: the symmetrized form is a scalar product, and its norm is equivalent to the given one. -/
theorem isReflexive_of_quadDominated {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [hV : CompleteSpace V] (h : QuadDominated V) : IsReflexive V := by
  obtain ⟨b, hb⟩ := h
  let e : V ≃ₗ[ℝ] Unnormed V := LinearEquiv.refl ℝ V
  let core : InnerProductSpace.Core ℝ (Unnormed V) :=
    { inner := fun u v => (b (e.symm u) (e.symm v) + b (e.symm v) (e.symm u)) / 2
      conj_inner_symm := fun u v => by simp [add_comm]
      re_inner_nonneg := fun v => by
        have := (sq_nonneg ‖e.symm v‖).trans (hb (e.symm v))
        simp only [RCLike.re_to_real]; linarith
      add_left := fun u v w => by simp only [map_add, add_apply]; ring
      smul_left := fun u v r => by simp only [map_smul, smul_apply, smul_eq_mul, conj_trivial]; ring
      definite := fun v hv => by
        have h1 : (b (e.symm v) (e.symm v) + b (e.symm v) (e.symm v)) / 2 = 0 := hv
        have h2 := hb (e.symm v)
        have h3 : ‖e.symm v‖ ^ 2 ≤ 0 := by linarith
        exact e.symm.map_eq_zero_iff.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))) }
  let n1 : NormedAddCommGroup (Unnormed V) := core.toNormedAddCommGroup
  let n2 : InnerProductSpace ℝ (Unnormed V) := InnerProductSpace.ofCore core.toCore
  have hsq : ∀ v : V, ‖e v‖ ^ 2 = b v v := fun v => by
    have h1 : inner ℝ (e v) (e v) = (b v v + b v v) / 2 := rfl
    rw [← real_inner_self_eq_norm_sq, h1]; ring
  let e' : V ≃L[ℝ] Unnormed V := e.toContinuousLinearEquivOfBounds (Real.sqrt ‖b‖) 1 (fun v => by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [hsq, mul_pow, Real.sq_sqrt (norm_nonneg _)]
      calc b v v ≤ ‖b v v‖ := le_abs_self _
        _ ≤ ‖b‖ * ‖v‖ * ‖v‖ := b.le_opNorm₂ v v
        _ = ‖b‖ * ‖v‖ ^ 2 := by ring) fun w => by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [one_mul, ← e.apply_symm_apply w, hsq, e.symm_apply_apply]
      exact hb _
  have : CompleteSpace (Unnormed V) := (completeSpace_congr (e := e'.toEquiv) e'.isUniformEmbedding).1 hV
  exact isReflexive_of_equiv e' (isReflexive_of_hilbert _)

end Reflexive

/-! ## 2. The spaces of maps and of forms for a system of ends -/

theorem quadDominated_sub {W : ScBanach} {m : ℕ} (hW : QuadDominated (W m)) {S : Submodule ℝ (W 0)} (h : W.IsScSubspace S) : QuadDominated ((W.ofSubspace h) m) := hW.submodule _

theorem quadDominated_const (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (m : ℕ) : QuadDominated ((ScBanach.const V) m) := quadDominated_of_finiteDimensional V

theorem quadDominated_scProd {W W' : ScBanach} {m : ℕ} (h : QuadDominated (W m)) (h' : QuadDominated (W' m)) : QuadDominated ((W.prod W') m) := h.prod h'

section Ends

variable {X : NodedSurface} (W : EndSystem X)

/-- The levels of the space of the functions are dominated by Hilbert norms. -/
theorem quadDominated_spR (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) : QuadDominated ((W.spR ℓ hℓ) m) := by
  have := Classical.decEq W.cov.J
  have := Classical.decEq W.pts
  refine quadDominated_sub ?_ _
  have h1 : QuadDominated (∀ a : W.cov.Idx, H (ℓ + m) (Neck.δ_nonneg (W.cov.wt a) (W.cov.wt_zero a) (W.cov.wt_mono a) m)) := QuadDominated.pi fun _ => quadDominated_H _ _
  have h2 : QuadDominated (W.pts → ℝ) := quadDominated_of_finiteDimensional _
  exact h1.prod h2

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The levels of the space of the maps are dominated by Hilbert norms. -/
theorem quadDominated_endSp (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) : QuadDominated ((W.sp F ℓ hℓ) m) := QuadDominated.pi fun _ : Fin (Module.finrank ℝ F) => quadDominated_spR W ℓ hℓ m

variable {W}

/-- The levels of the space of the forms are dominated by Hilbert norms. -/
theorem quadDominated_endForms (B : W.EndBundle F) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) : QuadDominated ((B.sp ℓ hℓ) m) := quadDominated_sub (quadDominated_endSp W.free ℓ hℓ m) _

end Ends

/-! ## 3. The charts of the space of stable buildings -/

section Charts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

/-- The levels of the space of the maps, with the parameters of the ends, are dominated by Hilbert norms. -/
theorem quadDominated_ZSp (X : ChartData δ) (m : ℕ) : QuadDominated ((ZSp δ X.hB X.N) m) := by
  let := X.hB.fintypeFree
  exact quadDominated_scProd (W := ScBanach.const (NPar X.B)) (W' := (endSystem δ X.hB).sp (ℝ × RN X.N) 3 (by norm_num)) (quadDominated_const _ m) (quadDominated_endSp _ _ _ _)

/-- The levels of the space of the parameters of a chart are dominated by Hilbert norms. -/
theorem quadDominated_Sp (X : ChartData δ) (m : ℕ) : QuadDominated (X.Sp m) :=
  quadDominated_scProd (quadDominated_scProd (quadDominated_const _ m) (quadDominated_scProd (quadDominated_const _ m) (quadDominated_ZSp X m))) (quadDominated_const _ m)

/-- The levels of the space of the forms of a chart are dominated by Hilbert norms. -/
theorem quadDominated_Fm (X : ChartData δ) (m : ℕ) : QuadDominated (X.Fm m) := quadDominated_endForms _ _ _ _

/-- **The M-polyfold of a chart of the space of stable buildings admits sc-smooth bump functions** (Proposition 5.5.8). -/
theorem admitsBumpFunctions (X : ChartData δ) : X.polyfold.AdmitsBumpFunctions :=
  MPolyfold.admitsBumpFunctions_of_quadDominated fun _ => ⟨saURetractChart X.isScRetract ⟨_, X.center_mem⟩, X.polyfold.isChart_of_mem (mem_singleton _), mem_univ _, X.quadDominated_Sp 0⟩

/-- **The strong bundle over a chart has reflexive `(0, 1)`-fibres** (Definition 5.1.4). -/
theorem FormData.hasReflexiveFibers {X : ChartData δ} (D : X.FormData) : D.bundle.HasReflexiveFibers :=
  StrongBundle.hasReflexiveFibers_of_atlas fun c hc => by
    rw [mem_singleton_iff.1 hc]
    exact isReflexive_of_quadDominated (X.quadDominated_Fm 1)

end ChartData

end Charts

end SFT
