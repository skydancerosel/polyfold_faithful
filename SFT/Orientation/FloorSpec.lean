import SFT.Orientation.PointChoice

/-!
# The orientation of a floor compared in one step with a sum of orientations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The orientation `floorSecOr o` of the operator of a floor is obtained from an orientation `o` of the operator on the sections: the constants at the punctures and the variations of the complex structure are added as columns, then the constraints and the levels are imposed. The columns have finite rank, so all steps together are one gluing map from
`0 ⊕ (0 ⊕ D)` to `0 ⊕ (0 ⊕ L)`, where `L` is the operator of the floor on `{e = 0, ℓ = 0}`.

* `Orientation.sumRay_glue`: an orientation of a space of finite dimension in front of a gluing map.
* `Orientation.glue_levelOr_constrOr`: the statement for operators between Banach spaces.
* **`floorE`, `floorSecOr_spec`**: the isomorphism for a floor, and `κ_V ⊕ (κ_K ⊕ o) ↦ ν ⊕ (τ ⊕ floorSecOr o)`.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.ambiguousOpen false
open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)
noncomputable section
namespace SFT
open EndSystem EndSystem.EndBundle Orientation SFT.Glue


namespace Orientation

/-- An orientation of a space of finite dimension in front of a gluing map. -/
theorem sumRay_glue {K E F G H : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {T : FredholmOp E F} {S : FredholmOp G H} (h : Near A Γ T S) (κ : Or (Orientation.zK K)) (r : Or T) :
    sumRay κ (Orientation.glue h r) = Orientation.glue ((near_id (Orientation.zK K)).sum h) (sumRay κ r) := by
  rw [glue_sum (near_id (Orientation.zK K)) h, glue_refl]

/-- **The orientation of an operator with variations, constants, constraints and levels**, compared in one step with the sum of the orientations: `κ_V ⊕ (κ_K ⊕ o)` goes to `ν ⊕ (τ ⊕ levelOr τ (constrOr κ_V ν m))`, if `m` is the orientation `κ_K ∧ o` of the operator `M` with the columns of the constants. -/
theorem glue_levelOr_constrOr {V K E F N X I L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup I] [NormedSpace ℝ I] [FiniteDimensional ℝ I] [CompleteSpace I]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] {e : (V × (K × E)) →L[ℝ] N} (c : ConstraintCut e X) (B : V →L[ℝ] F) (C : K →L[ℝ] F) {D : FredholmOp E F} {M : FredholmOp (K × E) F}
    (hM : ∀ w, M.1 (ContinuousLinearEquiv.refl ℝ _ w) = ContinuousLinearEquiv.refl ℝ F ((colsOp C D).1 w)) (d : ShiftSplit (c.op B M) I L) (κ : Or (Orientation.zK V)) (κK : Or (Orientation.zK K)) (ν : Or (Orientation.zK N)) (τ : Or (Orientation.zK I)) (o : Or D) :
    ∃ hN : Orientation.Near (c.toE.trans ((ContinuousLinearEquiv.refl ℝ N).prodCongr d.toE)) (ContinuousLinearEquiv.refl ℝ _) (Orientation.prodOp (Orientation.zK V) (Orientation.prodOp (Orientation.zK K) D)) (Orientation.prodOp (Orientation.zK N) (Orientation.prodOp (Orientation.zK I) d.op)),
      Orientation.glue hN (sumRay κ (sumRay κK o)) = sumRay ν (sumRay τ (levelOr d τ (constrOr c B κ ν (conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ F) hM (colsOr C κK o))))) := by
  have g₁ : Orientation.Near (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ F) (colsOp C D) M := near_of_eq hM
  have g := (near_cols C D).trans g₁
  have hg : Orientation.glue g (sumRay κK o) = conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ F) hM (colsOr C κK o) := by
    rw [← glue_eq_conjOr g₁ hM, colsOr, glue_glue (near_cols C D) g₁ g]
  rw [← hg]
  set q := Orientation.glue g (sumRay κK o)
  have hd : Orientation.Near d.toE (punitE F) (c.op B M) (Orientation.prodOp (Orientation.zK I) d.op) := near_of_eq d.intertwines
  have k₁ := (near_id (Orientation.zK V)).sum g
  have k₂ := c.near B M
  have k₃ := (near_id (Orientation.zK N)).sum hd
  have k₁₂ := k₁.trans k₂
  have k := k₁₂.trans k₃
  have hN : Orientation.Near (c.toE.trans ((ContinuousLinearEquiv.refl ℝ N).prodCongr d.toE)) (ContinuousLinearEquiv.refl ℝ _) (Orientation.prodOp (Orientation.zK V) (Orientation.prodOp (Orientation.zK K) D)) (Orientation.prodOp (Orientation.zK N) (Orientation.prodOp (Orientation.zK I) d.op)) := k
  refine ⟨hN, ?_⟩
  rw [levelOr_spec, ← glue_eq_conjOr hd, sumRay_glue, constrOr_spec, sumRay_glue, glue_glue k₁ k₂ k₁₂, glue_glue k₁₂ k₃ k]
  rfl

end Orientation

section One
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (ho : HasOrbitEnds W J a u) [Fintype W.Γ] (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j Z V) {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N) (hW : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u)
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁)

/-- **The isomorphism** `V × (constants × sections) ≃ N × (levels × {e = 0, ℓ = 0})`. -/
def floorE : (V × ((W.Γ → ℝ × ℝ) × (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) ≃L[ℝ]
    ((∀ p, N p) × ((I → ℝ) × LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ))) :=
  c.toE.trans ((ContinuousLinearEquiv.refl ℝ (∀ p, N p)).prodCongr (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).toE)

/-- **The orientation of a floor.** The isomorphism `floorE` takes `κ_V ⊕ (κ_K ⊕ o)` to `ν ⊕ (τ ⊕ floorSecOr o)`, where `κ_V`, `κ_K` are the complex orientations of the variations and of the constants, and `ν` is the orientation of the values of the constraints. -/
theorem floorSecOr_spec (τ : Or (Orientation.zK (I → ℝ))) (o : Or (floorSec 𝒜 h ho hℓ m)) :
    ∃ hN : Orientation.Near (floorE 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c) (ContinuousLinearEquiv.refl ℝ _) (Orientation.prodOp (Orientation.zK V) (Orientation.prodOp (Orientation.zK (W.Γ → ℝ × ℝ)) (floorSec 𝒜 h ho hℓ m))) (Orientation.prodOp (Orientation.zK (∀ p, N p)) (Orientation.prodOp (Orientation.zK (I → ℝ)) (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).op)),
      Orientation.glue hN (sumRay (vcx 𝒱.rot_rot) (sumRay (vcx (constRot_sq ho D₀)) o)) = sumRay (𝒦.conOr ht) (sumRay τ (floorSecOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c τ o)) := by
  exact glue_levelOr_constrOr c (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (constCol 𝒜 h ho D₀ hℓ m) (floorMapOp_eq 𝒜 h ho D₀ hℓ m) (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c) (vcx 𝒱.rot_rot) (vcx (constRot_sq ho D₀)) (𝒦.conOr ht) τ o
end One
end SFT

