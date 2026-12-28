import SFT.MarkedInvariance.FormCuts
import SFT.MarkedInvariance.BlockIntegral
import SFT.Marked.FloorSplits
import SFT.Marked.FaceNull
import SFT.Marked.SheetBranches

/-!
# The form `τ ∧ Ω_w(b)` on the faces with several pieces off the floor of the sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 15.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definition 9.3.8, Theorem 15.4.1.

Let `α` be a solution of a perturbation for the buildings `b ⊔ c` with a marked sphere `c`, and let `α` have two floors: the floor of `c`, and one other floor. The floor of `c` may contain further connected pieces which are not trivial cylinders, and it is treated as a whole: its tangent space is one factor.

* `altWedge_eq_zero_of_finrank_le`: `τ₀^*a ∧ τ₁^*b` vanishes on vectors which are carried into spaces `E₀`, `E₁` with `dim E₀ + dim E₁ ≤ deg a + deg b`, if one of the forms vanishes on its space in the top degree;
* `sphereBlockForm_eq_zero_upper`, `sphereBlockForm_eq_zero_lower`: the form `τ ∧ Ω_w(b)` in the top degree, if there is a null vector of the values at the marked points on the floor without `c`;
* **`SpherePerturbation.sphereBlockForm_eq_zero_of_pieces`**: if the floor without `c` has two or more connected pieces which are not trivial cylinders, then `τ ∧ Ω_w(b) = 0` on the boundary sheets at `α`, in the top degree. The null vector shifts these pieces against each other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter

noncomputable section

namespace SFT

open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.MPolyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle Building SFT.Perturbation Linearization15

/-! ## 1. Products in the top degree -/

section Degrees

variable {V V₀ V₁ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₁] [Module ℝ V₁]

/-- **A product in the top degree vanishes if one factor does.** Let `τ₀`, `τ₁` carry the vectors `β` into `E₀`, `E₁` with `dim E₀ + dim E₁ ≤ k + l`, and let `a = 0` on `E₀` if `dim E₀ ≤ k`, or `b = 0` on `E₁` if `dim E₁ ≤ l`. Then `(τ₀^*a ∧ τ₁^*b)(β) = 0`. -/
theorem altWedge_eq_zero_of_finrank_le {k l r : ℕ} (a : V₀ [⋀^Fin k]→ₗ[ℝ] ℝ) (b : V₁ [⋀^Fin l]→ₗ[ℝ] ℝ) (τ₀ : V →ₗ[ℝ] V₀) (τ₁ : V →ₗ[ℝ] V₁) (E₀ : Submodule ℝ V₀) (E₁ : Submodule ℝ V₁) [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁]
    (hr : k + l = r) (hr' : Module.finrank ℝ E₀ + Module.finrank ℝ E₁ ≤ r)
    (h : (Module.finrank ℝ E₀ ≤ k → ∀ v : Fin k → V₀, (∀ i, v i ∈ E₀) → a v = 0) ∨ (Module.finrank ℝ E₁ ≤ l → ∀ v : Fin l → V₁, (∀ i, v i ∈ E₁) → b v = 0))
    (β : Fin r → V) (hβ₀ : ∀ i, τ₀ (β i) ∈ E₀) (hβ₁ : ∀ i, τ₁ (β i) ∈ E₁) : ((altWedge (a.compLinearMap τ₀) (b.compLinearMap τ₁)).domDomCongr (finCongr hr)) β = 0 := by
  subst hr
  change altWedge _ _ _ = 0
  rw [altWedge_apply]
  unfold wedgeFun wedgeFunAux
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_)
  rcases h with h | h
  · by_cases h1 : Module.finrank ℝ E₀ ≤ k
    · exact mul_eq_zero_of_left (h h1 _ fun i => hβ₀ _) _
    · exact mul_eq_zero_of_right _ (alternating_eq_zero_of_finrank b E₁ (by omega) _ fun i => hβ₁ _)
  · by_cases h1 : Module.finrank ℝ E₁ ≤ l
    · exact mul_eq_zero_of_right _ (h h1 _ fun i => hβ₁ _)
    · exact mul_eq_zero_of_left (alternating_eq_zero_of_finrank a E₀ (by omega) _ fun i => hβ₀ _) _

end Degrees

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ}

/-- The derivative of a map on a smaller open set. -/
theorem tangentMapOnCLM_mono {X Y : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P' : MPolyfold Y} {f : X → Y} {U W : Set X} (hf : P.IsScSmoothOn P' f U) (hW : IsOpen W) (hWU : W ⊆ U)
    {x : P.Level 1} (hx : P.levelVal 1 x ∈ W) {y : P'.Level 1} (hy : f (P.levelVal 1 x) = P'.levelVal 1 y) (α : P.tangentFiber x) : tangentMapOnCLM (hf.mono hW hWU) hx hy α = tangentMapOnCLM hf (hWU hx) hy α :=
  Subtype.ext ((tangentMapOnCLM_apply _ _ _ _).trans ((tangentMapOn_congr _ _ hW subset_rfl hWU (fun _ _ => rfl) (by rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber α.2]; exact hx)).trans (tangentMapOnCLM_apply _ _ _ _).symm))

/-! ## 2. The form with a null vector on the floor without the sphere -/

section Null

variable {ρ : ℝ → ℝ} (hρ : IsRise ρ) {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))
  {k l : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) {w : List ι} {N O : Set R.S.A.Obj} {fu fv : R.S.A.Obj → R.S.A.Obj} (hfu : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj fu O) (hfv : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj fv O)
  (hN : R.S.A.X.PObj.IsSubmanifoldOfDim N l) {x : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x ∈ O) (hy : R.S.A.X.PObj.levelVal 1 x ∈ N)
  (hred : ∀ α ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.IsReducedVec (R.S.A.X.PObj.levelVal 1 x) α)
  {yu yv : R.S.A.X.PObj.Level 1} (hyu : fu (R.S.A.X.PObj.levelVal 1 x) = R.S.A.X.PObj.levelVal 1 yu) (hyv : fv (R.S.A.X.PObj.levelVal 1 x) = R.S.A.X.PObj.levelVal 1 yv)
  (Eu : Submodule ℝ (R.S.A.X.PObj.tangentFiber yu)) (Ev : Submodule ℝ (R.S.A.X.PObj.tangentFiber yv)) [FiniteDimensional ℝ Eu] [FiniteDimensional ℝ Ev] (hr : Module.finrank ℝ Eu + Module.finrank ℝ Ev ≤ k + wordDeg d w)
  (α : Fin (k + wordDeg d w) → R.S.A.X.PObj.tangentFiber x) (hα : ∀ i, (α i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 x))
  (hαu : ∀ i, tangentMapOnCLM hfu hx hyu (α i) ∈ Eu) (hαv : ∀ i, tangentMapOnCLM hfv hx hyv (α i) ∈ Ev)

include hβ hN hy hred hr hα hαu hαv

/-- The sphere lies on the upper floor, and `v₀ ∈ E_v` is a null vector of the values at the marked points of the lower floor. -/
theorem sphereBlockForm_eq_zero_upper (h : IsTwoFloor R N O fu fv fun _ u => u.HasSphere) {v₀ : R.S.A.X.PObj.tangentFiber yv} (hv : v₀ ∈ Ev) (h0 : v₀ ≠ 0) (hnull : IsNullVec R.S.A.X.PObj (QPoly E Q) (markValues R) yv v₀) :
    sphereBlockForm R hρ Θ β η w x α = 0 := by
  obtain rfl : yu = _ := R.S.A.X.PObj.levelVal_injective 1 (hyu.symm.trans (R.S.A.X.PObj.levelVal_levelMk 1 _ (hfu.mapsTo_levelSet 1 ⟨hx, R.S.A.X.PObj.levelVal_mem x⟩)).symm)
  obtain rfl : yv = _ := R.S.A.X.PObj.levelVal_injective 1 (hyv.symm.trans (R.S.A.X.PObj.levelVal_levelMk 1 _ (hfv.mapsTo_levelSet 1 ⟨hx, R.S.A.X.PObj.levelVal_mem x⟩)).symm)
  rw [sphereBlockForm_upper hρ Θ β hβ η hfu hfv hN x hx hy hred h α hα]
  exact Finset.sum_eq_zero fun S _ => mul_eq_zero_of_right _ (altWedge_eq_zero_of_finrank_le _ _ _ _ Eu Ev _ hr
    (Or.inr fun h1 z hz => wordForm_eq_zero_of_isNullVec (isFiniteValued_markValues R) _ _ Ev h1 hv h0 hnull z hz) α hαu hαv)

/-- The sphere lies on the lower floor, and `v₀ ∈ E_u` is a null vector of the values at the marked points of the upper floor. -/
theorem sphereBlockForm_eq_zero_lower (h : IsTwoFloor R N O fu fv fun v _ => v.HasSphere) {v₀ : R.S.A.X.PObj.tangentFiber yu} (hv : v₀ ∈ Eu) (h0 : v₀ ≠ 0) (hnull : IsNullVec R.S.A.X.PObj (QPoly E Q) (markValues R) yu v₀) :
    sphereBlockForm R hρ Θ β η w x α = 0 := by
  obtain rfl : yu = _ := R.S.A.X.PObj.levelVal_injective 1 (hyu.symm.trans (R.S.A.X.PObj.levelVal_levelMk 1 _ (hfu.mapsTo_levelSet 1 ⟨hx, R.S.A.X.PObj.levelVal_mem x⟩)).symm)
  obtain rfl : yv = _ := R.S.A.X.PObj.levelVal_injective 1 (hyv.symm.trans (R.S.A.X.PObj.levelVal_levelMk 1 _ (hfv.mapsTo_levelSet 1 ⟨hx, R.S.A.X.PObj.levelVal_mem x⟩)).symm)
  rw [sphereBlockForm_lower hρ Θ β hβ η hfu hfv hN x hx hy hred h α hα]
  exact Finset.sum_eq_zero fun S _ => mul_eq_zero_of_right _ (altWedge_eq_zero_of_finrank_le _ _ _ _ Eu Ev _ hr
    (Or.inl fun h1 z hz => wordForm_eq_zero_of_isNullVec (isFiniteValued_markValues R) _ _ Eu h1 hv h0 hnull z hz) α hαu hαv)

end Null

/-! ## 3. The kernels at a solution with two floors -/

section Kernels

variable {𝒰 𝒱 : Set (BldSpace δ)} {Λ Θ : FormSpace δ → ℚ≥0}

/-- The linearization of `Λ` at a solution of another perturbation which agrees with `Λ` near the point. -/
theorem PerturbationOver.linearization_eq (h : PerturbationOver R 𝒰 Λ) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰) (he : EqNear (pullΛ R Θ) (pullΛ R Λ) (R.S.A.X.PObj.levelVal 1 x)) :
    linearization R.F (pullΛ R Θ) x = linearization R.F (pullΛ R Λ) x := by
  obtain ⟨O, k, s, σ, h1, h2, h3⟩ := (scPlusGermClass R.S.A).hasRepNear (h.multi.2 _ hx)
  exact linearization_congr hF ⟨O, k, s, σ, h1, h2, h3⟩ he

set_option maxHeartbeats 1000000 in
/-- **The kernels at a solution with two floors, with the dimensions.** Let `L` be a branch at `x` for which `ker L ∩ T^R_x` has finite dimension. The cut maps carry it into kernels `ker L_0`, `ker L_1` of branches at the floors, and the sum of the dimensions of these is at most `dim (ker L ∩ T^R_x)`. -/
theorem PerturbationOver.exists_floor_kernels (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hsp : SplitsAtFloors 𝒰 Λ α) (ht : α.data.top = 1)
    {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) {L : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization R.F (pullΛ R Λ) x).support)
    [FiniteDimensional ℝ ↥(LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x)] :
    ∃ (O : Set R.S.A.Obj) (hxO : R.S.A.X.PObj.levelVal 1 x ∈ O) (fv fu : R.S.A.Obj → R.S.A.Obj) (yv yu : R.S.A.X.PObj.Level 1) (hfv : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj fv O) (hfu : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj fu O)
      (hyv : fv (R.S.A.X.PObj.levelVal 1 x) = R.S.A.X.PObj.levelVal 1 yv) (hyu : fu (R.S.A.X.PObj.levelVal 1 x) = R.S.A.X.PObj.levelVal 1 yu),
      (∀ y ∈ O, R.S.A.X.PObj.degIndex y = 1 → ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → ∀ ht' : γ.data.top = 1, R.g (fv y) = buildingClass δ (γ.floorBlock (Nat.zero_le _)) ∧ R.g (fu y) = buildingClass δ (γ.floorBlock ht'.ge)) ∧
      ∃ Lv ∈ (linearization R.F (pullΛ R Λ) yv).support, ∃ Lu ∈ (linearization R.F (pullΛ R Λ) yu).support, FiniteDimensional ℝ (LinearMap.ker Lv) ∧ FiniteDimensional ℝ (LinearMap.ker Lu) ∧
        Module.finrank ℝ (LinearMap.ker Lu) + Module.finrank ℝ (LinearMap.ker Lv) ≤ Module.finrank ℝ ↥(LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x) ∧
        ∀ v ∈ LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x, tangentMapOnCLM hfv hxO hyv v ∈ LinearMap.ker Lv ∧ tangentMapOnCLM hfu hxO hyu v ∈ LinearMap.ker Lu := by
  classical
  obtain ⟨O, hxO, cut, xb, hc, hxb, hfl, hker⟩ := h.exists_ker_equiv hn hR hα hsp ht hx
  obtain ⟨Lb, hLb, e, he⟩ := hker L hL
  let i₀ : Fin (α.data.top + 1) := ⟨0, Nat.succ_pos _⟩
  let i₁ : Fin (α.data.top + 1) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h1 => zero_ne_one (congrArg Fin.val h1)
  have hpi : FiniteDimensional ℝ (∀ i, LinearMap.ker (Lb i)) := e.finiteDimensional
  have hfin : ∀ i, FiniteDimensional ℝ (LinearMap.ker (Lb i)) := fun i => Module.Finite.of_surjective (LinearMap.proj i : (∀ i, LinearMap.ker (Lb i)) →ₗ[ℝ] _) (Function.surjective_eval i)
  refine ⟨O, hxO, cut i₀, cut i₁, xb i₀, xb i₁, hc _, hc _, hxb _, hxb _, fun y hy hd γ hγ ht' => ⟨hfl y hy (hd.trans ht.symm) γ hγ i₀ (Nat.zero_le _), hfl y hy (hd.trans ht.symm) γ hγ i₁ ht'.ge⟩, Lb i₀, hLb _, Lb i₁, hLb _, hfin _, hfin _, ?_, fun v hv => ⟨?_, ?_⟩⟩
  · rw [e.finrank_eq, Module.finrank_pi_fintype, add_comm, ← Finset.sum_pair hne (f := fun i => Module.finrank ℝ (LinearMap.ker (Lb i)))]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · exact he ⟨v, hv⟩ i₀ ▸ (e ⟨v, hv⟩ i₀).2
  · exact he ⟨v, hv⟩ i₁ ▸ (e ⟨v, hv⟩ i₁).2

end Kernels

/-! ## 4. The two sides of the floor of the sphere -/

namespace SpherePerturbation

variable {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

/-- The conditions of a block perturbation. -/
theorem blockPerturbation (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) : BlockPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ where
  base := h.over
  sub := h.sub
  product := h.product
  solution_iff α hα := h.solution_iff α (mem_markedSet.1 (h.sub hα))

variable (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include h h₀ h₁ hn hR

/-- **One perturbation for both floors of a solution with two floors.** It is `Λ` over the buildings with a marked sphere, and over the others `Λ₀` if the sphere lies on the upper floor, `Λ₁` if it lies on the lower floor. -/
theorem exists_glued {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ht : α.data.top = 1) :
    ∃ (𝒱 : Set (BldSpace δ)) (Θ : FormSpace δ → ℚ≥0), PerturbationOver R 𝒱 Θ ∧ IsSolutionFor 𝒱 Θ α ∧ SplitsAtFloors 𝒱 Θ α ∧ (∀ y, R.g y ∈ markedSet δ → EqNear (pullΛ R Θ) (pullΛ R Λ) y) ∧
      ((α.sphereFloor = 1 ∧ ∀ y, R.g y ∉ markedSet δ → EqNear (pullΛ R Θ) (pullΛ R Λ₀) y) ∨ (α.sphereFloor = 0 ∧ ∀ y, R.g y ∉ markedSet δ → EqNear (pullΛ R Θ) (pullΛ R Λ₁) y)) := by
  obtain ⟨hF, -⟩ := isTameFredholm_rep hn hR
  have hM := isClopen_markedSet (δ := δ)
  have hαM := h.sub hα.1
  have e1 : ∀ (Λ' : FormSpace δ → ℚ≥0) (y : R.S.A.Obj), R.g y ∈ markedSet δ → EqNear (pullΛ R (glueΛ (markedSet δ) Λ Λ')) (pullΛ R Λ) y := fun Λ' y hy => ⟨R.over (markedSet δ), R.isOpen_over hM.isOpen, hy, fun w hw => pullΛ_glue_of_mem hw⟩
  have e2 : ∀ (Λ' : FormSpace δ → ℚ≥0) (y : R.S.A.Obj), R.g y ∉ markedSet δ → EqNear (pullΛ R (glueΛ (markedSet δ) Λ Λ')) (pullΛ R Λ') y := fun Λ' y hy => ⟨R.over (markedSet δ)ᶜ, R.isOpen_over hM.compl.isOpen, hy, fun w hw => pullΛ_glue_of_notMem hw⟩
  rcases Nat.lt_or_ge α.sphereFloor 1 with hs | hs
  · have hs0 : α.sphereFloor = 0 := by omega
    exact ⟨_, _, PerturbationOver.glue hF hM h.over h₁.over, (isSolutionFor_glue_of_mem hαM).2 hα, h.blockPerturbation.splitsAtFloors_bot h₀ h₁ hR hF hα hs0, e1 _, Or.inr ⟨hs0, e2 _⟩⟩
  · have hs1 : α.sphereFloor = 1 := le_antisymm (α.sphereFloor_le.trans ht.le) hs
    exact ⟨_, _, PerturbationOver.glue hF hM h.over h₀.over, (isSolutionFor_glue_of_mem hαM).2 hα, h.blockPerturbation.splitsAtFloors_top h₀ h₁ hR hF hα (hs1.trans ht.symm), e1 _, Or.inl ⟨hs1, e2 _⟩⟩

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (hft : R.S.A.B.IsScFredholmSectionTame R.F) {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy} {V : Set R.S.A.Obj} {B : BClass H}
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))
  {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (w : List ι)

include hft hβ in
set_option maxHeartbeats 1000000 in
/-- **`τ ∧ Ω_w(b)` vanishes on the branches of a face with several pieces off the floor of the sphere, in the top degree.** Let `x` be a point of the boundary of a sheet of the solutions, of dimension `k + deg w`, over a building `α` with two floors, and let the floor without the sphere have two or more connected pieces which are not trivial cylinders. Then the form is `0` on the tangent space of the boundary sheet at `x`.
The other floor may have any connected pieces besides the sphere. -/
theorem sphereBlockForm_eq_zero_of_pieces (hV : V ⊆ classPart R 𝒰 B) {x₀ : R.S.A.Obj} {C : R.S.A.X.OrientedTameStructure (k + wordDeg d w + 1) (V.indicator (modelTheta R Λ)) x₀}
    (hC : C.Represents (extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o))) {i : C.ι} {x : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 x ∈ C.boundarySheet i) {α : Building H 3 (δ.δ 0).δ}
    (hα : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1)
    (hp : ∀ j (hj : j ≤ α.data.top), j ≠ α.sphereFloor → 1 < Fintype.card (α.floorBlock hj).floorPieces) (b : Fin (k + wordDeg d w) → R.S.A.X.PObj.tangentFiber x)
    (hb : ∀ j, (b j : R.S.A.X.PObj.TangentSpace) ∈ R.S.A.X.PObj.submanifoldTangent (C.boundarySheet i) (R.S.A.X.PObj.levelVal 1 x)) : sphereBlockForm R hρ Θ β η w x b = 0 := by
  classical
  -- the points of the boundary sheet are solutions with two floors
  have hsol : ∀ z ∈ C.boundarySheet i, R.S.A.X.PObj.degIndex z = 1 ∧ ∀ γ : Building H 3 (δ.δ 0).δ, R.g z = buildingClass δ γ → γ.data.top = 1 ∧ IsSolutionFor 𝒰 Λ γ := fun z hz => by
    have hd : R.S.A.X.PObj.degIndex z = 1 := EP.IsTransversal.degIndex_eq_one R.S.A.baseEP (h.over.isTransversal (hF := hF) (hft := hft) (hsec := hsec) (o := o) hV) hC hz
    obtain ⟨⟨hzV, hpos⟩, -⟩ := mem_support_of_mem_sheet (A := R.S.A.baseEP) hC (C.boundarySheet_subset i hz)
    refine ⟨hd, fun γ hγ => ⟨(degIndex_eq_top hγ).symm.trans hd, hγ ▸ (hV hzV).1, ?_⟩⟩
    rw [← pullΛ_section hR hF.1.1.1 Λ hγ]
    have h1 : (0 : ℚ) < modelTheta R Λ z := hpos
    exact_mod_cast h1
  have hsα := ((hsol _ hy).2 α hα).2
  have hys := (C.isSmoothSubmanifold i).subset_smoothSet (C.boundarySheet_subset i hy)
  obtain ⟨L, hL, -, -, hT⟩ := h.over.exists_branch_boundarySheet (hF := hF) hft hV hys C hC hy
  have hred : ∀ v ∈ R.S.A.X.PObj.submanifoldTangent (C.boundarySheet i) (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.IsReducedVec (R.S.A.X.PObj.levelVal 1 x) v := fun v hv => by
    obtain ⟨v', h6, rfl⟩ := hT.subset hv
    exact mem_redFiber.1 h6.2
  have hbL : ∀ j, b j ∈ LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x := fun j => by
    obtain ⟨v', h6, h7⟩ := hT.subset (hb j)
    rwa [Subtype.ext h7] at h6
  -- the dimension of the tangent space
  obtain ⟨N, hN, hrank, hmem⟩ := exists_submodule_of_isOrientedAt ((C.boundaryOrient i).isOrientedAt_tangent hy)
  have hle : LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x ≤ N := fun v hv => hmem v (hT.superset ⟨v, hv, rfl⟩)
  have hfin : FiniteDimensional ℝ ↥(LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x) := Submodule.finiteDimensional_of_le hle
  have hdim := (Submodule.finrank_mono hle).trans hrank
  -- one perturbation for both floors
  obtain ⟨𝒱, Θ', hP, hPα, hsp, e1, e2⟩ := h.exists_glued h₀ h₁ hn hR hsα ht
  have hαM : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ markedSet δ := hα ▸ h.sub hsα.1
  have hL' : L ∈ (linearization R.F (pullΛ R Θ') x).support := by rwa [h.over.linearization_eq hF (hα ▸ hsα.1) (e1 _ hαM)]
  obtain ⟨O, hxO, fv, fu, yv, yu, hfv, hfu, hyv, hyu, hfl, Lv, hLv, Lu, hLu, fin1, fin2, hsum, hcut⟩ := hP.exists_floor_kernels hn hR hPα hsp ht hα hL'
  have hr := hsum.trans hdim
  obtain ⟨gv, gu⟩ := hfl _ hxO ((hsol _ hy).1) α hα ht
  rw [hyv] at gv
  rw [hyu] at gu
  have hm : α.IsMarked := mem_markedSet.1 (h.sub hsα.1)
  have hfloor := fun {j : ℕ} (hj : j ≤ α.data.top) => h.blockPerturbation.isSolutionFor_floor h₀ h₁ hsα hj
  have hnot : ∀ j (hj : j ≤ α.data.top), j ≠ α.sphereFloor → buildingClass δ (α.floorBlock hj) ∉ markedSet δ := fun j hj h2 h3 => h2 (hm.sphereFloor_eq_of_floorBlock hj (mem_markedSet.1 h3)).symm
  -- the points of the boundary sheet near `x` have the sphere on the same floor
  have hop : ∀ {f : R.S.A.Obj → R.S.A.Obj}, R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj f O → IsOpen (O ∩ f ⁻¹' R.over (hasSphereSet δ)) := fun hf => hf.continuousOn.isOpen_inter_preimage hf.isOpen (R.isOpen_over isClopen_hasSphereSet.2)
  have hjoin : ∀ z ∈ C.boundarySheet i, z ∈ O → ∃ (v u : Building H 3 (δ.δ 0).δ) (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u), R.g z = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧
      (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).HasSphere ∧ R.g (fu z) = buildingClass δ u ∧ R.g (fv z) = buildingClass δ v := fun z hz hzO => by
    obtain ⟨γ, hγ⟩ := exists_g_eq R z
    obtain ⟨hd, h2⟩ := hsol z hz
    obtain ⟨ht', sγ⟩ := h2 γ hγ
    have mγ : γ.HasSphere := (mem_markedSet.1 (h.sub sγ.1)).hasSphere le_rfl (δ.δ 0).pos
    obtain ⟨hv, hu, M, ⟨Φ⟩⟩ := mγ.exists_join ht' ((h.blockPerturbation.solution_iff γ sγ.1).1 sγ).1.stdCyl
    obtain ⟨g0, g1⟩ := hfl z hzO hd γ hγ ht'
    exact ⟨_, _, hv, hu, M, hγ.trans (buildingClass_eq.2 ⟨Φ.symm⟩), (hasSphere_iff_of_iso Φ).2 mγ, g1, g0⟩
  have hNs := C.isSubmanifoldOfDim_boundarySheet i
  rcases e2 with ⟨hs, e2⟩ | ⟨hs, e2⟩
  · -- the sphere is on the upper floor
    have hne : 0 ≠ α.sphereFloor := by omega
    have s0 := (hfloor (Nat.zero_le _)).2.1 (by omega)
    have s1 := (hfloor ht.ge).1 hs.symm
    obtain ⟨v₀, h01, h02, h03, -⟩ := h₀.exists_nullVec hR hF s0 gv ((congrArg (· + 1) (top_floorBlock _)).trans_lt (hp 0 (Nat.zero_le _) hne))
    rw [h₀.over.linearization_eq hF (gv ▸ s0.1) (e2 _ (gv ▸ hnot 0 (Nat.zero_le _) hne))] at hLv
    have hxO' : R.S.A.X.PObj.levelVal 1 x ∈ O ∩ fu ⁻¹' R.over (hasSphereSet δ) := ⟨hxO, show R.g _ ∈ hasSphereSet δ from by rw [hyu, gu]; exact markedSet_subset (h.sub s1.1)⟩
    exact sphereBlockForm_eq_zero_upper hρ Θ β hβ η (hfu.mono (hop hfu) inter_subset_left) (hfv.mono (hop hfu) inter_subset_left) hNs hxO' hy hred hyu hyv (LinearMap.ker Lu) (LinearMap.ker Lv) hr b hb (fun j => (tangentMapOnCLM_mono hfu (hop hfu) inter_subset_left hxO' hyu (b j)).symm ▸ (hcut _ (hbL j)).2) (fun j => (tangentMapOnCLM_mono hfv (hop hfu) inter_subset_left hxO' hyv (b j)).symm ▸ (hcut _ (hbL j)).1)
      (fun z hz => by
        obtain ⟨v, u, hv, hu, M, a1, a2, a3, a4⟩ := hjoin z hz.1 hz.2.1
        exact ⟨v, u, hv, hu, M, a1, a2, a3, a4, mem_hasSphereSet.1 (a3 ▸ (show R.g (fu z) ∈ hasSphereSet δ from hz.2.2))⟩) (h03 Lv hLv) h01 h02
  · -- the sphere is on the lower floor
    have hne : 1 ≠ α.sphereFloor := by omega
    have s1 := (hfloor ht.ge).2.2 (by omega)
    have s0 := (hfloor (Nat.zero_le _)).1 hs.symm
    obtain ⟨v₀, h01, h02, h03, -⟩ := h₁.exists_nullVec hR hF s1 gu ((congrArg (· + 1) (top_floorBlock _)).trans_lt (hp 1 ht.ge hne))
    rw [h₁.over.linearization_eq hF (gu ▸ s1.1) (e2 _ (gu ▸ hnot 1 ht.ge hne))] at hLu
    have hxO' : R.S.A.X.PObj.levelVal 1 x ∈ O ∩ fv ⁻¹' R.over (hasSphereSet δ) := ⟨hxO, show R.g _ ∈ hasSphereSet δ from by rw [hyv, gv]; exact markedSet_subset (h.sub s0.1)⟩
    exact sphereBlockForm_eq_zero_lower hρ Θ β hβ η (hfu.mono (hop hfv) inter_subset_left) (hfv.mono (hop hfv) inter_subset_left) hNs hxO' hy hred hyu hyv (LinearMap.ker Lu) (LinearMap.ker Lv) hr b hb (fun j => (tangentMapOnCLM_mono hfu (hop hfv) inter_subset_left hxO' hyu (b j)).symm ▸ (hcut _ (hbL j)).2) (fun j => (tangentMapOnCLM_mono hfv (hop hfv) inter_subset_left hxO' hyv (b j)).symm ▸ (hcut _ (hbL j)).1)
      (fun z hz => by
        obtain ⟨v, u, hv, hu, M, a1, a2, a3, a4⟩ := hjoin z hz.1 hz.2.1
        exact ⟨v, u, hv, hu, M, a1, a2, a3, a4, mem_hasSphereSet.1 (a4 ▸ (show R.g (fv z) ∈ hasSphereSet δ from hz.2.2))⟩) (h03 Lu hLu) h01 h02

end SpherePerturbation

end SFT
