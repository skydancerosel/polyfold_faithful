import SFT.Invariance.RegularValue
import SFT.Invariance.BlockSigns
import Polyfold.Chapter9.TangentMapBoundaryOps
import Polyfold.Chapter15.GrFCategory

/-!
# The derivative of the value of the marked sphere along the morphisms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15; HWZ, *Polyfold and Fredholm Theory*, 7.1 (the tangent map `Tφ` of a morphism) and 9.3 (reduced tangent vectors).

* `imageVec_tangentMor`: the derivative of an invariant map is invariant under `Tφ`;
* `kerCarrier_conjOp`, `boundaryCarrier_tangentMor`: the kernels of the operators, and the reduced tangent vectors in them, are carried by `Tφ`;
* **`MarkedPerturbation.face_all`**: at a regular value the condition at the boundary points holds at every object over the boundary point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology NNRat
open Set Function Filter Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid GWMemoir GWMemoir.General

noncomputable section

namespace SFT

universe u

section Groupoid

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}

/-- **The derivative of an invariant map is invariant under `Tφ`.** -/
theorem imageVec_tangentMor {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : Obj → ULift.{u} V} (hf : X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, V) V Homeomorph.ulift.{u}) f) (hinv : ∀ φ : Mor, f (X.src φ) = f (X.tgt φ)) (φ : Mor) (α : X.PObj.TangentSpace) :
    imageVec Homeomorph.ulift.{u} hf (X.tangentMor φ α) = imageVec Homeomorph.ulift.{u} hf α := by
  by_cases hv : ∃ v : X.PMor.TangentSpace, X.PMor.levelVal 1 (X.PMor.tangentProj v) = φ ∧ tangentMap X.isScSmoothMap_src v = α
  · unfold tangentMor
    rw [dif_pos hv]
    set v := hv.choose
    have h1 : tangentMap X.isScSmoothMap_src v = α := hv.choose_spec.2
    have h2 : tangentMap hf (tangentMap X.isScSmoothMap_tgt v) = tangentMap hf α := by
      have key : ∀ {g g' : Mor → ULift.{u} V} (hg : X.PMor.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, V) V Homeomorph.ulift.{u}) g) (hg' : X.PMor.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, V) V Homeomorph.ulift.{u}) g'), g = g' → tangentMap hg = tangentMap hg' := by
        rintro g _ hg hg' rfl
        rfl
      have h3 := key (hf.comp X.isScSmoothMap_tgt) (hf.comp X.isScSmoothMap_src) (funext fun τ => (hinv τ).symm)
      rw [tangentMap_comp hf X.isScSmoothMap_tgt, tangentMap_comp hf X.isScSmoothMap_src] at h3
      rw [← h1]
      exact congrFun h3 v
    have h4 : ∀ {a b : X.PObj.TangentSpace}, tangentMap hf a = tangentMap hf b → imageVec Homeomorph.ulift.{u} hf a = imageVec Homeomorph.ulift.{u} hf b := fun {a b} hab => by
      have h5 : f (X.PObj.levelVal 1 (X.PObj.tangentProj a)) = f (X.PObj.levelVal 1 (X.PObj.tangentProj b)) := by
        rw [← levelVal_tangentProj_tangentMap hf a, ← levelVal_tangentProj_tangentMap hf b, hab]
      rw [imageVec_eq _ hf (v := a) rfl, imageVec_eq _ hf (v := b) rfl, hab]
    exact h4 h2
  · unfold tangentMor
    rw [dif_neg hv]

/-- **The reduced tangent vectors are carried by `Tφ`.** -/
theorem boundaryCarrier_tangentMor {φ : Mor} (hφ : φ ∈ X.PMor.levelSet 1) {L : Set X.PObj.TangentSpace} (hL : ∀ α ∈ L, X.PObj.levelVal 1 (X.PObj.tangentProj α) = X.src φ) :
    X.PObj.boundaryCarrier (X.tangentMor φ '' L) = X.tangentMor φ '' X.PObj.boundaryCarrier L := by
  refine boundaryCarrier_image fun α hα => ?_
  rw [X.tangentMor_eq_tangentMapOn_hat hφ (hL α hα)]
  refine isReducedTangent_tangentMapOn_iff (X.isScDiffeoOn_hat φ) ?_
  rw [mem_tangentPreimage, hL α hα]
  exact X.src_mem_sheetAt φ

end Groupoid

end SFT

namespace Polyfold.SBLocalization

open Linearization15

universe u

variable {A : SEP.{u}} {x y : A.X.PObj.Level 1}

/-- **The kernel of the transported operator** is the image under `Tφ`. -/
theorem kerCarrier_conjOp (φ : A.Mor) (hφ : φ ∈ A.X.PMor.levelSet 1) (hx : A.X.PObj.levelVal 1 x = A.X.src φ) (hy : A.X.PObj.levelVal 1 y = A.X.tgt φ) (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) :
    kerCarrier (conjOp φ hφ hx hy L) = A.X.tangentMor φ '' kerCarrier L := by
  have hinj : ∀ w, muLin φ hx.symm hy.symm w = 0 → w = 0 := fun w hw => by
    have h1 := muLin_comp (A := A) (A.X.inv φ) φ hx.symm hy.symm ((A.X.src_inv φ).trans hy.symm) ((A.X.tgt_inv φ).trans hx.symm)
    have h2 : ∀ (ψ : A.Mor) (u : A.Obj) (hs : A.X.src ψ = u) (ht : A.X.tgt ψ = u), ψ = A.X.unit u → muLin ψ hs ht = LinearMap.id := by
      rintro _ u hs ht rfl
      exact muLin_unit u
    have h3 := LinearMap.congr_fun h1 w
    rw [h2 _ _ _ _ ((A.X.inv_comp φ).trans (congrArg _ hx.symm)), LinearMap.comp_apply, hw, map_zero] at h3
    exact h3
  ext α
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨((A.X.tangentMorCLE hφ hx hy).symm β).1, ⟨_, hinj _ hβ, rfl⟩, ?_⟩
    have h1 := A.X.tangentMorCLE_apply hφ hx hy ((A.X.tangentMorCLE hφ hx hy).symm β)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    exact h1.symm
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    refine ⟨A.X.tangentMorCLE hφ hx hy β, ?_, A.X.tangentMorCLE_apply hφ hx hy β⟩
    change conjOp φ hφ hx hy L _ = 0
    rw [conjOp_apply, ContinuousLinearEquiv.symm_apply_apply, show L β = 0 from hβ, map_zero]

end Polyfold.SBLocalization

namespace SFT

open Building ChartData Polyfold.GroupoidalCategory Polyfold.SBLocalization StrongPolyfoldBundle SFT.Perturbation TopologicalSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

/-- The derivatives of the functions of the value are invariant under `Tφ`. -/
theorem dMark_tangentMor {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Φ : Q → V} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) (φ : R.S.A.Mor) (α : R.S.A.X.PObj.TangentSpace) : dMark R hΦ (R.S.A.X.tangentMor φ α) = dMark R hΦ α :=
  imageVec_tangentMor (isScSmoothMap_markVal (R := R) hΦ) (markVal_src_eq_tgt R Φ) φ α

/-- The condition `ValueInjOn` is carried by the morphisms. -/
theorem ValueInjOn.image {S : Set R.S.A.X.PObj.TangentSpace} (hS : ValueInjOn R S) (φ : R.S.A.Mor) : ValueInjOn R (R.S.A.X.tangentMor φ '' S) := by
  rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ h
  refine congrArg _ (hS α hα β hβ fun f hf => ?_)
  have h1 := h f hf
  rwa [dMark_tangentMor, dMark_tangentMor] at h1

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

include h hF in
/-- **At a regular value the condition at a boundary point holds at every object over it.** -/
theorem face_all {q₀ : Q} (hq : IsRegularValue R 𝒰 Λ q₀) {β : Building H 3 (δ.δ 0).δ} (hβ : IsBlockFace R 𝒰 Λ q₀ β) {y : R.S.A.X.PObj.Level 1} (hy : R.g (R.S.A.X.PObj.levelVal 1 y) = buildingClass δ β) {L : Op R y} (hL : L ∈ branchOps R Λ y) :
    ValueInjOn R (R.S.A.X.PObj.boundaryCarrier (kerCarrier L)) := by
  classical
  obtain ⟨x, hx, hreg⟩ := hq.face β hβ
  obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 (hx.trans hy.symm))
  have h5 := h.nonempty_localLinData (x := x) (hx ▸ hβ.1.1)
  have h1 := linearization_functor_of_rep hF (fun q => by rw [pullΛ, pullΛ, EpStrongBundle.π_μ]) φ h5 h3.symm h4.symm
  rw [branchOps, h1] at hL
  obtain ⟨L', hL', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hL)
  rw [kerCarrier_conjOp, boundaryCarrier_tangentMor (mem_levelSet_one_of_src h3.symm)]
  · exact (hreg L' hL').image φ
  · rintro _ ⟨α, -, rfl⟩
    exact (congrArg _ α.2).trans h3.symm

end MarkedPerturbation

end SFT
