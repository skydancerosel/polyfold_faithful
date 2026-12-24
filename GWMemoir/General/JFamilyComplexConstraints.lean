import GWMemoir.General.OrientationTangentSlices
import GWMemoir.General.JFamilyCayley

/-!
# The orientations of the constraints along a path of almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, the paragraph after Remark 1.13
(pp. 9–10), and Appendix 5.11.

Let `J_t`, `0 ≤ t ≤ 1`, be a continuous path of almost complex structures on `Q` whose ends are tamed by `ω`.  The
constraints `H_{u(z)}`, `z ∈ Σ`, of a good uniformizing family are oriented by the isomorphisms
`H_{u(z)} ⊕ T_z S → T_{w(z)}Q`.  These isomorphisms do not depend on `t`, and the orientation of `T_{w(z)}Q` given by `J_t` does
not depend on `t`.  Therefore the constraints have the same orientations for `J_0` and for `J_1`.

## Main results

* **`GoodData.preservesRay_constrJ`**: the orientations of `H_{u(z)}` chosen for `J_0` and for `J_1` agree;
* **`GoodData.preservesRay_partJ`**: the orientations of the space of the finite-dimensional parts `(a, v, (η(z))_{z ∈ Σ})` agree;
* `CayleyPath.continuous_J`: the continuity of `t ↦ J_t(x)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q}

/-- The structures `J_t(x)` of a Cayley path depend continuously on `t`. -/
theorem CayleyPath.continuous_J (P : CayleyPath om) (x : Q) : Continuous fun t => (P.J t).J x := by
  have e : (fun t => (P.J t).J x) = fun t => cayleyJ ((P.J 0).J x) ((P.J 1).J x) (P.χ t) := funext fun t => P.formula t x
  rw [e]
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h := (contDiffAt_cayleyJ (isUnit_add (P.isLin 0 x) (P.isLin 1 x))
    (isUnit_one_sub_cayleyS (P.isLin 0 x) (P.isLin 1 x) (P.nonneg_χ t) (P.χ_le_one t))).continuousAt
  exact ContinuousAt.comp (g := fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) => cayleyJ p.2.1 p.2.2 p.1)
    (f := fun t => (P.χ t, (P.J 0).J x, (P.J 1).J x)) h
    (P.smooth_χ.continuous.continuousAt.prodMk continuousAt_const)

namespace GoodData

variable {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} [IsEmpty α.dom.nodes] (D : GoodData α) {J₀ J₁ : AlmostComplexStructure E Q}
  (hJ₀ : IsTame om J₀) (hJ₁ : IsTame om J₁) (Jt : I → AlmostComplexStructure E Q) (hc : ∀ x, Continuous fun t => (Jt t).J x)
  (e₀ : Jt 0 = J₀) (e₁ : Jt 1 = J₁) {p : D.ParSp 0} (h₀ : p ∈ D.orientedSet hJ₀) (h₁ : p ∈ D.orientedSet hJ₁)

include hc e₀ e₁ h₀ h₁

/-- **The orientations of the constraints for the ends of a path agree.** -/
theorem preservesRay_constrJ (i : Fin D.constr.ns) :
    PreservesRay (D.constrJ_sq hJ₀ i) (D.constrJ_sq hJ₁ i) (LinearEquiv.refl ℝ ↥(D.constr.H i)) := by
  subst e₀ e₁
  obtain ⟨N₀, n₀, r₀⟩ := D.exists_constrIso hJ₀ h₀ i
  obtain ⟨N₁, n₁, r₁⟩ := D.exists_constrIso hJ₁ h₁ i
  obtain rfl : N₀ = N₁ := LinearEquiv.ext fun x => (n₀ x.1 x.2).trans (n₁ x.1 x.2).symm
  set w := expMap D.L α.u (D.secOf p) (D.constr.pt i)
  have r : PreservesRay (prodJ_sq (D.constrJ_sq hJ₀ i) (almostComplex_sq (D.strAt p) (D.constr.pt i)))
      (almostComplex_sq (Jt 1) w) N₀ :=
    preservesRay_of_path _ (J' := fun t => (Jt t).J w) (fun t => almostComplex_sq (Jt t) w) (hc w) (fun _ => N₀)
      (A' := fun _ => LinearMap.toContinuousLinearMap (N₀ : (↥(D.constr.H i) × E2) →ₗ[ℝ] E)) (fun _ _ => rfl)
      continuous_const r₀
  have h := r.trans r₁.symm
  rw [LinearEquiv.self_trans_symm] at h
  exact (preservesRay_prod_iff (A := LinearEquiv.refl ℝ ↥(D.constr.H i)) (B := LinearEquiv.refl ℝ E2)
    (hI := almostComplex_sq (D.strAt p) (D.constr.pt i)) (hI' := almostComplex_sq (D.strAt p) (D.constr.pt i))
    (PreservesRay.of_linear _ _ _ fun _ => rfl)).1 h

/-- **The orientations of the space of the finite-dimensional parts for the ends of a path agree.** -/
theorem preservesRay_partJ : PreservesRay (D.partJ_sq (D.constrJ_sq hJ₀)) (D.partJ_sq (D.constrJ_sq hJ₁))
    (LinearEquiv.refl ℝ ((α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues)) := by
  have := α.dom.finite_nodes.to_subtype
  have := Fintype.ofFinite α.dom.nodes
  have : FiniteDimensional ℝ D.family.𝔡.E := FiniteDimensional.complexToReal _
  have hd : ∀ i, finrank ℝ ↥(D.constr.H i) = finrank ℝ E - 2 := fun i => by
    obtain ⟨N, -, -⟩ := D.exists_constrIso hJ₀ h₀ i
    have h := N.finrank_eq
    rw [finrank_prod, finrank_euclideanSpace_fin] at h
    omega
  have h1 := PreservesRay.pi (A := fun i => LinearEquiv.refl ℝ ↥(D.constr.H i))
    (fun i => D.preservesRay_constrJ hJ₀ hJ₁ Jt hc e₀ e₁ h₀ h₁ i) hd
  have a : (LinearMap.lsmul ℂ (α.dom.nodes → ℂ) Complex.I).restrictScalars ℝ *
      (LinearMap.lsmul ℂ (α.dom.nodes → ℂ) Complex.I).restrictScalars ℝ = -1 := LinearMap.ext fun v => by
    change Complex.I • Complex.I • v = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have h2 : PreservesRay (prodJ_sq D.defJ_sq (piJ_sq (D.constrJ_sq hJ₀))) (prodJ_sq D.defJ_sq (piJ_sq (D.constrJ_sq hJ₁)))
      ((LinearEquiv.refl ℝ D.family.𝔡.E).prodCongr (LinearEquiv.piCongrRight fun i => LinearEquiv.refl ℝ ↥(D.constr.H i))) :=
    (preservesRay_prod_iff h1).2 (PreservesRay.of_linear D.defJ_sq D.defJ_sq _ fun _ => rfl)
  exact (preservesRay_prod_iff (hJ := a) (hJ' := a) (A := LinearEquiv.refl ℝ (α.dom.nodes → ℂ)) h2).2
    (PreservesRay.of_linear a a _ fun _ => rfl)

end GoodData

end GWMemoir.General
