import SFT.Marked.BranchCentre

/-!
# The weighted branches along a germ whose parts may overlap

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.3.8, 15.1.2.

Let a germ of variations with finitely many parts be given. The parts may have components in common, such as the parts `a ⊔ c`, `β' ⊔ c`, `c` of the union `a ⊔ β' ⊔ c`. So the variations of the parts are not independent of each other, but each part alone has all its variations (`OntoEach`).

* `PartGerm.related_unique_of_ontoEach`: the operators at the parts are determined by the operator at the centre.
* **`PartGerm.exists_unionBranches`**: if the perturbation is along the germ the product of the perturbations at the parts, then each linearized branch `L` at the centre has a branch `κ(L)_b` at each part `b`, and the sum of the weights of the `L` with the parts `K_b` is the product of the weights of the `K_b`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped NNRat
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

universe u

namespace Polyfold.SBLocalization.PartGerm

open Polyfold.SBLocalization.VarGerm

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G)

/-- **Each part has all its variations**: every tangent vector at the part `b` is `Dg_b(0) v` for a variation `v`. The vectors at several parts need not be attained together. -/
def OntoEach : Prop := ∀ b (β : A.X.PObj.tangentFiber (xb b)), ∃ v : 𝔤.V 0, scDeriv 𝔤.U (𝔤.gb b) 0 v = fiberCoord (𝔤.cb b).isChart (𝔤.memb b) β

variable {𝔤}

/-- **The operators at the parts are determined by the operator at `x`.** -/
theorem related_unique_of_ontoEach (honto : 𝔤.OntoEach) {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb Lb' : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}}
    (h : 𝔤.toVarGerm.Related L Lb) (h' : 𝔤.toVarGerm.Related L Lb') : Lb = Lb' := by
  refine funext fun b => LinearMap.ext fun β => ?_
  obtain ⟨v, h1⟩ := honto b β
  obtain ⟨α, hα⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero v
  exact (𝔤.cb b).fiberLin_injective (𝔤.memb b) ((h v α hα b β h1.symm).symm.trans (h' v α hα b β h1.symm))

variable [Fintype B] [Nonempty B] (hF : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0}

open Classical in
include hF in
/-- **The weighted branches at the centre have parts, and the weights are products.** -/
theorem exists_unionBranches (honto : 𝔤.OntoEach) (hprod : 𝔤.toVarGerm.IsProductAlong Λ Λb) (d : LocalLinData A Λ x) (db : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b))) (hpos : 0 < Λ (f (A.X.PObj.levelVal 1 x))) :
    ∃ κ : (A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) → ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)},
      (∀ L ∈ (linearization f Λ x).support, (∀ b, κ L b ∈ (linearization f (Λb b) (xb b)).support) ∧ 𝔤.toVarGerm.Related L (κ L)) ∧
        ∀ K : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, (∑ L ∈ (linearization f Λ x).support, if κ L = K then linearization f Λ x L else 0) = ∏ b, linearization f (Λb b) (xb b) (K b) := by
  have hex : ∀ L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}, ∃ Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, L ∈ (linearization f Λ x).support → (∀ b, Lb b ∈ (linearization f (Λb b) (xb b)).support) ∧ 𝔤.toVarGerm.Related L Lb := fun L => by
    by_cases hL : L ∈ (linearization f Λ x).support
    · by_contra hno
      push Not at hno
      -- else the weight of `L` is a product of zeros
      have h1 := 𝔤.toVarGerm.sum_linearization_eq_prod hF 𝔤.n_f hprod d (fun b => (db b).some) hpos (RingHom.id ℚ≥0) (S := fun L' => if L' = L then 1 else 0) (Sb := fun _ _ => 0) fun L' _ Lb hLb hrel => by
        rw [Finset.prod_const, Finset.card_univ, zero_pow Fintype.card_ne_zero]
        refine if_neg fun e : L' = L => ?_
        subst e
        exact (hno Lb).2 hLb hrel
      have h2 : ((linearization f Λ x).sum fun L' q => RingHom.id ℚ≥0 q * if L' = L then 1 else 0) = linearization f Λ x L := by
        simp only [RingHom.id_apply, mul_ite, mul_one, mul_zero]
        rw [Finsupp.sum_ite_eq']
        exact if_pos hL
      rw [h2] at h1
      refine (Finsupp.mem_support_iff.1 hL) (h1.trans ?_)
      obtain ⟨b₀⟩ := ‹Nonempty B›
      exact Finset.prod_eq_zero (Finset.mem_univ b₀) (Finset.sum_eq_zero fun _ _ => mul_zero _)
    · exact ⟨fun _ => 0, fun h => absurd h hL⟩
  choose κ hκ using hex
  refine ⟨κ, hκ, fun K => ?_⟩
  have h1 := 𝔤.toVarGerm.sum_linearization_eq_prod hF 𝔤.n_f hprod d (fun b => (db b).some) hpos (RingHom.id ℚ≥0) (S := fun L => if κ L = K then 1 else 0) (Sb := fun b L => if L = K b then 1 else 0) fun L hL Lb _ hrel => by
    rw [Fintype.prod_boole, related_unique_of_ontoEach honto hrel (hκ L hL).2]
    exact if_congr funext_iff rfl rfl
  have h2 : ∀ b, ((linearization f (Λb b) (xb b)).sum fun L q => RingHom.id ℚ≥0 q * if L = K b then 1 else 0) = linearization f (Λb b) (xb b) (K b) := fun b => by
    simp only [RingHom.id_apply, mul_ite, mul_one, mul_zero]
    rw [Finsupp.sum_ite_eq']
    exact ite_eq_left_iff.2 fun h => (Finsupp.notMem_support_iff.1 h).symm
  rw [Finset.prod_congr rfl fun b _ => h2 b] at h1
  rw [← h1, Finsupp.sum]
  exact Finset.sum_congr rfl fun L _ => by rw [RingHom.id_apply, mul_ite, mul_one, mul_zero]

end Polyfold.SBLocalization.PartGerm
