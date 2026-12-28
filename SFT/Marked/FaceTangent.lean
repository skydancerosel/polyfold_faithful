import SFT.Marked.CutTangent

/-!
# The tangent spaces at a face are the products of the tangent spaces of the parts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 2.5.8, 9.3.8, Theorem 15.1.1.

Let `f` be a Fredholm section, `Λ` a multisection near `x`, and `T(f, Λ)(x) = ∑ σ_L · L` its linearization. The branches of the solution set of `(f, Λ)` have at `x` the tangent spaces `ker L` with the weights `σ_L`, and their boundary on the face of `x` has the tangent spaces `ker L ∩ T^R_xX`.

* `kerTangents f Λ x`, `faceTangents f Λ x`: these two weighted families of subspaces;
* `gluedSpace N τ E`: the vectors `α ∈ N` with `τ_b(α) ∈ E_b` for all `b`;
* **`IsTangentProduct`**: linear maps `τ_b : T_xX → T_{x_b}X` which together are an isomorphism of a subspace `N` of `T^R_xX` with `∏_b T_{x_b}X`, such that the spaces `ker L ∩ T^R_xX` are the products of spaces `ker L_b`, and the weight of a product is the product of the weights. `N` and the `τ_b` are the same for all branches. The dimensions of the `ker L_b` are
  arbitrary;
* **`PartGerm.isTangentProduct`**: this holds for a germ of variations with independent parts along which `Λ` is the product of the `Λ_b`, if the variations are the reduced tangent space, and no variation `≠ 0` is constant on the parts and in the values `n_y` (`constVec = 0`);
* **`PartGerm.isTangentProduct_cut`**: at a point of degeneracy index one, with `ind(f, x) = 1 + ∑_b ind(f, x_b)` and general position, the last two conditions hold; the `τ_b` are the derivatives of the cut maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped NNRat
open Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15 Polyfold.EpGroupoid

noncomputable section

universe u

namespace Polyfold.SBLocalization

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1}

/-! ## 1. Weighted families of subspaces -/

/-- **The weighted tangent spaces** `∑ σ_L · ker L` of the branches at `x`. -/
def kerTangents (f : A.Obj → A.W) (Λ : A.W → ℚ≥0) (x : A.X.PObj.Level 1) : Submodule ℝ (A.X.PObj.tangentFiber x) →₀ ℚ≥0 := (linearization f Λ x).mapDomain fun L => LinearMap.ker L

/-- **The weighted tangent spaces of the face** `∑ σ_L · (ker L ∩ T^R_xX)` at `x`. -/
def faceTangents (f : A.Obj → A.W) (Λ : A.W → ℚ≥0) (x : A.X.PObj.Level 1) : Submodule ℝ (A.X.PObj.tangentFiber x) →₀ ℚ≥0 := (linearization f Λ x).mapDomain fun L => LinearMap.ker L ⊓ A.X.PObj.redFiber x

/-- **The product of the subspaces `E_b`**: the vectors of `N` with parts in the `E_b`. -/
def gluedSpace (N : Submodule ℝ (A.X.PObj.tangentFiber x)) (τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)) (E : ∀ b, Submodule ℝ (A.X.PObj.tangentFiber (xb b))) : Submodule ℝ (A.X.PObj.tangentFiber x) := N ⊓ ⨅ b, (E b).comap (τ b)

theorem mem_gluedSpace {N : Submodule ℝ (A.X.PObj.tangentFiber x)} {τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)} {E : ∀ b, Submodule ℝ (A.X.PObj.tangentFiber (xb b))} {α : A.X.PObj.tangentFiber x} :
    α ∈ gluedSpace N τ E ↔ α ∈ N ∧ ∀ b, τ b α ∈ E b := by
  rw [gluedSpace, Submodule.mem_inf, Submodule.mem_iInf]; rfl

/-- **The weighted tangent spaces at `x` are the products of those at the `x_b`.** -/
structure IsTangentProduct [Fintype B] (f : A.Obj → A.W) (Λ : A.W → ℚ≥0) (x : A.X.PObj.Level 1) (Λb : B → A.W → ℚ≥0) (xb : B → A.X.PObj.Level 1) (N : Submodule ℝ (A.X.PObj.tangentFiber x)) (τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)) : Prop where
  le_red : N ≤ A.X.PObj.redFiber x
  bijective : Bijective fun (α : N) b => τ b α.1
  /-- Every branch at `x` is on the face the product of branches at the `x_b`. -/
  branch : ∀ L ∈ (linearization f Λ x).support, ∃ Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, (∀ b, Lb b ∈ (linearization f (Λb b) (xb b)).support) ∧ LinearMap.ker L ⊓ A.X.PObj.redFiber x = gluedSpace N τ fun b => LinearMap.ker (Lb b)
  /-- The weights multiply. -/
  weight : ∀ E : ∀ b, Submodule ℝ (A.X.PObj.tangentFiber (xb b)), faceTangents f Λ x (gluedSpace N τ E) = ∏ b, kerTangents f (Λb b) (xb b) (E b)

section Glue

variable {N : Submodule ℝ (A.X.PObj.tangentFiber x)} {τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)}

/-- The product determines its factors. -/
theorem gluedSpace_injective (h : Bijective fun (α : N) b => τ b α.1) : Injective (gluedSpace N τ) := by
  classical
  have key : ∀ E E' : ∀ b, Submodule ℝ (A.X.PObj.tangentFiber (xb b)), gluedSpace N τ E = gluedSpace N τ E' → ∀ b, E b ≤ E' b := fun E E' he b β hβ => by
    obtain ⟨α, hα⟩ := h.2 (Pi.single b β)
    have hα' : ∀ c, τ c α.1 = Pi.single (M := fun c => A.X.PObj.tangentFiber (xb c)) b β c := congrFun hα
    have h1 : α.1 ∈ gluedSpace N τ E := mem_gluedSpace.2 ⟨α.2, fun c => by
      rw [hα' c]
      rcases eq_or_ne c b with rfl | hc
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hc]; exact zero_mem _⟩
    rw [he] at h1
    have h2 := (mem_gluedSpace.1 h1).2 b
    rwa [hα' b, Pi.single_eq_same] at h2
  exact fun E E' he => funext fun b => le_antisymm (key E E' he b) (key E' E he.symm b)

/-- **The product is isomorphic to the product of the factors** through the maps `τ_b`. -/
theorem exists_gluedSpace_equiv (h : Bijective fun (α : N) b => τ b α.1) (E : ∀ b, Submodule ℝ (A.X.PObj.tangentFiber (xb b))) : ∃ e : gluedSpace N τ E ≃ₗ[ℝ] ∀ b, E b, ∀ α b, (e α b).1 = τ b α.1 := by
  let e : gluedSpace N τ E →ₗ[ℝ] ∀ b, E b := LinearMap.pi fun b => ((τ b).comp (gluedSpace N τ E).subtype).codRestrict (E b) fun α => (mem_gluedSpace.1 α.2).2 b
  refine ⟨LinearEquiv.ofBijective e ⟨fun α β hαβ => ?_, fun β => ?_⟩, fun α b => rfl⟩
  · have h1 := @h.1 ⟨α.1, (mem_gluedSpace.1 α.2).1⟩ ⟨β.1, (mem_gluedSpace.1 β.2).1⟩ (funext fun b => congrArg Subtype.val (congrFun hαβ b))
    exact Subtype.ext (congrArg (fun q : N => q.1) h1)
  · obtain ⟨α, hα⟩ := h.2 fun b => (β b).1
    have hα' : ∀ b, τ b α.1 = (β b).1 := congrFun hα
    exact ⟨⟨α.1, mem_gluedSpace.2 ⟨α.2, fun b => by rw [hα' b]; exact (β b).2⟩⟩, funext fun b => Subtype.ext (congrFun hα b)⟩

end Glue

/-- **The dimension of a branch of the face** is the sum of the dimensions of the branches at the parts. -/
theorem IsTangentProduct.exists_equiv [Fintype B] {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} {N : Submodule ℝ (A.X.PObj.tangentFiber x)} {τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)} (h : IsTangentProduct f Λ x Λb xb N τ)
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f Λ x).support) :
    ∃ Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, (∀ b, Lb b ∈ (linearization f (Λb b) (xb b)).support) ∧ ∃ e : ↥(LinearMap.ker L ⊓ A.X.PObj.redFiber x) ≃ₗ[ℝ] ∀ b, LinearMap.ker (Lb b), ∀ α b, (e α b).1 = τ b α.1 := by
  obtain ⟨Lb, h1, h2⟩ := h.branch L hL
  refine ⟨Lb, h1, ?_⟩
  rw [h2]
  exact exists_gluedSpace_equiv h.bijective _

/-! ## 2. Germs of variations -/

namespace PartGerm

variable {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G)

/-- **The tangent vectors of the variations which do not change the values `n_y`** to first order. For buildings these are the variations which stay holomorphic on the trivial cylinders. The space does not depend on `Λ`. -/
def valSpace : Submodule ℝ (A.X.PObj.tangentFiber x) where
  carrier := {α | ∃ v, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v ∧ ∀ y, 𝔤.dY f y v = 0}
  add_mem' := by
    rintro α β ⟨v, h1, h2⟩ ⟨w, h3, h4⟩
    exact ⟨v + w, by rw [map_add, map_add, h1, h3], fun y => by rw [map_add, h2, h4, add_zero]⟩
  zero_mem' := ⟨0, by rw [map_zero, map_zero], fun y => map_zero _⟩
  smul_mem' := by
    rintro r α ⟨v, h1, h2⟩
    exact ⟨r • v, by rw [map_smul, map_smul, h1], fun y => by rw [map_smul, h2, smul_zero]⟩

variable {τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)}
  (hτ : ∀ (α : A.X.PObj.tangentFiber x) v, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v → ∀ b, fiberCoord (𝔤.cb b).isChart (𝔤.memb b) (τ b α) = scDeriv 𝔤.U (𝔤.gb b) 0 v)
  (hred : ∀ α : A.X.PObj.tangentFiber x, α ∈ A.X.PObj.redFiber x ↔ ∃ v, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v)

include hτ hred in
/-- **The kernel of a branch on the face is the product of the kernels of the branches at the parts.** -/
theorem ker_inf_redFiber {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}} (hrel : 𝔤.toVarGerm.Related L Lb)
    (hY : ∀ v (α : A.X.PObj.tangentFiber x), fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v → ∀ y, 𝔤.nY y 0 (𝔤.c.fiberLin 𝔤.mem (L α)) = 𝔤.dY f y v) :
    LinearMap.ker L ⊓ A.X.PObj.redFiber x = gluedSpace 𝔤.valSpace τ fun b => LinearMap.ker (Lb b) := by
  ext α
  rw [Submodule.mem_inf, LinearMap.mem_ker, mem_gluedSpace]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨v, hv⟩ := (hred α).1 h2
    refine ⟨⟨v, hv, fun y => ?_⟩, fun b => LinearMap.mem_ker.2 ((𝔤.cb b).fiberLin_injective (𝔤.memb b) ?_)⟩
    · rw [← hY v α hv y, h1, map_zero, map_zero]
    · rw [← hrel v α hv b (τ b α) (hτ α v hv b), h1, map_zero, map_zero, map_zero]
  · rintro ⟨⟨v, hv, h1⟩, h2⟩
    refine ⟨𝔤.inj _ (fun b => ?_) fun y => ?_, (hred α).2 ⟨v, hv⟩⟩
    · rw [hrel v α hv b (τ b α) (hτ α v hv b), LinearMap.mem_ker.1 (h2 b), map_zero]
    · rw [hY v α hv y, h1 y]

variable (hconst : ∀ v, (∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 v = 0) → (∀ y, 𝔤.dY f y v = 0) → scDeriv 𝔤.U 𝔤.g 0 v = 0) (honto : 𝔤.Onto)

include hτ hconst honto in
/-- **The maps `τ_b` are together an isomorphism** of `valSpace` with the product of the tangent spaces at the parts. -/
theorem bijective_valSpace : Bijective fun (α : 𝔤.valSpace) b => τ b α.1 := by
  constructor
  · intro α β h
    obtain ⟨v, hv, h1⟩ := 𝔤.valSpace.sub_mem α.2 β.2
    have h2 : α.1 - β.1 = 0 := fiberCoord_injective 𝔤.mem (by
      rw [map_zero, hv]
      refine hconst v (fun b => ?_) h1
      rw [← hτ _ v hv b, map_sub, sub_eq_zero.2 (congrFun h b), map_zero])
    exact Subtype.ext (sub_eq_zero.1 h2)
  · intro β
    obtain ⟨v, h1, h2⟩ := honto β 0
    obtain ⟨α, hα⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero v
    refine ⟨⟨α, v, hα, fun y => by rw [h2 y, map_zero, map_zero]⟩, funext fun b => fiberCoord_injective (𝔤.memb b) ?_⟩
    exact (hτ α v hα b).trans (h1 b)

variable [Fintype B] (hF : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ Λb) (d : LocalLinData A Λ x) (hΛb : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b)))

include hF hsupp hΛb d in
/-- Every branch at `x` restricts to branches at the parts. -/
theorem exists_related_branches {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f Λ x).support) :
    ∃ Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, (∀ b, Lb b ∈ (linearization f (Λb b) (xb b)).support) ∧ 𝔤.toVarGerm.Related L Lb := by
  obtain ⟨Lb, hLb, h1⟩ := 𝔤.exists_operators hF hsupp d hΛb hL
  refine ⟨Lb, hLb, fun v α hα b β hβ => ?_⟩
  obtain ⟨α', hα', h2, -⟩ := h1 v
  obtain ⟨β', hβ', h3⟩ := h2 b
  obtain rfl : α = α' := fiberCoord_injective 𝔤.mem (hα.trans hα'.symm)
  obtain rfl : β = β' := fiberCoord_injective (𝔤.memb b) (hβ.trans hβ'.symm)
  exact h3

include hτ hred hconst honto hF hsupp hΛb d in
/-- **The weighted tangent spaces of the face are the products of those at the parts.** -/
theorem isTangentProduct (hprod : 𝔤.toVarGerm.IsProductAlong Λ Λb) (hpos : 0 < Λ (f (A.X.PObj.levelVal 1 x))) : IsTangentProduct f Λ x Λb xb 𝔤.valSpace τ := by
  classical
  have hb := 𝔤.bijective_valSpace hτ hconst honto
  have hker : ∀ L ∈ (linearization f Λ x).support, ∀ Lb, 𝔤.toVarGerm.Related L Lb → LinearMap.ker L ⊓ A.X.PObj.redFiber x = gluedSpace 𝔤.valSpace τ fun b => LinearMap.ker (Lb b) := fun L hL Lb hrel =>
    𝔤.ker_inf_redFiber hτ hred hrel (𝔤.value_of_mem_support hF hsupp d hΛb hL)
  refine ⟨fun α ⟨v, hv, _⟩ => (hred α).2 ⟨v, hv⟩, hb, fun L hL => ?_, fun E => ?_⟩
  · obtain ⟨Lb, h1, h2⟩ := 𝔤.exists_related_branches hF hsupp d hΛb hL
    exact ⟨Lb, h1, hker L hL Lb h2⟩
  · have h1 := 𝔤.toVarGerm.sum_linearization_eq_prod hF 𝔤.n_f hprod d (fun b => (hΛb b).some) hpos (RingHom.id ℚ≥0) (S := fun L => if LinearMap.ker L ⊓ A.X.PObj.redFiber x = gluedSpace 𝔤.valSpace τ E then 1 else 0)
      (Sb := fun b Lb => if LinearMap.ker Lb = E b then 1 else 0) fun L hL Lb _ hrel => by
        rw [Fintype.prod_boole, hker L hL Lb hrel]
        exact if_congr (((gluedSpace_injective hb).eq_iff).trans funext_iff) rfl rfl
    have h2 : faceTangents f Λ x (gluedSpace 𝔤.valSpace τ E) = (linearization f Λ x).sum fun L q => RingHom.id ℚ≥0 q * if LinearMap.ker L ⊓ A.X.PObj.redFiber x = gluedSpace 𝔤.valSpace τ E then 1 else 0 := by
      rw [faceTangents, Finsupp.mapDomain, Finsupp.sum_apply]
      exact Finsupp.sum_congr fun L _ => by rw [Finsupp.single_apply, RingHom.id_apply, mul_ite, mul_one, mul_zero]
    have h3 : ∀ b, kerTangents f (Λb b) (xb b) (E b) = (linearization f (Λb b) (xb b)).sum fun L q => RingHom.id ℚ≥0 q * if LinearMap.ker L = E b then 1 else 0 := fun b => by
      rw [kerTangents, Finsupp.mapDomain, Finsupp.sum_apply]
      exact Finsupp.sum_congr fun L _ => by rw [Finsupp.single_apply, RingHom.id_apply, mul_ite, mul_one, mul_zero]
    rw [h2, h1]
    exact Finset.prod_congr rfl fun b _ => (h3 b).symm

variable (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)

include hF hsupp hΛb d honto hx hxb in
/-- **The weighted tangent spaces at a face, through the cut maps.** Let `d(x) = 1`, let `(f, Λ_b)` be in general position at the `x_b` with `ind(f, x_b) = i_b ≥ 0`, let `ind(f, x) = 1 + ∑ i_b`, let `Λ` be along the germ the product of the `Λ_b`, and let `S` give a cut map. Then the weighted tangent spaces of the face at `x` are the products of those at the `x_b`, through the derivatives of the cut
maps. -/
theorem isTangentProduct_cut (hP : A.X.PObj.IsTame) (hsec : A.B.HasScPlusSectionsThrough) (hd : A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1) (hK : Nonempty (KernelBranching A f Λ (A.X.PObj.levelVal 1 x))) (hKb : ∀ b, Nonempty (KernelBranching A f (Λb b) (A.X.PObj.levelVal 1 (xb b))))
    (hgp : ∀ b, IsReducedOntoAtPt f (Λb b) (xb b)) {i : B → ℕ} (hi : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) ((1 + ∑ b, i b : ℕ) : ℤ)) (hib : ∀ b, A.B.IsIndexAt f (A.X.PObj.levelVal 1 (xb b)) (i b : ℤ)) (h0 : ∀ v, scDeriv 𝔤.U 𝔤.g 0 v = 0 → ∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 v = 0)
    (hprod : 𝔤.toVarGerm.IsProductAlong Λ Λb) (hpos : 0 < Λ (f (A.X.PObj.levelVal 1 x))) {S : ScOperator 𝔤.c.φ.model.E 𝔤.V} (hS : 𝔤.toVarGerm.IsCut S) (hface : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), A.X.PObj.degIndex (𝔤.pt u) = A.X.PObj.degIndex (A.X.PObj.levelVal 1 x)) :
    IsTangentProduct f Λ x Λb xb 𝔤.valSpace fun b => (tangentMapOnCLM (hS.isScSmoothOn_cut b) (𝔤.mem_cutDom S) (VarGerm.cut_center b) : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)) := by
  obtain ⟨ρ, hρ, -, h1, h2, -⟩ := 𝔤.exists_splitting_of_index hx hxb hP hF hsec hd hsupp honto d hΛb hK hKb hgp (support_nonempty hF d hpos) hi hib fun v hv b => Subtype.ext (h0 v (congrArg Subtype.val hv) b)
  refine 𝔤.isTangentProduct (fun α v hα b => hS.fiberCoord_tangentMap_cut hface b (fun w hw => h0 w hw b) hα) (fun α => ?_) (fun v hv hvY => ?_) honto hF hsupp d hΛb hprod hpos
  · let t : ↥(𝔤.point hx).T := ⟨chartVec 𝔤.c.isChart α.1, chartVec_mem_T (𝔤.point hx) (congrArg _ α.2)⟩
    rw [mem_redFiber, ← (h1 α t rfl).1, hρ]
    exact exists_congr fun v => ⟨fun h => (congrArg Subtype.val h).symm, fun h => Subtype.ext h.symm⟩
  · have h3 : 𝔤.dg hx v ∈ (𝔤.blockData hx hxb honto ρ hρ fun v hv b => Subtype.ext (h0 v (congrArg Subtype.val hv) b)).constVec := ⟨v, ⟨funext fun b => Subtype.ext (hv b), funext fun y => hvY y⟩, rfl⟩
    rw [h2] at h3
    exact congrArg Subtype.val ((Submodule.mem_bot ℝ).1 h3)

end PartGerm

end Polyfold.SBLocalization
