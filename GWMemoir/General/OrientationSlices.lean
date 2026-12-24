import GWMemoir.General.OrientationSection

/-!
# Orientations and the change of the stabilization

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Appendix 5.11: Proposition 5.64, Lemma 5.65, Theorem 5.63 and Proposition 5.68.

Two good uniformizing families at one stable map `(S, j, M, ∅, u)` differ by the choice of the stabilization
`Ξ`, of the constraints `H_z ⊆ T_{u(z)}Q`, `z ∈ Ξ`, and of the deformation of the surface.  The tangent map of the
transition is the identity on the sections which vanish on `Ξ ∪ Ξ'`.  On the finite-dimensional quotient both
slices parametrize the pairs of a deformation of `(S, j, M ∪ Ξ ∪ Ξ')` and of values at `Ξ ∪ Ξ'`, modulo the
vector fields on `S`.  This file contains the resulting comparison of orientations.

* `PreservesRay hJ hJ' A`: the isomorphism `A` of finite-dimensional complex vector spaces preserves the
  orientations; complex linear maps, compositions, inverses, products (`preservesRay_prod_iff`,
  `PreservesRay.pi`), shears, and **`PreservesRay.of_linear_mod`**: maps which are complex linear up to a
  complex subspace;
* `sliceEquiv`: the slice together with the vector fields; **`preservesRay_sliceEquiv`**;
* **`PreservesRay.of_slices`**, **`preservesRay_slice_change`**: the change of the stabilization preserves the
  orientations;
* **`exists_constraint_structure`**: a constraint `H ≠ 0` has a complex structure for which
  `H × T_zS → T_{u(z)}Q`, `(h, x) ↦ h + Tu(z) x`, preserves the orientations;
* **`PreservesComplexOrientation.of_read`**: the condition on the tangent maps of the morphisms follows from the
  one on the finite-dimensional quotients.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Set Function
open Polyfold Polyfold.ChartPoint

noncomputable section

namespace GWMemoir.General

/-! ## 1. Isomorphisms which preserve the complex orientations -/

section Positive

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [AddCommGroup V''] [Module ℝ V''] [FiniteDimensional ℝ V'']
  {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  {U' : Type*} [AddCommGroup U'] [Module ℝ U'] [FiniteDimensional ℝ U']

/-- **`A : V → V'` preserves the orientations** defined by the complex structures `J` and `J'`. -/
def PreservesRay {J : Module.End ℝ V} {J' : Module.End ℝ V'} (hJ : J * J = -1) (hJ' : J' * J' = -1)
    (A : V ≃ₗ[ℝ] V') : Prop :=
  Module.Ray.map (maxPowEquiv A) (p1orcRay J hJ) = p1orcRay J' hJ'

variable {J : Module.End ℝ V} {J' : Module.End ℝ V'} {J'' : Module.End ℝ V''}
  {I : Module.End ℝ U} {I' : Module.End ℝ U'}
  (hJ : J * J = -1) (hJ' : J' * J' = -1) (hJ'' : J'' * J'' = -1) (hI : I * I = -1) (hI' : I' * I' = -1)

/-- A complex linear isomorphism preserves the orientations. -/
theorem PreservesRay.of_linear (A : V ≃ₗ[ℝ] V') (h : ∀ v, A (J v) = J' (A v)) :
    PreservesRay hJ hJ' A := p1orcRay_map hJ hJ' A h

private lemma ray_map_trans (A : V ≃ₗ[ℝ] V') (A' : V' ≃ₗ[ℝ] V'') (r : Module.Ray ℝ (maxPow V)) :
    Module.Ray.map (maxPowEquiv (A.trans A')) r =
      Module.Ray.map (maxPowEquiv A') (Module.Ray.map (maxPowEquiv A) r) := by
  induction r using Module.Ray.ind with
  | h v hv =>
    rw [Module.Ray.map_apply, Module.Ray.map_apply, Module.Ray.map_apply]
    congr 1
    let u := finBasis ℝ V
    have hw : wedge u rfl ≠ 0 := (wedge_ne_zero_iff rfl).2 u.linearIndependent
    obtain ⟨t, rfl⟩ := Polyfold.exists_smul_eq_of_finrank_eq_one finrank_maxPow hw v
    simp only [map_smul, maxPowEquiv_wedge]
    rfl

variable {hJ hJ' hJ'' hI hI'}

theorem PreservesRay.trans {A : V ≃ₗ[ℝ] V'} {A' : V' ≃ₗ[ℝ] V''} (h : PreservesRay hJ hJ' A)
    (h' : PreservesRay hJ' hJ'' A') : PreservesRay hJ hJ'' (A.trans A') := by
  unfold PreservesRay at *
  rw [ray_map_trans, h, h']

/-- **The determinant criterion**: compare `A` with a complex linear isomorphism `g`. -/
theorem preservesRay_iff_det {A g : V ≃ₗ[ℝ] V'} (hg : ∀ v, g (J v) = J' (g v)) :
    PreservesRay hJ hJ' A ↔ 0 < LinearMap.det ((A.trans g.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) := by
  have hg' : ∀ v, g.symm (J' v) = J (g.symm v) := fun v => by
    rw [LinearEquiv.symm_apply_eq, hg, LinearEquiv.apply_symm_apply]
  have h1 := PreservesRay.of_linear hJ hJ' g hg
  have h2 := PreservesRay.of_linear hJ' hJ g.symm hg'
  constructor
  · exact fun h => det_pos_of_ray_map (h.trans h2)
  · intro h
    have h3 : PreservesRay hJ hJ (A.trans g.symm) := ray_map_of_det_pos h _
    have h4 := h3.trans h1
    rwa [LinearEquiv.trans_assoc, LinearEquiv.symm_trans_self, LinearEquiv.trans_refl] at h4

theorem PreservesRay.symm {A : V ≃ₗ[ℝ] V'} (h : PreservesRay hJ hJ' A) :
    PreservesRay hJ' hJ A.symm := by
  have h1 : PreservesRay hJ hJ (A.trans A.symm) := by
    rw [LinearEquiv.self_trans_symm]
    exact PreservesRay.of_linear hJ hJ _ fun _ => rfl
  unfold PreservesRay at *
  rwa [ray_map_trans, h] at h1

/-- The complex structure `J × I` of a product. -/
def prodJ (J : Module.End ℝ V) (I : Module.End ℝ U) : Module.End ℝ (V × U) := LinearMap.prodMap J I

@[simp] lemma prodJ_apply (J : Module.End ℝ V) (I : Module.End ℝ U) (v : V × U) :
    prodJ J I v = (J v.1, I v.2) := rfl

lemma prodJ_sq (hJ : J * J = -1) (hI : I * I = -1) : prodJ J I * prodJ J I = -1 := by
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, prodJ_apply, prodJ_apply, p1orc_J_J hJ, p1orc_J_J hI]; rfl

/-- **Products**: if `B` preserves the orientations, then `A × B` does if and only if `A` does. -/
theorem preservesRay_prod_iff {A : V ≃ₗ[ℝ] V'} {B : U ≃ₗ[ℝ] U'} (hB : PreservesRay hI hI' B) :
    PreservesRay (prodJ_sq hJ hI) (prodJ_sq hJ' hI') (A.prodCongr B) ↔ PreservesRay hJ hJ' A := by
  obtain ⟨g, hg⟩ := exists_complexEquiv hJ hJ' A.finrank_eq
  obtain ⟨k, hk⟩ := exists_complexEquiv hI hI' B.finrank_eq
  have hgk : ∀ v, (g.prodCongr k) (prodJ J I v) = prodJ J' I' ((g.prodCongr k) v) :=
    fun v => Prod.ext (hg v.1) (hk v.2)
  rw [preservesRay_iff_det hg, preservesRay_iff_det hgk]
  have e : (((A.prodCongr B).trans (g.prodCongr k).symm : (V × U) ≃ₗ[ℝ] V × U) : V × U →ₗ[ℝ] V × U) =
      LinearMap.prodMap ((A.trans g.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V)
        ((B.trans k.symm : U ≃ₗ[ℝ] U) : U →ₗ[ℝ] U) := rfl
  rw [e, LinearMap.det_prodMap]
  exact mul_pos_iff_of_pos_right ((preservesRay_iff_det hk).1 hB)

/-- The shear `(v, u) ↦ (v, u + l v)`. -/
def shearRight (l : V →ₗ[ℝ] U) : (V × U) ≃ₗ[ℝ] V × U where
  toFun v := (v.1, v.2 + l v.1)
  map_add' v w := by ext <;> simp; abel
  map_smul' t v := by ext <;> simp
  invFun v := (v.1, v.2 - l v.1)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

/-- The shear `(v, u) ↦ (v + l u, u)`. -/
def shearLeft (l : U →ₗ[ℝ] V) : (V × U) ≃ₗ[ℝ] V × U where
  toFun v := (v.1 + l v.2, v.2)
  map_add' v w := by ext <;> simp; abel
  map_smul' t v := by ext <;> simp
  invFun v := (v.1 - l v.2, v.2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

/-- The square of an automorphism preserves the orientations. -/
private lemma preservesRay_of_sq {A S : V ≃ₗ[ℝ] V} (h : A = S.trans S) : PreservesRay hJ hJ A := by
  refine ray_map_of_det_pos ?_ _
  have e : (A : V →ₗ[ℝ] V) = (S : V →ₗ[ℝ] V) * (S : V →ₗ[ℝ] V) := by rw [h]; rfl
  rw [e, map_mul]
  exact mul_self_pos.2 (by rw [← LinearEquiv.coe_det]; exact Units.ne_zero _)

theorem preservesRay_shearRight (l : V →ₗ[ℝ] U) :
    PreservesRay (prodJ_sq hJ hI) (prodJ_sq hJ hI) (shearRight l) := by
  refine preservesRay_of_sq (S := shearRight ((1 / 2 : ℝ) • l)) (LinearEquiv.ext fun v => ?_)
  refine Prod.ext rfl ?_
  change v.2 + l v.1 = v.2 + (1 / 2 : ℝ) • l v.1 + (1 / 2 : ℝ) • l v.1
  module

theorem preservesRay_shearLeft (l : U →ₗ[ℝ] V) :
    PreservesRay (prodJ_sq hJ hI) (prodJ_sq hJ hI) (shearLeft l) := by
  refine preservesRay_of_sq (S := shearLeft ((1 / 2 : ℝ) • l)) (LinearEquiv.ext fun v => ?_)
  refine Prod.ext ?_ rfl
  change v.1 + l v.2 = v.1 + (1 / 2 : ℝ) • l v.2 + (1 / 2 : ℝ) • l v.2
  module

/-- **Isomorphisms which are complex linear up to a subspace**: let `P : E × R → V'` be an isomorphism which is
complex linear on `R` and induces a complex linear map `E → V' / P(R)`.  Then `P` preserves the
orientations. -/
theorem PreservesRay.of_linear_mod {P : (V × U) ≃ₗ[ℝ] V'} (h1 : ∀ y, P (0, I y) = J' (P (0, y)))
    (h2 : ∀ v, ∃ y, P (J v, 0) = J' (P (v, 0)) + P (0, y)) :
    PreservesRay (prodJ_sq hJ hI) hJ' P := by
  let J₁ : Module.End ℝ (V × U) := (P.symm : V' →ₗ[ℝ] V × U) ∘ₗ J' ∘ₗ (P : V × U →ₗ[ℝ] V')
  have e1 : ∀ w, J₁ w = P.symm (J' (P w)) := fun _ => rfl
  have hJ₁ : J₁ * J₁ = -1 := LinearMap.ext fun w => by
    rw [Module.End.mul_apply, e1, e1, LinearEquiv.apply_symm_apply, p1orc_J_J hJ', map_neg,
      LinearEquiv.symm_apply_apply]; rfl
  let N : Submodule ℝ (V × U) := LinearMap.range (LinearMap.inr ℝ V U)
  have a1 : ∀ w ∈ N, prodJ J I w = J₁ w := by
    rintro _ ⟨y, rfl⟩
    rw [e1, LinearEquiv.eq_symm_apply]
    change P (J 0, I y) = J' (P (0, y))
    rw [map_zero, h1]
  have a2 : ∀ w ∈ N, prodJ J I w ∈ N := by
    rintro _ ⟨y, rfl⟩
    exact ⟨I y, Prod.ext (map_zero J).symm rfl⟩
  have a3 : ∀ w ∈ N, J₁ w ∈ N := fun w hw => a1 w hw ▸ a2 w hw
  have a4 : quotJ (prodJ J I) N a2 = quotJ J₁ N a3 := by
    refine LinearMap.ext fun y => ?_
    induction y using Submodule.Quotient.induction_on with
    | H w =>
      rw [quotJ_mk, quotJ_mk, Submodule.Quotient.eq]
      obtain ⟨v, u⟩ := w
      obtain ⟨y, hy⟩ := h2 v
      have e2 : prodJ J I (v, u) - J₁ (v, u) = (prodJ J I (v, 0) - J₁ (v, 0)) +
          (prodJ J I (0, u) - J₁ (0, u)) := by
        have : ((v, u) : V × U) = (v, 0) + (0, u) := by simp
        rw [this, map_add, map_add]; abel
      have e3 : prodJ J I (v, 0) - J₁ (v, 0) = (0, y) := by
        apply P.injective
        rw [map_sub, e1, LinearEquiv.apply_symm_apply, prodJ_apply, map_zero, hy, add_sub_cancel_left]
      rw [e2, a1 (0, u) ⟨u, rfl⟩, sub_self, add_zero, e3]
      exact ⟨y, rfl⟩
  have a5 : p1orcRay (prodJ J I) (prodJ_sq hJ hI) = p1orcRay J₁ hJ₁ := by
    refine p1orcRay_eq_of_quotient _ _ a2 a3 a1 ?_
    congr 1
  have a6 : PreservesRay hJ₁ hJ' P := PreservesRay.of_linear _ _ _ fun w => by
    rw [e1, LinearEquiv.apply_symm_apply]
  unfold PreservesRay
  rw [a5]
  exact a6

end Positive

section Pi

variable {ι : Type*} [Fintype ι] {V V' : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
  [∀ i, FiniteDimensional ℝ (V i)] [∀ i, AddCommGroup (V' i)] [∀ i, Module ℝ (V' i)]
  [∀ i, FiniteDimensional ℝ (V' i)]

/-- The complex structure of a finite product. -/
def piJ (J : ∀ i, Module.End ℝ (V i)) : Module.End ℝ (∀ i, V i) :=
  LinearMap.pi fun i => J i ∘ₗ LinearMap.proj i

lemma piJ_apply (J : ∀ i, Module.End ℝ (V i)) (v : ∀ i, V i) (i : ι) : piJ J v i = J i (v i) := rfl

lemma piJ_sq {J : ∀ i, Module.End ℝ (V i)} (hJ : ∀ i, J i * J i = -1) : piJ J * piJ J = -1 :=
  LinearMap.ext fun v => funext fun i => p1orc_J_J (hJ i) (v i)

/-- **Finite products of orientation preserving isomorphisms** of spaces of one dimension preserve the
orientations. -/
theorem PreservesRay.pi {J : ∀ i, Module.End ℝ (V i)} {J' : ∀ i, Module.End ℝ (V' i)}
    {hJ : ∀ i, J i * J i = -1} {hJ' : ∀ i, J' i * J' i = -1} {A : ∀ i, V i ≃ₗ[ℝ] V' i}
    (hA : ∀ i, PreservesRay (hJ i) (hJ' i) (A i)) {d : ℕ} (hd : ∀ i, finrank ℝ (V i) = d) :
    PreservesRay (piJ_sq hJ) (piJ_sq hJ') (LinearEquiv.piCongrRight A) := by
  rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i₀⟩⟩
  · exact PreservesRay.of_linear _ _ _ fun v => funext fun i => (h0.false i).elim
  have a1 : ∀ i, ∃ g : V i ≃ₗ[ℝ] V i₀, ∀ v, g (J i v) = J i₀ (g v) := fun i =>
    exists_complexEquiv (hJ i) (hJ i₀) ((hd i).trans (hd i₀).symm)
  have a2 : ∀ i, ∃ g : V' i ≃ₗ[ℝ] V i₀, ∀ v, g (J' i v) = J i₀ (g v) := fun i =>
    exists_complexEquiv (hJ' i) (hJ i₀) (((A i).finrank_eq.symm.trans (hd i)).trans (hd i₀).symm)
  choose k hk using a1
  choose k' hk' using a2
  let C : ∀ i, V i₀ ≃ₗ[ℝ] V i₀ := fun i => ((k i).symm.trans (A i)).trans (k' i)
  have b1 : ∀ i, 0 < LinearMap.det (C i : V i₀ →ₗ[ℝ] V i₀) := fun i =>
    det_pos_of_ray_map (((PreservesRay.of_linear (hJ i) (hJ i₀) (k i) (hk i)).symm.trans (hA i)).trans
      (PreservesRay.of_linear (hJ' i) (hJ i₀) (k' i) (hk' i)))
  have b2 : PreservesRay (piJ_sq fun _ : ι => hJ i₀) (piJ_sq fun _ : ι => hJ i₀)
      (LinearEquiv.piCongrRight C) := by
    refine ray_map_of_det_pos ?_ _
    have e : ((LinearEquiv.piCongrRight C : (ι → V i₀) ≃ₗ[ℝ] ι → V i₀) : (ι → V i₀) →ₗ[ℝ] ι → V i₀) =
        LinearMap.pi fun i => (C i : V i₀ →ₗ[ℝ] V i₀) ∘ₗ LinearMap.proj i := rfl
    rw [e, LinearMap.det_pi]
    exact Finset.prod_pos fun i _ => b1 i
  have b3 : PreservesRay (piJ_sq hJ) (piJ_sq fun _ : ι => hJ i₀) (LinearEquiv.piCongrRight k) :=
    PreservesRay.of_linear _ _ _ fun v => funext fun i => hk i (v i)
  have b4 : PreservesRay (piJ_sq hJ') (piJ_sq fun _ : ι => hJ i₀) (LinearEquiv.piCongrRight k') :=
    PreservesRay.of_linear _ _ _ fun v => funext fun i => hk' i (v i)
  have e : LinearEquiv.piCongrRight A = ((LinearEquiv.piCongrRight k).trans
      (LinearEquiv.piCongrRight C)).trans (LinearEquiv.piCongrRight k').symm := by
    refine LinearEquiv.ext fun v => funext fun i => ?_
    change A i (v i) = (k' i).symm (k' i (A i ((k i).symm (k i (v i)))))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rw [e]
  exact (b3.trans b2).trans b4.symm

end Pi

/-! ## 2. Slices for the vector fields at the stabilization points -/

section Slice

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E']
  {A : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
  {B : Type*} [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
  {H : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  {S : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
  {R : Type*} [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
  {JE : Module.End ℝ E} {JE' : Module.End ℝ E'} {JA : Module.End ℝ A} {JB : Module.End ℝ B}
  {JH : Module.End ℝ H} {JS : Module.End ℝ S} {JR : Module.End ℝ R}
  {hE : JE * JE = -1} {hE' : JE' * JE' = -1} {hA : JA * JA = -1} {hB : JB * JB = -1}
  {hH : JH * JH = -1} {hS : JS * JS = -1} {hR : JR * JR = -1}

/-- **The slice map.**  `E'` stands for the deformations of the surface with the marked points and all points of
`Ξ ∪ Ξ'`, `A` and `B` for the values of the sections at the points of `Ξ` and at the remaining points, `S` and `R`
for the tangent spaces of the surface at these points, `H ⊆ A` for the constraints.  The map
`((v, h, b), (x, y)) ↦ (e v + δ₁ x + δ₂ y, h + d₁ x, b + d₂ y)` combines the slice with the vector fields. -/
def sliceEquiv (P : (E × R) ≃ₗ[ℝ] E') (N : (H × S) ≃ₗ[ℝ] A) (δ₁ : S →ₗ[ℝ] E') (d₂ : R →ₗ[ℝ] B) :
    ((E × H × B) × S × R) ≃ₗ[ℝ] E' × A × B :=
  let r : ((E × H × B) × S × R) ≃ₗ[ℝ] (E × R) × (H × S) × B :=
    { toFun := fun w => ((w.1.1, w.2.2), (w.1.2.1, w.2.1), w.1.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ((w.1.1, w.2.1.1, w.2.2), w.2.1.2, w.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (r.trans (P.prodCongr (N.prodCongr (LinearEquiv.refl ℝ B)))).trans
    ((shearRight ((LinearMap.inr ℝ A B) ∘ₗ d₂ ∘ₗ (LinearMap.snd ℝ E R) ∘ₗ (P.symm : E' →ₗ[ℝ] E × R))).trans
      (shearLeft (δ₁ ∘ₗ (LinearMap.snd ℝ H S) ∘ₗ (N.symm : A →ₗ[ℝ] H × S) ∘ₗ LinearMap.fst ℝ A B)))

lemma sliceEquiv_apply (P : (E × R) ≃ₗ[ℝ] E') (N : (H × S) ≃ₗ[ℝ] A) (δ₁ : S →ₗ[ℝ] E') (d₂ : R →ₗ[ℝ] B)
    (v : E) (h : H) (b : B) (x : S) (y : R) :
    sliceEquiv P N δ₁ d₂ ((v, h, b), x, y) = (P (v, y) + δ₁ x, N (h, x), b + d₂ y) := by
  simp [sliceEquiv, shearRight, shearLeft]

/-- **The slice map preserves the orientations** if `(v, y) ↦ e v + δ₂ y` and `(h, x) ↦ h + d₁ x` do. -/
theorem preservesRay_sliceEquiv {P : (E × R) ≃ₗ[ℝ] E'} {N : (H × S) ≃ₗ[ℝ] A}
    (hP : PreservesRay (prodJ_sq hE hR) hE' P) (hN : PreservesRay (prodJ_sq hH hS) hA N)
    (δ₁ : S →ₗ[ℝ] E') (d₂ : R →ₗ[ℝ] B) :
    PreservesRay (prodJ_sq (prodJ_sq hE (prodJ_sq hH hB)) (prodJ_sq hS hR))
      (prodJ_sq hE' (prodJ_sq hA hB)) (sliceEquiv P N δ₁ d₂) := by
  refine (PreservesRay.trans (hJ' := prodJ_sq (prodJ_sq hE hR) (prodJ_sq (prodJ_sq hH hS) hB))
    (PreservesRay.of_linear _ _ _ fun _ => rfl) ?_).trans
      ((preservesRay_shearRight (hJ := hE') (hI := prodJ_sq hA hB) _).trans
        (preservesRay_shearLeft (hJ := hE') (hI := prodJ_sq hA hB) _))
  have h1 : PreservesRay hB hB (LinearEquiv.refl ℝ B) := PreservesRay.of_linear _ _ _ fun _ => rfl
  exact (preservesRay_prod_iff ((preservesRay_prod_iff h1).2 hN)).2 hP

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {JW : Module.End ℝ W}
  {hW : JW * JW = -1}
  {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {JU : Module.End ℝ U}
  {hU : JU * JU = -1}
  {U' : Type*} [AddCommGroup U'] [Module ℝ U'] [FiniteDimensional ℝ U'] {JU' : Module.End ℝ U'}
  {hU' : JU' * JU' = -1}
  {N : Type*} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N] {JN : Module.End ℝ N}
  {hN : JN * JN = -1}
  {N' : Type*} [AddCommGroup N'] [Module ℝ N'] [FiniteDimensional ℝ N'] {JN' : Module.End ℝ N'}
  {hN' : JN' * JN' = -1}

/-- **Two slices of the same quotient**: let `Φ : U × N → W` and `Φ' : U' × N' → W` preserve the orientations and
let `g : N → N'` be the identification of the images of `N` and `N'`.  An isomorphism `K : U → U'` with
`Φ(u, 0) - Φ'(K u, 0) ∈ Φ'(0, N')` preserves the orientations. -/
theorem PreservesRay.of_slices {Φ : (U × N) ≃ₗ[ℝ] W} {Φ' : (U' × N') ≃ₗ[ℝ] W}
    (h : PreservesRay (prodJ_sq hU hN) hW Φ) (h' : PreservesRay (prodJ_sq hU' hN') hW Φ')
    {g : N ≃ₗ[ℝ] N'} (hg : PreservesRay hN hN' g) (hgΦ : ∀ x, Φ (0, x) = Φ' (0, g x)) {K : U ≃ₗ[ℝ] U'}
    (hK : ∀ u, ∃ x, Φ (u, 0) = Φ' (K u, x)) : PreservesRay hU hU' K := by
  let Ψ := Φ.trans Φ'.symm
  let l : U' →ₗ[ℝ] N' := LinearMap.snd ℝ U' N' ∘ₗ (Ψ : (U × N) →ₗ[ℝ] U' × N') ∘ₗ LinearMap.inl ℝ U N ∘ₗ
    (K.symm : U' →ₗ[ℝ] U)
  have h1 : PreservesRay (prodJ_sq hU hN) (prodJ_sq hU' hN') Ψ := h.trans h'.symm
  have h2 : Ψ = (K.prodCongr g).trans (shearRight l) := by
    refine LinearEquiv.ext fun w => ?_
    obtain ⟨u, x⟩ := w
    obtain ⟨y, hy⟩ := hK u
    have e1 : Ψ (u, 0) = (K u, y) := by
      change Φ'.symm (Φ (u, 0)) = _
      rw [hy, LinearEquiv.symm_apply_apply]
    have e2 : Ψ (0, x) = (0, g x) := by
      change Φ'.symm (Φ (0, x)) = _
      rw [hgΦ, LinearEquiv.symm_apply_apply]
    have e3 : l (K u) = y := by
      change (Ψ (K.symm (K u), 0)).2 = y
      rw [LinearEquiv.symm_apply_apply, e1]
    have e4 : ((u, x) : U × N) = (u, 0) + (0, x) := by simp
    rw [e4, map_add, e1, e2]
    change _ = (K (u + 0), g (0 + x) + l (K (u + 0)))
    rw [add_zero, zero_add, e3, Prod.mk_add_mk, add_zero, add_comm y]
  have h3 : K.prodCongr g = Ψ.trans (shearRight l).symm := by
    rw [h2, LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.trans_refl]
  refine (preservesRay_prod_iff hg).1 ?_
  rw [h3]
  exact h1.trans (preservesRay_shearRight (hJ := hU') (hI := hN') l).symm

variable {A' : Type*} [AddCommGroup A'] [Module ℝ A'] [FiniteDimensional ℝ A'] {JA' : Module.End ℝ A'}
  {hA' : JA' * JA' = -1}
  {B' : Type*} [AddCommGroup B'] [Module ℝ B'] [FiniteDimensional ℝ B'] {JB' : Module.End ℝ B'}
  {hB' : JB' * JB' = -1}
  {H' : Type*} [AddCommGroup H'] [Module ℝ H'] [FiniteDimensional ℝ H'] {JH' : Module.End ℝ H'}
  {hH' : JH' * JH' = -1}
  {S' : Type*} [AddCommGroup S'] [Module ℝ S'] [FiniteDimensional ℝ S'] {JS' : Module.End ℝ S'}
  {hS' : JS' * JS' = -1}
  {R' : Type*} [AddCommGroup R'] [Module ℝ R'] [FiniteDimensional ℝ R'] {JR' : Module.End ℝ R'}
  {hR' : JR' * JR' = -1}
  {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] {JF : Module.End ℝ F}
  {hF : JF * JF = -1}

/-- **The change of the stabilization preserves the orientations** (Proposition 5.64, Theorem 5.63).  The two
slices belong to the stabilizations `Ξ`, `Ξ'` of one stable map; `c` and `n` regroup the values and the tangent
vectors at the points of `Ξ ∪ Ξ'`.  The isomorphism `K` of the finite-dimensional parts of the slices changes the
representative by the action of a vector field. -/
theorem preservesRay_slice_change {P : (E × R) ≃ₗ[ℝ] E'} {N : (H × S) ≃ₗ[ℝ] A} {δ₁ : S →ₗ[ℝ] E'}
    {d₂ : R →ₗ[ℝ] B} {P' : (F × R') ≃ₗ[ℝ] E'} {N' : (H' × S') ≃ₗ[ℝ] A'} {δ₁' : S' →ₗ[ℝ] E'}
    {d₂' : R' →ₗ[ℝ] B'}
    (hP : PreservesRay (prodJ_sq hE hR) hE' P) (hN : PreservesRay (prodJ_sq hH hS) hA N)
    (hP' : PreservesRay (prodJ_sq hF hR') hE' P') (hN' : PreservesRay (prodJ_sq hH' hS') hA' N')
    {c : (A × B) ≃ₗ[ℝ] A' × B'} (hc : ∀ a, c (prodJ JA JB a) = prodJ JA' JB' (c a))
    {n : (S × R) ≃ₗ[ℝ] S' × R'} (hn : ∀ x, n (prodJ JS JR x) = prodJ JS' JR' (n x))
    (hcn : ∀ x, sliceEquiv P' N' δ₁' d₂' (0, n x) =
      ((sliceEquiv P N δ₁ d₂ (0, x)).1, c (sliceEquiv P N δ₁ d₂ (0, x)).2))
    {K : (E × H × B) ≃ₗ[ℝ] F × H' × B'}
    (hK : ∀ u, ∃ x, sliceEquiv P' N' δ₁' d₂' (K u, x) =
      ((sliceEquiv P N δ₁ d₂ (u, 0)).1, c (sliceEquiv P N δ₁ d₂ (u, 0)).2)) :
    PreservesRay (prodJ_sq hE (prodJ_sq hH hB)) (prodJ_sq hF (prodJ_sq hH' hB')) K := by
  have h1 : PreservesRay (prodJ_sq hE' (prodJ_sq hA hB)) (prodJ_sq hE' (prodJ_sq hA' hB'))
      ((LinearEquiv.refl ℝ E').prodCongr c) :=
    PreservesRay.of_linear _ _ _ fun v => Prod.ext rfl (hc v.2)
  exact PreservesRay.of_slices
    ((preservesRay_sliceEquiv (hE := hE) (hB := hB) (hH := hH) (hS := hS) (hR := hR) hP hN δ₁ d₂).trans h1)
    (preservesRay_sliceEquiv (hE := hF) (hB := hB') (hH := hH') (hS := hS') (hR := hR') hP' hN' δ₁' d₂') (PreservesRay.of_linear (prodJ_sq hS hR) (prodJ_sq hS' hR') n hn)
    (fun x => (hcn x).symm) fun u => (hK u).imp fun _ h => h.symm

end Slice

/-! ## 3. Orientations of the constraints -/

section Constraints

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {S : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
  {H : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

/-- A complex vector space has even real dimension. -/
lemma exists_finrank_eq_two_mul {J : Module.End ℝ V} (hJ : J * J = -1) : ∃ n, finrank ℝ V = 2 * n := by
  obtain ⟨n, c, hc⟩ := p1orc_exists_basis hJ
  exact ⟨n, by rw [← hc.2, mul_comm]⟩

/-- A real vector space of even dimension has a complex structure. -/
lemma exists_complexStructure {n : ℕ} (h : finrank ℝ H = 2 * n) : ∃ J : Module.End ℝ H, J * J = -1 := by
  let I : Module.End ℝ (Fin n → ℂ) := (LinearMap.lsmul ℂ (Fin n → ℂ) Complex.I).restrictScalars ℝ
  have hI : ∀ v, I (I v) = -v := fun v => by
    change Complex.I • Complex.I • v = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have e : finrank ℝ H = finrank ℝ (Fin n → ℂ) := by
    rw [h, Module.finrank_pi_fintype]; simp [mul_comm]
  let g := LinearEquiv.ofFinrankEq H (Fin n → ℂ) e
  refine ⟨(g.symm : (Fin n → ℂ) →ₗ[ℝ] H) ∘ₗ I ∘ₗ (g : H →ₗ[ℝ] Fin n → ℂ), LinearMap.ext fun v => ?_⟩
  change g.symm (I (g (g.symm (I (g v))))) = -v
  rw [LinearEquiv.apply_symm_apply, hI, map_neg, LinearEquiv.symm_apply_apply]

/-- A space of positive dimension has an automorphism with negative determinant. -/
lemma exists_det_neg (h : 0 < finrank ℝ H) : ∃ r : H ≃ₗ[ℝ] H, LinearMap.det (r : H →ₗ[ℝ] H) < 0 := by
  classical
  let b := finBasis ℝ H
  let i : Fin (finrank ℝ H) := ⟨0, h⟩
  let f : H →ₗ[ℝ] H := Matrix.toLin b b (Matrix.diagonal (Function.update (fun _ => (1 : ℝ)) i (-1)))
  have hd : LinearMap.det f = -1 := by
    rw [LinearMap.det_toLin, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  refine ⟨LinearEquiv.ofIsUnitDet (f := f) (v := b) (v' := b) ?_, ?_⟩
  · rw [LinearMap.det_toMatrix, hd]; exact isUnit_one.neg
  · have e : ((LinearEquiv.ofIsUnitDet (f := f) (v := b) (v' := b)
        (by rw [LinearMap.det_toMatrix, hd]; exact isUnit_one.neg) : H ≃ₗ[ℝ] H) : H →ₗ[ℝ] H) = f :=
      LinearMap.ext fun _ => rfl
    rw [e, hd]; norm_num

/-- **The orientation of a constraint.**  Let `N : H × S → V`, `(h, x) ↦ h + d x`, be an isomorphism, for complex
vector spaces `S`, `V` and a subspace `H ≠ 0`.  Then `H` has a complex structure for which `N` preserves the
orientations.  Here `d` is the differential of the map at a stabilization point; it need not be complex
linear. -/
theorem exists_constraint_structure {JV : Module.End ℝ V} {JS : Module.End ℝ S} (hV : JV * JV = -1)
    (hS : JS * JS = -1) (N : (H × S) ≃ₗ[ℝ] V) (h0 : 0 < finrank ℝ H) :
    ∃ (JH : Module.End ℝ H) (hH : JH * JH = -1), PreservesRay (prodJ_sq hH hS) hV N := by
  obtain ⟨n, hn⟩ := exists_finrank_eq_two_mul hV
  obtain ⟨m, hm⟩ := exists_finrank_eq_two_mul hS
  have hd : finrank ℝ H = 2 * (n - m) := by
    have := N.finrank_eq
    rw [Module.finrank_prod] at this; omega
  obtain ⟨J, hJ⟩ := exists_complexStructure hd
  by_cases hp : PreservesRay (prodJ_sq hJ hS) hV N
  · exact ⟨J, hJ, hp⟩
  obtain ⟨r, hr⟩ := exists_det_neg h0
  let J' : Module.End ℝ H := (r : H →ₗ[ℝ] H) ∘ₗ J ∘ₗ (r.symm : H →ₗ[ℝ] H)
  have hJ' : J' * J' = -1 := LinearMap.ext fun v => by
    change r (J (r.symm (r (J (r.symm v))))) = -v
    rw [LinearEquiv.symm_apply_apply, p1orc_J_J hJ, map_neg, LinearEquiv.apply_symm_apply]
  refine ⟨J', hJ', ?_⟩
  obtain ⟨g, hg⟩ := exists_complexEquiv (prodJ_sq hJ hS) hV N.finrank_eq
  let r' : (H × S) ≃ₗ[ℝ] H × S := r.prodCongr (LinearEquiv.refl ℝ S)
  have hg' : ∀ v, (r'.symm.trans g) (prodJ J' JS v) = JV ((r'.symm.trans g) v) := fun v => by
    have e : r'.symm (prodJ J' JS v) = prodJ J JS (r'.symm v) :=
      Prod.ext (by change r.symm (r (J (r.symm v.1))) = _; rw [LinearEquiv.symm_apply_apply]; rfl) rfl
    change g (r'.symm (prodJ J' JS v)) = _
    rw [e, hg]; rfl
  rw [preservesRay_iff_det hg'] 
  have h1 : ((N.trans (r'.symm.trans g).symm : (H × S) ≃ₗ[ℝ] H × S) : H × S →ₗ[ℝ] H × S) =
      (r' : H × S →ₗ[ℝ] H × S) * ((N.trans g.symm : (H × S) ≃ₗ[ℝ] H × S) : H × S →ₗ[ℝ] H × S) := rfl
  have h2 : LinearMap.det (r' : H × S →ₗ[ℝ] H × S) = LinearMap.det (r : H →ₗ[ℝ] H) := by
    have : (r' : H × S →ₗ[ℝ] H × S) = LinearMap.prodMap (r : H →ₗ[ℝ] H) LinearMap.id := rfl
    rw [this, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  rw [h1, map_mul, h2]
  refine mul_pos_of_neg_of_neg hr (lt_of_le_of_ne (not_lt.1 fun h => hp ?_) ?_)
  · exact (preservesRay_iff_det hg).2 h
  · rw [← LinearEquiv.coe_det]; exact Units.ne_zero _

end Constraints

/-! ## 4. Reading the orientation of the tangent spaces in the slices -/

section Read

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [TopologicalSpace Y]
  [T2Space Y] [ParacompactSpace Y] {PX : MPolyfold X} {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {x x' : X}

/-- **Orientation preserving isomorphisms, read in the slices.**  The surjections `ρ : T → U`, `ρ' : T' → U'`
onto finite-dimensional spaces are complex linear, `A` is complex linear on `Z = ker ρ`, and `A` induces the
isomorphism `K : U → U'` which preserves the orientations. -/
theorem PreservesComplexOrientation.of_read {p : ChartPoint B x} {p' : ChartPoint B x'}
    {JT : ↥p.T →L[ℝ] ↥p.T} {JT' : ↥p'.T →L[ℝ] ↥p'.T} {A : ↥p.T ≃L[ℝ] ↥p'.T}
    (hJ : ∀ v, JT (JT v) = -v) (hJ' : ∀ v, JT' (JT' v) = -v)
    (hs : ∀ v, A v ∈ smoothT p' ↔ v ∈ smoothT p)
    {U U' : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [AddCommGroup U'] [Module ℝ U']
    [FiniteDimensional ℝ U'] {JU : Module.End ℝ U} {JU' : Module.End ℝ U'} {hU : JU * JU = -1}
    {hU' : JU' * JU' = -1} {ρ : ↥p.T →ₗ[ℝ] U} {ρ' : ↥p'.T →ₗ[ℝ] U'} (h1 : ∀ v, ρ (JT v) = JU (ρ v))
    (h1' : ∀ v, ρ' (JT' v) = JU' (ρ' v)) (h2 : Surjective ρ)
    (h2' : ∀ w, ∃ v ∈ smoothT p', ρ' v = w) {K : U ≃ₗ[ℝ] U'} (hK : PreservesRay hU hU' K)
    (hA : ∀ v, ρ' (A v) = K (ρ v)) (hZ : ∀ v, ρ v = 0 → A (JT v) = JT' (A v)) :
    PreservesComplexOrientation p p' JT JT' A where
  smooth := hs
  ex := by
    have s2 : Surjective ρ' := fun w => (h2' w).imp fun _ h => h.2
    let q := ρ.quotKerEquivOfSurjective h2
    let q' := ρ'.quotKerEquivOfSurjective s2
    have f1 : FiniteDimensional ℝ (↥p.T ⧸ LinearMap.ker ρ) := q.symm.finiteDimensional
    have f2 : FiniteDimensional ℝ (↥p'.T ⧸ LinearMap.ker ρ') := q'.symm.finiteDimensional
    have hAZ : (LinearMap.ker ρ).map (A.toLinearEquiv : ↥p.T →ₗ[ℝ] ↥p'.T) = LinearMap.ker ρ' := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        change ρ' (A v) = 0
        rw [hA, LinearMap.mem_ker.1 hv, map_zero]
      · intro hw
        refine ⟨A.symm w, ?_, A.apply_symm_apply w⟩
        have e := hA (A.symm w)
        rw [A.apply_symm_apply, LinearMap.mem_ker.1 hw] at e
        exact K.map_eq_zero_iff.1 e.symm
    have hz : ∀ v ∈ LinearMap.ker ρ, JT v ∈ LinearMap.ker ρ := fun v hv => by
      rw [LinearMap.mem_ker, h1, LinearMap.mem_ker.1 hv, map_zero]
    have hz' : ∀ v ∈ LinearMap.ker ρ', JT' v ∈ LinearMap.ker ρ' := fun v hv => by
      rw [LinearMap.mem_ker, h1', LinearMap.mem_ker.1 hv, map_zero]
    refine ⟨LinearMap.ker ρ, LinearMap.ker ρ', hAZ, hz, hz', hJ, hJ', f1, f2, fun v hv => hZ v hv, ?_, ?_⟩
    · choose! σ hσ hσ' using h2'
      let b := finBasis ℝ U'
      refine ⟨Submodule.span ℝ (Set.range fun i => σ (b i)),
        FiniteDimensional.span_of_finite ℝ (Set.finite_range _), ?_, ?_⟩
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hσ _
      · have e : (Submodule.span ℝ (Set.range fun i => σ (b i))).map ρ' = ⊤ := by
          rw [Submodule.map_span, ← Set.range_comp]
          have : (ρ' ∘ fun i => σ (b i)) = b := funext fun i => hσ' _
          rw [this, b.span_eq]
        rw [← Submodule.comap_map_eq, e, Submodule.comap_top]
    · have r1 : PreservesRay (quotJ_sq (p1ord_sq hJ) (LinearMap.ker ρ) hz) hU q :=
        PreservesRay.of_linear _ _ _ fun y => by
          induction y using Submodule.Quotient.induction_on with
          | H v => exact h1 v
      have r2 : PreservesRay (quotJ_sq (p1ord_sq hJ') (LinearMap.ker ρ') hz') hU' q' :=
        PreservesRay.of_linear _ _ _ fun y => by
          induction y using Submodule.Quotient.induction_on with
          | H v => exact h1' v
      have r3 : quotMap A.toLinearEquiv hAZ = (q.trans K).trans q'.symm := by
        refine LinearEquiv.ext fun y => ?_
        induction y using Submodule.Quotient.induction_on with
        | H v =>
          change _ = q'.symm (K (q (Submodule.Quotient.mk v)))
          rw [LinearEquiv.eq_symm_apply]
          exact hA v
      have r4 := (r1.trans hK).trans r2.symm
      rw [← r3] at r4
      exact r4

end Read

end GWMemoir.General
