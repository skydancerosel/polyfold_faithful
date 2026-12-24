import GWMemoir.General.JFamilyComplexIso

/-!
# The Cayley path between two compatible almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 and the paragraph after Remark 1.13, pp. 9–10.

Let `J_0`, `J_1` be compatible with `ω` and `S = (J_1 + J_0)⁻¹ (J_1 - J_0)`, so that `S J_0 = - J_0 S`.  For the path
`J_t = J_0 (1 + χ(t) S) (1 - χ(t) S)⁻¹` one has `(1 + χ(t) S) J_t = J_0 (1 + χ(t) S)`.  Therefore `ξ ↦ (1 + χ(t) S) ∘ ξ` maps
the `J_t`-antilinear forms onto the `J_0`-antilinear forms, and

  `(1 + χ(t) S) ∘ ∂̄_{J_t} u = ∂̄_{J_0} u + χ(t) · ½ (S ∘ Tu + J_0 ∘ S ∘ Tu ∘ j)`,

which is affine in `χ(t)`.

## Main definitions and results

* `CayleyPath om`: a path of compatible structures with the formula above, `χ = 0` for `t ≤ 1/3` and `χ = 1` for `t ≥ 2/3`;
  **`exists_cayleyPath`**: any two compatible structures are the ends of such a path;
  `CayleyPath.J_of_le`, `CayleyPath.J_of_ge`: it is constant near the ends;
* `CayleyPath.S`, `CayleyPath.isSmoothEndo_S`; **`CayleyPath.iso`**: the field `(1 + χ(t) S)⁻¹ (1 + χ(t') S)` of
  isomorphisms from `J_{t'}` to `J_t`, which is `1 + χ(t') S` for `t = 0` (`CayleyPath.iso_map`); `CayleyPath.iso_map_congr`;
* **`CayleyPath.compForm_stableCR`**: the formula for the Cauchy–Riemann sections.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **A path `J_t = J_0 (1 + χ(t) S) (1 - χ(t) S)⁻¹`** of almost complex structures compatible with `ω`, where
`S = (J_1 + J_0)⁻¹ (J_1 - J_0)`, `χ = 0` for `t ≤ 1/3` and `χ = 1` for `t ≥ 2/3`. -/
structure CayleyPath (om : SymplecticForm E Q) extends CompatiblePath om where
  χ : ℝ → ℝ
  smooth_χ : ContDiff ℝ ∞ χ
  nonneg_χ : ∀ t, 0 ≤ χ t
  χ_le_one : ∀ t, χ t ≤ 1
  χ_of_le : ∀ t ≤ 1 / 3, χ t = 0
  χ_of_ge : ∀ t, 2 / 3 ≤ t → χ t = 1
  formula : ∀ t x, (J t).J x = cayleyJ ((J 0).J x) ((J 1).J x) (χ t)

variable {om : SymplecticForm E Q} {J₀ J₁ : AlmostComplexStructure E Q}

private lemma ext_structure {I I' : AlmostComplexStructure E Q} (h : I.J = I'.J) : I = I' := by
  cases I; cases I'; congr

/-- **Two compatible almost complex structures are the ends of such a path.** -/
theorem exists_cayleyPath (h₀ : IsCompatible om J₀) (h₁ : IsCompatible om J₁) :
    ∃ P : CayleyPath om, P.J 0 = J₀ ∧ P.J 1 = J₁ := by
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => Real.smoothTransition.nonneg _
  have hχ1 : ∀ t, χ t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have z0 : ∀ t ≤ 1 / 3, χ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have z1 : ∀ t, 2 / 3 ≤ t → χ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  have hs := contMDiffAt_cayleyJ h₀ h₁ hχ hχ0 hχ1
  have hl := fun t x => isLinCompatible_cayleyJ (h₀.isLinCompatible x) (h₁.isLinCompatible x) (hχ0 t) (hχ1 t)
  let J : ℝ → AlmostComplexStructure E Q := fun t =>
    { J := fun x => cayleyJ (J₀.J x) (J₁.J x) (χ t)
      sq := fun x => (hl t x).sq
      smooth := fun x₀ => ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) x₀ (f := fun x : Q => (t, x)) (hs (t, x₀))
        (contMDiffAt_const.prodMk contMDiffAt_id) }
  have e0 : J 0 = J₀ := ext_structure (funext fun x => by
    change cayleyJ _ _ (χ 0) = _
    rw [z0 0 (by norm_num), cayleyJ_zero])
  have e1 : J 1 = J₁ := ext_structure (funext fun x => by
    change cayleyJ _ _ (χ 1) = _
    rw [z1 1 (by norm_num), cayleyJ_one (h₀.isLinCompatible x) (h₁.isLinCompatible x)])
  exact ⟨⟨⟨J, fun t => ⟨fun x => (hl t x).symp, fun x => (hl t x).pos⟩, hs⟩, χ, hχ, hχ0, hχ1, z0, z1,
    fun t x => by
      change cayleyJ (J₀.J x) (J₁.J x) (χ t) = cayleyJ ((J 0).J x) ((J 1).J x) (χ t)
      rw [e0, e1]⟩, e0, e1⟩

/-- The composition of two fields of isomorphisms. -/
@[simps] def ComplexIso.trans {J'' J' J : AlmostComplexStructure E Q} (B' : ComplexIso J'' J') (B : ComplexIso J' J) :
    ComplexIso J'' J where
  map x := (B.map x).comp (B'.map x)
  inv x := (B'.inv x).comp (B.inv x)
  smooth_map := B.smooth_map.comp B'.smooth_map
  smooth_inv := B'.smooth_inv.comp B.smooth_inv
  comm x v := (congrArg (B.map x) (B'.comm x v)).trans (B.comm x _)
  inv_map x v := (congrArg (B'.inv x) (B.inv_map x _)).trans (B'.inv_map x v)
  map_inv x v := (congrArg (B.map x) (B'.map_inv x _)).trans (B.map_inv x v)

namespace CayleyPath

variable (P : CayleyPath om)

/-- `J_t` depends on `χ(t)` only. -/
theorem J_congr {t t' : ℝ} (h : P.χ t = P.χ t') : P.J t = P.J t' :=
  ext_structure (funext fun x => (P.formula t x).trans ((congrArg _ h).trans (P.formula t' x).symm))

theorem χ_zero : P.χ 0 = 0 := P.χ_of_le 0 (by norm_num)

theorem χ_one : P.χ 1 = 1 := P.χ_of_ge 1 (by norm_num)

/-- The path is constant for `t ≤ 1/3`. -/
theorem J_of_le {t : ℝ} (ht : t ≤ 1 / 3) : P.J t = P.J 0 := P.J_congr ((P.χ_of_le t ht).trans P.χ_zero.symm)

/-- The path is constant for `t ≥ 2/3`. -/
theorem J_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : P.J t = P.J 1 := P.J_congr ((P.χ_of_ge t ht).trans P.χ_one.symm)

/-- The field `S = (J_1 + J_0)⁻¹ (J_1 - J_0)`. -/
def S (x : Q) : E →L[ℝ] E := cayleyS ((P.J 0).J x) ((P.J 1).J x)

lemma isLin (t : ℝ) (x : Q) : IsLinCompatible (om.form x) ((P.J t).J x) := (P.compatible t).isLinCompatible x

theorem isSmoothEndo_S : IsSmoothEndo P.S := by
  have h1 := ((IsSmoothEndo.add (P.J 1).smooth (P.J 0).smooth).ringInverse fun x => isUnit_add (P.isLin 0 x) (P.isLin 1 x))
  have h2 := IsSmoothEndo.add (P.J 1).smooth (IsSmoothEndo.const_smul (P.J 0).smooth (-1))
  have h3 := h1.comp h2
  have e : (fun x => (Ring.inverse ((P.J 1).J x + (P.J 0).J x)).comp ((P.J 1).J x + (-1 : ℝ) • (P.J 0).J x)) = P.S :=
    funext fun x => by rw [neg_one_smul, ← sub_eq_add_neg]; rfl
  rwa [e] at h3

/-- `S J_0 = - J_0 S`. -/
theorem S_J (x : Q) (v : E) : P.S x ((P.J 0).J x v) = -((P.J 0).J x (P.S x v)) :=
  DFunLike.congr_fun (cayleyS_mul (P.isLin 0 x) (P.isLin 1 x)) v

/-- `J_t (1 - χ(t) S) = J_0 (1 + χ(t) S)`. -/
theorem J_apply (t : ℝ) (x : Q) (v : E) :
    (P.J t).J x (v - P.χ t • P.S x v) = (P.J 0).J x (v + P.χ t • P.S x v) := by
  rw [P.formula]
  exact cayleyJ_apply (P.isLin 0 x) (P.isLin 1 x) (P.nonneg_χ t) (P.χ_le_one t) v

/-- **`(1 + χ(t) S) J_t = J_0 (1 + χ(t) S)`.** -/
theorem add_S_J (t : ℝ) (x : Q) (v : E) :
    (P.J t).J x v + P.χ t • P.S x ((P.J t).J x v) = (P.J 0).J x (v + P.χ t • P.S x v) := by
  obtain ⟨w, hw⟩ := exists_eq_one_sub_cayleyS (P.isLin 0 x) (P.isLin 1 x) (P.nonneg_χ t) (P.χ_le_one t) v
  have hw' : w - P.χ t • P.S x w = v := hw
  rw [← hw', J_apply]
  simp only [map_add, map_sub, map_smul, S_J]
  module

private lemma isUnit_add_S (t : ℝ) (x : Q) : IsUnit (ContinuousLinearMap.id ℝ E + P.χ t • P.S x) := by
  refine isUnit_of_forall_eq_zero fun v hv => ?_
  have hv' : v + P.χ t • P.S x v = 0 := hv
  -- `(1 - χ S) J_0 v = J_0 (1 + χ S) v = 0`
  have h1 : (1 - P.χ t • cayleyS ((P.J 0).J x) ((P.J 1).J x)) ((P.J 0).J x v) = 0 := by
    change (P.J 0).J x v - P.χ t • P.S x ((P.J 0).J x v) = 0
    rw [S_J, smul_neg, sub_neg_eq_add, ← map_smul, ← map_add, hv', map_zero]
  have hu := isUnit_one_sub_cayleyS (P.isLin 0 x) (P.isLin 1 x) (P.nonneg_χ t) (P.χ_le_one t)
  have h2 : (P.J 0).J x v = 0 := by
    have := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) ((P.J 0).J x v)
    rw [mul_apply_eq_comp, h1, map_zero] at this
    exact this.symm
  have h3 := (P.isLin 0 x).apply_apply v
  rw [h2, map_zero] at h3
  exact neg_eq_zero.1 h3.symm

/-- The field `1 + χ(t) S` of isomorphisms from `J_t` to `J_0`. -/
def isoZero (t : ℝ) : ComplexIso (P.J t) (P.J 0) where
  map x := ContinuousLinearMap.id ℝ E + P.χ t • P.S x
  inv x := Ring.inverse (ContinuousLinearMap.id ℝ E + P.χ t • P.S x)
  smooth_map := isSmoothEndo_id.add (P.isSmoothEndo_S.const_smul _)
  smooth_inv := (isSmoothEndo_id.add (P.isSmoothEndo_S.const_smul _)).ringInverse (P.isUnit_add_S t)
  comm x v := P.add_S_J t x v
  inv_map x v := DFunLike.congr_fun (Ring.inverse_mul_cancel _ (P.isUnit_add_S t x)) v
  map_inv x v := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (P.isUnit_add_S t x)) v

/-- **The field `(1 + χ(t) S)⁻¹ (1 + χ(t') S)`** of isomorphisms from `J_{t'}` to `J_t`. -/
def iso (t' t : ℝ) : ComplexIso (P.J t') (P.J t) := (P.isoZero t').trans (P.isoZero t).symm

/-- The field from `J_t` to `J_0` is `1 + χ(t) S`. -/
lemma iso_map (t : ℝ) (x : Q) (v : E) : (P.iso t 0).map x v = v + P.χ t • P.S x v := by
  change Ring.inverse (ContinuousLinearMap.id ℝ E + P.χ 0 • P.S x) (v + P.χ t • P.S x v) = _
  rw [χ_zero, zero_smul, add_zero]
  exact congrArg (fun T : E →L[ℝ] E => T (v + P.χ t • P.S x v)) (Ring.inverse_one (E →L[ℝ] E))

/-- The fields `(1 + χ(t) S)⁻¹ (1 + χ(t') S)` are compatible with composition. -/
lemma iso_map_iso (t'' t' t : ℝ) (x : Q) (v : E) :
    (P.iso t' t).map x ((P.iso t'' t').map x v) = (P.iso t'' t).map x v :=
  congrArg ((P.isoZero t).inv x) ((P.isoZero t').map_inv x _)

lemma iso_self (t : ℝ) (x : Q) (v : E) : (P.iso t t).map x v = v := (P.isoZero t).inv_map x v

/-- `J_t` determines the operator `χ(t) S`. -/
theorem smul_S_congr {t t' : ℝ} (h : P.J t = P.J t') (x : Q) (v : E) : P.χ t • P.S x v = P.χ t' • P.S x v := by
  have key : ∀ w, P.χ t • P.S x w = P.χ t' • P.S x w := fun w => by
    -- `(1 + χ' S) J_t (1 - χ S) w` in two ways, for `J_t = J_{t'}`
    have h1 := P.J_apply t x w
    have h2 := P.add_S_J t' x (w - P.χ t • P.S x w)
    rw [← h, h1] at h2
    have h3 : P.S x ((P.J 0).J x (w + P.χ t • P.S x w)) = -((P.J 0).J x (P.S x (w + P.χ t • P.S x w))) := P.S_J x _
    rw [h3] at h2
    have h4 : (P.J 0).J x ((2 : ℝ) • (P.χ t • P.S x w - P.χ t' • P.S x w)) = 0 := by
      have h5 := sub_eq_zero.2 h2
      simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_neg] at h5 ⊢
      rw [← h5]; module
    have h6 := (P.isLin 0 x).apply_apply ((2 : ℝ) • (P.χ t • P.S x w - P.χ t' • P.S x w))
    rw [h4, map_zero] at h6
    have h7 := (smul_eq_zero.1 (neg_eq_zero.1 h6.symm)).resolve_left two_ne_zero
    exact sub_eq_zero.1 h7
  exact key v

/-- If `J_t = J_{t'}`, the fields of isomorphisms to `J_0` agree. -/
theorem iso_map_congr {t t' : ℝ} (h : P.J t = P.J t') (x : Q) (v : E) : (P.iso t 0).map x v = (P.iso t' 0).map x v := by
  rw [iso_map, iso_map, P.smul_S_congr h]

/-- **`(1 + χ(t) S) ∘ ∂̄_{J_t} u = ∂̄_{J_0} u + χ(t) · ½ (S ∘ Tu + J_0 ∘ S ∘ Tu ∘ j)`.** -/
theorem compForm_stableCR {m k : ℕ} {d : ℝ} (t : ℝ) (α : StableMap om m k d) :
    compForm (fun z => (P.iso t 0).map (α.u z)) (stableCR (P.J t) α) =
      stableCR (P.J 0) α + P.χ t • stableCRField (P.J 0) P.S α := by
  funext z
  ext1 v
  simp only [compForm_apply, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply]
  by_cases hz : z ∈ nodalPts α.dom
  · rw [stableCR_node α hz, stableCR_node α hz, stableCRField_node _ _ _ hz]
    simp
  · rw [stableCRField_apply _ _ _ hz, stableCR_off α hz, stableCR_off α hz]
    set w := (dAt α.u z : E2 →L[ℝ] E) v
    set w' := (dAt α.u z : E2 →L[ℝ] E) (α.dom.j.J z v)
    change (P.iso t 0).map (α.u z) ((1 / 2 : ℝ) • (w + (P.J t).J (α.u z) w')) = (1 / 2 : ℝ) • (w + (P.J 0).J (α.u z) w') + _
    rw [map_smul, map_add, (P.iso t 0).comm, iso_map, iso_map, map_add, map_smul]
    module

end CayleyPath

end GWMemoir.General
