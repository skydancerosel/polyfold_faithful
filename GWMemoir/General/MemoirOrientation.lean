import GWMemoir.General.MemoirConstraints
import GWMemoir.General.Theorem112Final

/-!
# The orientation `o_{L_q}` of Appendix 5.11 and the orientation of `∂̄_J`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017),
Appendix 5.11: Proposition 5.45, Propositions 5.53 and 5.54, (5.88)–(5.91), Propositions 5.67 and 5.68, Theorem 5.34.

Let `u` be the centre of a chart, a map on a surface without nodes, and `q = (v, η₀)` a smooth parameter of the chart, with the map
`w = exp_u(η₀)` on `(S, j(v))`.  In the chart the section `∂̄_J` is the map `f̂`, and the memoir compares its linearization `D f̂(q)` with
the operator `L_q : E ⊕ H³_H → H²`, `L_q(v˙, ζ) = D_w ζ + A(v˙)`, where `D_w` is the linearized Cauchy–Riemann operator along `w` and `A`
is an operator on the finite-dimensional space `E` of the deformations ((5.90), (5.91)).

**The class of operators.**  `GoodData.crClass` is the set of all operators `D f̂(q) + K` with a compact operator `K`, on the tangent
space `E ⊕ H³_H` of the chart.  By `GoodData.isCompactOperator_scDeriv_sub` (in `MemoirLinearization`) the operator `L_q`, read in the
chart, belongs to it; so do `D_w` extended by `0` on `E`, the operators `D_w + K` of Proposition 5.45, and their complex linear parts.  The
class is convex, so an orientation of the determinant line of `L_q` is the same as an orientation of the line bundle `DET` over the class:
this is the continuation along paths `L_q + K_t` in (1) of Proposition 5.45.

**The orientation `o_{L_q}`.**  By (2) of Proposition 5.45 and by Proposition 5.54 the orientation is the complex one for the complex linear
operators, after the constraints `H` have been replaced by complements `H'_z` of `W_z = im T_z w` which are invariant under `J`.
`GoodData.existsUnique_memoirOr` says that there is **exactly one** orientation of `DET` over the class which is the complex one for

* all complements `H'` in `PosConstraints`: invariant under `J`, with `H'_z ⊕ T_z S → T_{w(z)}Q` orientation preserving,
* all `(Ξ, ∅)`-subspaces `N`, which carry the complex structure of `E ⊕ H³_{H'}` to the structure `J_{H'}` on `E ⊕ H³_H`,
* all operators `T` in the class which are complex linear for `J_{H'}` and for `ξ ↦ J ξ`.

So the choices of `H'`, `N` and `T` do not matter; this is the independence in Propositions 5.45 and 5.54.  The set `Ξ₀` of Definition 5.51 is
empty here: `w` has no nodes, and `Ξ = Σ`.  The hypothesis is that some `H'` exists; it holds if `Σ` is a stab-set for `w`
(`nonempty_posConstraints_of_symplectic`), as in Definition 5.43, and at the centre of each chart.  The condition on the orientation of
`H'_z ⊕ T_z S` is explained in `MemoirConstraints`: the requirement for every `J`-invariant complement, without this condition, does not hold as
we read it.

**The comparison.**  `typeOrientation_isMemoirOrientation` and `gwOrientation_eq_memoirOr`: the orientation of `∂̄_J` in Theorem 1.12 is `o_{L_q}` at
every smooth map without nodes in the charts for which some `H'` exists.  The proof: the structure `J_{H'}` and the structure `J_p` of the chart agree on
the sections which vanish on `Σ`, and they define the same orientation of the finite-dimensional quotient.  There is an operator in the
class which is complex linear for both, and its two complex orientations are equal.

## Main results

* `compactClass`: the operators `T₀ + K`; `IsComplexOrientation`: complex orientations of `DET`; `IsComplexOrientation.of_quotient`: the comparison
  of two complex structures;
* `ComplexField.isComplexAt_iff_eq_conj`: the complex value of an orientation, read in a chart;
* `GoodData.crClass`, **`GoodData.existsUnique_memoirOr`**, `GoodData.memoirOr`, `isComplexOrientation_memoirOr`, `eq_memoirOr`;
* `memoirValue`: the orientation `o_{L_q}` as an orientation of `DET(∂̄_J, x)`; `IsMemoirOrientation`: orientations with these values;
* `HasMemoirValues`: the complex values of an orientation;
* `typeOrientation_isMemoirOrientation`, **`gwOrientation_eq_memoirOr`**, **`gwOrientation_hasMemoirValues`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.StrongRetr
  Polyfold.StrongBundle Polyfold.ChartPoint
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. The operators `T₀ + K` with `K` compact -/

section Compact

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The operators which differ from `T₀` by a compact operator. -/
def compactClass (T₀ : V →L[ℝ] F) : Set (V →L[ℝ] F) := {T | IsCompactOperator (T - T₀)}

lemma mem_compactClass_iff {T₀ T : V →L[ℝ] F} : T ∈ compactClass T₀ ↔ IsCompactOperator (T - T₀) := Iff.rfl

lemma self_mem_compactClass (T₀ : V →L[ℝ] F) : T₀ ∈ compactClass T₀ := by
  rw [mem_compactClass_iff, sub_self]; exact isCompactOperator_zero

lemma add_mem_compactClass {T₀ T a : V →L[ℝ] F} (hT : T ∈ compactClass T₀) (ha : IsCompactOperator a) :
    T + a ∈ compactClass T₀ := by
  have h : T + a - T₀ = (T - T₀) + a := by abel
  rw [mem_compactClass_iff, h]
  exact IsCompactOperator.add hT ha

lemma convex_compactClass (T₀ : V →L[ℝ] F) : Convex ℝ (compactClass T₀) := by
  intro T hT T' hT' a b _ _ hab
  have h : a • T + b • T' - T₀ = a • (T - T₀) + b • (T' - T₀) := by
    have : T₀ = (a + b) • T₀ := by rw [hab, one_smul]
    conv_lhs => rw [this]
    module
  rw [mem_compactClass_iff, h]
  exact IsCompactOperator.add (IsCompactOperator.smul hT a) (IsCompactOperator.smul hT' b)

lemma isFredholm_of_mem_compactClass {T₀ : V →L[ℝ] F} (h0 : T₀.IsFredholm) : ∀ T ∈ compactClass T₀, T.IsFredholm :=
  fun T hT => by
    have := isFredholm_add_isCompactOperator h0 hT
    rwa [add_sub_cancel] at this

omit [CompleteSpace V] [CompleteSpace F] in
lemma isCompactOperator_comp_comp {V' F' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {a : V →L[ℝ] F} (ha : IsCompactOperator a) (A : V' →L[ℝ] V) (Γ : F →L[ℝ] F') :
    IsCompactOperator (Γ ∘L a ∘L A) := (ha.comp_clm A).clm_comp Γ

/-- An operator which vanishes on a subspace of finite codimension is compact. -/
lemma isCompactOperator_of_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (a : V →L[ℝ] W) {Z : Submodule ℝ V} [FiniteDimensional ℝ (V ⧸ Z)] (h : ∀ v ∈ Z, a v = 0) : IsCompactOperator a := by
  have h' : Z ≤ LinearMap.ker (a : V →ₗ[ℝ] W) := fun v hv => LinearMap.mem_ker.2 (h v hv)
  have h1 : FiniteDimensional ℝ (LinearMap.range (Z.liftQ (a : V →ₗ[ℝ] W) h')) := inferInstance
  have h2 : FiniteDimensional ℝ (LinearMap.range (a : V →ₗ[ℝ] W)) := (Submodule.range_liftQ Z _ h') ▸ h1
  exact isCompactOperator_of_finiteDimensional_range a

variable {J₁ J₂ : V →L[ℝ] V} {JF : F →L[ℝ] F} (h₁ : ∀ v, J₁ (J₁ v) = -v) (h₂ : ∀ v, J₂ (J₂ v) = -v)
  (hF : ∀ v, JF (JF v) = -v)

/-- **An orientation of `DET` over a set of Fredholm operators is complex** for the complex structures `J₁` and `J_F`: at all complex linear
operators `T` in the set it is the complex orientation of `det T = Λ(ker T) ⊗ Λ(coker T)^*`. -/
def IsComplexOrientation {C : Set (V →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm} (o : LineOrientation (DetOn C hC))
    (h₁ : ∀ v, J₁ (J₁ v) = -v) (hF : ∀ v, JF (JF v) = -v) : Prop :=
  ∀ (T : V →L[ℝ] F) (hT : T ∈ C) (hc : ∀ v, T (J₁ v) = JF (T v)), o ⟨T, hT⟩ = p1ohDet h₁ hF (hC T hT) hc

/-- **An orientation of `DET` over a convex set which is the complex one at one complex linear operator is so at all of them.** -/
theorem IsComplexOrientation.of_apply {C : Set (V →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm} (hCc : Convex ℝ C)
    {o : LineOrientation (DetOn C hC)} {T : V →L[ℝ] F} (hT : T ∈ C) (hc : ∀ v, T (J₁ v) = JF (T v))
    (h : o ⟨T, hT⟩ = p1ohDet h₁ hF (hC T hT) hc) : IsComplexOrientation o h₁ hF := fun T' hT' hc' => by
  let C' : Set (V →L[ℝ] F) := {S | S ∈ C ∧ ∀ v, S (J₁ v) = JF (S v)}
  have hC' : Convex ℝ C' := fun S hS S' hS' a b ha hb hab => ⟨hCc hS.1 hS'.1 ha hb hab, fun v => by
    simp only [_root_.add_apply, _root_.smul_apply, hS.2, hS'.2, map_add, map_smul]⟩
  have key := orientation_iff_of_convex (C₂ := C') (h₂ := fun S hS => hC S hS.1) o
    (p1ordLineOri h₁ hF C' (fun S hS => hC S hS.1) fun S hS => hS.2) hC' (fun S hS => hS.1) subset_rfl
    (S := T) (T := T') ⟨hT, hc⟩ ⟨hT', hc'⟩
  exact key.1 h

include h₁ hF in
/-- **A complex linear operator in the class**: if `T₀ + J T₀ J₁` is compact, then `½ (T₀ - J T₀ J₁)` differs from `T₀` by a
compact operator. -/
theorem exists_complexLinear_mem {T₀ : V →L[ℝ] F} (h : IsCompactOperator (T₀ + JF ∘L T₀ ∘L J₁)) :
    ∃ T ∈ compactClass T₀, ∀ v, T (J₁ v) = JF (T v) := by
  refine ⟨T₀ + (-(1 / 2 : ℝ)) • (T₀ + JF ∘L T₀ ∘L J₁), add_mem_compactClass (self_mem_compactClass T₀)
    (IsCompactOperator.smul h _), fun v => ?_⟩
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, h₁, hF, map_neg]
  module

/-- The class has complex linear operators for `J₂` if it has some for `J₁`, and `J₁ = J₂` on a subspace of finite codimension. -/
theorem isCompactOperator_conj {T₀ : V →L[ℝ] F} {Z : Submodule ℝ V} [FiniteDimensional ℝ (V ⧸ Z)] (hZ : ∀ v ∈ Z, J₁ v = J₂ v)
    (h : IsCompactOperator (T₀ + JF ∘L T₀ ∘L J₁)) : IsCompactOperator (T₀ + JF ∘L T₀ ∘L J₂) := by
  have h1 : IsCompactOperator (JF ∘L T₀ ∘L (J₂ - J₁)) :=
    isCompactOperator_of_eq_zero _ (Z := Z) fun v hv => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply, hZ v hv, sub_self,
        map_zero, map_zero]
  have h2 : T₀ + JF ∘L T₀ ∘L J₂ = (T₀ + JF ∘L T₀ ∘L J₁) + JF ∘L T₀ ∘L (J₂ - J₁) :=
    ContinuousLinearMap.ext fun v => by
      simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
  rw [h2]; exact IsCompactOperator.add h h1

/-- An operator in the class which is complex linear for both structures. -/
private lemma exists_common_compactClass (h₁ : ∀ v, J₁ (J₁ v) = -v) (h₂ : ∀ v, J₂ (J₂ v) = -v) {T₀ : V →L[ℝ] F}
    {Z : Submodule ℝ V} [FiniteDimensional ℝ (V ⧸ Z)] (hZ₁ : ∀ v ∈ Z, J₁ v ∈ Z) (hZ₂ : ∀ v ∈ Z, J₂ v ∈ Z)
    (hZ : ∀ v ∈ Z, J₁ v = J₂ v) {T₁ : V →L[ℝ] F} (hT₁ : T₁ ∈ compactClass T₀) (hc₁ : ∀ v, T₁ (J₁ v) = JF (T₁ v)) :
    ∃ D ∈ compactClass T₀, (∀ v, D (J₁ v) = JF (D v)) ∧ (∀ v, D (J₂ v) = JF (D v)) ∧
      LinearMap.ker (D : V →ₗ[ℝ] F) ⊔ Z = ⊤ := by
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl Z
  have hRf : FiniteDimensional ℝ R := LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl Z R hR)
  have hRZ : R ⊔ Z = ⊤ := by rw [sup_comm]; exact hR.sup_eq_top
  obtain ⟨Y, π₁, hY, hRY, -, hY1, hY2, a1, a2, a3⟩ :=
    exists_complexProjection h₁ h₂ hZ₁ hZ₂ hZ R hRZ (S := ⊤) le_top (fun _ _ => trivial) fun _ _ => trivial
  have hYZ : ∀ v : V, ∃ y ∈ Y, ∃ z ∈ Z, y + z = v := fun v => by
    obtain ⟨r, hr, z, hz, e⟩ := Submodule.mem_sup.1 (hRZ ▸ Submodule.mem_top (x := v))
    exact ⟨r, hRY hr, z, hz, e⟩
  have hfr : FiniteDimensional ℝ (LinearMap.range ((T₁.comp π₁ : V →L[ℝ] F) : V →ₗ[ℝ] F)) := by
    refine Submodule.finiteDimensional_of_le (S₂ := Y.map (T₁ : V →ₗ[ℝ] F)) ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨π₁ v, a1 v, rfl⟩
  have hK : IsCompactOperator (T₁.comp π₁ : V →L[ℝ] F) := isCompactOperator_of_finiteDimensional_range _
  obtain ⟨D, hD⟩ : ∃ D : V →L[ℝ] F, D = T₁ + (-1 : ℝ) • T₁.comp π₁ := ⟨_, rfl⟩
  have hDm : D ∈ compactClass T₀ := by
    rw [hD]; exact add_mem_compactClass hT₁ (IsCompactOperator.smul hK (-1 : ℝ))
  have hDa : ∀ v, D v = T₁ (v - π₁ v) := fun v => by
    simp only [hD, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_sub]
    module
  have hD0 : ∀ y ∈ Y, D y = 0 := fun y hy => by rw [hDa, a2 y hy, sub_self, map_zero]
  have hDJ : ∀ v, D (J₁ v) = JF (D v) := fun v => by rw [hDa, hDa, a3, ← map_sub, hc₁]
  refine ⟨D, hDm, hDJ, fun v => ?_, eq_top_iff.2 fun v _ => ?_⟩
  · obtain ⟨y, hy, z, hz, rfl⟩ := hYZ v
    rw [map_add, map_add, map_add, map_add, hD0 y hy, hD0 _ (hY2 y hy), ← hZ z hz, hDJ, map_zero]
  · obtain ⟨y, hy, z, hz, rfl⟩ := hYZ v
    exact Submodule.add_mem_sup (LinearMap.mem_ker.2 (hD0 y hy)) hz

/-- **The complex orientations for two structures.**  Let `J₁`, `J₂` agree on an invariant subspace `Z` of finite codimension and define
the same orientation of `V / Z`.  An orientation of `DET` over the class of `T₀` which is complex for `J₁` is complex for `J₂`, if the class
has an operator which is complex linear for `J₁`. -/
theorem IsComplexOrientation.of_quotient {T₀ : V →L[ℝ] F} {hC : ∀ T ∈ compactClass T₀, T.IsFredholm} {Z : Submodule ℝ V}
    [FiniteDimensional ℝ (V ⧸ Z)] (hZ₁ : ∀ v ∈ Z, J₁ v ∈ Z) (hZ₂ : ∀ v ∈ Z, J₂ v ∈ Z) (hZ : ∀ v ∈ Z, J₁ v = J₂ v)
    (hq : p1orcRay (quotJ (J₁ : V →ₗ[ℝ] V) Z hZ₁) (quotJ_sq (p1ord_sq h₁) Z hZ₁) =
      p1orcRay (quotJ (J₂ : V →ₗ[ℝ] V) Z hZ₂) (quotJ_sq (p1ord_sq h₂) Z hZ₂))
    {o : LineOrientation (DetOn (compactClass T₀) hC)} (hex : ∃ T ∈ compactClass T₀, ∀ v, T (J₁ v) = JF (T v))
    (h : IsComplexOrientation o h₁ hF) : IsComplexOrientation o h₂ hF := by
  obtain ⟨T₁, hT₁, hc₁⟩ := hex
  obtain ⟨D, hD, hDJ, hDJ', hker⟩ := exists_common_compactClass h₁ h₂ hZ₁ hZ₂ hZ hT₁ hc₁
  have hDF := hC D hD
  have e2 : p1ohDet h₁ hF hDF hDJ = p1ohDet h₂ hF hDF hDJ' := by
    have := hDF.finite_ker
    have : FiniteDimensional ℝ (F ⧸ LinearMap.range (D : V →ₗ[ℝ] F)) := hDF.finite_coker
    exact p1orcDet_eq_of_quotient (p1ord_sq h₁) (p1ord_sq h₂) (p1ord_sq hF) (D : V →ₗ[ℝ] F) hDJ hDJ' hZ₁ hZ₂ hZ hker hq
  exact .of_apply h₂ hF (convex_compactClass T₀) hD hDJ' ((h D hD hDJ).trans e2)

/-- There is an orientation of `DET` over the class with a given value at one operator. -/
theorem exists_orientation_compactClass {T₀ : V →L[ℝ] F} (hC : ∀ T ∈ compactClass T₀, T.IsFredholm) {T : V →L[ℝ] F}
    (hT : T ∈ compactClass T₀) (r : Module.Ray ℝ (fredholmDet T)) :
    ∃ o : LineOrientation (DetOn (compactClass T₀) hC), o ⟨T, hT⟩ = r := by
  have : ContractibleSpace (compactClass T₀) := (convex_compactClass T₀).contractibleSpace ⟨_, hT⟩
  have : LocallyPathConnectedSpace (compactClass T₀) := (convex_compactClass T₀).locallyPathConnectedSpace
  exact exists_lineOrientation_apply_eq (L := DetOn (compactClass T₀) hC) ⟨T, hT⟩ r

/-- Two orientations of `DET` over the class which agree at one operator are equal. -/
theorem orientation_compactClass_unique {T₀ : V →L[ℝ] F} {hC : ∀ T ∈ compactClass T₀, T.IsFredholm}
    {o o' : LineOrientation (DetOn (compactClass T₀) hC)} {T : V →L[ℝ] F} (hT : T ∈ compactClass T₀)
    (h : o ⟨T, hT⟩ = o' ⟨T, hT⟩) : o = o' := by
  have : PreconnectedSpace (compactClass T₀) :=
    Subtype.preconnectedSpace (convex_compactClass T₀).isPreconnected
  exact LineOrientation.eq_of_apply_eq ⟨T, hT⟩ h

end Compact

/-! ## 2. The complex value read in a chart with full fibres -/

namespace ComplexField

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {c : StrongBundleChart PX P} {f : X → Y} {S : Set (c.φ.model.E 0)} (D : ComplexField c f S)
  (hc : B.IsChart c) {y : X} (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet) (hyS : c.φ y ∈ S)

include hy hs in
lemma toBase_z_smooth : c.φ.model.E.toBase 1 (p1okZ c hy hs) ∈ c.φ.model.E.smooth := by
  have h : c.φ y ∈ c.φ.model.E.smooth := (MPolyfold.mem_smoothSet_iff c.isChart hy).1 hs
  have e : c.φ.model.E.toBase 1 (p1okZ c hy hs) = c.φ y := p1okZ_spec c hy hs
  exact e ▸ h

include hyS in
/-- The complex linear part of the linearization differs from it by a compact operator. -/
theorem lin_mem_compactClass : D.lin (p1okZ c hy hs) ∈
    compactClass (scDeriv c.U (c.principal f ∘ r c.R) (p1okZ c hy hs)) := by
  obtain ⟨A, hA⟩ := D.plus _ (z_mem hy hs hyS) (toBase_z_smooth hy hs)
  have h1 : IsCompactOperator (c.F.toBase 1 ∘L A 0) := (ScBanach.toBase_succ_isCompactOperator c.F 0).comp_clm (A 0)
  have h2 : D.lin (p1okZ c hy hs) = scDeriv c.U (c.principal f ∘ r c.R) (p1okZ c hy hs) +
      (-(1 / 2 : ℝ)) • (c.F.toBase 1 ∘L A 0) := ContinuousLinearMap.ext fun v => by
    have h3 : (c.F.toBase 1 ∘L A 0) v = _ := hA v
    rw [_root_.add_apply, _root_.smul_apply, h3]
    simp only [lin, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply]
    module
  rw [h2]
  exact add_mem_compactClass (self_mem_compactClass _) (IsCompactOperator.smul h1 _)

include D hc hyS in
/-- The linearization at a smooth point is a Fredholm operator. -/
theorem isFredholm_scDeriv (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) :
    (scDeriv c.U (c.principal f ∘ r c.R) (p1okZ c hy hs)).IsFredholm := by
  have h1 : (D.lin (p1okZ c hy hs)).IsFredholm :=
    isFredholm_of_full (chartPtOf c hc hy hs) D.full hf (D.lin_mem hc hy hs hf hsec hyS) fun _ => rfl
  have h2 : IsCompactOperator (scDeriv c.U (c.principal f ∘ r c.R) (p1okZ c hy hs) - D.lin (p1okZ c hy hs)) := by
    have h := IsCompactOperator.neg (D.lin_mem_compactClass hy hs hyS)
    rwa [← neg_sub]
  have := isFredholm_add_isCompactOperator h1 h2
  rwa [add_sub_cancel] at this

/-- The tangent space `T_yX` is `E₀` in the chart. -/
def tangentEquiv : c.φ.model.E 0 ≃L[ℝ] ↥(chartPtOf c hc hy hs).T := (fullT (chartPtOf c hc hy hs) D.full).symm

/-- The fibre over `y` is `F₀` in the chart. -/
def fibreEquiv : c.F 0 ≃L[ℝ] ↥(chartPtOf c hc hy hs).K := (fullK (chartPtOf c hc hy hs) D.full).symm

/-- An operator `T_yX → Y_y`, read in the chart as an operator `E₀ → F₀`. -/
def readOp (T : ↥(chartPtOf c hc hy hs).T →L[ℝ] ↥(chartPtOf c hc hy hs).K) : c.φ.model.E 0 →L[ℝ] c.F 0 :=
  ((D.fibreEquiv hc hy hs).symm : ↥(chartPtOf c hc hy hs).K →L[ℝ] c.F 0) ∘L T ∘L
    (D.tangentEquiv hc hy hs : c.φ.model.E 0 →L[ℝ] ↥(chartPtOf c hc hy hs).T)

/-- An operator of `E₀` as an operator of `T_yX`. -/
def onTangent (J' : c.φ.model.E 0 →L[ℝ] c.φ.model.E 0) : ↥(chartPtOf c hc hy hs).T →L[ℝ] ↥(chartPtOf c hc hy hs).T :=
  p1okRT (chartPtOf c hc hy hs) (p1ol_full_pT (chartPtOf c hc hy hs) D.full) J'

/-- An operator of `F₀` as an operator of the fibre over `y`. -/
def onFibre (I' : c.F 0 →L[ℝ] c.F 0) : ↥(chartPtOf c hc hy hs).K →L[ℝ] ↥(chartPtOf c hc hy hs).K :=
  p1okRK (chartPtOf c hc hy hs) (p1ol_full_pK (chartPtOf c hc hy hs) D.full) I'

lemma onTangent_sq {J' : c.φ.model.E 0 →L[ℝ] c.φ.model.E 0} (h : ∀ v, J' (J' v) = -v) (v) :
    D.onTangent hc hy hs J' (D.onTangent hc hy hs J' v) = -v := p1okRT_sq _ _ h v

lemma onFibre_sq {I' : c.F 0 →L[ℝ] c.F 0} (h : ∀ v, I' (I' v) = -v) (v) :
    D.onFibre hc hy hs I' (D.onFibre hc hy hs I' v) = -v := p1okRK_sq _ _ h v

include hyS in
/-- The members of `Lin(f, y)`, read as operators `E₀ → F₀`, belong to the class of the linearization. -/
theorem linSet_subset_compactClass (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
    {T₀ : c.φ.model.E 0 →L[ℝ] c.F 0} (hT₀ : scDeriv c.U (c.principal f ∘ r c.R) (p1okZ c hy hs) = T₀) :
    ∀ S' ∈ (chartPtOf c hc hy hs).linSet f, D.readOp hc hy hs S' ∈ compactClass T₀ := fun S' hS' => by
  subst hT₀
  have h1 := (isScPlusOp_sub_of_mem_linSet _ hf hS' (D.lin_mem hc hy hs hf hsec hyS)).isCompactOperator
  have h2 := isCompactOperator_comp_comp h1 (D.tangentEquiv hc hy hs : c.φ.model.E 0 →L[ℝ] ↥(chartPtOf c hc hy hs).T)
    ((D.fibreEquiv hc hy hs).symm : ↥(chartPtOf c hc hy hs).K →L[ℝ] c.F 0)
  have h3 := add_mem_compactClass (D.lin_mem_compactClass hy hs hyS) h2
  convert h3 using 1
  refine ContinuousLinearMap.ext fun v => ?_
  let w : c.F 0 := (S' (D.tangentEquiv hc hy hs v)).1
  change w = D.lin (p1okZ c hy hs) v + (w - D.lin (p1okZ c hy hs) v)
  rw [add_sub_cancel]

/-- **The orientation is the complex one at `y` if and only if it is, read in the chart, the orientation `θ` of `DET` over the class
`{Df(z) + K | K compact}`** which has the complex value. -/
theorem isComplexAt_iff_eq_conj (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
    {T₀ : c.φ.model.E 0 →L[ℝ] c.F 0} (hT₀ : scDeriv c.U (c.principal f ∘ r c.R) (p1okZ c hy hs) = T₀)
    {hC : ∀ T ∈ compactClass T₀, T.IsFredholm} (θ : LineOrientation (DetOn (compactClass T₀) hC))
    (hθ : IsComplexOrientation θ (D.J_sq _ (z_mem hy hs hyS)) (D.I_sq _ (z_mem hy hs hyS)))
    (o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf x hx) :
    D.IsComplexAt hc hy hs hf hsec hyS o ↔ toChartOr hf hs c hc hy (o y hs) =
      θ.conj (hC' := (chartPtOf c hc hy hs).isFredholm_of_mem_linSet hf) (D.tangentEquiv hc hy hs)
        (D.fibreEquiv hc hy hs) (D.linSet_subset_compactClass hc hy hs hyS hf hsec hT₀) := by
  have hm : D.lin (p1okZ c hy hs) ∈ compactClass T₀ := hT₀ ▸ D.lin_mem_compactClass hy hs hyS
  have key : θ.conj (hC' := (chartPtOf c hc hy hs).isFredholm_of_mem_linSet hf) (D.tangentEquiv hc hy hs)
        (D.fibreEquiv hc hy hs) (D.linSet_subset_compactClass hc hy hs hyS hf hsec hT₀) =
      p1ohOr (chartPtOf c hc hy hs) hf (D.JT_sq hc hy hs hyS) (D.JK_sq hc hy hs hyS) (D.ex hc hy hs hf hsec hyS) := by
    refine (p1ohOr_eq_iff (chartPtOf c hc hy hs) hf (D.JT_sq hc hy hs hyS) (D.JK_sq hc hy hs hyS) (D.ex hc hy hs hf hsec hyS)
      (D.lin_mem hc hy hs hf hsec hyS) (fun v => Subtype.ext (D.lin_J (z_mem hy hs hyS) v.1)) _).2 ?_
    exact p1oh_conj_value (D.J_sq _ (z_mem hy hs hyS)) (D.I_sq _ (z_mem hy hs hyS)) (D.JT_sq hc hy hs hyS)
      (D.JK_sq hc hy hs hyS) _ θ hm (D.lin_mem hc hy hs hf hsec hyS) (D.lin_J (z_mem hy hs hyS))
      (fun v => Subtype.ext (D.lin_J (z_mem hy hs hyS) v.1)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (hθ _ hm (D.lin_J (z_mem hy hs hyS)))
  rw [key]; exact Iff.rfl

/-- **The conjugated orientation.**  Let `J'`, `I'` be complex structures of `E₀` and `F₀`.  If `θ` is complex for them, then the orientation of
`DET(f, y)` given by `θ` is complex for the corresponding structures of `T_yX` and of the fibre. -/
theorem isComplexOrientation_conj (hf : B.IsScFredholmSection f)
    {C : Set (c.φ.model.E 0 →L[ℝ] c.F 0)} {hC : ∀ T ∈ C, T.IsFredholm} {θ : LineOrientation (DetOn C hC)}
    (hmem : ∀ S' ∈ (chartPtOf c hc hy hs).linSet f, D.readOp hc hy hs S' ∈ C)
    {J' : c.φ.model.E 0 →L[ℝ] c.φ.model.E 0} {I' : c.F 0 →L[ℝ] c.F 0} (hJ' : ∀ v, J' (J' v) = -v) (hI' : ∀ v, I' (I' v) = -v)
    (hθ : IsComplexOrientation θ hJ' hI') :
    IsComplexOrientation (θ.conj (hC' := (chartPtOf c hc hy hs).isFredholm_of_mem_linSet hf) (D.tangentEquiv hc hy hs)
      (D.fibreEquiv hc hy hs) hmem) (D.onTangent_sq hc hy hs hJ') (D.onFibre_sq hc hy hs hI') := fun T hT hTJ => by
  have hMJ : ∀ v, D.readOp hc hy hs T (J' v) = I' (D.readOp hc hy hs T v) :=
    fun v => congrArg Subtype.val (hTJ (D.tangentEquiv hc hy hs v))
  exact p1oh_conj_value hJ' hI' (D.onTangent_sq hc hy hs hJ') (D.onFibre_sq hc hy hs hI') hmem θ (hmem T hT) hT hMJ hTJ
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hθ _ (hmem T hT) hMJ)

end ComplexField


/-! ## 3. The orientation `o_{L_q}` at a parameter -/

namespace GoodData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)
  {J : AlmostComplexStructure E Q} {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J)

/-- **The class of the linearization at `z`**: the operators `D f̂(z) + K` with `K` compact, on the tangent space `ℂ^nodes ⊕ E ⊕ H³_H` of the
chart.  The operator `L_q` of (5.90) and (5.91), read in the chart, is one of them (`isCompactOperator_scDeriv_sub`). -/
abbrev crClass (z : D.ParSp 1) : Set (D.ParSp 0 →L[ℝ] D.Fu J 0) := compactClass (scDeriv D.fillDom (fill hβ hU) z)

variable [IsEmpty α.dom.nodes] (hR : D.IsWithinExpRadius) (hJ : IsTame om J) {z : D.ParSp 1}
  (hz : D.ParSp.toBase 1 z ∈ D.orientedSet hJ) (hs : D.ParSp.toBase 1 z ∈ D.ParSp.smooth)

include hR hz hs in
/-- `D f̂(z) + J ∘ D f̂(z) ∘ J_p` is compact. -/
lemma isCompactOperator_tangentJ : IsCompactOperator (scDeriv D.fillDom (fill hβ hU) z +
    D.centre.jForm (D.isMatched_JJ J) 0 ∘L scDeriv D.fillDom (fill hβ hU) z ∘L D.tangentJ hJ (D.ParSp.toBase 1 z)) := by
  obtain ⟨S, hS⟩ := D.exists_scPlus_tangentField hβ hU (D.partJ (D.constrJ hJ)) hR (D.orientedSet_subset hJ hz) hs
  have h := S.isCompactOperator 0
  have e : S.toScOperator 0 = scDeriv D.fillDom (fill hβ hU) z +
      D.centre.jForm (D.isMatched_JJ J) 0 ∘L scDeriv D.fillDom (fill hβ hU) z ∘L D.tangentJ hJ (D.ParSp.toBase 1 z) :=
    ContinuousLinearMap.ext hS
  rwa [e] at h

private lemma finiteDimensional_quot_ker {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (q : V →ₗ[ℝ] W) {Z : Submodule ℝ V} (h : Z = LinearMap.ker q) : FiniteDimensional ℝ (V ⧸ Z) := by
  subst h; exact LinearEquiv.finiteDimensional q.quotKerEquivRange.symm

omit [IsEmpty α.dom.nodes] in
lemma finiteDimensional_quot_finiteKer : FiniteDimensional ℝ (D.ParSp 0 ⧸ D.finiteKer) := by
  have : FiniteDimensional ℝ D.family.𝔡.E := FiniteDimensional.complexToReal _
  exact finiteDimensional_quot_ker (D.finitePart : D.ParSp 0 →ₗ[ℝ] (α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues) rfl

include hU hR hz in
/-- `J_p² = -1`. -/
lemma tangentJ_sq_apply (v : D.ParSp 0) :
    D.tangentJ hJ (D.ParSp.toBase 1 z) (D.tangentJ hJ (D.ParSp.toBase 1 z) v) = -v :=
  D.tangentField_sq hU _ hR (D.partJ_sq (D.constrJ_sq hJ)) (D.orientedSet_subset hJ hz) v

variable (C : D.PosConstraints J (D.ParSp.toBase 1 z)) (N : D.XiSubspace (D.ParSp.toBase 1 z))

include hR hs in
/-- **The class has operators which are complex linear for `J_{H'}`.** -/
theorem exists_mem_crClass_complexLinear : ∃ T ∈ D.crClass hβ hU z,
    ∀ v, T (C.tangentJ hJ hz N v) = D.centre.jForm (D.isMatched_JJ J) 0 (T v) := by
  have := D.finiteDimensional_quot_finiteKer
  refine exists_complexLinear_mem (C.tangentJ_sq hJ hz hU hR N) (D.centre.jForm_sq _) ?_
  exact isCompactOperator_conj (Z := D.finiteKer)
    (fun v hv => (C.tangentJ_eq_of_ker hJ hz hU hR N ((D.mem_finiteKer v).1 hv)).symm)
    (D.isCompactOperator_tangentJ hβ hU hR hJ hz hs)

variable (hF : (scDeriv D.fillDom (fill hβ hU) z).IsFredholm)

include hs in
/-- An orientation of `DET` over the class is complex for `J_p` if and only if it is complex for `J_{H'}`. -/
theorem isComplexOrientation_tangentJ_iff
    (o : LineOrientation (DetOn (D.crClass hβ hU z) (isFredholm_of_mem_compactClass hF))) :
    IsComplexOrientation o (D.tangentJ_sq_apply hU hR hJ hz) (D.centre.jForm_sq (D.isMatched_JJ J)) ↔
      IsComplexOrientation o (C.tangentJ_sq hJ hz hU hR N) (D.centre.jForm_sq (D.isMatched_JJ J)) := by
  have := D.finiteDimensional_quot_finiteKer
  have : FiniteDimensional ℝ D.family.𝔡.E := FiniteDimensional.complexToReal _
  have hZZ : ∀ v ∈ D.finiteKer, D.tangentJ hJ (D.ParSp.toBase 1 z) v = C.tangentJ hJ hz N v :=
    fun v hv => (C.tangentJ_eq_of_ker hJ hz hU hR N ((D.mem_finiteKer v).1 hv)).symm
  have e1 : ∀ v, D.finitePart (D.tangentJ hJ (D.ParSp.toBase 1 z) v) = D.partJ (D.constrJ hJ) (D.finitePart v) :=
    fun v => D.finitePart_tangentField hU _ hR (D.orientedSet_subset hJ hz) v
  have e2 := C.finitePart_tangentJ hJ hz hU hR N
  have hZ₁ : ∀ v ∈ D.finiteKer, D.tangentJ hJ (D.ParSp.toBase 1 z) v ∈ D.finiteKer := fun v hv => by
    rw [mem_finiteKer] at hv ⊢
    rw [e1, hv, map_zero]
  have hZ₂ : ∀ v ∈ D.finiteKer, C.tangentJ hJ hz N v ∈ D.finiteKer := fun v hv => hZZ v hv ▸ hZ₁ v hv
  have hq := quotRay_eq_of_surjective (p1ord_sq (C.tangentJ_sq hJ hz hU hR N))
    (p1ord_sq (D.tangentJ_sq_apply hU hR hJ hz)) (D.partJ_sq (C.chartJ_sq hJ hz)) (D.partJ_sq (D.constrJ_sq hJ))
    (C.preservesRay_partJ hJ hz) (q := (D.finitePart : D.ParSp 0 →ₗ[ℝ] _)) D.surjective_finitePart e2 e1 (Z := D.finiteKer) rfl
    hZ₂ hZ₁
  exact ⟨.of_quotient _ _ _ hZ₁ hZ₂ hZZ hq.symm (exists_complexLinear_mem (D.tangentJ_sq_apply hU hR hJ hz) (D.centre.jForm_sq _)
      (D.isCompactOperator_tangentJ hβ hU hR hJ hz hs)),
    .of_quotient _ _ _ hZ₂ hZ₁ (fun v hv => (hZZ v hv).symm) hq (D.exists_mem_crClass_complexLinear hβ hU hR hJ hz hs C N)⟩

include hs in
/-- **The orientation `o_{L_q}`** (Propositions 5.45 and 5.54, and (5.88)–(5.91)).  Let `z` be a smooth parameter over a surface without nodes, and
suppose that there are constraints `H'` which are invariant under `J` and such that the isomorphisms `H'_z ⊕ T_z S → T_{w(z)}Q` preserve the
orientations.  Then there is exactly one orientation of `DET` over the operators `D f̂(z) + K` which for all such constraints `C` and all
`(Ξ, ∅)`-subspaces `N` is complex (`IsComplexOrientation`): it is the complex orientation of `det T` for all operators `T` in the class which
are complex linear for `J_{H'}` and `ξ ↦ J ξ`. -/
theorem existsUnique_memoirOr (hne : Nonempty (D.PosConstraints J (D.ParSp.toBase 1 z))) :
    ∃! o : LineOrientation (DetOn (D.crClass hβ hU z) (isFredholm_of_mem_compactClass hF)),
      ∀ (C : D.PosConstraints J (D.ParSp.toBase 1 z)) (N : D.XiSubspace (D.ParSp.toBase 1 z)),
        IsComplexOrientation o (C.tangentJ_sq hJ hz hU hR N) (D.centre.jForm_sq (D.isMatched_JJ J)) := by
  obtain ⟨T₀, hT₀, hc₀⟩ := exists_complexLinear_mem (D.tangentJ_sq_apply hU hR hJ hz) (D.centre.jForm_sq (D.isMatched_JJ J))
    (D.isCompactOperator_tangentJ hβ hU hR hJ hz hs)
  obtain ⟨o, ho⟩ := exists_orientation_compactClass (isFredholm_of_mem_compactClass hF) hT₀
    (p1ohDet (D.tangentJ_sq_apply hU hR hJ hz) (D.centre.jForm_sq _) (isFredholm_of_mem_compactClass hF T₀ hT₀) hc₀)
  have ho' : ∀ (C : D.PosConstraints J (D.ParSp.toBase 1 z)) (N : D.XiSubspace (D.ParSp.toBase 1 z)),
      IsComplexOrientation o (C.tangentJ_sq hJ hz hU hR N) (D.centre.jForm_sq (D.isMatched_JJ J)) := fun C N =>
    (D.isComplexOrientation_tangentJ_iff hβ hU hR hJ hz hs C N hF o).1 (.of_apply _ _ (convex_compactClass _) hT₀ hc₀ ho)
  refine ⟨o, ho', fun o' h' => ?_⟩
  obtain ⟨C⟩ := hne
  obtain ⟨N⟩ := D.nonempty_xiSubspace (D.isUnit_dex_constr hU hR (D.orientedSet_subset hJ hz))
  obtain ⟨T, hT, hc⟩ := D.exists_mem_crClass_complexLinear hβ hU hR hJ hz hs C N
  exact orientation_compactClass_unique hT ((h' C N T hT hc).trans (ho' C N T hT hc).symm)

/-- **The orientation `o_{L_q}`** of `DET` over the class of the linearization: the one of `existsUnique_memoirOr`. -/
def memoirOr (hne : Nonempty (D.PosConstraints J (D.ParSp.toBase 1 z))) :
    LineOrientation (DetOn (D.crClass hβ hU z) (isFredholm_of_mem_compactClass hF)) :=
  (D.existsUnique_memoirOr hβ hU hR hJ hz hs hF hne).choose

/-- `o_{L_q}` is the complex orientation at the complex linear operators, for all constraints `C` and all `N`. -/
theorem isComplexOrientation_memoirOr (hne : Nonempty (D.PosConstraints J (D.ParSp.toBase 1 z))) :
    IsComplexOrientation (D.memoirOr hβ hU hR hJ hz hs hF hne) (C.tangentJ_sq hJ hz hU hR N)
      (D.centre.jForm_sq (D.isMatched_JJ J)) :=
  (D.existsUnique_memoirOr hβ hU hR hJ hz hs hF hne).choose_spec.1 C N

/-- One choice of `C` and `N` determines `o_{L_q}`. -/
theorem eq_memoirOr (hne : Nonempty (D.PosConstraints J (D.ParSp.toBase 1 z)))
    {o : LineOrientation (DetOn (D.crClass hβ hU z) (isFredholm_of_mem_compactClass hF))}
    (h : IsComplexOrientation o (C.tangentJ_sq hJ hz hU hR N) (D.centre.jForm_sq (D.isMatched_JJ J))) :
    o = D.memoirOr hβ hU hR hJ hz hs hF hne := by
  obtain ⟨T, hT, hc⟩ := D.exists_mem_crClass_complexLinear hβ hU hR hJ hz hs C N
  exact orientation_compactClass_unique hT
    ((h T hT hc).trans (D.isComplexOrientation_memoirOr hβ hU hR hJ hz hs C N hF hne T hT hc).symm)

/-- `o_{L_q}` is also the complex orientation for the structure `J_p` of the chart. -/
theorem isComplexOrientation_memoirOr_tangentJ (hne : Nonempty (D.PosConstraints J (D.ParSp.toBase 1 z))) :
    IsComplexOrientation (D.memoirOr hβ hU hR hJ hz hs hF hne) (D.tangentJ_sq_apply hU hR hJ hz)
      (D.centre.jForm_sq (D.isMatched_JJ J)) := by
  obtain ⟨C⟩ := hne
  obtain ⟨N⟩ := D.nonempty_xiSubspace (D.isUnit_dex_constr hU hR (D.orientedSet_subset hJ hz))
  exact (D.isComplexOrientation_tangentJ_iff hβ hU hR hJ hz hs C N hF _).2
    (D.isComplexOrientation_memoirOr hβ hU hR hJ hz hs C N hF ⟨C⟩)

end GoodData

/-! ## 4. The orientation of the Cauchy–Riemann section in the charts -/

section TypeOrientation

open GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) (hJ : IsTame om J)
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) [Nontrivial E]
  (i : OrientedIndex h0 h1 g c hm A) {x : (typeModel h0 h1 g c hm A hcov hs).Obj}
  (hx : x ∈ (typeModelChart h0 h1 g c hm A hcov hs i.1).φ.source)
  (hxs : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet)
  (hS : (typeModelChart h0 h1 g c hm A hcov hs i.1).φ x ∈ typeOrientedSet h0 h1 g c hm A i.1 hJ)

/-- The parameter `q` of the object `x` in the chart of the family `i`, on level `1`. -/
def typeParam : (A i.1.1).D.ParSp 1 := p1okZ (typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs

lemma toBase_typeParam : (A i.1.1).D.ParSp.toBase 1 (typeParam h0 h1 g c hm A hcov hs i hx hxs) =
    (typeModelChart h0 h1 g c hm A hcov hs i.1).φ x := p1okZ_spec (typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs

include hS in
lemma typeParam_mem : (A i.1.1).D.ParSp.toBase 1 (typeParam h0 h1 g c hm A hcov hs i hx hxs) ∈ (A i.1.1).D.orientedSet hJ :=
  (toBase_typeParam h0 h1 g c hm A hcov hs i hx hxs).symm ▸ hS.2

lemma typeParam_smooth : (A i.1.1).D.ParSp.toBase 1 (typeParam h0 h1 g c hm A hcov hs i hx hxs) ∈ (A i.1.1).D.ParSp.smooth :=
  ComplexField.toBase_z_smooth (c := typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs

include hS hest in
lemma scDeriv_typeParam : scDeriv (typeModelChart h0 h1 g c hm A hcov hs i.1).U
      ((typeModelChart h0 h1 g c hm A hcov hs i.1).principal (typeDbar h0 h1 g c hm A hcov hs) ∘
        r (typeModelChart h0 h1 g c hm A hcov hs i.1).R) (p1okZ (typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs) =
      scDeriv (A i.1.1).D.fillDom (fill (A i.1.1).hβ (A i.1.1).short) (typeParam h0 h1 g c hm A hcov hs i hx hxs) := by
  refine scDeriv_typeModelChart h0 h1 g c hm A hcov hs i.1 (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth
    (p := typeParam h0 h1 g c hm A hcov hs i hx hxs) ?_
  rw [toBase_typeParam]
  exact (typeModelChart_U h0 h1 g c hm A hcov hs i.1).ge hS.1

include hS hest in
/-- The linearization `D f̂(q)` is Fredholm. -/
theorem isFredholm_typeParam : (scDeriv (A i.1.1).D.fillDom (fill (A i.1.1).hβ (A i.1.1).short)
    (typeParam h0 h1 g c hm A hcov hs i hx hxs)).IsFredholm := by
  have h := (typeComplexField h0 h1 g c hm A hcov hs i.1 hJ
    (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth).isFredholm_scDeriv
      (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs hS (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2
      (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough
  exact (scDeriv_typeParam h0 h1 g c hm A hcov hs hJ hest i hx hxs hS) ▸ h

/-- **Constraints `H'` exist at the parameter of `x`**: complements `H'_z` of `W_z = im T_z w`, `z ∈ Σ`, which are invariant under `J` and
such that `H'_z ⊕ T_z S → T_{w(z)}Q` preserves the orientations.  It holds if `Σ` is a stab-set for `w`. -/
def HasConstraints : Prop :=
  Nonempty ((A i.1.1).D.PosConstraints J ((A i.1.1).D.ParSp.toBase 1 (typeParam h0 h1 g c hm A hcov hs i hx hxs)))

/-- **The structure `J_{H'}` of the tangent space `T_xX`**, for constraints `C` and a subspace `N` at the parameter of `x`. -/
def memoirJT (C : (A i.1.1).D.PosConstraints J ((A i.1.1).D.ParSp.toBase 1 (typeParam h0 h1 g c hm A hcov hs i hx hxs)))
    (N : (A i.1.1).D.XiSubspace ((A i.1.1).D.ParSp.toBase 1 (typeParam h0 h1 g c hm A hcov hs i hx hxs))) :
    ↥(chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i.1) (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs).T →L[ℝ]
      ↥(chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i.1) (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs).T :=
  p1okRT (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i.1) (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs)
    (p1ol_full_pT (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i.1) (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs)
      (p1olFull_typeModelChart h0 h1 g c hm A hcov hs i.1))
    (C.tangentJ hJ (typeParam_mem h0 h1 g c hm A hcov hs hJ i hx hxs hS) N)

/-- The structure `ξ ↦ J ξ` of the fibre over `x`. -/
def fibreJ :
    ↥(chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i.1) (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs).K →L[ℝ]
      ↥(chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i.1) (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs).K :=
  p1okRK (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i.1) (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs)
    (p1ol_full_pK (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i.1) (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs)
      (p1olFull_typeModelChart h0 h1 g c hm A hcov hs i.1))
    ((A i.1.1).D.centre.jForm ((A i.1.1).D.isMatched_JJ J) 0)

private lemma memoirJT_sq (C : (A i.1.1).D.PosConstraints J ((A i.1.1).D.ParSp.toBase 1 (typeParam h0 h1 g c hm A hcov hs i hx hxs)))
    (N : (A i.1.1).D.XiSubspace ((A i.1.1).D.ParSp.toBase 1 (typeParam h0 h1 g c hm A hcov hs i hx hxs))) (v) :
    memoirJT h0 h1 g c hm A hcov hs hJ i hx hxs hS C N (memoirJT h0 h1 g c hm A hcov hs hJ i hx hxs hS C N v) = -v :=
  p1okRT_sq _ _ (C.tangentJ_sq hJ (typeParam_mem h0 h1 g c hm A hcov hs hJ i hx hxs hS) (A i.1.1).short (A i.1.1).within N) v

private lemma fibreJ_sq (v) : fibreJ h0 h1 g c hm A hcov hs i hx hxs (fibreJ h0 h1 g c hm A hcov hs i hx hxs v) = -v :=
  p1okRK_sq _ _ ((A i.1.1).D.centre.jForm_sq _) v

/-- **The orientation `o_{L_q}` at `x`**, for the parameter `q` of `x` in the chart of the family `i`. -/
def typeMemoirOr (hne : HasConstraints h0 h1 g c hm A hcov hs i hx hxs) :
    LineOrientation (DetOn ((A i.1.1).D.crClass (A i.1.1).hβ (A i.1.1).short (typeParam h0 h1 g c hm A hcov hs i hx hxs))
      (isFredholm_of_mem_compactClass (isFredholm_typeParam h0 h1 g c hm A hcov hs hJ hest i hx hxs hS))) :=
  (A i.1.1).D.memoirOr (A i.1.1).hβ (A i.1.1).short (A i.1.1).within hJ (typeParam_mem h0 h1 g c hm A hcov hs hJ i hx hxs hS)
    (typeParam_smooth h0 h1 g c hm A hcov hs i hx hxs) (isFredholm_typeParam h0 h1 g c hm A hcov hs hJ hest i hx hxs hS) hne

/-- **The orientation of `DET(∂̄_J, x)` which the memoir defines**: `o_{L_q}`, restricted to the linearizations `Lin(∂̄_J, x)` of the section, which belong
to the class of `D f̂(q)`. -/
def memoirValue (hne : HasConstraints h0 h1 g c hm A hcov hs i hx hxs) :
    (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i.1) (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs).Or
      (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 :=
  (typeMemoirOr h0 h1 g c hm A hcov hs hJ hest i hx hxs hS hne).conj
    (hC' := (chartPtOf (typeModelChart h0 h1 g c hm A hcov hs i.1) (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx
      hxs).isFredholm_of_mem_linSet (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2)
    ((typeComplexField h0 h1 g c hm A hcov hs i.1 hJ (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth).tangentEquiv
      (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs)
    ((typeComplexField h0 h1 g c hm A hcov hs i.1 hJ (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth).fibreEquiv
      (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs)
    ((typeComplexField h0 h1 g c hm A hcov hs i.1 hJ
      (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth).linSet_subset_compactClass
        (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs hS (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2
        (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough
        (scDeriv_typeParam h0 h1 g c hm A hcov hs hJ hest i hx hxs hS))

/-- **The orientations with the memoir's values**: at every smooth object `x` over a surface without nodes in the chart of a family `i`,
whose parameter lies in `typeOrientedSet` and has constraints `H'`, the orientation is `o_{L_q}`. -/
def IsMemoirOrientation (o : ∀ x (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet),
    Orx (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx) : Prop :=
  ∀ (i : OrientedIndex h0 h1 g c hm A) x (hx : x ∈ (typeModelChart h0 h1 g c hm A hcov hs i.1).φ.source)
    (hxs : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet)
    (hS : (typeModelChart h0 h1 g c hm A hcov hs i.1).φ x ∈ typeOrientedSet h0 h1 g c hm A i.1 hJ)
    (hne : HasConstraints h0 h1 g c hm A hcov hs i hx hxs),
    toChartOr (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hxs (typeModelChart h0 h1 g c hm A hcov hs i.1)
      (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx (o x hxs) = memoirValue h0 h1 g c hm A hcov hs hJ hest i hx hxs hS hne

/-- **The values of an orientation in terms of complex orientations**: at every smooth object `x` as in `IsMemoirOrientation`, for all constraints
`C`, all subspaces `N`, and all linearizations `T ∈ Lin(∂̄_J, x)` which are complex linear for `J_{H'}` and `ξ ↦ J ξ`, the orientation of
`det T` is the complex one. -/
def HasMemoirValues (o : ∀ x (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet),
    Orx (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx) : Prop :=
  ∀ (i : OrientedIndex h0 h1 g c hm A) x (hx : x ∈ (typeModelChart h0 h1 g c hm A hcov hs i.1).φ.source)
    (hxs : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet)
    (hS : (typeModelChart h0 h1 g c hm A hcov hs i.1).φ x ∈ typeOrientedSet h0 h1 g c hm A i.1 hJ)
    (C : (A i.1.1).D.PosConstraints J ((A i.1.1).D.ParSp.toBase 1 (typeParam h0 h1 g c hm A hcov hs i hx hxs)))
    (N : (A i.1.1).D.XiSubspace ((A i.1.1).D.ParSp.toBase 1 (typeParam h0 h1 g c hm A hcov hs i hx hxs))),
    IsComplexOrientation (toChartOr (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hxs
        (typeModelChart h0 h1 g c hm A hcov hs i.1) (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx (o x hxs))
      (memoirJT_sq h0 h1 g c hm A hcov hs hJ i hx hxs hS C N) (fibreJ_sq h0 h1 g c hm A hcov hs i hx hxs)

/-- An orientation which is `o_{L_q}` at the maps on surfaces without nodes has the complex values. -/
theorem IsMemoirOrientation.hasMemoirValues {o : ∀ x (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet),
    Orx (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx}
    (h : IsMemoirOrientation h0 h1 g c hm A hcov hs hJ hest o) : HasMemoirValues h0 h1 g c hm A hcov hs hJ hest o :=
  fun i x hx hxs hS C N => by
  rw [h i x hx hxs hS ⟨C⟩]
  exact (typeComplexField h0 h1 g c hm A hcov hs i.1 hJ
    (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth).isComplexOrientation_conj
      (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 _
      (C.tangentJ_sq hJ (typeParam_mem h0 h1 g c hm A hcov hs hJ i hx hxs hS) (A i.1.1).short (A i.1.1).within N)
      ((A i.1.1).D.centre.jForm_sq _)
      ((A i.1.1).D.isComplexOrientation_memoirOr (A i.1.1).hβ (A i.1.1).short (A i.1.1).within hJ
        (typeParam_mem h0 h1 g c hm A hcov hs hJ i hx hxs hS) (typeParam_smooth h0 h1 g c hm A hcov hs i hx hxs) C N
        (isFredholm_typeParam h0 h1 g c hm A hcov hs hJ hest i hx hxs hS) ⟨C⟩)

variable (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
    ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
  (hA : CoversSmoothPart hJ A)

set_option maxHeartbeats 1600000 in -- the chart is unfolded several times
/-- **The orientation of `∂̄_J` has the memoir's values.** -/
theorem typeOrientation_isMemoirOrientation :
    IsMemoirOrientation h0 h1 g c hm A hcov hs hJ hest (typeOrientation h0 h1 g c hm A hcov hs hJ hTD hA hest).o :=
  fun i _ hx hxs hS hne => ((typeComplexField h0 h1 g c hm A hcov hs i.1 hJ
        (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth).isComplexAt_iff_eq_conj
          (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx hxs hS (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2
          (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough
          (scDeriv_typeParam h0 h1 g c hm A hcov hs hJ hest i hx hxs hS) (typeMemoirOr h0 h1 g c hm A hcov hs hJ hest i hx hxs hS hne)
          ((A i.1.1).D.isComplexOrientation_memoirOr_tangentJ (A i.1.1).hβ (A i.1.1).short (A i.1.1).within hJ
            (typeParam_mem h0 h1 g c hm A hcov hs hJ i hx hxs hS) (typeParam_smooth h0 h1 g c hm A hcov hs i hx hxs)
            (isFredholm_typeParam h0 h1 g c hm A hcov hs hJ hest i hx hxs hS) hne) _).1
    (typeOrientation_isComplexAt h0 h1 g c hm A hcov hs hJ hTD hA hest i _ hx hxs hS)

variable {i} in
/-- An orientation with the memoir's values agrees with the orientation of `∂̄_J` at the points at which constraints `H'` exist. -/
theorem IsMemoirOrientation.eq_at {o : ∀ x (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet),
    Orx (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx}
    (h : IsMemoirOrientation h0 h1 g c hm A hcov hs hJ hest o) (hS : (typeModelChart h0 h1 g c hm A hcov hs i.1).φ x ∈
      typeOrientedSet h0 h1 g c hm A i.1 hJ) (hne : HasConstraints h0 h1 g c hm A hcov hs i hx hxs) :
    o x hxs = (typeOrientation h0 h1 g c hm A hcov hs hJ hTD hA hest).o x hxs :=
  (toChartOr (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 hxs (typeModelChart h0 h1 g c hm A hcov hs i.1)
    (isChart_typeModelChart h0 h1 g c hm A hcov hs i.1) hx).injective ((h i x hx hxs hS hne).trans
      (typeOrientation_isMemoirOrientation h0 h1 g c hm A hcov hs hJ hest hTD hA i x hx hxs hS hne).symm)

end TypeOrientation

/-! ## 5. The orientation of Theorem 1.12 -/

section Gromov

open GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q} (hJ : IsCompatible om J)
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A)

/-- **The orientation of `∂̄_J` in Theorem 1.12 is the one of Appendix 5.11**: at every smooth object `x` over a surface without nodes in the
chart of a family `i`, whose parameter `q` lies in `typeOrientedSet` and has constraints `H'`, it is `o_{L_q}`. -/
theorem gwOrientation_eq_memoirOr : IsMemoirOrientation h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hJ.isTame hest
    (gwOrientation hJ h0 h1 g c D A hcov hest hA).o :=
  typeOrientation_isMemoirOrientation h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hJ.isTame hest _ hA

/-- **The values of the orientation of Theorem 1.12**: at the linearizations of `∂̄_J` which are complex linear for a structure `J_{H'}` and for
`ξ ↦ J ξ` it is the complex orientation. -/
theorem gwOrientation_hasMemoirValues : HasMemoirValues h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hJ.isTame hest
    (gwOrientation hJ h0 h1 g c D A hcov hest hA).o :=
  (gwOrientation_eq_memoirOr hJ h0 h1 g c D A hcov hest hA).hasMemoirValues

end Gromov

end GWMemoir.General
