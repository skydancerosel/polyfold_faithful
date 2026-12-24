import GWMemoir.General.DeformationFinite
import GWMemoir.General.OrientationTangent

/-!
# Vector fields and the slices for the change of the stabilization

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Appendix 5.11: Proposition 5.64, Lemma 5.65, Theorem 5.63; §2.1.

The tangent spaces of two good families at one map differ by the action of the vector fields on the surface.  This
file contains the part of the comparison which involves `H¹(S, j, Z)`.

* `exists_field_values`: smooth vector fields with prescribed values at finitely many points;
* `dbarL`: `∂̄` as a linear map; `mkH1`, `rotH1`: `H¹(S, k, Z)` as a real vector space with a complex structure;
* **`exists_kodairaSlice`** (Lemma 5.65): `V × ∏ T_{z_i}S ≅ H¹(S, k, Z ∪ {z_i})`, preserving the orientations, for an
  effective complex deformation with the parameters `V`;
* `StabSlice`: the finite-dimensional part of the tangent space of a good family at a map;
  **`StabSlice.exists_slice`** (Proposition 5.64);
* `StabSlice.IsRelated`: the relation between the tangent vectors of two families which describe the same variation of
  the map; **`StabSlice.change_aux`** (Theorem 5.63).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Smooth vector fields with prescribed values -/

variable (X) in
/-- The real vector space of the smooth vector fields. -/
def vfSub : Submodule ℝ (X.S → E2) where
  carrier := {ξ | SmoothVectorField ξ}
  zero_mem' := smoothVectorField_zero
  add_mem' h h' := h.add h'
  smul_mem' r _ h := h.smul r

/-- A smooth vector field with a given value at `p`, which vanishes at the other points of a finite set. -/
lemma exists_field_value {F : Set X.S} (hF : F.Finite) (p : X.S) :
    ∃ L : E2 →ₗ[ℝ] vfSub X, ∀ x, (L x).1 p = x ∧ ∀ q ∈ F, q ≠ p → (L x).1 q = 0 := by
  set φ := chartAt E2 p
  have hφ := smoothChart_chartAt p
  have hp : p ∈ φ.source := mem_chart_source E2 p
  have hN : φ.source ∩ (F \ {p})ᶜ ∈ 𝓝 p := (φ.open_source.inter (hF.sdiff.isClosed.isOpen_compl)).mem_nhds
    ⟨hp, fun h => h.2 rfl⟩
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) p).mem_iff.1 hN
  have hs : ∀ x : E2, SmoothVectorField fun q : X.S => (b q • (dci φ q x : E2) : E2) := fun x => by
    refine smoothVectorField_iff_chartAt.2 fun x₀ => ?_
    by_cases hx : x₀ ∈ tsupport b
    · refine contDiffAt_readV_change hφ (smoothChart_chartAt x₀) (hb hx).1 (mem_chart_source E2 x₀) ?_
      have h1 : ContDiffAt ℝ ∞ (fun z : E2 => b (φ.symm z) • x) (φ x₀) := by
        refine ContDiffAt.smul (f := fun z : E2 => b (φ.symm z)) ?_ (contDiffAt_const (c := x))
        rw [← contMDiffAt_iff_contDiffAt]
        exact ContMDiffAt.comp (φ x₀) (g := b) (f := φ.symm) b.contMDiffAt (hφ.smooth_symm _ (φ.map_source (hb hx).1))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [φ.open_target.mem_nhds (φ.map_source (hb hx).1)] with z hz
      rw [readV, map_smul, hφ.dc_dci (φ.map_target hz)]
    · have h1 : (fun q => b q • dci φ q x) =ᶠ[𝓝 x₀] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hx] with q hq
        rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]
      refine ContDiffAt.congr_of_eventuallyEq ?_ (readV_congr _ (mem_chart_source E2 x₀) h1)
      have e : readV (chartAt E2 x₀) (fun _ : X.S => (0 : E2)) = fun _ => 0 := funext fun z => map_zero _
      rw [e]; exact contDiffAt_const
  let L : E2 →ₗ[ℝ] vfSub X :=
    { toFun := fun x => ⟨fun q => b q • dci φ q x, hs x⟩
      map_add' := fun x y => Subtype.ext (funext fun q => by
        change b q • dci φ q (x + y) = b q • dci φ q x + b q • dci φ q y
        rw [map_add, smul_add])
      map_smul' := fun r x => Subtype.ext (funext fun q => by
        change b q • dci φ q (r • x) = r • (b q • dci φ q x)
        rw [map_smul, smul_comm]) }
  -- the value at `p`
  let D : E2 ≃ₗ[ℝ] E2 := LinearEquiv.ofLinearMap (dc φ p : E2 →ₗ[ℝ] E2) (dci φ p : E2 →ₗ[ℝ] E2)
    (LinearMap.ext fun v => hφ.dc_dci hp v) (LinearMap.ext fun v => hφ.dci_dc hp v)
  refine ⟨L ∘ₗ (D : E2 →ₗ[ℝ] E2), fun x => ⟨?_, fun q hq hqp => ?_⟩⟩
  · change b p • dci φ p (dc φ p x) = x
    rw [b.eq_one, one_smul, hφ.dci_dc hp]
  · change b q • dci φ q (dc φ p x) = 0
    have : q ∉ tsupport b := fun h => (hb h).2 ⟨hq, hqp⟩
    rw [image_eq_zero_of_notMem_tsupport this, zero_smul]

/-- **Smooth vector fields with prescribed values** at finitely many points, which vanish at the other points of a
finite set. -/
theorem exists_field_values {ι : Type*} [Fintype ι] {pt : ι → X.S} (hpt : Injective pt) {F : Set X.S}
    (hF : F.Finite) : ∃ L : (ι → E2) →ₗ[ℝ] vfSub X, ∀ y, (∀ i, (L y).1 (pt i) = y i) ∧
      ∀ q ∈ F, q ∉ range pt → (L y).1 q = 0 := by
  classical
  choose L h1 using fun i => exists_field_value (hF.union (finite_range pt)) (pt i)
  refine ⟨∑ i, L i ∘ₗ LinearMap.proj i, fun y => ?_⟩
  have e : ∀ q, ((∑ i, L i ∘ₗ LinearMap.proj i) y).1 q = ∑ i, (L i (y i)).1 q := fun q => by
    rw [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
  refine ⟨fun i => ?_, fun q hq hqp => ?_⟩
  · rw [e, Finset.sum_eq_single i (fun j _ hj => (h1 j (y j)).2 _ (Or.inr ⟨i, rfl⟩) fun h => hj (hpt h).symm)
      fun h => (h (Finset.mem_univ i)).elim]
    exact (h1 i (y i)).1
  · rw [e]
    exact Finset.sum_eq_zero fun i _ => (h1 i (y i)).2 q (Or.inl hq) fun h => hqp ⟨i, h.symm⟩

/-! ## 2. The operator `∂̄` -/

variable (k : AlmostComplexStructure E2 X.S)

/-- **`∂̄ : Γ(TS) → Ω^{0,1}(S, k)`**. -/
def dbarL : vfSub X →ₗ[ℝ] Omega01 k where
  toFun ξ := (exists_isDbar k ξ.2).choose
  map_add' ξ η := Omega01.ext fun x v => congrArg (fun T : X.S → E2 →L[ℝ] E2 => T x v)
    ((exists_isDbar k (ξ + η).2).choose_spec.unique ((exists_isDbar k ξ.2).choose_spec.add ξ.2 η.2
      (exists_isDbar k η.2).choose_spec))
  map_smul' r ξ := Omega01.ext fun x v => by
    refine (congrArg (fun T : X.S → E2 →L[ℝ] E2 => T x v) ((exists_isDbar k (r • ξ).2).choose_spec.unique
      (isDbar_real_smul ξ.2 (exists_isDbar k ξ.2).choose_spec r))).trans ?_
    rfl

lemma isDbar_dbarL (ξ : vfSub X) : IsDbar k ξ.1 (dbarL k ξ).val := (exists_isDbar k ξ.2).choose_spec

variable {k}

lemma dbarL_eq {ξ : vfSub X} {A : Omega01 k} (h : IsDbar k ξ.1 A.val) : dbarL k ξ = A :=
  Omega01.ext fun x v => congrArg (fun T : X.S → E2 →L[ℝ] E2 => T x v) ((isDbar_dbarL k ξ).unique h)

variable (k) in
/-- The vector field `k ξ`. -/
def rotVF : vfSub X →ₗ[ℝ] vfSub X where
  toFun ξ := ⟨fun x => k.J x (ξ.1 x), (smoothField_J k).apply ξ.2⟩
  map_add' ξ η := Subtype.ext (funext fun x => map_add (k.J x) _ _)
  map_smul' r ξ := Subtype.ext (funext fun x => map_smul (k.J x) r _)

/-- `∂̄` is complex linear. -/
lemma dbarL_rotVF (ξ : vfSub X) : dbarL k (rotVF k ξ) = Complex.I • dbarL k ξ := by
  refine dbarL_eq ?_
  have h := (isDbar_dbarL k ξ).smul ξ.2 Complex.I
  have e1 : (fun x => Complex.I.re • ξ.1 x + Complex.I.im • k.J x (ξ.1 x)) = (rotVF k ξ).1 := by
    funext x; simp [rotVF]
  rw [e1] at h
  exact h

lemma mk_dbarL_eq_zero {Z : Set X.S} {ξ : vfSub X} (h : ∀ x ∈ Z, ξ.1 x = 0) : H1.mk k Z (dbarL k ξ) = 0 :=
  H1.mk_eq_zero.2 ⟨ξ.1, ⟨ξ.2, h⟩, isDbar_dbarL k ξ⟩

/-- Vanishing classes. -/
lemma mk_eq_zero_iff_dbarL {Z : Set X.S} {A : Omega01 k} :
    H1.mk k Z A = 0 ↔ ∃ ξ : vfSub X, (∀ x ∈ Z, ξ.1 x = 0) ∧ dbarL k ξ = A := by
  rw [H1.mk_eq_zero]
  exact ⟨fun ⟨ξ, h1, h2⟩ => ⟨⟨ξ, h1.1⟩, h1.2, dbarL_eq h2⟩,
    fun ⟨ξ, h1, h2⟩ => ⟨ξ.1, ⟨ξ.2, h1⟩, h2 ▸ isDbar_dbarL k ξ⟩⟩

variable (k) in
/-- The class of a form, as a real linear map. -/
def mkH1 (Z : Set X.S) : Omega01 k →ₗ[ℝ] H1 k Z := ((imDbar k Z).mkQ).restrictScalars ℝ

lemma mkH1_apply (Z : Set X.S) (A : Omega01 k) : mkH1 k Z A = H1.mk k Z A := rfl

lemma mkH1_I_smul (Z : Set X.S) (A : Omega01 k) : mkH1 k Z (Complex.I • A) = Complex.I • mkH1 k Z A :=
  map_smul (imDbar k Z).mkQ Complex.I A

variable (k) in
/-- The complex structure of `H¹`. -/
def rotH1 (Z : Set X.S) : Module.End ℝ (H1 k Z) :=
  (LinearMap.lsmul ℂ (H1 k Z) Complex.I).restrictScalars ℝ

lemma rotH1_apply (Z : Set X.S) (a : H1 k Z) : rotH1 k Z a = Complex.I • a := rfl

lemma rotH1_sq (Z : Set X.S) : rotH1 k Z * rotH1 k Z = -1 := LinearMap.ext fun a => by
  rw [Module.End.mul_apply, rotH1_apply, rotH1_apply, smul_smul, Complex.I_mul_I, neg_one_smul]; rfl

/-! ## 3. The Kodaira–Spencer map with additional points (Lemma 5.65) -/

section Kodaira

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {JV : Module.End ℝ V}
  (hV : JV * JV = -1) {Z Z' : Set X.S} (κ : V →ₗ[ℝ] Omega01 k) {ι : Type*} [Fintype ι] {pt : ι → X.S}

lemma structure_sq (x : X.S) : ((k.J x : E2 →ₗ[ℝ] E2) : Module.End ℝ E2) * (k.J x : E2 →ₗ[ℝ] E2) = -1 :=
  LinearMap.ext fun v => J_J k x v

/-- **Lemma 5.65**: let `V → H¹(S, Z)` be a complex linear isomorphism, induced by `κ : V → Ω^{0,1}`, and let
`Z' = Z ∪ {z_i}`.  Then `(v, y) ↦ [κ v] + [∂̄ ξ_y]`, `ξ_y` a vector field with `ξ_y = 0` on `Z` and `ξ_y(z_i) = y_i`, is
an isomorphism `V × ∏ T_{z_i}S → H¹(S, Z')`, which preserves the orientations. -/
theorem exists_kodairaSlice (hZ : Z.Finite) (hpt : Injective pt) (hoff : ∀ i, pt i ∉ Z) (hZ' : Z' = Z ∪ range pt)
    (hb : Bijective fun v => mkH1 k Z (κ v)) (hc : ∀ v, mkH1 k Z (κ (JV v)) = Complex.I • mkH1 k Z (κ v))
    (h0 : ∀ ξ : vfSub X, (∀ x ∈ Z, ξ.1 x = 0) → dbarL k ξ = 0 → ξ = 0) :
    FiniteDimensional ℝ (H1 k Z') ∧ ∃ P : (V × (ι → E2)) ≃ₗ[ℝ] H1 k Z',
      (∀ v (ξ : vfSub X), (∀ x ∈ Z, ξ.1 x = 0) →
        P (v, fun i => ξ.1 (pt i)) = mkH1 k Z' (κ v) + mkH1 k Z' (dbarL k ξ)) ∧
      ∀ _ : FiniteDimensional ℝ (H1 k Z'),
        PreservesRay (prodJ_sq hV (piJ_sq fun i => structure_sq (k := k) (pt i))) (rotH1_sq Z') P := by
  obtain ⟨L, hL⟩ := exists_field_values hpt hZ
  have hLZ : ∀ y, ∀ x ∈ Z, (L y).1 x = 0 := fun y x hx => (hL y).2 x hx fun ⟨i, hi⟩ => hoff i (hi ▸ hx)
  have key : ∀ {ξ η : vfSub X}, (∀ x ∈ Z, ξ.1 x = 0) → (∀ x ∈ Z, η.1 x = 0) → (∀ i, ξ.1 (pt i) = η.1 (pt i)) →
      mkH1 k Z' (dbarL k ξ) = mkH1 k Z' (dbarL k η) := fun {ξ η} h1 h2 h3 => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    refine mk_dbarL_eq_zero fun x hx => ?_
    change ξ.1 x - η.1 x = 0
    rw [hZ'] at hx
    rcases hx with hx | ⟨i, rfl⟩
    · rw [h1 x hx, h2 x hx, sub_zero]
    · rw [h3, sub_self]
  let P₀ : (V × (ι → E2)) →ₗ[ℝ] H1 k Z' := (mkH1 k Z' ∘ₗ κ).coprod (mkH1 k Z' ∘ₗ dbarL k ∘ₗ L)
  have hP₀ : ∀ v y, P₀ (v, y) = mkH1 k Z' (κ v) + mkH1 k Z' (dbarL k (L y)) := fun v y => rfl
  have hsub : ∀ A : Omega01 k, mkH1 k Z' A = 0 → mkH1 k Z A = 0 := fun A h => by
    obtain ⟨ξ, h1, h2⟩ := mk_eq_zero_iff_dbarL.1 h
    exact mk_eq_zero_iff_dbarL.2 ⟨ξ, fun x hx => h1 x (hZ' ▸ Or.inl hx), h2⟩
  have hinj : Injective P₀ := (injective_iff_map_eq_zero P₀).2 fun ⟨v, y⟩ h => by
    rw [hP₀, ← map_add] at h
    have h1 := hsub _ h
    rw [map_add, show mkH1 k Z (dbarL k (L y)) = 0 from mk_dbarL_eq_zero (hLZ y), add_zero] at h1
    have hv : v = 0 := hb.1 (by simp only [h1, map_zero])
    subst hv
    rw [map_zero, zero_add] at h
    obtain ⟨ξ, h2, h3⟩ := mk_eq_zero_iff_dbarL.1 h
    have h4 : ξ - L y = 0 := h0 _ (fun x hx => by
      change ξ.1 x - (L y).1 x = 0
      rw [h2 x (hZ' ▸ Or.inl hx), hLZ y x hx, sub_zero]) (by rw [map_sub, h3, sub_self])
    refine Prod.ext rfl (funext fun i => ?_)
    change y i = 0
    rw [← (hL y).1 i, ← sub_eq_zero.1 h4]
    exact h2 _ (hZ' ▸ Or.inr ⟨i, rfl⟩)
  have hsurj : Surjective P₀ := fun a => by
    obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨v, hv⟩ := hb.2 (mkH1 k Z A)
    have h1 : mkH1 k Z (A - κ v) = 0 := by rw [map_sub, sub_eq_zero]; exact hv.symm
    obtain ⟨ξ, h2, h3⟩ := mk_eq_zero_iff_dbarL.1 h1
    refine ⟨(v, fun i => ξ.1 (pt i)), ?_⟩
    rw [hP₀, key (hLZ _) h2 fun i => (hL _).1 i, h3, map_sub, add_sub_cancel]
    rfl
  let P := LinearEquiv.ofBijective P₀ ⟨hinj, hsurj⟩
  have hP : ∀ v (ξ : vfSub X), (∀ x ∈ Z, ξ.1 x = 0) →
      P (v, fun i => ξ.1 (pt i)) = mkH1 k Z' (κ v) + mkH1 k Z' (dbarL k ξ) := fun v ξ h => by
    refine (hP₀ v _).trans ?_
    rw [key (hLZ _) h fun i => (hL _).1 i]
  refine ⟨P.finiteDimensional, P, hP, fun _ => ?_⟩
  have hP0 : ∀ ξ : vfSub X, (∀ x ∈ Z, ξ.1 x = 0) → P (0, fun i => ξ.1 (pt i)) = mkH1 k Z' (dbarL k ξ) := fun ξ h => by
    rw [hP 0 ξ h, map_zero, map_zero, zero_add]
  refine PreservesRay.of_linear_mod (hJ := hV) (hI := piJ_sq fun i => structure_sq (k := k) (pt i)) (fun y => ?_) fun v => ?_
  · have e : y = fun i => (L y).1 (pt i) := funext fun i => ((hL y).1 i).symm
    have e' : piJ (fun i => (k.J (pt i) : E2 →ₗ[ℝ] E2)) y = fun i => (rotVF k (L y)).1 (pt i) :=
      funext fun i => congrArg (k.J (pt i)) ((hL y).1 i).symm
    rw [e', hP0 _ (fun x hx => by change k.J x _ = 0; rw [hLZ y x hx, map_zero]), dbarL_rotVF, mkH1_I_smul]
    conv_rhs => rw [e]
    rw [hP0 _ (hLZ y), rotH1_apply]
  · have h1 : mkH1 k Z (κ (JV v) - Complex.I • κ v) = 0 := by rw [map_sub, hc, mkH1_I_smul, sub_self]
    obtain ⟨ξ, h2, h3⟩ := mk_eq_zero_iff_dbarL.1 h1
    refine ⟨fun i => ξ.1 (pt i), ?_⟩
    have e0 : ∀ v, P (v, 0) = mkH1 k Z' (κ v) := fun v => by
      have := hP v 0 fun x _ => rfl
      rw [map_zero, map_zero, add_zero] at this
      exact this
    rw [hP0 ξ h2, h3, map_sub, e0, e0, rotH1_apply, mkH1_I_smul, add_sub_cancel]

end Kodaira

/-! ## 4. The slice of a stabilization at a point of a good family -/

section Slices

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The finite-dimensional part of a slice** at a map `w : (S, k) → Q` with the marked points `M`: the parameters `V`
of the deformations of `(S, k)`, with the forms `κ(v)`, the points `z_i` of the stabilization, and the constraints
`H_i`, read in `T_{w(z_i)}Q` by `ex_i`, with complex structures which define the orientations. -/
structure StabSlice (X : NodalSurface m) (k : AlmostComplexStructure E2 X.S) (M : Set X.S) (w : X.S → Q)
    (J : AlmostComplexStructure E Q) where
  V : Type
  [grp : NormedAddCommGroup V]
  [mod : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V]
  JV : Module.End ℝ V
  JV_sq : JV * JV = -1
  ι : Type
  [fin : Fintype ι]
  pt : ι → X.S
  pt_inj : Injective pt
  pt_notMem : ∀ i, pt i ∉ M
  H : ι → Submodule ℝ E
  ex : ∀ i, ↥(H i) →ₗ[ℝ] E
  JH : ∀ i, Module.End ℝ ↥(H i)
  JH_sq : ∀ i, JH i * JH i = -1
  κ : V →ₗ[ℝ] Omega01 k
  /-- the deformation is effective -/
  bij : Bijective fun v => mkH1 k (M ∪ range pt) (κ v)
  /-- and complex -/
  cx : ∀ v, mkH1 k (M ∪ range pt) (κ (JV v)) = Complex.I • mkH1 k (M ∪ range pt) (κ v)
  /-- the constraints are transversal to `Tw(z_i)` -/
  N : ∀ i, (↥(H i) × E2) ≃ₗ[ℝ] E
  N_apply : ∀ i h x, N i (h, x) = ex i h + (dAt w (pt i) : E2 →L[ℝ] E) x
  /-- and oriented by `k` and `J` -/
  pres : ∀ i, PreservesRay (prodJ_sq (JH_sq i) (structure_sq (k := k) (pt i)))
    (GoodData.almostComplex_sq J (w (pt i))) (N i)

attribute [instance] StabSlice.grp StabSlice.mod StabSlice.fdV StabSlice.fin

namespace StabSlice

variable {M : Set X.S} {w : X.S → Q} {J : AlmostComplexStructure E Q} (s : StabSlice X k M w J)
  {ι₀ : Type} [Fintype ι₀] (pt₀ : ι₀ → X.S)

/-- The finite-dimensional part with the values at the additional points. -/
abbrev Fin (_ : ι₀ → X.S) : Type := s.V × (∀ i, ↥(s.H i)) × (ι₀ → E)

/-- Its complex structure. -/
def finJ : Module.End ℝ (s.Fin pt₀) :=
  prodJ s.JV (prodJ (piJ s.JH) (piJ fun j => (J.J (w (pt₀ j)) : E →ₗ[ℝ] E)))

lemma finJ_sq : s.finJ pt₀ * s.finJ pt₀ = -1 :=
  prodJ_sq s.JV_sq (prodJ_sq (piJ_sq s.JH_sq) (piJ_sq fun j => GoodData.almostComplex_sq J (w (pt₀ j))))

/-- The complex structure of the values. -/
def valJ (J : AlmostComplexStructure E Q) (w : X.S → Q) {ι : Type} (pt : ι → X.S) {ι₀ : Type} (pt₀ : ι₀ → X.S) :
    Module.End ℝ ((ι → E) × (ι₀ → E)) :=
  prodJ (piJ fun i => (J.J (w (pt i)) : E →ₗ[ℝ] E)) (piJ fun j => (J.J (w (pt₀ j)) : E →ₗ[ℝ] E))

lemma valJ_sq {ι : Type} [Fintype ι] (pt : ι → X.S) : valJ J w pt pt₀ * valJ J w pt pt₀ = -1 :=
  prodJ_sq (piJ_sq fun i => GoodData.almostComplex_sq J (w (pt i))) (piJ_sq fun j => GoodData.almostComplex_sq J (w (pt₀ j)))

/-- The complex structure of the tangent vectors at the points. -/
def tanJ (k : AlmostComplexStructure E2 X.S) {ι : Type} (pt : ι → X.S) {ι₀ : Type} (pt₀ : ι₀ → X.S) :
    Module.End ℝ ((ι → E2) × (ι₀ → E2)) :=
  prodJ (piJ fun i => (k.J (pt i) : E2 →ₗ[ℝ] E2)) (piJ fun j => (k.J (pt₀ j) : E2 →ₗ[ℝ] E2))

lemma tanJ_sq {ι : Type} [Fintype ι] (pt : ι → X.S) : tanJ k pt pt₀ * tanJ k pt pt₀ = -1 :=
  prodJ_sq (piJ_sq fun i => structure_sq (pt i)) (piJ_sq fun j => structure_sq (pt₀ j))

/-- **The slice together with the vector fields** (Proposition 5.64): `((v, h, b), ξ) ↦ ([κ v] + [∂̄ξ],
(h_i + Tw(z_i) ξ(z_i))_i, (b_j + Tw(z_j') ξ(z_j'))_j)` is an isomorphism onto
`H¹(S, k, W) × ∏ T_{w(z_i)}Q × ∏ T_{w(z_j')}Q`, `W = M ∪ {z_i} ∪ {z_j'}`, and preserves the orientations. -/
theorem exists_slice (hM : M.Finite) (h0 : ∀ ξ : vfSub X, (∀ x ∈ M ∪ range s.pt, ξ.1 x = 0) → dbarL k ξ = 0 → ξ = 0)
    (hpt : Injective pt₀) (hoff : ∀ j, pt₀ j ∉ M ∪ range s.pt) {W : Set X.S} (hW : W = M ∪ range s.pt ∪ range pt₀) :
    ∃ (_ : FiniteDimensional ℝ (H1 k W)) (Φ : (s.Fin pt₀ × (s.ι → E2) × (ι₀ → E2)) ≃ₗ[ℝ]
        H1 k W × (s.ι → E) × (ι₀ → E)),
      (∀ v h b (ξ : vfSub X), (∀ x ∈ M, ξ.1 x = 0) → Φ ((v, h, b), (fun i => ξ.1 (s.pt i)), fun j => ξ.1 (pt₀ j)) =
        (mkH1 k W (s.κ v) + mkH1 k W (dbarL k ξ),
          (fun i => s.ex i (h i) + (dAt w (s.pt i) : E2 →L[ℝ] E) (ξ.1 (s.pt i))),
          fun j => b j + (dAt w (pt₀ j) : E2 →L[ℝ] E) (ξ.1 (pt₀ j)))) ∧
      PreservesRay (prodJ_sq (s.finJ_sq pt₀) (tanJ_sq (k := k) pt₀ s.pt)) (prodJ_sq (rotH1_sq W) (valJ_sq (J := J) (w := w) pt₀ s.pt)) Φ := by
  have hZ : (M ∪ range s.pt).Finite := hM.union (finite_range _)
  obtain ⟨hf, P, hP, hPr⟩ := exists_kodairaSlice s.JV_sq s.κ hZ hpt hoff hW s.bij s.cx h0
  obtain ⟨L, hL⟩ := exists_field_values s.pt_inj (hM.union (finite_range pt₀))
  let δ₁ : (s.ι → E2) →ₗ[ℝ] H1 k W := mkH1 k W ∘ₗ dbarL k ∘ₗ L
  let d₂ : (ι₀ → E2) →ₗ[ℝ] (ι₀ → E) := LinearMap.pi fun j => ((dAt w (pt₀ j) : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E) ∘ₗ LinearMap.proj j
  let N₀ : ((∀ i, ↥(s.H i)) × (s.ι → E2)) ≃ₗ[ℝ] ∀ i, ↥(s.H i) × E2 :=
    { toFun := fun a i => (a.1 i, a.2 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun b => (fun i => (b i).1, fun i => (b i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let N := N₀.trans (LinearEquiv.piCongrRight s.N)
  have hN : PreservesRay (prodJ_sq (piJ_sq s.JH_sq) (piJ_sq fun i => structure_sq (k := k) (s.pt i)))
      (piJ_sq fun i => GoodData.almostComplex_sq J (w (s.pt i))) N :=
    (PreservesRay.of_linear _ (piJ_sq fun i => prodJ_sq (s.JH_sq i) (structure_sq (k := k) (s.pt i))) N₀
      fun _ => rfl).trans (PreservesRay.pi s.pres fun i => (s.N i).finrank_eq)
  let r : (s.Fin pt₀ × (s.ι → E2) × (ι₀ → E2)) ≃ₗ[ℝ] _ := sliceEquiv P N δ₁ d₂
  refine ⟨hf, r, fun v h b ξ hξ => ?_, preservesRay_sliceEquiv (hE := s.JV_sq)
    (hB := piJ_sq fun j => GoodData.almostComplex_sq J (w (pt₀ j))) (hH := piJ_sq s.JH_sq)
    (hS := piJ_sq fun i => structure_sq (k := k) (s.pt i)) (hR := piJ_sq fun j => structure_sq (k := k) (pt₀ j))
    (hPr hf) hN δ₁ d₂⟩
  refine (sliceEquiv_apply P N δ₁ d₂ v h b _ _).trans ?_
  refine Prod.ext ?_ (Prod.ext (funext fun i => s.N_apply i _ _) rfl)
  let η : vfSub X := ξ - L fun i => ξ.1 (s.pt i)
  have hη : ∀ x, η.1 x = ξ.1 x - (L fun i => ξ.1 (s.pt i)).1 x := fun x => rfl
  have h1 : ∀ x ∈ M ∪ range s.pt, η.1 x = 0 := by
    rintro x (hx | ⟨i, rfl⟩)
    · rw [hη, hξ x hx, (hL _).2 x (Or.inl hx) fun ⟨i, hi⟩ => s.pt_notMem i (hi ▸ hx), sub_zero]
    · rw [hη, (hL _).1 i, sub_self]
  have h2 : ∀ j, η.1 (pt₀ j) = ξ.1 (pt₀ j) := fun j => by
    rw [hη, (hL _).2 _ (Or.inr ⟨j, rfl⟩) fun h => hoff j (Or.inr h), sub_zero]
  change P (v, fun j => ξ.1 (pt₀ j)) + mkH1 k W (dbarL k (L fun i => ξ.1 (s.pt i))) = _
  have h3 := hP v η h1
  simp only [h2] at h3
  have h4 : dbarL k η + dbarL k (L fun i => ξ.1 (s.pt i)) = dbarL k ξ := by
    rw [← map_add]; exact congrArg _ (sub_add_cancel _ _)
  rw [h3, add_assoc, ← map_add, h4]

end StabSlice

/-! ## 5. The change of the stabilization -/

/-- Two surjections with the same kernel differ by an isomorphism. -/
lemma exists_equiv_of_ker {F A B : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] (a : F →ₗ[ℝ] A) (b : F →ₗ[ℝ] B) (ha : Surjective a) (hb : Surjective b)
    (h : ∀ f, a f = 0 ↔ b f = 0) : ∃ n : A ≃ₗ[ℝ] B, ∀ f, n (a f) = b f := by
  have hk : LinearMap.ker a = LinearMap.ker b := by ext f; exact h f
  refine ⟨((a.quotKerEquivOfSurjective ha).symm.trans (Submodule.quotEquivOfEq _ _ hk)).trans
    (b.quotKerEquivOfSurjective hb), fun f => ?_⟩
  have e : (a.quotKerEquivOfSurjective ha).symm (a f) = Submodule.Quotient.mk f := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, e]
  rfl

/-- The vector fields which vanish on `M`. -/
def vfZero (X : NodalSurface m) (M : Set X.S) : Submodule ℝ (vfSub X) where
  carrier := {ξ | ∀ x ∈ M, ξ.1 x = 0}
  zero_mem' _ _ := rfl
  add_mem' h h' x hx := by
    change _ + _ = (0 : E2); rw [h x hx, h' x hx, add_zero]
  smul_mem' r _ h x hx := by
    change r • _ = (0 : E2); rw [h x hx, smul_zero]

namespace StabSlice

variable {m' : ℕ} {X' : NodalSurface m'} {k' : AlmostComplexStructure E2 X'.S}
  {M : Set X.S} {w : X.S → Q} {J : AlmostComplexStructure E Q} (s : StabSlice X k M w J)
  {M' : Set X'.S} {w' : X'.S → Q} (s' : StabSlice X' k' M' w' J)
  (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X'.S ∞)

/-- The points `g⁻¹(z')`, `z' ∈ Σ'`, which do not lie in `Σ`. -/
def Add : Type := {i' : s'.ι // g.symm (s'.pt i') ∉ range s.pt}

noncomputable instance : Fintype (s.Add s' g) := by classical exact inferInstanceAs (Fintype {i' : s'.ι // _})

/-- These points. -/
def addPt (i : s.Add s' g) : X.S := g.symm (s'.pt i.1)

/-- The points `g(z)`, `z ∈ Σ`, which do not lie in `Σ'`. -/
def Add' : Type := {i : s.ι // g (s.pt i) ∉ range s'.pt}

noncomputable instance : Fintype (s.Add' s' g) := by classical exact inferInstanceAs (Fintype {i : s.ι // _})

/-- These points. -/
def addPt' (i : s.Add' s' g) : X'.S := g (s.pt i.1)

/-- `Σ ∪ g⁻¹(Σ')` is the set of the points of the first slice. -/
lemma mem_points (y : X.S) : (y ∈ range s.pt ∨ y ∈ range (s.addPt s' g)) ↔
    (g y ∈ range s'.pt ∨ g y ∈ range (s.addPt' s' g)) := by
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · by_cases h : g (s.pt i) ∈ range s'.pt
      · exact Or.inl h
      · exact Or.inr ⟨⟨i, h⟩, rfl⟩
    · refine Or.inl ⟨i.1, ?_⟩
      change _ = g (g.symm _); rw [g.apply_symm_apply]
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · by_cases h : y ∈ range s.pt
      · exact Or.inl h
      · have e : g.symm (s'.pt i) = y := by rw [hi, g.symm_apply_apply]
        exact Or.inr ⟨⟨i, by rw [e]; exact h⟩, e⟩
    · exact Or.inl ⟨i.1, g.injective hi⟩

variable {s s' g}

/-- **The relation between the tangent vectors at the same map in two good families**: `x ∈ T`, `x' ∈ T'` have the
parts `(v, h)`, `(v', h')` and the values `val x`, `val' x'` in `T_{w(y)}Q`; there is a vector field `ξ` on `S`, zero
on `M`, with `κ'(v') = g_*(κ(v) + ∂̄ξ)` and `val' x' ∘ g = val x + Tw ∘ ξ`. -/
def IsRelated (hg : IsHolDiffeo g k k') (v : s.V) (a : X.S → E) (v' : s'.V) (a' : X'.S → E) : Prop :=
  ∃ ξ ∈ vfZero X M, s'.κ v' = Omega01.push hg (s.κ v + dbarL k ξ) ∧
    ∀ y, a' (g y) = a y + (dAt w y : E2 →L[ℝ] E) (ξ.1 y)

section Change

variable (hg : IsHolDiffeo g k k') (hM : M.Finite) (hMM : ∀ y, g y ∈ M' ↔ y ∈ M)
  (h0 : ∀ ξ : vfSub X, (∀ x ∈ M ∪ range s.pt, ξ.1 x = 0) → dbarL k ξ = 0 → ξ = 0)
  (h0' : ∀ ξ : vfSub X', (∀ x ∈ M' ∪ range s'.pt, ξ.1 x = 0) → dbarL k' ξ = 0 → ξ = 0)
  (hw : ∀ y, w' (g y) = w y) (hwd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) w' y)

private lemma exists_preimage (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X'.S ∞) (y : X'.S) : ∃ x, g x = y :=
  ⟨g.symm y, g.apply_symm_apply y⟩

variable (g) in
/-- The vector field `g_* ξ`. -/
def pushL : vfSub X →ₗ[ℝ] vfSub X' where
  toFun ξ := ⟨pushVF g ξ.1, ξ.2.push g⟩
  map_add' ξ η := Subtype.ext (funext fun y => map_add (dg g (g.symm y)) _ _)
  map_smul' r ξ := Subtype.ext (funext fun y => map_smul (dg g (g.symm y)) r _)

lemma pushL_apply (ξ : vfSub X) (y : X.S) : (pushL g ξ).1 (g y) = dg g y (ξ.1 y) := by
  change dg g (g.symm (g y)) (ξ.1 (g.symm (g y))) = _
  rw [g.symm_apply_apply]

include hg in
lemma dbarL_pushL (ξ : vfSub X) : dbarL k' (pushL g ξ) = Omega01.push hg (dbarL k ξ) :=
  dbarL_eq ((isDbar_dbarL k ξ).push hg ξ.2)

lemma pushL_eq_zero (ξ : vfSub X) (y : X.S) : (pushL g ξ).1 (g y) = 0 ↔ ξ.1 y = 0 := by
  rw [pushL_apply]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  rw [← dg_symm_dg g y (ξ.1 y), h, map_zero]

include hw hwd in
lemma dAt_dg (y : X.S) (v : E2) : (dAt w' (g y) : E2 →L[ℝ] E) (dg g y v) = (dAt w y : E2 →L[ℝ] E) v := by
  have h1 := dAt_comp (g := w') (f := g) (x := y) (hwd (g y)) (g.contMDiffAt.mdifferentiableAt (by simp))
  have e : (fun y => w' (g y)) = w := funext hw
  rw [e] at h1
  rw [h1]; rfl

include hM hMM h0 h0' hw hwd in
/-- **The two slices in one space** (Theorem 5.63): the finite-dimensional parts with the values at `Σ ∪ g⁻¹(Σ')`,
together with the vector fields at these points, are mapped onto one space by orientation preserving isomorphisms `Φ`,
`Φ'`, with `Φ(0, x) = Φ'(0, x)` and `Φ(u, ξ) = Φ'(u', 0)` for related `u`, `u'`. -/
theorem change_aux : ∃ (W₂ : Type) (_ : AddCommGroup W₂) (_ : Module ℝ W₂) (_ : FiniteDimensional ℝ W₂)
    (JW : Module.End ℝ W₂) (hJW : JW * JW = -1)
    (Φ : (s.Fin (s.addPt s' g) × (s.ι → E2) × (s.Add s' g → E2)) ≃ₗ[ℝ] W₂)
    (Φ' : (s'.Fin (s.addPt' s' g) × (s.ι → E2) × (s.Add s' g → E2)) ≃ₗ[ℝ] W₂),
    PreservesRay (prodJ_sq (s.finJ_sq _) (tanJ_sq (k := k) (s.addPt s' g) s.pt)) hJW Φ ∧
    PreservesRay (prodJ_sq (s'.finJ_sq _) (tanJ_sq (k := k) (s.addPt s' g) s.pt)) hJW Φ' ∧
    (∀ x, Φ (0, x) = Φ' (0, x)) ∧
    ∀ u u' (a : X.S → E) (a' : X'.S → E), IsRelated hg u.1 a u'.1 a' →
      (∀ i, a (s.pt i) = s.ex i (u.2.1 i)) → (∀ i, a (s.addPt s' g i) = u.2.2 i) →
      (∀ i, a' (s'.pt i) = s'.ex i (u'.2.1 i)) → (∀ i, a' (s.addPt' s' g i) = u'.2.2 i) →
      ∃ ξ ∈ vfZero X M, Φ (u, (fun i => ξ.1 (s.pt i)), fun i => ξ.1 (s.addPt s' g i)) = Φ' (u', 0) ∧
        (∀ y, a' (g y) = a y + (dAt w y : E2 →L[ℝ] E) (ξ.1 y)) ∧
        s'.κ u'.1 = Omega01.push hg (s.κ u.1 + dbarL k ξ) := by
  have hM' : M'.Finite := (hM.image g).subset fun y hy => ⟨g.symm y, (hMM _).1 (by rwa [g.apply_symm_apply]),
    g.apply_symm_apply y⟩
  -- the points
  have hp : Injective (s.addPt s' g) := fun i j h => Subtype.ext (s'.pt_inj (g.symm.injective h))
  have hp' : Injective (s.addPt' s' g) := fun i j h => Subtype.ext (s.pt_inj (g.injective h))
  have hoff : ∀ i, s.addPt s' g i ∉ M ∪ range s.pt := by
    rintro i (h | h)
    · exact s'.pt_notMem i.1 (by rw [← g.apply_symm_apply (s'.pt i.1)]; exact (hMM _).2 h)
    · exact i.2 h
  have hoff' : ∀ i, s.addPt' s' g i ∉ M' ∪ range s'.pt := by
    rintro i (h | h)
    · exact s.pt_notMem i.1 ((hMM _).1 h)
    · exact i.2 h
  set W := M ∪ range s.pt ∪ range (s.addPt s' g) with hW
  set W' := M' ∪ range s'.pt ∪ range (s.addPt' s' g) with hW'
  have hWW : ∀ y, g y ∈ W' ↔ y ∈ W := fun y => by
    simp only [hW, hW', mem_union, or_assoc]
    rw [hMM, s.mem_points s' g y]
  obtain ⟨hf, Φ, hΦ, hΦr⟩ := s.exists_slice (s.addPt s' g) hM h0 hp hoff hW
  obtain ⟨hf', Φ', hΦ', hΦr'⟩ := s'.exists_slice (s.addPt' s' g) hM' h0' hp' hoff' hW'
  -- the cohomology
  let eH := (H1.equiv (Z := W) (Z' := W') hg (fun y hy => (hWW y).2 hy) fun y hy => by
    rw [← hWW, g.apply_symm_apply]; exact hy)
  have heH : ∀ A, eH (mkH1 k W A) = mkH1 k' W' (Omega01.push hg A) := fun _ => rfl
  let eR : H1 k W ≃ₗ[ℝ] H1 k' W' := eH.restrictScalars ℝ
  -- the values
  have hinj2 : Injective (Sum.elim s.pt (s.addPt s' g)) := s.pt_inj.sumElim hp fun i j h => hoff j (Or.inr ⟨i, h⟩)
  have hinj2' : Injective (Sum.elim s'.pt (s.addPt' s' g)) :=
    s'.pt_inj.sumElim hp' fun i j h => hoff' j (Or.inr ⟨i, h⟩)
  let ev : (X.S → E) →ₗ[ℝ] (s.ι → E) × (s.Add s' g → E) :=
    (LinearMap.pi fun i => LinearMap.proj (s.pt i)).prod (LinearMap.pi fun i => LinearMap.proj (s.addPt s' g i))
  let ev' : (X.S → E) →ₗ[ℝ] (s'.ι → E) × (s.Add' s' g → E) :=
    (LinearMap.pi fun i => LinearMap.proj (g.symm (s'.pt i))).prod
      (LinearMap.pi fun i => LinearMap.proj (g.symm (s.addPt' s' g i)))
  have hev : Surjective ev := fun b => by
    refine ⟨extend (Sum.elim s.pt (s.addPt s' g)) (Sum.elim b.1 b.2) 0, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · exact hinj2.extend_apply _ _ (Sum.inl i)
    · exact hinj2.extend_apply _ _ (Sum.inr i)
  have hev' : Surjective ev' := fun b => by
    refine ⟨fun y => extend (Sum.elim s'.pt (s.addPt' s' g)) (Sum.elim b.1 b.2) 0 (g y),
      Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · change extend _ _ _ (g (g.symm _)) = _
      rw [g.apply_symm_apply]; exact hinj2'.extend_apply _ _ (Sum.inl i)
    · change extend _ _ _ (g (g.symm _)) = _
      rw [g.apply_symm_apply]; exact hinj2'.extend_apply _ _ (Sum.inr i)
  have hz : ∀ f : X.S → E, ev f = 0 ↔ ∀ y, (y ∈ range s.pt ∨ y ∈ range (s.addPt s' g)) → f y = 0 := fun f => by
    constructor
    · rintro h y (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact congrFun (congrArg Prod.fst h) i
      · exact congrFun (congrArg Prod.snd h) i
    · exact fun h => Prod.ext (funext fun i => h _ (Or.inl ⟨i, rfl⟩)) (funext fun i => h _ (Or.inr ⟨i, rfl⟩))
  have hz' : ∀ f : X.S → E, ev' f = 0 ↔ ∀ y, (y ∈ range s.pt ∨ y ∈ range (s.addPt s' g)) → f y = 0 := fun f => by
    constructor
    · intro h y hy
      rcases (s.mem_points s' g y).1 hy with ⟨i, hi⟩ | ⟨i, hi⟩
      · have := congrFun (congrArg Prod.fst h) i
        change f (g.symm (s'.pt i)) = 0 at this
        rwa [hi, g.symm_apply_apply] at this
      · have := congrFun (congrArg Prod.snd h) i
        change f (g.symm (s.addPt' s' g i)) = 0 at this
        rwa [hi, g.symm_apply_apply] at this
    · intro h
      refine Prod.ext (funext fun i => h _ ((s.mem_points s' g _).2 (Or.inl ?_)))
        (funext fun i => h _ ((s.mem_points s' g _).2 (Or.inr ?_)))
      · rw [g.apply_symm_apply]; exact ⟨i, rfl⟩
      · rw [g.apply_symm_apply]; exact ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := exists_equiv_of_ker ev ev' hev hev' fun f => (hz f).trans (hz' f).symm
  have hcJ : ∀ b, c (valJ J w s.pt (s.addPt s' g) b) = valJ J w' s'.pt (s.addPt' s' g) (c b) := fun b => by
    obtain ⟨f, rfl⟩ := hev b
    have e1 : valJ J w s.pt (s.addPt s' g) (ev f) = ev fun y => J.J (w y) (f y) := rfl
    rw [e1, hc, hc]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change J.J (w (g.symm (s'.pt i))) _ = J.J (w' (s'.pt i)) _
      rw [← hw, g.apply_symm_apply]; rfl
    · change J.J (w (g.symm (s.addPt' s' g i))) _ = J.J (w' (s.addPt' s' g i)) _
      rw [← hw, g.apply_symm_apply]; rfl
  -- the tangent vectors
  let et : vfZero X M →ₗ[ℝ] (s.ι → E2) × (s.Add s' g → E2) :=
    ((LinearMap.pi fun i => LinearMap.proj (s.pt i)).prod (LinearMap.pi fun i => LinearMap.proj (s.addPt s' g i))) ∘ₗ
      (vfSub X).subtype ∘ₗ (vfZero X M).subtype
  let et' : vfZero X M →ₗ[ℝ] (s'.ι → E2) × (s.Add' s' g → E2) :=
    ((LinearMap.pi fun i => LinearMap.proj (s'.pt i)).prod (LinearMap.pi fun i => LinearMap.proj (s.addPt' s' g i))) ∘ₗ
      (vfSub X').subtype ∘ₗ pushL g ∘ₗ (vfZero X M).subtype
  have het : Surjective et := fun b => by
    obtain ⟨L, hL⟩ := exists_field_values hinj2 hM
    have h1 := hL (Sum.elim b.1 b.2)
    refine ⟨⟨L (Sum.elim b.1 b.2), fun x hx => h1.2 x hx ?_⟩, Prod.ext (funext fun i => h1.1 (Sum.inl i))
      (funext fun i => h1.1 (Sum.inr i))⟩
    rintro ⟨i | i, hi⟩
    · exact s.pt_notMem i (by rw [show s.pt i = x from hi]; exact hx)
    · exact hoff i (Or.inl (by rw [show s.addPt s' g i = x from hi]; exact hx))
  have het' : Surjective et' := fun b => by
    obtain ⟨L, hL⟩ := exists_field_values hinj2' hM'
    have h1 := hL (Sum.elim b.1 b.2)
    have h2 : ∀ y, (pushL g (pushL g.symm (L (Sum.elim b.1 b.2)))).1 y = (L (Sum.elim b.1 b.2)).1 y := fun y => by
      obtain ⟨x, rfl⟩ := exists_preimage g y
      rw [pushL_apply]
      have h3 := pushL_apply (g := g.symm) (L (Sum.elim b.1 b.2)) (g x)
      rw [g.symm_apply_apply] at h3
      rw [h3]
      have h4 := dg_dg_symm g (g x) ((L (Sum.elim b.1 b.2)).1 (g x))
      rwa [g.symm_apply_apply] at h4
    refine ⟨⟨pushL g.symm (L (Sum.elim b.1 b.2)), fun x hx => ?_⟩, Prod.ext (funext fun i => (h2 _).trans (h1.1 (Sum.inl i)))
      (funext fun i => (h2 _).trans (h1.1 (Sum.inr i)))⟩
    rw [← pushL_eq_zero (g := g), h2]
    refine h1.2 _ ((hMM x).2 hx) ?_
    rintro ⟨i | i, hi⟩
    · exact s'.pt_notMem i (by rw [show s'.pt i = g x from hi]; exact (hMM x).2 hx)
    · exact hoff' i (Or.inl (by rw [show s.addPt' s' g i = g x from hi]; exact (hMM x).2 hx))
  have hket : ∀ ξ : vfZero X M, et ξ = 0 ↔ ∀ y, (y ∈ range s.pt ∨ y ∈ range (s.addPt s' g)) → ξ.1.1 y = 0 :=
      fun ξ => by
    constructor
    · rintro h y (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact congrFun (congrArg Prod.fst h) i
      · exact congrFun (congrArg Prod.snd h) i
    · exact fun h => Prod.ext (funext fun i => h _ (Or.inl ⟨i, rfl⟩)) (funext fun i => h _ (Or.inr ⟨i, rfl⟩))
  have hket' : ∀ ξ : vfZero X M, et' ξ = 0 ↔ ∀ y, (y ∈ range s.pt ∨ y ∈ range (s.addPt s' g)) → ξ.1.1 y = 0 :=
      fun ξ => by
    constructor
    · intro h y hy
      rw [← pushL_eq_zero (g := g)]
      rcases (s.mem_points s' g y).1 hy with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [← hi]; exact congrFun (congrArg Prod.fst h) i
      · rw [← hi]; exact congrFun (congrArg Prod.snd h) i
    · intro h
      have h1 : ∀ y', (y' ∈ range s'.pt ∨ y' ∈ range (s.addPt' s' g)) → (pushL g ξ.1).1 y' = 0 := fun y' hy' => by
        obtain ⟨y, rfl⟩ := exists_preimage g y'
        exact (pushL_eq_zero _ y).2 (h y ((s.mem_points s' g y).2 hy'))
      exact Prod.ext (funext fun i => h1 _ (Or.inl ⟨i, rfl⟩)) (funext fun i => h1 _ (Or.inr ⟨i, rfl⟩))
  obtain ⟨n, hn⟩ := exists_equiv_of_ker et et' het het' fun ξ => (hket ξ).trans (hket' ξ).symm
  have hnJ : ∀ b, n (tanJ k s.pt (s.addPt s' g) b) = tanJ k' s'.pt (s.addPt' s' g) (n b) := fun b => by
    obtain ⟨ξ, rfl⟩ := het b
    let ξ' : vfZero X M := ⟨rotVF k ξ.1, fun x hx => by change k.J x _ = 0; rw [ξ.2 x hx, map_zero]⟩
    have e1 : tanJ k s.pt (s.addPt s' g) (et ξ) = et ξ' := rfl
    have e2 : ∀ y', (pushL g ξ'.1).1 y' = k'.J y' ((pushL g ξ.1).1 y') := fun y' => by
      obtain ⟨y, rfl⟩ := exists_preimage g y'
      rw [pushL_apply, pushL_apply]; exact hg.apply y _
    rw [e1, hn, hn]
    exact Prod.ext (funext fun i => e2 _) (funext fun i => e2 _)
  -- the slice map of a vector field
  have key : ∀ (u : s.Fin (s.addPt s' g)) (u' : s'.Fin (s.addPt' s' g)) (ξ ζ : vfZero X M),
      mkH1 k' W' (Omega01.push hg (s.κ u.1 + dbarL k ξ.1)) = mkH1 k' W' (s'.κ u'.1) + mkH1 k' W' (dbarL k' (pushL g ζ.1)) →
      (∀ (a : X.S → E) (a' : X'.S → E), (∀ i, a (s.pt i) = s.ex i (u.2.1 i)) → (∀ i, a (s.addPt s' g i) = u.2.2 i) →
        (∀ i, a' (s'.pt i) = s'.ex i (u'.2.1 i)) → (∀ i, a' (s.addPt' s' g i) = u'.2.2 i) →
        (∀ y, a' (g y) + (dAt w y : E2 →L[ℝ] E) (ζ.1.1 y) = a y + (dAt w y : E2 →L[ℝ] E) (ξ.1.1 y)) →
        (eR.prodCongr c) (Φ (u, et ξ)) = Φ' (u', et' ζ)) := by
    intro u u' ξ ζ h1 a a' b1 b2 b3 b4 h2
    have e1 : Φ (u, et ξ) = (mkH1 k W (s.κ u.1 + dbarL k ξ.1), ev fun y => a y + (dAt w y : E2 →L[ℝ] E) (ξ.1.1 y)) := by
      refine (hΦ u.1 u.2.1 u.2.2 ξ.1 ξ.2).trans (Prod.ext (map_add _ _ _).symm (Prod.ext (funext fun i => ?_)
        (funext fun i => ?_)))
      · change _ = a (s.pt i) + _; rw [b1]
      · change _ = a (s.addPt s' g i) + _; rw [b2]
    have hζ : ∀ x ∈ M', (pushL g ζ.1).1 x = 0 := fun x hx => by
      obtain ⟨y, rfl⟩ := exists_preimage g x
      exact (pushL_eq_zero _ y).2 (ζ.2 y ((hMM y).1 hx))
    have hval : ∀ y', (dAt w' y' : E2 →L[ℝ] E) ((pushL g ζ.1).1 y') =
        (dAt w (g.symm y') : E2 →L[ℝ] E) (ζ.1.1 (g.symm y')) := fun y' => by
      obtain ⟨y, rfl⟩ := exists_preimage g y'
      rw [pushL_apply, dAt_dg hw hwd, g.symm_apply_apply]
    have e2 : Φ' (u', et' ζ) = (mkH1 k' W' (s'.κ u'.1) + mkH1 k' W' (dbarL k' (pushL g ζ.1)),
        ev' fun y => a' (g y) + (dAt w y : E2 →L[ℝ] E) (ζ.1.1 y)) := by
      refine (hΦ' u'.1 u'.2.1 u'.2.2 (pushL g ζ.1) hζ).trans (Prod.ext rfl (Prod.ext (funext fun i => ?_)
        (funext fun i => ?_)))
      · change s'.ex i (u'.2.1 i) + (dAt w' (s'.pt i) : E2 →L[ℝ] E) ((pushL g ζ.1).1 (s'.pt i)) =
          a' (g (g.symm (s'.pt i))) + (dAt w (g.symm (s'.pt i)) : E2 →L[ℝ] E) (ζ.1.1 (g.symm (s'.pt i)))
        rw [hval, g.apply_symm_apply, b3]
      · change u'.2.2 i + (dAt w' (s.addPt' s' g i) : E2 →L[ℝ] E) ((pushL g ζ.1).1 (s.addPt' s' g i)) =
          a' (g (g.symm (s.addPt' s' g i))) + (dAt w (g.symm (s.addPt' s' g i)) : E2 →L[ℝ] E)
            (ζ.1.1 (g.symm (s.addPt' s' g i)))
        rw [hval, g.apply_symm_apply, b4]
    rw [e1, e2, ← h1, funext h2, ← hc]
    rfl
  have r1 : PreservesRay (prodJ_sq (rotH1_sq (k := k) W) (valJ_sq (J := J) (w := w) (s.addPt s' g) s.pt))
      (prodJ_sq (rotH1_sq (k := k') W') (valJ_sq (J := J) (w := w') (s.addPt' s' g) s'.pt)) (eR.prodCongr c) :=
    PreservesRay.of_linear _ _ _ fun b => Prod.ext (map_smul eH Complex.I b.1) (hcJ b.2)
  have r2 : PreservesRay (prodJ_sq (s'.finJ_sq (s.addPt' s' g)) (tanJ_sq (k := k) (s.addPt s' g) s.pt))
      (prodJ_sq (s'.finJ_sq (s.addPt' s' g)) (tanJ_sq (k := k') (s.addPt' s' g) s'.pt))
      ((LinearEquiv.refl ℝ _).prodCongr n) := PreservesRay.of_linear _ _ _ fun b => Prod.ext rfl (hnJ b.2)
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, _, Φ.trans (eR.prodCongr c),
    ((LinearEquiv.refl ℝ _).prodCongr n).trans Φ', hΦr.trans r1, r2.trans hΦr', fun x => ?_, ?_⟩
  · obtain ⟨ξ, rfl⟩ := het x
    change (eR.prodCongr c) (Φ (0, et ξ)) = Φ' (0, n (et ξ))
    rw [hn]
    refine key 0 0 ξ ξ ?_ (fun _ => 0) (fun _ => 0) (fun i => (map_zero _).symm) (fun _ => rfl)
      (fun i => (map_zero _).symm) (fun _ => rfl) fun y => rfl
    change mkH1 k' W' (Omega01.push hg (s.κ 0 + _)) = mkH1 k' W' (s'.κ 0) + _
    rw [map_zero, map_zero, map_zero, zero_add, zero_add, dbarL_pushL hg]
  · rintro u u' a a' ⟨ξ, hξ, h1, h2⟩ b1 b2 b3 b4
    refine ⟨ξ, hξ, ?_, h2, h1⟩
    change (eR.prodCongr c) (Φ (u, et ⟨ξ, hξ⟩)) = Φ' (u', n 0)
    have e : n 0 = et' 0 := by rw [map_zero, map_zero]
    rw [e]
    refine key u u' ⟨ξ, hξ⟩ 0 ?_ a a' b1 b2 b3 b4 fun y => ?_
    · rw [← h1]
      change _ = _ + mkH1 k' W' (dbarL k' (pushL g 0))
      rw [map_zero, map_zero, map_zero, add_zero]
    · rw [h2 y]
      change _ + (dAt w y : E2 →L[ℝ] E) 0 = _
      rw [map_zero, add_zero]

end Change

end StabSlice

end Slices

end GWMemoir.General
