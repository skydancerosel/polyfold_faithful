import GWMemoir.General.Theorem112StabilizationHomology
import GWMemoir.General.ConstantIntegralSheet
import GWMemoir.General.ConstantIntegralManifold
import GWMemoir.Torus4ZI1
import Polyfold.Chapter9.SubmanifoldTangentImage

/-!
# The form `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` where the evaluation maps agree

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12.  Let `ev : Z → M³` be an sc-smooth map into the cube of a closed
manifold, given on a polyfold structure of `Z` by a map `f` on the objects, with the components `f₁, f₂, f₃`.  If the components agree on a
finite-dimensional submanifold `N` of the space of objects, then `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` is `f₁^*(α₁ ∧ α₂ ∧ α₃)` on the tangent spaces of `N`.
For the evaluation at three marked points this applies to spaces of constant maps.

* `tangentMap_eq_of_eqOn`, `imageVec_eq_of_eqOn`: maps which agree on `N` have the same tangent map on the tangent spaces of `N`;
* `componentObj h h' f i`, `isScSmoothMap_componentObj`: the components of `f`;
* `toStructure_pullback_component`: `ev_i^*α` on the structure;
* `tripleWedge hn α = α₁ ∧ α₂ ∧ α₃`, of degree `n = deg α₁ + deg α₂ + deg α₃`;
* **`ev_productForm_of_eqOn`**: the value of `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` on vectors tangent to `N`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Module Polyfold Polyfold.MPolyfold Polyfold.PolyfoldClass
open Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc

noncomputable section

namespace GWMemoir.General

universe u v

/-! ## 1. Maps which agree on a submanifold -/

section Tangent

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {S : MPolyfold Y} {f g : X → Y}

/-- **Maps which agree on `N` have the same tangent map on `T_yN`.** -/
theorem tangentMap_eq_of_eqOn (hf : P.IsScSmoothMap S f) (hg : P.IsScSmoothMap S g) {N : Set X} (h : EqOn f g N) {y : X} {v : P.TangentSpace}
    (hv : v ∈ P.submanifoldTangent N y) : tangentMap hf v = tangentMap hg v := by
  obtain ⟨hvy, d, hyd, hfix⟩ := hv
  have hvd : v ∈ P.tangentPreimage d.V := by change _ ∈ d.V; rw [hvy]; exact hyd
  have hs := d.isScPlusRetractionOn.isScSmoothOn
  have hmem : ∀ w ∈ d.V, d.s w ∈ N := fun w hw => by
    have : d.s w ∈ d.s '' d.V := ⟨w, hw, rfl⟩
    rw [d.image] at this; exact this.1
  have hfs : P.IsScSmoothOn S (f ∘ d.s) d.V := IsScSmoothOn.comp hf hs (mapsTo_univ _ _)
  have h1 := tangentMapOn_tangentMapOn_eq_of_eqOn hs (show P.IsScSmoothOn S f univ from hf) hfs d.isOpen subset_rfl subset_rfl (mapsTo_univ _ _)
    (fun w _ => rfl) hvd
  have h2 := tangentMapOn_tangentMapOn_eq_of_eqOn hs (show P.IsScSmoothOn S g univ from hg) hfs d.isOpen subset_rfl subset_rfl (mapsTo_univ _ _)
    (fun w hw => (h (hmem w hw)).symm) hvd
  have h3 : tangentMapOn hs v = v := hfix
  rw [h3] at h1 h2
  have e := h1.trans h2.symm
  rwa [show tangentMapOn (show P.IsScSmoothOn S f univ from hf) = tangentMap hf from tangentMapOn_univ hf,
    show tangentMapOn (show P.IsScSmoothOn S g univ from hg) = tangentMap hg from tangentMapOn_univ hg] at e

end Tangent

section Image

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] (h' : Y ≃ₜ M)
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {f g : X → Y}

/-- The vectors `Tf(v)`, read in the charts of `M`, agree too. -/
theorem imageVec_eq_of_eqOn (hf : P.IsScSmoothMap (manifoldMPolyfold I M h') f) (hg : P.IsScSmoothMap (manifoldMPolyfold I M h') g) {N : Set X}
    (h : EqOn f g N) {y : X} (hy : y ∈ N) {v : P.TangentSpace} (hv : v ∈ P.submanifoldTangent N y) : imageVec h' hf v = imageVec h' hg v := by
  rw [imageVec_eq h' hf hv.1, imageVec_eq h' hg hv.1, tangentMap_eq_of_eqOn hf hg h hv]
  have key : ∀ z z' : Y, z = z' → ∀ w, (tangentChartMap (isChart_manifoldChart h' (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) (h' z))) w).2 =
      (tangentChartMap (isChart_manifoldChart h' (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) (h' z'))) w).2 := by
    rintro z _ rfl w; rfl
  exact key _ _ (h hy) _

/-- `T_xX → F`, `v ↦ Tf(v)`, linear. -/
def imageLin (hf : P.IsScSmoothMap (manifoldMPolyfold I M h') f) (x : P.Level 1) : P.tangentFiber x →ₗ[ℝ] F :=
  ((tangentFiberModel (isChart_baseChart h' (liftLevelOneMap hf x)) (mem_baseChart_source h' (liftLevelOneMap hf x))).subtype ∘ₗ
    (tangentFiberLinearEquiv (isChart_baseChart h' (liftLevelOneMap hf x)) (mem_baseChart_source h' (liftLevelOneMap hf x))).toLinearMap) ∘ₗ
      (tangentFiberMap hf x : P.tangentFiber x →ₗ[ℝ] (manifoldMPolyfold I M h').tangentFiber (liftLevelOneMap hf x))

lemma imageLin_apply (hf : P.IsScSmoothMap (manifoldMPolyfold I M h') f) {x : P.Level 1} (v : P.tangentFiber x) :
    imageLin h' hf x v = imageVec h' hf v.1 := by
  obtain ⟨v, rfl⟩ := v
  change (tangentChartMap (isChart_baseChart h' _) (tangentFiberMap hf _ ⟨v, _⟩).1).2 = _
  rw [coe_tangentFiberMap_apply]
  rfl

lemma formPullback_formFamily (hf : P.IsScSmoothMap (manifoldMPolyfold I M h') f) {k : ℕ} (τ : ManifoldForm I M k) (x : P.Level 1) :
    MPolyfold.formPullback hf (formFamily h' τ) x = (valueAt τ (h' (f (P.levelVal 1 x)))).toAlternatingMap.compLinearMap (imageLin h' hf x) := rfl

end Image

/-! ## 2. The components of a map into a power -/

section Components

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {m : ℕ}
  {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ (Fin m → M))
  {Y : Type 1} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] (h' : Y ≃ₜ M)

/-- The model of `M^m`. -/
local notation "I^" => ModelWithCorners.pi fun _ : Fin m => I

lemma isScSmoothMap_projection (i : Fin m) :
    (manifoldMPolyfold I^ (Fin m → M) h).IsScSmoothMap (manifoldMPolyfold I M h') fun x : X => h'.symm (h x i) :=
  p1ev_isScSmoothMap_of_contMDiff h h' ((contMDiff_projection (I := I) (M := M) i).congr fun w => by simp)

variable {O : Type 1} [TopologicalSpace O] [T2Space O] [ParacompactSpace O] {P : MPolyfold O} {f : O → X}

/-- **The components `f_i` of `f : O → M^m`.** -/
def componentObj (f : O → X) (i : Fin m) (x : O) : Y := h'.symm (h (f x) i)

theorem isScSmoothMap_componentObj (hf : P.IsScSmoothMap (manifoldMPolyfold I^ (Fin m → M) h) f) (i : Fin m) :
    P.IsScSmoothMap (manifoldMPolyfold I M h') (componentObj h h' f i) :=
  (isScSmoothMap_projection h h' i).comp hf

variable {Z : Type 1} [TopologicalSpace Z] (p : PolyfoldStructure Z) {φ : p.X.Obj → X}
  (hφ : p.X.X.PObj.IsScSmoothMap (manifoldMPolyfold (ModelWithCorners.pi fun _ : Fin m => I) (Fin m → M) h) φ) (hinv : ∀ ψ : p.X.Mor, φ (p.X.X.src ψ) = φ (p.X.X.tgt ψ)) {G : Z → X}
  (hG : ∀ x, G (p.β (p.X.X.π x)) = φ x) {c : PolyfoldClass Z} (hp : (⟦p⟧ : PolyfoldClass Z) = c)

include hinv in
/-- The pulled back family belongs to a form on the structure. -/
lemma formPullback_component_mem {k : ℕ} (i : Fin m) (α : smoothForms I M k) :
    MPolyfold.formPullback (isScSmoothMap_componentObj h h' hφ i) (formFamily h' α.1) ∈ p.X.X.epForms k := by
  have e : MPolyfold.formPullback (isScSmoothMap_componentObj h h' hφ i) (formFamily h' α.1) =
      MPolyfold.formPullback hφ (MPolyfold.formPullback (isScSmoothMap_projection h h' i) (formFamily h' α.1)) :=
    formPullback_comp (isScSmoothMap_projection h h' i) hφ _
  rw [e]
  exact ((toTrivialFunctor p (manifoldMPolyfold I^ (Fin m → M) h) hφ hinv).formPullbackLin k
    ((toTrivialFunctor (manifoldStructure I^ (Fin m → M) h) (manifoldMPolyfold I M h') (isScSmoothMap_projection h h' i) fun _ => rfl).formPullbackLin k
      ⟨formFamily h' α.1, formFamily_mem_epForms h' α.2⟩)).2

set_option maxHeartbeats 1600000 in -- the structures of the manifolds are unfolded
/-- **`ev_i^*α` on the structure**: it is the family of forms `f_i^*α`. -/
theorem toStructure_pullback_component {k : ℕ} (i : Fin m) (α : smoothForms I M k) :
    ScForm.toStructure p hp (ScMap.pullback (componentMap h h' (toTrivialScMap p (manifoldMPolyfold I^ (Fin m → M) h) hφ hinv hG hp) i) k
      (toScFormₗ h' k α)) = p.X.epFormsInftyOf k 0 ⟨MPolyfold.formPullback (isScSmoothMap_componentObj h h' hφ i) (formFamily h' α.1),
        formPullback_component_mem h h' p hφ hinv i α⟩ := by
  have e1 : ScMap.pullback (projScMap (I := I) h h' i) k (toScFormₗ h' k α) = ScForm.mk (manifoldStructure I^ (Fin m → M) h) rfl
      ((manifoldStructure I^ (Fin m → M) h).X.epFormsInftyOf k 0
        ((toTrivialFunctor (manifoldStructure I^ (Fin m → M) h) (manifoldMPolyfold I M h') (isScSmoothMap_projection h h' i) fun _ => rfl).formPullbackLin k
          ⟨formFamily h' α.1, formFamily_mem_epForms h' α.2⟩)) := by
    have h1 := toStructure_pullback_toTrivialScMap (manifoldStructure I^ (Fin m → M) h) (manifoldMPolyfold I M h')
      (f := fun x : X => h'.symm (h x i)) (isScSmoothMap_projection h h' i) (fun _ => rfl) (F := fun x : X => h'.symm (h x i)) (fun _ => rfl) rfl k
      ((manifoldStructure I M h').X.epFormsInftyOf k 0 ⟨formFamily h' α.1, formFamily_mem_epForms h' α.2⟩)
    have h2 := h1.trans (EP.epFormsInftyPullback_of _ _ _ _)
    have h3 := ScForm.mk_toStructure (manifoldStructure I^ (Fin m → M) h) rfl (ScMap.pullback (projScMap (I := I) h h' i) k (toScFormₗ h' k α))
    exact h3.symm.trans (congrArg (ScForm.mk (manifoldStructure I^ (Fin m → M) h) rfl) h2)
  let ev : ScMap c (manifoldClass I^ (Fin m → M) h) := toTrivialScMap p (manifoldMPolyfold I^ (Fin m → M) h) hφ hinv hG hp
  have e2 := LinearMap.congr_fun (ScMap.pullback_comp (manifoldClass_isEffective h) ev (projScMap h h' i) k) (toScFormₗ h' k α)
  refine (congrArg (ScForm.toStructure p hp) (e2.trans (congrArg (ScMap.pullback ev k) e1))).trans ?_
  refine (toStructure_pullback_toTrivialScMap p (manifoldMPolyfold I^ (Fin m → M) h) hφ hinv hG hp k _).trans ((EP.epFormsInftyPullback_of _ _ _ _).trans ?_)
  exact congrArg (p.X.epFormsInftyOf k 0) (Subtype.ext (formPullback_comp (isScSmoothMap_projection h h' i) hφ _).symm)

end Components

/-! ## 3. Three factors -/

section Triple

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **`α₁ ∧ α₂ ∧ α₃`**, of degree `n = deg α₁ + deg α₂ + deg α₃`. -/
def tripleWedge {d : Fin 3 → ℕ} {n : ℕ} (hn : ∑ i, d i = n) (α : ∀ i, smoothForms I M (d i)) : smoothForms I M n :=
  (show d 0 + d 1 + d 2 = n by rw [← hn, Fin.sum_univ_three]) ▸ smoothWedge (smoothWedge (α 0) (α 1)) (α 2)

variable {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ (Fin 3 → M))
  {Y : Type 1} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] (h' : Y ≃ₜ M)

/-- The model of `M³`. -/
local notation "I^" => ModelWithCorners.pi fun _ : Fin 3 => I

/-- Three alternating forms, composed with linear maps which agree on the vectors `u`. -/
private lemma altWedge_three {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {k l r : ℕ} (a : W [⋀^Fin k]→ₗ[ℝ] ℝ)
    (b : W [⋀^Fin l]→ₗ[ℝ] ℝ) (e : W [⋀^Fin r]→ₗ[ℝ] ℝ) (L₀ L₁ L₂ : V →ₗ[ℝ] W) (u : Fin (k + l + r) → V) (h1 : ∀ j, L₁ (u j) = L₀ (u j))
    (h2 : ∀ j, L₂ (u j) = L₀ (u j)) :
    altWedge (altWedge (a.compLinearMap L₀) (b.compLinearMap L₁)) (e.compLinearMap L₂) u = altWedge (altWedge a b) e fun j => L₀ (u j) := by
  let ι : (Fin (k + l + r) → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ u
  have hι : ∀ j, ι (Pi.single j 1) = u j := fun j => by
    change Fintype.linearCombination ℝ u (Pi.single j 1) = u j
    rw [Fintype.linearCombination_apply_single, one_smul]
  have hL : ∀ L : V →ₗ[ℝ] W, (∀ j, L (u j) = L₀ (u j)) → L ∘ₗ ι = L₀ ∘ₗ ι := fun L hL => by
    refine (Pi.basisFun ℝ (Fin (k + l + r))).ext fun j => ?_
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, hι, hL]
  have hu : u = fun j => ι (Pi.single j 1) := funext fun j => (hι j).symm
  have e1 : (altWedge (altWedge (a.compLinearMap L₀) (b.compLinearMap L₁)) (e.compLinearMap L₂)).compLinearMap ι =
      (altWedge (altWedge a b) e).compLinearMap (L₀ ∘ₗ ι) := by
    rw [altWedge_compLinearMap, altWedge_compLinearMap, altWedge_compLinearMap, altWedge_compLinearMap, AlternatingMap.compLinearMap_assoc,
      AlternatingMap.compLinearMap_assoc, AlternatingMap.compLinearMap_assoc, hL L₁ h1, hL L₂ h2]
  have := DFunLike.congr_fun e1 (fun j => Pi.single j 1)
  rw [AlternatingMap.compLinearMap_apply, AlternatingMap.compLinearMap_apply] at this
  simp only [LinearMap.comp_apply, hι] at this
  exact this

variable {Z : Type 1} [TopologicalSpace Z] (p : PolyfoldStructure Z) {φ : p.X.Obj → X}
  (hφ : p.X.X.PObj.IsScSmoothMap (manifoldMPolyfold (ModelWithCorners.pi fun _ : Fin 3 => I) (Fin 3 → M) h) φ) (hinv : ∀ ψ : p.X.Mor, φ (p.X.X.src ψ) = φ (p.X.X.tgt ψ)) {G : Z → X}
  (hG : ∀ x, G (p.β (p.X.X.π x)) = φ x) {c : PolyfoldClass Z} (hp : (⟦p⟧ : PolyfoldClass Z) = c)

/-- **The value of `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` on vectors tangent to a submanifold on which the three components agree**: it is
`(α₁ ∧ α₂ ∧ α₃)(f₁(y))(Tf₁(v₁), …, Tf₁(v_n))`. -/
theorem ev_productForm_of_eqOn {d : Fin 3 → ℕ} {n : ℕ} (hn : ∑ i, d i = n) (hn0 : 0 < n) (α : ∀ i, smoothForms I M (d i)) {N : Set p.X.Obj}
    (hN : p.X.X.PObj.IsSmoothSubmanifold N) (heq : ∀ y ∈ N, ∀ i, h (φ y) i = h (φ y) 0) {y : p.X.Obj} (hy : y ∈ N)
    {v : Fin n → p.X.X.PObj.TangentSpace} (hv : ∀ j, v j ∈ p.X.X.PObj.submanifoldTangent N y) :
    (p.X.epFormsInftyEval n).ev (ScForm.toStructure p hp
      (productForm (componentMap h h' (toTrivialScMap p (manifoldMPolyfold I^ (Fin 3 → M) h) hφ hinv hG hp)) n fun i => toScFormₗ h' (d i) (α i))) v =
      valueAt (tripleWedge hn α).1 (h (φ y) 0) fun j => imageVec h' (isScSmoothMap_componentObj h h' hφ 0) (v j) := by
  have hn' : d 0 + d 1 + d 2 = n := by rw [← hn, Fin.sum_univ_three]
  subst hn'
  set ev := toTrivialScMap p (manifoldMPolyfold I^ (Fin 3 → M) h) hφ hinv hG hp with hev
  -- the product as a wedge product of forms on `Z`
  have e1 : productForm (componentMap h h' ev) (d 0 + d 1 + d 2) (fun i => toScFormₗ h' (d i) (α i)) =
      scWedge c (d 0 + d 1) (d 2) (scWedge c (d 0) (d 1) (ScMap.pullback (componentMap h h' ev 0) (d 0) (toScFormₗ h' (d 0) (α 0)))
        (ScMap.pullback (componentMap h h' ev 1) (d 1) (toScFormₗ h' (d 1) (α 1)))) (ScMap.pullback (componentMap h h' ev 2) (d 2) (toScFormₗ h' (d 2) (α 2))) := by
    refine DirectSum.of_injective (β := fun n => ScForm c n) (d 0 + d 1 + d 2) ?_
    refine (ofForm_productForm _ hn _).trans ?_
    refine Eq.trans ?_ ((congrArg (· * _) (ofForm_mul_ofForm _ _)).trans (ofForm_mul_ofForm _ _))
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rfl
  have hx : ∀ j, v j ∈ p.X.X.PObj.tangentFiber (p.X.X.PObj.tangentProj (v ⟨0, hn0⟩)) := fun j =>
    level_ext ((hv j).1.trans (hv ⟨0, hn0⟩).1.symm)
  rw [e1, toStructure_scWedge, toStructure_scWedge, toStructure_pullback_component, toStructure_pullback_component, toStructure_pullback_component,
    epWedge_of_of, epWedge_of_of]
  refine (p.X.epFormsInftyEval_of_zero _ _ hN hy hv).trans ?_
  refine (dif_pos hn0).trans ((dif_pos hx).trans ?_)
  set x := p.X.X.PObj.tangentProj (v ⟨0, hn0⟩) with hxdef
  have hxy : p.X.X.PObj.levelVal 1 x = y := (hv ⟨0, hn0⟩).1
  have hagree : ∀ i, EqOn (componentObj h h' φ i) (componentObj h h' φ 0) N := fun i z hz => congrArg h'.symm (heq z hz i)
  have hL : ∀ i j, imageLin h' (isScSmoothMap_componentObj h h' hφ i) x ⟨v j, hx j⟩ = imageLin h' (isScSmoothMap_componentObj h h' hφ 0) x ⟨v j, hx j⟩ :=
    fun i j => by rw [imageLin_apply, imageLin_apply]; exact imageVec_eq_of_eqOn h' _ _ (hagree i) hy (hv j)
  refine (altWedge_three _ _ _ (imageLin h' (isScSmoothMap_componentObj h h' hφ 0) x) (imageLin h' (isScSmoothMap_componentObj h h' hφ 1) x)
    (imageLin h' (isScSmoothMap_componentObj h h' hφ 2) x) (fun j => ⟨v j, hx j⟩) (hL 1) (hL 2)).trans ?_
  have hpt : ∀ i, h' (componentObj h h' φ i (p.X.X.PObj.levelVal 1 x)) = h (φ y) 0 := fun i => by
    rw [hxy, hagree i hy]; exact h'.apply_symm_apply _
  have hvec : (fun j => imageLin h' (isScSmoothMap_componentObj h h' hφ 0) x ⟨v j, hx j⟩) =
      fun j => imageVec h' (isScSmoothMap_componentObj h h' hφ 0) (v j) := funext fun j => imageLin_apply h' _ _
  rw [hvec]
  have key : ∀ q₀ q₁ q₂ q : M, q₀ = q → q₁ = q → q₂ = q → ∀ w : Fin (d 0 + d 1 + d 2) → F,
      altWedge (altWedge (valueAt (α 0).1 q₀).toAlternatingMap (valueAt (α 1).1 q₁).toAlternatingMap) (valueAt (α 2).1 q₂).toAlternatingMap w =
        valueAt (smoothWedge (smoothWedge (α 0) (α 1)) (α 2)).1 q w := by
    rintro _ _ _ q rfl rfl rfl w; rfl
  exact key _ _ _ _ (hpt 0) (hpt 1) (hpt 2) _

end Triple

end GWMemoir.General
