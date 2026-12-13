import GWMemoir.NTPatchAbs

/-!
# Finite products of models

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 and 4.23
(pp. 102, 118).  A nodal chart with several nodes patches the filled section from the models of
the components: a nonlinear model on every nonconstant component, a linear family at every
node.  This file takes finite products of the models of `GWMemoir.NTPatchAbs`: the product
`∏ᵢ fᵢ` of nonlinear models is a nonlinear model, and the product `p ↦ ∏ᵢ Tᵢ(πᵢ p)` of linear
families over `W`, pulled back to `V` by linear maps `πᵢ : V → W` of norm `≤ 1`, is a linear
family over `V`.

## Main definitions

* `ntPiOp T`: the product `∏ᵢ Tᵢ : ∏ᵢ Eᵢ → ∏ᵢ Fᵢ` of sc-operators (on `GWMemoir.finPiSc`);
  `ntPiPlus K`: the same for sc⁺-operators; `ntProjOp`, `ntSingleOp`: the coordinate projections
  and inclusions.
* `PModel.pi M`: the product `x ↦ (fᵢ(xᵢ))ᵢ` on `∏ᵢ Uᵢ` of nonlinear models.
* `PFam.pi π M`: the family `p ↦ ∏ᵢ Tᵢ(πᵢ p)` over `V`.

## Main results

* `nt_isFredholm_piMap`, `nt_finrank_piMap`: a finite product of Fredholm operators is
  Fredholm, and the index is the sum of the indices.
* **`nt_isScFredholm_piOp`**: a finite product of sc-Fredholm operators is sc-Fredholm, of index
  `∑ᵢ ind Tᵢ`.
* `nt_lacLvl_pi`, **`nt_prop_4_7_pi`**: a product of maps with `C^∞` level maps has `C^∞` level
  maps; Proposition 4.7 for products.
* **`PModel.pi_derivOpAt`**, `PModel.pi_index`: the linearization of the product at a smooth
  point is the product of the linearizations, of index the sum of the indices.
* `nt_isScSmooth_parMap_pi`, `nt_parFamCompact_pi`: sc-smoothness and the compactness property
  of the product family; `PFam.pi_index`; `PFam.piProj` for `V = W^ι`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter Module Topology
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Products of bounded operators -/

section PiLin

variable {ι : Type} [Fintype ι] {X Y : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
  [∀ i, NormedSpace ℝ (X i)] [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  (u : ∀ i, X i →L[ℝ] Y i)

/-- The kernel of a product is the product of the kernels. -/
def ntPiKerEquiv :
    LinearMap.ker (ContinuousLinearMap.piMap u : (∀ i, X i) →ₗ[ℝ] ∀ i, Y i) ≃ₗ[ℝ]
      ∀ i, LinearMap.ker (u i : X i →ₗ[ℝ] Y i) where
  toFun x i := ⟨x.1 i, congrFun x.2 i⟩
  invFun y := ⟨fun i => (y i).1, funext fun i => (y i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The range of a product is the product of the ranges. -/
lemma nt_range_piMap :
    LinearMap.range (ContinuousLinearMap.piMap u : (∀ i, X i) →ₗ[ℝ] ∀ i, Y i) =
      Submodule.pi univ fun i => LinearMap.range (u i : X i →ₗ[ℝ] Y i) := by
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_pi, mem_univ, true_imp_iff]
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, rfl⟩
  · intro h
    choose x hx using h
    exact ⟨x, funext hx⟩

/-- The cokernel of a product is the product of the cokernels. -/
def ntPiCokerEquiv :
    ((∀ i, Y i) ⧸ LinearMap.range (ContinuousLinearMap.piMap u : (∀ i, X i) →ₗ[ℝ] ∀ i, Y i))
      ≃ₗ[ℝ] ∀ i, Y i ⧸ LinearMap.range (u i : X i →ₗ[ℝ] Y i) := by
  classical
  exact (Submodule.quotEquivOfEq _ _ (nt_range_piMap u)).trans (Submodule.quotientPi _)

variable [∀ i, CompleteSpace (X i)] [∀ i, CompleteSpace (Y i)]

/-- **A finite product of Fredholm operators is Fredholm.** -/
theorem nt_isFredholm_piMap (hu : ∀ i, (u i).IsFredholm) :
    (ContinuousLinearMap.piMap u).IsFredholm := by
  have := fun i => (hu i).finite_ker
  have : ∀ i, FiniteDimensional ℝ (Y i ⧸ LinearMap.range (u i : X i →ₗ[ℝ] Y i)) :=
    fun i => (hu i).finite_coker
  refine isFredholm_of_banach _ (ntPiKerEquiv u).symm.finiteDimensional ?_
    (ntPiCokerEquiv u).symm.finiteDimensional
  have e : ((ContinuousLinearMap.piMap u).range : Set (∀ i, Y i)) =
      Set.pi univ fun i => ((u i).range : Set (Y i)) := by
    have := congrArg (fun S : Submodule ℝ (∀ i, Y i) => (S : Set (∀ i, Y i))) (nt_range_piMap u)
    simpa using this
  rw [e]
  exact isClosed_set_pi fun i _ => (hu i).isClosed_range

/-- **The index of a finite product is the sum of the indices.** -/
theorem nt_finrank_piMap (hu : ∀ i, (u i).IsFredholm) :
    (finrank ℝ (LinearMap.ker (ContinuousLinearMap.piMap u : (∀ i, X i) →ₗ[ℝ] ∀ i, Y i)) : ℤ) -
        finrank ℝ ((∀ i, Y i) ⧸
          LinearMap.range (ContinuousLinearMap.piMap u : (∀ i, X i) →ₗ[ℝ] ∀ i, Y i)) =
      ∑ i, ((finrank ℝ (LinearMap.ker (u i : X i →ₗ[ℝ] Y i)) : ℤ) -
        finrank ℝ (Y i ⧸ LinearMap.range (u i : X i →ₗ[ℝ] Y i))) := by
  have := fun i => (hu i).finite_ker
  have : ∀ i, FiniteDimensional ℝ (Y i ⧸ LinearMap.range (u i : X i →ₗ[ℝ] Y i)) :=
    fun i => (hu i).finite_coker
  rw [(ntPiKerEquiv u).finrank_eq, (ntPiCokerEquiv u).finrank_eq, finrank_pi_fintype,
    finrank_pi_fintype, Finset.sum_sub_distrib]
  push_cast
  rfl

omit [∀ i, CompleteSpace (X i)] [∀ i, CompleteSpace (Y i)] in
/-- The derivative of a product map is the product of the derivatives. -/
lemma nt_fderiv_pi (f : ∀ i, X i → Y i) (hf : ∀ i, Differentiable ℝ (f i)) (p₀ : ∀ i, X i) :
    fderiv ℝ (fun (x : ∀ i, X i) => fun i => f i (x i)) p₀ =
      ContinuousLinearMap.piMap fun i => fderiv ℝ (f i) (p₀ i) := by
  have hd : HasFDerivAt (𝕜 := ℝ) (fun (x : ∀ i, X i) => fun i => f i (x i))
      (ContinuousLinearMap.piMap fun i => fderiv ℝ (f i) (p₀ i)) p₀ :=
    hasFDerivAt_pi.2 fun i => ((hf i) (p₀ i)).hasFDerivAt.comp p₀
      (ContinuousLinearMap.proj (R := ℝ) (φ := X) i).hasFDerivAt
  exact hd.fderiv

end PiLin

/-! ## 2. Products of sc-operators -/

section PiOp

variable {ι : Type} [Fintype ι] {E F : ι → ScBanach}

/-- **The product `∏ᵢ Tᵢ : ∏ᵢ Eᵢ → ∏ᵢ Fᵢ` of sc-operators.** -/
def ntPiOp (T : ∀ i, ScOperator (E i) (F i)) : ScOperator (finPiSc E) (finPiSc F) where
  lvl m := ContinuousLinearMap.piMap fun i => T i m
  incl_comm m x := funext fun i => (T i).incl_comm m (x i)

lemma ntPiOp_apply (T : ∀ i, ScOperator (E i) (F i)) (m : ℕ) (x : (finPiSc E) m) (i : ι) :
    ntPiOp T m x i = T i m (x i) := rfl

/-- **The product of sc⁺-operators.** -/
def ntPiPlus (K : ∀ i, ScPlus (E i) (F i)) : ScPlus (finPiSc E) (finPiSc F) where
  lvl m := ContinuousLinearMap.piMap fun i => K i m
  incl_comm m x := funext fun i => (K i).incl_comm m (x i)

lemma ntPiPlus_apply (K : ∀ i, ScPlus (E i) (F i)) (m : ℕ) (x : (finPiSc E) m) (i : ι) :
    ntPiPlus K m x i = K i m (x i) := rfl

variable (E) in
/-- The coordinate `∏ₖ Eₖ → Eᵢ` as an sc-operator. -/
def ntProjOp (i : ι) : ScOperator (finPiSc E) (E i) where
  lvl m := ContinuousLinearMap.proj (R := ℝ) (φ := fun i => E i m) i
  incl_comm _ _ := rfl

variable (E) in
/-- The inclusion `Eᵢ → ∏ₖ Eₖ` as an sc-operator. -/
def ntSingleOp [DecidableEq ι] (i : ι) : ScOperator (E i) (finPiSc E) where
  lvl m := ContinuousLinearMap.single ℝ (fun i => E i m) i
  incl_comm m x := by
    funext j
    change (E j).incl m (Pi.single (M := fun i => E i (m + 1)) i x j) =
      Pi.single (M := fun i => E i m) i ((E i).incl m x) j
    by_cases h : j = i
    · subst h; simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne h, map_zero]

lemma nt_pi_toBase (m : ℕ) (x : (finPiSc E) m) (i : ι) :
    (finPiSc E).toBase m x i = (E i).toBase m (x i) :=
  congrFun (finPiScale_toBase (fun i => (E i).toScScale) m x) i

lemma nt_pi_mem_range_toBase {m : ℕ} {x : (finPiSc E) 0} :
    x ∈ range ((finPiSc E).toBase m) ↔ ∀ i, x i ∈ range ((E i).toBase m) := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, (nt_pi_toBase m y i).symm⟩
  · intro h
    choose y hy using h
    exact ⟨y, funext fun i => (nt_pi_toBase m y i).trans (hy i)⟩

lemma nt_pi_mem_smooth {x : (finPiSc E) 0} : x ∈ (finPiSc E).smooth ↔ ∀ i, x i ∈ (E i).smooth := by
  simp only [ScScale.mem_smooth_iff]
  constructor
  · intro h i m
    obtain ⟨y, hy⟩ := nt_pi_mem_range_toBase.1 ⟨_, (h m).choose_spec⟩ i
    exact ⟨y, hy⟩
  · intro h m
    obtain ⟨y, hy⟩ := nt_pi_mem_range_toBase (x := x) (m := m) |>.2 fun i => h i m
    exact ⟨y, hy⟩

/-- **A finite product of sc-Fredholm operators is sc-Fredholm, of index `∑ᵢ ind Tᵢ`.** -/
theorem nt_isScFredholm_piOp {T : ∀ i, ScOperator (E i) (F i)} (hT : ∀ i, IsScFredholm (T i)) :
    IsScFredholm (ntPiOp T) ∧ scIndex (ntPiOp T) = ∑ i, scIndex (T i) := by
  have hF := fun i => (isScFredholm_iff.1 (hT i)).1
  refine ⟨isScFredholm_iff.2 ⟨nt_isFredholm_piMap (fun i => T i 0) hF, fun m e he => ?_⟩, ?_⟩
  · refine nt_pi_mem_range_toBase.2 fun i => ?_
    exact (isScFredholm_iff.1 (hT i)).2 m (e i) (nt_pi_mem_range_toBase.1 he i)
  · exact nt_finrank_piMap (fun i => T i 0) hF

end PiOp

/-! ## 3. Products of nonlinear models -/

section Model

variable {ι : Type} [Fintype ι] {E F : ι → ScBanach}

/-- The product map `x ↦ (fᵢ(xᵢ))ᵢ`. -/
def ntPiMap (f : ∀ i, E i 0 → F i 0) (x : (finPiSc E) 0) : (finPiSc F) 0 := fun i => f i (x i)

lemma nt_pi_mem_lvlSet {U : ∀ i, Set (E i 0)} {m : ℕ} {x : (finPiSc E) m}
    (hx : x ∈ (finPiSc E).lvlSet (Set.pi univ U) m) (i : ι) : x i ∈ (E i).lvlSet (U i) m := by
  rw [ScBanach.mem_lvlSet, ← nt_pi_toBase]
  exact hx i (mem_univ i)

lemma nt_pi_mem_smoothLvl {m : ℕ} {x : (finPiSc E) m} (hs : x ∈ (finPiSc E).smoothLvl m)
    (i : ι) : x i ∈ (E i).smoothLvl m := by
  change (E i).toBase m (x i) ∈ (E i).smooth
  rw [← nt_pi_toBase]
  exact nt_pi_mem_smooth.1 hs i

variable {f : ∀ i, E i 0 → F i 0} (hf : ∀ i, LacLvl (f i))
include hf

/-- The level maps of a product are the products of the level maps. -/
lemma nt_levelMap_pi (m : ℕ) (x : (finPiSc E) m) :
    levelMap (ntPiMap f) m x = fun i => levelMap (f i) m (x i) :=
  levelMap_eq_of_toBase_eq (funext fun i =>
    (nt_pi_toBase (E := F) m (fun i => levelMap (f i) m (x i)) i).trans
      (((hf i).toBase m (x i)).trans (congrArg (f i) (nt_pi_toBase m x i).symm)))

/-- **A product of maps with `C^∞` level maps has `C^∞` level maps.** -/
theorem nt_lacLvl_pi : LacLvl (ntPiMap f) where
  mem m x := ⟨fun i => levelMap (f i) m (x i), funext fun i =>
    (nt_pi_toBase (E := F) m (fun i => levelMap (f i) m (x i)) i).trans
      (((hf i).toBase m (x i)).trans (congrArg (f i) (nt_pi_toBase m x i).symm))⟩
  cd m := by
    rw [funext (nt_levelMap_pi hf m)]
    exact contDiff_pi.2 fun i => ((hf i).cd m).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => E i m) i).contDiff

/-- **Proposition 4.7 for a product.** -/
theorem nt_prop_4_7_pi {U : ∀ i, Set (E i 0)} (hU : ∀ i, IsOpen (U i))
    (h47 : ∀ i, Prop_4_7 (U i) (f i)) : Prop_4_7 (Set.pi univ U) (ntPiMap f) := by
  refine ⟨(nt_lacLvl_pi hf).isScSmooth (isOpen_set_pi finite_univ fun i _ => hU i),
    fun m x hx hfx => nt_pi_mem_range_toBase.2 fun i => ?_⟩
  rw [nt_pi_toBase]
  refine (h47 i).2 m (x i) (nt_pi_mem_lvlSet hx i) ?_
  rw [← nt_pi_toBase]
  exact nt_pi_mem_range_toBase.1 hfx i

/-- **The linearization of a product at a smooth point is the product of the
linearizations.** -/
theorem nt_derivOpAt_pi {U : ∀ i, Set (E i 0)} (hU : ∀ i, IsOpen (U i))
    (hfs : IsScSmooth (Set.pi univ U) (ntPiMap f)) {x : (finPiSc E) 1}
    (hx : x ∈ (finPiSc E).lvlSet (Set.pi univ U) 1) (hs : x ∈ (finPiSc E).smoothLvl 1) :
    derivOpAt hfs hx hs = ntPiOp fun i =>
      derivOpAt ((hf i).isScSmooth (hU i)) (nt_pi_mem_lvlSet hx i) (nt_pi_mem_smoothLvl hs i) := by
  refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
  have hUo : IsOpen (Set.pi univ U) := isOpen_set_pi finite_univ fun i _ => hU i
  set p₀ := (finPiSc E).toBase 1 x
  have h1 := (nt_lacLvl_pi hf).fderiv_levelMap hUo hfs hx hs 0 (p₀ := p₀) rfl
  rw [funext (levelMap_zero (ntPiMap f))] at h1
  rw [← h1]
  funext i
  have h2 := (hf i).fderiv_levelMap (hU i) ((hf i).isScSmooth (hU i)) (nt_pi_mem_lvlSet hx i)
    (nt_pi_mem_smoothLvl hs i) 0 (p₀ := (E i).toBase 1 (x i)) rfl
  rw [funext (levelMap_zero (f i))] at h2
  rw [ntPiOp_apply, ← h2]
  have hdi : ∀ i, Differentiable ℝ (f i) := fun i => (hf i).contDiff.differentiable (by simp)
  have e := congrArg (fun L => L v i) (nt_fderiv_pi f hdi p₀)
  refine e.trans ?_
  change fderiv ℝ (f i) (p₀ i) (v i) = _
  rw [show p₀ i = (E i).toBase 1 (x i) from nt_pi_toBase 1 x i]

end Model

/-- **The product of nonlinear models** `x ↦ (fᵢ(xᵢ))ᵢ` on `∏ᵢ Uᵢ`. -/
def PModel.pi {ι : Type} [Fintype ι] {E F : ι → ScBanach} (M : ∀ i, PModel (E i) (F i)) :
    PModel (finPiSc E) (finPiSc F) where
  f := ntPiMap fun i => (M i).f
  U := Set.pi univ fun i => (M i).U
  hf := nt_lacLvl_pi fun i => (M i).hf
  hU := isOpen_set_pi finite_univ fun i _ => (M i).hU
  h47 := nt_prop_4_7_pi (fun i => (M i).hf) (fun i => (M i).hU) fun i => (M i).h47
  h423 x hx hs := by
    rw [nt_derivOpAt_pi (fun i => (M i).hf) (fun i => (M i).hU)]
    exact (nt_isScFredholm_piOp fun i => (M i).h423 _ _ _).1

namespace PModel

variable {ι : Type} [Fintype ι] {E F : ι → ScBanach} (M : ∀ i, PModel (E i) (F i))

lemma pi_f : (PModel.pi M).f = ntPiMap fun i => (M i).f := rfl

lemma pi_U : (PModel.pi M).U = Set.pi univ fun i => (M i).U := rfl

/-- **The linearization of the product model is the product of the linearizations.** -/
theorem pi_derivOpAt {x : (finPiSc E) 1} (hx : x ∈ (finPiSc E).lvlSet (PModel.pi M).U 1)
    (hs : x ∈ (finPiSc E).smoothLvl 1) :
    derivOpAt ((PModel.pi M).hf.isScSmooth (PModel.pi M).hU) hx hs = ntPiOp fun i =>
      derivOpAt ((M i).hf.isScSmooth (M i).hU) (nt_pi_mem_lvlSet hx i)
        (nt_pi_mem_smoothLvl hs i) :=
  nt_derivOpAt_pi (fun i => (M i).hf) (fun i => (M i).hU) _ hx hs

/-- **The index of the product model is the sum of the indices.** -/
theorem pi_index {x : (finPiSc E) 1} (hx : x ∈ (finPiSc E).lvlSet (PModel.pi M).U 1)
    (hs : x ∈ (finPiSc E).smoothLvl 1) :
    scIndex (derivOpAt ((PModel.pi M).hf.isScSmooth (PModel.pi M).hU) hx hs) =
      ∑ i, scIndex (derivOpAt ((M i).hf.isScSmooth (M i).hU) (nt_pi_mem_lvlSet hx i)
        (nt_pi_mem_smoothLvl hs i)) := by
  rw [pi_derivOpAt]
  exact (nt_isScFredholm_piOp fun i => (M i).h423 _ _ _).2

end PModel

/-! ## 4. Products of linear families -/

section Fam

variable {ι : Type} [Fintype ι] {E F : ι → ScBanach}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {r : ℝ}

/-- **The family `p ↦ ∏ᵢ Tᵢ(πᵢ p)` over `V`.** -/
def ntPiFam (π : ι → V →L[ℝ] W) (T : ∀ i, W → ScOperator (E i) (F i)) (p : V) :
    ScOperator (finPiSc E) (finPiSc F) :=
  ntPiOp fun i => T i (π i p)

lemma nt_norm_lt {π : V →L[ℝ] W} (hπ : ‖π‖ ≤ 1) {p : V} (hp : ‖p‖ < r) : ‖π p‖ < r :=
  ((π.le_opNorm p).trans (mul_le_of_le_one_left (norm_nonneg p) hπ)).trans_lt hp

/-- A coordinate projection of `∏ₖ W` (sup norm) has norm `≤ 1`. -/
lemma nt_norm_proj_le (i : ι) :
    ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => W) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_le_pi_norm x i

variable (V) in
/-- The coordinate `(p, (xₖ)ₖ) ↦ (πᵢ p, xᵢ)` of `V ⊕ ∏ₖ Eₖ` as an sc-operator. -/
def ntParCoord (π : V →L[ℝ] W) (i : ι) : ScOperator (parDom V (finPiSc E)) (parDom W (E i)) where
  lvl m := π.prodMap (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => E i m) i)
  incl_comm _ _ := rfl

lemma nt_parMap_pi (π : ι → V →L[ℝ] W) (T : ∀ i, W → ScOperator (E i) (F i))
    (z : (parDom V (finPiSc E)) 0) (i : ι) :
    parMap (ntPiFam π T) z i = parMap (T i) (ntParCoord V (π i) i 0 z) := rfl

/-- **The product family is sc-smooth.** -/
theorem nt_isScSmooth_parMap_pi (π : ι → V →L[ℝ] W) (hπ : ∀ i, ‖π i‖ ≤ 1)
    {T : ∀ i, W → ScOperator (E i) (F i)}
    (hT : ∀ i, IsScSmooth (parU W (E i) r) (parMap (T i))) :
    IsScSmooth (parU V (finPiSc E) r) (parMap (ntPiFam π T)) := by
  classical
  have hg : ∀ i ∈ (Finset.univ : Finset ι), IsScSmooth (parU V (finPiSc E) r)
      ((ntSingleOp F i 0) ∘ (parMap (T i) ∘ ntParCoord V (π i) i 0)) := fun i _ => by
    have h1 : IsScSmooth (parU V (finPiSc E) r) (parMap (T i) ∘ ntParCoord V (π i) i 0) :=
      IsScSmooth.comp isScDomain_parU isScDomain_parU (hT i)
        ((ntParCoord V (π i) i).isScSmooth isScDomain_parU) fun z hz =>
          nt_norm_lt (hπ i) (show ‖z.1‖ < r from hz)
    exact IsScSmooth.comp isScDomain_parU (isScDomain_univ _)
      ((ntSingleOp F i).isScSmooth (isScDomain_univ _)) h1 (mapsTo_univ _ _)
  refine (IsScSmooth.finsetSum isScDomain_parU Finset.univ hg).congr isScDomain_parU
    fun z _ => ?_
  change ∑ i, Pi.single (M := fun i => F i 0) i (parMap (T i) (ntParCoord V (π i) i 0 z)) =
    parMap (ntPiFam π T) z
  rw [← Finset.univ_sum_single (parMap (ntPiFam π T) z)]
  rfl

/-- A sequence in a finite product has a convergent subsequence if, in every coordinate, every
subsequence has a convergent subsequence. -/
lemma nt_exists_subseq_pi {X : ι → Type*} [∀ i, TopologicalSpace (X i)] (h : ℕ → ∀ i, X i)
    (H : ∀ (i : ι) (φ : ℕ → ℕ), StrictMono φ → ∃ (x : X i) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun j => h (φ (ψ j)) i) atTop (𝓝 x)) :
    ∃ (h₀ : ∀ i, X i) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  classical
  have key : ∀ s : Finset ι, ∃ (h₀ : ∀ i, X i) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i ∈ s, Tendsto (fun j => h (φ j) i) atTop (𝓝 (h₀ i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨h 0, id, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert a s has ih =>
      obtain ⟨h₀, φ, hφ, hlim⟩ := ih
      obtain ⟨x, ψ, hψ, hx⟩ := H a φ hφ
      refine ⟨Function.update h₀ a x, φ ∘ ψ, hφ.comp hψ, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Function.update_self]; exact hx
      · have hne : i ≠ a := fun e => has (e ▸ hi)
        rw [Function.update_of_ne hne]
        exact (hlim i hi).comp hψ.tendsto_atTop
  obtain ⟨h₀, φ, hφ, hlim⟩ := key Finset.univ
  exact ⟨h₀, φ, hφ, tendsto_pi_nhds.2 fun i => hlim i (Finset.mem_univ i)⟩

/-- **The compactness property of the product family.** -/
theorem nt_parFamCompact_pi (π : ι → V →L[ℝ] W) (hπ : ∀ i, ‖π i‖ ≤ 1)
    {T : ∀ i, W → ScOperator (E i) (F i)} (hT : ∀ i, ParFamCompact (T i) r) :
    ParFamCompact (ntPiFam π T) r := by
  intro p₀ hp₀ m a h y z har ha ⟨M, hM⟩ hD hy ⟨Mz, hz⟩
  have hyi : ∀ (i : ι) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun j => y (φ j) i) atTop (𝓝 0) := fun i φ hφ => by
    have := (((continuous_apply i : Continuous fun g : (∀ i, F i m) => g i)).tendsto 0).comp
      (hy.comp hφ.tendsto_atTop)
    exact this
  obtain ⟨h₀, φ, hφ, hlim⟩ := nt_exists_subseq_pi (X := fun i => E i m) h fun i φ hφ => by
    obtain ⟨x, ψ, hψ, hx⟩ := hT i (π i p₀) (nt_norm_lt (hπ i) hp₀) m (fun j => π i (a (φ j)))
      (fun j => h (φ j) i) (fun j => y (φ j) i) (fun j => z (φ j) i)
      (fun j => nt_norm_lt (hπ i) (har _))
      (((π i).continuous.tendsto p₀).comp (ha.comp hφ.tendsto_atTop))
      ⟨M, fun j => (norm_le_pi_norm (h (φ j)) i).trans (hM _)⟩
      (fun j => congrFun (hD (φ j)) i)
      (hyi i φ hφ) ⟨Mz, fun j => (norm_le_pi_norm (z (φ j)) i).trans (hz _)⟩
    exact ⟨x, ψ, hψ, hx⟩
  exact ⟨h₀, φ, hφ, hlim⟩

end Fam

/-- **The product of linear families** `p ↦ ∏ᵢ Tᵢ(πᵢ p)` over `V`, for linear maps
`πᵢ : V → W` of norm `≤ 1` (for `V = W^k` with the sup norm, the coordinate projections,
`nt_norm_proj_le`). -/
def PFam.pi {ι : Type} [Fintype ι] {E F : ι → ScBanach}
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {r : ℝ}
    (π : ι → V →L[ℝ] W) (hπ : ∀ i, ‖π i‖ ≤ 1) (M : ∀ i, PFam W (E i) (F i) r) :
    PFam V (finPiSc E) (finPiSc F) r where
  T := ntPiFam π fun i => (M i).T
  hT _ hp := (nt_isScFredholm_piOp fun i => (M i).hT _ (nt_norm_lt (hπ i) hp)).1
  hTs := nt_isScSmooth_parMap_pi π hπ fun i => (M i).hTs
  hTc := nt_parFamCompact_pi π hπ fun i => (M i).hTc

/-- **The product of linear families over `W^ι`** (sup norm), pulled back by the coordinate
projections. -/
def PFam.piProj {ι : Type} [Fintype ι] {E F : ι → ScBanach}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {r : ℝ}
    (M : ∀ i, PFam W (E i) (F i) r) : PFam (ι → W) (finPiSc E) (finPiSc F) r :=
  PFam.pi (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => W) i)
    nt_norm_proj_le M

namespace PFam

variable {ι : Type} [Fintype ι] {E F : ι → ScBanach}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {r : ℝ}
  (π : ι → V →L[ℝ] W) (hπ : ∀ i, ‖π i‖ ≤ 1) (M : ∀ i, PFam W (E i) (F i) r)

lemma pi_T (q : V) : (PFam.pi π hπ M).T q = ntPiOp fun i => (M i).T (π i q) := rfl

/-- **The index of the product family is the sum of the indices.** -/
theorem pi_index {p : V} (hp : ‖p‖ < r) :
    scIndex ((PFam.pi π hπ M).T p) = ∑ i, scIndex ((M i).T (π i p)) :=
  (nt_isScFredholm_piOp fun i => (M i).hT _ (nt_norm_lt (hπ i) hp)).2

end PFam

end GWMemoir
