import SFT.AsymptoticOperator
import SFT.StableHamiltonianExamples

/-!
# Stable Hamiltonian structures on `S¹ × ℝ^{2m}` with prescribed asymptotic operators

Witnesses for the definitions of §18.2 and §18.3 of Fish–Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*.  Let `B(t) : ℝ^{2m} → ℝ^{2m}`, `t ∈ ℝ`, be smooth and `1`-periodic with `J₀ B(t)` symmetric.  On
`Q = (ℝ × ℝ^{2m}) / ℤ = S¹ × ℝ^{2m}` consider `λ = dz` and the closed `2`-form `ω` with `ω = ω₀` on `{0} × ℝ^{2m}`
and `i_R ω = 0` for `R(z, w) = (1, B(z) w)`.

## Main definitions

* `CylV m`: the space `ℝ × ℝ^{2m}`; `cylLattice m`: the subgroup `ℤ × {0}`; `CylQ m`: the quotient.
* `LoopData m`: a loop `B` as above; `LoopData.SH`: the structure `(λ, ω)`; `LoopData.CJ`: a compatible `J`.
* `LoopData.axisLoop`: `γ(t) = (t, 0)`; `LoopData.orb k`: the periodic orbit `([γ], k, k)`.
* `LoopData.coord`: special coordinates, the identity of `S¹ × ℝ^{2m}`.

## Main results

* `LoopData.isReebOrbit_orb`, `LoopData.coord_isFor`, `LoopData.coord_B`: `B^φ = B`.
* `LoopData.lemma_18_13_orb`: the statement of Lemma 18.13 holds for `([γ], k, k)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace
open GWMemoir

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ### The manifold `S¹ × ℝ^{2m}` -/

/-- `ℝ × ℝ^{2m}` with its inner product. -/
abbrev CylV (m : ℕ) : Type := WithLp 2 (ℝ × StdE m)

variable (m : ℕ)

/-- `ℝ × ℝ^{2m}` with the inner product and with the product norm. -/
def cylE : CylV m ≃L[ℝ] ℝ × StdE m := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (StdE m)

/-- The coordinate `z`. -/
def cylZ : CylV m →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (StdE m)).comp (cylE m : CylV m →L[ℝ] ℝ × StdE m)

/-- The coordinate `w`. -/
def cylW : CylV m →L[ℝ] StdE m :=
  (ContinuousLinearMap.snd ℝ ℝ (StdE m)).comp (cylE m : CylV m →L[ℝ] ℝ × StdE m)

/-- The point `(z, w)`. -/
def cylP (z : ℝ) (w : StdE m) : CylV m := (cylE m).symm (z, w)

variable {m}

@[simp] theorem cylZ_P (z : ℝ) (w : StdE m) : cylZ m (cylP m z w) = z :=
  congrArg Prod.fst ((cylE m).apply_symm_apply (z, w))

@[simp] theorem cylW_P (z : ℝ) (w : StdE m) : cylW m (cylP m z w) = w :=
  congrArg Prod.snd ((cylE m).apply_symm_apply (z, w))

theorem cylP_ZW (v : CylV m) : cylP m (cylZ m v) (cylW m v) = v := (cylE m).symm_apply_apply v

theorem cylV_ext {u v : CylV m} (h1 : cylZ m u = cylZ m v) (h2 : cylW m u = cylW m v) : u = v := by
  rw [← cylP_ZW u, ← cylP_ZW v, h1, h2]

theorem cylP_add (z z' : ℝ) (w w' : StdE m) : cylP m (z + z') (w + w') = cylP m z w + cylP m z' w' :=
  (cylE m).symm.map_add (z, w) (z', w')

variable (m) in
/-- The subgroup `ℤ × {0}`. -/
def cylLattice : TorusLattice (CylV m) where
  Λ :=
    { carrier := {v | ∃ k : ℤ, v = cylP m k 0}
      add_mem' := by
        rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
        exact ⟨k + l, by rw [← cylP_add]; push_cast; rw [add_zero]⟩
      zero_mem' := ⟨0, by
        have : cylP m ((0 : ℤ) : ℝ) 0 = (cylE m).symm 0 := by rw [Int.cast_zero]; rfl
        rw [this, map_zero]⟩
      neg_mem' := by
        rintro _ ⟨k, rfl⟩
        refine ⟨-k, ?_⟩
        have : cylP m ((-k : ℤ) : ℝ) 0 = (cylE m).symm (-((k : ℝ), 0)) := by
          rw [cylP]; congr 1; simp
        rw [this, map_neg]; rfl }
  sep := by
    rintro _ ⟨k, rfl⟩ h0
    have hk : k ≠ 0 := by
      rintro rfl
      apply h0
      have : cylP m ((0 : ℤ) : ℝ) 0 = (cylE m).symm 0 := by rw [Int.cast_zero]; rfl
      rw [this, map_zero]
    have h1 : ‖cylP m (k : ℝ) 0‖ = |(k : ℝ)| := by
      have := WithLp.prod_norm_sq_eq_of_L2 (cylP m (k : ℝ) 0)
      have e1 : (cylP m (k : ℝ) 0).fst = k := rfl
      have e2 : (cylP m (k : ℝ) 0).snd = 0 := rfl
      rw [e1, e2, norm_zero] at this
      have h2 : ‖cylP m (k : ℝ) 0‖ ^ 2 = ‖(k : ℝ)‖ ^ 2 := by rw [this]; ring
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
    rw [h1, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk

variable (m) in
/-- **The manifold `S¹ × ℝ^{2m}`** as a quotient of `ℝ × ℝ^{2m}`. -/
abbrev CylQ : Type := TorusQ (cylLattice m)

variable (m) in
/-- The projection. -/
def cylPi (y : CylV m) : CylQ m := torusPi (cylLattice m) y

theorem cylPi_eq_iff {y y' : CylV m} : cylPi m y = cylPi m y' ↔
    ((cylZ m y : ℝ) : S¹) = ((cylZ m y' : ℝ) : S¹) ∧ cylW m y = cylW m y' := by
  have h1 : cylPi m y = cylPi m y' ↔ y - y' ∈ (cylLattice m).Λ := by
    rw [← torus_pi_eq_zero_iff, map_sub, sub_eq_zero]; rfl
  rw [h1]
  constructor
  · rintro ⟨k, hk⟩
    have hz : cylZ m y - cylZ m y' = k := by rw [← map_sub, hk, cylZ_P]
    have hw : cylW m y - cylW m y' = 0 := by rw [← map_sub, hk, cylW_P]
    refine ⟨?_, sub_eq_zero.1 hw⟩
    rw [← sub_eq_zero, ← AddCircle.coe_sub, hz]; exact coe_int_eq_zero k
  · rintro ⟨hz, hw⟩
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    refine ⟨k, cylV_ext ?_ ?_⟩
    · rw [map_sub, cylZ_P, ← hk]; simp
    · rw [map_sub, cylW_P, hw, sub_self]

theorem cylPi_surjective : Surjective (cylPi m) := torus_pi_surjective _

theorem continuous_cylPi : Continuous (cylPi m) := torus_continuous_pi _

theorem isOpenMap_cylPi : IsOpenMap (cylPi m) := torus_isOpenMap_pi _

theorem hasMFDerivAt_cylPi (y : CylV m) :
    HasMFDerivAt 𝓘(ℝ, CylV m) 𝓘(ℝ, CylV m) (cylPi m) y (ContinuousLinearMap.id ℝ (CylV m)) :=
  torus_hasMFDerivAt_pi (cylLattice m) y

theorem contMDiff_cylPi : ContMDiff 𝓘(ℝ, CylV m) 𝓘(ℝ, CylV m) ∞ (cylPi m) := fun w => by
  set L := cylLattice m
  set x := torusPi L w
  set k : CylV m := torusLift L x - w with hk
  have h0 : torusPi L k = 0 := by rw [hk, map_sub, torus_pi_lift, sub_self]
  have h1 : ContMDiffAt 𝓘(ℝ, CylV m) 𝓘(ℝ, CylV m) ∞ (torusChart L x).symm (w + k) :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CylV m)) (n := ∞) x)
      (by change w + k ∈ torusB L x; rw [hk, add_sub_cancel]; exact torus_lift_mem L x)
  have h2 : ContMDiffAt 𝓘(ℝ, CylV m) 𝓘(ℝ, CylV m) ∞ (fun w : CylV m => w + k) w :=
    (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
  refine (h1.comp w h2).congr_of_eventuallyEq (Eventually.of_forall fun w' => ?_)
  change _ = torusPi L (w' + k)
  rw [map_add, h0, add_zero]
  rfl

/-! ### Periodic objects descend -/

/-- A function on `S¹ × ℝ^{2m}` from a function on `ℝ × ℝ^{2m}`. -/
def desc {X : Type*} (η : CylV m → X) (q : CylQ m) : X := η (torusLift (cylLattice m) q)

/-- `η(z, w)` depends on `z` modulo `1`. -/
def IsPer {X : Type*} (η : CylV m → X) : Prop := ∀ y y', cylPi m y = cylPi m y' → η y = η y'

theorem desc_pi {X : Type*} {η : CylV m → X} (h : IsPer η) (y : CylV m) : desc η (cylPi m y) = η y :=
  h _ _ (torus_pi_lift _ _)

/-- The charts are local inverses of the projection. -/
theorem chart_symm_eq (q : CylQ m) (y : CylV m) :
    (extChartAt 𝓘(ℝ, CylV m) q).symm y = cylPi m y := by
  rw [torus_extChart_symm]; rfl

theorem formChart_desc {k : ℕ} {η : CylV m → CylV m [⋀^Fin k]→L[ℝ] ℝ} (h : IsPer η) (q : CylQ m)
    {y : CylV m} (hy : y ∈ (extChartAt 𝓘(ℝ, CylV m) q).target) :
    formChart (E := CylV m) (desc η) q y = η y := by
  have h1 := formChart_torus_const (cylLattice m) (η y) q hy
  rw [← h1]
  have h2 : desc η ((extChartAt 𝓘(ℝ, CylV m) q).symm y) = η y := by
    rw [chart_symm_eq, desc_pi h]
  rw [formChart, h2]; rfl

theorem isSmoothForm_desc {k : ℕ} {η : CylV m → CylV m [⋀^Fin k]→L[ℝ] ℝ} (h : IsPer η)
    (hη : ContDiff ℝ ∞ η) : IsSmoothForm (E := CylV m) (desc η) := fun q =>
  hη.contDiffOn.congr fun _ hy => formChart_desc h q hy

theorem dForm_desc {k : ℕ} {η : CylV m → CylV m [⋀^Fin k]→L[ℝ] ℝ} (h : IsPer η)
    (hd : ∀ y, _root_.extDeriv η y = 0) : dForm (E := CylV m) (desc η) = 0 := by
  funext q
  rw [dForm_eq_chart]
  have h1 : formChart (E := CylV m) (desc η) q =ᶠ[𝓝 (extChartAt 𝓘(ℝ, CylV m) q q)] η := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, CylV m)) q).mem_nhds
      (mem_extChartAt_target q)] with y hy
    exact formChart_desc h q hy
  rw [h1.extDeriv_eq, hd]; rfl

/-! ### The data -/

variable (m) in
/-- A smooth `1`-periodic family `B(t)` of endomorphisms of `ℝ^{2m}` with `J₀ B(t)` symmetric. -/
structure LoopData where
  /-- the family -/
  B : ℝ → StdE m →L[ℝ] StdE m
  smooth : ContDiff ℝ ∞ B
  per : Periodic B 1
  symm : ∀ t u v, ⟪stdJ m (B t u), v⟫ = ⟪u, stdJ m (B t v)⟫

variable (m) in
/-- The covector `v ↦ ⟪J₀ x, w(v)⟫`, linear in `x`. -/
def omCov : StdE m →L[ℝ] CylV m →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (CylV m) (StdE m) ℝ).flip (cylW m)).comp ((innerSL ℝ).comp (stdJ m))

theorem omCov_apply (x : StdE m) (v : CylV m) : omCov m x v = ⟪stdJ m x, cylW m v⟫ := rfl

/-- `b ↦ dz ∧ b`, linear in `b`. -/
def zWedge : (CylV m →L[ℝ] ℝ) →L[ℝ] CylV m [⋀^Fin 2]→L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b => wedge (cylZ m) b
      map_add' := fun a b => by
        ext v
        change cylZ m (v 0) * (a (v 1) + b (v 1)) - cylZ m (v 1) * (a (v 0) + b (v 0)) =
          (cylZ m (v 0) * a (v 1) - cylZ m (v 1) * a (v 0)) +
            (cylZ m (v 0) * b (v 1) - cylZ m (v 1) * b (v 0))
        ring
      map_smul' := fun c b => by
        ext v
        change cylZ m (v 0) * (c * b (v 1)) - cylZ m (v 1) * (c * b (v 0)) =
          c * (cylZ m (v 0) * b (v 1) - cylZ m (v 1) * b (v 0))
        ring }

theorem zWedge_apply (b : CylV m →L[ℝ] ℝ) (u v : CylV m) :
    zWedge b ![u, v] = cylZ m u * b v - cylZ m v * b u := rfl

theorem inner_J_swap (u v : StdE m) : ⟪stdJ m u, v⟫ = -⟪stdJ m v, u⟫ := by
  rw [stdJ_skew, real_inner_comm]

theorem inner_J_self (u : StdE m) : ⟪stdJ m u, u⟫ = 0 := by
  have := inner_J_swap u u; linarith

theorem J_J (u : StdE m) : stdJ m (stdJ m u) = -u := (stdCS m).sq u

variable (m) in
/-- `ω₀(u, v) = ⟪J₀ w(u), w(v)⟫`. -/
def omZero : CylV m [⋀^Fin 2]→L[ℝ] ℝ :=
  { toFun := fun v => ⟪stdJ m (cylW m (v 0)), cylW m (v 1)⟫
    map_update_add' := fun v i x y => by
      fin_cases i <;> simp [Function.update, inner_add_left, inner_add_right]
    map_update_smul' := fun v i c x => by
      fin_cases i <;> simp [Function.update, inner_smul_left, inner_smul_right]
    cont := by fun_prop
    map_eq_zero_of_eq' := fun v i j h hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have h' : v 0 = v 1 := h
        change ⟪stdJ m (cylW m (v 0)), cylW m (v 1)⟫ = 0
        rw [h']; exact inner_J_self _
      · have h' : v 1 = v 0 := h
        change ⟪stdJ m (cylW m (v 0)), cylW m (v 1)⟫ = 0
        rw [h']; exact inner_J_self _
      · exact absurd rfl hij }

theorem omZero_apply (u v : CylV m) : omZero m ![u, v] = ⟪stdJ m (cylW m u), cylW m v⟫ := rfl

namespace LoopData

variable (b : LoopData m)

/-- The vector field `X(z, w) = B(z) w`. -/
def X (y : CylV m) : StdE m := b.B (cylZ m y) (cylW m y)

theorem contDiff_X : ContDiff ℝ ∞ b.X :=
  (b.smooth.comp (cylZ m).contDiff).clm_apply (cylW m).contDiff

theorem B_coe {s t : ℝ} (h : (s : S¹) = (t : S¹)) : b.B s = b.B t := by
  have h1 : b.per.lift (s : S¹) = b.per.lift (t : S¹) := congrArg _ h
  exact h1

theorem X_per : IsPer b.X := fun y y' h => by
  obtain ⟨h1, h2⟩ := cylPi_eq_iff.1 h
  rw [X, X, b.B_coe h1, h2]

/-- The form `ω_y(u, v) = ω₀(w(u) - z(u) X, w(v) - z(v) X)`. -/
def om (y : CylV m) : CylV m [⋀^Fin 2]→L[ℝ] ℝ := omZero m - zWedge (omCov m (b.X y))

theorem om_apply (y u v : CylV m) : b.om y ![u, v] = ⟪stdJ m (cylW m u), cylW m v⟫ -
    (cylZ m u * ⟪stdJ m (b.X y), cylW m v⟫ - cylZ m v * ⟪stdJ m (b.X y), cylW m u⟫) := rfl

theorem om_eq (y u v : CylV m) : b.om y ![u, v] =
    ⟪stdJ m (cylW m u - cylZ m u • b.X y), cylW m v - cylZ m v • b.X y⟫ := by
  rw [om_apply, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    inner_J_self, inner_J_swap (cylW m u) (b.X y)]
  ring

theorem contDiff_om : ContDiff ℝ ∞ b.om :=
  contDiff_const.sub (zWedge.contDiff.comp ((omCov m).contDiff.comp b.contDiff_X))

theorem om_per : IsPer b.om := fun y y' h => by rw [om, om, b.X_per y y' h]

/-- `dω = 0`. -/
theorem extDeriv_om (y : CylV m) : _root_.extDeriv b.om y = 0 := by
  have hB : HasFDerivAt b.B (fderiv ℝ b.B (cylZ m y)) (cylZ m y) :=
    (b.smooth.differentiable (by simp) _).hasFDerivAt
  have hX := (hB.comp y (cylZ m).hasFDerivAt).clm_apply (cylW m).hasFDerivAt
  have h1 : HasFDerivAt b.om (-(zWedge.comp ((omCov m).comp (fderiv ℝ b.X y)))) y := by
    have h2 : HasFDerivAt b.X (fderiv ℝ b.X y) y :=
      (b.contDiff_X.differentiable (by simp) y).hasFDerivAt
    exact (zWedge.hasFDerivAt.comp y ((omCov m).hasFDerivAt.comp y h2)).const_sub (omZero m)
  -- `DX(a) = z(a) c + B(z) w(a)`
  obtain ⟨c, hc⟩ : ∃ c : StdE m, ∀ a, fderiv ℝ b.X y a =
      cylZ m a • c + b.B (cylZ m y) (cylW m a) := by
    refine ⟨fderiv ℝ b.B (cylZ m y) 1 (cylW m y), fun a => ?_⟩
    have h2 : fderiv ℝ b.X y = _ := hX.fderiv
    rw [h2]
    have h3 : fderiv ℝ b.B (cylZ m y) (cylZ m a) = cylZ m a • fderiv ℝ b.B (cylZ m y) 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    change b.B (cylZ m y) (cylW m a) + fderiv ℝ b.B (cylZ m y) (cylZ m a) (cylW m y) = _
    rw [h3, _root_.smul_apply, add_comm]
  have h4 : ∀ a u v : CylV m, fderiv ℝ b.om y a ![u, v] =
      -(cylZ m u * ⟪stdJ m (fderiv ℝ b.X y a), cylW m v⟫ -
        cylZ m v * ⟪stdJ m (fderiv ℝ b.X y a), cylW m u⟫) := fun a u v => by
    rw [h1.fderiv]; rfl
  ext v
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [hv, extDeriv_two_apply h1.differentiableAt, h4, h4, h4, hc, hc, hc]
  change _ = (0 : ℝ)
  simp only [map_add, map_smul, inner_add_left, real_inner_smul_left]
  have s1 : ∀ p q : CylV m, ⟪stdJ m (b.B (cylZ m y) (cylW m p)), cylW m q⟫ =
      ⟪stdJ m (b.B (cylZ m y) (cylW m q)), cylW m p⟫ := fun p q => by
    rw [b.symm, real_inner_comm]
  rw [s1 (v 1) (v 0), s1 (v 2) (v 0), s1 (v 2) (v 1)]
  ring

theorem finrank_cylV : finrank ℝ (CylV m) = 2 * (m + 1) - 1 := by
  rw [(cylE m).toLinearEquiv.finrank_eq, finrank_prod, finrank_self, finrank_stdE]
  omega

/-- The coordinate vectors of `ℝ^{2m}`. -/
theorem omZero_basis (p q : Fin m × Fin 2) :
    ⟪stdJ m (EuclideanSpace.single p (1 : ℝ)), EuclideanSpace.single q (1 : ℝ)⟫ =
      if q.1 = p.1 then (if q.2 = 0 then (if p.2 = 1 then -1 else 0) else (if p.2 = 0 then 1 else 0))
      else 0 := by
  rw [EuclideanSpace.inner_single_right, one_mul, stdJ_apply]
  obtain ⟨i, a⟩ := p; obtain ⟨j, c⟩ := q
  by_cases h : j = i
  · subst h
    fin_cases a <;> fin_cases c <;> simp
  · fin_cases a <;> fin_cases c <;> simp [h]

theorem volume_om : IsVolume m (desc (fun _ : CylV m => covec (cylZ m)) : Form (CylV m) (CylQ m) 1)
    (desc b.om) := fun q => by
  set y := torusLift (cylLattice m) q
  change lamOmPow m (oneL _ (covec (cylZ m))).toLinearMap (twoLin (b.om y)) ≠ 0
  refine lamOmPow_ne_zero_of_symplecticTuple (twoLin_swap _) (r := cylP m 1 0)
    (e := fun p => cylP m 0 (EuclideanSpace.single p 1)) ?_ (fun p => ?_) (fun i j => ?_)
    fun i j c => ?_
  · change cylZ m _ = 1; rw [cylZ_P]
  · change cylZ m _ = 0; rw [cylZ_P]
  · rw [twoLin_apply, om_apply, cylZ_P, cylZ_P, cylW_P, cylW_P, omZero_basis]
    simp [eq_comm]
  · rw [twoLin_apply, om_apply, cylZ_P, cylZ_P, cylW_P, cylW_P, omZero_basis]
    fin_cases c <;> simp

/-- The Reeb vector field `R(z, w) = (1, B(z) w)`. -/
theorem isReebVector (y : CylV m) :
    IsReebVector (covec (cylZ m)) (b.om y) (cylP m 1 (b.X y)) where
  one := cylZ_P _ _
  ker v := by rw [om_eq, cylZ_P, cylW_P, one_smul, sub_self, map_zero, inner_zero_left]

theorem isPer_const {X : Type*} (x : X) : IsPer (fun _ : CylV m => x) := fun _ _ _ => rfl

/-- **The stable Hamiltonian structure `(dz, ω)` on `S¹ × ℝ^{2m}`.** -/
def SH : StableHamiltonian (CylV m) (CylQ m) (m + 1) where
  lam := desc fun _ => covec (cylZ m)
  om := desc b.om
  one_le := by omega
  dim := finrank_cylV
  smooth_lam := isSmoothForm_desc (isPer_const _) contDiff_const
  smooth_om := isSmoothForm_desc b.om_per b.contDiff_om
  closed := dForm_desc b.om_per b.extDeriv_om
  rank q := finrank_range_of_lamOmPow_ne_zero (m := m) (by rw [finrank_cylV]; omega) (twoLin_swap _)
    (b.volume_om q)
  volume := b.volume_om
  stable R hR q v := by
    have hd : finrank ℝ (CylV m) = 2 * m + 1 := by rw [finrank_cylV]; omega
    have hl : IsSmoothForm (E := CylV m) (desc fun _ : CylV m => covec (cylZ m)) :=
      isSmoothForm_desc (isPer_const _) contDiff_const
    have hRs : IsSmoothField R := isSmoothField_of_reeb hd hl
      (isSmoothForm_desc b.om_per b.contDiff_om) b.volume_om hR
    have h2 : (fun p => (desc (fun _ : CylV m => covec (cylZ m)) : Form (CylV m) (CylQ m) 1) p
        ![R p]) = fun _ => (1 : ℝ) := funext fun p => (hR p).one
    have h3 : dfun 𝓘(ℝ, CylV m) (fun _ : CylQ m => (1 : ℝ)) q v = 0 :=
      congrArg (fun L : CylV m →L[ℝ] ℝ => L v)
        (mfderiv_const (I := 𝓘(ℝ, CylV m)) (I' := 𝓘(ℝ, ℝ)))
    rw [lieDerivOne_eq hRs hl, h2, h3, dForm_desc (isPer_const _) fun y => extDeriv_const' _ _]
    simp

theorem reeb_pi (y : CylV m) : b.SH.reeb (cylPi m y) = cylP m 1 (b.X y) := by
  refine (b.SH.existsUnique_reebAt _).unique (b.SH.reeb_spec _) ?_
  have h1 : b.SH.om (cylPi m y) = b.om y := desc_pi b.om_per y
  have h2 : b.SH.lam (cylPi m y) = covec (cylZ m) := rfl
  rw [h1, h2]; exact b.isReebVector y

theorem mem_xi {q : CylQ m} {v : CylV m} : v ∈ b.SH.xi q ↔ cylZ m v = 0 := by
  rw [StableHamiltonian.mem_xi]; rfl

theorem om_pi (y u v : CylV m) : b.SH.om (cylPi m y) ![u, v] = b.om y ![u, v] := by
  have h1 : b.SH.om (cylPi m y) = b.om y := desc_pi b.om_per y
  rw [h1]

variable (m) in
/-- The inclusion `w ↦ (0, w)`. -/
def cylI : StdE m →L[ℝ] CylV m :=
  ((cylE m).symm : ℝ × StdE m →L[ℝ] CylV m).comp (ContinuousLinearMap.inr ℝ ℝ (StdE m))

/-- `J_y(u) = (0, J₀(w(u) - z(u) X(y)))`. -/
def Jy (y : CylV m) : CylV m →L[ℝ] CylV m :=
  ((cylI m).comp (stdJ m)).comp (cylW m - (cylZ m).smulRight (b.X y))

theorem Jy_apply (y u : CylV m) :
    b.Jy y u = cylP m 0 (stdJ m (cylW m u - cylZ m u • b.X y)) := rfl

theorem Jy_per : IsPer b.Jy := fun y y' h => by rw [Jy, Jy, b.X_per y y' h]

theorem contDiff_Jy : ContDiff ℝ ∞ b.Jy :=
  contDiff_const.clm_comp (contDiff_const.sub (contDiff_const.smulRight b.contDiff_X))

/-- **An admissible complex multiplication on `ξ`**: `J₀` on `{0} × ℝ^{2m}`. -/
def CJ : b.SH.CompatibleJ where
  J := desc b.Jy
  smooth q := by
    refine b.contDiff_Jy.contDiffOn.congr fun y hy => ?_
    have h1 := torus_tcc (cylLattice m) (symm_mem_chart_source q hy)
      (mem_chart_source (CylV m) ((extChartAt 𝓘(ℝ, CylV m) q).symm y))
    have h2 := torus_tcc (cylLattice m)
      (mem_chart_source (CylV m) ((extChartAt 𝓘(ℝ, CylV m) q).symm y)) (symm_mem_chart_source q hy)
    rw [endChart, coframeAt, frameAt, h1, h2, chart_symm_eq, desc_pi b.Jy_per]
    rfl
  reeb q := by
    obtain ⟨y, rfl⟩ := cylPi_surjective q
    rw [reeb_pi, desc_pi b.Jy_per, Jy_apply, cylW_P, cylZ_P, one_smul, sub_self, map_zero]
    exact map_zero (cylE m).symm
  mem_xi q v := by
    rw [mem_xi]; exact cylZ_P _ _
  sq q v hv := by
    obtain ⟨y, rfl⟩ := cylPi_surjective q
    rw [mem_xi] at hv
    rw [desc_pi b.Jy_per]
    refine cylV_ext ?_ ?_
    · rw [Jy_apply, cylZ_P, map_neg, hv, neg_zero]
    · rw [Jy_apply, cylW_P, Jy_apply, cylW_P, cylZ_P, zero_smul, sub_zero, hv, zero_smul, sub_zero,
        J_J, map_neg]
  symm q u hu v hv := by
    obtain ⟨y, rfl⟩ := cylPi_surjective q
    rw [mem_xi] at hu hv
    rw [om_pi, om_pi, desc_pi b.Jy_per, om_apply, om_apply, Jy_apply, Jy_apply, cylZ_P, cylZ_P, cylW_P,
      cylW_P, hu, hv, zero_smul, sub_zero, sub_zero, stdJ_skew, stdJ_skew m (cylW m v), J_J, J_J,
      inner_neg_right, inner_neg_right, real_inner_comm]
    ring
  pos q v hv h0 := by
    obtain ⟨y, rfl⟩ := cylPi_surjective q
    rw [mem_xi] at hv
    have hw : cylW m v ≠ 0 := fun h => h0 (cylV_ext (by rw [hv, map_zero]) (by rw [h, map_zero]))
    rw [om_pi, desc_pi b.Jy_per, om_apply, Jy_apply, cylZ_P, cylW_P, hv, zero_smul, sub_zero, stdJ_skew,
      J_J, inner_neg_right]
    have := real_inner_self_pos.2 hw
    linarith

theorem CJ_pi (y u : CylV m) : b.CJ.J (cylPi m y) u = b.Jy y u := by
  have : b.CJ.J (cylPi m y) = b.Jy y := desc_pi b.Jy_per y
  rw [this]

/-! ### The periodic orbits along the axis -/

/-- The curve `t ↦ (t, 0)`. -/
def axis (t : ℝ) : CylQ m := cylPi m (cylP m t 0)

theorem axis_per : Periodic (axis (m := m)) 1 := fun t => cylPi_eq_iff.2 (by
  rw [cylZ_P, cylZ_P, cylW_P, cylW_P]; exact ⟨AddCircle.coe_add_period 1 t, rfl⟩)

/-- `γ(t) = (t, 0)`. -/
def axisLoop : S¹ → CylQ m := axis_per.lift

theorem axisLoop_coe (t : ℝ) : (axisLoop (t : S¹) : CylQ m) = cylPi m (cylP m t 0) := rfl

/-- An affine path in `ℝ × ℝ^{2m}`, projected. -/
theorem hasMFDerivAt_pi_comp {c : ℝ → CylV m} {c' : CylV m} {t : ℝ} (hc : HasDerivAt c c' t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, CylV m) (fun s => cylPi m (c s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight c') := by
  have h1 := HasMFDerivAt.comp t (hasMFDerivAt_cylPi (c t)) hc.hasFDerivAt.hasMFDerivAt
  exact h1

theorem hasDerivAt_cylP {z : ℝ → ℝ} {w : ℝ → StdE m} {z' : ℝ} {w' : StdE m} {t : ℝ}
    (hz : HasDerivAt z z' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => cylP m (z s) (w s)) (cylP m z' w') t :=
  ((cylE m).symm : ℝ × StdE m →L[ℝ] CylV m).hasFDerivAt.comp_hasDerivAt t (hz.prodMk hw)

theorem isEmbeddedLoop_axis : IsEmbeddedLoop (CylV m) (axisLoop : S¹ → CylQ m) where
  smooth := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => cylP m t 0 :=
      ((cylE m).symm : ℝ × StdE m →L[ℝ] CylV m).contDiff.comp (contDiff_id.prodMk contDiff_const)
    exact contMDiff_cylPi.comp h1.contMDiff
  inj s t h := by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    have h1 := (cylPi_eq_iff.1 (show cylPi m (cylP m s 0) = cylPi m (cylP m t 0) from h)).1
    rwa [cylZ_P, cylZ_P] at h1
  immersion t h := by
    have h1 := hasMFDerivAt_pi_comp (hasDerivAt_cylP (hasDerivAt_id t) (hasDerivAt_const t (0 : StdE m)))
    have h2 := h1.mfderiv
    have h3 : ((1 : ℝ →L[ℝ] ℝ).smulRight (cylP m 1 0)) = (0 : ℝ →L[ℝ] CylV m) := h2.symm.trans h
    have h4 := congrArg (fun L : ℝ →L[ℝ] CylV m => cylZ m (L 1)) h3
    change cylZ m ((1 : ℝ) • cylP m 1 0) = cylZ m 0 at h4
    rw [one_smul, cylZ_P, map_zero] at h4
    exact one_ne_zero h4

/-- An integral curve of `τ R`. -/
theorem isCurveOn_pi {z : ℝ → ℝ} {w : ℝ → StdE m} {τ : ℝ} (hz : ∀ t, HasDerivAt z τ t)
    (hw : ∀ t, HasDerivAt w (τ • b.B (z t) (w t)) t) :
    IsCurveOn (fun q => τ • b.SH.reeb q) (fun t => cylPi m (cylP m (z t) (w t))) univ := fun t _ => by
  have h1 := hasMFDerivAt_pi_comp (hasDerivAt_cylP (hz t) (hw t))
  refine (h1.congr_mfderiv ?_).hasMFDerivWithinAt
  have h2 : τ • b.SH.reeb (cylPi m (cylP m (z t) (w t))) = cylP m τ (τ • b.B (z t) (w t)) := by
    rw [reeb_pi]
    refine cylV_ext ?_ ?_
    · rw [map_smul, cylZ_P, cylZ_P, smul_eq_mul, mul_one]
    · rw [map_smul, cylW_P, cylW_P, X, cylZ_P, cylW_P]
  rw [← h2]

theorem solvesReeb_axis : SolvesReeb b.SH (axisLoop : S¹ → CylQ m) 1 := by
  have h1 := b.isCurveOn_pi (z := fun t => t) (w := fun _ => 0) (τ := 1) (fun t => hasDerivAt_id t)
    (fun t => (hasDerivAt_const t (0 : StdE m)).congr_deriv (by simp))
  exact h1

/-- The embedded loop `γ(t) = (t, 0)`. -/
def axisEmb : EmbeddedLoop (CylV m) (CylQ m) := ⟨axisLoop, isEmbeddedLoop_axis⟩

variable (m) in
/-- **The orbit `([γ], k, k)`**, the `k`-fold covered axis. -/
def orb (k : ℕ) (hk : 1 ≤ k) : PeriodicOrbit (CylV m) (CylQ m) :=
  PeriodicOrbit.mk' axisEmb k k (by exact_mod_cast hk) hk

theorem axisEmb_mem (k : ℕ) (hk : 1 ≤ k) : axisEmb ∈ (orb m k hk).reps := rfl

theorem minPeriod_orb (k : ℕ) (hk : 1 ≤ k) : (orb m k hk).minPeriod = 1 := by
  have : (k : ℝ) ≠ 0 := by have : (0 : ℝ) < k := by exact_mod_cast hk
                           exact this.ne'
  exact div_self this

/-- **`([γ], k, k)` is a periodic orbit of `(dz, ω)`.** -/
theorem isReebOrbit_orb (k : ℕ) (hk : 1 ≤ k) : IsReebOrbit b.SH (orb m k hk) :=
  isReebOrbit_of (axisEmb_mem k hk) (by rw [minPeriod_orb]; exact b.solvesReeb_axis)

/-! ### Special coordinates -/

/-- The map `(z, w) ↦ ([z], w)`. -/
def toProd (y : CylV m) : S¹ × StdE m := covMap (cylE m y)

theorem toProd_per : IsPer (toProd (m := m)) := fun y y' h => by
  obtain ⟨h1, h2⟩ := cylPi_eq_iff.1 h
  exact Prod.ext h1 h2

variable (m) in
/-- The homeomorphism `Q → S¹ × ℝ^{2m}`. -/
def cylHomeo : CylQ m ≃ₜ S¹ × StdE m :=
  (Equiv.ofBijective (desc toProd) ⟨fun q q' h => by
      obtain ⟨y, rfl⟩ := cylPi_surjective q
      obtain ⟨y', rfl⟩ := cylPi_surjective q'
      rw [desc_pi toProd_per, desc_pi toProd_per] at h
      exact cylPi_eq_iff.2 ⟨congrArg (fun x : S¹ × StdE m => x.1) h,
        congrArg (fun x : S¹ × StdE m => x.2) h⟩, fun x => by
      obtain ⟨t, w⟩ := x
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
      refine ⟨cylPi m (cylP m t w), ?_⟩
      rw [desc_pi toProd_per, toProd, cylP, ContinuousLinearEquiv.apply_symm_apply]; rfl⟩).toHomeomorphOfContinuousOpen
    (by
      have hq : IsQuotientMap (cylPi m) :=
        isOpenMap_cylPi.isQuotientMap continuous_cylPi cylPi_surjective
      refine hq.continuous_iff.2 ?_
      have h1 : (desc (toProd (m := m))) ∘ cylPi m = toProd := funext (desc_pi toProd_per)
      change Continuous (desc (toProd (m := m)) ∘ cylPi m)
      rw [h1]; exact continuous_covMap.comp (cylE m).continuous)
    (fun U hU => by
      have h1 : desc (toProd (m := m)) '' U = toProd '' (cylPi m ⁻¹' U) := by
        ext x; constructor
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨y, rfl⟩ := cylPi_surjective q
          exact ⟨y, hq, (desc_pi toProd_per y).symm⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨cylPi m y, hy, desc_pi toProd_per y⟩
      change IsOpen (desc (toProd (m := m)) '' U)
      rw [h1]
      have h2 : IsOpenMap (toProd (m := m)) := by
        have h3 : IsOpenMap (covMap : ℝ × StdE m → S¹ × StdE m) :=
          (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap IsOpenMap.id
        exact h3.comp (cylE m).toHomeomorph.isOpenMap
      exact h2 _ (hU.preimage continuous_cylPi))

theorem cylHomeo_symm (t : ℝ) (w : StdE m) :
    (cylHomeo m).symm ((t : S¹), w) = cylPi m (cylP m t w) := by
  rw [Homeomorph.symm_apply_eq]
  change _ = desc toProd (cylPi m (cylP m t w))
  rw [desc_pi toProd_per, toProd, cylP, ContinuousLinearEquiv.apply_symm_apply]; rfl

theorem liftMap_cyl (y : ℝ × StdE m) :
    liftMap (cylHomeo m).toOpenPartialHomeomorph y = cylPi m ((cylE m).symm y) :=
  cylHomeo_symm y.1 y.2

theorem hasMFDerivAt_liftMap (y : ℝ × StdE m) :
    HasMFDerivAt 𝓘(ℝ, ℝ × StdE m) 𝓘(ℝ, CylV m) (liftMap (cylHomeo m).toOpenPartialHomeomorph) y
      ((cylE m).symm : ℝ × StdE m →L[ℝ] CylV m) := by
  have h1 := HasMFDerivAt.comp y (hasMFDerivAt_cylPi ((cylE m).symm y))
    ((cylE m).symm : ℝ × StdE m →L[ℝ] CylV m).hasFDerivAt.hasMFDerivAt
  rw [show liftMap (cylHomeo m).toOpenPartialHomeomorph = cylPi m ∘ (cylE m).symm from
    funext liftMap_cyl]
  exact h1

theorem liftD_cyl (y : ℝ × StdE m) : liftD (CylV m) (cylHomeo m).toOpenPartialHomeomorph y =
    ((cylE m).symm : ℝ × StdE m →L[ℝ] CylV m) := (hasMFDerivAt_liftMap y).mfderiv

theorem X_axis (t : ℝ) : b.X (cylP m t 0) = 0 := by rw [X, cylW_P, map_zero]

/-- **Special coordinates** along the axis: the identification `Q = S¹ × ℝ^{2m}`. -/
def coord : SpecialCoord b.CJ (stdCS m) where
  φ := (cylHomeo m).toOpenPartialHomeomorph
  axis _ := mem_univ _
  smooth y _ := by
    rw [show liftMap (cylHomeo m).toOpenPartialHomeomorph = cylPi m ∘ (cylE m).symm from
      funext liftMap_cyl]
    exact (contMDiff_cylPi.comp
      ((cylE m).symm : ℝ × StdE m →L[ℝ] CylV m).contDiff.contMDiff).contMDiffAt
  bij y _ := by rw [liftD_cyl]; exact (cylE m).symm.bijective
  xi t v := by
    rw [liftD_cyl, mem_xi]; exact cylZ_P 0 v
  complex t v := by
    rw [liftD_cyl]
    change b.CJ.J ((cylHomeo m).symm ((t : S¹), 0)) (cylP m 0 v) = cylP m 0 (stdJ m v)
    rw [cylHomeo_symm, CJ_pi, Jy_apply, X_axis, cylW_P, cylZ_P, smul_zero, sub_zero]
  isom t v w := by
    rw [liftD_cyl]
    change b.SH.om ((cylHomeo m).symm ((t : S¹), 0)) ![cylP m 0 v,
      b.CJ.J ((cylHomeo m).symm ((t : S¹), 0)) (cylP m 0 w)] = _
    rw [cylHomeo_symm, CJ_pi, om_pi, Jy_apply, X_axis, cylW_P, cylZ_P, smul_zero, sub_zero, om_eq,
      X_axis, cylW_P, cylW_P, smul_zero, smul_zero, sub_zero, sub_zero, stdJ_skew, J_J,
      inner_neg_right, neg_neg]

theorem coord_loop : b.coord.loop = axisLoop := funext fun t => by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact cylHomeo_symm t 0

theorem coord_isFor (k : ℕ) (hk : 1 ≤ k) : b.coord.IsFor (orb m k hk) :=
  ⟨axisEmb, axisEmb_mem k hk, b.coord_loop⟩

theorem coord_field (y : ℝ × StdE m) : b.coord.field 1 y = (1, b.B y.1 y.2) := by
  refine (b.coord.bij y (mem_univ _)).1 ?_
  refine (b.coord.D_field 1 (mem_univ _)).trans ?_
  change _ = liftD (CylV m) (cylHomeo m).toOpenPartialHomeomorph y _
  rw [liftD_cyl, one_smul]
  change b.SH.reeb (liftMap (cylHomeo m).toOpenPartialHomeomorph y) = cylP m 1 (b.B y.1 y.2)
  rw [liftMap_cyl, reeb_pi]
  congr 1

/-- **`B^φ = B`** for the coordinates `coord`. -/
theorem coord_B (t : ℝ) : b.coord.B 1 (t : S¹) = b.B t := by
  have hB : HasFDerivAt b.B (fderiv ℝ b.B t) t := (b.smooth.differentiable (by simp) _).hasFDerivAt
  have h1 : HasFDerivAt (fun y : ℝ × StdE m => b.B y.1 y.2) _ (t, 0) :=
    (HasFDerivAt.comp (t, (0 : StdE m)) (f := Prod.fst) hB hasFDerivAt_fst).clm_apply hasFDerivAt_snd
  have h2 := (hasFDerivAt_const (1 : ℝ) (t, (0 : StdE m))).prodMk h1
  have h3 : b.coord.field 1 = fun y : ℝ × StdE m => ((1 : ℝ), b.B y.1 y.2) := funext b.coord_field
  have h4 := h2.unique (h3 ▸ b.coord.hasFDerivAt_field 1 t)
  ext1 v
  rw [SpecialCoord.B_coe, ← h4]
  change b.B t v + (fderiv ℝ b.B t 0) 0 = b.B t v
  rw [map_zero, add_zero]

/-- **The statement of Lemma 18.13 holds** for the orbits `([γ], k, k)`. -/
theorem lemma_18_13_orb (k : ℕ) (hk : 1 ≤ k) : lemma_18_13 b.CJ (orb m k hk) (stdCS m) :=
  lemma_18_13_of (b.coord_isFor k hk)

end LoopData

end SFT
