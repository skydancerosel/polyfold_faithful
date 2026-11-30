import GWMemoir.S2SecForm

/-!
# Rotations of `S²` and the section `f_u` at a rotated centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), for
`sphere3`, `Q = S²` with the standard structure `jStd` and the radial local addition
`ex(q, v) = (q + v)/‖q + v‖` (`ncM_localAddition`).

A rotation is a linear isometry `R` of `ℝ³` with `R(a × b) = Ra × Rb` (`IsRot`); it acts on `S²`
by `ρ = rotS R`, a smooth map of degree `1` with `ρ⁻¹ = rotS R⁻¹`.  Everything in `f_u` is
equivariant under `ρ`: the structure `jStd` (`jStd_rot`), the local addition (`ex_rot`), its
fibre derivative (`dex_rot`), the transport (`transport_rot`) and `∂̄` (`dbar_rot`).  Hence,
with `dρ = rotD R`,

  `f_ρ(dρ ∘ η) = dρ ∘ f_id(η)`  (**`s2Fu_rot`**),

so the section at the centre `u = ρ` is the section at `u = id` transported by the bundle map
`dρ : TS² → ρ*TS²`.

* `IsRot`, `IsRot.symm`, `halfTurn`, `isRot_halfTurn`, `halfTurn_ne_refl`: rotations, with the
  half-turn `(x, y, z) ↦ (−x, −y, z)` about the third axis as a witness `≠ id`;
* `rotS`, `contMDiff_rotS`, `rotS_symm_rotS`, `rotS_rotS_symm`, `rotS_neg`;
* `rotD` (`= mfderiv ρ`), `mfderiv_rotS_comp`, `incD_rotD`, `rotD_eq`, `rotD_symm_rotD`,
  `rotD_rotD_symm`;
* `jStd_rot`, `ex_rot`, `dex_rot`, `transport_rot`, `dbar_rot`, **`s2Fu_rot`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Rotations of `ℝ³` -/

/-- **A rotation**: a linear isometry of `ℝ³` preserving the cross product. -/
def IsRot (R : E3 ≃ₗᵢ[ℝ] E3) : Prop := ∀ a b : E3, R (crossL a b) = crossL (R a) (R b)

lemma IsRot.symm {R : E3 ≃ₗᵢ[ℝ] E3} (h : IsRot R) : IsRot R.symm := fun a b => by
  apply R.injective
  rw [h, R.apply_symm_apply, R.apply_symm_apply, R.apply_symm_apply]

/-- The signs of the half-turn about the third axis. -/
def halfTurnSign (i : Fin 3) : ℝ ≃ₗᵢ[ℝ] ℝ :=
  if i = 2 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

/-- **The half-turn** `(x, y, z) ↦ (−x, −y, z)` about the third axis. -/
def halfTurn : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrRight 2 halfTurnSign

lemma halfTurn_apply (v : E3) (i : Fin 3) : halfTurn v i = if i = 2 then v i else -v i := by
  change halfTurnSign i (v i) = _
  unfold halfTurnSign
  split_ifs <;> rfl

/-- The half-turn is a rotation. -/
theorem isRot_halfTurn : IsRot halfTurn := fun a b => by
  ext i
  fin_cases i <;>
    simp [halfTurn_apply, crossL_apply, cross_apply] <;> ring

/-- The half-turn is not the identity. -/
theorem halfTurn_ne_refl : halfTurn ≠ LinearIsometryEquiv.refl ℝ E3 := fun h => by
  have := congrArg (fun R : E3 ≃ₗᵢ[ℝ] E3 => R (EuclideanSpace.single 0 1) 0) h
  simp [halfTurn_apply] at this
  norm_num at this

/-! ## 2. The action on `S²` -/

variable (R : E3 ≃ₗᵢ[ℝ] E3)

lemma rot_mem_sphere (y : S2) : R (y : E3) ∈ Metric.sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm, R.norm_map, norm_eq_of_mem_sphere y]

/-- **The rotation `ρ` of `S²`**: `y ↦ R y`. -/
def rotS : S2 → S2 := Set.codRestrict (fun y : S2 => R (y : E3)) _ (rot_mem_sphere R)

@[simp] lemma rotS_coe (y : S2) : ((rotS R y : S2) : E3) = R (y : E3) := rfl

theorem contMDiff_rotS : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (rotS R) := by
  apply ContMDiff.codRestrict_sphere
  exact (R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff).comp
    (contMDiff_coe_sphere (n := 2))

@[simp] lemma rotS_symm_rotS (y : S2) : rotS R.symm (rotS R y) = y :=
  Subtype.ext (by simp)

@[simp] lemma rotS_rotS_symm (y : S2) : rotS R (rotS R.symm y) = y :=
  Subtype.ext (by simp)

lemma rotS_injective : Injective (rotS R) := fun a b h => by
  rw [← rotS_symm_rotS R a, h, rotS_symm_rotS]

lemma rotS_neg (y : S2) : rotS R (-y) = -rotS R y :=
  Subtype.ext (by simp [coe_neg_sphere])

/-! ## 3. The tangent map -/

/-- **The tangent map** `dρ_y : T_y S² → T_{ρ y} S²`. -/
def rotD (y : S2) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (rotS R) y

/-- **The chain rule for `ρ ∘ g`**, with no differentiability assumption on `g` (`ρ` is a
diffeomorphism). -/
theorem mfderiv_rotS_comp {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] (g : M → S2)
    (x : M) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (rotS R ∘ g) x = (rotD R (g x)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x) := by
  by_cases hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x
  · exact mfderiv_comp x ((contMDiff_rotS R _).mdifferentiableAt (by simp)) hg
  · have hn : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (rotS R ∘ g) x := fun h => hg (by
      have e : g = rotS R.symm ∘ (rotS R ∘ g) := funext fun y => (rotS_symm_rotS R (g y)).symm
      rw [e]
      exact ((contMDiff_rotS R.symm _).mdifferentiableAt (by simp)).comp x h)
    rw [mfderiv_zero_of_not_mdifferentiableAt hn, mfderiv_zero_of_not_mdifferentiableAt hg]
    ext w
    change (0 : E2) = rotD R (g x) 0
    rw [map_zero]

/-- `ι(ρ y) ∘ dρ_y = R ∘ ι(y)`, `ι` the inclusion `S² → ℝ³`. -/
theorem incD_rotD (y : S2) (v : E2) : incD (rotS R y) (rotD R y v) = R (incD y v) := by
  have e : (Subtype.val : S2 → E3) ∘ rotS R =
      (R.toContinuousLinearEquiv.toContinuousLinearMap : E3 → E3) ∘ Subtype.val := rfl
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, E2)) y
    ((contMDiff_coe_sphere (n := 2) (m := ∞) _).mdifferentiableAt (by simp))
    ((contMDiff_rotS R y).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (I' := 𝓘(ℝ, E3)) y
    (R.toContinuousLinearEquiv.toContinuousLinearMap.mdifferentiableAt (x := (y : E3)))
    ((contMDiff_coe_sphere (n := 2) (m := ∞) y).mdifferentiableAt (by simp))
  rw [e, h2, ContinuousLinearMap.mfderiv_eq] at h1
  exact (congrArg (fun L => L v) h1).symm

/-- `dρ_y = r(ρ y) ∘ R ∘ ι(y)`, `r` the tangent map of the radial retraction. -/
theorem rotD_eq (y : S2) (v : E2) : rotD R y v = retrD (rotS R y) (R (incD y v)) := by
  rw [← incD_rotD, retrD_incD]

/-- `dρ⁻¹_{ρ y} ∘ dρ_y = id`. -/
theorem rotD_symm_rotD (y : S2) (v : E2) : rotD R.symm (rotS R y) (rotD R y v) = v := by
  have h := mfderiv_rotS_comp R.symm (rotS R) y
  have e : rotS R.symm ∘ rotS R = id := funext (rotS_symm_rotS R)
  rw [e, mfderiv_id] at h
  exact (congrArg (fun L => L v) h).symm

/-- `dρ_y ∘ dρ⁻¹_{ρ y} = id`. -/
theorem rotD_rotD_symm (y : S2) (v : E2) : rotD R y (rotD R.symm (rotS R y) v) = v := by
  have h := mfderiv_rotS_comp R (rotS R.symm) (rotS R y)
  have e : rotS R ∘ rotS R.symm = id := funext (rotS_rotS_symm R)
  rw [e, mfderiv_id, rotS_symm_rotS] at h
  exact (congrArg (fun L => L v) h).symm

/-- `dρ_y` as a unit of `End(ℝ²)`, with inverse `dρ⁻¹_{ρ y}`. -/
def s2GenRotU (y : S2) : (E2 →L[ℝ] E2)ˣ where
  val := rotD R y
  inv := rotD R.symm (rotS R y)
  val_inv := ContinuousLinearMap.ext fun v => rotD_rotD_symm R y v
  inv_val := ContinuousLinearMap.ext fun v => rotD_symm_rotD R y v

/-! ## 4. Equivariance -/

variable {R}

/-- **`jStd` is invariant under a rotation**: `j(ρ y) ∘ dρ_y = dρ_y ∘ j(y)`. -/
theorem jStd_rot (hR : IsRot R) (y : S2) (v : E2) :
    jStdMap (rotS R y) (rotD R y v) = rotD R y (jStdMap y v) := by
  change retrD _ (crossL _ (incD _ (rotD R y v))) = _
  rw [incD_rotD, rotD_eq, jStdMap]
  simp only [ContinuousLinearMap.comp_apply]
  rw [incD_retrD_of_perp y (inner_crossL_self _ _), rotS_coe, hR]

/-- `j(y) ∘ dρ⁻¹_{ρ y} = dρ⁻¹_{ρ y} ∘ j(ρ y)`. -/
theorem jStd_rot_symm (hR : IsRot R) (y : S2) (v : E2) :
    jStdMap y (rotD R.symm (rotS R y) v) = rotD R.symm (rotS R y) (jStdMap (rotS R y) v) := by
  have h := jStd_rot hR.symm (rotS R y) v
  rwa [rotS_symm_rotS] at h

variable (R) in
/-- **The local addition is equivariant**: `ex(ρ q, dρ_q v) = ρ (ex(q, v))`. -/
theorem ex_rot (q : S2) (v : E2) :
    ncM_localAddition.ex ⟨rotS R q, rotD R q v⟩ = rotS R (ncM_localAddition.ex ⟨q, v⟩) := by
  apply Subtype.ext
  change ((ncM_localAddition.ex ⟨rotS R q, rotD R q v⟩ : S2) : E3) =
    R ((ncM_localAddition.ex ⟨q, v⟩ : S2) : E3)
  rw [ncM_localAddition_ex_coe, ncM_localAddition_ex_coe, incD_rotD, rotS_coe, ← map_add,
    R.norm_map, LinearIsometryEquiv.map_smul]

variable (R) in
/-- `ex(ρ q, w) = ρ (ex(q, dρ⁻¹ w))`. -/
theorem ex_rot' (q : S2) :
    (fun w : E2 => ncM_localAddition.ex ⟨rotS R q, w⟩) =
      rotS R ∘ (fun w : E2 => ncM_localAddition.ex ⟨q, w⟩) ∘ rotD R.symm (rotS R q) := by
  funext w
  have h := ex_rot R q (rotD R.symm (rotS R q) w)
  rw [rotD_rotD_symm] at h
  exact h

variable (R) in
/-- The chain rule for `g ∘ L`, `L` a linear isomorphism of `ℝ²`, with no differentiability
assumption on `g`. -/
theorem mfderiv_comp_clm (g : E2 → S2) (L L' : E2 →L[ℝ] E2) (h : ∀ w, L' (L w) = w)
    (h' : ∀ w, L (L' w) = w) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ L) v =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (L v)).comp L := by
  by_cases hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (L v)
  · rw [mfderiv_comp v hg L.mdifferentiableAt, ContinuousLinearMap.mfderiv_eq]
    rfl
  · have hn : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ L) v := fun hd => hg (by
      have e : g = (g ∘ L) ∘ L' := funext fun w => by simp only [comp_apply, h']
      have hd' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ L) (L' (L v)) := by rw [h]; exact hd
      rw [e]
      exact hd'.comp (L v) L'.mdifferentiableAt)
    rw [mfderiv_zero_of_not_mdifferentiableAt hn, mfderiv_zero_of_not_mdifferentiableAt hg]
    ext w
    rfl

/-- **The fibre derivative of the local addition is equivariant**:
`d(ex_{ρ p})(dρ_p v) = dρ_{ex(p, v)} ∘ d(ex_p)(v) ∘ dρ⁻¹_{ρ p}`. -/
theorem dex_rot (p : S2) (v : E2) :
    ncM_localAddition.dex (rotS R p) (rotD R p v) =
      (rotD R (ncM_localAddition.ex ⟨p, v⟩)).comp
        ((ncM_localAddition.dex p v).comp (rotD R.symm (rotS R p))) := by
  unfold LocalAddition.dex
  rw [ex_rot' R p, mfderiv_rotS_comp R _ (rotD R p v),
    mfderiv_comp_clm _ (rotD R.symm (rotS R p)) (rotD R p) (rotD_rotD_symm R p)
      (rotD_symm_rotD R p) (rotD R p v)]
  simp only [Function.comp_apply]
  rw [rotD_symm_rotD R p v]
  rfl

/-- **The transport is equivariant**:
`Γ(ρ p, dρ_p v) = dρ_{ex(p, v)} ∘ Γ(p, v) ∘ dρ⁻¹_{ρ p}`. -/
theorem transport_rot (hR : IsRot R) (p : S2) (v : E2) :
    ncM_localAddition.transport jStd (rotS R p) (rotD R p v) =
      (rotD R (ncM_localAddition.ex ⟨p, v⟩)).comp
        ((ncM_localAddition.transport jStd p v).comp (rotD R.symm (rotS R p))) := by
  unfold LocalAddition.transport
  rw [ex_rot, dex_rot]
  refine ContinuousLinearMap.ext fun w => ?_
  change (1 / 2 : ℝ) • (rotD R _ (ncM_localAddition.dex p v (rotD R.symm (rotS R p) w)) -
      jStdMap (rotS R (ncM_localAddition.ex ⟨p, v⟩)) (rotD R _ (ncM_localAddition.dex p v
        (rotD R.symm (rotS R p) (jStdMap (rotS R p) w))))) =
    rotD R _ ((1 / 2 : ℝ) • (ncM_localAddition.dex p v (rotD R.symm (rotS R p) w) -
      jStdMap (ncM_localAddition.ex ⟨p, v⟩) (ncM_localAddition.dex p v
        (jStdMap p (rotD R.symm (rotS R p) w)))))
  rw [← jStd_rot_symm hR, jStd_rot hR, map_smul, map_sub]

/-- `(a x b)⁻¹ = b⁻¹ x⁻¹ a⁻¹` for units `a`, `b`, with `Ring.inverse` (`0` off the units). -/
lemma ring_inverse_units_mul {M₀ : Type*} [MonoidWithZero M₀] (a b : M₀ˣ) (x : M₀) :
    Ring.inverse (↑a * x * ↑b) = ↑b⁻¹ * Ring.inverse x * ↑a⁻¹ := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [← Units.val_mul, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit]
    simp [mul_inv_rev, mul_assoc]
  · have hn : ¬ IsUnit (↑a * x * ↑b) := fun h => hx (by
      have e : x = ↑a⁻¹ * (↑a * x * ↑b) * ↑b⁻¹ := by simp [mul_assoc]
      rw [e]
      exact ((a⁻¹).isUnit.mul h).mul (b⁻¹).isUnit)
    rw [Ring.inverse_non_unit _ hn, Ring.inverse_non_unit _ hx, mul_zero, zero_mul]

variable (R) in
/-- `(dρ_q ∘ T ∘ dρ⁻¹_{ρ p})⁻¹ = dρ_p ∘ T⁻¹ ∘ dρ⁻¹_{ρ q}`. -/
lemma inverse_rot (q p : S2) (T : E2 →L[ℝ] E2) :
    Ring.inverse ((rotD R q).comp (T.comp (rotD R.symm (rotS R p)))) =
      (rotD R p).comp ((Ring.inverse T).comp (rotD R.symm (rotS R q))) := by
  have h := ring_inverse_units_mul (s2GenRotU R q) (s2GenRotU R p)⁻¹ T
  rw [inv_inv] at h
  exact h

/-- **`∂̄` is equivariant**: `∂̄(ρ ∘ w) = dρ ∘ ∂̄ w`. -/
theorem dbar_rot (hR : IsRot R) (w : sphere3.S → S2) (y : sphere3.S) :
    sphere3.dbar jStd (rotS R ∘ w) y = (rotD R (w y)).comp (sphere3.dbar jStd w y) := by
  have hT : sphere3.Tu (rotS R ∘ w) y = (rotD R (w y)).comp (sphere3.Tu w y) :=
    mfderiv_rotS_comp R w y
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [NodalSurface.dbar, hT]
  change (1 / 2 : ℝ) • (rotD R (w y) (sphere3.Tu w y v) + jStdMap (rotS R (w y))
      (rotD R (w y) (sphere3.Tu w y (sphere3.j.J y v)))) =
    rotD R (w y) ((1 / 2 : ℝ) • (sphere3.Tu w y v + jStdMap (w y)
      (sphere3.Tu w y (sphere3.j.J y v))))
  rw [jStd_rot hR, ← map_add, ← map_smul]

/-- **The section at a rotated centre** (Memoir (4.2), p. 102): for a rotation `ρ` of `S²`,
`f_ρ(dρ ∘ η) = dρ ∘ f_id(η)`, with `J = jStd` and the radial local addition. -/
theorem s2Fu_rot (hR : IsRot R) (η : Section E2 sphere3) (y : sphere3.S) :
    s2Fu jStd (rotS R) (fun x => rotD R x (η x)) y = (rotD R y).comp (s2Fu jStd ncMU η y) := by
  have hw : (fun x : sphere3.S => ncM_localAddition.ex ⟨rotS R x, rotD R x (η x)⟩) =
      rotS R ∘ fun x : sphere3.S => ncM_localAddition.ex ⟨ncMU x, η x⟩ :=
    funext fun x => ex_rot R x (η x)
  simp only [s2Fu]
  rw [hw, dbar_rot hR]
  erw [transport_rot hR, inverse_rot]
  refine ContinuousLinearMap.ext fun v => ?_
  change rotD R y (Ring.inverse (ncM_localAddition.transport jStd y (η y))
      (rotD R.symm (rotS R (ncM_localAddition.ex ⟨y, η y⟩)) (rotD R
        (ncM_localAddition.ex ⟨y, η y⟩) _))) = rotD R y (Ring.inverse
          (ncM_localAddition.transport jStd y (η y)) _)
  rw [rotD_symm_rotD]

end GWMemoir
