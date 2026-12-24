import SFT.Index.Components
import SFT.SpecialCoordinates

/-!
# The characterization of the Conley–Zehnder index

**Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 18.23**: there is a unique family of maps
`μ_CZ : Σ(n) → ℤ`, `n ≥ 1`, with

1. arcs which are homotopic in `Σ(n)` have the same index;
2. `μ_CZ(α Φ) = μ_CZ(Φ) + 2 μ_M(α)` for loops `α` at `Id`;
3. `μ_CZ(Φ⁻¹) + μ_CZ(Φ) = 0`;
4. `μ_CZ(e^{πit} Id) = 1` on `ℝ²`;
5. `μ_CZ(Φ ⊕ Ψ) = μ_CZ(Φ) + μ_CZ(Ψ)`.

Here `ℝ²ⁿ` is `stdCS n`, with `ω = Σ dxᵢ ∧ dyᵢ`.

## Main results

* `exists_extension`: the extension of an arc by a path of maps without eigenvalue `1`.
* **`cz_eq_extension`**: the construction by extension: the index is the variation of `2 ρ`, the degree of `ρ²`, along the
  arc extended to `-Id` or to the hyperbolic normal form.
* **`IsCZFamily`**, **`isCZFamily_cz`**, **`isCZFamily_unique`**, **`theorem_18_23`**.
* `hypArc`, `cz_hypArc`: the hyperbolic arc has index `0`.
* **`joinedIn_nondeg_iff`**: `{det(1 - A) ≠ 0}` has the two components given by the sign.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped RealInnerProductSpace unitInterval

noncomputable section

namespace SFT

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => UnitAddCircle

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : ComplexStr F}

/-! ### Extension of arcs -/

/-- **The extension of an arc** `Φ` by a path `γ` from `Φ(1)` through maps without eigenvalue `1`. -/
theorem exists_extension (Φ : SpArc J) {B : Sp J} (γ : Path (Φ.path 1) B) (hγ : ∀ t, Nondeg (γ t)) :
    ∃ Ψ : SpArc J, Joined Φ Ψ ∧ Ψ.path 1 = B ∧
      circleVar (fun t => rho (Ψ.path t)) = circleVar (fun t => rho (Φ.path t)) + circleVar fun t => rho (γ t) := by
  let pr : ℝ → I := projIcc 0 1 zero_le_one
  have hpr : Continuous pr := continuous_projIcc
  let G : ℝ → Sp J := fun u => Φ.path (pr u) * (Φ.path 1)⁻¹ * γ (pr (u - 1))
  have hG : Continuous G := ((Φ.path.continuous.comp hpr).mul continuous_const).mul
    (γ.continuous.comp (hpr.comp (by fun_prop)))
  have pr_of_le : ∀ u : ℝ, u ≤ 0 → pr u = 0 := fun u hu => projIcc_of_le_left _ hu
  have pr_of_ge : ∀ u : ℝ, 1 ≤ u → pr u = 1 := fun u hu => projIcc_of_right_le _ hu
  have pr_mem : ∀ t : I, pr t = t := fun t => projIcc_val _ t
  have hG1 : ∀ u : ℝ, u ≤ 1 → G u = Φ.path (pr u) := fun u hu => by
    simp only [G]
    rw [pr_of_le (u - 1) (by linarith), γ.source, inv_mul_cancel_right]
  have hG2 : ∀ u : ℝ, 1 ≤ u → G u = γ (pr (u - 1)) := fun u hu => by
    simp only [G]
    rw [pr_of_ge u hu, mul_inv_cancel, one_mul]
  let H : I → SpArc J := fun s =>
    { path := ⟨fun t => G ((1 + s) * t), hG.comp (by fun_prop)⟩
      zero := by
        change G ((1 + s) * ((0 : I) : ℝ)) = 1
        rw [Icc.coe_zero, mul_zero, hG1 0 zero_le_one, pr_of_le 0 le_rfl, Φ.zero]
      nondeg := by
        change Nondeg (G ((1 + s) * ((1 : I) : ℝ)))
        rw [Icc.coe_one, mul_one, hG2 _ (by linarith [s.2.1])]; exact hγ _ }
  have hH : Continuous H := continuous_arc_family <| by
    change Continuous fun p : I × I => G ((1 + (p.1 : ℝ)) * p.2)
    exact hG.comp (by fun_prop)
  have hH0 : H 0 = Φ := SpArc.ext fun t => by
    change G ((1 + ((0 : I) : ℝ)) * t) = _
    rw [Icc.coe_zero, add_zero, one_mul, hG1 _ t.2.2, pr_mem]
  refine ⟨H 1, ⟨⟨⟨H, hH⟩, hH0, rfl⟩⟩, ?_, ?_⟩
  · change G ((1 + ((1 : I) : ℝ)) * ((1 : I) : ℝ)) = _
    rw [Icc.coe_one, mul_one, hG2 _ (by norm_num), add_sub_cancel_left, pr_of_ge 1 le_rfl, γ.target]
  · -- the variation adds up under concatenation
    let R : ℝ → S¹ := fun u => rho (G u)
    have hR : Continuous R := continuous_rho.comp hG
    obtain ⟨u₀, hu₀⟩ := surjective_coeCircle (R 0)
    obtain ⟨L, ⟨-, hL⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
      (⟨R, hR⟩ : C(ℝ, S¹)) 0 u₀ hu₀
    have hL' : ∀ u : ℝ, (L u : S¹) = R u := fun u => congrFun hL u
    have v1 : circleVar (fun t => rho ((H 1).path t)) = L 2 - L 0 := by
      have e : (fun t => rho ((H 1).path t)) = fun t : I => ((L (2 * t) : ℝ) : S¹) := funext fun t => by
        rw [hL']
        change rho (G ((1 + ((1 : I) : ℝ)) * t)) = rho (G (2 * t))
        rw [Icc.coe_one]; norm_num
      rw [e, circleVar_coe (by fun_prop), Icc.coe_one, Icc.coe_zero, mul_one, mul_zero]
    have v2 : circleVar (fun t => rho (Φ.path t)) = L 1 - L 0 := by
      have e : (fun t => rho (Φ.path t)) = fun t : I => ((L t : ℝ) : S¹) := funext fun t => by
        rw [hL']
        change _ = rho (G t)
        rw [hG1 _ t.2.2, pr_mem]
      rw [e, circleVar_coe (by fun_prop), Icc.coe_one, Icc.coe_zero]
    have v3 : circleVar (fun t => rho (γ t)) = L 2 - L 1 := by
      have e : (fun t => rho (γ t)) = fun t : I => ((L (1 + t) : ℝ) : S¹) := funext fun t => by
        rw [hL']
        change _ = rho (G (1 + t))
        rw [hG2 _ (by linarith [t.2.1]), add_sub_cancel_left, pr_mem]
      rw [e, circleVar_coe (by fun_prop), Icc.coe_one, Icc.coe_zero, add_zero]; norm_num
    rw [v1, v2, v3]; ring

/-- `cz` of an arc through an extension with vanishing correction term. -/
theorem cz_eq_variation (Φ : SpArc J) {B : Sp J} (γ : Path (Φ.path 1) B) (hγ : ∀ t, Nondeg (γ t))
    (hB : theta (cayleyS J (B : F →L[ℝ] F)) = 0) :
    (cz Φ : ℝ) = 2 * (circleVar (fun t => rho (Φ.path t)) + circleVar fun t => rho (γ t)) := by
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_extension Φ γ hγ
  rw [cz_joined h1, coe_cz, czReal, h2, hB, h3]; ring

/-- Two arcs with the same end point differ by a loop at `Id`. -/
theorem exists_loop_of_eq_end {Φ Ψ : SpArc J} (h : Φ.path 1 = Ψ.path 1) :
    ∃ (α : C(S¹, Sp J)) (hα : α 0 = 1), Ψ = loopMul α hα Φ := by
  let pr : ℝ → I := projIcc 0 1 zero_le_one
  have pr_mem : ∀ t : I, pr t = t := fun t => projIcc_val _ t
  let f : ℝ → Sp J := fun t => Ψ.path (pr t) * (Φ.path (pr t))⁻¹
  have hf : Continuous f :=
    (Ψ.path.continuous.comp continuous_projIcc).mul (Φ.path.continuous.comp continuous_projIcc).inv
  have h0 : f 0 = 1 := by
    have := pr_mem 0
    rw [Icc.coe_zero] at this
    simp only [f]; rw [this, Φ.zero, Ψ.zero, inv_one, mul_one]
  have h1 : f 1 = 1 := by
    have := pr_mem 1
    rw [Icc.coe_one] at this
    simp only [f]; rw [this, h, mul_inv_cancel]
  have hp : (0 : ℝ) < 1 := one_pos
  have : Fact ((0 : ℝ) < 1) := ⟨hp⟩
  let α : C(S¹, Sp J) := ⟨AddCircle.liftIco 1 0 f,
    AddCircle.liftIco_zero_continuous (h0.trans h1.symm) hf.continuousOn⟩
  have hα0 : α 0 = 1 := by
    have := AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) (f := f) (x := 0) ⟨le_rfl, one_pos⟩
    rw [AddCircle.coe_zero] at this
    exact this.trans h0
  have hα : ∀ t : I, α ((t : ℝ) : S¹) = f t := fun t => by
    rcases t.2.2.lt_or_eq with ht | ht
    · exact AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) (f := f) ⟨t.2.1, ht⟩
    · rw [ht, h1, show ((1 : ℝ) : S¹) = 0 from AddCircle.coe_period 1, hα0]
  refine ⟨α, hα0, SpArc.ext fun t => ?_⟩
  change _ = α ((t : ℝ) : S¹) * Φ.path t
  rw [hα]
  simp only [f]
  rw [pr_mem, inv_mul_cancel_right]

/-! ### The hyperbolic arc -/

section Hyperbolic

/-- `X` symmetric with `X² = 1` and `X J₀ = -J₀ X`: a real structure of `(F, J₀)`. -/
structure IsReflection (J : ComplexStr F) (X : F →L[ℝ] F) : Prop where
  symm : ∀ u v, ⟪X u, v⟫ = ⟪u, X v⟫
  sq : ∀ v, X (X v) = v
  anti : ∀ v, X (J.J v) = -J.J (X v)

variable {X : F →L[ℝ] F} (hX : IsReflection J X)
include hX

/-- `cosh a + sinh a X`. -/
def hypSp (a : ℝ) : Sp J := ⟨Real.cosh a • 1 + Real.sinh a • X, mem_Sp_iff.2 fun u v => by
  change ⟪J.J (Real.cosh a • u + Real.sinh a • X u), Real.cosh a • v + Real.sinh a • X v⟫ = _
  have h1 : ⟪J.J (X u), v⟫ = -⟪J.J u, X v⟫ := by rw [← hX.symm, hX.anti, inner_neg_left, neg_neg]
  have h2 : ⟪J.J (X u), X v⟫ = -⟪J.J u, v⟫ := by
    rw [← hX.symm, hX.anti, hX.sq, inner_neg_left]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2]
  linear_combination ⟪J.J u, v⟫ * Real.cosh_sq a⟩

theorem hypSp_apply (a : ℝ) (v : F) : (hypSp hX a : F →L[ℝ] F) v = Real.cosh a • v + Real.sinh a • X v := rfl

theorem continuous_hypSp : Continuous (hypSp hX) := by
  refine Continuous.subtype_mk ?_ _
  exact (Real.continuous_cosh.smul continuous_const).add (Real.continuous_sinh.smul continuous_const)

theorem nondeg_hypSp {a : ℝ} (ha : a ≠ 0) : Nondeg (hypSp hX a) := fun v hv => by
  rw [hypSp_apply] at hv
  have h1 : (Real.cosh a - 1) • v + Real.sinh a • X v = 0 := by
    calc _ = (Real.cosh a • v + Real.sinh a • X v) - v := by module
      _ = 0 := by rw [hv, sub_self]
  have h2 := congrArg X h1
  rw [map_add, map_smul, map_smul, hX.sq, map_zero] at h2
  have h3 : ((Real.cosh a - 1) ^ 2 - Real.sinh a ^ 2) • v = 0 := by
    calc _ = (Real.cosh a - 1) • ((Real.cosh a - 1) • v + Real.sinh a • X v) -
          Real.sinh a • ((Real.cosh a - 1) • X v + Real.sinh a • v) := by module
      _ = 0 := by rw [h1, h2]; simp
  refine (smul_eq_zero.1 h3).resolve_left ?_
  have h4 : 1 < Real.cosh a := Real.one_lt_cosh.2 ha
  have h5 : (Real.cosh a - 1) ^ 2 - Real.sinh a ^ 2 = 2 * (1 - Real.cosh a) := by
    linear_combination Real.cosh_sq a
  rw [h5]; intro h6; linarith

/-- **The hyperbolic arc** `t ↦ cosh(at) + sinh(at) X`, in suitable coordinates `diag(e^{at}, e^{-at})`. -/
def hypArc (a : ℝ) (ha : a ≠ 0) : SpArc J where
  path := ⟨fun t => hypSp hX (a * t), (continuous_hypSp hX).comp (by fun_prop)⟩
  zero := by
    change hypSp hX (a * ((0 : I) : ℝ)) = 1
    rw [Icc.coe_zero, mul_zero]
    refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
    rw [hypSp_apply, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero]; rfl
  nondeg := by
    change Nondeg (hypSp hX (a * ((1 : I) : ℝ)))
    rw [Icc.coe_one, mul_one]; exact nondeg_hypSp hX ha

/-- Conjugation with `J₀ = e^{iπ/2}` inverts the hyperbolic arc. -/
theorem hypArc_conj_rot (a : ℝ) (ha : a ≠ 0) :
    (hypArc hX a ha).conj (Sp.rot J (Real.pi / 2 * ((1 : I) : ℝ))) = (hypArc hX a ha).inv := SpArc.ext fun t => by
  change Sp.rot J (Real.pi / 2 * ((1 : I) : ℝ)) * hypSp hX (a * t) * (Sp.rot J (Real.pi / 2 * ((1 : I) : ℝ)))⁻¹ =
    (hypSp hX (a * t))⁻¹
  rw [Icc.coe_one, mul_one, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
  have hr : ∀ w, (Sp.rot J (Real.pi / 2) : F →L[ℝ] F) w = J.J w := fun w => by
    change Real.cos (Real.pi / 2) • w + Real.sin (Real.pi / 2) • J.J w = _
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
  change (hypSp hX (a * t) : F →L[ℝ] F) ((Sp.rot J (Real.pi / 2) : F →L[ℝ] F) ((hypSp hX (a * t) : F →L[ℝ] F) v)) =
    (Sp.rot J (Real.pi / 2) : F →L[ℝ] F) v
  rw [hr, hr, hypSp_apply, hypSp_apply]
  simp only [map_add, map_smul, hX.anti, hX.sq]
  match_scalars
  · linear_combination Real.cosh_sq (a * t)
  · ring

/-- The hyperbolic arc is homotopic in `Σ(n)` to its inverse. -/
theorem joined_hypArc_inv (a : ℝ) (ha : a ≠ 0) : Joined (hypArc hX a ha) (hypArc hX a ha).inv := by
  let H : I → SpArc J := fun s => (hypArc hX a ha).conj (Sp.rot J (Real.pi / 2 * s))
  have hH : Continuous H := continuous_arc_family <| by
    have h2 : Continuous fun p : I × I => Sp.rot J (Real.pi / 2 * p.1) := Sp.continuous_rot.comp (by fun_prop)
    exact (h2.mul ((hypArc hX a ha).path.continuous.comp continuous_snd)).mul h2.inv
  refine ⟨⟨⟨H, hH⟩, SpArc.ext fun t => ?_, hypArc_conj_rot hX a ha⟩⟩
  change Sp.rot J (Real.pi / 2 * ((0 : I) : ℝ)) * _ * (Sp.rot J (Real.pi / 2 * ((0 : I) : ℝ)))⁻¹ = _
  rw [Icc.coe_zero, mul_zero, Sp.rot_zero, one_mul, inv_one, mul_one]

/-- **The hyperbolic arc has index `0`.** -/
theorem cz_hypArc (a : ℝ) (ha : a ≠ 0) : cz (hypArc hX a ha) = 0 := by
  have h1 := cz_inv (hypArc hX a ha)
  rw [← cz_joined (joined_hypArc_inv hX a ha)] at h1
  omega

end Hyperbolic

/-! ### The standard spaces -/

/-- The standard basis of `ℝ²ⁿ`. -/
def stdB (n : ℕ) : OrthonormalBasis (Fin n × Fin 2) ℝ (GWMemoir.StdE n) := EuclideanSpace.basisFun _ ℝ

theorem inner_stdB {n : ℕ} (p : Fin n × Fin 2) (v : GWMemoir.StdE n) : ⟪stdB n p, v⟫ = v p := by
  rw [← (stdB n).repr_apply_apply]; rfl

theorem stdCS_apply {n : ℕ} (v : GWMemoir.StdE n) (p : Fin n × Fin 2) :
    (stdCS n).J v p = if p.2 = 0 then -v (p.1, 1) else v (p.1, 0) := rfl

theorem stdCS_stdB {n : ℕ} (i : Fin n) : (stdCS n).J (stdB n (i, 0)) = stdB n (i, 1) := PiLp.ext fun p => by
  obtain ⟨k, j⟩ := p
  rw [stdCS_apply]
  simp only [stdB, EuclideanSpace.basisFun_apply, PiLp.single_apply, Prod.mk.injEq]
  fin_cases j <;> simp

theorem cdim_stdCS (n : ℕ) : (stdCS n).cdim = n := by
  have h1 := (stdCS n).finrank_eq
  rw [GWMemoir.finrank_stdE] at h1; omega

/-- The inclusion of the first `n` planes. -/
def stdI₁ (n m : ℕ) : GWMemoir.StdE n →L[ℝ] GWMemoir.StdE (n + m) := LinearMap.toContinuousLinearMap
  { toFun := fun v => WithLp.toLp 2 fun p => Fin.addCases (motive := fun _ => ℝ) (fun i => v (i, p.2)) (fun _ => 0) p.1
    map_add' := fun u v => PiLp.ext fun p => by
      obtain ⟨k, j⟩ := p
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp
    map_smul' := fun r v => PiLp.ext fun p => by
      obtain ⟨k, j⟩ := p
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp }

/-- The inclusion of the last `m` planes. -/
def stdI₂ (n m : ℕ) : GWMemoir.StdE m →L[ℝ] GWMemoir.StdE (n + m) := LinearMap.toContinuousLinearMap
  { toFun := fun v => WithLp.toLp 2 fun p => Fin.addCases (motive := fun _ => ℝ) (fun _ => 0) (fun i => v (i, p.2)) p.1
    map_add' := fun u v => PiLp.ext fun p => by
      obtain ⟨k, j⟩ := p
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp
    map_smul' := fun r v => PiLp.ext fun p => by
      obtain ⟨k, j⟩ := p
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp }

variable {n m : ℕ}

@[simp] theorem stdI₁_left (v : GWMemoir.StdE n) (i : Fin n) (j : Fin 2) : stdI₁ n m v (Fin.castAdd m i, j) = v (i, j) := by
  change Fin.addCases (motive := fun _ => ℝ) (fun i => v (i, j)) (fun _ => 0) (Fin.castAdd m i) = _
  rw [Fin.addCases_left]
@[simp] theorem stdI₁_right (v : GWMemoir.StdE n) (i : Fin m) (j : Fin 2) : stdI₁ n m v (Fin.natAdd n i, j) = 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun i => v (i, j)) (fun _ => 0) (Fin.natAdd n i) = _
  rw [Fin.addCases_right]
@[simp] theorem stdI₂_left (v : GWMemoir.StdE m) (i : Fin n) (j : Fin 2) : stdI₂ n m v (Fin.castAdd m i, j) = 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun _ => 0) (fun i => v (i, j)) (Fin.castAdd m i) = _
  rw [Fin.addCases_left]
@[simp] theorem stdI₂_right (v : GWMemoir.StdE m) (i : Fin m) (j : Fin 2) :
    stdI₂ n m v (Fin.natAdd n i, j) = v (i, j) := by
  change Fin.addCases (motive := fun _ => ℝ) (fun _ => 0) (fun i => v (i, j)) (Fin.natAdd n i) = _
  rw [Fin.addCases_right]

theorem inner_std (u v : GWMemoir.StdE (n + m)) : ⟪u, v⟫ =
    (∑ i : Fin n, ∑ j, u (Fin.castAdd m i, j) * v (Fin.castAdd m i, j)) +
      ∑ i : Fin m, ∑ j, u (Fin.natAdd n i, j) * v (Fin.natAdd n i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_add]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

theorem inner_std' (u v : GWMemoir.StdE n) : ⟪u, v⟫ = ∑ i : Fin n, ∑ j, u (i, j) * v (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Two vectors of `ℝ²ⁿ⁺²ᵐ` agree if both parts agree. -/
theorem std_ext {u v : GWMemoir.StdE (n + m)} (h1 : ∀ i j, u (Fin.castAdd m i, j) = v (Fin.castAdd m i, j))
    (h2 : ∀ i j, u (Fin.natAdd n i, j) = v (Fin.natAdd n i, j)) : u = v := PiLp.ext fun p => by
  obtain ⟨k, j⟩ := p
  exact Fin.addCases (motive := fun k => u (k, j) = v (k, j)) (fun i => h1 i j) (fun i => h2 i j) k

/-- **The standard decomposition** `ℝ²ⁿ ⊕ ℝ²ᵐ = ℝ²⁽ⁿ⁺ᵐ⁾`. -/
def stdSplit (n m : ℕ) : Splitting (stdCS n) (stdCS m) (stdCS (n + m)) where
  i₁ := stdI₁ n m
  i₂ := stdI₂ n m
  isom₁ u v := by rw [inner_std, inner_std']; simp
  isom₂ u v := by rw [inner_std, inner_std']; simp
  orth u v := by rw [inner_std]; simp
  span w := ⟨WithLp.toLp 2 fun p => w (Fin.castAdd m p.1, p.2), WithLp.toLp 2 fun p => w (Fin.natAdd n p.1, p.2),
    std_ext (fun i j => by simp) (fun i j => by simp)⟩
  complex₁ v := std_ext (fun i j => by rw [stdI₁_left, stdCS_apply, stdCS_apply]; simp)
    (fun i j => by rw [stdI₁_right, stdCS_apply]; simp)
  complex₂ v := std_ext (fun i j => by rw [stdI₂_left, stdCS_apply]; simp)
    (fun i j => by rw [stdI₂_right, stdCS_apply, stdCS_apply]; simp)

/-! ### Theorem 18.23 -/

/-- **The properties of Theorem 18.23** for a family `μ_n : Σ(n) → ℤ`, `n ≥ 1`. -/
structure IsCZFamily (μ : ∀ n, SpArc (stdCS n) → ℤ) : Prop where
  /-- (1) arcs homotopic in `Σ(n)` have the same index -/
  homotopy : ∀ n, 1 ≤ n → ∀ Φ Ψ : SpArc (stdCS n), Joined Φ Ψ → μ n Φ = μ n Ψ
  /-- (2) `μ(α Φ) = μ(Φ) + 2 μ_M(α)` -/
  loop : ∀ n, 1 ≤ n → ∀ (α : C(S¹, Sp (stdCS n))) (hα : α 0 = 1) (Φ : SpArc (stdCS n)),
    μ n (loopMul α hα Φ) = μ n Φ + 2 * maslov α
  /-- (3) `μ(Φ⁻¹) + μ(Φ) = 0` -/
  inv : ∀ n, 1 ≤ n → ∀ Φ : SpArc (stdCS n), μ n Φ.inv + μ n Φ = 0
  /-- (4) `μ(e^{πit}) = 1` on `ℝ²` -/
  normalization : μ 1 (rotArc (stdCS 1) 1 one_ne_two_mul_int) = 1
  /-- (5) additivity for direct sums -/
  sum : ∀ n m, 1 ≤ n → 1 ≤ m → ∀ (Φ : SpArc (stdCS n)) (Ψ : SpArc (stdCS m)),
    μ (n + m) (sumArc (stdSplit n m) Φ Ψ) = μ n Φ + μ m Ψ

/-- **Theorem 18.23, existence.** -/
theorem isCZFamily_cz : IsCZFamily fun _ Φ => cz Φ where
  homotopy _ _ _ _ h := cz_joined h
  loop _ _ α hα Φ := cz_loop_mul α hα Φ
  inv _ _ Φ := cz_inv Φ
  normalization := by rw [cz_halfTurn, cdim_stdCS]; rfl
  sum n m _ _ Φ Ψ := cz_sum (stdSplit n m) Φ Ψ

/-- `(x, y) ↦ (y, x)` on `ℝ²`. -/
def swapR : GWMemoir.StdE 1 →L[ℝ] GWMemoir.StdE 1 := LinearMap.toContinuousLinearMap
  { toFun := fun v => WithLp.toLp 2 fun p => v (p.1, Equiv.swap 0 1 p.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem swapR_apply (v : GWMemoir.StdE 1) (p : Fin 1 × Fin 2) : swapR v p = v (p.1, Equiv.swap 0 1 p.2) := rfl

theorem isReflection_swapR : IsReflection (stdCS 1) swapR where
  symm u v := by
    rw [inner_std', inner_std']
    simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, swapR_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring
  sq v := PiLp.ext fun p => by rw [swapR_apply, swapR_apply, Equiv.swap_apply_self]
  anti v := PiLp.ext fun p => by
    obtain ⟨i, j⟩ := p
    change (stdCS 1).J v (i, Equiv.swap 0 1 j) = -((stdCS 1).J (swapR v) (i, j))
    rw [stdCS_apply, stdCS_apply, swapR_apply, swapR_apply]
    fin_cases j <;> simp

theorem log_three_ne_zero : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'

/-- The hyperbolic arc on `ℝ²` with end point of eigenvalues `3, 1/3`. -/
def hyp₁ : SpArc (stdCS 1) := hypArc isReflection_swapR (Real.log 3) log_three_ne_zero

theorem dg_std (a : Fin n × Fin 2 → ℝ) (v : GWMemoir.StdE n) (p : Fin n × Fin 2) : dg (stdB n) a v p = a p * v p := by
  rw [← inner_stdB, inner_dg, inner_stdB]

/-- The Cayley transform of the end point of `hyp₁` is `diag(2, -2)`. -/
theorem cayleyS_hyp₁ : cayleyS (stdCS 1) (hyp₁.path 1 : GWMemoir.StdE 1 →L[ℝ] GWMemoir.StdE 1) =
    dg (stdB 1) (hypVal 0) := by
  refine cayleyS_eq hyp₁.nondeg.isUnit fun v => ?_
  have h1 : ∀ w, (hyp₁.path 1 : GWMemoir.StdE 1 →L[ℝ] GWMemoir.StdE 1) w = (5 / 3 : ℝ) • w + (4 / 3 : ℝ) • swapR w :=
    fun w => by
      change Real.cosh (Real.log 3 * ((1 : I) : ℝ)) • w + Real.sinh (Real.log 3 * ((1 : I) : ℝ)) • swapR w = _
      rw [Icc.coe_one, mul_one, Real.cosh_log (by norm_num), Real.sinh_log (by norm_num)]
      norm_num
  rw [h1]
  refine PiLp.ext fun p => ?_
  obtain ⟨i, j⟩ := p
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [dg_std]
  change _ = -((stdCS 1).J _ (0, j))
  rw [stdCS_apply]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, swapR_apply, smul_eq_mul, hypVal]
  fin_cases j
  · simp; ring
  · simp; ring

/-- The representative of the second component: `e^{πit} ⊕ hyp₁`. -/
theorem cayleyS_sum_hyp₁ (m : ℕ) :
    cayleyS (stdCS (m + 1)) ((sumArc (stdSplit m 1) (rotArc (stdCS m) 1 one_ne_two_mul_int) hyp₁).path 1 :
      GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1)) = dg (stdB (m + 1)) (hypVal (Fin.natAdd m 0)) := by
  have h1 : cayleyS (stdCS m) ((rotArc (stdCS m) 1 one_ne_two_mul_int).path 1 :
      GWMemoir.StdE m →L[ℝ] GWMemoir.StdE m) = 0 := by
    change cayleyS (stdCS m) (Sp.rot (stdCS m) (Real.pi * 1 * ((1 : I) : ℝ)) : _ →L[ℝ] _) = 0
    rw [Icc.coe_one, mul_one, mul_one, cayleyS_rot (by rw [Real.sin_pi_div_two]; norm_num), Real.cos_pi_div_two]
    simp
  have h2 := cayleyS_sum (stdSplit m 1) (rotArc (stdCS m) 1 one_ne_two_mul_int).nondeg hyp₁.nondeg
  rw [h1, cayleyS_hyp₁] at h2
  refine h2.trans (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨u, v, rfl⟩ := (stdSplit m 1).span w
  rw [map_add, Splitting.sumL_i₁, Splitting.sumL_i₂]
  change stdI₁ m 1 0 + stdI₂ m 1 (dg (stdB 1) (hypVal 0) v) = dg (stdB (m + 1)) _ (stdI₁ m 1 u + stdI₂ m 1 v)
  have hne : ∀ i : Fin m, Fin.castAdd 1 i ≠ Fin.natAdd m 0 := fun i h => by
    have := congrArg Fin.val h
    simp at this; omega
  refine std_ext (fun i j => ?_) (fun i j => ?_)
  · rw [dg_std]
    simp only [PiLp.add_apply, stdI₁_left, stdI₂_left, hypVal, hne i, if_false]
    simp
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [dg_std]
    simp only [PiLp.add_apply, stdI₁_right, stdI₂_right, dg_std, hypVal, if_true]
    simp

/-- `e^{πit}` on `ℝ²⁽ᵐ⁺¹⁾` is the direct sum. -/
theorem sumArc_rot (m : ℕ) : sumArc (stdSplit m 1) (rotArc (stdCS m) 1 one_ne_two_mul_int)
    (rotArc (stdCS 1) 1 one_ne_two_mul_int) = rotArc (stdCS (m + 1)) 1 one_ne_two_mul_int :=
  SpArc.ext fun _ => (stdSplit m 1).sum_rot _

namespace IsCZFamily

variable {μ μ' : ∀ n, SpArc (stdCS n) → ℤ}

theorem rot (h : IsCZFamily μ) : ∀ m, μ (m + 1) (rotArc (stdCS (m + 1)) 1 one_ne_two_mul_int) = (m + 1 : ℕ) := by
  intro m
  induction m with
  | zero => exact h.normalization
  | succ m ih =>
    rw [← sumArc_rot, h.sum (m + 1) 1 (by omega) le_rfl, ih, h.normalization]; push_cast; ring

theorem hyp (h : IsCZFamily μ) : μ 1 hyp₁ = 0 := by
  have h1 := h.inv 1 le_rfl hyp₁
  have h2 : μ 1 hyp₁ = μ 1 hyp₁.inv :=
    h.homotopy 1 le_rfl _ _ (joined_hypArc_inv isReflection_swapR _ log_three_ne_zero)
  omega

/-- The difference of two families depends only on the component of the end point. -/
theorem sub_eq (h : IsCZFamily μ) (h' : IsCZFamily μ') (hn : 1 ≤ n) {Φ Ψ : SpArc (stdCS n)}
    (hj : JoinedIn {A : Sp (stdCS n) | Nondeg A} (Φ.path 1) (Ψ.path 1)) : μ n Φ - μ' n Φ = μ n Ψ - μ' n Ψ := by
  obtain ⟨γ, hγ⟩ := hj
  obtain ⟨Φ', h1, h2, -⟩ := exists_extension Φ γ hγ
  obtain ⟨α, hα, h3⟩ := exists_loop_of_eq_end h2
  rw [h.homotopy n hn _ _ h1, h'.homotopy n hn _ _ h1, h3, h.loop n hn, h'.loop n hn]; ring

/-- **Theorem 18.23, uniqueness.** -/
theorem unique (h : IsCZFamily μ) (h' : IsCZFamily μ') (hn : 1 ≤ n) (Φ : SpArc (stdCS n)) : μ n Φ = μ' n Φ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∀ Ψ : SpArc (stdCS (m + 1)), μ (m + 1) Ψ = μ' (m + 1) Ψ →
      JoinedIn (symReg (stdCS (m + 1))) (cayleyS (stdCS (m + 1)) (Φ.path 1 : GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1)))
        (cayleyS (stdCS (m + 1)) (Ψ.path 1 : GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1))) → μ (m + 1) Φ = μ' (m + 1) Φ := fun Ψ h1 h2 => by
    have h3 := h.sub_eq h' hn (joinedIn_of_cayleyS Φ.nondeg Ψ.nondeg h2)
    omega
  rcases joined_normalForm (stdB (m + 1)) stdCS_stdB (cayleyS_mem Φ.nondeg) (Fin.natAdd m 0) with h1 | h1
  · refine key (rotArc (stdCS (m + 1)) 1 one_ne_two_mul_int) (by rw [h.rot, h'.rot]) ?_
    have h2 : cayleyS (stdCS (m + 1)) ((rotArc (stdCS (m + 1)) 1 one_ne_two_mul_int).path 1 : GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1)) = 0 := by
      change cayleyS (stdCS (m + 1)) (Sp.rot (stdCS (m + 1)) (Real.pi * 1 * ((1 : I) : ℝ)) : GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1)) = 0
      rw [Icc.coe_one, mul_one, mul_one, cayleyS_rot (by rw [Real.sin_pi_div_two]; norm_num), Real.cos_pi_div_two]
      simp
    rwa [h2]
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      refine key hyp₁ (by rw [h.hyp, h'.hyp]) ?_
      rw [cayleyS_hyp₁]
      have : (Fin.natAdd 0 0 : Fin (0 + 1)) = 0 := rfl
      rwa [this] at h1
    · refine key (sumArc (stdSplit m 1) (rotArc (stdCS m) 1 one_ne_two_mul_int) hyp₁) ?_ ?_
      · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
        rw [h.sum _ _ (by omega) le_rfl, h'.sum _ _ (by omega) le_rfl, h.rot, h'.rot, h.hyp, h'.hyp]
      · rwa [cayleyS_sum_hyp₁]

end IsCZFamily

/-- **Theorem 18.23**: there is a family with the properties (1)–(5), and any two agree on `Σ(n)`, `n ≥ 1`. -/
theorem theorem_18_23 : (∃ μ, IsCZFamily μ) ∧ ∀ μ μ', IsCZFamily μ → IsCZFamily μ' →
    ∀ n, 1 ≤ n → ∀ Φ : SpArc (stdCS n), μ n Φ = μ' n Φ :=
  ⟨⟨_, isCZFamily_cz⟩, fun _ _ h h' _ hn Φ => h.unique h' hn Φ⟩

/-! ### The two components, and the index by extension -/

/-- `det(1 - A)` has constant sign along paths of maps without eigenvalue `1`. -/
theorem det_pos_of_joinedIn {A B : Sp J} (h : JoinedIn {A : Sp J | Nondeg A} A B) :
    0 < LinearMap.det (1 - (A : F →L[ℝ] F)).toLinearMap * LinearMap.det (1 - (B : F →L[ℝ] F)).toLinearMap := by
  obtain ⟨γ, hγ⟩ := h
  have hc : Continuous fun t : I => LinearMap.det (1 - (γ t : F →L[ℝ] F)).toLinearMap := by
    have h1 : Continuous fun L : F →L[ℝ] F => LinearMap.det L.toLinearMap := ContinuousLinearMap.continuous_det
    exact h1.comp (continuous_const.sub (continuous_subtype_val.comp γ.continuous))
  have h0 : ∀ t, LinearMap.det (1 - (γ t : F →L[ℝ] F)).toLinearMap ≠ 0 := fun t => nondeg_iff_det.1 (hγ t)
  have h1 := h0 0
  have h2 := h0 1
  have h3 : ∀ s t : I, 0 < LinearMap.det (1 - (γ s : F →L[ℝ] F)).toLinearMap →
      0 < LinearMap.det (1 - (γ t : F →L[ℝ] F)).toLinearMap := fun s t hs => by
    by_contra ht
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.1 ht⟩ ⟨s, hs.le⟩
    exact h0 r hr
  rw [γ.source] at h1
  rw [γ.target] at h2
  have h4 := h3 0 1
  have h5 := h3 1 0
  rw [γ.source, γ.target] at h4 h5
  rcases lt_or_gt_of_ne h1 with a | a
  · rcases lt_or_gt_of_ne h2 with c | c
    · exact mul_pos_of_neg_of_neg a c
    · exact absurd (h5 c) (not_lt.2 a.le)
  · exact mul_pos a (h4 a)

/-- The normal form of the second component on `ℝ²ⁿ`: `-Id ⊕ diag`, the end point of an arc of index `n - 1`. -/
theorem exists_normal_arcs (m : ℕ) : ∃ Φ₀ Φ₁ : SpArc (stdCS (m + 1)), Φ₀.path 1 = -1 ∧ cz Φ₀ = m + 1 ∧ cz Φ₁ = m ∧
    theta (cayleyS (stdCS (m + 1)) (Φ₀.path 1 : GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1))) = 0 ∧ theta (cayleyS (stdCS (m + 1)) (Φ₁.path 1 : GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1))) = 0 ∧
    ∀ A : Sp (stdCS (m + 1)), Nondeg A →
      JoinedIn {A : Sp (stdCS (m + 1)) | Nondeg A} A (Φ₀.path 1) ∨
        JoinedIn {A : Sp (stdCS (m + 1)) | Nondeg A} A (Φ₁.path 1) := by
  set Φ₀ := rotArc (stdCS (m + 1)) 1 one_ne_two_mul_int with hΦ₀
  set Φ₁ := sumArc (stdSplit m 1) (rotArc (stdCS m) 1 one_ne_two_mul_int) hyp₁ with hΦ₁
  have h0 : Φ₀.path 1 = -1 := by
    change Sp.rot (stdCS (m + 1)) (Real.pi * 1 * ((1 : I) : ℝ)) = _
    rw [Icc.coe_one, mul_one, mul_one, Sp.rot_pi]
  have h2 : cayleyS (stdCS (m + 1)) (Φ₀.path 1 : GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1)) = 0 := by
    change cayleyS (stdCS (m + 1)) (Sp.rot (stdCS (m + 1)) (Real.pi * 1 * ((1 : I) : ℝ)) : GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1)) = 0
    rw [Icc.coe_one, mul_one, mul_one, cayleyS_rot (by rw [Real.sin_pi_div_two]; norm_num), Real.cos_pi_div_two]
    simp
  have hz : cz hyp₁ = 0 := cz_hypArc _ _ _
  have t1 : theta (dg (stdB 1) (hypVal 0)) = 0 := by
    have a1 : cz hyp₁ = 0 := hz
    have a2 : circleVar (fun t => rho (hyp₁.path t)) = 0 := by
      have a3 : (fun t => rho (hyp₁.path t)) = fun t => -rho (hyp₁.path t) := funext fun t => by
        have a4 := rho_conj_unitary (Sp.isUnitary_rot (J := stdCS 1) (Real.pi / 2 * ((1 : I) : ℝ))) (hyp₁.path t)
        rw [← rho_inv, ← a4]
        congr 1
        exact congrArg (fun Ψ : SpArc (stdCS 1) => Ψ.path t) (hypArc_conj_rot isReflection_swapR _ log_three_ne_zero)
      have a5 := circleVar_neg (continuous_rho_arc hyp₁)
      rw [← a3] at a5; linarith
    have a6 := coe_cz hyp₁
    rw [a1, czReal, a2, cayleyS_hyp₁] at a6
    push_cast at a6; linarith
  have t2 : theta (cayleyS (stdCS (m + 1)) (Φ₁.path 1 : GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1))) = 0 := by
    have b1 := cayleyS_sum (stdSplit m 1) (rotArc (stdCS m) 1 one_ne_two_mul_int).nondeg hyp₁.nondeg
    have b2 : cayleyS (stdCS m) ((rotArc (stdCS m) 1 one_ne_two_mul_int).path 1 :
        GWMemoir.StdE m →L[ℝ] GWMemoir.StdE m) = 0 := by
      change cayleyS (stdCS m) (Sp.rot (stdCS m) (Real.pi * 1 * ((1 : I) : ℝ)) : GWMemoir.StdE m →L[ℝ] GWMemoir.StdE m) = 0
      rw [Icc.coe_one, mul_one, mul_one, cayleyS_rot (by rw [Real.sin_pi_div_two]; norm_num), Real.cos_pi_div_two]
      simp
    have b3 : cayleyS (stdCS (m + 1)) (Φ₁.path 1 : GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1)) = _ := b1
    rw [b3, b2, cayleyS_hyp₁, theta_sumL _ (fun _ _ => by simp) (symm_dg _ _), t1, theta_zero, add_zero]
  refine ⟨Φ₀, Φ₁, h0, ?_, ?_, by rw [h2, theta_zero], t2, fun A hA => ?_⟩
  · rw [hΦ₀, cz_halfTurn, cdim_stdCS]; push_cast; rfl
  · rw [hΦ₁, cz_sum, cz_halfTurn, cdim_stdCS, hz, add_zero]
  · rcases joined_normalForm (stdB (m + 1)) stdCS_stdB (cayleyS_mem hA) (Fin.natAdd m 0) with h1 | h1
    · left
      refine joinedIn_of_cayleyS hA Φ₀.nondeg ?_
      rwa [h2]
    · right
      refine joinedIn_of_cayleyS hA Φ₁.nondeg ?_
      rwa [hΦ₁, cayleyS_sum_hyp₁]

/-- **The components of `{det(1 - A) ≠ 0}`** in `Sp(n)`, `n ≥ 1`: two maps can be joined iff `det(1 - A)` has the same
sign; both signs occur. -/
theorem joinedIn_nondeg_iff {m : ℕ} {A B : Sp (stdCS (m + 1))} (hA : Nondeg A) (hB : Nondeg B) :
    JoinedIn {A : Sp (stdCS (m + 1)) | Nondeg A} A B ↔
      0 < LinearMap.det (1 - (A : GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1))).toLinearMap * LinearMap.det (1 - (B : GWMemoir.StdE (m + 1) →L[ℝ] GWMemoir.StdE (m + 1))).toLinearMap := by
  refine ⟨det_pos_of_joinedIn, fun h => ?_⟩
  obtain ⟨Φ₀, Φ₁, -, c0, c1, -, -, hj⟩ := exists_normal_arcs m
  -- the two normal forms have different signs
  have p0 := cz_parity Φ₀
  have p1 := cz_parity Φ₁
  rw [c0, cdim_stdCS] at p0
  rw [c1, cdim_stdCS] at p1
  have e0 : (-1 : ℝ) ^ ((m : ℤ) + 1 + ((m + 1 : ℕ) : ℤ)) = 1 :=
    Even.neg_one_zpow ⟨(m : ℤ) + 1, by push_cast; ring⟩
  have e1 : (-1 : ℝ) ^ ((m : ℤ) + ((m + 1 : ℕ) : ℤ)) = -1 := Odd.neg_one_zpow ⟨(m : ℤ), by push_cast; ring⟩
  rw [e0, one_mul] at p0
  rw [e1, neg_one_mul, neg_pos] at p1
  rcases hj A hA with a | a <;> rcases hj B hB with b | b
  · exact a.trans b.symm
  · have h1 := det_pos_of_joinedIn a
    have h2 := det_pos_of_joinedIn b
    have h3 := pos_of_mul_pos_left h1 p0.le
    have h4 := pos_of_mul_pos_right h h3.le
    nlinarith
  · have h1 := det_pos_of_joinedIn a
    have h2 := det_pos_of_joinedIn b
    have h3 := pos_of_mul_pos_left h2 p0.le
    have h4 := pos_of_mul_pos_left h h3.le
    nlinarith
  · exact a.trans b.symm

/-- **The index by extension**: the arc `Φ` can be extended by a path `γ` in `{det(1 - A) ≠ 0}` to `-Id` or to the
normal form of the other component, and for every such extension the index is the variation of `2 ρ`, that is, the degree of
`ρ²`, along the extended arc. -/
theorem cz_eq_extension (m : ℕ) : ∃ W₀ W₁ : Sp (stdCS (m + 1)), W₀ = -1 ∧ ∀ Φ : SpArc (stdCS (m + 1)),
    (∃ W, (W = W₀ ∨ W = W₁) ∧ JoinedIn {A : Sp (stdCS (m + 1)) | Nondeg A} (Φ.path 1) W) ∧
    ∀ W, (W = W₀ ∨ W = W₁) → ∀ γ : Path (Φ.path 1) W, (∀ t, Nondeg (γ t)) →
      (cz Φ : ℝ) = 2 * (circleVar (fun t => rho (Φ.path t)) + circleVar fun t => rho (γ t)) := by
  obtain ⟨Φ₀, Φ₁, h0, -, -, t0, t1, hj⟩ := exists_normal_arcs m
  refine ⟨Φ₀.path 1, Φ₁.path 1, h0, fun Φ => ⟨?_, ?_⟩⟩
  · rcases hj _ Φ.nondeg with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  · rintro W (rfl | rfl) γ hγ
    · exact cz_eq_variation Φ γ hγ t0
    · exact cz_eq_variation Φ γ hγ t1

end SFT
