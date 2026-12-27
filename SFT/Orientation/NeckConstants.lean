import SFT.Orientation.ConstraintPoints

/-!
# The constants at an interface and the parameters of the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

At an interface puncture over a periodic orbit of period `T > 0` and covering number `k > 0` the upper floor `u` and the lower floor `v` are asymptotic to `(T s + c_u, γ (k t + θ_u))` and `(T s + c_v, γ (k t + θ_v))`. After the gluing with the parameter `r` the length `R` and the twist `ϑ` of the neck satisfy

  `T R = φ(r) + c_u - c_v`,  `k ϑ = θ_u - θ_v`,

so for fixed `r` they have the derivatives `dR = (dc_u - dc_v) / T`, `dϑ = (dθ_u - dθ_v) / k`. The complex orientation of the parameter `e^{-2π (R + iϑ)}` of the glued domain is `dR ∧ dϑ`, that of the constants at one puncture is `dc ∧ dθ`. So the four constants, with the orientations of the two complex lines, go to the parameter of the neck and the common constant without a sign. Here this is shown for finitely many necks, `ι` the set of the necks.

* `neckScale T k`: `(c_z, θ_z) ↦ (c_z / T_z, θ_z / k_z)`; **`conjOr_neckScale`**: it keeps the orientations.
* `constToNeck T k`: `(x_u, x_v) ↦ ((x_u - x_v) / (T, k), x_v)`; **`conjOr_constToNeck`**: the image of `κ ⊕ κ` is `κ ⊕ κ`.
* **`glue_triangular`**: `(d, x) ↦ (δ d, A x + β d)` takes `κ ⊕ r` to `δ κ ⊕ A r`, for any `β` and any `A` which is defined up to compact operators. So for the matched pairs, with the difference `d` of the constants first, only the block of the necks matters; **`glue_triangular_neck`**: with `δ = neckScale T k` the first summand does not change.
* `det_parOrder`: in the coordinates `(c_v, c_u, m, ϑ)`, `θ_v = m`, `θ_u = m + k ϑ`, the order of the variables gives the opposite of the complex orientation: the map to `(c_v, θ_v, c_u, θ_u)` has the determinant `-k`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {X X' F F' K K' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [FiniteDimensional ℝ K']

/-! ## 1. Triangular maps -/

/-- `(d, x) ↦ (δ d, A x + β d)`. -/
def triE (δ : K ≃L[ℝ] K') (A : X ≃L[ℝ] X') (β : K →L[ℝ] X') : (K × X) ≃L[ℝ] (K' × X') :=
  ContinuousLinearEquiv.equivOfInverse (((δ : K →L[ℝ] K') ∘L .fst ℝ K X).prod ((A : X →L[ℝ] X') ∘L .snd ℝ K X + β ∘L .fst ℝ K X))
    (((δ.symm : K' →L[ℝ] K) ∘L .fst ℝ K' X').prod ((A.symm : X' →L[ℝ] X) ∘L (.snd ℝ K' X' - (β ∘L (δ.symm : K' →L[ℝ] K)) ∘L .fst ℝ K' X')))
    (fun v => Prod.ext (δ.symm_apply_apply v.1) (by change A.symm (A v.2 + β v.1 - β (δ.symm (δ v.1))) = v.2; rw [δ.symm_apply_apply, add_sub_cancel_right, A.symm_apply_apply]))
    fun v => Prod.ext (δ.apply_symm_apply v.1) (by change A (A.symm (v.2 - β (δ.symm v.1))) + β (δ.symm v.1) = v.2; rw [A.apply_symm_apply, sub_add_cancel])

theorem triE_apply (δ : K ≃L[ℝ] K') (A : X ≃L[ℝ] X') (β : K →L[ℝ] X') (v : K × X) : triE δ A β v = (δ v.1, A v.2 + β v.1) := rfl

variable (F F') in
/-- The map of the values `0 × F ≃ 0 × F'`. -/
abbrev zeroProd (Γ : F ≃L[ℝ] F') : (PUnit.{1} × F) ≃L[ℝ] (PUnit.{1} × F') := (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr Γ

theorem zK_equiv (δ : K ≃L[ℝ] K') (k : K) : (zK K').1 (δ k) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK K).1 k) := rfl

variable {S : FredholmOp X F} {S' : FredholmOp X' F'}

theorem near_triE (δ : K ≃L[ℝ] K') {A : X ≃L[ℝ] X'} {Γ : F ≃L[ℝ] F'} (h : Near A Γ S S') (β : K →L[ℝ] X') : Near (triE δ A β) (zeroProd F F' Γ) (prodOp (zK K) S) (prodOp (zK K') S') := by
  have h1 : Near (δ.prodCongr A) (zeroProd F F' Γ) (prodOp (zK K) S) (prodOp (zK K') S') := (near_of_eq (zK_equiv δ)).sum h
  have h2 := h1.trans (near_shearCut (ContinuousLinearEquiv.refl ℝ X') (β ∘L (δ.symm : K' →L[ℝ] K)) (T := S') (T' := S') fun _ => rfl)
  have e2 : (δ.prodCongr A).trans (shearCut (ContinuousLinearEquiv.refl ℝ X') (β ∘L (δ.symm : K' →L[ℝ] K))) = triE δ A β := ContinuousLinearEquiv.ext (funext fun v => Prod.ext rfl (by
    change A v.2 + β (δ.symm (δ v.1)) = A v.2 + β v.1; rw [δ.symm_apply_apply]))
  rw [← e2]; exact h2

/-- **Triangular maps**: `(d, x) ↦ (δ d, A x + β d)` takes `κ ⊕ r` to `δ κ ⊕ A r`. `A` has to intertwine the operators only up to a compact operator, and `β` is arbitrary. -/
theorem glue_triangular (δ : K ≃L[ℝ] K') {A : X ≃L[ℝ] X'} {Γ : F ≃L[ℝ] F'} (h : Near A Γ S S') (β : K →L[ℝ] X') (κ : Or (zK K)) (r : Or S) :
    glue (near_triE δ h β) (sumRay κ r) = sumRay (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) κ) (glue h r) := by
  have cs : Continuous fun t : I => (t : ℝ) • β := continuous_subtype_val.smul continuous_const
  have c1 : Continuous fun t : I => (triE δ A ((t : ℝ) • β) : (K × X) →L[ℝ] (K' × X')) := continuous_prodL continuous_const (continuous_const.add (cs.clm_comp continuous_const))
  have h1 := glue_eq_of_path (T := prodOp (zK K) S) (S := prodOp (zK K') S') (fun t : I => triE δ A ((t : ℝ) • β)) (fun _ => zeroProd F F' Γ) c1 continuous_const
    (continuous_iff_continuousAt.2 fun t => continuousAt_symm c1.continuousAt) (fun t => near_triE δ h _) (sumRay κ r)
  rw [← glue_eq_conjOr (near_of_eq (zK_equiv δ)), ← glue_sum (near_of_eq (zK_equiv δ)) h ((near_of_eq (zK_equiv δ)).sum h)]
  refine (glue_congr _ _ (fun v => ?_) (fun _ => rfl) _).trans (h1.symm.trans (glue_congr _ _ (fun v => ?_) (fun _ => rfl) _))
  · change (δ v.1, A v.2 + β v.1) = (δ v.1, A v.2 + (1 : ℝ) • β v.1); rw [one_smul]
  · change (δ v.1, A v.2 + (0 : ℝ) • β v.1) = (δ v.1, A v.2); rw [zero_smul, add_zero]

/-! ## 2. The scaling -/

variable {ι : Type*} [Fintype ι]

/-- `(c_z, θ_z) ↦ (c_z / T_z, θ_z / k_z)`. -/
def neckScale (T k : ι → ℝ) (hT : ∀ z, 0 < T z) (hk : ∀ z, 0 < k z) : (ι → ℝ × ℝ) ≃L[ℝ] (ι → ℝ × ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun z => (ContinuousLinearEquiv.smulLeft (Units.mk0 (T z)⁻¹ (inv_ne_zero (hT z).ne'))).prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 (k z)⁻¹ (inv_ne_zero (hk z).ne')))

theorem neckScale_apply (T k : ι → ℝ) (hT : ∀ z, 0 < T z) (hk : ∀ z, 0 < k z) (x : ι → ℝ × ℝ) (z : ι) : neckScale T k hT hk x z = ((T z)⁻¹ * (x z).1, (k z)⁻¹ * (x z).2) := rfl

/-- `1 + t (a - 1)` lies between `1` and `a`. -/
theorem seg_pos {a : ℝ} (ha : 0 < a) (t : I) : 0 < 1 + (t : ℝ) * (a - 1) := by
  rcases le_total 1 a with h | h
  · nlinarith [t.2.1, mul_nonneg t.2.1 (sub_nonneg.2 h)]
  · nlinarith [t.2.1, t.2.2, mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.2 h)]

/-- A path of isomorphisms of a finite-dimensional space which begins at the identity keeps the orientations. -/
theorem conjOr_of_path (A : I → K ≃L[ℝ] K) (hA : Continuous fun t => (A t : K →L[ℝ] K)) (h0 : ∀ v, A 0 v = v) (κ : Or (zK K)) : conjOr (A 1) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv (A 1)) κ = κ := by
  have h1 := glue_eq_of_path (T := zK K) (S := zK K) A (fun _ => ContinuousLinearEquiv.refl ℝ PUnit.{1}) hA continuous_const (continuous_iff_continuousAt.2 fun t => continuousAt_symm hA.continuousAt) (fun t => near_of_eq (zK_equiv (A t))) κ
  rw [← glue_eq_conjOr (near_of_eq (zK_equiv (A 1))), ← h1]
  exact (glue_congr _ (near_id _) h0 (fun _ => rfl) _).trans (glue_refl _ _)

theorem continuous_clm_of_apply {P : Type*} [TopologicalSpace P] {f : P → K →L[ℝ] K'} (h : ∀ v, Continuous fun p => f p v) : Continuous f := continuous_clm_apply.2 h

theorem neckScale_path (T k : ι → ℝ) (hT : ∀ z, 0 < T z) (hk : ∀ z, 0 < k z) :
    ∃ A : I → (ι → ℝ × ℝ) ≃L[ℝ] (ι → ℝ × ℝ), (∀ x, Continuous fun t => A t x) ∧ (∀ x, A 0 x = x) ∧ A 1 = neckScale T k hT hk := by
  let T' : I → ι → ℝ := fun t z => (1 + (t : ℝ) * ((T z)⁻¹ - 1))⁻¹
  let k' : I → ι → ℝ := fun t z => (1 + (t : ℝ) * ((k z)⁻¹ - 1))⁻¹
  have hT' : ∀ t z, 0 < T' t z := fun t z => inv_pos.2 (seg_pos (inv_pos.2 (hT z)) t)
  have hk' : ∀ t z, 0 < k' t z := fun t z => inv_pos.2 (seg_pos (inv_pos.2 (hk z)) t)
  have e : ∀ t x z, neckScale (T' t) (k' t) (hT' t) (hk' t) x z = ((1 + (t : ℝ) * ((T z)⁻¹ - 1)) * (x z).1, (1 + (t : ℝ) * ((k z)⁻¹ - 1)) * (x z).2) := fun t x z => by rw [neckScale_apply, inv_inv, inv_inv]
  refine ⟨fun t => neckScale (T' t) (k' t) (hT' t) (hk' t), fun x => continuous_pi fun z => ?_, fun x => funext fun z => ?_, ContinuousLinearEquiv.ext (funext fun x => funext fun z => ?_)⟩
  · simp only [e]; fun_prop
  · rw [e]; simp
  · rw [e, neckScale_apply]; simp

/-- **The scaling `(c_z / T_z, θ_z / k_z)` keeps the orientations.** -/
theorem conjOr_neckScale (T k : ι → ℝ) (hT : ∀ z, 0 < T z) (hk : ∀ z, 0 < k z) (κ : Or (zK (ι → ℝ × ℝ))) :
    conjOr (neckScale T k hT hk) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) κ = κ := by
  obtain ⟨A, h1, h2, h3⟩ := neckScale_path T k hT hk
  have := conjOr_of_path A (continuous_clm_of_apply h1) h2 κ
  rwa [h3] at this

/-- **The matched pairs and the parameters of the necks**: the difference `d` of the constants is the first variable, and it goes to the length and the twist of the necks; the other entries `β` of these columns are arbitrary. The orientation `κ ⊕ r` goes to `κ ⊕ A r`, where `κ` is now read as an orientation of the parameters `(R_z, ϑ_z)` of the necks. -/
theorem glue_triangular_neck (T k : ι → ℝ) (hT : ∀ z, 0 < T z) (hk : ∀ z, 0 < k z) {A : X ≃L[ℝ] X'} {Γ : F ≃L[ℝ] F'} (h : Near A Γ S S') (β : (ι → ℝ × ℝ) →L[ℝ] X') (κ : Or (zK (ι → ℝ × ℝ))) (r : Or S) :
    glue (near_triE (neckScale T k hT hk) h β) (sumRay κ r) = sumRay κ (glue h r) := by rw [glue_triangular, conjOr_neckScale]

/-! ## 3. The four constants -/

/-- **`(x_u, x_v) ↦ ((R, ϑ), x_v)`**, `R_z = (c_u - c_v) / T_z`, `ϑ_z = (θ_u - θ_v) / k_z`: the constants of the upper and of the lower floor go to the parameters of the necks and the common constant. -/
def constToNeck (T k : ι → ℝ) (hT : ∀ z, 0 < T z) (hk : ∀ z, 0 < k z) : ((ι → ℝ × ℝ) × (ι → ℝ × ℝ)) ≃L[ℝ] ((ι → ℝ × ℝ) × (ι → ℝ × ℝ)) :=
  ContinuousLinearEquiv.equivOfInverse (((neckScale T k hT hk : (ι → ℝ × ℝ) →L[ℝ] (ι → ℝ × ℝ)) ∘L (.fst ℝ _ _ - .snd ℝ _ _)).prod (.snd ℝ _ _)) ((((neckScale T k hT hk).symm : (ι → ℝ × ℝ) →L[ℝ] (ι → ℝ × ℝ)) ∘L .fst ℝ _ _ + .snd ℝ _ _).prod (.snd ℝ _ _))
    (fun v => Prod.ext (by change (neckScale T k hT hk).symm (neckScale T k hT hk (v.1 - v.2)) + v.2 = v.1; rw [ContinuousLinearEquiv.symm_apply_apply, sub_add_cancel]) rfl)
    fun v => Prod.ext (by change neckScale T k hT hk ((neckScale T k hT hk).symm v.1 + v.2 - v.2) = v.1; rw [add_sub_cancel_right, ContinuousLinearEquiv.apply_symm_apply]) rfl

theorem constToNeck_apply (T k : ι → ℝ) (hT : ∀ z, 0 < T z) (hk : ∀ z, 0 < k z) (v : (ι → ℝ × ℝ) × (ι → ℝ × ℝ)) : constToNeck T k hT hk v = (fun z => ((T z)⁻¹ * ((v.1 z).1 - (v.2 z).1), (k z)⁻¹ * ((v.1 z).2 - (v.2 z).2)), v.2) := rfl

/-- **The four constants at an interface puncture give no sign**: with the same orientation `κ` for the constants of the upper floor, those of the lower floor and the parameters `(R_z, ϑ_z)` of the necks, `(x_u, x_v) ↦ ((R, ϑ), x_v)` keeps the orientation. -/
theorem conjOr_constToNeck (T k : ι → ℝ) (hT : ∀ z, 0 < T z) (hk : ∀ z, 0 < k z) (κ κ' : Or (zK (ι → ℝ × ℝ))) :
    conjOr (constToNeck T k hT hk) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK κ κ') = sumK κ κ' := by
  obtain ⟨A, h1, h2, h3⟩ := neckScale_path T k hT hk
  -- the path `(x, y) ↦ (A_t (x - t y), y)`
  let B : I → ((ι → ℝ × ℝ) × (ι → ℝ × ℝ)) ≃L[ℝ] ((ι → ℝ × ℝ) × (ι → ℝ × ℝ)) := fun t =>
    ContinuousLinearEquiv.equivOfInverse (((A t : (ι → ℝ × ℝ) →L[ℝ] (ι → ℝ × ℝ)) ∘L (.fst ℝ _ _ - (t : ℝ) • .snd ℝ _ _)).prod (.snd ℝ _ _)) ((((A t).symm : (ι → ℝ × ℝ) →L[ℝ] (ι → ℝ × ℝ)) ∘L .fst ℝ _ _ + (t : ℝ) • .snd ℝ _ _).prod (.snd ℝ _ _))
      (fun v => Prod.ext (by change (A t).symm (A t (v.1 - (t : ℝ) • v.2)) + (t : ℝ) • v.2 = v.1; rw [ContinuousLinearEquiv.symm_apply_apply, sub_add_cancel]) rfl)
      fun v => Prod.ext (by change A t ((A t).symm v.1 + (t : ℝ) • v.2 - (t : ℝ) • v.2) = v.1; rw [add_sub_cancel_right, ContinuousLinearEquiv.apply_symm_apply]) rfl
  have hB : ∀ t v, B t v = (A t (v.1 - (t : ℝ) • v.2), v.2) := fun _ _ => rfl
  have cA : Continuous fun t => (A t : (ι → ℝ × ℝ) →L[ℝ] (ι → ℝ × ℝ)) := continuous_clm_of_apply h1
  have h4 := conjOr_of_path B (continuous_clm_of_apply fun v => by
    change Continuous fun t : I => (A t (v.1 - (t : ℝ) • v.2), v.2)
    exact (cA.clm_apply (continuous_const.sub (continuous_subtype_val.smul continuous_const))).prodMk continuous_const) (fun v => by
      rw [hB, h2]; refine Prod.ext ?_ rfl
      change v.1 - (0 : ℝ) • v.2 = v.1; rw [zero_smul, sub_zero]) (sumK κ κ')
  refine (conjOr_congr (fun v => ?_) (fun _ => rfl) _ _ _).trans h4
  rw [hB, h3]; refine Prod.ext ?_ rfl
  change neckScale T k hT hk (v.1 - v.2) = neckScale T k hT hk (v.1 - (1 : ℝ) • v.2); rw [one_smul]

/-! ## 4. The order of the coordinates -/

/-- The matrix of `(c_v, c_u, m, ϑ) ↦ (c_v, θ_v, c_u, θ_u)`, `θ_v = m`, `θ_u = m + k ϑ`. -/
def parOrder (k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 1, k]

theorem parOrder_mulVec (k cv cu m ϑ : ℝ) : (parOrder k).mulVec ![cv, cu, m, ϑ] = ![cv, m, cu, m + k * ϑ] := by
  ext i; fin_cases i <;> simp [parOrder, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **The coordinates `(c_v, c_u, m, ϑ)` in this order have the orientation opposite to the complex one.** So the orientation of the constants is taken from the two complex lines. -/
theorem det_parOrder (k : ℝ) : (parOrder k).det = -k := by
  simp [parOrder, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

end SFT.Orientation
