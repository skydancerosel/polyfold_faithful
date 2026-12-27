import SFT.Orientation.CapPaths
import SFT.Orientation.StrongConj

/-!
# The orientation of the operator of one end under shifts and rotations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

The shifts `u(s - c, t)` and the rotations `u(s, t + ϑ)` are continuous in `c` and `ϑ` only pointwise, and the operators which correspond to each other are continuous in the norm. So the conjugations are the transports of orientations.

* `capAt`: the operator of the end with the transition near `s = c`; **`shift_capF`**: the shift takes an orientation of `C_S` to its transport along compact operators.
* `rotS`: the loop `S(t + ϑ)`; **`capTr_rot`**: the rotation by `ϑ` is the transport along the loops `S(t + τ ϑ)`, `0 ≤ τ ≤ 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped ContDiff Topology Manifold RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.SobAlg SFT.Fredholm

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

/-! ## 1. Conjugations along pointwise continuous paths -/

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The conjugation with the identity. -/
theorem conjOr_one {T S : FredholmOp E F} {A : E ≃L[ℝ] E} {Γ : F ≃L[ℝ] F} (hA : ∀ v, A v = v) (hΓ : ∀ v, Γ v = v) (e : ∀ v, S.1 (A v) = Γ (T.1 v)) (h : Cpt T S) (r : Or T) : conjOr A Γ e r = tr h r := by
  obtain rfl : A = ContinuousLinearEquiv.refl ℝ E := ContinuousLinearEquiv.ext (funext hA)
  obtain rfl : Γ = ContinuousLinearEquiv.refl ℝ F := ContinuousLinearEquiv.ext (funext hΓ)
  obtain rfl : S = T := Subtype.ext (ContinuousLinearMap.ext e)
  rw [conjOr_refl, tr_self]

/-- **The conjugation at the end of a path** from the identity is given by an orientation along the family of operators. -/
theorem isOrn_conj_path {T : FredholmOp E F} {S : I → FredholmOp E F} (hS : Continuous S) {A : I → E ≃L[ℝ] E} {Γ : I → F ≃L[ℝ] F} (hA : ∀ e, Continuous fun p => A p e) {M : ℝ} (hAb : ∀ p, ‖(A p : E →L[ℝ] E)‖ ≤ M)
    (hΓ : ∀ f, Continuous fun p => (Γ p).symm f) (h : ∀ p v, (S p).1 (A p v) = Γ p (T.1 v)) (r : Or T) : IsOrn S fun p => conjOr (A p) (Γ p) (h p) r :=
  IsOrn.conj_strong (T := fun _ : I => T) continuous_const hS hA (fun _ => ⟨M, Eventually.of_forall hAb⟩) hΓ h (isOrn_const r)

end Abstract

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {k : ℕ} {d : ℝ} {S : SmLoop V}

/-! ## 2. Shifts -/

/-- **The operator of the end with the transition near `s = c`.** -/
def capAt (a : CapGap J₀ S d) (k : ℕ) (c : ℝ) : FredholmOp (Mdl.Sp V (k + 1) a.pos.le) (Mdl.Sp V k a.pos.le) := ⟨dOp k a.pos.le (matJ (Mdl.bas V) J₀) (shZ c (SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S 0)) (isCoef_shZ c (SmLoop.isCoef_canZ _ _ _)), by
  have h := (conjOp (shN (finrank ℝ V) (k + 1) a.pos.le c) (shN (finrank ℝ V) k a.pos.le c) (capF a k)).2
  refine cast (congrArg ContinuousLinearMap.IsFredholm (ContinuousLinearMap.ext fun v => ?_)) h
  obtain ⟨w, rfl⟩ := (shN (finrank ℝ V) (k + 1) a.pos.le c).surjective v
  exact (conjOp_spec (shN (finrank ℝ V) (k + 1) a.pos.le c) (shN (finrank ℝ V) k a.pos.le c) (capF a k) w).trans (shN_dOp c (SmLoop.isCoef_canZ (Mdl.zeroLoop V) S 0) w)⟩

/-- The coefficient is the one with the transition at `c`. -/
theorem shZ_canZ (S : SmLoop V) (c : ℝ) : shZ c (SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S 0) = SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S c := funext fun i => funext fun l => funext fun x => by
  change stdCutoff (-0 + (x.1 - c)) * matS (Mdl.bas V) (Mdl.zeroLoop V).1 i l x + stdCutoff (0 - (x.1 - c)) * matS (Mdl.bas V) S.1 i l x = stdCutoff (-c + x.1) * _ + stdCutoff (c - x.1) * _
  rw [show -0 + (x.1 - c) = -c + x.1 by ring, show 0 - (x.1 - c) = c - x.1 by ring]

theorem capAt_shift (a : CapGap J₀ S d) (k : ℕ) (c : ℝ) (v : Mdl.Sp V (k + 1) a.pos.le) : (capAt a k c).1 (shN (finrank ℝ V) (k + 1) a.pos.le c v) = shN (finrank ℝ V) k a.pos.le c ((capF a k).1 v) :=
  (shN_dOp c (SmLoop.isCoef_canZ (Mdl.zeroLoop V) S 0) v).symm

theorem capZ_eq (S : SmLoop V) (i l : Fin (finrank ℝ V)) (x : ℝ × ℝ) : SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S 0 i l x = stdCutoff (0 - x.1) * matS (Mdl.bas V) S.1 i l x := by
  rw [SmLoop.canZ]
  change _ * ⟪_, (0 : V)⟫ + _ = _
  rw [inner_zero_right, mul_zero, zero_add]

/-- **The operators with the transition at different places differ by compact operators.** -/
theorem cpt_capAt (a : CapGap J₀ S d) (k : ℕ) (c : ℝ) : Cpt (capF a k) (capAt a k c) := by
  let Z := SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S 0
  have hZ : IsCoefMat Z := SmLoop.isCoef_canZ _ _ _
  have hZ' : IsCoefMat (shZ c Z) := isCoef_shZ c hZ
  have hW : IsCoefMat fun i l x => shZ c Z i l x - Z i l x := fun i l => cast (congrArg IsCoef (funext fun x => by change shZ c Z i l x + -1 * Z i l x = _; ring)) ((hZ' i l).add ((IsCoef.const (-1)).mul (hZ i l)))
  have key := isCompactOperator_mulMat_lowH a.pos.le hW (k := k) (L := |c| + 1) fun i l x hx => by
    change SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S 0 i l (x.1 - c, x.2) - SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S 0 i l x = 0
    have h1 := le_abs_self c
    have h2 := neg_abs_le c
    rcases lt_abs.1 hx with h | h
    · rw [SmLoop.canZ_right _ _ i l (by change 0 + 1 ≤ x.1 - c; linarith), SmLoop.canZ_right _ _ i l (by have := abs_nonneg c; linarith)]; exact sub_self _
    · rw [SmLoop.canZ_left _ _ i l (by change x.1 - c ≤ 0 - 1; linarith), SmLoop.canZ_left _ _ i l (by have := abs_nonneg c; linarith)]; exact sub_self _
  refine cast (congrArg IsCompactOperator (funext fun u => funext fun i => ?_)) key
  have h1 := dOp_sub_dOp (m := k) (hδ := a.pos.le) (J' := matJ (Mdl.bas V) J₀) hZ' hZ hW (fun _ _ _ => (add_sub_cancel _ _).symm) u i
  change mulMat k a.pos.le _ hW (lowN _ k a.pos.le u) i = dOp k a.pos.le (matJ (Mdl.bas V) J₀) (shZ c Z) hZ' u i - dOp k a.pos.le (matJ (Mdl.bas V) J₀) Z hZ u i
  rw [h1, add_sub_cancel_left, mulMat_apply]; rfl

/-- A path from `0` to `c` which stays bounded. -/
def sinP (c q : ℝ) : ℝ := Real.sin (Real.pi / 2 * q) * c

theorem abs_sinP_le (c q : ℝ) : |sinP c q| ≤ |c| := by
  rw [sinP, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg c) (Real.abs_sin_le_one _)

theorem sinP_zero (c : ℝ) : sinP c ((0 : I) : ℝ) = 0 := by rw [sinP, Icc.coe_zero, mul_zero, Real.sin_zero, zero_mul]

theorem sinP_one (c : ℝ) : sinP c ((1 : I) : ℝ) = c := by rw [sinP, Icc.coe_one, mul_one, Real.sin_pi_div_two, one_mul]

theorem contDiff_sinP (c : ℝ) : ContDiff ℝ ∞ (sinP c) := (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul contDiff_const

theorem continuous_capAt (a : CapGap J₀ S d) (k : ℕ) (c : ℝ) : Continuous fun τ : I => capAt a k (sinP c τ) := by
  let B : ℝ → Fin (finrank ℝ V) → Fin (finrank ℝ V) → ℝ × ℝ → ℝ := fun q => shZ (sinP c q) (SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S 0)
  have hB : ∀ q, IsCoefMat (B q) := fun q => isCoef_shZ _ (SmLoop.isCoef_canZ _ _ _)
  have e0 : ∀ q i l (x : ℝ × ℝ), B q i l x = stdCutoff (0 - (x.1 - sinP c q)) * ⟪Mdl.bas V i, S.1 (x.2 : S¹) (Mdl.bas V l)⟫ := fun q i l x => capZ_eq S i l _
  have hc : ∀ i l q₀, CoefTendsto (fun q => B q i l) q₀ := fun i l q₀ => by
    refine coefTendsto_of_ends (L := |c| + 1) ?_ (fun q s t => (hB q i l).smPer.2 s t) (fun q s s' t h h' => ?_) (fun q s s' t h h' => ?_) q₀
    · simp only [e0]
      have h1 : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => 0 - (x.2.1 - sinP c x.1) := contDiff_const.sub (contDiff_snd.fst.sub ((contDiff_sinP c).comp contDiff_fst))
      exact (isCutoff_stdCutoff.smooth.comp h1).mul (contDiff_const.inner ℝ ((S.2.2.comp (contDiff_snd.snd : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => x.2.2)).clm_apply contDiff_const))
    all_goals
      have b1 := abs_le.1 (abs_sinP_le c q)
      simp only [e0]
    · rw [isCutoff_stdCutoff.one_of_le _ (by linarith), isCutoff_stdCutoff.one_of_le _ (by linarith)]
    · rw [isCutoff_stdCutoff.zero_of_ge (by linarith), isCutoff_stdCutoff.zero_of_ge (by linarith)]
  have h1 : Continuous fun q => mulMat k a.pos.le _ (hB q) := continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_norm_mulMat hB (fun i l => hc i l q₀) k)
  have e : ∀ q : ℝ, (capAt a k (sinP c q)).1 = dOp k a.pos.le (matJ (Mdl.bas V) J₀) (fun _ _ _ => 0) (fun _ _ => IsCoef.const 0) + mulMat k a.pos.le _ (hB q) ∘L lowN _ k a.pos.le := fun q => ContinuousLinearMap.ext fun u => funext fun i => by
    refine (dOp_sub_dOp (hB q) (fun _ _ => IsCoef.const 0) (hB q) (fun _ _ _ => (zero_add _).symm) u i).trans ?_
    change _ = _ + mulMat k a.pos.le _ (hB q) (lowN _ k a.pos.le u) i
    rw [mulMat_apply]; rfl
  refine continuous_induced_rng.2 ?_
  change Continuous fun τ : I => (capAt a k (sinP c τ)).1
  simp only [e]
  exact continuous_const.add ((h1.comp continuous_subtype_val).clm_comp continuous_const)

theorem continuous_shN (m : ℕ) (hd : 0 ≤ d) (c : ℝ) (u : Mdl.Sp V m hd) : Continuous fun τ : ℝ => shN (finrank ℝ V) m hd (sinP c τ) u := continuous_pi fun i =>
  continuous_shH_joint.comp (((contDiff_sinP c).continuous.prodMk continuous_const).prodMk continuous_const)

/-- **The shift does not change the orientation**: the conjugation with the shift by `c` is the transport from `C_S` to the operator with the transition at `c`. -/
theorem shift_capF (a : CapGap J₀ S d) (k : ℕ) (c : ℝ) (r : Or (capF a k)) : conjOr (shN (finrank ℝ V) (k + 1) a.pos.le c) (shN (finrank ℝ V) k a.pos.le c) (capAt_shift a k c) r = tr (cpt_capAt a k c) r := by
  have hM : ∀ p : I, ‖(shN (finrank ℝ V) (k + 1) a.pos.le (sinP c p) : Mdl.Sp V (k + 1) a.pos.le →L[ℝ] Mdl.Sp V (k + 1) a.pos.le)‖ ≤ Fintype.card (idx (k + 1)) * Real.exp (d * |c|) := fun p =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => (norm_shN_le (sinP c p) u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_sinP_le c p) a.pos.le)) (by positivity)) (norm_nonneg u))
  have hΓ : ∀ f, Continuous fun p : I => (shN (finrank ℝ V) k a.pos.le (sinP c p)).symm f := fun f => by
    have h := (continuous_shN k a.pos.le (-c) f).comp (continuous_subtype_val (p := fun x : ℝ => x ∈ I))
    refine cast (congrArg Continuous (funext fun p => ?_)) h
    change shN (finrank ℝ V) k a.pos.le (sinP (-c) p) f = _
    rw [shN_symm, sinP, sinP, mul_neg]
  have ho := isOrn_conj_path (T := capF a k) (continuous_capAt a k c) (A := fun p : I => shN (finrank ℝ V) (k + 1) a.pos.le (sinP c p)) (Γ := fun p : I => shN (finrank ℝ V) k a.pos.le (sinP c p))
    (fun e => (continuous_shN (k + 1) a.pos.le c e).comp continuous_subtype_val) hM hΓ (fun p v => capAt_shift a k (sinP c p) v) r
  have h1 := tr_eq_of_isOrn (continuous_capAt a k c) ho 0 1 fun b => (cpt_capAt a k (sinP c ((0 : I) : ℝ))).symm.trans (cpt_capAt a k (sinP c b))
  beta_reduce at h1
  have h2 := conjOr_one (T := capF a k) (S := capAt a k (sinP c ((0 : I) : ℝ))) (A := shN (finrank ℝ V) (k + 1) a.pos.le (sinP c ((0 : I) : ℝ))) (Γ := shN (finrank ℝ V) k a.pos.le (sinP c ((0 : I) : ℝ)))
    (fun v => by rw [sinP_zero, shN_zero]) (fun v => by rw [sinP_zero, shN_zero]) (fun v => capAt_shift a k _ v) (cpt_capAt a k _) r
  rw [h2, tr_trans _ _ (cpt_capAt a k (sinP c ((1 : I) : ℝ)))] at h1
  have key : ∀ c' (e : c' = c) , tr (cpt_capAt a k c') r = conjOr (shN (finrank ℝ V) (k + 1) a.pos.le c') (shN (finrank ℝ V) k a.pos.le c') (capAt_shift a k c') r → conjOr (shN (finrank ℝ V) (k + 1) a.pos.le c) (shN (finrank ℝ V) k a.pos.le c) (capAt_shift a k c) r = tr (cpt_capAt a k c) r := fun c' e h => by subst e; exact h.symm
  exact key _ (sinP_one c) h1

/-! ## 3. Rotations -/

/-- The loop `S(t + ϑ)`. -/
def rotS (S : SmLoop V) (ϑ : ℝ) : SmLoop V := ⟨⟨fun x => S.1 (x + (ϑ : S¹)), S.1.continuous.comp (continuous_id.add continuous_const)⟩, fun x u v => S.2.1 _ u v, by
  refine cast (congrArg (ContDiff ℝ ∞) (funext fun t => ?_)) (S.2.2.comp (contDiff_id.add (contDiff_const (c := ϑ))))
  change S.1 ((t + ϑ : ℝ) : S¹) = S.1 ((t : S¹) + (ϑ : S¹))
  rw [AddCircle.coe_add]⟩

theorem rotS_coe (S : SmLoop V) (ϑ t : ℝ) : (rotS S ϑ).1 (t : S¹) = S.1 ((t + ϑ : ℝ) : S¹) := by rw [AddCircle.coe_add]; rfl

theorem spec_rotS {ϑ μ : ℝ} (h : μ ∈ specSet (Fredholm.asymOp J₀ (rotS S ϑ).1)) : μ ∈ specSet (Fredholm.asymOp J₀ S.1) := by
  obtain ⟨u, h0, hu⟩ := mem_specSet_iff_loop.1 h
  refine mem_specSet_iff_loop.2 ⟨u.comp ⟨fun x => x + ((-ϑ : ℝ) : S¹), continuous_id.add continuous_const⟩, fun h1 => h0 (ContinuousMap.ext fun x => ?_), fun t => ?_⟩
  · have h2 := DFunLike.congr_fun h1 (x + (ϑ : S¹))
    change u (x + (ϑ : S¹) + ((-ϑ : ℝ) : S¹)) = 0 at h2
    rwa [add_assoc, ← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero, add_zero] at h2
  · have e : (fun t : ℝ => (u.comp ⟨fun x => x + ((-ϑ : ℝ) : S¹), continuous_id.add continuous_const⟩ : C(S¹, V)) (t : S¹)) = fun t : ℝ => u ((t + -ϑ : ℝ) : S¹) := funext fun t => by rw [AddCircle.coe_add]; rfl
    have h1 := (hu (t + -ϑ)).comp_add_const t (-ϑ)
    rw [e]
    rw [rotS_coe, neg_add_cancel_right] at h1
    have e2 : (u.comp ⟨fun x => x + ((-ϑ : ℝ) : S¹), continuous_id.add continuous_const⟩ : C(S¹, V)) (t : S¹) = u ((t + -ϑ : ℝ) : S¹) := congrFun e t
    rw [e2]; exact h1

theorem CapGap.rotS (a : CapGap J₀ S d) (ϑ : ℝ) : CapGap J₀ (rotS S ϑ) d := by
  obtain ⟨Δ, h1, h2, h3⟩ := a.gap
  exact ⟨a.pos, Δ, h1, h2, fun μ hμ => h3 μ (spec_rotS hμ)⟩

theorem isLoopPath_rotS (S : SmLoop V) (ϑ : ℝ) : IsLoopPath fun τ => rotS S (τ * ϑ) := by
  refine cast (congrArg (ContDiff ℝ ∞) (funext fun x => ?_)) (S.2.2.comp (contDiff_snd.add (contDiff_fst.mul (contDiff_const (c := ϑ))) : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 + x.1 * ϑ))
  exact (rotS_coe S (x.1 * ϑ) x.2).symm

theorem capF_rotS (a : CapGap J₀ S d) (k : ℕ) {S₀ : SmLoop V} (b : CapGap J₀ S₀ d) {ϑ : ℝ} (e : S₀ = rotS S ϑ) (v : Mdl.Sp V (k + 1) a.pos.le) : (capF b k).1 (rtE (finrank ℝ V) (k + 1) a.pos.le ϑ v) = rtE (finrank ℝ V) k a.pos.le ϑ ((capF a k).1 v) := by
  subst e
  refine rtE_dOp (SmLoop.isCoef_canZ (Mdl.zeroLoop V) S 0) (SmLoop.isCoef_canZ (Mdl.zeroLoop V) (rotS S ϑ) 0) ϑ (fun i l s t => ?_) v
  rw [capZ_eq, capZ_eq]
  change _ * ⟪_, (rotS S ϑ).1 (t : S¹) _⟫ = _ * ⟪_, S.1 ((t + ϑ : ℝ) : S¹) _⟫
  rw [rotS_coe]

theorem rotS_start (S : SmLoop V) (ϑ : ℝ) : rotS S (((0 : I) : ℝ) * ϑ) = S := Subtype.ext (ContinuousMap.ext fun x => by
  change S.1 (x + _) = _; rw [Icc.coe_zero, zero_mul, AddCircle.coe_zero, add_zero])

theorem norm_rtE_le (m : ℕ) (hd : 0 ≤ d) (ϑ : ℝ) (u : Mdl.Sp V m hd) : ‖rtE (finrank ℝ V) m hd ϑ u‖ ≤ Fintype.card (idx m) * ‖u‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  have h := norm_shH_le 0 (-ϑ) (u i)
  rw [abs_zero, mul_zero, Real.exp_zero, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (by positivity))

theorem continuous_rtE (m : ℕ) (hd : 0 ≤ d) (ϑ : ℝ) (u : Mdl.Sp V m hd) : Continuous fun τ : ℝ => rtE (finrank ℝ V) m hd (τ * ϑ) u := continuous_pi fun i =>
  continuous_shH_joint.comp ((continuous_const.prodMk (continuous_id.mul continuous_const).neg).prodMk continuous_const)

theorem rotS_start' (S : SmLoop V) (ϑ : ℝ) (τ : I) : rotS S ((τ : ℝ) * ϑ) = rotS (rotS S (((0 : I) : ℝ) * ϑ)) ((τ : ℝ) * ϑ) := by rw [rotS_start]

/-- **The rotation by `ϑ` is the transport along the loops `S(t + τ ϑ)`.** -/
theorem capTr_rot (a : CapGap J₀ S d) (k : ℕ) (ϑ : ℝ) (r : Or (capF (a.rotS (((0 : I) : ℝ) * ϑ)) k)) :
    capTr (isLoopPath_rotS S ϑ) (fun τ => a.rotS (τ * ϑ)) k r = conjOr (rtE (finrank ℝ V) (k + 1) a.pos.le ϑ) (rtE (finrank ℝ V) k a.pos.le ϑ)
      (capF_rotS (a.rotS (((0 : I) : ℝ) * ϑ)) k (a.rotS (((1 : I) : ℝ) * ϑ)) (by rw [rotS_start, Icc.coe_one, one_mul])) r := by
  have hS := isLoopPath_rotS S ϑ
  have h : ∀ τ : I, CapGap J₀ (rotS S (τ * ϑ)) d := fun τ => a.rotS (τ * ϑ)
  have hc : Continuous (capFam (S := fun τ => rotS S (τ * ϑ)) h k a.pos.le) := continuous_capF hS h k _
  have hM : ∀ p : I, ‖(rtE (finrank ℝ V) (k + 1) a.pos.le (p * ϑ) : Mdl.Sp V (k + 1) a.pos.le →L[ℝ] Mdl.Sp V (k + 1) a.pos.le)‖ ≤ Fintype.card (idx (k + 1)) := fun p =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => norm_rtE_le (k + 1) a.pos.le _ u
  have hΓ : ∀ f, Continuous fun p : I => (rtE (finrank ℝ V) k a.pos.le (p * ϑ)).symm f := fun f => by
    have h := (continuous_rtE k a.pos.le (-ϑ) f).comp (continuous_subtype_val (p := fun x : ℝ => x ∈ I))
    refine cast (congrArg Continuous (funext fun p => ?_)) h
    change rtE (finrank ℝ V) k a.pos.le (p * -ϑ) f = rtE (finrank ℝ V) k a.pos.le (-(p * ϑ)) f
    rw [mul_neg]
  have hi : ∀ (p : I) v, (capFam (S := fun τ => rotS S (τ * ϑ)) h k a.pos.le p).1 (rtE (finrank ℝ V) (k + 1) a.pos.le (p * ϑ) v) = rtE (finrank ℝ V) k a.pos.le (p * ϑ) ((capF (h 0) k).1 v) := fun p v =>
    capF_rotS (h 0) k (h p) (rotS_start' S ϑ p) v
  have ho := isOrn_conj_path (T := capF (h 0) k) hc (A := fun p : I => rtE (finrank ℝ V) (k + 1) a.pos.le (p * ϑ)) (Γ := fun p : I => rtE (finrank ℝ V) k a.pos.le (p * ϑ))
    (fun e => (continuous_rtE (k + 1) a.pos.le ϑ e).comp continuous_subtype_val) hM hΓ hi r
  have h1 := capTr_eq_of_isOrn hS h ho
  have z : ∀ (m : ℕ) (v : Mdl.Sp V m a.pos.le), rtE (finrank ℝ V) m a.pos.le (((0 : I) : ℝ) * ϑ) v = v := fun m v => funext fun j => by
    rw [rtE_apply, Icc.coe_zero, zero_mul, neg_zero]; exact shH_zero_zero (v j)
  have h2 := conjOr_one (T := capF (h 0) k) (S := capF (h 0) k) (z (k + 1)) (z k) (hi 0) (Cpt.refl _) r
  rw [tr_self] at h2
  refine (congrArg (capTr hS h k) h2.symm).trans (h1.trans ?_)
  have key : ∀ ϑ' (e : ϑ' = ϑ) (h₁ : ∀ v, (capF (h 1) k).1 (rtE (finrank ℝ V) (k + 1) a.pos.le ϑ' v) = rtE (finrank ℝ V) k a.pos.le ϑ' ((capF (h 0) k).1 v)) (h₂ : ∀ v, (capF (h 1) k).1 (rtE (finrank ℝ V) (k + 1) a.pos.le ϑ v) = rtE (finrank ℝ V) k a.pos.le ϑ ((capF (h 0) k).1 v)),
      conjOr (rtE (finrank ℝ V) (k + 1) a.pos.le ϑ') (rtE (finrank ℝ V) k a.pos.le ϑ') h₁ r = conjOr (rtE (finrank ℝ V) (k + 1) a.pos.le ϑ) (rtE (finrank ℝ V) k a.pos.le ϑ) h₂ r := fun ϑ' e h₁ h₂ => by subst e; rfl
  exact key _ (by rw [Icc.coe_one, one_mul]) _ _

end SFT.Orientation
