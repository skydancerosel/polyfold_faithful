import SFT.Orientation.CylinderShift
import SFT.Orientation.GlueHat

/-!
# The rotation of two operators into each other in the middle of a neck

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.4: the total gluing map takes the pair of operators on the two broken cylinders to the operator on the glued cylinder and the one on the infinite cylinder `ℝ × S¹`.

The angle is `τ θ(s)`, `θ = rotAng` (`0` for `s ≤ -1`, `π/2` for `s ≥ 1`), `τ ∈ [0, 1]`.

* `neckS τ R`: the cut-off maps, as a `Splice`: `c(s) u₁(s + R)`, `σ(s) u₂(s - R)`, …, `c = cos τθ`, `σ = sin τθ`; `neckS_hat_symm`: the inverse of the total gluing map is `B_R⁻¹` after the rotation `rotT τ`.
* `kap₀`: the operator `(u₁, u₂) ↦ (θ' u₂, -θ' u₁)`, compact from `H^{k+1,δ}` to `H^{k,δ}`.
* **`rotT_intertwines`**: `(D_{Z₁} ⊕ D_{Z₂} + τ κ₀) ∘ rot = rot ∘ (D_{Z₃} ⊕ D_{Z₀})` if the coefficients agree where the cut-off functions do not vanish.
* `neckS_compact`: the operators agree with the cut-off maps up to compact operators.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {n k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-! ## 1. The cut-off functions -/

/-- `cos τθ(s)`. -/
def csA (τ s : ℝ) : ℝ := Real.cos (τ * rotAng s)

/-- `sin τθ(s)`. -/
def snA (τ s : ℝ) : ℝ := Real.sin (τ * rotAng s)

/-- `θ'(s)`. -/
def dAng (s : ℝ) : ℝ := deriv rotAng s

theorem expEnds_csA (τ : ℝ) : ExpEnds (csA τ) 1 0 (Real.cos (τ * (Real.pi / 2))) 0 where
  smooth := Real.contDiff_cos.comp (contDiff_const.mul contDiff_rotAng)
  right s hs := by rw [csA, rotAng_right hs.le]; simp
  left s hs := by rw [csA, rotAng_left hs.le]; simp

theorem expEnds_snA (τ : ℝ) : ExpEnds (snA τ) 0 0 (Real.sin (τ * (Real.pi / 2))) 0 where
  smooth := Real.contDiff_sin.comp (contDiff_const.mul contDiff_rotAng)
  right s hs := by rw [snA, rotAng_right hs.le]; simp
  left s hs := by rw [snA, rotAng_left hs.le]; simp

theorem dAng_zero {s : ℝ} (hs : 1 < |s|) : dAng s = 0 := by
  rcases lt_abs.1 hs with h | h
  · have : rotAng =ᶠ[𝓝 s] fun _ => Real.pi / 2 := by filter_upwards [lt_mem_nhds h] with t ht using rotAng_right (le_of_lt ht)
    rw [dAng, this.deriv_eq, deriv_const]
  · have : rotAng =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [gt_mem_nhds (show s < -1 by linarith)] with t ht using rotAng_left (le_of_lt ht)
    rw [dAng, this.deriv_eq, deriv_const]

theorem expEnds_dAng : ExpEnds dAng 0 0 0 0 where
  smooth := (contDiff_infty_iff_deriv.1 contDiff_rotAng).2
  right s hs := by rw [dAng_zero (hs.trans_le (le_abs_self s))]; simp
  left s hs := by rw [dAng_zero (lt_abs.2 (Or.inr (by linarith)))]; simp

theorem mult_csA (τ : ℝ) (l : ℕ) : Mult l (csA τ) := (expEnds_csA τ).mult l
theorem mult_snA (τ : ℝ) (l : ℕ) : Mult l (snA τ) := (expEnds_snA τ).mult l
theorem mult_dAng (l : ℕ) : Mult l dAng := expEnds_dAng.mult l

theorem hasDerivAt_rotAng (s : ℝ) : HasDerivAt rotAng (dAng s) s := (contDiff_rotAng.differentiable (by simp) s).hasDerivAt

theorem hasDerivAt_csA (τ s : ℝ) : HasDerivAt (csA τ) (-(τ * dAng s * snA τ s)) s := by
  have := ((hasDerivAt_rotAng s).const_mul τ).cos
  refine this.congr_deriv ?_
  rw [snA]; ring

theorem hasDerivAt_snA (τ s : ℝ) : HasDerivAt (snA τ) (τ * dAng s * csA τ s) s := by
  have := ((hasDerivAt_rotAng s).const_mul τ).sin
  refine this.congr_deriv ?_
  rw [csA]; ring

theorem csA_sq (τ s : ℝ) : csA τ s * csA τ s + snA τ s * snA τ s = 1 := by
  have := Real.sin_sq_add_cos_sq (τ * rotAng s)
  rw [csA, snA]; linarith

theorem csA_one_right {s : ℝ} (hs : 1 ≤ s) : csA 1 s = 0 := by rw [csA, one_mul, rotAng_right hs, Real.cos_pi_div_two]
theorem snA_one_left {s : ℝ} (τ : ℝ) (hs : s ≤ -1) : snA τ s = 0 := by rw [snA, rotAng_left hs, mul_zero, Real.sin_zero]

/-! ## 2. Multiplication by functions of `s` -/

theorem cutN_congr {χ χ' : ℝ → ℝ} (h : ∀ l, Mult l χ) (h' : ∀ l, Mult l χ') (e : ∀ s, χ s = χ' s) (u : Fin n → H k hδ) : cutN n k hδ χ h u = cutN n k hδ χ' h' u := by
  obtain rfl : χ = χ' := funext e
  rfl

/-- `f (g u) = q u` for functions with `f g = q`. -/
theorem cutN_cutN {f g q : ℝ → ℝ} (hf : ∀ l, Mult l f) (hg : ∀ l, Mult l g) (hq : ∀ l, Mult l q) (e : ∀ s, f s * g s = q s) (u : Fin n → H k hδ) : cutN n k hδ f hf (cutN n k hδ g hg u) = cutN n k hδ q hq u := funext fun i => H.ext_ae (by
  rw [cutN_apply, cutN_apply, cutN_apply]
  filter_upwards [val_mulF (isCoef_of_s hf) (mulF k hδ _ (isCoef_of_s hg) (u i)), val_mulF (isCoef_of_s hg) (u i), val_mulF (isCoef_of_s hq) (u i)] with x h1 h2 h3
  rw [h1, h2, h3, ← e]; ring)

theorem cutN_comm {f g : ℝ → ℝ} (hf : ∀ l, Mult l f) (hg : ∀ l, Mult l g) (u : Fin n → H k hδ) : cutN n k hδ f hf (cutN n k hδ g hg u) = cutN n k hδ g hg (cutN n k hδ f hf u) := funext fun i => mulF_comm (isCoef_of_s hf) (isCoef_of_s hg) (u i)

theorem cutN_sq (τ : ℝ) (u : Fin n → H k hδ) : cutN n k hδ _ (mult_csA τ) (cutN n k hδ _ (mult_csA τ) u) + cutN n k hδ _ (mult_snA τ) (cutN n k hδ _ (mult_snA τ) u) = u := funext fun i => H.ext_ae (by
  rw [Pi.add_apply, map_add]
  simp only [cutN_apply]
  filter_upwards [val_mulF (isCoef_of_s (mult_csA τ)) (mulF k hδ _ (isCoef_of_s (mult_csA τ)) (u i)), val_mulF (isCoef_of_s (mult_csA τ)) (u i),
    val_mulF (isCoef_of_s (mult_snA τ)) (mulF k hδ _ (isCoef_of_s (mult_snA τ)) (u i)), val_mulF (isCoef_of_s (mult_snA τ)) (u i),
    Lp.coeFn_add (valCLM k hδ (mulF k hδ _ (isCoef_of_s (mult_csA τ)) (mulF k hδ _ (isCoef_of_s (mult_csA τ)) (u i))))
      (valCLM k hδ (mulF k hδ _ (isCoef_of_s (mult_snA τ)) (mulF k hδ _ (isCoef_of_s (mult_snA τ)) (u i))))] with x h1 h2 h3 h4 h5
  rw [h5, Pi.add_apply, h1, h2, h3, h4]
  linear_combination (valCLM k hδ (u i) x) * csA_sq τ x.1)

variable (n k hδ) in
/-- The inclusion `H^{k+1,δ} → H^{k,δ}` of tuples. -/
def lowN : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H k hδ) := ContinuousLinearMap.pi fun l => (lowH k hδ).comp (ContinuousLinearMap.proj l)

theorem lowN_cutN {f : ℝ → ℝ} (hf : ∀ l, Mult l f) (u : Fin n → H (k + 1) hδ) : lowN n k hδ (cutN n (k + 1) hδ f hf u) = cutN n k hδ f hf (lowN n k hδ u) := rfl

/-- **The product rule**: `D_Z (χ u) = χ D_{Z'} u + χ' u` if `χ (Z - Z') = 0`. -/
theorem dOp_cut {J' : Fin n → Fin n → ℝ} {χ q : ℝ → ℝ} (hχ : ∀ l, Mult l χ) (hq : ∀ l, Mult l q) (hd : ∀ s, HasDerivAt χ (q s) s) {Z Z' : Fin n → Fin n → ℝ × ℝ → ℝ} (h : IsCoefMat Z) (h' : IsCoefMat Z')
    (e : ∀ i l x, χ x.1 * (Z i l x - Z' i l x) = 0) (u : Fin n → H (k + 1) hδ) : dOp k hδ J' Z h (cutN n (k + 1) hδ χ hχ u) = cutN n k hδ χ hχ (dOp k hδ J' Z' h' u) + cutN n k hδ q hq (lowN n k hδ u) := by
  rw [dOp_cutN hχ h h']
  refine congrArg _ (funext fun i => ?_)
  rw [mulMat_apply, cutN_apply]
  have e1 : ∀ l x, commMat χ Z Z' i l x = (if i = l then 1 else 0) * q x.1 := fun l x => by
    have : Ds (fun x : ℝ × ℝ => χ x.1) x = q x.1 := by
      have h1 : HasFDerivAt (fun x : ℝ × ℝ => χ x.1) _ x := (hd x.1).hasFDerivAt.comp x hasFDerivAt_fst
      rw [Ds, h1.fderiv]; simp
    have e' := e i l x
    rw [commMat, this]; linarith
  have e2 : ∀ l, mulF k hδ _ (isCoef_commMat hχ h h' i l) (lowH k hδ (u l)) = if i = l then mulF k hδ _ (isCoef_of_s hq) (lowH k hδ (u l)) else 0 := fun l => by
    refine H.ext_ae ?_
    split_ifs with hl
    · filter_upwards [val_mulF (isCoef_commMat hχ h h' i l) (lowH k hδ (u l)), val_mulF (isCoef_of_s hq) (lowH k hδ (u l))] with x h1 h2
      rw [h1, h2, e1, if_pos hl, one_mul]
    · rw [map_zero]
      filter_upwards [val_mulF (isCoef_commMat hχ h h' i l) (lowH k hδ (u l)), Lp.coeFn_zero ℝ 2 cyl] with x h1 h2
      rw [h1, h2, e1, if_neg hl, zero_mul, zero_mul]; rfl
  rw [Finset.sum_congr rfl fun l _ => e2 l, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]; rfl

/-- A multiplication operator with bounded support is compact from `H^{k+1,δ}` to `H^{k,δ}`. -/
theorem isCompact_cutN_low {q : ℝ → ℝ} (hq : ∀ l, Mult l q) {L : ℝ} (h0 : ∀ s, L < |s| → q s = 0) : IsCompactOperator (cutN n k hδ q hq ∘L lowN n k hδ) := by
  have hB : IsCoefMat fun i l : Fin n => fun x : ℝ × ℝ => (if i = l then (1 : ℝ) else 0) * q x.1 := fun i l => (IsCoef.const _).mul (isCoef_of_s hq)
  refine cast (congrArg (fun K : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H k hδ) => IsCompactOperator K) (ContinuousLinearMap.ext fun u => funext fun i => ?_))
    (isCompactOperator_mulMat_lowH hδ hB (L := L) fun i l x hx => by rw [h0 _ hx, mul_zero])
  change mulMat k hδ _ hB (lowN n k hδ u) i = cutN n k hδ q hq (lowN n k hδ u) i
  rw [mulMat_apply, cutN_apply]
  have e2 : ∀ l, mulF k hδ _ (hB i l) (lowN n k hδ u l) = if i = l then mulF k hδ _ (isCoef_of_s hq) (lowN n k hδ u l) else 0 := fun l => by
    refine H.ext_ae ?_
    split_ifs with hl
    · filter_upwards [val_mulF (hB i l) (lowN n k hδ u l), val_mulF (isCoef_of_s hq) (lowN n k hδ u l)] with x h1 h2
      rw [h1, h2, if_pos hl, one_mul]
    · rw [map_zero]
      filter_upwards [val_mulF (hB i l) (lowN n k hδ u l), Lp.coeFn_zero ℝ 2 cyl] with x h1 h2
      rw [h1, h2, if_neg hl, zero_mul, zero_mul]; rfl
  rw [Finset.sum_congr rfl fun l _ => e2 l, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]

/-! ## 3. The rotation -/

variable (n k hδ) in
/-- **The cut-off maps of the neck of length `2R`** with the angle `τθ`. -/
def neckS (τ R : ℝ) : Splice (Fin n → H k hδ) (Fin n → H k hδ) (Fin n → H k hδ) (Fin n → H k hδ) where
  c₁₃ := cutN n k hδ _ (mult_csA τ) ∘L (shN n k hδ (-R) : _ →L[ℝ] _)
  s₂₃ := cutN n k hδ _ (mult_snA τ) ∘L (shN n k hδ R : _ →L[ℝ] _)
  s₁₀ := cutN n k hδ _ (mult_snA τ) ∘L (shN n k hδ (-R) : _ →L[ℝ] _)
  c₂₀ := cutN n k hδ _ (mult_csA τ) ∘L (shN n k hδ R : _ →L[ℝ] _)
  c₃₁ := (shN n k hδ R : _ →L[ℝ] _) ∘L cutN n k hδ _ (mult_csA τ)
  s₀₁ := (shN n k hδ R : _ →L[ℝ] _) ∘L cutN n k hδ _ (mult_snA τ)
  s₃₂ := (shN n k hδ (-R) : _ →L[ℝ] _) ∘L cutN n k hδ _ (mult_snA τ)
  c₀₂ := (shN n k hδ (-R) : _ →L[ℝ] _) ∘L cutN n k hδ _ (mult_csA τ)
  one₁ u := by
    change shN n k hδ R (cutN n k hδ _ (mult_csA τ) (cutN n k hδ _ (mult_csA τ) (shN n k hδ (-R) u))) + shN n k hδ R (cutN n k hδ _ (mult_snA τ) (cutN n k hδ _ (mult_snA τ) (shN n k hδ (-R) u))) = u
    rw [← map_add, cutN_sq, shN_shN, add_neg_cancel, shN_zero]
  one₂ u := by
    change shN n k hδ (-R) (cutN n k hδ _ (mult_snA τ) (cutN n k hδ _ (mult_snA τ) (shN n k hδ R u))) + shN n k hδ (-R) (cutN n k hδ _ (mult_csA τ) (cutN n k hδ _ (mult_csA τ) (shN n k hδ R u))) = u
    rw [← map_add, add_comm, cutN_sq, shN_shN, neg_add_cancel, shN_zero]
  one₃ u := by
    change cutN n k hδ _ (mult_csA τ) (shN n k hδ (-R) (shN n k hδ R (cutN n k hδ _ (mult_csA τ) u))) + cutN n k hδ _ (mult_snA τ) (shN n k hδ R (shN n k hδ (-R) (cutN n k hδ _ (mult_snA τ) u))) = u
    rw [shN_shN, shN_shN, neg_add_cancel, add_neg_cancel, shN_zero, shN_zero, cutN_sq]
  one₀ u := by
    change cutN n k hδ _ (mult_snA τ) (shN n k hδ (-R) (shN n k hδ R (cutN n k hδ _ (mult_snA τ) u))) + cutN n k hδ _ (mult_csA τ) (shN n k hδ R (shN n k hδ (-R) (cutN n k hδ _ (mult_csA τ) u))) = u
    rw [shN_shN, shN_shN, neg_add_cancel, add_neg_cancel, shN_zero, shN_zero, add_comm, cutN_sq]
  comm₂₁ u := by
    change shN n k hδ R (cutN n k hδ _ (mult_csA τ) (cutN n k hδ _ (mult_snA τ) _)) = shN n k hδ R (cutN n k hδ _ (mult_snA τ) (cutN n k hδ _ (mult_csA τ) _))
    rw [cutN_comm]
  comm₁₂ u := by
    change shN n k hδ (-R) (cutN n k hδ _ (mult_snA τ) (cutN n k hδ _ (mult_csA τ) _)) = shN n k hδ (-R) (cutN n k hδ _ (mult_csA τ) (cutN n k hδ _ (mult_snA τ) _))
    rw [cutN_comm]
  comm₀₃ u := by
    change cutN n k hδ _ (mult_csA τ) (shN n k hδ (-R) (shN n k hδ R (cutN n k hδ _ (mult_snA τ) u))) = cutN n k hδ _ (mult_snA τ) (shN n k hδ R (shN n k hδ (-R) (cutN n k hδ _ (mult_csA τ) u)))
    rw [shN_shN, shN_shN, neg_add_cancel, add_neg_cancel, shN_zero, shN_zero, cutN_comm]
  comm₃₀ u := by
    change cutN n k hδ _ (mult_snA τ) (shN n k hδ (-R) (shN n k hδ R (cutN n k hδ _ (mult_csA τ) u))) = cutN n k hδ _ (mult_csA τ) (shN n k hδ R (shN n k hδ (-R) (cutN n k hδ _ (mult_snA τ) u)))
    rw [shN_shN, shN_shN, neg_add_cancel, add_neg_cancel, shN_zero, shN_zero, cutN_comm]

variable (n k hδ) in
/-- **The rotation** `(v, w) ↦ (c v - σ w, σ v + c w)`. -/
def rotT (τ : ℝ) (w : P n k hδ) : P n k hδ := (cutN n k hδ _ (mult_csA τ) w.1 - cutN n k hδ _ (mult_snA τ) w.2, cutN n k hδ _ (mult_snA τ) w.1 + cutN n k hδ _ (mult_csA τ) w.2)

/-- The inverse of the total gluing map: the rotation, then the shift back. -/
theorem neckS_hat_symm (τ R : ℝ) (w : P n k hδ) : (neckS n k hδ τ R).hat.symm w = (B n k hδ R).symm (rotT n k hδ τ w) := by
  rw [Splice.hat_symm_apply, B_symm_apply]
  refine Prod.ext ?_ ?_
  · exact (map_sub (shN n k hδ R) (cutN n k hδ _ (mult_csA τ) w.1) (cutN n k hδ _ (mult_snA τ) w.2)).symm
  · exact (map_add (shN n k hδ (-R)) (cutN n k hδ _ (mult_snA τ) w.1) (cutN n k hδ _ (mult_csA τ) w.2)).symm

variable (n k hδ) in
/-- The operator `u ↦ θ' u`. -/
def dK : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H k hδ) := cutN n k hδ _ mult_dAng ∘L lowN n k hδ

variable (n k hδ) in
/-- **The operator** `κ₀ (u₁, u₂) = (θ' u₂, -θ' u₁)`. -/
def kap₀ : P n (k + 1) hδ →L[ℝ] P n k hδ := (dK n k hδ ∘L ContinuousLinearMap.snd ℝ (Fin n → H (k + 1) hδ) (Fin n → H (k + 1) hδ)).prod (-(dK n k hδ ∘L ContinuousLinearMap.fst ℝ (Fin n → H (k + 1) hδ) (Fin n → H (k + 1) hδ)))

theorem kap₀_apply (u : P n (k + 1) hδ) : kap₀ n k hδ u = (dK n k hδ u.2, -dK n k hδ u.1) := rfl

theorem isCompact_kap₀ : IsCompactOperator (kap₀ n k hδ) := by
  have h := isCompact_cutN_low (n := n) (k := k) (hδ := hδ) mult_dAng (L := 1) fun s hs => dAng_zero hs
  obtain ⟨C, hC, hC'⟩ := h.comp_clm (ContinuousLinearMap.snd ℝ (Fin n → H (k + 1) hδ) (Fin n → H (k + 1) hδ))
  obtain ⟨C', hD, hD'⟩ := (h.comp_clm (ContinuousLinearMap.fst ℝ (Fin n → H (k + 1) hδ) (Fin n → H (k + 1) hδ))).neg
  exact ⟨C ×ˢ C', hC.prod hD, by filter_upwards [hC', hD'] with x h1 h2 using ⟨h1, h2⟩⟩

theorem mult_smul_dAng (τ : ℝ) (l : ℕ) : Mult l fun s => τ * dAng s :=
  ExpEnds.mult (Am := 0) (Ap := 0) ⟨contDiff_const.mul expEnds_dAng.smooth, fun s hs => by rw [expEnds_dAng.right s hs]; ring, fun s hs => by rw [expEnds_dAng.left s hs]; ring⟩ l

theorem mult_dcsA (τ : ℝ) (l : ℕ) : Mult l fun s => -(τ * dAng s * snA τ s) :=
  ExpEnds.mult (Am := 0) (Ap := 0) ⟨((contDiff_const.mul expEnds_dAng.smooth).mul (expEnds_snA τ).smooth).neg, fun s hs => by rw [expEnds_dAng.right s hs]; ring, fun s hs => by rw [expEnds_dAng.left s hs]; ring⟩ l

theorem mult_dsnA (τ : ℝ) (l : ℕ) : Mult l fun s => τ * dAng s * csA τ s :=
  ExpEnds.mult (Am := 0) (Ap := 0) ⟨(contDiff_const.mul expEnds_dAng.smooth).mul (expEnds_csA τ).smooth, fun s hs => by rw [expEnds_dAng.right s hs]; ring, fun s hs => by rw [expEnds_dAng.left s hs]; ring⟩ l

theorem cut_dcsA (τ : ℝ) (u : Fin n → H (k + 1) hδ) : cutN n k hδ _ (mult_dcsA τ) (lowN n k hδ u) = -(τ • dK n k hδ (cutN n (k + 1) hδ _ (mult_snA τ) u)) := funext fun i => H.ext_ae (by
  change valCLM k hδ (mulF k hδ _ (isCoef_of_s (mult_dcsA τ)) (lowH k hδ (u i))) =ᵐ[cyl] valCLM k hδ (-(τ • mulF k hδ _ (isCoef_of_s mult_dAng) (mulF k hδ _ (isCoef_of_s (mult_snA τ)) (lowH k hδ (u i)))))
  rw [← neg_smul, map_smul]
  filter_upwards [val_mulF (isCoef_of_s (mult_dcsA τ)) (lowH k hδ (u i)), val_mulF (isCoef_of_s mult_dAng) (mulF k hδ _ (isCoef_of_s (mult_snA τ)) (lowH k hδ (u i))), val_mulF (isCoef_of_s (mult_snA τ)) (lowH k hδ (u i)),
    Lp.coeFn_smul (-τ) (valCLM k hδ (mulF k hδ _ (isCoef_of_s mult_dAng) (mulF k hδ _ (isCoef_of_s (mult_snA τ)) (lowH k hδ (u i)))))] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2, h3, smul_eq_mul]; ring)

theorem cut_dsnA (τ : ℝ) (u : Fin n → H (k + 1) hδ) : cutN n k hδ _ (mult_dsnA τ) (lowN n k hδ u) = τ • dK n k hδ (cutN n (k + 1) hδ _ (mult_csA τ) u) := funext fun i => H.ext_ae (by
  change valCLM k hδ (mulF k hδ _ (isCoef_of_s (mult_dsnA τ)) (lowH k hδ (u i))) =ᵐ[cyl] valCLM k hδ (τ • mulF k hδ _ (isCoef_of_s mult_dAng) (mulF k hδ _ (isCoef_of_s (mult_csA τ)) (lowH k hδ (u i))))
  rw [map_smul]
  filter_upwards [val_mulF (isCoef_of_s (mult_dsnA τ)) (lowH k hδ (u i)), val_mulF (isCoef_of_s mult_dAng) (mulF k hδ _ (isCoef_of_s (mult_csA τ)) (lowH k hδ (u i))), val_mulF (isCoef_of_s (mult_csA τ)) (lowH k hδ (u i)),
    Lp.coeFn_smul τ (valCLM k hδ (mulF k hδ _ (isCoef_of_s mult_dAng) (mulF k hδ _ (isCoef_of_s (mult_csA τ)) (lowH k hδ (u i)))))] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2, h3, smul_eq_mul]; ring)

/-- **The coefficients agree** where the cut-off functions do not vanish. -/
structure Match (τ : ℝ) (Z₁ Z₂ Z₃ Z₀ : Fin n → Fin n → ℝ × ℝ → ℝ) : Prop where
  c₁ : ∀ i l x, csA τ x.1 * (Z₁ i l x - Z₃ i l x) = 0
  s₁ : ∀ i l x, snA τ x.1 * (Z₁ i l x - Z₀ i l x) = 0
  s₂ : ∀ i l x, snA τ x.1 * (Z₂ i l x - Z₃ i l x) = 0
  c₂ : ∀ i l x, csA τ x.1 * (Z₂ i l x - Z₀ i l x) = 0

/-- **The rotation takes `D_{Z₃} ⊕ D_{Z₀}` to `D_{Z₁} ⊕ D_{Z₂} + τ κ₀`.** -/
theorem rotT_intertwines (τ : ℝ) {J' : Fin n → Fin n → ℝ} {Z₁ Z₂ Z₃ Z₀ : Fin n → Fin n → ℝ × ℝ → ℝ} (h₁ : IsCoefMat Z₁) (h₂ : IsCoefMat Z₂) (h₃ : IsCoefMat Z₃) (h₀ : IsCoefMat Z₀) (m : Match τ Z₁ Z₂ Z₃ Z₀) (w : P n (k + 1) hδ) :
    (dOp k hδ J' Z₁ h₁ (rotT n (k + 1) hδ τ w).1, dOp k hδ J' Z₂ h₂ (rotT n (k + 1) hδ τ w).2) + τ • kap₀ n k hδ (rotT n (k + 1) hδ τ w) = rotT n k hδ τ (dOp k hδ J' Z₃ h₃ w.1, dOp k hδ J' Z₀ h₀ w.2) := by
  refine Prod.ext ?_ ?_
  · change dOp k hδ J' Z₁ h₁ (cutN n (k + 1) hδ _ (mult_csA τ) w.1 - cutN n (k + 1) hδ _ (mult_snA τ) w.2) + τ • dK n k hδ (cutN n (k + 1) hδ _ (mult_snA τ) w.1 + cutN n (k + 1) hδ _ (mult_csA τ) w.2) =
      cutN n k hδ _ (mult_csA τ) (dOp k hδ J' Z₃ h₃ w.1) - cutN n k hδ _ (mult_snA τ) (dOp k hδ J' Z₀ h₀ w.2)
    rw [map_sub, dOp_cut (mult_csA τ) (mult_dcsA τ) (hasDerivAt_csA τ) h₁ h₃ m.c₁, dOp_cut (mult_snA τ) (mult_dsnA τ) (hasDerivAt_snA τ) h₁ h₀ m.s₁, cut_dcsA, cut_dsnA, map_add, smul_add]
    abel
  · change dOp k hδ J' Z₂ h₂ (cutN n (k + 1) hδ _ (mult_snA τ) w.1 + cutN n (k + 1) hδ _ (mult_csA τ) w.2) + τ • -dK n k hδ (cutN n (k + 1) hδ _ (mult_csA τ) w.1 - cutN n (k + 1) hδ _ (mult_snA τ) w.2) =
      cutN n k hδ _ (mult_snA τ) (dOp k hδ J' Z₃ h₃ w.1) + cutN n k hδ _ (mult_csA τ) (dOp k hδ J' Z₀ h₀ w.2)
    rw [map_add, dOp_cut (mult_csA τ) (mult_dcsA τ) (hasDerivAt_csA τ) h₂ h₀ m.c₂, dOp_cut (mult_snA τ) (mult_dsnA τ) (hasDerivAt_snA τ) h₂ h₃ m.s₂, cut_dcsA, cut_dsnA, map_sub, smul_neg, smul_sub]
    abel

end SFT.Orientation
