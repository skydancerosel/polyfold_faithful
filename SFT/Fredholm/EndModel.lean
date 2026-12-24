import SFT.Fredholm.NeckInverse
import SFT.Fredholm.HalfCylinder

/-!
# A model for one end, invertible on the spaces with weights at both ends

`A = -J ∂_t - S(t)`, `D = ∂_s - A = ∂_s + J ∂_t + S(t)`.  On the maps with the weight `e^{δ|s|}` the operator `D` is in general
not invertible: its index is minus the dimension of the space of eigenvectors with eigenvalues in `(-δ, δ)`.  For a parametrix
near one end of a punctured surface we need an operator which agrees with `D` near this end and is invertible.  It is

  `D + κ(s)`, `κ = c₊` for `s ≥ 1`, `κ = c₋` for `s ≤ -1`.

* `gam β c₋ c₊`: a smooth `Γ` with `Γ(s) = c₊ s` for `s ≥ 1`, `Γ(s) = c₋ s` for `s ≤ -1`; `κ = Γ'` (`kap`).
* **`endOp_bijective`**: `D + κ : H^{m+1,δ} → H^{m,δ}` is bijective if `σ(A)` contains no `-a` with `a` between `-δ - c₋` and
  `δ - c₊`.  For a positive end with `σ(A) ∩ (-Δ, 0) = ∅`, `0 < δ < Δ`, take `c₊ = 0`, `c₋ = -Δ`; for a negative end with
  `σ(A) ∩ (0, Δ) = ∅` take `c₋ = 0`, `c₊ = Δ`.  Then the same operator is invertible for all weights `δ_m ∈ (0, Δ)`.

This is used for Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11, where the weights `δ_m` lie in the spectral gaps of the
asymptotic operators.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ### Functions which are exponential for `|s| > 1` -/

/-- `χ = A₊ e^{c₊ s}` for `s > 1` and `χ = A₋ e^{c₋ s}` for `s < -1`. -/
structure ExpEnds (χ : ℝ → ℝ) (Am cm Ap cp : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  right : ∀ s, 1 < s → χ s = Ap * Real.exp (cp * s)
  left : ∀ s, s < -1 → χ s = Am * Real.exp (cm * s)

theorem iteratedDeriv_const_mul_exp (A c : ℝ) (i : ℕ) (s : ℝ) :
    iteratedDeriv i (fun s => A * Real.exp (c * s)) s = A * (c ^ i * Real.exp (c * s)) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]

/-- The bounds needed for the multiplication with `χ`. -/
theorem ExpEnds.bound {χ ρ σ : ℝ → ℝ} {Am cm Ap cp : ℝ} (h : ExpEnds χ Am cm Ap cp) (hρ : Continuous ρ)
    (hσ : Continuous σ) (hσ0 : ∀ s, 0 < σ s) (hp : Ap = 0 ∨ ∀ s, 1 < s → |ρ s| * Real.exp (cp * s) ≤ σ s)
    (hm : Am = 0 ∨ ∀ s, s < -1 → |ρ s| * Real.exp (cm * s) ≤ σ s) (i : ℕ) :
    ∃ C, ∀ s, |ρ s * iteratedDeriv i χ s| ≤ C * σ s := by
  have hc : Continuous (iteratedDeriv i χ) := h.smooth.continuous_iteratedDeriv i (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (((hρ.mul hc).div hσ fun s => (hσ0 s).ne').continuousOn)
  have key : ∀ {A c s : ℝ}, (A = 0 ∨ |ρ s| * Real.exp (c * s) ≤ σ s) →
      |ρ s * (A * (c ^ i * Real.exp (c * s)))| ≤ |A * c ^ i| * σ s := fun {A c s} hh => by
    rcases hh with rfl | hh
    · simp
    · rw [show ρ s * (A * (c ^ i * Real.exp (c * s))) = A * c ^ i * (ρ s * Real.exp (c * s)) by ring, abs_mul,
        abs_mul (ρ s), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  refine ⟨|C| + |Ap * cp ^ i| + |Am * cm ^ i|, fun s => ?_⟩
  have z := (hσ0 s).le
  have z1 : 0 ≤ |C| * σ s := by positivity
  have z2 : 0 ≤ |Ap * cp ^ i| * σ s := by positivity
  have z3 : 0 ≤ |Am * cm ^ i| * σ s := by positivity
  rcases lt_or_ge 1 s with h1 | h1
  · have e : iteratedDeriv i χ s = Ap * (cp ^ i * Real.exp (cp * s)) := by
      have : χ =ᶠ[𝓝 s] fun s => Ap * Real.exp (cp * s) := by
        filter_upwards [lt_mem_nhds h1] with t ht using h.right t ht
      rw [this.iteratedDeriv_eq, iteratedDeriv_const_mul_exp]
    rw [e]
    linarith [key (A := Ap) (c := cp) (s := s) (hp.imp id fun hh => hh s h1)]
  rcases lt_or_ge s (-1) with h2 | h2
  · have e : iteratedDeriv i χ s = Am * (cm ^ i * Real.exp (cm * s)) := by
      have : χ =ᶠ[𝓝 s] fun s => Am * Real.exp (cm * s) := by
        filter_upwards [gt_mem_nhds h2] with t ht using h.left t ht
      rw [this.iteratedDeriv_eq, iteratedDeriv_const_mul_exp]
    rw [e]
    linarith [key (A := Am) (c := cm) (s := s) (hm.imp id fun hh => hh s h2)]
  · have h3 := hC s ⟨h2, h1⟩
    rw [Real.norm_eq_abs, Pi.div_apply, Pi.mul_apply, abs_div, abs_of_pos (hσ0 s), div_le_iff₀ (hσ0 s)] at h3
    have h4 : C * σ s ≤ |C| * σ s := mul_le_mul_of_nonneg_right (le_abs_self _) z
    linarith

/-- A function which vanishes for `|s| > 1` has bounded derivatives. -/
theorem ExpEnds.mult {χ : ℝ → ℝ} {Am Ap : ℝ} (h : ExpEnds χ Am 0 Ap 0) (l : ℕ) : Mult l χ := by
  refine ⟨h.smooth, ?_⟩
  choose C hC using fun i => h.bound (ρ := fun _ => 1) (σ := fun _ => 1) continuous_const continuous_const
    (fun _ => one_pos) (Or.inr fun s _ => by simp) (Or.inr fun s _ => by simp) i
  refine ⟨∑ i ∈ Finset.range (l + 1), |C i|, fun i hi s => ?_⟩
  have := hC i s
  simp only [one_mul, mul_one] at this
  exact (this.trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega)))

theorem memLp_mul_weight {ρ σ χ : ℝ → ℝ} (hρ : Continuous ρ) (hσ : Continuous σ) (hσ0 : ∀ s, 0 < σ s)
    (hχ : Continuous χ) {C : ℝ} (hC : ∀ s, |ρ s * χ s| ≤ C * σ s) {u : ℝ × ℝ → ℝ}
    (hu : MemLp (fun x => σ x.1 * u x) 2 cyl) : MemLp (fun x => ρ x.1 * (χ x.1 * u x)) 2 cyl := by
  have hm : AEStronglyMeasurable u cyl := by
    refine ((((hσ.inv₀ fun s => (hσ0 s).ne').comp continuous_fst).aestronglyMeasurable.mul hu.1)).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply, Function.comp, Pi.inv_apply]
    rw [← mul_assoc, inv_mul_cancel₀ (hσ0 _).ne', one_mul]
  refine hu.of_le_mul (c := C) (((hρ.comp continuous_fst).aestronglyMeasurable).mul
    (((hχ.comp continuous_fst).aestronglyMeasurable).mul hm)) (ae_of_all _ fun x => ?_)
  rw [← mul_assoc, norm_mul, norm_mul (σ _), ← mul_assoc, Real.norm_eq_abs, Real.norm_eq_abs (σ _), abs_of_pos (hσ0 _)]
  exact mul_le_mul_of_nonneg_right (hC x.1) (norm_nonneg _)

section Mul

variable {m : ℕ} {δ a : ℝ} {hδ : 0 ≤ δ} {χ : ℝ → ℝ} {Am cm Ap cp : ℝ}

/-- `χ u` for `u` with the weight `e^{δ|s|}`. -/
theorem ExpEnds.memW (h : ExpEnds χ Am cm Ap cp) (hp : Ap = 0 ∨ a + cp ≤ δ) (hm : Am = 0 ∨ -δ ≤ a + cm)
    (u : H m hδ) : MemW m a fun x => χ x.1 * valCLM m hδ u x := by
  have hb := h.bound (ρ := fun s => Real.exp (a * s)) (σ := fun s => Real.exp (δ * |s|)) (by fun_prop) (by fun_prop)
    (fun s => Real.exp_pos _) (hp.imp id fun hh s hs => by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, abs_of_pos (by linarith)]
      exact Real.exp_le_exp.2 (by nlinarith)) (hm.imp id fun hh s hs => by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, abs_of_neg (by linarith)]
      exact Real.exp_le_exp.2 (by nlinarith))
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hb 0
    simp only [iteratedDeriv_zero] at hC
    exact memLp_mul_weight (by fun_prop) (σ := fun s => Real.exp (δ * |s|)) (by fun_prop) (fun s => Real.exp_pos _)
      h.smooth.continuous hC (memLp_wt_val u)
  · refine weighted_mul (σ := fun s => Real.exp (δ * |s|)) (locL_val u) (memLp_wt_val u) (fun p q hpq => ?_) h.smooth
      (by fun_prop) (by fun_prop) (fun s => Real.exp_pos _) hb
    obtain ⟨g, h1, h2⟩ := memH_val u p q hpq
    exact ⟨g, locL_of_memLp (memLp_of_weighted hδ h2), h1, h2⟩

/-- `χ u ∈ H^{m,δ}` for `u` with the weight `e^{a s}`. -/
theorem ExpEnds.memH (h : ExpEnds χ Am cm Ap cp) (hp : Ap = 0 ∨ δ + cp ≤ a) (hm : Am = 0 ∨ a ≤ -δ + cm)
    (hδ : 0 ≤ δ) {u : ℝ × ℝ → ℝ} (hu : MemW m a u) :
    MemH m δ (fun x => χ x.1 * u x) ∧ MemLp (fun x => χ x.1 * u x) 2 cyl := by
  have hb := h.bound (ρ := fun s => Real.exp (δ * |s|)) (σ := fun s => Real.exp (a * s)) (by fun_prop) (by fun_prop)
    (fun s => Real.exp_pos _) (hp.imp id fun hh s hs => by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, abs_of_pos (by linarith)]
      exact Real.exp_le_exp.2 (by nlinarith)) (hm.imp id fun hh s hs => by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, abs_of_neg (by linarith)]
      exact Real.exp_le_exp.2 (by nlinarith))
  refine ⟨?_, ?_⟩
  · refine weighted_mul (σ := fun s => Real.exp (a * s)) (locL_of_exp hu.1) hu.1 (fun p q hpq => ?_) h.smooth
      (by fun_prop) (by fun_prop) (fun s => Real.exp_pos _) hb
    obtain ⟨g, h1, h2⟩ := hu.2 p q hpq
    exact ⟨g, locL_of_exp h2, h1, h2⟩
  · obtain ⟨C, hC⟩ := hb 0
    simp only [iteratedDeriv_zero] at hC
    exact memLp_of_weighted hδ (memLp_mul_weight (ρ := fun s => Real.exp (δ * |s|)) (by fun_prop)
      (σ := fun s => Real.exp (a * s)) (by fun_prop) (fun s => Real.exp_pos _) h.smooth.continuous hC hu.1)

end Mul

theorem MemW.congr_ae {m : ℕ} {a : ℝ} {u v : ℝ × ℝ → ℝ} (h : MemW m a u) (e : u =ᵐ[cyl] v) : MemW m a v :=
  ⟨h.1.ae_eq (e.mono fun x hx => by simp only [hx]), fun p q hpq => by
    obtain ⟨g, h1, h2⟩ := h.2 p q hpq
    exact ⟨g, h1.congr_ae e (ae_eq_refl _), h2⟩⟩

/-! ### The function `Γ` -/

section Gam

variable {β : ℝ → ℝ}

/-- `Γ(s) = c₋ s` for `s ≤ -1`, `Γ(s) = c₊ s` for `s ≥ 1`. -/
def gam (β : ℝ → ℝ) (cm cp s : ℝ) : ℝ := (cm * β s + cp * β (-s)) * s

/-- `κ = Γ'`. -/
def kap (β : ℝ → ℝ) (cm cp : ℝ) : ℝ → ℝ := deriv (gam β cm cp)

variable (hβ : IsCutoff β) (cm cp : ℝ)
include hβ

theorem contDiff_gam : ContDiff ℝ ∞ (gam β cm cp) :=
  ((contDiff_const.mul hβ.smooth).add (contDiff_const.mul (hβ.smooth.comp contDiff_neg))).mul contDiff_id

theorem gam_right {s : ℝ} (hs : 1 ≤ s) : gam β cm cp s = cp * s := by
  rw [gam, hβ.zero_of_ge hs, hβ.one_of_le _ (by linarith)]; ring

theorem gam_left {s : ℝ} (hs : s ≤ -1) : gam β cm cp s = cm * s := by
  rw [gam, hβ.one_of_le _ hs, hβ.zero_of_ge (by linarith)]; ring

theorem expEnds_kap : ExpEnds (kap β cm cp) cm 0 cp 0 where
  smooth := (contDiff_infty_iff_deriv.1 (contDiff_gam hβ cm cp)).2
  right s hs := by
    have : gam β cm cp =ᶠ[𝓝 s] fun s => cp * s := by
      filter_upwards [lt_mem_nhds hs] with t ht using gam_right hβ cm cp ht.le
    rw [kap, this.deriv_eq]; simp
  left s hs := by
    have : gam β cm cp =ᶠ[𝓝 s] fun s => cm * s := by
      filter_upwards [gt_mem_nhds hs] with t ht using gam_left hβ cm cp ht.le
    rw [kap, this.deriv_eq]; simp

theorem isCoef_kap : IsCoef fun x : ℝ × ℝ => kap β cm cp x.1 := isCoef_of_s (expEnds_kap hβ cm cp).mult

/-- `β(-s) e^{±Γ}`. -/
theorem expEnds_right (σ : ℝ) : ExpEnds (fun s => β (-s) * Real.exp (σ * gam β cm cp s)) 0 0 1 (σ * cp) where
  smooth := (hβ.smooth.comp contDiff_neg).mul ((contDiff_const.mul (contDiff_gam hβ cm cp)).exp)
  right s hs := by rw [gam_right hβ cm cp hs.le, hβ.one_of_le _ (by linarith), mul_assoc]
  left s hs := by rw [hβ.zero_of_ge (by linarith)]; simp

/-- `β(s) e^{±Γ}`. -/
theorem expEnds_left (σ : ℝ) : ExpEnds (fun s => β s * Real.exp (σ * gam β cm cp s)) 1 (σ * cm) 0 0 where
  smooth := hβ.smooth.mul ((contDiff_const.mul (contDiff_gam hβ cm cp)).exp)
  right s hs := by rw [hβ.zero_of_ge hs.le]; simp
  left s hs := by rw [gam_left hβ cm cp hs.le, hβ.one_of_le _ hs.le, mul_assoc]

/-- `(β(-s))' e^{Γ}`. -/
theorem expEnds_mid : ExpEnds (fun s => deriv (fun s => β (-s)) s * Real.exp (gam β cm cp s)) 0 0 0 0 where
  smooth := (contDiff_infty_iff_deriv.1 (hβ.smooth.comp contDiff_neg)).2.mul (contDiff_gam hβ cm cp).exp
  right s hs := by
    have : (fun s => β (-s)) =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [lt_mem_nhds hs] with t ht using hβ.one_of_le _ (by linarith)
    rw [this.deriv_eq]; simp
  left s hs := by
    have : (fun s => β (-s)) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hs] with t ht using hβ.zero_of_ge (by linarith)
    rw [this.deriv_eq]; simp

end Gam

/-! ### The operator -/

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}
variable {m : ℕ} {δ : ℝ} {β : ℝ → ℝ}

variable (b S β) in
/-- The matrix of `S(t) + κ(s)`. -/
def matK (cm cp : ℝ) (k l : Fin n) (x : ℝ × ℝ) : ℝ := matS b S k l x + (if k = l then 1 else 0) * kap β cm cp x.1

theorem isCoef_matK (hs : IsLoopSmooth S) (hβ : IsCutoff β) (cm cp : ℝ) : IsCoefMat (matK b S β cm cp) := fun k l =>
  (isCoef_matS hs k l).add ((IsCoef.const _).mul (isCoef_kap hβ cm cp))

theorem matK_right (hβ : IsCutoff β) (cm : ℝ) (k l : Fin n) {x : ℝ × ℝ} (hx : 1 < x.1) :
    matK b S β cm 0 k l x = matS b S k l x := by
  rw [matK, (expEnds_kap hβ cm 0).right _ hx]; simp

theorem matK_left (hβ : IsCutoff β) (cp : ℝ) (k l : Fin n) {x : ℝ × ℝ} (hx : x.1 < -1) :
    matK b S β 0 cp k l x = matS b S k l x := by
  rw [matK, (expEnds_kap hβ 0 cp).left _ hx]; simp

/-- The difference of two operators is a multiplication operator. -/
theorem dOp_sub_dOp {hδ : 0 ≤ δ} {J' : Fin n → Fin n → ℝ} {Z Z' : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z)
    (hZ' : IsCoefMat Z') {B : Fin n → Fin n → ℝ × ℝ → ℝ} (hB : IsCoefMat B) (h : ∀ k l x, Z k l x = Z' k l x + B k l x)
    (u : Fin n → H (m + 1) hδ) (k : Fin n) :
    dOp m hδ J' Z hZ u k = dOp m hδ J' Z' hZ' u k + ∑ l, mulF m hδ (B k l) (hB k l) (lowH m hδ (u l)) := by
  have e : ∀ l, mulF m hδ (Z k l) (hZ k l) (lowH m hδ (u l)) = mulF m hδ (Z' k l) (hZ' k l) (lowH m hδ (u l)) +
      mulF m hδ (B k l) (hB k l) (lowH m hδ (u l)) := fun l => by
    refine H.ext_ae ?_
    rw [map_add]
    filter_upwards [val_mulF (hZ k l) (lowH m hδ (u l)), val_mulF (hZ' k l) (lowH m hδ (u l)),
      val_mulF (hB k l) (lowH m hδ (u l)), Lp.coeFn_add (valCLM m hδ (mulF m hδ (Z' k l) (hZ' k l) (lowH m hδ (u l))))
        (valCLM m hδ (mulF m hδ (B k l) (hB k l) (lowH m hδ (u l))))] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, h]; ring
  simp only [dOp_apply, tOp_apply, e, Finset.sum_add_distrib]
  abel

/-- `(D + κ) u = f` as an equation for `D`. -/
theorem val_dOp_matK {hδ : 0 ≤ δ} (hs : IsLoopSmooth S) (hβ : IsCutoff β) (cm cp : ℝ) (u : Fin n → H (m + 1) hδ)
    (k : Fin n) : valCLM m hδ (dOp m hδ (matJ b J) (matK b S β cm cp) (isCoef_matK hs hβ cm cp) u k) =ᵐ[cyl]
      fun x => valCLM m hδ (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) u k) x +
        kap β cm cp x.1 * valCLM (m + 1) hδ (u k) x := by
  have e := dOp_sub_dOp (J' := matJ b J) (isCoef_matK (b := b) hs hβ cm cp) (isCoef_matS hs)
    (B := fun k l x => (if k = l then 1 else 0) * kap β cm cp x.1) (fun k l => (IsCoef.const _).mul (isCoef_kap hβ cm cp))
    (fun _ _ _ => rfl) u k
  have e2 : ∑ l, mulF m hδ (fun x => (if k = l then 1 else 0) * kap β cm cp x.1)
      ((IsCoef.const _).mul (isCoef_kap hβ cm cp)) (lowH m hδ (u l)) =
        mulF m hδ _ (isCoef_kap hβ cm cp) (lowH m hδ (u k)) := by
    rw [Finset.sum_eq_single k]
    · refine H.ext_ae ?_
      filter_upwards [val_mulF ((IsCoef.const (if k = k then 1 else 0)).mul (isCoef_kap hβ cm cp)) (lowH m hδ (u k)),
        val_mulF (isCoef_kap hβ cm cp) (lowH m hδ (u k))] with x h1 h2
      rw [h1, h2]; simp
    · intro l _ hl
      refine H.ext_ae ?_
      rw [map_zero]
      filter_upwards [val_mulF ((IsCoef.const (if k = l then 1 else 0)).mul (isCoef_kap hβ cm cp)) (lowH m hδ (u l)),
        Lp.coeFn_zero ℝ 2 cyl] with x h1 h2
      rw [h1, h2, if_neg (Ne.symm hl)]; simp
    · simp
  rw [e, e2, map_add]
  filter_upwards [Lp.coeFn_add (valCLM m hδ (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) u k))
    (valCLM m hδ (mulF m hδ _ (isCoef_kap hβ cm cp) (lowH m hδ (u k)))),
    val_mulF (isCoef_kap hβ cm cp) (lowH m hδ (u k))] with x h1 h2
  rw [h1, Pi.add_apply, h2, val_lowH]

/-- A right side which has two weights without a point of the spectrum in between has a solution with both weights. -/
theorem exists_sol_two_weights (hS : IsSymm S) (hs : IsLoopSmooth S) {a a' : ℝ}
    (hgap : ∀ c ∈ uIcc a a', -c ∉ specSet (asymOp J S)) {f : Fin n → ℝ × ℝ → ℝ} (h1 : ∀ k, MemW m a (f k))
    (h2 : ∀ k, MemW m a' (f k)) : ∃ u : Fin n → ℝ × ℝ → ℝ, (∀ k, MemW (m + 1) a (u k)) ∧ (∀ k, MemW (m + 1) a' (u k)) ∧
      IsWeakSol (matJ b J) (matS b S) u f := by
  wlog haa : a ≤ a' generalizing a a'
  · obtain ⟨u, h3, h4, h5⟩ := this (by rwa [uIcc_comm]) h2 h1 (le_of_not_ge haa)
    exact ⟨u, h4, h3, h5⟩
  obtain ⟨u, hu, hu1, -⟩ := exists_unique_weakSol (b := b) (J := J) (a := a) hS hs (hgap _ left_mem_uIcc) h1
  obtain ⟨v, hv, hv1⟩ := weight_improvement (b := b) (J := J) hS hs haa (fun μ hμ h => hgap (-μ)
    (by rw [uIcc_of_le haa]; exact ⟨by linarith [h.2], by linarith [h.1]⟩) (by rwa [neg_neg])) (fun k => (hu k).1) h2 hu1
  exact ⟨u, hu, fun k => (hv k).congr_ae (hv1 k).symm, hu1⟩

variable (hδ : 0 ≤ δ) {cm cp : ℝ} (hgap : ∀ a ∈ uIcc (-δ - cm) (δ - cp), -a ∉ specSet (asymOp J S))

include hgap in
theorem endOp_injective (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    Injective (dOp m hδ (matJ b J) (matK b S β cm cp) (isCoef_matK hs hβ cm cp)) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  set E : ℝ → ℝ := fun s => Real.exp (gam β cm cp s) with hE
  have hEs : ContDiff ℝ ∞ E := (contDiff_gam hβ cm cp).exp
  have hEd : ∀ s, deriv E s = kap β cm cp s * E s := fun s => by
    have := (((contDiff_gam hβ cm cp).differentiable (by simp)) s).hasDerivAt.exp
    rw [this.deriv, mul_comm]; rfl
  have hLu : ∀ k, LocL (valCLM (m + 1) hδ (u k)) := fun k => locL_val _
  have hD := isWeakSol_dOp (b := b) (J := J) hS hs u
  have h0 : ∀ k, (fun x => valCLM m hδ (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) u k) x +
      kap β cm cp x.1 * valCLM (m + 1) hδ (u k) x) =ᵐ[cyl] 0 := fun k => by
    have h1 := val_dOp_matK (b := b) (J := J) hs hβ cm cp u k
    rw [hu, Pi.zero_apply, map_zero] at h1
    exact h1.symm.trans (Lp.coeFn_zero ℝ 2 cyl)
  -- `D(e^Γ u) = 0`
  have h1 : IsWeakSol (matJ b J) (matS b S) (fun k x => E x.1 * valCLM (m + 1) hδ (u k) x) fun _ _ => 0 := by
    refine (hD.mul_s (isCoef_matS hs) hLu (fun k => locL_val _) hEs).congr_ae (fun _ => ae_eq_refl _) fun k => ?_
    filter_upwards [h0 k] with x hx
    rw [hEd]; simp only [Pi.zero_apply] at hx; linear_combination E x.1 * hx
  -- `β(-s) e^Γ u`
  have eR : (fun s => β (-s) * Real.exp (1 * gam β cm cp s)) = fun s => β (-s) * E s := by simp only [one_mul, hE]
  have eL : (fun s => β s * Real.exp (1 * gam β cm cp s)) = fun s => β s * E s := by simp only [one_mul, hE]
  have hR := expEnds_right hβ cm cp 1
  have hL := expEnds_left hβ cm cp 1
  rw [eR] at hR
  rw [eL] at hL
  have h2 : IsWeakSol (matJ b J) (matS b S) (fun k x => β (-x.1) * E x.1 * valCLM (m + 1) hδ (u k) x)
      fun k x => deriv (fun s => β (-s)) x.1 * Real.exp (gam β cm cp x.1) * valCLM (m + 1) hδ (u k) x := by
    refine (h1.mul_s (isCoef_matS hs) (fun k => LocL.mul_smPer (A := fun x => E x.1) ⟨hEs.comp contDiff_fst, fun _ _ => rfl⟩ (hLu k))
      (fun _ => LocL.zero) (hβ.smooth.comp contDiff_neg)).congr_ae (fun k => ae_of_all _ fun x => ?_)
      fun k => ae_of_all _ fun x => ?_
    · simp only [Function.comp]; ring
    · simp only [mul_zero, zero_add, hE]
      rw [mul_assoc]; rfl
  have w1 : ∀ k, MemW (m + 1) (-δ - cm) fun x => β (-x.1) * E x.1 * valCLM (m + 1) hδ (u k) x := by
    rcases le_total (-δ - cm) (δ - cp) with hh | hh
    · exact fun k => hR.memW (Or.inr (by linarith)) (Or.inl rfl) _
    · obtain ⟨v, hv, hv1⟩ := weight_improvement (b := b) (J := J) (m := m) hS hs hh (fun μ hμ h => hgap (-μ)
        (by rw [uIcc_of_ge hh]; exact ⟨by linarith [h.2], by linarith [h.1]⟩) (by rwa [neg_neg]))
        (fun k => (hR.memW (m := m + 1) (Or.inr (by linarith)) (Or.inl rfl) (u k)).1) (fun k => by
          exact ((expEnds_mid hβ cm cp).memW (a := -δ - cm) (Or.inl rfl) (Or.inl rfl) (lowH m hδ (u k))).congr_ae
            (ae_of_all _ fun x => by rw [val_lowH])) h2
      exact fun k => (hv k).congr_ae (hv1 k).symm
  have w2 : ∀ k, MemW (m + 1) (-δ - cm) fun x => β x.1 * E x.1 * valCLM (m + 1) hδ (u k) x := fun k =>
    hL.memW (Or.inl rfl) (Or.inr (by linarith)) _
  have h3 := weak_unique_exp hS hs (-δ - cm) (fun k => ((w1 k).1.add (w2 k).1).ae_eq (ae_of_all _ fun x => by
    simp only [Pi.add_apply]
    linear_combination Real.exp ((-δ - cm) * x.1) * E x.1 * valCLM (m + 1) hδ (u k) x * hβ.symm x.1)) h1
  funext k
  refine H.ext_ae ?_
  rw [Pi.zero_apply, map_zero]
  filter_upwards [h3 k, Lp.coeFn_zero ℝ 2 cyl] with x a1 a2
  rw [a2, Pi.zero_apply]
  exact (mul_eq_zero.1 a1).resolve_left (Real.exp_pos _).ne'

include hgap in
theorem endOp_surjective (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    Surjective (dOp m hδ (matJ b J) (matK b S β cm cp) (isCoef_matK hs hβ cm cp)) := fun f => by
  set am := -δ - cm with ham
  set ap := δ - cp with hap
  have hR := expEnds_right hβ cm cp 1
  have hL := expEnds_left hβ cm cp 1
  have hR' := expEnds_right hβ cm cp (-1)
  have hL' := expEnds_left hβ cm cp (-1)
  have g1 : ∀ c ∈ uIcc (min am ap) ap, -c ∉ specSet (asymOp J S) := fun c hc =>
    hgap c (uIcc_subset_uIcc ⟨le_rfl, min_le_max⟩ right_mem_uIcc hc)
  have g2 : ∀ c ∈ uIcc am (max am ap), -c ∉ specSet (asymOp J S) := fun c hc =>
    hgap c (uIcc_subset_uIcc left_mem_uIcc ⟨min_le_max, le_rfl⟩ hc)
  have k1 : min am ap ≤ ap := min_le_right _ _
  have k2 : am ≤ max am ap := le_max_left _ _
  obtain ⟨u, u1, u2, hu⟩ := exists_sol_two_weights (b := b) (J := J) hS hs g1
    (fun k => hR.memW (Or.inr (by linarith)) (Or.inl rfl) (f k))
    fun k => hR.memW (Or.inr (by linarith)) (Or.inl rfl) (f k)
  obtain ⟨u', u1', u2', hu'⟩ := exists_sol_two_weights (b := b) (J := J) hS hs g2
    (fun k => hL.memW (Or.inl rfl) (Or.inr (by linarith)) (f k))
    fun k => hL.memW (Or.inl rfl) (Or.inr (by linarith)) (f k)
  have lu : ∀ k, LocL (u k) := fun k => locL_of_exp (u1 k).1
  have lu' : ∀ k, LocL (u' k) := fun k => locL_of_exp (u1' k).1
  have l1 : ∀ k, LocL fun x => β (-x.1) * Real.exp (1 * gam β cm cp x.1) * valCLM m hδ (f k) x := fun k =>
    LocL.mul_smPer (A := fun x => β (-x.1) * Real.exp (1 * gam β cm cp x.1))
      ⟨hR.smooth.comp contDiff_fst, fun _ _ => rfl⟩ (locL_val _)
  have l2 : ∀ k, LocL fun x => β x.1 * Real.exp (1 * gam β cm cp x.1) * valCLM m hδ (f k) x := fun k =>
    LocL.mul_smPer (A := fun x => β x.1 * Real.exp (1 * gam β cm cp x.1))
      ⟨hL.smooth.comp contDiff_fst, fun _ _ => rfl⟩ (locL_val _)
  -- the solution `e^{-Γ}(u₊ + u₋)`
  have m1 := fun k => hR'.memH (δ := δ) (Or.inr (by linarith)) (Or.inl rfl) hδ (u2 k)
  have m2 := fun k => hL'.memH (δ := δ) (Or.inl rfl) (Or.inr (by linarith [min_le_left am ap])) hδ (u1 k)
  have m3 := fun k => hR'.memH (δ := δ) (Or.inr (by linarith [le_max_right am ap])) (Or.inl rfl) hδ (u2' k)
  have m4 := fun k => hL'.memH (δ := δ) (Or.inl rfl) (Or.inr (by linarith)) hδ (u1' k)
  set E' : ℝ → ℝ := fun s => Real.exp (-1 * gam β cm cp s) with hE'
  have hEs : ContDiff ℝ ∞ E' := (contDiff_const.mul (contDiff_gam hβ cm cp)).exp
  have hEd : ∀ s, deriv E' s = -kap β cm cp s * E' s := fun s => by
    have := ((((contDiff_gam hβ cm cp).differentiable (by simp)) s).hasDerivAt.const_mul (-1)).exp
    rw [this.deriv, mul_comm]; simp only [kap, hE', neg_one_mul]
  have key : ∀ k, ∃ w : H (m + 1) hδ, valCLM (m + 1) hδ w =ᵐ[cyl] fun x => E' x.1 * (u k x + u' k x) := fun k => by
    have c1 := memH_add hδ (memH_add hδ (m1 k).1 (m2 k).1 (m1 k).2 (m2 k).2)
      (memH_add hδ (m3 k).1 (m4 k).1 (m3 k).2 (m4 k).2) ((m1 k).2.add (m2 k).2) ((m3 k).2.add (m4 k).2)
    have c2 := ((m1 k).2.add (m2 k).2).add ((m3 k).2.add (m4 k).2)
    have e : (fun x : ℝ × ℝ => (β (-x.1) * E' x.1 * u k x + β x.1 * E' x.1 * u k x) +
        (β (-x.1) * E' x.1 * u' k x + β x.1 * E' x.1 * u' k x)) = fun x => E' x.1 * (u k x + u' k x) := by
      funext x
      linear_combination E' x.1 * (u k x + u' k x) * hβ.symm x.1
    have c1' : MemH (m + 1) δ fun x => E' x.1 * (u k x + u' k x) := by rw [← e]; exact c1
    have c2' : MemLp (fun x => E' x.1 * (u k x + u' k x)) 2 cyl := by rw [← e]; exact c2
    have h5 : MemH (m + 1) δ c2'.toLp := fun p q hpq => by
      obtain ⟨g, a1, a2⟩ := c1' p q hpq
      exact ⟨g, a1.congr_ae c2'.coeFn_toLp.symm (ae_eq_refl _), a2⟩
    exact ⟨((⟨c2'.toLp, h5⟩ : Hsub (m + 1) hδ) : H (m + 1) hδ), c2'.coeFn_toLp⟩
  choose w hw using key
  refine ⟨w, ?_⟩
  have h1 : IsWeakSol (matJ b J) (matS b S) (fun k => valCLM (m + 1) hδ (w k)) fun k x =>
      valCLM m hδ (f k) x - kap β cm cp x.1 * valCLM (m + 1) hδ (w k) x := by
    refine ((hu.add (isCoef_matS hs) hu' lu lu' l1 l2).mul_s (isCoef_matS hs) (fun k => (lu k).add (lu' k))
      (fun k => (l1 k).add (l2 k)) hEs).congr_ae (fun k => (hw k).symm) fun k => ?_
    filter_upwards [hw k] with x hx
    have e3 : E' x.1 * Real.exp (1 * gam β cm cp x.1) = 1 := by rw [hE', ← Real.exp_add]; simp
    rw [hx, hEd]
    linear_combination valCLM m hδ (f k) x * E' x.1 * Real.exp (1 * gam β cm cp x.1) * hβ.symm x.1 +
      valCLM m hδ (f k) x * e3
  have h2 : dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) w =
      fun k => f k - mulF m hδ _ (isCoef_kap hβ cm cp) (lowH m hδ (w k)) := by
    refine IsWeakSol.dOp_eq hS hs (h1.congr_ae (fun _ => ae_eq_refl _) fun k => ?_)
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (valCLM m hδ (f k)) (valCLM m hδ (mulF m hδ _ (isCoef_kap hβ cm cp) (lowH m hδ (w k)))),
      val_mulF (isCoef_kap hβ cm cp) (lowH m hδ (w k))] with x a1 a2
    rw [a1, Pi.sub_apply, a2, val_lowH]
  funext k
  refine H.ext_ae ?_
  have h3 := val_dOp_matK (b := b) (J := J) hs hβ cm cp w k
  rw [h2] at h3
  simp only [map_sub] at h3
  filter_upwards [h3, Lp.coeFn_sub (valCLM m hδ (f k)) (valCLM m hδ (mulF m hδ _ (isCoef_kap hβ cm cp) (lowH m hδ (w k)))),
    val_mulF (isCoef_kap hβ cm cp) (lowH m hδ (w k))] with x a0 a1 a2
  rw [a0, a1, Pi.sub_apply, a2, val_lowH]; ring

include hgap in
/-- **`D + κ : H^{m+1,δ} → H^{m,δ}` is bijective** if `σ(A)` contains no `-a` with `a` between `-δ - c₋` and `δ - c₊`. -/
theorem endOp_bijective (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    Bijective (dOp m hδ (matJ b J) (matK b S β cm cp) (isCoef_matK hs hβ cm cp)) :=
  ⟨endOp_injective hδ hgap hS hs hβ, endOp_surjective hδ hgap hS hs hβ⟩

variable (m b) in
/-- `D + κ` as an isomorphism. -/
def endIso (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) : (Fin n → H (m + 1) hδ) ≃L[ℝ] (Fin n → H m hδ) :=
  ContinuousLinearEquiv.ofBijective (dOp m hδ (matJ b J) (matK b S β cm cp) (isCoef_matK hs hβ cm cp))
    (LinearMap.ker_eq_bot.2 (endOp_injective hδ hgap hS hs hβ))
    (LinearMap.range_eq_top.2 (endOp_surjective hδ hgap hS hs hβ))

theorem endIso_apply (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (u : Fin n → H (m + 1) hδ) :
    endIso b m hδ hgap hS hs hβ u = dOp m hδ (matJ b J) (matK b S β cm cp) (isCoef_matK hs hβ cm cp) u := rfl

/-- The gap for a positive end. -/
theorem gap_pos {Δ : ℝ} (h1 : 0 < δ) (h2 : δ < Δ) (hA : ∀ μ ∈ specSet (asymOp J S), μ ∉ Ioo (-Δ) 0) :
    ∀ a ∈ uIcc (-δ - -Δ) (δ - 0), -a ∉ specSet (asymOp J S) := fun a ha h => hA _ h (by
  obtain ⟨h3, h4⟩ := ha
  have h5 : 0 < min (-δ - -Δ) (δ - 0) := lt_min (by linarith) (by linarith)
  have h6 : max (-δ - -Δ) (δ - 0) < Δ := max_lt (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩)

/-- The gap for a negative end. -/
theorem gap_neg {Δ : ℝ} (h1 : 0 < δ) (h2 : δ < Δ) (hA : ∀ μ ∈ specSet (asymOp J S), μ ∉ Ioo 0 Δ) :
    ∀ a ∈ uIcc (-δ - 0) (δ - Δ), -a ∉ specSet (asymOp J S) := fun a ha h => hA _ h (by
  obtain ⟨h3, h4⟩ := ha
  have h5 : -Δ < min (-δ - 0) (δ - Δ) := lt_min (by linarith) (by linarith)
  have h6 : max (-δ - 0) (δ - Δ) < 0 := max_lt (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩)

end SFT.Fredholm
