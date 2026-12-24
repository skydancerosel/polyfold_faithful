import SFT.Fredholm.PatchedOperators
import SFT.Fredholm.Examples

/-!
# The linearized operator on a cylinder with two different ends

`T_p = ∂_s + J ∂_t + Z_p(s,t)`, where `Z_p(s,t) → S_±(t)` for `s → ±∞`, uniformly in `p` together with all derivatives; the weights are
`e^{δ_m|s|}`, `0 < δ_0 < δ_1 < … < Δ`.  This is the linearized Cauchy–Riemann operator, in a unitary frame, for a sphere with one positive and
one negative puncture (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11).  `A_± = -J ∂_t - S_±(t)`; we suppose that
`A_+` has no eigenvalue in `(-Δ, 0)` and `A_-` none in `(0, Δ)`.  Eigenvalue `0` is allowed: it belongs to the asymptotic constants.

* `TwoEnds`: these data; `TwoEnds.example`: an example for every pair of smooth symmetric loops `S_±`, with `Z_p` depending on `p`.
* **`TwoEnds.uniform_estimate`**: `‖h‖_m ≤ C (‖T_p h‖_m + ‖K_p h‖_m)`, `K_p : E_m → E_{m+1}` bounded, uniformly in `p`.
* **`TwoEnds.compactness`**: compactness along converging parameters.
* **`TwoEnds.isScFredholm`**: `T_p` is sc-Fredholm, and its index on the level `m` does not depend on `m`.
* **`TwoEnds.isScFredholm_constants`**: the same for the operator on `E ⊕ C`, `C` a finite-dimensional space of asymptotic constants; the
  index is larger by `dim C`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight GWMemoir.General

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V}
variable {β : ℝ → ℝ}

/-- **A family of operators `∂_s + J ∂_t + Z_p` on `ℝ × S¹` with the asymptotic loops `S_±`**, and weights `δ_m` below the gap `Δ`. -/
structure TwoEnds (J : ComplexStr V) (b : OrthonormalBasis (Fin n) ℝ V) (P : Type*) (δ : ℕ → ℝ) where
  /-- The loop at the positive end. -/
  Sp : C(S¹, V →L[ℝ] V)
  /-- The loop at the negative end. -/
  Sm : C(S¹, V →L[ℝ] V)
  symm_p : IsSymm Sp
  symm_m : IsSymm Sm
  smooth_p : IsLoopSmooth Sp
  smooth_m : IsLoopSmooth Sm
  /-- The gap. -/
  Δ : ℝ
  pos : ∀ m, 0 < δ m
  lt : ∀ m, δ m < Δ
  gap_p : ∀ μ ∈ specSet (asymOp J Sp), μ ∉ Ioo (-Δ) 0
  gap_m : ∀ μ ∈ specSet (asymOp J Sm), μ ∉ Ioo 0 Δ
  /-- The term of order zero. -/
  Z : P → Fin n → Fin n → ℝ × ℝ → ℝ
  isCoef : ∀ p, IsCoefMat (Z p)
  bdd : ∀ k, ∃ C, ∀ p i l, CkLe k C (Z p i l)
  end_p : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ r, ∀ p i l (x : ℝ × ℝ), r ≤ x.1 → ∀ a a', a + a' ≤ k →
    |pD a a' (fun y => Z p i l y + -1 * matS b Sp i l y) x| ≤ ε
  end_m : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ r, ∀ p i l (x : ℝ × ℝ), x.1 ≤ -r → ∀ a a', a + a' ≤ k →
    |pD a a' (fun y => Z p i l y + -1 * matS b Sm i l y) x| ≤ ε

/-! ### Cut-off functions for the two ends -/

/-- A function which vanishes on an open set has vanishing derivatives there. -/
theorem pD_eq_zero_of_isOpen {U : Set (ℝ × ℝ)} (ho : IsOpen U) {f : ℝ × ℝ → ℝ} (hf : ∀ y ∈ U, f y = 0) (a a' : ℕ)
    {x : ℝ × ℝ} (hx : x ∈ U) : pD a a' f x = 0 := by
  have hD : ∀ {f : ℝ × ℝ → ℝ} (v : ℝ × ℝ), (∀ y ∈ U, f y = 0) → ∀ y ∈ U, fderiv ℝ f y v = 0 := fun {f} v hf y hy => by
    have : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by filter_upwards [ho.mem_nhds hy] with z hz using hf z hz
    rw [this.fderiv_eq]; simp
  have hit : ∀ (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ), (∀ y ∈ U, f y = 0) → ∀ j : ℕ, ∀ y ∈ U,
      (fun g : ℝ × ℝ → ℝ => fun z => fderiv ℝ g z v)^[j] f y = 0 := fun v f hf j => by
    induction j with
    | zero => exact hf
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD v ih
  exact hit (1, 0) _ (hit (0, 1) _ hf a') a x hx

theorem abs_iteratedDeriv_reflect (β : ℝ → ℝ) (R : ℝ) (i : ℕ) (s : ℝ) :
    |iteratedDeriv i (fun s => β (R - s)) s| = |iteratedDeriv i β (R - s)| := by
  have := iteratedDeriv_comp_const_sub i β R
  rw [this]
  beta_reduce
  rw [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- `β(R - s)`: `0` for `s ≤ R - 1`, `1` for `s ≥ R + 1`. -/
theorem mult_cutP (hβ : IsCutoff β) (R : ℝ) (l : ℕ) : Mult l fun s => β (R - s) := by
  obtain ⟨C, hC⟩ := (mult_cut hβ l).bdd
  exact ⟨hβ.smooth.comp (contDiff_const.sub contDiff_id), C, fun i hi s => by
    rw [abs_iteratedDeriv_reflect β]; exact hC i hi _⟩

/-- `β(R + s)`: `1` for `s ≤ -R - 1`, `0` for `s ≥ -R + 1`. -/
theorem mult_cutM (hβ : IsCutoff β) (R : ℝ) (l : ℕ) : Mult l fun s => β (R + s) := by
  obtain ⟨C, hC⟩ := (mult_cut hβ l).bdd
  exact ⟨hβ.smooth.comp (contDiff_const.add contDiff_id), C, fun i hi s => by
    rw [iteratedDeriv_comp_const_add]; exact hC i hi _⟩

theorem ckLe_cut {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {k : ℕ} {M : ℝ} (h : ∀ i ≤ k, ∀ s, |iteratedDeriv i χ s| ≤ M) :
    CkLe k M fun x : ℝ × ℝ => χ x.1 := fun a a' ha x => by
  rw [pD_fun_s hχ]
  split_ifs
  · exact h a (by omega) x.1
  · rw [abs_zero]; exact (abs_nonneg _).trans (h 0 (by omega) 0)

/-- The product of a cut-off function with a function which is small on its support. -/
theorem ckLe_cut_mul {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ≤ k, ∀ s, |iteratedDeriv i χ s| ≤ M) {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A) {U : Set ℝ} (hU : IsOpen U)
    (h0 : ∀ s ∈ U, χ s = 0) {ε : ℝ} (hε : 0 ≤ ε) (h1 : ∀ x : ℝ × ℝ, x.1 ∉ U → ∀ a a', a + a' ≤ k → |pD a a' A x| ≤ ε) :
    CkLe k (2 ^ k * M * ε) fun x => χ x.1 * A x := fun a a' ha x => by
  by_cases hx : x.1 ∈ U
  · rw [pD_eq_zero_of_isOpen (hU.preimage continuous_fst) (fun y hy => by rw [h0 _ hy, zero_mul]) a a' hx, abs_zero]
    positivity
  · exact pD_mul_le k (hχ.comp contDiff_fst) hA x hM hε (fun p q hpq => ckLe_cut hχ h p q hpq x) (h1 x hx) a a' ha

/-- The three pieces of the cylinder. -/
inductive Piece
  | left
  | mid
  | right
  deriving DecidableEq

instance : Fintype Piece := ⟨{.left, .mid, .right}, fun x => by cases x <;> decide⟩

theorem sum_piece {M : Type*} [AddCommMonoid M] (f : Piece → M) : ∑ i, f i = f .left + (f .mid + f .right) := by
  change ∑ i ∈ ({.left, .mid, .right} : Finset Piece), f i = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Adding a finite-dimensional space to an sc-Fredholm operator whose index does not depend on the level. -/
theorem isScFredholm_add_finite {E F : ScBanach} {T : ScOperator E F} (hT : IsScFredholm T)
    (hi : ∀ m, (T m).IsFredholm ∧ fredholmIndex (T m) = fredholmIndex (T 0)) {C : Type} [NormedAddCommGroup C]
    [NormedSpace ℝ C] [FiniteDimensional ℝ C] (lam : ScOperator (ScBanach.const C) F) :
    IsScFredholm (T.comp (ScBanach.prodFstOp E (ScBanach.const C)) + lam.comp (ScBanach.prodSndOp E (ScBanach.const C))) ∧
      ∀ m, fredholmIndex ((T.comp (ScBanach.prodFstOp E (ScBanach.const C)) +
        lam.comp (ScBanach.prodSndOp E (ScBanach.const C))) m) = fredholmIndex (T 0) + finrank ℝ C := by
  have f1 : HasFiniteIndex (LinearMap.fst ℝ (E 0) C) ∧ linIndex (LinearMap.fst ℝ (E 0) C) = finrank ℝ C := by
    have hker : LinearMap.ker (LinearMap.fst ℝ (E 0) C) = LinearMap.range (LinearMap.inr ℝ (E 0) C) := LinearMap.ker_fst ..
    have hr : LinearMap.range (LinearMap.fst ℝ (E 0) C) = ⊤ := LinearMap.range_eq_top.2 Prod.fst_surjective
    have hs : Subsingleton (E 0 ⧸ LinearMap.range (LinearMap.fst ℝ (E 0) C)) := by
      rw [hr]; exact Submodule.Quotient.subsingleton_iff.2 rfl
    have h0 : finrank ℝ (E 0 ⧸ LinearMap.range (LinearMap.fst ℝ (E 0) C)) = 0 := finrank_zero_of_subsingleton
    have : Finite (E 0 ⧸ LinearMap.range (LinearMap.fst ℝ (E 0) C)) := Finite.of_subsingleton
    refine ⟨⟨by rw [hker]; infer_instance, Module.Finite.of_finite⟩, ?_⟩
    unfold linIndex
    rw [h0, hker, LinearMap.finrank_range_of_inj LinearMap.inr_injective, Nat.cast_zero, sub_zero]
  set A : (E 0 × C) →L[ℝ] F 0 := (T 0).comp (ContinuousLinearMap.fst ℝ (E 0) C) with hA
  have hT0 := (hi 0).1
  have hAi : HasFiniteIndex (A : (E 0 × C) →ₗ[ℝ] F 0) := f1.1.comp (IsFredholm.hasFiniteIndex hT0)
  have hAr : (A : (E 0 × C) →ₗ[ℝ] F 0).range = (T 0 : E 0 →ₗ[ℝ] F 0).range :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 Prod.fst_surjective)
  have hAF : A.IsFredholm := isFredholm_of_banach A hAi.finite_ker (by rw [hAr]; exact hT0.isClosed_range) hAi.finite_coker
  have hk : IsCompactOperator ((lam 0).comp (ContinuousLinearMap.snd ℝ (E 0) C)) := by
    have : IsCompactOperator (lam 0) := isCompactOperator_of_finiteDimensional_range _
    exact this.comp_clm _
  have h1 : (A + (lam 0).comp (ContinuousLinearMap.snd ℝ (E 0) C)).IsFredholm := isFredholm_add_isCompactOperator hAF hk
  have h2 : fredholmIndex (A + (lam 0).comp (ContinuousLinearMap.snd ℝ (E 0) C)) = fredholmIndex (T 0) + finrank ℝ C := by
    rw [fredholmIndex_add_isCompactOperator hAF hk, add_comm]
    exact (linIndex_comp f1.1 (IsFredholm.hasFiniteIndex hT0)).trans (by rw [f1.2]; rfl)
  have hreg := (isScFredholm_iff.1 hT).2
  obtain ⟨h3, h4⟩ := isScFredholm_of_isRegularizing_index (T := T.comp (ScBanach.prodFstOp E (ScBanach.const C)) +
    lam.comp (ScBanach.prodSndOp E (ScBanach.const C))) h1 fun m x hx => by
      obtain ⟨y, hy⟩ := hx
      have e : T 0 x.1 = F.toBase m (y - lam m x.2) := by
        rw [map_sub, hy, ScOperator.toBase_comm]
        change _ = T 0 x.1 + lam 0 x.2 - lam 0 ((ScBanach.constScale C).toBase m x.2)
        rw [ScBanach.constScale_toBase, add_sub_cancel_right]
      obtain ⟨z, hz⟩ := hreg m x.1 ⟨_, e.symm⟩
      refine ⟨(z, x.2), ?_⟩
      rw [ScBanach.prod_toBase]
      exact Prod.ext hz (ScBanach.constScale_toBase C m x.2)
  exact ⟨h3, fun m => ((h4 m).2).trans h2⟩

namespace TwoEnds

variable {P : Type*} {δ : ℕ → ℝ} (D : TwoEnds J b P δ)

/-- The models: `D_{S_-} + κ_-` for the left end, `D_{S_+} + κ_+` for the middle piece and the right end. -/
def models : EndModels V J Piece δ where
  S i := Piece.rec D.Sm D.Sp D.Sp i
  symm i := by cases i <;> [exact D.symm_m; exact D.symm_p; exact D.symm_p]
  smooth i := by cases i <;> [exact D.smooth_m; exact D.smooth_p; exact D.smooth_p]
  cm i := Piece.rec 0 (-D.Δ) (-D.Δ) i
  cp i := Piece.rec D.Δ 0 0 i
  gap i m := by
    cases i
    · exact gap_neg (D.pos m) (D.lt m) D.gap_m
    · exact gap_pos (D.pos m) (D.lt m) D.gap_p
    · exact gap_pos (D.pos m) (D.lt m) D.gap_p

/-- The patching data. -/
theorem exists_patch (hβ : IsCutoff β) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : Nonempty (EndPatch D.models b β D.Z k ε) := by
  obtain ⟨M, hM⟩ := (mult_cut hβ k).bdd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by omega) 0)
  set ε' := ε / (2 ^ k * M + 1) with hε'
  have e0 : 0 < ε' := by positivity
  have e1 : 2 ^ k * M * ε' ≤ ε := by
    rw [hε', ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨r₁, h1⟩ := D.end_p k ε' e0
  obtain ⟨r₂, h2⟩ := D.end_m k ε' e0
  set R := max 1 (max r₁ r₂) + 1 with hR
  have R1 : 2 ≤ R := by linarith [le_max_left 1 (max r₁ r₂)]
  have R2 : r₁ ≤ R - 1 := by linarith [(le_max_left r₁ r₂).trans (le_max_right 1 (max r₁ r₂))]
  have R3 : r₂ ≤ R - 1 := by linarith [(le_max_right r₁ r₂).trans (le_max_right 1 (max r₁ r₂))]
  have cS := fun i l => isCoef_matS (b := b) D.smooth_p i l
  have cS' := fun i l => isCoef_matS (b := b) D.smooth_m i l
  have dP := fun p i l => (D.isCoef p i l).add ((IsCoef.const (-1)).mul (cS i l))
  have dM := fun p i l => (D.isCoef p i l).add ((IsCoef.const (-1)).mul (cS' i l))
  have z1 : ∀ {R s : ℝ}, s ≤ R - 1 → β (R - s) = 0 := fun h => hβ.zero_of_ge (by linarith)
  have z2 : ∀ {R s : ℝ}, R + 1 ≤ s → β (R - s) = 1 := fun h => hβ.one_of_le _ (by linarith)
  have z3 : ∀ {R s : ℝ}, 1 - R ≤ s → β (R + s) = 0 := fun h => hβ.zero_of_ge (by linarith)
  have z4 : ∀ {R s : ℝ}, s ≤ -R - 1 → β (R + s) = 1 := fun h => hβ.one_of_le _ (by linarith)
  have mφ := fun l => mult_cutP hβ (R + 4) l
  have mφ' := fun l => mult_cutM hβ (R + 4) l
  have mmid : ∀ l, Mult l fun s => 1 - β (R + 4 + s) - β (R + 4 - s) := fun l => by
    refine ⟨(contDiff_const.sub (mφ' 0).smooth).sub (mφ 0).smooth, ?_⟩
    obtain ⟨C, hC⟩ := (mφ l).bdd
    obtain ⟨C', hC'⟩ := (mφ' l).bdd
    refine ⟨1 + C' + C, fun i hi s => ?_⟩
    have c0 : ContDiff ℝ i fun _ : ℝ => (1 : ℝ) := contDiff_const
    have c1 : ContDiff ℝ i fun s => β (R + 4 + s) := (mφ' 0).smooth.of_le (by exact_mod_cast le_top)
    have c2 : ContDiff ℝ i fun s => β (R + 4 - s) := (mφ 0).smooth.of_le (by exact_mod_cast le_top)
    have e : iteratedDeriv i (fun s => 1 - β (R + 4 + s) - β (R + 4 - s)) s =
        iteratedDeriv i (fun _ => (1 : ℝ)) s - iteratedDeriv i (fun s => β (R + 4 + s)) s -
          iteratedDeriv i (fun s => β (R + 4 - s)) s := by
      rw [← iteratedDeriv_fun_sub (c0.contDiffAt) (c1.contDiffAt),
        ← iteratedDeriv_fun_sub ((c0.sub c1).contDiffAt) (c2.contDiffAt)]
    have e3 : |iteratedDeriv i (fun _ => (1 : ℝ)) s| ≤ 1 := by
      rw [iteratedDeriv_const]; split_ifs <;> simp
    rw [e]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add e3 (hC' i hi s))) (hC i hi s))
  -- derivatives of functions which are locally constant
  have dz : ∀ {χ : ℝ → ℝ} {c s : ℝ} {U : Set ℝ}, IsOpen U → s ∈ U → (∀ t ∈ U, χ t = c) → deriv χ s = 0 :=
    fun {χ c s U} hU hs h => by
      have : χ =ᶠ[𝓝 s] fun _ => c := by filter_upwards [hU.mem_nhds hs] with t ht using h t ht
      rw [this.deriv_eq]; simp
  have dz' : ∀ {χ : ℝ → ℝ} {c c' L s : ℝ}, (∀ t, L < t → χ t = c) → (∀ t, t < -L → χ t = c') → L < |s| → deriv χ s = 0 :=
    fun {χ c c' L s} h h' hs => by
      rcases lt_abs.1 hs with h3 | h3
      · exact dz isOpen_Ioi h3 h
      · exact dz isOpen_Iio (show s < -L by linarith) h'
  refine ⟨{
    N := fun i p j l x => Piece.rec (β (R + x.1) * (D.Z p j l x + -1 * matS b D.Sm j l x)) 0
      (β (R - x.1) * (D.Z p j l x + -1 * matS b D.Sp j l x)) i
    isCoef_N := fun i p j l => ?_
    small := fun i p j l => ?_
    φ := fun i s => Piece.rec (β (R + 4 + s)) (1 - β (R + 4 + s) - β (R + 4 - s)) (β (R + 4 - s)) i
    ψ := fun i s => Piece.rec (β (R + 2 + s)) (theta β (R + 5) s) (β (R + 2 - s)) i
    mult_φ := fun i l => ?_
    mult_ψ := fun i l => ?_
    sum_φ := fun s => ?_
    ψ_φ := fun i s => ?_
    L := R + 7
    eq_φ := fun i p j l x hx => ?_
    eq_ψ := fun i p j l x hx => ?_
    dφ := fun i s hs => ?_
    dψ := fun i s hs => ?_ }⟩
  · cases i
    · exact (isCoef_of_s (mult_cutM hβ R)).mul (dM p j l)
    · exact IsCoef.const 0
    · exact (isCoef_of_s (mult_cutP hβ R)).mul (dP p j l)
  · cases i
    · refine CkLe.mono (ckLe_cut_mul (mult_cutM hβ R 0).smooth hM0 (fun i hi s => ?_) (dM p j l).smPer.1
        (isOpen_Ioi (a := 1 - R)) (fun s hs => z3 (le_of_lt hs)) e0.le fun x hx => h2 p j l x ?_) e1
      · rw [iteratedDeriv_comp_const_add]; exact hM i hi _
      · have := not_lt.1 (show ¬(1 - R < x.1) from hx); linarith
    · intro a a' _ x
      have := pD_eq_zero_of_isOpen isOpen_univ (f := fun _ => 0) (fun _ _ => rfl) a a' (mem_univ x)
      exact (by rw [this, abs_zero]; exact hε.le : |pD a a' (fun _ => (0 : ℝ)) x| ≤ ε)
    · refine CkLe.mono (ckLe_cut_mul (mult_cutP hβ R 0).smooth hM0 (fun i hi s => ?_) (dP p j l).smPer.1
        (isOpen_Iio (a := R - 1)) (fun s hs => z1 (le_of_lt hs)) e0.le fun x hx => h1 p j l x ?_) e1
      · rw [abs_iteratedDeriv_reflect β]; exact hM i hi _
      · have := not_lt.1 (show ¬(x.1 < R - 1) from hx); linarith
  · cases i <;> [exact mφ' l; exact mmid l; exact mφ l]
  · cases i <;> [exact mult_cutM hβ (R + 2) l; exact mult_theta hβ (R + 5) l; exact mult_cutP hβ (R + 2) l]
  · rw [sum_piece]; ring
  · cases i
    · change β (R + 2 + s) * β (R + 4 + s) = β (R + 4 + s)
      rcases le_or_gt (1 - (R + 4)) s with h | h
      · rw [z3 h, mul_zero]
      · rw [z4 (by linarith), one_mul]
    · change theta β (R + 5) s * (1 - β (R + 4 + s) - β (R + 4 - s)) = 1 - β (R + 4 + s) - β (R + 4 - s)
      rcases le_or_gt |s| (R + 5) with h | h
      · rw [theta_eq_one hβ _ h, one_mul]
      · have : 1 - β (R + 4 + s) - β (R + 4 - s) = 0 := by
          rcases lt_abs.1 h with h3 | h3
          · rw [z3 (by linarith), z2 (by linarith)]; ring
          · rw [z4 (by linarith), z1 (by linarith)]; ring
        rw [this, mul_zero]
    · change β (R + 2 - s) * β (R + 4 - s) = β (R + 4 - s)
      rcases le_or_gt s (R + 4 - 1) with h | h
      · rw [z1 h, mul_zero]
      · rw [z2 (by linarith), one_mul]
  · cases i
    · change β (R + 4 + x.1) * (matK b D.Sm β 0 D.Δ j l x + β (R + x.1) * (D.Z p j l x + -1 * matS b D.Sm j l x) -
        D.Z p j l x) = 0
      rcases lt_abs.1 hx with h | h
      · rw [z3 (by linarith), zero_mul]
      · rw [matK_left hβ _ _ _ (by linarith), z4 (R := R) (by linarith)]; ring
    · change (1 - β (R + 4 + x.1) - β (R + 4 - x.1)) * _ = 0
      rcases lt_abs.1 hx with h | h
      · rw [z3 (by linarith), z2 (by linarith)]; ring
      · rw [z4 (by linarith), z1 (by linarith)]; ring
    · change β (R + 4 - x.1) * (matK b D.Sp β (-D.Δ) 0 j l x + β (R - x.1) * (D.Z p j l x + -1 * matS b D.Sp j l x) -
        D.Z p j l x) = 0
      rcases lt_abs.1 hx with h | h
      · rw [matK_right hβ _ _ _ (by linarith), z2 (R := R) (by linarith)]; ring
      · rw [z1 (by linarith), zero_mul]
  · cases i
    · change β (R + 2 + x.1) * (matK b D.Sm β 0 D.Δ j l x + β (R + x.1) * (D.Z p j l x + -1 * matS b D.Sm j l x) -
        D.Z p j l x) = 0
      rcases lt_abs.1 hx with h | h
      · rw [z3 (by linarith), zero_mul]
      · rw [matK_left hβ _ _ _ (by linarith), z4 (R := R) (by linarith)]; ring
    · change theta β (R + 5) x.1 * _ = 0
      rw [theta_eq_zero hβ _ (by linarith), zero_mul]
    · change β (R + 2 - x.1) * (matK b D.Sp β (-D.Δ) 0 j l x + β (R - x.1) * (D.Z p j l x + -1 * matS b D.Sp j l x) -
        D.Z p j l x) = 0
      rcases lt_abs.1 hx with h | h
      · rw [matK_right hβ _ _ _ (by linarith), z2 (R := R) (by linarith)]; ring
      · rw [z1 (by linarith), zero_mul]
  · cases i
    · exact dz' (χ := fun s => β (R + 4 + s)) (fun t ht => z3 (by linarith)) (fun t ht => z4 (by linarith)) hs
    · exact dz' (χ := fun s => 1 - β (R + 4 + s) - β (R + 4 - s)) (c := 1 - 0 - 1) (c' := 1 - 1 - 0)
        (fun t ht => by rw [z3 (by linarith), z2 (by linarith)])
        (fun t ht => by rw [z4 (by linarith), z1 (by linarith)]) hs
    · exact dz' (χ := fun s => β (R + 4 - s)) (fun t ht => z2 (by linarith)) (fun t ht => z1 (by linarith)) hs
  · cases i
    · exact dz' (χ := fun s => β (R + 2 + s)) (fun t ht => z3 (by linarith)) (fun t ht => z4 (by linarith)) hs
    · exact dz' (χ := theta β (R + 5)) (fun t ht => theta_eq_zero hβ _ (by linarith [le_abs_self t]))
        (fun t ht => theta_eq_zero hβ _ (by linarith [neg_le_abs t])) hs
    · exact dz' (χ := fun s => β (R + 2 - s)) (fun t ht => z2 (by linarith)) (fun t ht => z1 (by linarith)) hs

/-! ### The theorems -/

variable [TopologicalSpace P] (ℓ : ℕ) (hmono : StrictMono δ)

/-- **The operators `T_p` on the scales** `H^{ℓ+m+1,δ_m} → H^{ℓ+m,δ_m}`. -/
def op (p : P) : ScOperator (scUpN n ℓ δ (D.pos 0).le hmono) (scDnN n ℓ δ (D.pos 0).le hmono) :=
  cylOp ℓ δ (D.pos 0).le hmono (matJ b J) (D.Z p) (D.isCoef p)

/-- The parametrices, uniform in `p`. -/
theorem parametrix (p₀ : P) (m : ℕ) : Nonempty (LeftParametrixAt (D.op ℓ hmono) p₀ m) ∧
    Nonempty (RightParametrixAt (D.op ℓ hmono) p₀ m) := by
  obtain ⟨ε, hε, h⟩ := D.models.exists_neckModels (P := P) ℓ (D.pos 0).le hmono b isCutoff_stdCutoff m
  obtain ⟨E⟩ := D.exists_patch isCutoff_stdCutoff (ℓ + m + 1) hε
  obtain ⟨N⟩ := h D.Z D.isCoef (D.bdd _) E p₀
  exact ⟨N.left, N.right⟩

/-- **The uniform estimate** on every level. -/
theorem uniform_estimate (p₀ : P) (m : ℕ) : ∃ (K : P → scUpN n ℓ δ (D.pos 0).le hmono m →L[ℝ]
      scUpN n ℓ δ (D.pos 0).le hmono (m + 1)) (C : ℝ), 0 < C ∧ BddNear K p₀ ∧ ∀ᶠ p in 𝓝 p₀, ∀ h,
        ‖h‖ ≤ C * (‖D.op ℓ hmono p m h‖ + ‖(scUpN n ℓ δ (D.pos 0).le hmono).incl m (K p h)‖) := by
  obtain ⟨⟨L⟩, -⟩ := D.parametrix ℓ hmono p₀ m
  obtain ⟨C, hC, h⟩ := L.exists_estimate
  exact ⟨L.K, C, hC, ⟨L.C, L.bound.mono fun _ h => h.2.2⟩, h⟩

/-- **Compactness along converging parameters.** -/
theorem compactness {p₀ : P} (m : ℕ) {p : ℕ → P} (hp : Tendsto p atTop (𝓝 p₀))
    {h : ℕ → scUpN n ℓ δ (D.pos 0).le hmono m} {B : ℝ} (hh : ∀ j, ‖h j‖ ≤ B)
    {y : ℕ → scDnN n ℓ δ (D.pos 0).le hmono m} (hy : Tendsto y atTop (𝓝 0))
    {z : ℕ → scDnN n ℓ δ (D.pos 0).le hmono (m + 1)} (hz : ∀ j, ‖z j‖ ≤ B)
    (hT : ∀ j, D.op ℓ hmono (p j) m (h j) = y j + (scDnN n ℓ δ (D.pos 0).le hmono).incl m (z j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h₀, Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  obtain ⟨⟨L⟩, -⟩ := D.parametrix ℓ hmono p₀ m
  exact L.exists_subseq hp hh hy hz hT

/-- **`T_p` is sc-Fredholm, and the index does not depend on the level.** -/
theorem isScFredholm (p : P) : IsScFredholm (D.op ℓ hmono p) ∧
    ∀ m, (D.op ℓ hmono p m).IsFredholm ∧ fredholmIndex (D.op ℓ hmono p m) = fredholmIndex (D.op ℓ hmono p 0) :=
  isScFredholm_of_parametrixAt (fun m => (D.parametrix ℓ hmono p m).1.some) (D.parametrix ℓ hmono p 0).2.some

/-- **With asymptotic constants**: let `C` be a finite-dimensional space (the asymptotic constants at the two ends) and `λ : C → F` an
sc-operator (`λ c = T_p(χ c)`, `χ` a cut-off function).  Then `(h, c) ↦ T_p h + λ c` is sc-Fredholm on `E ⊕ C`; on every level the index is
`ind T_p + dim C`. -/
theorem isScFredholm_constants (p : P) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (lam : ScOperator (ScBanach.const C) (scDnN n ℓ δ (D.pos 0).le hmono)) :
    IsScFredholm ((D.op ℓ hmono p).comp (ScBanach.prodFstOp (scUpN n ℓ δ (D.pos 0).le hmono) (ScBanach.const C)) +
        lam.comp (ScBanach.prodSndOp (scUpN n ℓ δ (D.pos 0).le hmono) (ScBanach.const C))) ∧
      ∀ m, fredholmIndex (((D.op ℓ hmono p).comp (ScBanach.prodFstOp (scUpN n ℓ δ (D.pos 0).le hmono) (ScBanach.const C)) +
        lam.comp (ScBanach.prodSndOp (scUpN n ℓ δ (D.pos 0).le hmono) (ScBanach.const C))) m) = fredholmIndex (D.op ℓ hmono p 0) + finrank ℝ C :=
  isScFredholm_add_finite (D.isScFredholm ℓ hmono p).1 (D.isScFredholm ℓ hmono p).2 lam

end TwoEnds

/-! ### Examples -/

/-- **Such families exist** for every pair of smooth symmetric loops `S_±`: with `0 < δ_0 < δ_1 < … < Δ`, `Δ` given by `exists_admissible`, and
`Z_p = β(-s) S_+ + β(s) S_- + p θ(s)`, `p ∈ [0, 1]`, `θ` a function with compact support. -/
theorem TwoEnds.example (J : ComplexStr V) (b : OrthonormalBasis (Fin n) ℝ V) {Sp Sm : C(S¹, V →L[ℝ] V)} (hp : IsSymm Sp)
    (hm : IsSymm Sm) (hp' : IsLoopSmooth Sp) (hm' : IsLoopSmooth Sm) : ∃ δ : ℕ → ℝ, StrictMono δ ∧
      ∃ D : TwoEnds J b (Icc (0 : ℝ) 1) δ, D.Sp = Sp ∧ D.Sm = Sm ∧ ∀ p i, D.Z p i i 0 = D.Z 0 i i 0 + p := by
  obtain ⟨d₁, h1, k1⟩ := exists_admissible J hp
  obtain ⟨d₂, h2, k2⟩ := exists_admissible J hm
  set d := min d₁ d₂
  have hd : 0 < d := lt_min h1 h2
  have hβ := isCutoff_stdCutoff
  set β := stdCutoff
  have cA : IsCoefMat fun i l x => β (0 - x.1) * matS b Sp i l x + β (0 + x.1) * matS b Sm i l x := fun i l =>
    ((isCoef_of_s (mult_cutP hβ 0)).mul (isCoef_matS hp' i l)).add
      ((isCoef_of_s (mult_cutM hβ 0)).mul (isCoef_matS hm' i l))
  have cB : IsCoefMat fun (i l : Fin n) (x : ℝ × ℝ) => (if i = l then 1 else 0) * theta β 1 x.1 := fun i l =>
    (IsCoef.const _).mul (isCoef_of_s (mult_theta hβ 1))
  have hlt : ∀ m : ℕ, d * (1 - 1 / ((m : ℝ) + 2)) < d := fun m => by
    have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    nlinarith
  refine ⟨fun m => d * (1 - 1 / ((m : ℝ) + 2)), strictMono_nat_of_lt_succ fun m => ?_, {
    Sp := Sp
    Sm := Sm
    symm_p := hp
    symm_m := hm
    smooth_p := hp'
    smooth_m := hm'
    Δ := d
    pos := fun m => mul_pos hd (by
      rw [sub_pos, div_lt_one (by positivity)]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
    lt := hlt
    gap_p := fun μ hμ h => by
      have := k1 μ hμ (by rw [abs_of_neg h.2]; linarith [h.1, min_le_left d₁ d₂])
      exact h.2.ne this
    gap_m := fun μ hμ h => by
      have := k2 μ hμ (by rw [abs_of_pos h.1]; linarith [h.2, min_le_right d₁ d₂])
      exact h.1.ne' this
    Z := fun p i l x => (β (0 - x.1) * matS b Sp i l x + β (0 + x.1) * matS b Sm i l x) +
      (p : ℝ) * ((if i = l then 1 else 0) * theta β 1 x.1)
    isCoef := fun p i l => (cA i l).add ((IsCoef.const _).mul (cB i l))
    bdd := fun k => ?_
    end_p := fun k ε hε => ⟨4, fun p i l x hx a a' _ => ?_⟩
    end_m := fun k ε hε => ⟨4, fun p i l x hx a a' _ => ?_⟩ }, rfl, rfl, fun p i => ?_⟩
  · have h3 : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 2) < 1 / ((m : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
    exact mul_lt_mul_of_pos_left (by linarith) hd
  · obtain ⟨C, hC, h3⟩ := IsCoefMat.exists_ckLe cA k
    obtain ⟨C', hC', h4⟩ := IsCoefMat.exists_ckLe cB k
    refine ⟨C + 2 ^ k * 1 * C', fun p i l => (h3 i l).add' (cA i l).smPer.1 ((IsCoef.const _).mul (cB i l)).smPer.1 ?_⟩
    exact ((ckLe_const k (p : ℝ)).mono (by rw [abs_of_nonneg p.2.1]; exact p.2.2)).mul (IsCoef.const _).smPer.1
      (cB i l).smPer.1 (h4 i l)
  · rw [pD_eq_zero_of_isOpen (U := {y : ℝ × ℝ | 3 < y.1}) (isOpen_lt continuous_const continuous_fst) (fun y hy => ?_) a a'
      (show 3 < x.1 by linarith), abs_zero]
    · exact hε.le
    · have hy' : 3 < y.1 := hy
      rw [hβ.one_of_le _ (by linarith), hβ.zero_of_ge (s := 0 + y.1) (by linarith),
        theta_eq_zero hβ 1 (by linarith [le_abs_self y.1])]
      ring
  · rw [pD_eq_zero_of_isOpen (U := {y : ℝ × ℝ | y.1 < -3}) (isOpen_lt continuous_fst continuous_const) (fun y hy => ?_) a a'
      (show x.1 < -3 by linarith), abs_zero]
    · exact hε.le
    · have hy' : y.1 < -3 := hy
      rw [hβ.zero_of_ge (s := 0 - y.1) (by linarith), hβ.one_of_le (0 + y.1) (by linarith),
        theta_eq_zero hβ 1 (by linarith [neg_le_abs y.1])]
      ring
  · simp [theta_eq_one hβ 1 (s := 0) (by simp)]

end SFT.Fredholm
