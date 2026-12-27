import SFT.Orientation.ConstModel
import SFT.Orientation.SignExamples

/-!
# Transport of orientations through a long neck with asymptotic constants

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §4.3–4.5, and *Polyfold and Fredholm Theory*, §6.4–6.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3.

`D_Z = ∂_s + J ∂_t + Z(s, t)` on `ℝ × S¹` with the weight `e^{δ|s|}`, `Z₁ = S(t)` for `s ≥ 1`, `Z₂ = S(t)` for `s ≤ -1`, and `A = -J ∂_t - S(t)` has no point of the spectrum in `[-δ, δ]` except `0`; the kernel of `A` is arbitrary.
The operator `T(ξ, w) = (D_{Z₁} ξ₁, D_{Z₂} ξ₂) + C w` is defined on pairs of decaying maps `ξ` and on a finite dimensional space of constants `w`: the matching constant at the neck and the constants at the other ends.
In the filled version for the neck of length `2R` the term `κ_R = B_R⁻¹ N B_R` is added; `N` is the operator `nN` with the mean value over loops in the middle.

* `sigE`: the shift `Σ_R` of the model with its constants; `modL_sigE`: `T₀ Σ_R = B_R T₀`; `nN_sigE`: `N ∘ ext ∘ Σ_R = N B_R` for `R ≥ 4`.
* `exists_locPert`: the conditions of `LocPert` with a bound which does not depend on `R`.
* `tendsto_mixed`: the difference of the operator and the model, seen from the middle of the neck, tends to zero as `e^{-δR}`.
* **`const_transport`**: for every stabilization of `T` and all large `R`: `T + κ_R` is stabilized by the same data, and the transport of orientations through the stabilized operators is the transport along compact perturbations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm
open Polyfold.ZhouLine (IsTest1)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

universe v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}
variable {k m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hs : IsLoopSmooth S)

/-- `β` for the calculations. -/
local notation "β₀" => stdCutoff

/-! ## 1. The shift with the constants -/

/-- `β(s - c) - β(s)`. -/
theorem test_shift (c : ℝ) : IsTest1 fun s => β₀ (s - c) - β₀ s := by
  refine isTest1_of (L := 1 + |c|) ((isCutoff_stdCutoff.smooth.comp (contDiff_id.sub contDiff_const)).sub isCutoff_stdCutoff.smooth) fun s h => ?_
  have h1 := le_abs_self c
  have h2 := neg_abs_le c
  rcases lt_abs.1 h with h | h
  · rw [isCutoff_stdCutoff.zero_of_ge (by linarith), isCutoff_stdCutoff.zero_of_ge (by linarith [abs_nonneg c]), sub_self]
  · rw [isCutoff_stdCutoff.one_of_le _ (by linarith), isCutoff_stdCutoff.one_of_le _ (by linarith [abs_nonneg c]), sub_self]

variable [FiniteDimensional ℝ (kerLoops J S)]

variable (b J m hδ) in
/-- `(a, b) ↦ ((β(s + R) - β) a, (β(s - R) - β) b)`. -/
def sT (hs : IsLoopSmooth S) (R : ℝ) : kerLoops J S × kerLoops J S →L[ℝ] P n m hδ := (cutC b J m hδ hs (test_shift (-R))).prodMap (cutC b J m hδ hs (test_shift R))

theorem sT_apply (R : ℝ) (y : kerLoops J S × kerLoops J S) : sT b J m hδ hs R y = (cutL b J m hδ hs (test_shift (-R)) y.1, cutL b J m hδ hs (test_shift R) y.2) := rfl

variable (b J m hδ) in
/-- **The shift `Σ_R`**: `(ξ, a, b) ↦ (B_R ξ + ((β(s + R) - β) a, (β(s - R) - β) b), a, b)`. It is the shift `B_R` of `u₁ = ξ₁ + β a + b`, `u₂ = ξ₂ + β b`. -/
def sigE (hs : IsLoopSmooth S) (R : ℝ) : CSp hδ n J S m ≃L[ℝ] CSp hδ n J S m :=
  ((B n m hδ R).prodCongr (ContinuousLinearEquiv.refl ℝ (kerLoops J S × kerLoops J S))).trans (shear (sT b J m hδ hs R)).symm

theorem sigE_apply (R : ℝ) (x : CSp hδ n J S m) : sigE b J m hδ hs R x = (B n m hδ R x.1 + sT b J m hδ hs R x.2, x.2) := rfl
theorem sigE_symm_apply (R : ℝ) (x : CSp hδ n J S m) : (sigE b J m hδ hs R).symm x = ((B n m hδ R).symm (x.1 - sT b J m hδ hs R x.2), x.2) := rfl

/-- `A` does not depend on `s`. -/
theorem shZ_matS (a : ℝ) : shZ a (matS b S) = matS b S := rfl

theorem shift_dOpC (hS : IsSymm S) (c : ℝ) (ξ : Fin n → H (k + 1) hδ) (a : kerLoops J S) :
    dOpC b J k hδ hS hs isCutoff_stdCutoff (shN n (k + 1) hδ c ξ + cutL b J (k + 1) hδ hs (test_shift c) a, a) = shN n k hδ c (dOpC b J k hδ hS hs isCutoff_stdCutoff (ξ, a)) := by
  have D : ∀ s, HasDerivAt (fun s => β₀ (s - c)) (deriv β₀ (s - c)) s := fun s => by
    exact ((hasDerivAt_cut (s - c)).comp s ((hasDerivAt_id s).sub_const c)).congr_deriv (mul_one _)
  have T' : IsTest1 fun s => deriv β₀ (s - c) - deriv β₀ s := by
    have := (test_shift c).deriv
    rwa [show deriv (fun s => β₀ (s - c) - β₀ s) = fun s => deriv β₀ (s - c) - deriv β₀ s from funext fun s => ((D s).sub (hasDerivAt_cut s)).deriv] at this
  have T'' : IsTest1 fun s => deriv β₀ (s - c) := by
    refine isTest1_of (L := 2 + |c|) (((contDiff_infty_iff_deriv.1 isCutoff_stdCutoff.smooth).2).comp (contDiff_id.sub contDiff_const)) fun s h => deriv_cut_eq_zero isCutoff_stdCutoff ?_
    have h1 := le_abs_self c
    have h2 := neg_abs_le c
    rcases lt_abs.1 h with h | h
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  rw [dOpC_apply, dOpC_apply, map_add, map_add, shN_dOp, dOp_cutL hs (test_shift c) T' hS (fun s => (D s).sub (hasDerivAt_cut s)), ← cutL_deriv_cut hs, shN_cutL hs _ T'' c (fun _ => rfl), add_assoc, cutL_add hs T' _ T'' (fun s => sub_add_cancel _ _)]
  rfl

/-- **`T₀ Σ_R = B_R T₀`.** -/
theorem modL_sigE (hS : IsSymm S) (R : ℝ) (x : CSp hδ n J S (k + 1)) : modL b k hδ hS hs (sigE b J (k + 1) hδ hs R x) = B n k hδ R (modL b k hδ hS hs x) :=
  Prod.ext (shift_dOpC hs hS (-R) x.1.1 x.2.1) (shift_dOpC hs hS R x.1.2 x.2.2)

/-! ## 2. The operator `N` in the neck -/

variable {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) {lam : (Fin n → H m hδ) →L[ℝ] kerLoops J S} {μ : (ℝ → ℝ) → ℝ}

theorem psi_mul {q : ℝ → ℝ} (hq : ∀ s, 1 < |s| → q s = 0) (s : ℝ) : q s * psi s = q s := by
  rcases le_or_gt |s| 1 with h | h
  · rw [psi_one h, mul_one]
  · rw [hq s h, zero_mul]

/-- `N` vanishes on `(χ a, χ a)` if `χ = 1` for `|s| ≤ 1`. -/
theorem nN_const {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) {χ : ℝ → ℝ} (hχ : IsTest1 χ) (h1 : ∀ s, |s| ≤ 1 → χ s = 1) (a : kerLoops J S) :
    nN h b hs lam (cutL b J (k + 1) hδ hs hχ a, cutL b J (k + 1) hδ hs hχ a) = 0 := by
  have e : avP lam (cutL b J (k + 1) hδ hs hχ a, cutL b J (k + 1) hδ hs hχ a) = a := by
    rw [avP, map_add, hl.cut, hl.one hχ h1]; module
  have z : ∀ {q : ℝ → ℝ} (hq : ∀ l, Mult l q), (∀ s, 1 < |s| → q s = 0) → cutN n k hδ q hq (lowN n k hδ (cutL b J (k + 1) hδ hs hχ a - cutL b J (k + 1) hδ hs test_Psi a)) = 0 := fun {q} hq h0 => by
    rw [map_sub, map_sub, lowN_cutL, lowN_cutL]
    refine sub_eq_zero.2 (ext_ev fun i => ?_)
    filter_upwards [ev_cutN hq (cutL b J k hδ hs hχ a) i, ev_cutN hq (cutL b J k hδ hs test_Psi a) i, ev_cutL (b := b) (m := k) (hδ := hδ) hs hχ a i, ev_cutL (b := b) (m := k) (hδ := hδ) hs test_Psi a i] with x a1 a2 a3 a4
    rw [a1, a2, a3, a4]
    rcases le_or_gt |x.1| 1 with h | h
    · rw [h1 _ h, Psi_one (by linarith)]
    · rw [h0 _ h, zero_mul, zero_mul]
  change rotL h (redL b hs lam _) = 0
  rw [redL_apply, e, rotL_apply]
  exact Prod.ext ((congrArg₂ (· + ·) (z _ fun _ => h.deriv_ρ) (z _ fun _ => h.deriv_θ)).trans (add_zero _)) ((congrArg₂ (· - ·) (z _ fun _ => h.deriv_ρ) (z _ fun _ => h.deriv_θ)).trans (sub_zero _))

theorem nN_psi {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (y : P n (k + 1) hδ) : nN h b hs lam (psi₂ n (k + 1) hδ y) = nN h b hs lam y := by
  have e : avP lam (psi₂ n (k + 1) hδ y) = avP lam y := by
    change (1 / 2 : ℝ) • lam (cutN n (k + 1) hδ psi mult_psi y.1 + cutN n (k + 1) hδ psi mult_psi y.2) = _
    rw [map_add, hl.loc mult_psi fun s => psi_one, hl.loc mult_psi fun s => psi_one, ← map_add]; rfl
  have z : ∀ {q : ℝ → ℝ} (hq : ∀ l, Mult l q), (∀ s, 1 < |s| → q s = 0) → ∀ (v : Fin n → H (k + 1) hδ) a, cutN n k hδ q hq (lowN n k hδ (cutN n (k + 1) hδ psi mult_psi v - cutL b J (k + 1) hδ hs test_Psi a)) = cutN n k hδ q hq (lowN n k hδ (v - cutL b J (k + 1) hδ hs test_Psi a)) := fun hq h0 v a => by
    rw [map_sub, map_sub, map_sub, map_sub]
    exact congrArg (· - _) (cutN_cutN hq mult_psi hq (psi_mul h0) (lowN n k hδ v))
  change rotL h (redL b hs lam _) = rotL h (redL b hs lam _)
  rw [redL_apply, redL_apply, e, rotL_apply, rotL_apply]
  exact Prod.ext (congrArg₂ (· + ·) (z _ (fun _ => h.deriv_ρ) _ _) (z _ (fun _ => h.deriv_θ) _ _)) (congrArg₂ (· - ·) (z _ (fun _ => h.deriv_ρ) _ _) (z _ (fun _ => h.deriv_θ) _ _))

theorem psi_nN (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (y : P n (k + 1) hδ) : psi₂ n k hδ (nN h b hs lam y) = nN h b hs lam y := by
  have z : ∀ {q : ℝ → ℝ} (hq : ∀ l, Mult l q), (∀ s, 1 < |s| → q s = 0) → ∀ v, cutN n k hδ psi mult_psi (cutN n k hδ q hq v) = cutN n k hδ q hq v := fun hq h0 v => cutN_cutN mult_psi hq hq (fun s => by rw [mul_comm]; exact psi_mul h0 s) v
  change psi₂ n k hδ (rotL h (redL b hs lam y)) = rotL h (redL b hs lam y)
  rw [rotL_apply]
  exact Prod.ext ((map_add _ _ _).trans (congrArg₂ (· + ·) (z _ (fun _ => h.deriv_ρ) _) (z _ (fun _ => h.deriv_θ) _))) ((map_sub _ _ _).trans (congrArg₂ (· - ·) (z _ (fun _ => h.deriv_ρ) _) (z _ (fun _ => h.deriv_θ) _)))

/-- **`N ∘ ext ∘ Σ_R = N ∘ B_R`** for `R ≥ 4`: in the middle of the neck the constants of the model are the common constant `b`. -/
theorem nN_sigE {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) {R : ℝ} (hR : 4 ≤ R) (x : CSp hδ n J S (k + 1)) :
    nN h b hs lam (extL b hs (sigE b J (k + 1) hδ hs R x)) = nN h b hs lam (B n (k + 1) hδ R x.1) := by
  have T := isTest1_mul test_Psi isCutoff_stdCutoff.smooth
  have e : psi₂ n (k + 1) hδ (extL b hs (sigE b J (k + 1) hδ hs R x)) = psi₂ n (k + 1) hδ (B n (k + 1) hδ R x.1) + (cutL b J (k + 1) hδ hs test_psi x.2.2, cutL b J (k + 1) hδ hs test_psi x.2.2) := by
    have z : ∀ s, psi s ≠ 0 → |s| ≤ 3 := fun s hs => not_lt.1 fun h => hs (psi_zero s h)
    refine Prod.ext (ext_ev fun i => ?_) (ext_ev fun i => ?_)
    · change ∀ᵐ y ∂cyl, ev (cutN n (k + 1) hδ psi mult_psi (shN n (k + 1) hδ (-R) x.1.1 + cutL b J (k + 1) hδ hs (test_shift (-R)) x.2.1 + cutL b J (k + 1) hδ hs T x.2.1 + cutL b J (k + 1) hδ hs test_Psi x.2.2)) i y =
        ev (cutN n (k + 1) hδ psi mult_psi (shN n (k + 1) hδ (-R) x.1.1) + cutL b J (k + 1) hδ hs test_psi x.2.2) i y
      filter_upwards [ev_cutN mult_psi (shN n (k + 1) hδ (-R) x.1.1 + cutL b J (k + 1) hδ hs (test_shift (-R)) x.2.1 + cutL b J (k + 1) hδ hs T x.2.1 + cutL b J (k + 1) hδ hs test_Psi x.2.2) i,
        ev_add (shN n (k + 1) hδ (-R) x.1.1 + cutL b J (k + 1) hδ hs (test_shift (-R)) x.2.1 + cutL b J (k + 1) hδ hs T x.2.1) (cutL b J (k + 1) hδ hs test_Psi x.2.2) i,
        ev_add (shN n (k + 1) hδ (-R) x.1.1 + cutL b J (k + 1) hδ hs (test_shift (-R)) x.2.1) (cutL b J (k + 1) hδ hs T x.2.1) i, ev_add (shN n (k + 1) hδ (-R) x.1.1) (cutL b J (k + 1) hδ hs (test_shift (-R)) x.2.1) i,
        ev_add (cutN n (k + 1) hδ psi mult_psi (shN n (k + 1) hδ (-R) x.1.1)) (cutL b J (k + 1) hδ hs test_psi x.2.2) i, ev_cutN mult_psi (shN n (k + 1) hδ (-R) x.1.1) i,
        ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs (test_shift (-R)) x.2.1 i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs T x.2.1 i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs test_Psi x.2.2 i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs test_psi x.2.2 i] with y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
      rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
      by_cases h0 : psi y.1 = 0
      · rw [h0]; ring
      · have h3 := z _ h0
        rw [Psi_one h3, isCutoff_stdCutoff.zero_of_ge (by linarith [(abs_le.1 h3).1] : 1 ≤ y.1 - -R)]; ring
    · change ∀ᵐ y ∂cyl, ev (cutN n (k + 1) hδ psi mult_psi (shN n (k + 1) hδ R x.1.2 + cutL b J (k + 1) hδ hs (test_shift R) x.2.2 + cutL b J (k + 1) hδ hs T x.2.2)) i y =
        ev (cutN n (k + 1) hδ psi mult_psi (shN n (k + 1) hδ R x.1.2) + cutL b J (k + 1) hδ hs test_psi x.2.2) i y
      filter_upwards [ev_cutN mult_psi (shN n (k + 1) hδ R x.1.2 + cutL b J (k + 1) hδ hs (test_shift R) x.2.2 + cutL b J (k + 1) hδ hs T x.2.2) i,
        ev_add (shN n (k + 1) hδ R x.1.2 + cutL b J (k + 1) hδ hs (test_shift R) x.2.2) (cutL b J (k + 1) hδ hs T x.2.2) i, ev_add (shN n (k + 1) hδ R x.1.2) (cutL b J (k + 1) hδ hs (test_shift R) x.2.2) i,
        ev_add (cutN n (k + 1) hδ psi mult_psi (shN n (k + 1) hδ R x.1.2)) (cutL b J (k + 1) hδ hs test_psi x.2.2) i, ev_cutN mult_psi (shN n (k + 1) hδ R x.1.2) i,
        ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs (test_shift R) x.2.2 i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs T x.2.2 i, ev_cutL (b := b) (m := k + 1) (hδ := hδ) hs test_psi x.2.2 i] with y a1 a3 a4 a5 a6 a7 a8 a10
      rw [a1, a3, a4, a5, a6, a7, a8, a10]
      by_cases h0 : psi y.1 = 0
      · rw [h0]; ring
      · have h3 := z _ h0
        rw [Psi_one h3, isCutoff_stdCutoff.one_of_le _ (by linarith [(abs_le.1 h3).2] : y.1 - R ≤ -1)]; ring
  rw [← nN_psi hs h hl, e, map_add, nN_psi hs h hl, nN_const hs h hl test_psi (fun s => psi_one), add_zero]

/-! ## 3. The model -/

section Model

theorem isCompact_loc {k k' : ℕ} {N : P n k hδ →L[ℝ] P n k' hδ} (hN : IsCompactOperator N) (R : ℝ) : IsCompactOperator (loc R N) := by
  have h1 : IsCompactOperator (N ∘L (B n k hδ R : P n k hδ →L[ℝ] P n k hδ)) := hN.comp_clm _
  exact h1.clm_comp ((B n k' hδ R).symm : P n k' hδ →L[ℝ] P n k' hδ)

/-- `N ∘ ext`. -/
def nE (h : NeckMatrix ρ θ) (b : OrthonormalBasis (Fin n) ℝ V) (hs : IsLoopSmooth S) (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) : CSp hδ n J S (k + 1) →L[ℝ] P n k hδ := nN h b hs lam ∘L extL b hs

theorem isCompact_nE (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) : IsCompactOperator (nE h b hs lam) := (isCompact_nN hs h lam).comp_clm _

variable (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (hS : IsSymm S)

theorem isFredholm_modL (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (hS : IsSymm S) : (modL (J := J) b k hδ hS hs).IsFredholm := by
  have hb := modL_bijective (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS
  exact isFredholm_of_surjective_of_finite_ker hb.2 (by rw [LinearMap.ker_eq_bot.2 hb.1]; infer_instance)

/-- `T₀ + τ N`. -/
def cModel (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (τ : ℝ) : FredholmOp (CSp hδ n J S (k + 1)) (P n k hδ) :=
  ⟨modL b k hδ hS hs + τ • (nE h b hs lam), isFredholm_add_isCompactOperator (isFredholm_modL hs hδ0 h0 hS) ((isCompact_nE hs h lam).smul τ)⟩

/-- `T₀`. -/
def cModel₀ : FredholmOp (CSp hδ n J S (k + 1)) (P n k hδ) := ⟨modL b k hδ hS hs, isFredholm_modL hs hδ0 h0 hS⟩

theorem isIso_cModel₀ : IsIso (cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) := modL_bijective hs hδ0 h0 hS

theorem isIso_cModel₁ {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) : IsIso (cModel (J := J) (b := b) hs h hδ0 h0 hS lam 1) := isIso_cModel hs h hδ0 h0 hS hl ⟨zero_le_one, le_rfl⟩

/-- **There is no sign between `T₀` and `T₀ + N`.** -/
theorem unitTr_cModel {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) : UnitTr (cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) (cModel (J := J) (b := b) hs h hδ0 h0 hS lam 1) := by
  have K : IsCompactOperator (nE h b hs lam) := isCompact_nE hs h lam
  have u := UnitTr.of_path (fun τ : I => cModel (J := J) (b := b) hs h hδ0 h0 hS lam (τ : ℝ)) (Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.smul continuous_const)) _) (fun τ => isIso_cModel hs h hδ0 h0 hS hl τ.2) (fun τ => by
    change IsCompactOperator ((modL (J := J) b k hδ hS hs + (τ : ℝ) • (nE h b hs lam)) - (modL (J := J) b k hδ hS hs + ((0 : I) : ℝ) • (nE h b hs lam)))
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    exact K.smul ((τ : ℝ) - ((0 : I) : ℝ)))
  have e : cModel (J := J) (b := b) hs h hδ0 h0 hS lam ((0 : I) : ℝ) = cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS := Subtype.ext (by
    change modL (J := J) b k hδ hS hs + (0 : ℝ) • (nE h b hs lam) = _; rw [zero_smul, add_zero]; rfl)
  rwa [e] at u

/-- `κ_R` on the space of the model. -/
def kapR (b : OrthonormalBasis (Fin n) ℝ V) (hs : IsLoopSmooth S) (h : NeckMatrix ρ θ) (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (R : ℝ) : CSp hδ n J S (k + 1) →L[ℝ] P n k hδ := loc R (nN h b hs lam) ∘L ContinuousLinearMap.fst ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S)

theorem isCompact_locN (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (R : ℝ) : IsCompactOperator (loc R (nN h b hs lam)) := isCompact_loc (isCompact_nN hs h lam) R

theorem isCompact_kapR (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (R : ℝ) : IsCompactOperator (kapR b hs h lam R) := ((isCompact_locN (b := b) hs h lam R).comp_clm (ContinuousLinearMap.fst ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S)) :)

/-- `κ_R = B_R⁻¹ N ext Σ_R`. -/
theorem kapR_eq {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) {R : ℝ} (hR : 4 ≤ R) (x : CSp hδ n J S (k + 1)) :
    kapR b hs h lam R x = (B n k hδ R).symm (nN h b hs lam (extL b hs (sigE b J (k + 1) hδ hs R x))) := by rw [nN_sigE hs h hl hR]; rfl

/-- `T₀ + κ_R`. -/
def cModelR (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (R : ℝ) : FredholmOp (CSp hδ n J S (k + 1)) (P n k hδ) := ⟨modL b k hδ hS hs + kapR b hs h lam R, isFredholm_add_isCompactOperator (isFredholm_modL hs hδ0 h0 hS) (isCompact_kapR (b := b) hs h lam R)⟩

/-- **`(T₀ + N) Σ_R = B_R (T₀ + κ_R)`.** -/
theorem cModelR_sigE {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) {R : ℝ} (hR : 4 ≤ R) (x : CSp hδ n J S (k + 1)) :
    (cModel (J := J) (b := b) hs h hδ0 h0 hS lam 1).1 (sigE b J (k + 1) hδ hs R x) = B n k hδ R ((cModelR (b := b) hs h hδ0 h0 hS lam R).1 x) := by
  change modL (J := J) b k hδ hS hs (sigE b J (k + 1) hδ hs R x) + (1 : ℝ) • nN h b hs lam (extL b hs (sigE b J (k + 1) hδ hs R x)) = B n k hδ R (modL (J := J) b k hδ hS hs x + kapR b hs h lam R x)
  rw [one_smul, modL_sigE, map_add, kapR_eq hs h hl hR, ContinuousLinearEquiv.apply_symm_apply]

theorem unitTr_cModelR {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) {R : ℝ} (hR : 4 ≤ R) :
    UnitTr (cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) (cModelR (b := b) hs h hδ0 h0 hS lam R) := by
  have inv : ∀ {X Y : FredholmOp (CSp hδ n J S (k + 1)) (P n k hδ)}, (∀ x, Y.1 (sigE b J (k + 1) hδ hs R x) = B n k hδ R (X.1 x)) → ∀ v, X.1 ((sigE b J (k + 1) hδ hs R).symm v) = (B n k hδ R).symm (Y.1 v) := fun e v => by
    have := e ((sigE b J (k + 1) hδ hs R).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    rw [this, ContinuousLinearEquiv.symm_apply_apply]
  exact (unitTr_cModel hs h hδ0 h0 hS hl).conj (A := (sigE b J (k + 1) hδ hs R).symm) (Γ := (B n k hδ R).symm) (inv (modL_sigE hs hS R)) (inv (cModelR_sigE hs h hδ0 h0 hS hl hR))

/-- The inverse of `T₀ + κ_R` is `Σ_R⁻¹ (T₀ + N)⁻¹ B_R`. -/
theorem G_cModelR {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) {R : ℝ} (hR : 4 ≤ R) (g : (noStab _ _).Good (cModelR (J := J) (b := b) hs h hδ0 h0 hS lam R)) (f : P n k hδ) :
    Stab.G g f = (sigE b J (k + 1) hδ hs R).symm (isoInv (isIso_cModel₁ (J := J) (b := b) hs h hδ0 h0 hS hl) (B n k hδ R f)) := by
  have hG : Stab.G g = ((sigE b J (k + 1) hδ hs R).symm : CSp hδ n J S (k + 1) →L[ℝ] CSp hδ n J S (k + 1)) ∘L isoInv (isIso_cModel₁ (J := J) (b := b) hs h hδ0 h0 hS hl) ∘L (B n k hδ R : P n k hδ →L[ℝ] P n k hδ) := noStab_G g fun x => by
    change (sigE b J (k + 1) hδ hs R).symm (isoInv (isIso_cModel₁ (J := J) (b := b) hs h hδ0 h0 hS hl) (B n k hδ R ((cModelR (J := J) (b := b) hs h hδ0 h0 hS lam R).1 x))) = x
    rw [← cModelR_sigE hs h hδ0 h0 hS hl hR, isoInv_left, ContinuousLinearEquiv.symm_apply_apply]
  rw [hG]; rfl

theorem kapR_G {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) {R : ℝ} (hR : 4 ≤ R) (g : (noStab _ _).Good (cModelR (J := J) (b := b) hs h hδ0 h0 hS lam R)) :
    (kapR b hs h lam R ∘L Stab.G g) ∘L loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ) = loc R ((nE h b hs lam ∘L isoInv (isIso_cModel₁ (J := J) (b := b) hs h hδ0 h0 hS hl)) ∘L psi₂ n k hδ) := ContinuousLinearMap.ext fun f => by
  refine (congrArg (kapR b hs h lam R) (G_cModelR hs h hδ0 h0 hS hl hR g _)).trans ?_
  rw [kapR_eq hs h hl hR, ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (fun z => (B n k hδ R).symm (nN h b hs lam (extL b hs (isoInv (isIso_cModel₁ (J := J) (b := b) hs h hδ0 h0 hS hl) z)))) ((B n k hδ R).apply_symm_apply (psi₂ n k hδ (B n k hδ R f)))

theorem le_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : a ≤ a + b + c + d ∧ b ≤ a + b + c + d ∧ c ≤ a + b + c + d ∧ d ≤ a + b + c + d := ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The bounds in the neck.** -/
theorem exists_bound₁ {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) : ∃ M : ℝ, ∀ R, 0 ≤ R → ‖loc R (nN h b hs lam)‖ ≤ M := by
  obtain ⟨C, hC, hC'⟩ := norm_loc_psi n (k + 1) hδ k
  refine ⟨C * ‖nN h b hs lam‖, fun R hR => ?_⟩
  have e : loc R (nN h b hs lam) = loc R (nN h b hs lam ∘L psi₂ n (k + 1) hδ) := congrArg (loc R) (ContinuousLinearMap.ext fun y => (nN_psi hs h hl y).symm)
  exact (congrArg norm e).trans_le (hC' _ R hR)

theorem exists_bound₂ {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) : ∃ M : ℝ, ∀ R, 4 ≤ R →
    ∀ g : (noStab (CSp hδ n J S (k + 1)) (P n k hδ)).Good (cModelR (J := J) (b := b) hs h hδ0 h0 hS lam R), ‖(kapR b hs h lam R ∘L Stab.G g) ∘L loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ)‖ ≤ M := by
  obtain ⟨D, hD, hD'⟩ := norm_loc_psi n k hδ k
  refine ⟨D * ‖nE h b hs lam ∘L isoInv (isIso_cModel₁ (J := J) (b := b) hs h hδ0 h0 hS hl)‖, fun R hR g => ?_⟩
  rw [kapR_G hs h hδ0 h0 hS hl hR g]
  exact hD' _ R (by linarith)

/-! ## 4. The operator with constants, and the two estimates -/

variable {Z₁ Z₂ : Fin n → Fin n → ℝ × ℝ → ℝ} (c : NeckCoef Z₁ Z₂ (matS b S))
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **An operator `T(ξ, w) = (D_{Z₁} ξ₁, D_{Z₂} ξ₂) + C w`**; `W` is the space of all asymptotic constants, `C w` the operator applied to the constants with their cut-off functions. -/
def IsNeckOp (J : ComplexStr V) (c : NeckCoef Z₁ Z₂ (matS b S)) (C : W →L[ℝ] P n k hδ) (T : FredholmOp (P n (k + 1) hδ × W) (P n k hδ)) : Prop :=
  ∀ v, T.1 v = (dOp k hδ (matJ b J) Z₁ c.h₁ v.1.1, dOp k hδ (matJ b J) Z₂ c.h₂ v.1.2) + C v.2

/-- **The operator with a neck**, `T + κ_R`, `κ_R = B_R⁻¹ N B_R`. -/
def neckOp (T : FredholmOp (P n (k + 1) hδ × W) (P n k hδ)) (hs : IsLoopSmooth S) (h : NeckMatrix ρ θ) (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (R : ℝ) : FredholmOp (P n (k + 1) hδ × W) (P n k hδ) :=
  ⟨T.1 + kapR b hs h lam R ∘L (ContinuousLinearMap.inl ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S) ∘L ContinuousLinearMap.fst ℝ (P n (k + 1) hδ) W), isFredholm_add_isCompactOperator T.2 ((isCompact_kapR hs h lam R).comp_clm _)⟩

theorem cpt_neckOp (T : FredholmOp (P n (k + 1) hδ × W) (P n k hδ)) (hs : IsLoopSmooth S) (h : NeckMatrix ρ θ) (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (R : ℝ) : Cpt T (neckOp (b := b) T hs h lam R) := by
  have h1 : IsCompactOperator (kapR b hs h lam R ∘L (ContinuousLinearMap.inl ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S) ∘L ContinuousLinearMap.fst ℝ (P n (k + 1) hδ) W)) := (isCompact_kapR hs h lam R).comp_clm _
  have h2 : (neckOp (b := b) T hs h lam R).1 - T.1 = kapR b hs h lam R ∘L (ContinuousLinearMap.inl ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S) ∘L ContinuousLinearMap.fst ℝ (P n (k + 1) hδ) W) := add_sub_cancel_left _ _
  unfold Cpt
  rw [h2]; exact h1

/-- The embedding `(ξ, a, b) ↦ (ξ, 0)`. -/
def jE (n k : ℕ) (hδ : 0 ≤ δ) (J : ComplexStr V) (S : C(S¹, V →L[ℝ] V)) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : CSp hδ n J S k →L[ℝ] P n k hδ × W := ContinuousLinearMap.inl ℝ (P n k hδ) W ∘L ContinuousLinearMap.fst ℝ (P n k hδ) (kerLoops J S × kerLoops J S)

/-- The localization `(ξ, w) ↦ (B_R⁻¹ ψ B_R ξ, 0, 0)`. -/
def xE (n k : ℕ) (hδ : 0 ≤ δ) (J : ComplexStr V) (S : C(S¹, V →L[ℝ] V)) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (R : ℝ) : P n k hδ × W →L[ℝ] CSp hδ n J S k :=
  ContinuousLinearMap.inl ℝ (P n k hδ) (kerLoops J S × kerLoops J S) ∘L loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ) ∘L ContinuousLinearMap.fst ℝ (P n k hδ) W

theorem kapR_apply (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (R : ℝ) (x : CSp hδ n J S (k + 1)) : kapR b hs h lam R x = loc R (nN h b hs lam) x.1 := rfl

theorem loc_nN_psi {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (R : ℝ) (y : P n (k + 1) hδ) : loc R (nN h b hs lam) (loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n (k + 1) hδ) y) = loc R (nN h b hs lam) y := by
  refine (DFunLike.congr_fun (loc_comp R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n (k + 1) hδ) (nN h b hs lam)) y).trans ?_
  exact congrArg (B n k hδ R).symm (nN_psi hs h hl (B n (k + 1) hδ R y))

theorem loc_psi_nN (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (R : ℝ) (y : P n (k + 1) hδ) : loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ) (loc R (nN h b hs lam) y) = loc R (nN h b hs lam) y := by
  refine (DFunLike.congr_fun (loc_comp R (nN h b hs lam) (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ)) y).trans ?_
  exact congrArg (B n k hδ R).symm (psi_nN hs h lam (B n (k + 1) hδ R y))

/-- **The conditions of `LocPert`**, with a bound which does not depend on `R`. -/
theorem exists_locPert {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (T : FredholmOp (P n (k + 1) hδ × W) (P n k hδ)) :
    ∃ M : ℝ, ∀ R, 4 ≤ R → LocPert (noStab (CSp hδ n J S (k + 1)) (P n k hδ)) T (cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) (jE n (k + 1) hδ J S W) (ContinuousLinearMap.id ℝ (P n k hδ)) M
      (kapR b hs h lam R) (xE n (k + 1) hδ J S W R) (loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ)) (neckOp (b := b) T hs h lam R) := by
  obtain ⟨M₁, h₁⟩ := exists_bound₁ hs h hl
  obtain ⟨M₂, h₂⟩ := exists_bound₂ hs h hδ0 h0 hS hl
  obtain ⟨C₂, hC₂, hC₂'⟩ := norm_loc_psi n (k + 1) hδ (k + 1)
  obtain ⟨D, hD, hD'⟩ := norm_loc_psi n k hδ k
  obtain ⟨c1, c2, c3, c4⟩ := le_four (abs_nonneg M₁) (abs_nonneg M₂) (mul_nonneg hC₂ (norm_nonneg (ContinuousLinearMap.id ℝ (P n (k + 1) hδ)))) (mul_nonneg hD (norm_nonneg (ContinuousLinearMap.id ℝ (P n k hδ))))
  refine ⟨|M₁| + |M₂| + C₂ * ‖ContinuousLinearMap.id ℝ (P n (k + 1) hδ)‖ + D * ‖ContinuousLinearMap.id ℝ (P n k hδ)‖, fun R hR => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have u := unitTr_cModelR (b := b) (k := k) (hδ := hδ) hs h hδ0 h0 hS hl hR
  have g : (noStab (CSp hδ n J S (k + 1)) (P n k hδ)).Good (cModelR (J := J) (b := b) hs h hδ0 h0 hS lam R) := noStab_good u.choose_spec.choose
  refine ⟨isCompact_kapR hs h lam R, fun e => ?_, fun e => loc_nN_psi hs h hl R e.1, fun e => loc_psi_nN hs h lam R e.1, ?_, ?_, (hD' _ R hR0).trans c4, _, g, fun e => rfl, noStab_unitTr u, ((h₂ R hR g).trans (le_abs_self _)).trans c2⟩
  · exact congrArg (T.1 e + ·) (loc_nN_psi hs h hl R e.1).symm
  · refine le_trans ?_ (((h₁ R hR0).trans (le_abs_self _)).trans c1)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    exact (ContinuousLinearMap.le_opNorm (loc R (nN h b hs lam)) x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg _))
  · refine le_trans ?_ ((hC₂' _ R hR0).trans c3)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have e1 : ‖xE n (k + 1) hδ J S W R x‖ = ‖loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n (k + 1) hδ) x.1‖ := by
      change max ‖loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n (k + 1) hδ) x.1‖ ‖(0 : kerLoops J S × kerLoops J S)‖ = _
      rw [norm_zero, max_eq_left (norm_nonneg _)]
    rw [e1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg _))

/-- `(D_{Z₁} - D) ⊕ (D_{Z₂} - D)`, `D = ∂_s + J ∂_t + S`. -/
def difP (J : ComplexStr V) (hs : IsLoopSmooth S) (c : NeckCoef Z₁ Z₂ (matS b S)) : P n (k + 1) hδ →L[ℝ] P n k hδ :=
  (dOp k hδ (matJ b J) Z₁ c.h₁ - dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs)).prodMap (dOp k hδ (matJ b J) Z₂ c.h₂ - dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs))

theorem difP_eta (u : P n (k + 1) hδ) : difP J hs c (eta₂ n (k + 1) hδ u) = difP (k := k) J hs c u := by
  have neg : ∀ {x y z w : Fin n → H k hδ}, x - y = z - w → y - x = w - z := fun h => by rw [← neg_sub, h, neg_sub]
  refine Prod.ext (neg (dOp_sub_cut c.h₁ (isCoef_matS hs) (mult_cutM isCutoff_stdCutoff (-2)) (fun i l x hx => ?_) u.1)) (neg (dOp_sub_cut c.h₂ (isCoef_matS hs) (mult_cutP isCutoff_stdCutoff (-2)) (fun i l x hx => ?_) u.2))
  · have : x.1 < 1 := not_le.1 fun h => hx (c.right i l x h).symm
    exact isCutoff_stdCutoff.one_of_le _ (by linarith)
  · have : -1 < x.1 := not_le.1 fun h => hx (c.left i l x h).symm
    exact isCutoff_stdCutoff.one_of_le _ (by linarith)

theorem test_K1 : IsTest1 fun s => β₀ (-2 + s) * (β₀ s - 1) := by
  refine isTest1_of (L := 3) ((isCutoff_stdCutoff.smooth.comp (contDiff_const.add contDiff_id)).mul (isCutoff_stdCutoff.smooth.sub contDiff_const)) fun s hs => ?_
  rcases lt_abs.1 hs with h | h
  · rw [isCutoff_stdCutoff.zero_of_ge (by linarith : 1 ≤ -2 + s), zero_mul]
  · rw [isCutoff_stdCutoff.one_of_le s (by linarith), sub_self, mul_zero]

theorem test_K2 : IsTest1 fun s => β₀ (-2 - s) * β₀ s := by
  refine isTest1_of (L := 3) ((isCutoff_stdCutoff.smooth.comp (contDiff_const.sub contDiff_id)).mul isCutoff_stdCutoff.smooth) fun s hs => ?_
  rcases lt_abs.1 hs with h | h
  · rw [isCutoff_stdCutoff.zero_of_ge (by linarith : 1 ≤ s), mul_zero]
  · rw [isCutoff_stdCutoff.zero_of_ge (by linarith : 1 ≤ -2 - s), zero_mul]

/-- The part of the constants near the ends of the neck does not depend on `R ≥ 4`. -/
theorem eta_sT {R : ℝ} (hR : 4 ≤ R) (y : kerLoops J S × kerLoops J S) : eta₂ n m hδ ((B n m hδ R).symm (sT b J m hδ hs R y)) = (cutL b J m hδ hs test_K1 y.1, cutL b J m hδ hs test_K2 y.2) := by
  have t1 : IsTest1 fun s => β₀ s - β₀ (s - R) := isTest1_of (L := 1 + |R|) (isCutoff_stdCutoff.smooth.sub (isCutoff_stdCutoff.smooth.comp (contDiff_id.sub contDiff_const))) fun s h => by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ R)] at h
    rcases lt_abs.1 h with h | h
    · rw [isCutoff_stdCutoff.zero_of_ge (by linarith), isCutoff_stdCutoff.zero_of_ge (by linarith), sub_self]
    · rw [isCutoff_stdCutoff.one_of_le _ (by linarith), isCutoff_stdCutoff.one_of_le _ (by linarith), sub_self]
  have t2 : IsTest1 fun s => β₀ s - β₀ (s + R) := isTest1_of (L := 1 + |R|) (isCutoff_stdCutoff.smooth.sub (isCutoff_stdCutoff.smooth.comp (contDiff_id.add contDiff_const))) fun s h => by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ R)] at h
    rcases lt_abs.1 h with h | h
    · rw [isCutoff_stdCutoff.zero_of_ge (by linarith), isCutoff_stdCutoff.zero_of_ge (by linarith), sub_self]
    · rw [isCutoff_stdCutoff.one_of_le _ (by linarith), isCutoff_stdCutoff.one_of_le _ (by linarith), sub_self]
  rw [B_symm_apply, sT_apply]
  refine Prod.ext ?_ ?_
  · change cutN n m hδ (fun s => β₀ (-2 + s)) (mult_cutM isCutoff_stdCutoff (-2)) (shN n m hδ R (cutL b J m hδ hs (test_shift (-R)) y.1)) = _
    rw [shN_cutL hs (test_shift (-R)) t1 R (fun s => by rw [sub_neg_eq_add, sub_add_cancel])]
    refine cutN_cutL hs t1 test_K1 _ (fun s => ?_) y.1
    rcases le_or_gt 3 s with h | h
    · rw [isCutoff_stdCutoff.zero_of_ge (by linarith : 1 ≤ -2 + s), zero_mul, zero_mul]
    · rw [isCutoff_stdCutoff.one_of_le (s - R) (by linarith)]
  · change cutN n m hδ (fun s => β₀ (-2 - s)) (mult_cutP isCutoff_stdCutoff (-2)) (shN n m hδ (-R) (cutL b J m hδ hs (test_shift R) y.2)) = _
    rw [shN_cutL hs (test_shift R) t2 (-R) (fun s => by rw [sub_neg_eq_add, add_sub_cancel_right])]
    refine cutN_cutL hs t2 test_K2 _ (fun s => ?_) y.2
    rcases le_or_gt s (-3) with h | h
    · rw [isCutoff_stdCutoff.zero_of_ge (by linarith : 1 ≤ -2 - s), zero_mul, zero_mul]
    · rw [isCutoff_stdCutoff.zero_of_ge (by linarith : 1 ≤ s + R), sub_zero]

variable (J) in
/-- `(a, b) ↦ (β' a, β' b)` and the difference of the operators on the constants near the ends of the neck. -/
def conK (hs : IsLoopSmooth S) (c : NeckCoef Z₁ Z₂ (matS b S)) : kerLoops J S × kerLoops J S →L[ℝ] P n k hδ :=
  difP J hs c ∘L (cutC b J (k + 1) hδ hs test_K1).prodMap (cutC b J (k + 1) hδ hs test_K2) + (cutC b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff)).prodMap (cutC b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff))

/-- **The difference of the operator and the model**, in the coordinates of the middle of the neck. -/
theorem diff_sigE {C : W →L[ℝ] P n k hδ} {T : FredholmOp (P n (k + 1) hδ × W) (P n k hδ)} (hT : IsNeckOp J c C T) {R : ℝ} (hR : 4 ≤ R) (x : CSp hδ n J S (k + 1)) :
    T.1 (jE n (k + 1) hδ J S W ((sigE b J (k + 1) hδ hs R).symm x)) - modL b k hδ hS hs ((sigE b J (k + 1) hδ hs R).symm x) =
      difP J hs c (eta₂ n (k + 1) hδ ((B n (k + 1) hδ R).symm x.1)) - conK J hs c x.2 := by
  have e1 : ∀ y : CSp hδ n J S (k + 1), T.1 (jE n (k + 1) hδ J S W y) - modL b k hδ hS hs y = difP J hs c y.1 - (cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) y.2.1, cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) y.2.2) := fun y => by
    rw [hT, modL_apply]
    change (dOp k hδ (matJ b J) Z₁ c.h₁ y.1.1, dOp k hδ (matJ b J) Z₂ c.h₂ y.1.2) + C 0 - _ = _
    rw [map_zero, add_zero]
    exact Prod.ext (sub_add_eq_sub_sub _ _ _) (sub_add_eq_sub_sub _ _ _)
  rw [e1, sigE_symm_apply]
  change difP J hs c ((B n (k + 1) hδ R).symm (x.1 - sT b J (k + 1) hδ hs R x.2)) - _ = _ - (difP J hs c (cutL b J (k + 1) hδ hs test_K1 x.2.1, cutL b J (k + 1) hδ hs test_K2 x.2.2) + _)
  rw [← difP_eta, map_sub, map_sub, eta_sT hs hR, map_sub, sub_sub]; rfl

theorem isoInv_B (R : ℝ) (f : P n k hδ) : isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) ((B n k hδ R).symm f) = (sigE b J (k + 1) hδ hs R).symm (isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) f) := by
  set i₀ := isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS
  refine i₀.1 ((isoInv_right i₀ _).trans ?_)
  have h1 := modL_sigE (b := b) hs hS R ((sigE b J (k + 1) hδ hs R).symm (isoInv i₀ f))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  exact (congrArg (B n k hδ R).symm ((isoInv_right i₀ f).symm.trans h1)).trans ((B n k hδ R).symm_apply_apply _)

/-- **`‖(T j - T₀) T₀⁻¹ ψ_R‖ ≤ C e^{-δR}`.** -/
theorem tendsto_mixed {C : W →L[ℝ] P n k hδ} {T : FredholmOp (P n (k + 1) hδ × W) (P n k hδ)} (hT : IsNeckOp J c C T) :
    Tendsto (fun R => ‖(T.1 ∘L jE n (k + 1) hδ J S W - ContinuousLinearMap.id ℝ (P n k hδ) ∘L modL b k hδ hS hs) ∘L isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) ∘L loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ)‖) atTop (𝓝 0) := by
  set Q := isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) with hQ
  obtain ⟨C₁, hC₁, hC₁'⟩ := norm_cut₂_B_symm_le n (k + 1) hδ (mult_cutM isCutoff_stdCutoff (-2)) (mult_cutP isCutoff_stdCutoff (-2)) (fun s hs => isCutoff_stdCutoff.zero_of_ge (by linarith)) fun s hs => isCutoff_stdCutoff.zero_of_ge (by linarith)
  obtain ⟨D, hD, hD'⟩ := norm_cut₂_B_le n k hδ mult_psi mult_psi (fun s hs => psi_zero s (lt_abs.2 (Or.inr (by linarith)))) fun s hs => psi_zero s (hs.trans_le (le_abs_self s))
  set A := ‖difP (k := k) (hδ := hδ) J hs c‖ * C₁ + ‖conK (k := k) (hδ := hδ) J hs c‖ with hA
  have hA0 : 0 ≤ A := add_nonneg (mul_nonneg (norm_nonneg _) hC₁) (norm_nonneg _)
  have key : ∀ R, 4 ≤ R → ‖(T.1 ∘L jE n (k + 1) hδ J S W - ContinuousLinearMap.id ℝ (P n k hδ) ∘L modL b k hδ hS hs) ∘L Q ∘L loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ)‖ ≤ A * (‖Q‖ * D) * Real.exp (-(δ * R)) := fun R hR => by
    have hR0 : 0 ≤ R := by linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    set y := psi₂ n k hδ (B n k hδ R f)
    have hy : ‖y‖ ≤ D * Real.exp (-(δ * R)) * ‖f‖ := (ContinuousLinearMap.le_opNorm (psi₂ n k hδ ∘L (B n k hδ R : P n k hδ →L[ℝ] P n k hδ)) f).trans (mul_le_mul_of_nonneg_right (hD' R hR0) (norm_nonneg _))
    have hQy : ‖Q y‖ ≤ ‖Q‖ * (D * Real.exp (-(δ * R)) * ‖f‖) := (Q.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    have e : ((T.1 ∘L jE n (k + 1) hδ J S W - ContinuousLinearMap.id ℝ (P n k hδ) ∘L modL b k hδ hS hs) ∘L Q ∘L loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ)) f = difP J hs c (eta₂ n (k + 1) hδ ((B n (k + 1) hδ R).symm (Q y).1)) - conK J hs c (Q y).2 := by
      rw [← diff_sigE hs hS c hT hR (Q y), hQ, ← isoInv_B hs hδ0 h0 hS R y]; rfl
    rw [e]
    have n1 : ‖difP J hs c (eta₂ n (k + 1) hδ ((B n (k + 1) hδ R).symm (Q y).1))‖ ≤ ‖difP (k := k) (hδ := hδ) J hs c‖ * C₁ * ‖Q y‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
      have h1 : Real.exp (-(δ * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      refine (ContinuousLinearMap.le_opNorm (eta₂ n (k + 1) hδ ∘L ((B n (k + 1) hδ R).symm : P n (k + 1) hδ →L[ℝ] P n (k + 1) hδ)) (Q y).1).trans (mul_le_mul ((hC₁' R hR0).trans (mul_le_of_le_one_right hC₁ h1)) (norm_fst_le _) (norm_nonneg _) hC₁)
    have n2 : ‖conK J hs c (Q y).2‖ ≤ ‖conK (k := k) (hδ := hδ) J hs c‖ * ‖Q y‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg _))
    calc _ ≤ A * ‖Q y‖ := (norm_sub_le _ _).trans ((add_le_add n1 n2).trans_eq (add_mul _ _ _).symm)
      _ ≤ A * (‖Q‖ * (D * Real.exp (-(δ * R)) * ‖f‖)) := mul_le_mul_of_nonneg_left hQy hA0
      _ = _ := by ring
  have hexp : Tendsto (fun R : ℝ => Real.exp (-(δ * R))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ0)
  have hlim := hexp.const_mul (A * (‖Q‖ * D))
  rw [mul_zero] at hlim
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR using key R hR) hlim

/-! ## 5. The theorem -/

include hδ0 h0 hS in
/-- **The transport of orientations through a long neck, with all asymptotic constants.** `T(ξ, w) = (D_{Z₁} ξ₁, D_{Z₂} ξ₂) + C w`, and `T + κ_R` is the operator with the neck of length `2R` and the mean value in its middle; the kernel of the asymptotic operator at the neck is
arbitrary. For every stabilization of `T` and all large `R`, `T + κ_R` is stabilized by the same data, and the transport of orientations through the stabilized operators is the transport along the segment of compact perturbations. -/
theorem const_transport {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) {C : W →L[ℝ] P n k hδ} {T : FredholmOp (P n (k + 1) hδ × W) (P n k hδ)} (hT : IsNeckOp J c C T)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (𝒮 : Stab (P n (k + 1) hδ × W) (P n k hδ) X Y) (h𝒮 : 𝒮.Good T) :
    ∀ᶠ R in atTop, ∃ (h' : 𝒮.Good (neckOp (b := b) T hs h lam R)) (κ : Cpt T (neckOp (b := b) T hs h lam R)), ∀ r, Stab.move h𝒮 h' r = tr κ r := by
  obtain ⟨M, hM⟩ := exists_locPert (W := W) hs h hδ0 h0 hS hl T
  have g₀ := noStab_good (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)
  have hG : Stab.G g₀ = isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) := noStab_G g₀ fun e => isoInv_left _ e
  refine LocPert.eventually_move_eq_tr h𝒮 g₀ (fun y => rfl) ((eventually_ge_atTop (4 : ℝ)).mono hM) (fun e => ?_) ?_
  · have h1 := tendsto_loc (hδ := hδ) mult_psi mult_psi psi_zero psi_zero (ContinuousLinearMap.id ℝ (P n (k + 1) hδ)) e.1
    have h2 := ((ContinuousLinearMap.inl ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S)).continuous.tendsto 0).comp h1
    rw [map_zero] at h2; exact h2
  · rw [hG]; exact tendsto_mixed hs hδ0 h0 hS c hT

end Model

end SFT.Orientation
