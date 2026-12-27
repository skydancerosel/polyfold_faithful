import SFT.Fredholm.AsymptoticConstants
import SFT.Orientation.CylinderRotation
import Polyfold.Chapter7.LineTranslates

/-!
# Loops in the kernel of the asymptotic operator, with cut-off functions

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.4 (asymptotic constants); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11.

`A = -J ∂_t - S(t)`, `D = ∂_s + J ∂_t + S(t)`. For `a ∈ ker A` and a smooth function `χ(s)` with bounded support, `χ(s) a(t)` is in all spaces `H^{m,δ}(ℝ × S¹)`.

* `cutL χ`: the map `a ↦ χ(s) a(t)`.
* `cutN_cutL`, `shN_cutL`, `lowN_cutL`: multiplication by functions of `s`, and shifts.
* **`dOp_cutL`**: `D(χ a) = χ' a`; `cutL_deriv_cut`: for a cut-off function `β` this is the map `kerL` of `SFT.Fredholm.AsymptoticConstants`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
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
variable {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-! ## 1. Functions with bounded support -/

section Bump

variable {χ χ' : ℝ → ℝ}

theorem isTest1_of {L : ℝ} (h : ContDiff ℝ ∞ χ) (h' : ∀ s, L < |s| → χ s = 0) : IsTest1 χ := ⟨h, |L| + 1, by positivity, fun s hs => h' s (by linarith [le_abs_self L])⟩

theorem isTest1_mul (h : IsTest1 χ) (h' : ContDiff ℝ ∞ χ') : IsTest1 fun s => χ' s * χ s := by
  obtain ⟨L, hL, hL'⟩ := h.bdd
  exact ⟨h'.mul h.smooth, L, hL, fun s hs => by rw [hL' s hs, mul_zero]⟩

theorem mult_of_isTest1 (h : IsTest1 χ) (l : ℕ) : Mult l χ := by
  obtain ⟨L, -, hL⟩ := h.bdd
  refine ⟨h.smooth, ?_⟩
  have : ∀ i : ℕ, ∃ C, 0 ≤ C ∧ ∀ s, |iteratedDeriv i χ s| ≤ C := fun i => by
    have hc : Continuous (iteratedDeriv i χ) := h.smooth.continuous_iteratedDeriv i (by exact_mod_cast le_top)
    have hz : ∀ s, L < |s| → iteratedDeriv i χ s = 0 := fun s hs => iteratedDeriv_zero_of (isOpen_lt continuous_const continuous_abs) (fun s hs => hL s (le_of_lt hs)) i hs
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|L|) (b := |L|)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
    by_cases hs : s ∈ Icc (-|L|) |L|
    · exact ((Real.norm_eq_abs _).symm.le.trans (hC s hs)).trans (le_max_left _ _)
    · rw [hz s ((le_abs_self L).trans_lt (not_le.1 fun h' => hs (abs_le.1 h'))), abs_zero]
      exact le_max_right _ _
  choose C hC hC' using this
  exact ⟨∑ i ∈ Finset.range (l + 1), C i, fun i hi s => (hC' i s).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))⟩

end Bump

/-! ## 2. Kernel loops with cut-off functions -/

theorem isTest_cutK' (hs : IsLoopSmooth S) {χ : ℝ → ℝ} (hχ : IsTest1 χ) {k : C(S¹, V)} (hk : k ∈ kerLoops J S) (j : Fin n) : IsTest (cutK b χ k j) where
  smooth := (smPer_cutK hs hχ.smooth hk j).smooth
  periodic := (smPer_cutK hs hχ.smooth hk j).periodic
  bddSupp := by
    obtain ⟨L, -, hL⟩ := hχ.bdd
    exact ⟨L, fun s t h => by simp only [cutK, hL s h.le, zero_mul]⟩

variable (m hδ b J) in
/-- **`a ↦ χ(s) a(t)`**, `ker A → H^{m,δ}(ℝ × S¹)`. -/
def cutL (hs : IsLoopSmooth S) {χ : ℝ → ℝ} (hχ : IsTest1 χ) : kerLoops J S →ₗ[ℝ] (Fin n → H m hδ) where
  toFun k j := toH m hδ (isTest_cutK' (b := b) hs hχ k.2 j)
  map_add' k l := funext fun j => by
    rw [Pi.add_apply, ← toH_add']
    exact toH_congr (by
      funext x; simp only [cutK, Pi.add_apply, Submodule.coe_add, ContinuousMap.add_apply, inner_add_right, mul_add]) _ _
  map_smul' c k := funext fun j => by
    rw [Pi.smul_apply, RingHom.id_apply, toH_smul]
    exact toH_congr (by
      funext x; simp only [cutK, Submodule.coe_smul, ContinuousMap.smul_apply, real_inner_smul_right]
      ring) _ _

variable (hs : IsLoopSmooth S) {χ χ' : ℝ → ℝ} (hχ : IsTest1 χ) (hχ' : IsTest1 χ')

theorem val_cutL (a : kerLoops J S) (j : Fin n) : valCLM m hδ (cutL b J m hδ hs hχ a j) =ᵐ[cyl] cutK b χ a j := Neck.val_toH (isTest_cutK' (b := b) hs hχ a.2 j)

theorem cutL_congr (e : ∀ s, χ s = χ' s) (a : kerLoops J S) : cutL b J m hδ hs hχ a = cutL b J m hδ hs hχ' a := by
  have : χ = χ' := funext e
  subst this; rfl

/-- `f(s) · χ(s) a(t) = (f χ)(s) a(t)`. -/
theorem cutN_cutL {f : ℝ → ℝ} (hf : ∀ l, Mult l f) (e : ∀ s, f s * χ s = χ' s) (a : kerLoops J S) : cutN n m hδ f hf (cutL b J m hδ hs hχ a) = cutL b J m hδ hs hχ' a := funext fun j => H.ext_ae (by
  rw [cutN_apply]
  filter_upwards [val_mulF (isCoef_of_s hf) (cutL b J m hδ hs hχ a j), val_cutL (m := m) (hδ := hδ) (b := b) hs hχ a j, val_cutL (m := m) (hδ := hδ) (b := b) hs hχ' a j] with x h1 h2 h3
  rw [h1, h2, h3, cutK, cutK, ← e]; ring)

theorem lowN_cutL (a : kerLoops J S) : lowN n m hδ (cutL b J (m + 1) hδ hs hχ a) = cutL b J m hδ hs hχ a := funext fun j => H.ext_ae (by
  change valCLM (m + 1) hδ (cutL b J (m + 1) hδ hs hχ a j) =ᵐ[cyl] _
  filter_upwards [val_cutL (m := m + 1) (hδ := hδ) (b := b) hs hχ a j, val_cutL (m := m) (hδ := hδ) (b := b) hs hχ a j] with x h2 h3
  rw [h2, h3])

/-- The shift of `χ(s) a(t)`. -/
theorem shN_cutL (c : ℝ) (e : ∀ s, χ (s - c) = χ' s) (a : kerLoops J S) : shN n m hδ c (cutL b J m hδ hs hχ a) = cutL b J m hδ hs hχ' a := funext fun j =>
  (shH_toH c 0 (isTest_cutK' (b := b) hs hχ a.2 j)).trans (toH_congr (funext fun x => by
    change χ (x.1 + -c) * ⟪b j, a.1 ((x.2 + -0 : ℝ) : S¹)⟫ = χ' x.1 * ⟪b j, a.1 (x.2 : S¹)⟫
    rw [← sub_eq_add_neg, e, neg_zero, add_zero]) _ (isTest_cutK' (b := b) hs hχ' a.2 j))

/-- **`D(χ a) = χ' a`.** -/
theorem dOp_cutL (hS : IsSymm S) (hd : ∀ s, HasDerivAt χ (χ' s) s) (a : kerLoops J S) :
    dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) (cutL b J (m + 1) hδ hs hχ a) = cutL b J m hδ hs hχ' a := by
  refine IsWeakSol.dOp_eq hS hs ?_
  refine (isWeakSol_cut (b := b) hS hs hχ.smooth a.2).congr_ae (fun j => (val_cutL hs hχ a j).symm) fun j => ?_
  filter_upwards [val_cutL (m := m) (hδ := hδ) (b := b) hs hχ' a j] with x h
  rw [h, cutK, cutK, (hd x.1).deriv]

theorem isTest1_deriv_cut {β : ℝ → ℝ} (hβ : IsCutoff β) : IsTest1 (deriv β) := ⟨contDiff_deriv_cut hβ, 2, zero_le_two, fun _ h => deriv_cut_eq_zero hβ h⟩

theorem cutL_deriv_cut {β : ℝ → ℝ} (hβ : IsCutoff β) (a : kerLoops J S) : cutL b J m hδ hs (isTest1_deriv_cut hβ) a = kerL b J m hδ hs hβ a := rfl

/-- Sums of cut-off functions. -/
theorem cutL_add {χ'' : ℝ → ℝ} (hχ'' : IsTest1 χ'') (e : ∀ s, χ s + χ' s = χ'' s) (a : kerLoops J S) : cutL b J m hδ hs hχ a + cutL b J m hδ hs hχ' a = cutL b J m hδ hs hχ'' a := funext fun j => H.ext_ae (by
  rw [Pi.add_apply, map_add]
  filter_upwards [Lp.coeFn_add (valCLM m hδ (cutL b J m hδ hs hχ a j)) (valCLM m hδ (cutL b J m hδ hs hχ' a j)), val_cutL (m := m) (hδ := hδ) (b := b) hs hχ a j, val_cutL (m := m) (hδ := hδ) (b := b) hs hχ' a j,
    val_cutL (m := m) (hδ := hδ) (b := b) hs hχ'' a j] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4, cutK, cutK, cutK, ← e]; ring)

end SFT.Orientation
