import SFT.Building.EndParametrix
import SFT.Building.CRNodes
import SFT.Fredholm.PuncturedIndexExcision
import SFT.Fredholm.CoefficientLimit

/-!
# The operators on the cylinder in the splice of a surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The operators `D = ∂_s + J ∂_t + Z` from `H^{k+1,d}(ℝ × S¹, V)` to `H^{k,d}(ℝ × S¹, V)`, where `Z = S₀` for `s ≤ -1` and `Z = S` for `s ≥ 1`.

* `isCoef_of_ends`: a smooth function, periodic in `t`, which is constant for `s ≤ -L` and for `s ≥ L`, is a coefficient.
* `Mdl.capOp`: this operator; `Mdl.val_capOp`: its values; `Mdl.capOp_right`: for `s > 1` it is `∂_s + J ∂_t + S`.
* **`Mdl.exists_mulCut`**: the multiplication with such a function `c`; **`Mdl.isCompactOperator_mulCut`**: if `c = 0` for `s ≥ L`, then `D_{S} c - c D_{S'}` is compact, for two loops `S`, `S'`.
* **`Mdl.exists_compactLow`**: the inclusion `H^{k+1,d'} → H^{k,d}`, `d < d'`, is compact.
* **`Mdl.index_capOp`**: the index is a difference of Conley–Zehnder indices.
* **`Splice.ofPair`**: a splice of two spaces `X`, `Y` with `X₁ = X₃ = X` and `X₂ = X₀ = Y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Fredholm.SmLoop
open SFT.Node (isSymm_zero isLoopSmooth_zero eq_zero_of_mem_specSet)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. Splices of two spaces -/

/-- **A splice with `X₁ = X₃ = X` and `X₂ = X₀ = Y`**: `c` and `r` on `X`, `e` and `c'` on `Y`. -/
def Fredholm.Splice.ofPair {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (c : X →L[ℝ] X) (r : X →L[ℝ] Y) (e : Y →L[ℝ] X)
    (c' : Y →L[ℝ] Y) (h1 : ∀ x, c (c x) + e (r x) = x) (h2 : ∀ y, r (e y) + c' (c' y) = y) (h3 : ∀ y, c (e y) = e (c' y)) (h4 : ∀ x, r (c x) = c' (r x)) :
    Fredholm.Splice X Y X Y where
  c₁₃ := c
  s₂₃ := e
  s₁₀ := r
  c₂₀ := c'
  c₃₁ := c
  s₀₁ := e
  s₃₂ := r
  c₀₂ := c'
  one₁ := h1
  one₂ := h2
  one₃ := h1
  one₀ := h2
  comm₂₁ := h3
  comm₁₂ := h4
  comm₀₃ := h3
  comm₃₀ := h4

/-! ## 2. Coefficients -/

/-- **Smooth functions which are constant at both ends** are coefficients. -/
theorem isCoef_of_ends {f : ℝ × ℝ → ℝ} (hs : ContDiff ℝ ∞ f) (hp : ∀ s t, f (s, t + 1) = f (s, t)) {L a b : ℝ} (hm : ∀ p : ℝ × ℝ, p.1 < -L → f p = a)
    (hM : ∀ p : ℝ × ℝ, L < p.1 → f p = b) : IsCoef f := by
  have key : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g → (∀ s t, g (s, t + 1) = g (s, t)) → ∀ L : ℝ, (∀ p : ℝ × ℝ, L < |p.1| → g p = 0) → IsCoef g := fun g h1 h2 L h3 =>
    ⟨⟨h1, h2⟩, fun i j => by
      have hc : Continuous (pD i j g) := (contDiff_pD h1 i j).continuous
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-L) L ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
      refine ⟨max C 0, fun x => ?_⟩
      by_cases hx : L < |x.1|
      · rw [pD_eq_zero_of_isOpen (U := {y : ℝ × ℝ | L < |y.1|}) (isOpen_lt continuous_const continuous_fst.abs) h3 i j hx, abs_zero]
        exact le_max_right _ _
      · have hper : Function.Periodic (fun t => pD i j g (x.1, t)) 1 := fun t => pD_periodic h2 i j x.1 t
        obtain ⟨t, ht, e⟩ := hper.exists_mem_Ico₀ one_pos x.2
        have e' : pD i j g x = pD i j g (x.1, t) := e
        rw [e']
        exact (hC (x.1, t) ⟨abs_le.1 (not_lt.1 hx), ht.1, ht.2.le⟩).trans (le_max_left _ _)⟩
  have c1 := isCoef_of_s (mult_cutM isCutoff_stdCutoff (0 : ℝ))
  have c2 := isCoef_of_s (mult_cutP isCutoff_stdCutoff (0 : ℝ))
  have c3 := ((IsCoef.const a).mul c1).add ((IsCoef.const b).mul c2)
  have c4 := key (fun x => f x - (a * stdCutoff (0 + x.1) + b * stdCutoff (0 - x.1))) (hs.sub c3.smPer.1) (fun s t => by rw [hp]) (max L 1) fun p h => by
    rcases lt_abs.1 h with h1 | h1
    · rw [hM p ((le_max_left _ _).trans_lt h1), isCutoff_stdCutoff.zero_of_ge (by linarith [le_max_right L 1]), isCutoff_stdCutoff.one_of_le _ (by linarith [le_max_right L 1])]; ring
    · rw [hm p (by linarith [le_max_left L 1]), isCutoff_stdCutoff.one_of_le _ (by linarith [le_max_right L 1]), isCutoff_stdCutoff.zero_of_ge (by linarith [le_max_right L 1])]; ring
  have e : f = fun x => (a * stdCutoff (0 + x.1) + b * stdCutoff (0 - x.1)) + (f x - (a * stdCutoff (0 + x.1) + b * stdCutoff (0 - x.1))) := funext fun x => by ring
  rw [e]; exact c3.add c4

/-! ## 3. The operators -/

namespace Mdl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} {J₀ : ComplexStr V}

variable (V) in
/-- The loop `0`. -/
def zeroLoop : SmLoop V := ⟨0, isSymm_zero, isLoopSmooth_zero⟩

/-- **The operator `∂_s + J ∂_t + Z`** with `Z = 0` for `s ≤ -1` and `Z = S` for `s ≥ 1`. -/
def capOp (J₀ : ComplexStr V) (S : SmLoop V) (k : ℕ) (hd : 0 ≤ d) : Sp V (k + 1) hd →L[ℝ] Sp V k hd :=
  dOp k hd (matJ (bas V) J₀) (canZ (bas V) (zeroLoop V) S 0) (isCoef_canZ (zeroLoop V) S 0)

/-- `∂_s f + J ∂_t f + β(-s) S(t) f`. -/
def capFn (J₀ : ComplexStr V) (S : SmLoop V) (f : ℝ × ℝ → V) (p : ℝ × ℝ) : V :=
  fderiv ℝ f p (1, 0) + J₀.J (fderiv ℝ f p (0, 1)) + stdCutoff (0 - p.1) • S.1 (p.2 : S¹) (f p)

lemma ext_inner {v w : V} (h : ∀ i, ⟪bas V i, v⟫ = ⟪bas V i, w⟫) : v = w := by
  rw [← (bas V).sum_repr' v, ← (bas V).sum_repr' w]; simp only [h]

/-- **The values of the operator.** -/
theorem val_capOp (hk : 2 ≤ k) (S : SmLoop V) (u : Sp V (k + 1) hd) (p : ℝ × ℝ) :
    val hk (capOp J₀ S k hd u) p = capFn J₀ S (val (show 2 ≤ k + 1 by omega) u) p := by
  refine ext_inner fun i => ?_
  rw [inner_val, capOp, dOp_apply, tOp_apply, evC_add, evC_sum, (evC_deriv hk (u i) p).1]
  simp only [evC_add, evC_smul, evC_mulF, evC_lowH, (evC_deriv hk _ p).2]
  rw [capFn, inner_add_right, inner_add_right, inner_smul_right, inner_clm J₀.J, inner_clm (S.1 (p.2 : S¹)), inner_fderiv_val (by omega), add_assoc, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  have e : (zeroLoop V).1 (p.2 : S¹) (bas V l) = 0 := rfl
  rw [inner_fderiv_val (by omega), inner_val, matJ, canZ, matS, matS, e, inner_zero_right]; ring

/-- For `s > 1` the operator is `∂_s + J ∂_t + S`. -/
lemma capFn_right {Δ : ℝ} (S : SmLoop V) (f : ℝ × ℝ → V) {p : ℝ × ℝ} (hp : 1 < p.1) : capFn J₀ S f p = mfn J₀ S.1 Δ f p := by
  rw [capFn, mfn, kp_zero hp, isCutoff_stdCutoff.one_of_le _ (by linarith), one_smul, zero_smul, add_zero]

lemma capFn_zero (S : SmLoop V) {f : ℝ × ℝ → V} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] fun _ => 0) : capFn J₀ S f p = 0 := by
  rw [capFn, h.fderiv_eq, h.self_of_nhds]; simp

/-- **The multiplication with a coefficient.** -/
theorem exists_mulCut {c : ℝ × ℝ → ℝ} (hc : IsCoef c) (hk : 2 ≤ k) : ∃ M : Sp V k hd →L[ℝ] Sp V k hd, ∀ u p, val hk (M u) p = c p • val hk u p :=
  ⟨ContinuousLinearMap.pi fun i => (mulF k hd c hc).comp (ContinuousLinearMap.proj i), fun u p => ext_inner fun i => by
    rw [inner_val, inner_smul_right, inner_val]; exact evC_mulF hk hc (u i) p⟩

/-- **The inclusion of the next level is compact.** -/
theorem exists_compactLow (hk : 2 ≤ k) (h : d < d') : ∃ I : Sp V (k + 1) hd' →L[ℝ] Sp V k hd, IsCompactOperator I ∧
    ∀ u p, val hk (I u) p = val (show 2 ≤ k + 1 by omega) u p := by
  have h1 : ∀ i : Fin (finrank ℝ V), IsCompactOperator ((inclH hd hd' (Nat.le_succ k) h.le).comp (ContinuousLinearMap.proj i : Sp V (k + 1) hd' →L[ℝ] _)) := fun i =>
    (isCompactOperator_inclH hd hd' h).comp_clm _
  refine ⟨ContinuousLinearMap.pi fun i => (inclH hd hd' (Nat.le_succ k) h.le).comp (ContinuousLinearMap.proj i), ?_, fun u p => ?_⟩
  · choose K hK hK' using h1
    exact ⟨Set.univ.pi K, isCompact_univ_pi hK, mem_of_superset ((iInter_mem).2 hK') fun u hu i _ => mem_iInter.1 hu i⟩
  · rw [val_eq, val_eq]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • bas V i) (congrFun (evC_congr_val (u := inclH hd hd' (Nat.le_succ k) h.le (u i)) (v := u i) hk (by omega)
      (valCLM_inclH hd hd' (Nat.le_succ k) h.le (u i))) p)

/-- **The commutator on the cylinder**: `D_S c - c D_{S'}` is compact if `c = 0` for `s > L` and `c` is constant for `s < -L`. -/
theorem isCompactOperator_mulCut {c : ℝ × ℝ → ℝ} (hc : IsCoef c) (hk : 2 ≤ k) {L a : ℝ} (hm : ∀ p : ℝ × ℝ, p.1 < -L → c p = a) (hM : ∀ p : ℝ × ℝ, L < p.1 → c p = 0)
    (S S' : SmLoop V) {M₁ : Sp V (k + 1) hd →L[ℝ] Sp V (k + 1) hd} {M₀ : Sp V k hd →L[ℝ] Sp V k hd}
    (h₁ : ∀ u p, val (show 2 ≤ k + 1 by omega) (M₁ u) p = c p • val (show 2 ≤ k + 1 by omega) u p) (h₀ : ∀ u p, val hk (M₀ u) p = c p • val hk u p) :
    IsCompactOperator ((capOp J₀ S k hd).comp M₁ - M₀.comp (capOp J₀ S' k hd)) := by
  let N : ℝ × ℝ → V →L[ℝ] V := fun p => fderiv ℝ c p (1, 0) • ContinuousLinearMap.id ℝ V + fderiv ℝ c p (0, 1) • J₀.J +
    (c p * stdCutoff (0 - p.1)) • (S.1 (p.2 : S¹) - S'.1 (p.2 : S¹))
  let Z : Fin (finrank ℝ V) → Fin (finrank ℝ V) → ℝ × ℝ → ℝ := fun i l p => ⟪bas V i, N p (bas V l)⟫
  have hZ : IsCoefMat Z := fun i l => by
    have c2 := isCoef_of_s (mult_cutP isCutoff_stdCutoff (0 : ℝ))
    have h := ((hc.ds.mul (IsCoef.const ⟪bas V i, bas V l⟫)).add (hc.dt.mul (IsCoef.const ⟪bas V i, J₀.J (bas V l)⟫))).add
      ((hc.mul c2).mul ((isCoef_matS (b := bas V) S.2.2 i l).add ((IsCoef.const (-1)).mul (isCoef_matS (b := bas V) S'.2.2 i l))))
    refine cast (congrArg IsCoef (funext fun p => ?_)) h
    simp only [Z, N, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_sub_right, inner_smul_right, matS, Ds, Dt]
    ring
  have h0 : ∀ i l (p : ℝ × ℝ), max L 1 < |p.1| → Z i l p = 0 := fun i l p h => by
    rcases lt_abs.1 h with h1 | h1
    · have e : c =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (show L < p.1 from (le_max_left _ _).trans_lt h1)] with q hq using hM q hq
      simp only [Z, N, e.fderiv_eq, e.self_of_nhds]; simp
    · have h2 : p.1 < -L := by linarith [le_max_left L 1]
      have e : c =ᶠ[𝓝 p] fun _ => a := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h2] with q hq using hm q hq
      have e1 : stdCutoff (0 - p.1) = 0 := isCutoff_stdCutoff.zero_of_ge (by linarith [le_max_right L 1])
      simp only [Z, N, e.fderiv_eq, e1]; simp
  have key := isCompactOperator_mulMat_lowH hd hZ (k := k) h0
  refine cast (congrArg (fun T : Sp V (k + 1) hd →L[ℝ] Sp V k hd => IsCompactOperator T) (ContinuousLinearMap.ext fun u => val_injective hk fun p => ?_)) key
  have hv : DifferentiableAt ℝ (val (show 2 ≤ k + 1 by omega) u) p := (contDiff_val (by omega) u).differentiable one_ne_zero p
  have hcd : DifferentiableAt ℝ c p := hc.smPer.1.differentiable (by simp) p
  have e1 : ∀ w, fderiv ℝ (val (show 2 ≤ k + 1 by omega) (M₁ u)) p w = c p • fderiv ℝ (val (show 2 ≤ k + 1 by omega) u) p w + fderiv ℝ c p w • val (show 2 ≤ k + 1 by omega) u p := fun w => by
    rw [show val (show 2 ≤ k + 1 by omega) (M₁ u) = fun q => c q • val (show 2 ≤ k + 1 by omega) u q from funext (h₁ u), fderiv_fun_smul hcd hv]; rfl
  have e2 : val hk (((capOp J₀ S k hd).comp M₁ - M₀.comp (capOp J₀ S' k hd)) u) p = val hk (capOp J₀ S k hd (M₁ u)) p - val hk (M₀ (capOp J₀ S' k hd u)) p :=
    map_sub (valL hk p) _ _
  rw [e2, h₀, val_capOp, val_capOp, capFn, capFn, e1, e1, h₁]
  refine ext_inner fun i => ?_
  rw [inner_val]
  have e3 : c p • (fderiv ℝ (val (show 2 ≤ k + 1 by omega) u) p (1, 0)) + fderiv ℝ c p (1, 0) • val (show 2 ≤ k + 1 by omega) u p +
      J₀.J (c p • fderiv ℝ (val (show 2 ≤ k + 1 by omega) u) p (0, 1) + fderiv ℝ c p (0, 1) • val (show 2 ≤ k + 1 by omega) u p) +
      stdCutoff (0 - p.1) • S.1 (p.2 : S¹) (c p • val (show 2 ≤ k + 1 by omega) u p) -
      c p • (fderiv ℝ (val (show 2 ≤ k + 1 by omega) u) p (1, 0) + J₀.J (fderiv ℝ (val (show 2 ≤ k + 1 by omega) u) p (0, 1)) +
        stdCutoff (0 - p.1) • S'.1 (p.2 : S¹) (val (show 2 ≤ k + 1 by omega) u p)) = N p (val (show 2 ≤ k + 1 by omega) u p) := by
    simp only [N, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
    module
  rw [e3, inner_clm (N p), ContinuousLinearMap.comp_apply, mulMat_apply, evC_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [evC_mulF, inner_val]
    exact congrArg (Z i l p * ·) (evC_lowH hk (u l) p)

/-- **The index of the operator**: `μ(Φ_{S - ε}) - μ(Φ_{ε})`, if `-J ∂_t - S` has no eigenvalue in `(-Δ, 0)`, `Δ ≤ 2π`. -/
theorem index_capOp (S : SmLoop V) {Δ : ℝ} (hΔ : Δ ≤ 2 * Real.pi) (hg : ∀ μ ∈ specSet (SFT.Fredholm.asymOp J₀ S.1), μ ∉ Ioo (-Δ) 0) (h0 : 0 < d) (h1 : d < Δ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < Δ) :
    (capOp J₀ S k h0.le).IsFredholm ∧ ∃ (nm : ((zeroLoop V).shift ε).Nd J₀) (np : (S.shift (-ε)).Nd J₀),
      fredholmIndex (capOp J₀ S k h0.le) = (S.shift (-ε)).cz np - ((zeroLoop V).shift ε).cz nm := by
  have h := hasEnds_canZ (b := bas V) (zeroLoop V) S 0
  have g : GapEnds J₀ Δ (zeroLoop V).1 S.1 := ⟨isSymm_zero, S.2.1, isLoopSmooth_zero, S.2.2, fun μ hμ h => h.1.ne' (eq_zero_of_mem_specSet hμ (by
    rw [abs_of_pos h.1]; exact h.2.trans_le hΔ)), hg⟩
  exact ⟨(h.fredholm g k k h0 h1 h0 h1).1, index_eq_cz_of_gap h g k h0 h1 hε hε'⟩

end Mdl

end SFT
