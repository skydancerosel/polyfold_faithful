import SFT.Orientation.ModelBounds
import SFT.Orientation.NeckCutEnds
import SFT.Orientation.SplicingCompare
import SFT.Orientation.MarkerSign

/-!
# Changes of the values in a neck

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11 and §18.3.

The filled operator in a neck has its values in the pairs of forms. The projection `ρ` of the splicing and the operator `κ^` (glue, then cut off beyond the middle) have the same kernel, `κ^ ρ = κ^`, `ρ κ^ = ρ`. With `P = 1 - ρ`, `E = κ^ - ρ`: `P P = P`, `P E = E`, `E P = 0`, `E E = 0`.
So `a = 1 + c P + μ E` is invertible for `c > -1`, and it joins the identity to the change of the values in the filled operator. `P` is the identity on the ends beyond the middle; it is of order zero and not compact.

* **`ModelChange.values`**: if `κ` is a change of the model `D` of a neck and `a` an isomorphism of the values which sees only the neck, then `a (D + κ) - D` is a change of the model; the constant depends only on the bounds. Here `D + K = a (D + κ)`.
* `VMat`, `VMat.op`: matrices of functions of `s` which are zero before the neck, and their operators on pairs. `VMat.antiM`, `VMat.gaugeM`: `P` and `E` for a cut-off function `β`; `antiM_antiM`, `antiM_gaugeM`, `gaugeM_antiM`: the relations.
* `valOp`: the operator for a neck of the half length `R` with the twist `ϑ`; `exists_norm_valOp_le`: a bound independent of `R` and `ϑ`.
* `valOp_modL`, `valOp_col`: it sees the operator of the model only through the cut-off functions, and it does not see the columns.
* **`exists_modelChange_values`**: for `c, μ ∈ [0, 1]`, all twists `ϑ` and all `R ≥ 4` the operators `(1 + c P + μ E)(D + κ) - D` are changes of the model with one constant.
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

/-! ## 1. An isomorphism of the values after a change -/

section Abstract

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **An isomorphism `a = 1 + A` of the values after a change `κ` of the model**, `a⁻¹ = 1 + A'`: `K = a (D + κ) - D = A (D + κ) + κ` is a change of the model, and `D + K = a (D + κ)`. The operator `A` sees only the neck. -/
theorem ModelChange.values {D : (X × W) →L[ℝ] Y} {ψ : X →L[ℝ] X} {ψ' : Y →L[ℝ] Y} {M d m : ℝ} {κ : (X × W) →L[ℝ] Y} (hκ : ModelChange D ψ ψ' M κ) {A A' : Y →L[ℝ] Y} (h1 : ∀ y, A y + A' y + A (A' y) = 0) (h2 : ∀ y, A y + A' y + A' (A y) = 0)
    (hw : ∀ w, A (D (0, w)) = 0) (hr : ∀ x, A (D (ψ x, 0)) = A (D (x, 0))) (hl : ∀ y, ψ' (A y) = A y) (hr' : ∀ y, A (ψ' y) = A y) (hD : ‖D‖ ≤ d) (hA : ‖A‖ ≤ m) (hA' : ‖A'‖ ≤ m) :
    ModelChange D ψ ψ' (m * (d + M) + 2 * M + M * m + m) (A ∘L (D + κ) + κ) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans hκ.norm_K
  have m0 : 0 ≤ m := (norm_nonneg _).trans hA
  have d0 : 0 ≤ d := (norm_nonneg _).trans hD
  have hl' : ∀ y, ψ' (A' y) = A' y := fun y => by
    have e : A' y = -(A (y + A' y)) := by rw [map_add, eq_neg_iff_add_eq_zero, ← h1 y]; abel
    rw [e, map_neg, hl]
  have hr2 : ∀ y, A' (ψ' y) = A' y := fun y => by
    have e : ∀ z, A' z = -(A z + A' (A z)) := fun z => by rw [eq_neg_iff_add_eq_zero, ← h2 z]; abel
    rw [e, e y, hr']
  obtain ⟨G, g1, g2, g3⟩ := hκ.inv
  have hK : ∀ v, (A ∘L (D + κ) + κ) v = A (D v + κ v) + κ v := fun v => rfl
  refine ⟨fun v => ?_, fun v => ?_, ?_, G ∘L (ContinuousLinearMap.id ℝ Y + A'), fun v => ?_, fun f => ?_, ?_⟩
  · have e : D v = D (v.1, 0) + D (0, v.2) := by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hK, hK, hκ.right, e, map_add, map_add, map_add, hr, hw, add_zero]
  · rw [hK, map_add, hl, hκ.left]
  · have b1 : ‖A ∘L (D + κ)‖ ≤ m * (d + M) := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA ((norm_add_le _ _).trans (add_le_add hD hκ.norm_K)) (norm_nonneg _) m0)
    have := (norm_add_le (A ∘L (D + κ)) κ).trans (add_le_add b1 hκ.norm_K)
    nlinarith [mul_nonneg M0 m0]
  · change G (D v + (A (D v + κ v) + κ v) + A' (D v + (A (D v + κ v) + κ v))) = v
    have e2 : ∀ f c d : Y, d + c = f → d + (A f + c) + A' (d + (A f + c)) = f := fun f c d h => by
      have e1 : d + (A f + c) = f + A f := by rw [← h]; abel
      rw [e1, A'.map_add f (A f)]
      calc f + A f + (A' f + A' (A f)) = f + (A f + A' f + A' (A f)) := by abel
        _ = f := by rw [h2, add_zero]
    rw [e2 _ _ _ rfl]; exact g1 v
  · change D (G (f + A' f)) + (A (D (G (f + A' f)) + κ (G (f + A' f))) + κ (G (f + A' f))) = f
    rw [g2, add_left_comm, g2, map_add]
    calc A f + A (A' f) + (f + A' f) = f + (A f + A' f + A (A' f)) := by abel
      _ = f := by rw [h1, add_zero]
  · have e : ((A ∘L (D + κ) + κ) ∘L (G ∘L (ContinuousLinearMap.id ℝ Y + A'))) ∘L ψ' = -A' + (((κ ∘L G) ∘L ψ') + ((κ ∘L G) ∘L ψ') ∘L A') := by
      refine ContinuousLinearMap.ext fun y => ?_
      change A (D (G (ψ' y + A' (ψ' y))) + κ (G (ψ' y + A' (ψ' y)))) + κ (G (ψ' y + A' (ψ' y))) = -A' y + (κ (G (ψ' y)) + κ (G (ψ' (A' y))))
      rw [g2, hr2, hl', map_add, hr', map_add G, map_add κ]
      have e2 : A y + A (A' y) = -A' y := by rw [eq_neg_iff_add_eq_zero, ← h1 y]; abel
      rw [e2]
    rw [e]
    have b2 : ‖((κ ∘L G) ∘L ψ') ∘L A'‖ ≤ M * m := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul g3 hA' (norm_nonneg _) M0)
    have := (norm_add_le (-A') (((κ ∘L G) ∘L ψ') + ((κ ∘L G) ∘L ψ') ∘L A')).trans (add_le_add (norm_neg A' ▸ hA') ((norm_add_le _ _).trans (add_le_add g3 b2)))
    nlinarith [mul_nonneg m0 (add_nonneg d0 M0)]

end Abstract

/-! ## 2. Matrices of functions of `s` -/

/-- A smooth function which is constant near both ends is a multiplier. -/
theorem mult_of_const {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) {L a b : ℝ} (ha : ∀ s, s ≤ -L → f s = a) (hb : ∀ s, L ≤ s → f s = b) (l : ℕ) : Mult l f := by
  refine ⟨h, ?_⟩
  have hc : ∀ (c : ℝ) (i : ℕ) (s : ℝ), |iteratedDeriv i (fun _ : ℝ => c) s| ≤ |c| := fun c i s => by
    rcases i with _ | i
    · rw [iteratedDeriv_zero]
    · rw [iteratedDeriv_const]; simp
  have : ∀ i : ℕ, ∃ C, 0 ≤ C ∧ ∀ s, |iteratedDeriv i f s| ≤ C := fun i => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -L) (b := L)).exists_bound_of_continuousOn (h.continuous_iteratedDeriv i (by exact_mod_cast le_top)).continuousOn
    refine ⟨max C (|a| + |b|), le_max_of_le_right (by positivity), fun s => ?_⟩
    by_cases h1 : s < -L
    · have e : f =ᶠ[𝓝 s] fun _ => a := by filter_upwards [gt_mem_nhds h1] with t ht using ha t ht.le
      rw [e.iteratedDeriv_eq i]
      exact (hc a i s).trans ((le_add_of_nonneg_right (abs_nonneg b)).trans (le_max_right _ _))
    · by_cases h2 : L < s
      · have e : f =ᶠ[𝓝 s] fun _ => b := by filter_upwards [lt_mem_nhds h2] with t ht using hb t ht.le
        rw [e.iteratedDeriv_eq i]
        exact (hc b i s).trans ((le_add_of_nonneg_left (abs_nonneg a)).trans (le_max_right _ _))
      · exact ((Real.norm_eq_abs _).symm.le.trans (hC s ⟨not_lt.1 h1, not_lt.1 h2⟩)).trans (le_max_left _ _)
  choose C hC hC' using this
  exact ⟨∑ i ∈ Finset.range (l + 1), C i, fun i hi s => (hC' i s).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))⟩

/-- **A matrix of functions of `s` which is zero before the neck**: `(y₁, y₂) ↦ (p y₁ + q y₂, r y₁ + t y₂)`, `p = 0` for `s ≤ -3`, `t = 0` for `s ≥ 3`, `q = r = 0` for `|s| ≥ 3`. -/
structure VMat where
  p : ℝ → ℝ
  q : ℝ → ℝ
  r : ℝ → ℝ
  t : ℝ → ℝ
  mp : ∀ l, Mult l p
  mq : ∀ l, Mult l q
  mr : ∀ l, Mult l r
  mt : ∀ l, Mult l t
  zp : ∀ s, s ≤ -3 → p s = 0
  zq : ∀ s, 3 ≤ |s| → q s = 0
  zr : ∀ s, 3 ≤ |s| → r s = 0
  zt : ∀ s, 3 ≤ s → t s = 0

variable {n k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

variable (n k hδ) in
/-- The operator on pairs. -/
def VMat.op (M : VMat) : P n k hδ →L[ℝ] P n k hδ :=
  let p₁ := ContinuousLinearMap.fst ℝ (Fin n → H k hδ) (Fin n → H k hδ)
  let p₂ := ContinuousLinearMap.snd ℝ (Fin n → H k hδ) (Fin n → H k hδ)
  (cutN n k hδ M.p M.mp ∘L p₁ + cutN n k hδ M.q M.mq ∘L p₂).prod (cutN n k hδ M.r M.mr ∘L p₁ + cutN n k hδ M.t M.mt ∘L p₂)

theorem VMat.op_apply (M : VMat) (y : P n k hδ) : M.op n k hδ y = (cutN n k hδ M.p M.mp y.1 + cutN n k hδ M.q M.mq y.2, cutN n k hδ M.r M.mr y.1 + cutN n k hδ M.t M.mt y.2) := rfl

/-- `f (g u) + f' (g' u) = q u` for functions with `f g + f' g' = q`. -/
theorem cutN_cutN_add {f g f' g' q : ℝ → ℝ} (hf : ∀ l, Mult l f) (hg : ∀ l, Mult l g) (hf' : ∀ l, Mult l f') (hg' : ∀ l, Mult l g') (hq : ∀ l, Mult l q) (e : ∀ s, f s * g s + f' s * g' s = q s) (u : Fin n → H k hδ) :
    cutN n k hδ f hf (cutN n k hδ g hg u) + cutN n k hδ f' hf' (cutN n k hδ g' hg' u) = cutN n k hδ q hq u := funext fun i => H.ext_ae (by
  rw [Pi.add_apply, map_add]
  simp only [cutN_apply]
  filter_upwards [val_mulF (isCoef_of_s hf) (mulF k hδ _ (isCoef_of_s hg) (u i)), val_mulF (isCoef_of_s hg) (u i), val_mulF (isCoef_of_s hf') (mulF k hδ _ (isCoef_of_s hg') (u i)), val_mulF (isCoef_of_s hg') (u i), val_mulF (isCoef_of_s hq) (u i),
    Lp.coeFn_add (valCLM k hδ (mulF k hδ _ (isCoef_of_s hf) (mulF k hδ _ (isCoef_of_s hg) (u i)))) (valCLM k hδ (mulF k hδ _ (isCoef_of_s hf') (mulF k hδ _ (isCoef_of_s hg') (u i))))] with x h1 h2 h3 h4 h5 h6
  rw [h6, Pi.add_apply, h1, h2, h3, h4, h5, ← e]; ring)

/-- `M N = K` for the matrices of functions. -/
structure VMat.IsMul (M N K : VMat) : Prop where
  p : ∀ s, M.p s * N.p s + M.q s * N.r s = K.p s
  q : ∀ s, M.p s * N.q s + M.q s * N.t s = K.q s
  r : ∀ s, M.r s * N.p s + M.t s * N.r s = K.r s
  t : ∀ s, M.r s * N.q s + M.t s * N.t s = K.t s

/-- The product of the operators is the operator of the product. -/
theorem VMat.IsMul.op {M N K : VMat} (h : VMat.IsMul M N K) (y : P n k hδ) : M.op n k hδ (N.op n k hδ y) = K.op n k hδ y := by
  rw [VMat.op_apply, VMat.op_apply, VMat.op_apply]
  refine Prod.ext ?_ ?_
  · change cutN n k hδ M.p M.mp (_ + _) + cutN n k hδ M.q M.mq (_ + _) = _ + _
    rw [map_add, map_add, add_add_add_comm, cutN_cutN_add M.mp N.mp M.mq N.mr K.mp h.p, cutN_cutN_add M.mp N.mq M.mq N.mt K.mq h.q]
  · change cutN n k hδ M.r M.mr (_ + _) + cutN n k hδ M.t M.mt (_ + _) = _ + _
    rw [map_add, map_add, add_add_add_comm, cutN_cutN_add M.mr N.mp M.mt N.mr K.mr h.r, cutN_cutN_add M.mr N.mq M.mt N.mt K.mt h.t]

/-- The matrix `0`. -/
def VMat.zero : VMat where
  p := fun _ => 0
  q := fun _ => 0
  r := fun _ => 0
  t := fun _ => 0
  mp := mult_of_const contDiff_const (L := 0) (fun _ _ => rfl) fun _ _ => rfl
  mq := mult_of_const contDiff_const (L := 0) (fun _ _ => rfl) fun _ _ => rfl
  mr := mult_of_const contDiff_const (L := 0) (fun _ _ => rfl) fun _ _ => rfl
  mt := mult_of_const contDiff_const (L := 0) (fun _ _ => rfl) fun _ _ => rfl
  zp := fun _ _ => rfl
  zq := fun _ _ => rfl
  zr := fun _ _ => rfl
  zt := fun _ _ => rfl

theorem cutN_zero' (hz : ∀ l, Mult l fun _ : ℝ => (0 : ℝ)) (u : Fin n → H k hδ) : cutN n k hδ (fun _ => 0) hz u = 0 := funext fun i => H.ext_ae (by
  rw [cutN_apply, Pi.zero_apply, map_zero]
  filter_upwards [val_mulF (isCoef_of_s hz) (u i), Lp.coeFn_zero ℝ 2 CylinderSobolev.cyl] with x h1 h2
  rw [h1, h2, zero_mul]; rfl)

theorem VMat.op_zero (y : P n k hδ) : VMat.zero.op n k hδ y = 0 := by
  rw [VMat.op_apply]
  exact Prod.ext ((congrArg₂ (· + ·) (cutN_zero' _ _) (cutN_zero' _ _)).trans (add_zero _)) ((congrArg₂ (· + ·) (cutN_zero' _ _) (cutN_zero' _ _)).trans (add_zero _))

/-! ## 3. The matrices of the splicing -/

section Splicing

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `Δ = β² + (1 - β)²`. -/
def cutDet (β : ℝ → ℝ) (s : ℝ) : ℝ := β s * β s + (1 - β s) * (1 - β s)

theorem cutDet_pos (β : ℝ → ℝ) (s : ℝ) : 0 < cutDet β s := by
  rw [cutDet]; nlinarith [sq_nonneg (β s), sq_nonneg (1 - β s), sq_nonneg (1 - 2 * β s)]

include hβ in
theorem contDiff_cutDet : ContDiff ℝ ∞ (cutDet β) := (hβ.smooth.mul hβ.smooth).add ((contDiff_const.sub hβ.smooth).mul (contDiff_const.sub hβ.smooth))

/-- **`P = 1 - ρ`**, the matrix `Δ⁻¹ ((1 - β)², -β(1 - β); -β(1 - β), β²)`: the projection to the anti-glued part. -/
def antiM (hβ : IsCutoff β) : VMat where
  p := fun s => (1 - β s) * (1 - β s) / cutDet β s
  q := fun s => -(β s * (1 - β s)) / cutDet β s
  r := fun s => -(β s * (1 - β s)) / cutDet β s
  t := fun s => β s * β s / cutDet β s
  mp := mult_of_const (((contDiff_const.sub hβ.smooth).mul (contDiff_const.sub hβ.smooth)).div (contDiff_cutDet hβ) fun s => (cutDet_pos β s).ne') (L := 1) (a := 0) (b := 1) (fun s hs => by rw [hβ.one_of_le s hs]; simp) fun s hs => by rw [cutDet, hβ.zero_of_ge hs]; norm_num
  mq := mult_of_const ((hβ.smooth.mul (contDiff_const.sub hβ.smooth)).neg.div (contDiff_cutDet hβ) fun s => (cutDet_pos β s).ne') (L := 1) (a := 0) (b := 0) (fun s hs => by rw [hβ.one_of_le s hs]; simp) fun s hs => by rw [hβ.zero_of_ge hs]; simp
  mr := mult_of_const ((hβ.smooth.mul (contDiff_const.sub hβ.smooth)).neg.div (contDiff_cutDet hβ) fun s => (cutDet_pos β s).ne') (L := 1) (a := 0) (b := 0) (fun s hs => by rw [hβ.one_of_le s hs]; simp) fun s hs => by rw [hβ.zero_of_ge hs]; simp
  mt := mult_of_const ((hβ.smooth.mul hβ.smooth).div (contDiff_cutDet hβ) fun s => (cutDet_pos β s).ne') (L := 1) (a := 1) (b := 0) (fun s hs => by rw [cutDet, hβ.one_of_le s hs]; norm_num) fun s hs => by rw [hβ.zero_of_ge hs]; simp
  zp := fun s hs => by rw [hβ.one_of_le s (by linarith)]; simp
  zq := fun s hs => by
    rcases le_abs.1 hs with h | h
    · rw [hβ.zero_of_ge (by linarith)]; simp
    · rw [hβ.one_of_le s (by linarith)]; simp
  zr := fun s hs => by
    rcases le_abs.1 hs with h | h
    · rw [hβ.zero_of_ge (by linarith)]; simp
    · rw [hβ.one_of_le s (by linarith)]; simp
  zt := fun s hs => by rw [hβ.zero_of_ge (by linarith)]; simp

include hβ in
/-- `β(s - 2) β(s) = β(s)`. -/
theorem cut_shift_mul (s : ℝ) : β (s - 2) * β s = β s := by
  rcases le_total s 1 with h | h
  · rw [hβ.one_of_le (s - 2) (by linarith), one_mul]
  · rw [hβ.zero_of_ge h, mul_zero]

include hβ in
/-- `β(-s - 2) (1 - β(s)) = 1 - β(s)`. -/
theorem cut_shift_mul' (s : ℝ) : β (-s - 2) * (1 - β s) = 1 - β s := by
  rcases le_total s (-1) with h | h
  · rw [hβ.one_of_le s h, sub_self, mul_zero]
  · rw [hβ.one_of_le (-s - 2) (by linarith), one_mul]

/-- **`E = κ^ - ρ`**, `κ^ = (β(s - 2)β, β(s - 2)(1 - β); β(-s - 2)β, β(-s - 2)(1 - β))`: glue, then cut off beyond the middle. -/
def gaugeM (hβ : IsCutoff β) : VMat :=
  have c₁ : ContDiff ℝ ∞ fun s => β (s - 2) := hβ.smooth.comp (contDiff_id.sub contDiff_const)
  have c₂ : ContDiff ℝ ∞ fun s => β (-s - 2) := hβ.smooth.comp (contDiff_id.neg.sub contDiff_const)
  have c₃ : ContDiff ℝ ∞ fun s => 1 - β s := contDiff_const.sub hβ.smooth
  have l₁ : ∀ s, s ≤ -3 → β s = 1 ∧ β (-s - 2) = 0 := fun s hs => ⟨hβ.one_of_le s (by linarith), hβ.zero_of_ge (by linarith)⟩
  have l₂ : ∀ s, s ≤ -3 → β (s - 2) = 1 := fun s hs => hβ.one_of_le _ (by linarith)
  have r₁ : ∀ s, 3 ≤ s → β s = 0 ∧ β (s - 2) = 0 := fun s hs => ⟨hβ.zero_of_ge (by linarith), hβ.zero_of_ge (by linarith)⟩
  have r₂ : ∀ s, 3 ≤ s → β (-s - 2) = 1 := fun s hs => hβ.one_of_le _ (by linarith)
  have hp : ∀ s, 3 ≤ |s| → β (s - 2) * β s - β s * β s / cutDet β s = 0 := fun s hs => by
    rcases le_abs.1 hs with h | h
    · rw [(r₁ s h).1]; simp
    · rw [cutDet, (l₁ s (by linarith)).1, l₂ s (by linarith)]; norm_num
  have hq : ∀ s, 3 ≤ |s| → β (s - 2) * (1 - β s) - β s * (1 - β s) / cutDet β s = 0 := fun s hs => by
    rcases le_abs.1 hs with h | h
    · rw [(r₁ s h).1, (r₁ s h).2]; simp
    · rw [(l₁ s (by linarith)).1]; simp
  have hr : ∀ s, 3 ≤ |s| → β (-s - 2) * β s - β s * (1 - β s) / cutDet β s = 0 := fun s hs => by
    rcases le_abs.1 hs with h | h
    · rw [(r₁ s h).1]; simp
    · rw [(l₁ s (by linarith)).1, (l₁ s (by linarith)).2]; simp
  have ht : ∀ s, 3 ≤ |s| → β (-s - 2) * (1 - β s) - (1 - β s) * (1 - β s) / cutDet β s = 0 := fun s hs => by
    rcases le_abs.1 hs with h | h
    · rw [cutDet, (r₁ s h).1, r₂ s h]; norm_num
    · rw [(l₁ s (by linarith)).1]; simp
  have nr : ∀ {s : ℝ}, s ≤ -3 → 3 ≤ |s| := fun h => le_abs.2 (Or.inr (by linarith))
  have nl : ∀ {s : ℝ}, 3 ≤ s → 3 ≤ |s| := fun h => le_abs.2 (Or.inl h)
  { p := fun s => β (s - 2) * β s - β s * β s / cutDet β s
    q := fun s => β (s - 2) * (1 - β s) - β s * (1 - β s) / cutDet β s
    r := fun s => β (-s - 2) * β s - β s * (1 - β s) / cutDet β s
    t := fun s => β (-s - 2) * (1 - β s) - (1 - β s) * (1 - β s) / cutDet β s
    mp := mult_of_const ((c₁.mul hβ.smooth).sub ((hβ.smooth.mul hβ.smooth).div (contDiff_cutDet hβ) fun s => (cutDet_pos β s).ne')) (fun s hs => hp s (nr hs)) fun s hs => hp s (nl hs)
    mq := mult_of_const ((c₁.mul c₃).sub ((hβ.smooth.mul c₃).div (contDiff_cutDet hβ) fun s => (cutDet_pos β s).ne')) (fun s hs => hq s (nr hs)) fun s hs => hq s (nl hs)
    mr := mult_of_const ((c₂.mul hβ.smooth).sub ((hβ.smooth.mul c₃).div (contDiff_cutDet hβ) fun s => (cutDet_pos β s).ne')) (fun s hs => hr s (nr hs)) fun s hs => hr s (nl hs)
    mt := mult_of_const ((c₂.mul c₃).sub ((c₃.mul c₃).div (contDiff_cutDet hβ) fun s => (cutDet_pos β s).ne')) (fun s hs => ht s (nr hs)) fun s hs => ht s (nl hs)
    zp := fun s hs => hp s (nr hs)
    zq := hq
    zr := hr
    zt := fun s hs => ht s (nl hs) }

/-- `P P = P`. -/
theorem antiM_antiM : VMat.IsMul (antiM hβ) (antiM hβ) (antiM hβ) := by
  have h : ∀ s, cutDet β s ≠ 0 := fun s => (cutDet_pos β s).ne'
  constructor <;> intro s <;> have := h s <;> simp only [antiM] <;> field_simp <;> rw [cutDet] <;> ring

/-- `P E = E`. -/
theorem antiM_gaugeM : VMat.IsMul (antiM hβ) (gaugeM hβ) (gaugeM hβ) := by
  have h : ∀ s, cutDet β s ≠ 0 := fun s => (cutDet_pos β s).ne'
  have a := cut_shift_mul hβ
  have b := cut_shift_mul' hβ
  constructor <;> intro s <;> have h0 := h s <;> have h1 := a s <;> have h2 := b s <;> simp only [antiM, gaugeM] <;> field_simp <;> rw [cutDet] <;> generalize β (s - 2) = x at * <;> generalize β (-s - 2) = y at * <;> generalize β s = z at *
  · linear_combination (-(z * z * (z * z + (1 - z) * (1 - z)))) * h1 - z * z * (z * z + (1 - z) * (1 - z)) * h2
  · linear_combination (-(z * (1 - z) * (z * z + (1 - z) * (1 - z)))) * h1 - z * (1 - z) * (z * z + (1 - z) * (1 - z)) * h2
  · linear_combination (-(z * (1 - z) * (z * z + (1 - z) * (1 - z)))) * h1 - z * (1 - z) * (z * z + (1 - z) * (1 - z)) * h2
  · linear_combination (-((1 - z) * (1 - z) * (z * z + (1 - z) * (1 - z)))) * h1 - (1 - z) * (1 - z) * (z * z + (1 - z) * (1 - z)) * h2

/-- `E P = 0`. -/
theorem gaugeM_antiM : VMat.IsMul (gaugeM hβ) (antiM hβ) VMat.zero := by
  have h : ∀ s, cutDet β s ≠ 0 := fun s => (cutDet_pos β s).ne'
  constructor <;> intro s <;> have := h s <;> simp only [antiM, gaugeM, VMat.zero] <;> field_simp <;> ring

/-- `E E = 0`. -/
theorem gaugeM_gaugeM (y : P n k hδ) : (gaugeM hβ).op n k hδ ((gaugeM hβ).op n k hδ y) = 0 := by
  rw [← (antiM_gaugeM hβ).op y, (gaugeM_antiM hβ).op, VMat.op_zero]

end Splicing

/-! ## 4. The operators in a neck -/

section Neck

variable (n k hδ) in
/-- The rotation of the second map of a pair by `ϑ`. -/
def twL (ϑ : ℝ) : P n k hδ →L[ℝ] P n k hδ := (ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.pi fun i => (shH 0 ϑ).comp (ContinuousLinearMap.proj i))

theorem twL_apply (ϑ : ℝ) (y : P n k hδ) : twL n k hδ ϑ y = (y.1, rotV n k hδ ϑ y.2) := rfl

theorem rotV_rotV (a b : ℝ) (u : Fin n → H k hδ) : rotV n k hδ a (rotV n k hδ b u) = rotV n k hδ (a + b) u := funext fun i => by
  change shH 0 a (shH 0 b (u i)) = shH 0 (a + b) (u i)
  rw [shH_comp_shH, add_zero]

theorem rotV_zero (u : Fin n → H k hδ) : rotV n k hδ 0 u = u := funext fun i => shH_zero_zero (u i)

theorem twL_twL_neg (ϑ : ℝ) (y : P n k hδ) : twL n k hδ ϑ (twL n k hδ (-ϑ) y) = y := by
  rw [twL_apply, twL_apply]
  exact Prod.ext rfl ((rotV_rotV _ _ _).trans (by rw [add_neg_cancel, rotV_zero]))

theorem twL_neg_twL (ϑ : ℝ) (y : P n k hδ) : twL n k hδ (-ϑ) (twL n k hδ ϑ y) = y := by
  have := twL_twL_neg (-ϑ) y
  rwa [neg_neg] at this

/-- The rotations are bounded independently of `ϑ`. -/
theorem norm_twL_le (ϑ : ℝ) : ‖twL n k hδ ϑ‖ ≤ 1 + Fintype.card (idx k) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have h1 : ‖y.1‖ ≤ (1 + Fintype.card (idx k)) * ‖y‖ := (norm_fst_le y).trans (le_mul_of_one_le_left (norm_nonneg _) (by have : (0 : ℝ) ≤ Fintype.card (idx k) := Nat.cast_nonneg _; linarith))
  have h2 : ‖rotV n k hδ ϑ y.2‖ ≤ (1 + Fintype.card (idx k)) * ‖y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h3 := norm_shH_le (k := k) (hd := hδ) 0 ϑ (y.2 i)
    rw [abs_zero, mul_zero, Real.exp_zero, mul_one] at h3
    exact h3.trans (mul_le_mul (by linarith) ((norm_le_pi_norm y.2 i).trans (norm_snd_le y)) (norm_nonneg _) (by positivity))
  exact max_le h1 h2

/-- Rotations and multiplications by functions of `s` commute. -/
theorem cutN_rotV {f : ℝ → ℝ} (hf : ∀ l, Mult l f) (ϑ : ℝ) (u : Fin n → H k hδ) : cutN n k hδ f hf (rotV n k hδ ϑ u) = rotV n k hδ ϑ (cutN n k hδ f hf u) := funext fun i =>
  (shH_mulF_rot (isCoef_of_s hf) (isCoef_of_s hf) ϑ (fun _ _ => rfl) (u i)).symm

theorem twL_cutM {a : ℝ} {χ₁ χ₂ : ℝ → ℝ} (hχ : IsEndCut a χ₁ χ₂) (ϑ : ℝ) (y : P n k hδ) : twL n k hδ ϑ (cutM n k hδ hχ y) = cutM n k hδ hχ (twL n k hδ ϑ y) := Prod.ext rfl (cutN_rotV hχ.mult₂ ϑ y.2).symm

variable (n k hδ) in
/-- The operator with the twist `ϑ` in the coordinates of the middle. -/
def twOp (M : VMat) (ϑ : ℝ) : P n k hδ →L[ℝ] P n k hδ := twL n k hδ (-ϑ) ∘L M.op n k hδ ∘L twL n k hδ ϑ

theorem twOp_apply (M : VMat) (ϑ : ℝ) (y : P n k hδ) : twOp n k hδ M ϑ y = twL n k hδ (-ϑ) (M.op n k hδ (twL n k hδ ϑ y)) := rfl

variable (n k hδ) in
/-- **The operator of a matrix in the neck of half length `R` with the twist `ϑ`**, in the coordinates of the ends. -/
def valOp (M : VMat) (R ϑ : ℝ) : P n k hδ →L[ℝ] P n k hδ := loc R (twOp n k hδ M ϑ)

theorem valOp_apply (M : VMat) (R ϑ : ℝ) (y : P n k hδ) : valOp n k hδ M R ϑ y = (B n k hδ R).symm (twOp n k hδ M ϑ (B n k hδ R y)) := rfl

/-- Products of matrices. -/
theorem VMat.IsMul.valOp {M N K : VMat} (h : VMat.IsMul M N K) (R ϑ : ℝ) (y : P n k hδ) : valOp n k hδ M R ϑ (valOp n k hδ N R ϑ y) = valOp n k hδ K R ϑ y := by
  rw [valOp_apply, valOp_apply, valOp_apply, ContinuousLinearEquiv.apply_symm_apply, twOp_apply, twOp_apply, twOp_apply, twL_twL_neg, h.op]

theorem valOp_zero (R ϑ : ℝ) (y : P n k hδ) : valOp n k hδ VMat.zero R ϑ y = 0 := by rw [valOp_apply, twOp_apply, VMat.op_zero, map_zero, map_zero]

/-- A matrix sees only the ends beyond the middle, where the cut-off functions are `1`. -/
theorem VMat.op_cutM (M : VMat) (y : P n k hδ) : M.op n k hδ (cutM n k hδ isEndCut_endCut y) = M.op n k hδ y ∧ cutM n k hδ isEndCut_endCut (M.op n k hδ y) = M.op n k hδ y := by
  have a1 : ∀ s, M.p s * endCut₁ s = M.p s := fun s => by
    rcases le_total s (-3) with h | h
    · rw [M.zp s h, zero_mul]
    · rw [endCut₁_one (by linarith), mul_one]
  have a2 : ∀ {f : ℝ → ℝ}, (∀ s, 3 ≤ |s| → f s = 0) → (∀ s, f s * endCut₁ s = f s) ∧ ∀ s, f s * endCut₂ s = f s := fun {f} hf => ⟨fun s => by
    rcases le_total 3 |s| with h | h
    · rw [hf s h, zero_mul]
    · rw [endCut₁_one (by linarith [(abs_le.1 h).1]), mul_one], fun s => by
    rcases le_total 3 |s| with h | h
    · rw [hf s h, zero_mul]
    · rw [endCut₂_one (by linarith [(abs_le.1 h).2]), mul_one]⟩
  have a3 : ∀ s, M.t s * endCut₂ s = M.t s := fun s => by
    rcases le_total 3 s with h | h
    · rw [M.zt s h, zero_mul]
    · rw [endCut₂_one (by linarith), mul_one]
  have e₁ := isEndCut_endCut.mult₁
  have e₂ := isEndCut_endCut.mult₂
  constructor
  · rw [VMat.op_apply, VMat.op_apply]
    exact Prod.ext (congrArg₂ (· + ·) (cutN_cutN M.mp e₁ M.mp a1 y.1) (cutN_cutN M.mq e₂ M.mq (a2 M.zq).2 y.2)) (congrArg₂ (· + ·) (cutN_cutN M.mr e₁ M.mr (a2 M.zr).1 y.1) (cutN_cutN M.mt e₂ M.mt a3 y.2))
  · rw [VMat.op_apply]
    exact Prod.ext ((map_add (cutN n k hδ endCut₁ e₁) _ _).trans (congrArg₂ (· + ·) (cutN_cutN e₁ M.mp M.mp (fun s => by rw [mul_comm, a1]) y.1) (cutN_cutN e₁ M.mq M.mq (fun s => by rw [mul_comm, (a2 M.zq).1]) y.2)))
      ((map_add (cutN n k hδ endCut₂ e₂) _ _).trans (congrArg₂ (· + ·) (cutN_cutN e₂ M.mr M.mr (fun s => by rw [mul_comm, (a2 M.zr).2]) y.1) (cutN_cutN e₂ M.mt M.mt (fun s => by rw [mul_comm, a3]) y.2)))

theorem twOp_cutM (M : VMat) (ϑ : ℝ) (y : P n k hδ) : twOp n k hδ M ϑ (cutM n k hδ isEndCut_endCut y) = twOp n k hδ M ϑ y ∧ cutM n k hδ isEndCut_endCut (twOp n k hδ M ϑ y) = twOp n k hδ M ϑ y := by
  constructor
  · rw [twOp_apply, twL_cutM, (M.op_cutM _).1]; rfl
  · rw [twOp_apply, ← twL_cutM, (M.op_cutM _).2]

/-- **The operator sees only the neck.** -/
theorem valOp_cutE (M : VMat) (R ϑ : ℝ) (y : P n k hδ) : valOp n k hδ M R ϑ (cutE n k hδ isEndCut_endCut R y) = valOp n k hδ M R ϑ y ∧ cutE n k hδ isEndCut_endCut R (valOp n k hδ M R ϑ y) = valOp n k hδ M R ϑ y := by
  constructor
  · rw [valOp_apply, cutE, loc_apply, ContinuousLinearEquiv.apply_symm_apply, (twOp_cutM M ϑ _).1]; rfl
  · rw [valOp_apply, cutE, loc_apply, ContinuousLinearEquiv.apply_symm_apply, (twOp_cutM M ϑ _).2]

variable (n k hδ) in
/-- **A bound which does not depend on the length of the neck and on the twist.** -/
theorem exists_norm_valOp_le (M : VMat) : ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → ∀ ϑ, ‖valOp n k hδ M R ϑ‖ ≤ C := by
  obtain ⟨C, hC, hC'⟩ := norm_loc_cut_le n k hδ isEndCut_endCut k
  set T : ℝ := 1 + Fintype.card (idx k) with hT
  have T0 : 0 ≤ T := by positivity
  refine ⟨C * (T * (‖M.op n k hδ‖ * T)), by positivity, fun R hR ϑ => ?_⟩
  have e : twOp n k hδ M ϑ ∘L cutM n k hδ isEndCut_endCut = twOp n k hδ M ϑ := ContinuousLinearMap.ext fun y => (twOp_cutM M ϑ y).1
  have h1 := hC' (twOp n k hδ M ϑ) R hR
  rw [e] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_twL_le _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (norm_twL_le _) (norm_nonneg _))) (norm_nonneg _) T0)

/-! ## 5. The operator of the model -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

/-- A function of `s` before a first order operator does not see a cut-off function which is `1` on its support. -/
theorem cutN_dOp_cutN {J' : Fin n → Fin n → ℝ} {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) {f χ q : ℝ → ℝ} (hf : ∀ l, Mult l f) (hχ : ∀ l, Mult l χ) (hq : ∀ l, Mult l q) (hd : ∀ s, HasDerivAt χ (q s) s) (e : ∀ s, f s * χ s = f s) (e' : ∀ s, f s * q s = 0)
    (u : Fin n → H (k + 1) hδ) : cutN n k hδ f hf (dOp k hδ J' Z hZ (cutN n (k + 1) hδ χ hχ u)) = cutN n k hδ f hf (dOp k hδ J' Z hZ u) := by
  rw [dOp_cut hχ hq hd hZ hZ (fun i l x => by rw [sub_self, mul_zero]) u, map_add, cutN_cutN hf hχ hf e, cutN_cutN hf hq VMat.zero.mp e']
  exact (congrArg (_ + ·) (cutN_zero' _ _)).trans (add_zero _)

theorem mult_deriv_endCut₁ (l : ℕ) : Mult l (deriv endCut₁) := by
  have hs : ContDiff ℝ ∞ endCut₁ := (isEndCut_endCut.mult₁ 0).smooth
  refine mult_of_const (contDiff_infty_iff_deriv.1 hs).2 (L := 7) (a := 0) (b := 0) (fun s h => ?_) (fun s h => ?_) l
  · have : endCut₁ =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [gt_mem_nhds (show s < -6 by linarith)] with t ht using isEndCut_endCut.zero₁ t ht
    rw [this.deriv_eq, deriv_const]
  · have : endCut₁ =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [lt_mem_nhds (show -4 < s by linarith)] with t ht using endCut₁_one ht.le
    rw [this.deriv_eq, deriv_const]

theorem mult_deriv_endCut₂ (l : ℕ) : Mult l (deriv endCut₂) := by
  have hs : ContDiff ℝ ∞ endCut₂ := (isEndCut_endCut.mult₂ 0).smooth
  refine mult_of_const (contDiff_infty_iff_deriv.1 hs).2 (L := 7) (a := 0) (b := 0) (fun s h => ?_) (fun s h => ?_) l
  · have : endCut₂ =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [gt_mem_nhds (show s < 4 by linarith)] with t ht using endCut₂_one ht.le
    rw [this.deriv_eq, deriv_const]
  · have : endCut₂ =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [lt_mem_nhds (show 6 < s by linarith)] with t ht using isEndCut_endCut.zero₂ t ht
    rw [this.deriv_eq, deriv_const]

theorem hasDerivAt_of_mult {χ : ℝ → ℝ} (h : ∀ l, Mult l χ) (s : ℝ) : HasDerivAt χ (deriv χ s) s := ((h 0).smooth.differentiable (by simp) s).hasDerivAt

/-- For functions which vanish for `s ≤ -3`. -/
theorem cutN_dOp_endCut₁ {J' : Fin n → Fin n → ℝ} {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) {f : ℝ → ℝ} (hf : ∀ l, Mult l f) (h0 : ∀ s, s ≤ -3 → f s = 0) (u : Fin n → H (k + 1) hδ) :
    cutN n k hδ f hf (dOp k hδ J' Z hZ (cutN n (k + 1) hδ endCut₁ isEndCut_endCut.mult₁ u)) = cutN n k hδ f hf (dOp k hδ J' Z hZ u) := by
  refine cutN_dOp_cutN hZ hf isEndCut_endCut.mult₁ mult_deriv_endCut₁ (hasDerivAt_of_mult isEndCut_endCut.mult₁) (fun s => ?_) (fun s => ?_) u
  · rcases le_total s (-3) with h | h
    · rw [h0 s h, zero_mul]
    · rw [endCut₁_one (by linarith), mul_one]
  · rcases le_total s (-3) with h | h
    · rw [h0 s h, zero_mul]
    · have : endCut₁ =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [lt_mem_nhds (show -4 < s by linarith)] with t ht using endCut₁_one ht.le
      rw [this.deriv_eq, deriv_const, mul_zero]

/-- For functions which vanish for `s ≥ 3`. -/
theorem cutN_dOp_endCut₂ {J' : Fin n → Fin n → ℝ} {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) {f : ℝ → ℝ} (hf : ∀ l, Mult l f) (h0 : ∀ s, 3 ≤ s → f s = 0) (u : Fin n → H (k + 1) hδ) :
    cutN n k hδ f hf (dOp k hδ J' Z hZ (cutN n (k + 1) hδ endCut₂ isEndCut_endCut.mult₂ u)) = cutN n k hδ f hf (dOp k hδ J' Z hZ u) := by
  refine cutN_dOp_cutN hZ hf isEndCut_endCut.mult₂ mult_deriv_endCut₂ (hasDerivAt_of_mult isEndCut_endCut.mult₂) (fun s => ?_) (fun s => ?_) u
  · rcases le_total 3 s with h | h
    · rw [h0 s h, zero_mul]
    · rw [endCut₂_one (by linarith), mul_one]
  · rcases le_total 3 s with h | h
    · rw [h0 s h, zero_mul]
    · have : endCut₂ =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [gt_mem_nhds (show s < 4 by linarith)] with t ht using endCut₂_one ht.le
      rw [this.deriv_eq, deriv_const, mul_zero]

variable [FiniteDimensional ℝ (kerLoops J S)] (hs : IsLoopSmooth S) (hS : IsSymm S)

theorem test_deriv_shift (c : ℝ) : IsTest1 fun s => deriv stdCutoff (s - c) := isTest1_of (L := |c| + 1) ((contDiff_infty_iff_deriv.1 isCutoff_stdCutoff.smooth).2.comp (contDiff_id.sub contDiff_const)) fun s h => deriv_zero' (by
  have := abs_sub_abs_le_abs_sub s c
  linarith)

/-- `f(s) · β'(s - c) a(t) = 0` if `f` vanishes for `|s - c| ≤ 1`. -/
theorem cutN_shN_kerL {f : ℝ → ℝ} (hf : ∀ l, Mult l f) {c : ℝ} (e : ∀ s, |s - c| ≤ 1 → f s = 0) (a : kerLoops J S) : cutN n k hδ f hf (shN n k hδ c (kerL b J k hδ hs isCutoff_stdCutoff a)) = 0 := by
  rw [← cutL_deriv_cut hs isCutoff_stdCutoff a, shN_cutL hs (isTest1_deriv_cut isCutoff_stdCutoff) (test_deriv_shift c) c (fun _ => rfl) a]
  refine cutN_cutL_zero hs hf (test_deriv_shift c) (fun s => ?_) a
  rcases le_or_gt |s - c| 1 with h | h
  · rw [e s h, zero_mul]
  · rw [deriv_zero' h, mul_zero]

/-- **The operator does not see the columns**, which have their support before the neck. -/
theorem valOp_col (M : VMat) {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ) (w : kerLoops J S × kerLoops J S) : valOp n k hδ M R ϑ (modL (J := J) b k hδ hS hs (0, w)) = 0 := by
  have e1 : modL (J := J) b k hδ hS hs (0, w) = (kerL b J k hδ hs isCutoff_stdCutoff w.1, kerL b J k hδ hs isCutoff_stdCutoff w.2) := by
    rw [modL_apply]
    refine Prod.ext ?_ ?_
    · refine (dOpC_apply hS hs isCutoff_stdCutoff _).trans ?_
      exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
    · refine (dOpC_apply hS hs isCutoff_stdCutoff _).trans ?_
      exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  have h₁ : ∀ s : ℝ, |s - -R| ≤ 1 → s ≤ -3 := fun s h => by linarith [(abs_le.1 h).2]
  have h₂ : ∀ s : ℝ, |s - R| ≤ 1 → 3 ≤ s := fun s h => by linarith [(abs_le.1 h).1]
  have z₁ : ∀ {f : ℝ → ℝ} (hf : ∀ l, Mult l f), (∀ s, s ≤ -3 → f s = 0) → cutN n k hδ f hf (shN n k hδ (-R) (kerL b J k hδ hs isCutoff_stdCutoff w.1)) = 0 := fun hf h => cutN_shN_kerL hs hf (fun s hs' => h s (h₁ s hs')) _
  have z₂ : ∀ {f : ℝ → ℝ} (hf : ∀ l, Mult l f), (∀ s, 3 ≤ s → f s = 0) → cutN n k hδ f hf (rotV n k hδ ϑ (shN n k hδ R (kerL b J k hδ hs isCutoff_stdCutoff w.2))) = 0 := fun hf h => by
    rw [cutN_rotV, cutN_shN_kerL hs hf (fun s hs' => h s (h₂ s hs'))]
    exact funext fun i => map_zero (shH 0 ϑ)
  have h3 : twOp n k hδ M ϑ (B n k hδ R (modL (J := J) b k hδ hS hs (0, w))) = 0 := by
    rw [e1, twOp_apply, B_apply]
    refine (congrArg (twL n k hδ (-ϑ)) (?_ : _ = (0 : P n k hδ))).trans (map_zero _)
    rw [twL_apply, VMat.op_apply]
    refine Prod.ext ?_ ?_
    · exact (congrArg₂ (· + ·) (z₁ M.mp M.zp) (z₂ M.mq fun s h => M.zq s (h.trans (le_abs_self s)))).trans (add_zero _)
    · exact (congrArg₂ (· + ·) (z₁ M.mr fun s h => M.zr s (by have := neg_le_abs s; linarith)) (z₂ M.mt M.zt)).trans (add_zero _)
  rw [valOp_apply, h3, map_zero]

/-- **The operator sees the operator of the model only through the cut-off functions.** -/
theorem valOp_modL (M : VMat) (R ϑ : ℝ) (x : P n (k + 1) hδ) : valOp n k hδ M R ϑ (modL (J := J) b k hδ hS hs (cutE n (k + 1) hδ isEndCut_endCut R x, 0)) = valOp n k hδ M R ϑ (modL (J := J) b k hδ hS hs (x, 0)) := by
  set D := dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) with hD
  have e1 : ∀ y : P n (k + 1) hδ, B n k hδ R (modL (J := J) b k hδ hS hs (y, 0)) = (D (shN n (k + 1) hδ (-R) y.1), D (shN n (k + 1) hδ R y.2)) := fun y => by
    have e2 : modL (J := J) b k hδ hS hs (y, 0) = (D y.1, D y.2) := by
      rw [modL_apply]
      refine Prod.ext ?_ ?_
      · refine (dOpC_apply hS hs isCutoff_stdCutoff _).trans ?_
        exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)
      · refine (dOpC_apply hS hs isCutoff_stdCutoff _).trans ?_
        exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)
    rw [e2, B_apply]
    exact Prod.ext (shN_dOp (-R) (isCoef_matS hs) y.1) (shN_dOp R (isCoef_matS hs) y.2)
  have e3 : B n (k + 1) hδ R (cutE n (k + 1) hδ isEndCut_endCut R x) = cutM n (k + 1) hδ isEndCut_endCut (B n (k + 1) hδ R x) := by rw [cutE, loc_apply, ContinuousLinearEquiv.apply_symm_apply]
  have e4 : shN n (k + 1) hδ (-R) (cutE n (k + 1) hδ isEndCut_endCut R x).1 = cutN n (k + 1) hδ endCut₁ isEndCut_endCut.mult₁ (shN n (k + 1) hδ (-R) x.1) := congrArg Prod.fst e3
  have e5 : shN n (k + 1) hδ R (cutE n (k + 1) hδ isEndCut_endCut R x).2 = cutN n (k + 1) hδ endCut₂ isEndCut_endCut.mult₂ (shN n (k + 1) hδ R x.2) := congrArg Prod.snd e3
  rw [valOp_apply, valOp_apply, e1, e1, e4, e5, twOp_apply, twOp_apply, twL_apply, twL_apply, VMat.op_apply, VMat.op_apply]
  have c₁ : ∀ {f : ℝ → ℝ} (hf : ∀ l, Mult l f), (∀ s, s ≤ -3 → f s = 0) → ∀ u, cutN n k hδ f hf (D (cutN n (k + 1) hδ endCut₁ isEndCut_endCut.mult₁ u)) = cutN n k hδ f hf (D u) := fun hf h u => cutN_dOp_endCut₁ (isCoef_matS hs) hf h u
  have c₂ : ∀ {f : ℝ → ℝ} (hf : ∀ l, Mult l f), (∀ s, 3 ≤ s → f s = 0) → ∀ u, cutN n k hδ f hf (rotV n k hδ ϑ (D (cutN n (k + 1) hδ endCut₂ isEndCut_endCut.mult₂ u))) = cutN n k hδ f hf (rotV n k hδ ϑ (D u)) := fun hf h u => by
    rw [cutN_rotV, cutN_rotV, cutN_dOp_endCut₂ (isCoef_matS hs) hf h u]
  dsimp only
  rw [c₁ M.mp M.zp, c₁ M.mr fun s h => M.zr s (by have := neg_le_abs s; linarith), c₂ M.mq fun s h => M.zq s (h.trans (le_abs_self s)), c₂ M.mt M.zt]
  rfl

/-! ## 6. The path of the changes -/

/-- `c P + μ E` in the neck of half length `R` with the twist `ϑ`. -/
def pathOp (n k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ c μ : ℝ) : P n k hδ →L[ℝ] P n k hδ := c • valOp n k hδ (antiM hβ) R ϑ + μ • valOp n k hδ (gaugeM hβ) R ϑ

theorem pathOp_apply {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ c μ : ℝ) (y : P n k hδ) : pathOp n k hδ hβ R ϑ c μ y = c • valOp n k hδ (antiM hβ) R ϑ y + μ • valOp n k hδ (gaugeM hβ) R ϑ y := rfl

/-- The product of two operators of the path. -/
theorem pathOp_pathOp {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ c μ c' μ' : ℝ) (y : P n k hδ) : pathOp n k hδ hβ R ϑ c μ (pathOp n k hδ hβ R ϑ c' μ' y) = pathOp n k hδ hβ R ϑ (c * c') (c * μ') y := by
  have e1 := (antiM_antiM hβ).valOp (n := n) (k := k) (hδ := hδ) R ϑ y
  have e2 := (antiM_gaugeM hβ).valOp (n := n) (k := k) (hδ := hδ) R ϑ y
  have e3 := (gaugeM_antiM hβ).valOp (n := n) (k := k) (hδ := hδ) R ϑ y
  have e4 : valOp n k hδ (gaugeM hβ) R ϑ (valOp n k hδ (gaugeM hβ) R ϑ y) = 0 := by
    rw [← (antiM_gaugeM hβ).valOp R ϑ y, (gaugeM_antiM hβ).valOp R ϑ, valOp_zero]
  rw [valOp_zero] at e3
  simp only [pathOp_apply, map_add, map_smul, e1, e2, e3, e4, smul_zero, add_zero, smul_smul]
  rw [mul_comm c' c, mul_comm μ' c]

/-- **`1 + c P + μ E` is invertible for `c > -1`**, with the inverse `1 - c/(1 + c) P - μ/(1 + c) E`. -/
theorem pathOp_inv {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) {c μ : ℝ} (hc : 0 < 1 + c) (y : P n k hδ) :
    pathOp n k hδ hβ R ϑ c μ y + pathOp n k hδ hβ R ϑ (-(c / (1 + c))) (-(μ / (1 + c))) y + pathOp n k hδ hβ R ϑ c μ (pathOp n k hδ hβ R ϑ (-(c / (1 + c))) (-(μ / (1 + c))) y) = 0 ∧
    pathOp n k hδ hβ R ϑ c μ y + pathOp n k hδ hβ R ϑ (-(c / (1 + c))) (-(μ / (1 + c))) y + pathOp n k hδ hβ R ϑ (-(c / (1 + c))) (-(μ / (1 + c))) (pathOp n k hδ hβ R ϑ c μ y) = 0 := by
  have h := hc.ne'
  have key : ∀ (p e : P n k hδ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ), a₁ + a₂ + a₃ = 0 → b₁ + b₂ + b₃ = 0 → a₁ • p + b₁ • e + (a₂ • p + b₂ • e) + (a₃ • p + b₃ • e) = 0 := fun p e a₁ b₁ a₂ b₂ a₃ b₃ ha hb => by
    have : a₁ • p + b₁ • e + (a₂ • p + b₂ • e) + (a₃ • p + b₃ • e) = (a₁ + a₂ + a₃) • p + (b₁ + b₂ + b₃) • e := by module
    rw [this, ha, hb, zero_smul, zero_smul, add_zero]
  constructor
  · rw [pathOp_pathOp]
    exact key _ _ _ _ _ _ _ _ (by field_simp; ring) (by field_simp; ring)
  · rw [pathOp_pathOp]
    exact key _ _ _ _ _ _ _ _ (by field_simp; ring) (by field_simp; ring)

/-- **The changes on the path are changes of the model with one constant.** `κ` is a change of the model with the constant `M`, for example the operator `N` of the neck of half length `R` (`isNeckModel_cut`). For all `R ≥ 4`, all twists `ϑ` and `c, μ ∈ [0, 1]`:
`K = (1 + c P + μ E)(D + κ) - D` is a change of the model. It is equal to `κ` for `c = μ = 0`; for `c = μ = 1` the values are those of the filled operator. -/
theorem exists_modelChange_values {β : ℝ → ℝ} (hβ : IsCutoff β) (M : ℝ) : ∃ M' : ℝ, 0 ≤ M' ∧ ∀ R, 4 ≤ R → ∀ (ϑ : ℝ) (κ : (P n (k + 1) hδ × (kerLoops J S × kerLoops J S)) →L[ℝ] P n k hδ),
    ModelChange (modL (J := J) b k hδ hS hs) (cutE n (k + 1) hδ isEndCut_endCut R) (cutE n k hδ isEndCut_endCut R) M κ → ∀ c ∈ Icc (0 : ℝ) 1, ∀ μ ∈ Icc (0 : ℝ) 1,
      ModelChange (modL (J := J) b k hδ hS hs) (cutE n (k + 1) hδ isEndCut_endCut R) (cutE n k hδ isEndCut_endCut R) M' (pathOp n k hδ hβ R ϑ c μ ∘L (modL (J := J) b k hδ hS hs + κ) + κ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_valOp_le n k hδ (antiM hβ)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_valOp_le n k hδ (gaugeM hβ)
  set m := C₁ + C₂
  set D := modL (J := J) b k hδ hS hs with hD
  have hb : ∀ R, 0 ≤ R → ∀ ϑ c μ : ℝ, |c| ≤ 1 → |μ| ≤ 1 → ‖pathOp n k hδ hβ R ϑ c μ‖ ≤ m := fun R hR ϑ c μ hc hμ => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_smul_le _ _).trans ((mul_le_mul hc (h₁ R hR ϑ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    · exact (norm_smul_le _ _).trans ((mul_le_mul hμ (h₂ R hR ϑ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine ⟨max 0 (m * (‖D‖ + M) + 2 * M + M * m + m), le_max_left _ _, fun R hR ϑ κ hκ c hc μ hμ => ModelChange.mono ?_ (le_max_right _ _)⟩
  have hR0 : 0 ≤ R := by linarith
  have c0 : 0 < 1 + c := by linarith [hc.1]
  have hq : ∀ x ∈ Icc (0 : ℝ) 1, |-(x / (1 + c))| ≤ 1 := fun x hx => by
    rw [abs_neg, abs_of_nonneg (div_nonneg hx.1 c0.le), div_le_one c0]; linarith [hx.2, hc.1]
  refine hκ.values (A' := pathOp n k hδ hβ R ϑ (-(c / (1 + c))) (-(μ / (1 + c)))) (fun y => (pathOp_inv hβ R ϑ c0 y).1) (fun y => (pathOp_inv hβ R ϑ c0 y).2) (fun w => ?_) (fun x => ?_) (fun y => ?_) (fun y => ?_) le_rfl
    (hb R hR0 ϑ c μ (abs_le.2 ⟨by linarith [hc.1], hc.2⟩) (abs_le.2 ⟨by linarith [hμ.1], hμ.2⟩)) (hb R hR0 ϑ _ _ (hq c hc) (hq μ hμ))
  · rw [pathOp_apply, valOp_col hs hS _ hR, valOp_col hs hS _ hR, smul_zero, smul_zero, add_zero]
  · rw [pathOp_apply, pathOp_apply, valOp_modL hs hS, valOp_modL hs hS]
  · rw [pathOp_apply, map_add, map_smul, map_smul, (valOp_cutE _ R ϑ y).2, (valOp_cutE _ R ϑ y).2]
  · rw [pathOp_apply, pathOp_apply, (valOp_cutE _ R ϑ y).1, (valOp_cutE _ R ϑ y).1]

/-- The path is continuous for the norm. -/
theorem continuous_path_values {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (D κ : Z →L[ℝ] P n k hδ) : Continuous fun q : ℝ × ℝ => pathOp n k hδ hβ R ϑ q.1 q.2 ∘L (D + κ) + κ :=
  ((((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)).clm_comp continuous_const).add continuous_const)

end Neck

end SFT.Orientation
