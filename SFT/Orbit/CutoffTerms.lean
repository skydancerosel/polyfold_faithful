import GWMemoir.Trans257Shift
import SFT.Orbit.StepTerm

/-!
# The cut-off terms on the half-cylinders

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, the Fundamental
Lemma, (M4) and (M5) of §1.2, and the operator `β_{-2} · ⊕_a` of §2.

The spaces are `H^{ℓ,δ}(ℝ^± × S¹)`, with levels `H^{ℓ+m,δ_m}` (`GWMemoir.Neck.scHalfPosOff ℓ`,
`scHalfNegOff ℓ`), for every order `ℓ` (the sources use `ℓ = 3` and `ℓ = 2`), every increasing sequence
`δ` with `δ₀ ≥ 0`, and values in `ℝ^ι` for a finite index set `ι` (`vecSc ι`).  The gluing
parameter is `a = |a| e^{-2πiϑ}`, `R = φ(|a|) = e^{1/|a|} - e`.  For a cut-off `f`, constant outside a
compact set with `f(+∞) = 0` (`IsStep f c N`, `c = f(-∞)`), and for `a ≠ 0`:

* `cutPP f a h (s,t) = f(s - R/2) h(s,t)` on `ℝ⁺`, and `c h` at `a = 0`;
* `cutNN f a h (s',t') = f(-s' - R/2) h(s',t')` on `ℝ⁻`, and `c h` at `a = 0`;
* `cutPN f a h (s,t) = f(s - R/2) h(s - R, t - ϑ)`, from `ℝ⁻` to `ℝ⁺`, and `0` at `a = 0`;
* `cutNP f a h (s',t') = f(-s' - R/2) h(s' + R, t' + ϑ)`, from `ℝ⁺` to `ℝ⁻`, and `0` at `a = 0`.

The values are `cutPP_mk`, `cutNN_mk`, `cutPN_mk`, `cutNP_mk` on representatives, and
`cutPP_zero`, …, at `a = 0`.  In the last two `f` need not have compact support.

**Main results.** `isScFam_cutPP`, `isScFam_cutNN` (on `|a| < 1/2`), `isScFam_cutPN`,
`isScFam_cutNP` (on `|a| < stepRad N`): the four families are in the class `IsScFam n` for every `n`.
The maps `(a, h) ↦ T(a) h` are sc-smooth, `a = 0` included, for values in `ℝ^ι`
(`isScSmooth_cutPP`, …), and for the filtration shifted by one (`isScSmooth_shift`).

For the mixed terms the parameter is restricted to `|a| < stepRad N`, an explicit radius for which
`R/2 > N`: there `f(s - R/2) = 0` for `s ≥ R`, so that the product with `h(s - R, ·)`, `h` given on
`ℝ⁻`, is defined.  For `N ≤ 25` the disc `|a| < 1/4` is allowed (`ball_quarter_subset`).

The operator `β_{-2} · ⊕_a` is in `SFT.Orbit.CutoffGlue`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open GWMemoir GWMemoir.Neck
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace SFT

/-! ## 1. Operators which descend to restriction spaces -/

section Res

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `H^{ℓ,δ}(ℝ × S¹)`. -/
local notation "Cyl" => scCylOff ℓ δ h0 hmono

/-- The restriction to `I × S¹`. -/
def resQ (I : Set ℝ) (hI : MeasurableSet I) : ScOperator (Cyl) (scRestrOff ℓ δ h0 hmono I hI) where
  lvl m := ((Cyl).levelSub (vanishHOff ℓ δ h0 hmono I hI) m).mkQL
  incl_comm _ _ := rfl

lemma resQ_surjective (I : Set ℝ) (hI : MeasurableSet I) (m : ℕ) :
    Function.Surjective (resQ ℓ δ h0 hmono I hI m) := Submodule.mkQ_surjective _

variable {ℓ δ h0 hmono}

lemma resQ_eq_zero {I : Set ℝ} {hI : MeasurableSet I} {m : ℕ} {u : (Cyl) m} :
    resQ ℓ δ h0 hmono I hI m u = 0 ↔ Van I (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u) :=
  (Submodule.Quotient.mk_eq_zero _).trans memLo

/-- `T` maps the functions vanishing on `I × S¹` to functions vanishing on `J × S¹`. -/
def Keeps (T : ScOperator (Cyl) (Cyl)) (I J : Set ℝ) : Prop :=
  ∀ m (u : (Cyl) m), Van I (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u) →
    Van J (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (T m u))

open scoped Classical in
/-- **The operator induced on the restriction spaces**: `[u]_I ↦ [T u]_J`, if `T` preserves the
vanishing (and `0` otherwise). -/
def resOp (T : ScOperator (Cyl) (Cyl)) (I J : Set ℝ) (hI : MeasurableSet I)
    (hJ : MeasurableSet J) :
    ScOperator (scRestrOff ℓ δ h0 hmono I hI) (scRestrOff ℓ δ h0 hmono J hJ) :=
  if h : Keeps T I J then
    { lvl := fun m => ((Cyl).levelSub (vanishHOff ℓ δ h0 hmono I hI) m).liftQL
        ((resQ ℓ δ h0 hmono J hJ m).comp (T m)) fun u hu => resQ_eq_zero.2 (h m u (memLo.1 hu))
      incl_comm := fun m x => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
        exact congrArg (resQ ℓ δ h0 hmono J hJ m) (T.incl_comm m x) }
  else ScOperator.zeroOp _ _

lemma resOp_mk {T : ScOperator (Cyl) (Cyl)} {I J : Set ℝ} (h : Keeps T I J)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (m : ℕ) (u : (Cyl) m) :
    resOp T I J hI hJ m (resQ ℓ δ h0 hmono I hI m u) = resQ ℓ δ h0 hmono J hJ m (T m u) := by
  rw [resOp, dif_pos h]; rfl

variable (ℓ δ h0 hmono)

/-- Multiplication by `χ(s)`. -/
def mulSc {χ : ℝ → ℝ} (hχ : ∀ n, Mult n χ) : ScOperator (Cyl) (Cyl) :=
  ofValSc (fun m => mulHL χ (hχ (ℓ + m))) fun _ x y h => val_mulHL_eq χ _ _ x y h

variable {ℓ δ h0 hmono}

lemma mulSc_apply {χ : ℝ → ℝ} (hχ : ∀ n, Mult n χ) (m : ℕ) (u : (Cyl) m) :
    mulSc ℓ δ h0 hmono hχ m u = mulHL χ (hχ (ℓ + m)) u := rfl

/-- A multiplication preserves the vanishing on every `I × S¹`. -/
lemma keeps_mul {χ : ℝ → ℝ} (hχ : ∀ n, Mult n χ) (I : Set ℝ) :
    Keeps (mulSc ℓ δ h0 hmono hχ) I I :=
  fun _ _ hu => van_mulHL hu _ fun _ hs hs' => absurd hs hs'

/-- `u ↦ χ(s) u(s - e, t - θ)` maps functions vanishing on `I` to functions vanishing on `J`, if
`χ(s) = 0` for `s ∈ J` with `s - e ∉ I`. -/
lemma keeps_mul_shift {χ : ℝ → ℝ} (hχ : ∀ n, Mult n χ) (e : ℝ × ℝ) {I J : Set ℝ}
    (h : ∀ s ∈ J, s - e.1 ∉ I → χ s = 0) :
    Keeps ((mulSc ℓ δ h0 hmono hχ).comp (Trans257.tr257_shSc δ h0 hmono ℓ e)) I J :=
  fun _ _ hu => van_mulHL (I := {s | s - e.1 ∈ I}) (van_shH hu e.1 e.2 fun _ hs => hs) _
    fun s hs hs' => h s hs hs'

end Res

/-! ## 2. The discs of gluing parameters -/

/-- An explicit radius for which `R/2 > N`, `R = φ(|a|)`, and which is at most `1/2`. -/
def stepRad (N : ℝ) : ℝ := min (1 / 2) (1 / Real.log (2 * max N 0 + Real.exp 1))

lemma stepRad_log_pos (N : ℝ) : 1 ≤ Real.log (2 * max N 0 + Real.exp 1) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [le_max_right N 0]

lemma stepRad_pos (N : ℝ) : 0 < stepRad N :=
  lt_min (by norm_num) (one_div_pos.2 (by linarith [stepRad_log_pos N]))

lemma stepRad_le (N : ℝ) : stepRad N ≤ 1 / 2 := min_le_left _ _

/-- For `0 < |a| < stepRad N`, `N < R/2`. -/
lemma lt_half_glLength {N : ℝ} {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < stepRad N) :
    N < glLength a / 2 := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 : ‖a‖ < 1 / Real.log (2 * max N 0 + Real.exp 1) := h.trans_le (min_le_right _ _)
  have hl := stepRad_log_pos N
  have h2 : Real.log (2 * max N 0 + Real.exp 1) < 1 / ‖a‖ := by
    rw [lt_div_iff₀ (by linarith)] at h1
    rw [lt_div_iff₀ ha']; linarith
  have h3 := (Real.log_lt_iff_lt_exp (by positivity)).1 h2
  rw [one_div] at h3
  simp only [glLength, expProfile]
  linarith [le_max_left N 0]

/-- For `N ≤ 25` the disc `|a| < 1/4` is allowed. -/
lemma quarter_le_stepRad {N : ℝ} (hN : N ≤ 25) : 1 / 4 ≤ stepRad N := by
  refine le_min (by norm_num) ?_
  have hl := stepRad_log_pos N
  rw [div_le_div_iff₀ (by norm_num) (by linarith), one_mul, one_mul]
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : (2.718 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have h5 : max N 0 ≤ 25 := max_le hN (by norm_num)
  rw [h3]
  norm_num at h4 ⊢
  linarith

lemma ball_quarter_subset {N : ℝ} (hN : N ≤ 25) :
    Metric.ball (0 : ℂ) (1 / 4) ⊆ Metric.ball 0 (stepRad N) :=
  Metric.ball_subset_ball (quarter_le_stepRad hN)

lemma ballπ_id : ballπ (ContinuousLinearMap.id ℝ ℂ) = Metric.ball (0 : ℂ) (1 / 2) := by
  ext a; simp [ballπ]

lemma mem_omgA {a : ℂ} (ha : a ≠ 0) (h : a ∈ Metric.ball (0 : ℂ) (1 / 2)) : a ∈ omgA :=
  ⟨ha, by simpa using h⟩

/-! ## 3. The four families -/

section Fams

private lemma ite_lvl {X Y : ScBanach} {p : Prop} [Decidable p] {A B : ScOperator X Y} (h : ¬ p)
    (m : ℕ) (x : X m) : (if p then A else B : ScOperator X Y) m x = B m x := by rw [if_neg h]

private lemma ite_lvl' {X Y : ScBanach} {p : Prop} [Decidable p] {A B : ScOperator X Y} (h : p)
    (m : ℕ) (x : X m) : (if p then A else B : ScOperator X Y) m x = A m x := by rw [if_pos h]

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N)

local notation "Hp" => scHalfPosOff ℓ δ h0 hmono
local notation "Hn" => scHalfNegOff ℓ δ h0 hmono

/-- `(f(s - R/2) h)(s,t)` on `ℝ⁺ × S¹`, and `f(-∞) h` for `a = 0`. -/
def cutPP (a : ℂ) : ScOperator (Hp) (Hp) :=
  if a = 0 then smulSc c (ScOperator.id _) else
    resOp (mulSc ℓ δ h0 hmono (hf.mult_shift (glLength a / 2))) (Ioi 0) (Ioi 0)
      measurableSet_Ioi measurableSet_Ioi

/-- `(f(-s' - R/2) h)(s',t')` on `ℝ⁻ × S¹`, and `f(-∞) h` for `a = 0`. -/
def cutNN (a : ℂ) : ScOperator (Hn) (Hn) :=
  if a = 0 then smulSc c (ScOperator.id _) else
    resOp (mulSc ℓ δ h0 hmono (hf.mult_refl (glLength a / 2))) (Iio 0) (Iio 0)
      measurableSet_Iio measurableSet_Iio

/-- `f(s - R/2) h(s - R, t - ϑ)`, `h` on `ℝ⁻ × S¹`, and `0` for `a = 0`. -/
def cutPN (a : ℂ) : ScOperator (Hn) (Hp) :=
  if a = 0 then ScOperator.zeroOp _ _ else
    resOp ((mulSc ℓ δ h0 hmono (hf.mult_shift (glLength a / 2))).comp
      (Trans257.tr257_shSc δ h0 hmono ℓ (glLength a, glTwist a))) (Iio 0) (Ioi 0)
      measurableSet_Iio measurableSet_Ioi

/-- `f(-s' - R/2) h(s' + R, t' + ϑ)`, `h` on `ℝ⁺ × S¹`, and `0` for `a = 0`. -/
def cutNP (a : ℂ) : ScOperator (Hp) (Hn) :=
  if a = 0 then ScOperator.zeroOp _ _ else
    resOp ((mulSc ℓ δ h0 hmono (hf.mult_refl (glLength a / 2))).comp
      (Trans257.tr257_shSc δ h0 hmono ℓ (-glLength a, -glTwist a))) (Ioi 0) (Iio 0)
      measurableSet_Ioi measurableSet_Iio

variable {ℓ δ h0 hmono}

@[simp] lemma cutPP_zero (m : ℕ) (x : (Hp) m) : cutPP ℓ δ h0 hmono hf 0 m x = c • x :=
  ite_lvl' rfl m x
@[simp] lemma cutNN_zero (m : ℕ) (x : (Hn) m) : cutNN ℓ δ h0 hmono hf 0 m x = c • x :=
  ite_lvl' rfl m x
@[simp] lemma cutPN_zero (m : ℕ) (x : (Hn) m) : cutPN ℓ δ h0 hmono hf 0 m x = 0 :=
  ite_lvl' rfl m x
@[simp] lemma cutNP_zero (m : ℕ) (x : (Hp) m) : cutNP ℓ δ h0 hmono hf 0 m x = 0 :=
  ite_lvl' rfl m x

/-- The value: `[u] ↦ [f(· - R/2) u]`. -/
lemma cutPP_mk {a : ℂ} (ha : a ≠ 0) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    cutPP ℓ δ h0 hmono hf a m (qPo ℓ δ h0 hmono m u) =
      qPo ℓ δ h0 hmono m (mulHL _ (hf.mult_shift (glLength a / 2) (ℓ + m)) u) := by
  exact (ite_lvl ha m _).trans (resOp_mk (keeps_mul _ _) _ _ m u)

/-- The value: `[u] ↦ [f(-· - R/2) u]`. -/
lemma cutNN_mk {a : ℂ} (ha : a ≠ 0) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    cutNN ℓ δ h0 hmono hf a m (qNo ℓ δ h0 hmono m u) =
      qNo ℓ δ h0 hmono m (mulHL _ (hf.mult_refl (glLength a / 2) (ℓ + m)) u) := by
  exact (ite_lvl ha m _).trans (resOp_mk (keeps_mul _ _) _ _ m u)

/-- The value: `[u] ↦ [f(s - R/2) u(s - R, t - ϑ)]`. -/
lemma cutPN_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad N) (m : ℕ)
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    cutPN ℓ δ h0 hmono hf a m (qNo ℓ δ h0 hmono m u) =
      qPo ℓ δ h0 hmono m (mulHL _ (hf.mult_shift (glLength a / 2) (ℓ + m))
        (shH (glLength a) (glTwist a) u)) := by
  refine (ite_lvl ha m _).trans
    (resOp_mk (keeps_mul_shift _ _ fun s _ hs' => hf.right _ ?_) _ _ m u)
  have := lt_half_glLength ha ha'
  simp only [mem_Iio, not_lt] at hs'
  linarith

/-- The value: `[u] ↦ [f(-s' - R/2) u(s' + R, t' + ϑ)]`. -/
lemma cutNP_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad N) (m : ℕ)
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    cutNP ℓ δ h0 hmono hf a m (qPo ℓ δ h0 hmono m u) =
      qNo ℓ δ h0 hmono m (mulHL _ (hf.mult_refl (glLength a / 2) (ℓ + m))
        (shH (-glLength a) (-glTwist a) u)) := by
  refine (ite_lvl ha m _).trans
    (resOp_mk (keeps_mul_shift _ _ fun s _ hs' => hf.right _ ?_) _ _ m u)
  have := lt_half_glLength ha ha'
  simp only [mem_Ioi, not_lt] at hs'
  linarith

/-- The common argument: a family on the restriction spaces which is `c + ` an order-zero term on
representatives is in the class. -/
theorem isScFam_of_rep {I J : Set ℝ} {hI : MeasurableSet I} {hJ : MeasurableSet J}
    (t : Term0K δ h0 hmono (scCylOff ℓ δ h0 hmono) (scCylOff ℓ δ h0 hmono))
    (S₀ : ScOperator (scCylOff ℓ δ h0 hmono) (scRestrOff ℓ δ h0 hmono J hJ)) {r : ℝ}
    (hr : r ≤ 1 / 2)
    {T : ℂ → ScOperator (scRestrOff ℓ δ h0 hmono I hI) (scRestrOff ℓ δ h0 hmono J hJ)}
    (hT0 : ∀ m x, T 0 m (resQ ℓ δ h0 hmono I hI m x) = S₀ m x)
    (hT : ∀ a, a ≠ 0 → ‖a‖ < r → ∀ m x, T a m (resQ ℓ δ h0 hmono I hI m x) =
      resQ ℓ δ h0 hmono J hJ m (t.op (cc a) m x) + S₀ m x) (n : ℕ) :
    IsScFam n ℂ (scRestrOff ℓ δ h0 hmono I hI) (scRestrOff ℓ δ h0 hmono J hJ)
      (Metric.ball 0 r) T := by
  have h1 := (isScFam_fam0K t n).sandwich (resQ ℓ δ h0 hmono J hJ) (ScOperator.id _)
  rw [ballπ_id] at h1
  have h2 := (h1.add (isScFam_const n _ S₀)).mono (Metric.ball_subset_ball hr)
  refine IsScFam.descend Metric.isOpen_ball (resQ ℓ δ h0 hmono I hI)
    (resQ_surjective ℓ δ h0 hmono I hI) (fun a ha m x => ?_) h2
  rw [ScOperator.add_apply, ScOperator.comp_apply, ScOperator.comp_apply]
  rcases eq_or_ne a 0 with rfl | h
  · have h3 := fam0K_of_not t (show (0 : ℂ) ∉ omgA from fun h => h.1 rfl) m x
    rw [hT0]
    refine (zero_add _).symm.trans (congrArg (· + S₀ m x) ?_)
    exact ((congrArg (resQ ℓ δ h0 hmono J hJ m) h3).trans (map_zero _)).symm
  · have ha' : ‖a‖ < r := by simpa using ha
    rw [hT a h ha']
    simp only [fam0K, if_pos (mem_omgA h (Metric.ball_subset_ball hr ha))]
    rfl

/-- **(M4) on `ℝ⁺`**: `(a, h) ↦ f(· - R/2) h`, with `f(-∞) h` at `a = 0`. -/
theorem isScFam_cutPP (n : ℕ) :
    IsScFam n ℂ (Hp) (Hp) (Metric.ball 0 (1 / 2)) (cutPP ℓ δ h0 hmono hf) := by
  refine isScFam_of_rep (I := Ioi 0) (J := Ioi 0) (tAB ℓ δ h0 hmono hf)
    (smulSc c (resQ ℓ δ h0 hmono _ _)) le_rfl (fun m x => cutPP_zero hf m _)
    (fun a ha _ m (x : H (ℓ + m) (δ_nonneg δ h0 hmono m)) => (cutPP_mk hf ha m x).trans ?_) n
  have e := stK_AB hf (cc a) (hd := δ_nonneg δ h0 hmono m) (n := ℓ + m) x
  have e' : mulHL _ (hf.mult_shift (glLength a / 2) (ℓ + m)) x =
      stK (mulMidK _ hf.mult_sub) lA lB (ℓ + m) (δ_nonneg δ h0 hmono m) (cc a) x + c • x := by
    rw [e, sub_add_cancel]; rfl
  rw [e']; exact map_add (qPo ℓ δ h0 hmono m) _ _

/-- **(M4) on `ℝ⁻`**: `(a, h) ↦ f(-· - R/2) h`, with `f(-∞) h` at `a = 0`. -/
theorem isScFam_cutNN (n : ℕ) :
    IsScFam n ℂ (Hn) (Hn) (Metric.ball 0 (1 / 2)) (cutNN ℓ δ h0 hmono hf) := by
  refine isScFam_of_rep (I := Iio 0) (J := Iio 0) (tBA ℓ δ h0 hmono hf)
    (smulSc c (resQ ℓ δ h0 hmono _ _)) le_rfl (fun m x => cutNN_zero hf m _)
    (fun a ha _ m (x : H (ℓ + m) (δ_nonneg δ h0 hmono m)) => (cutNN_mk hf ha m x).trans ?_) n
  have e := stK_BA hf (cc a) (hd := δ_nonneg δ h0 hmono m) (n := ℓ + m) x
  have e' : mulHL _ (hf.mult_refl (glLength a / 2) (ℓ + m)) x =
      stK (mulMidK _ hf.mult_sub_neg) lB lA (ℓ + m) (δ_nonneg δ h0 hmono m) (cc a) x + c • x := by
    rw [e, sub_add_cancel]; rfl
  rw [e']; exact map_add (qNo ℓ δ h0 hmono m) _ _

/-- **(M5), from `ℝ⁻` to `ℝ⁺`**: `(a, h) ↦ f(s - R/2) h(s - R, t - ϑ)`, with `0` at `a = 0`; the
cut-off need not have compact support. -/
theorem isScFam_cutPN (n : ℕ) :
    IsScFam n ℂ (Hn) (Hp) (Metric.ball 0 (stepRad N)) (cutPN ℓ δ h0 hmono hf) := by
  refine isScFam_of_rep (I := Iio 0) (J := Ioi 0) (tAC ℓ δ h0 hmono hf)
    (ScOperator.zeroOp _ _) (stepRad_le N) (fun m x => cutPN_zero hf m _)
    (fun a ha ha' m (x : H (ℓ + m) (δ_nonneg δ h0 hmono m)) => (cutPN_mk hf ha ha' m x).trans ?_) n
  rw [show mulHL _ (hf.mult_shift (glLength a / 2) (ℓ + m)) (shH (glLength a) (glTwist a) x) = _
    from (stK_AC hf (cc a) (hd := δ_nonneg δ h0 hmono m) (n := ℓ + m) x).symm]
  exact (add_zero _).symm

/-- **(M5), from `ℝ⁺` to `ℝ⁻`**: `(a, h) ↦ f(-s' - R/2) h(s' + R, t' + ϑ)`, with `0` at `a = 0`. -/
theorem isScFam_cutNP (n : ℕ) :
    IsScFam n ℂ (Hp) (Hn) (Metric.ball 0 (stepRad N)) (cutNP ℓ δ h0 hmono hf) := by
  refine isScFam_of_rep (I := Ioi 0) (J := Iio 0) (tBD ℓ δ h0 hmono hf)
    (ScOperator.zeroOp _ _) (stepRad_le N) (fun m x => cutNP_zero hf m _)
    (fun a ha ha' m (x : H (ℓ + m) (δ_nonneg δ h0 hmono m)) => (cutNP_mk hf ha ha' m x).trans ?_) n
  rw [show mulHL _ (hf.mult_refl (glLength a / 2) (ℓ + m)) (shH (-glLength a) (-glTwist a) x) = _
    from (stK_BD hf (cc a) (hd := δ_nonneg δ h0 hmono m) (n := ℓ + m) x).symm]
  exact (add_zero _).symm

/-! ## 4. The sc-smooth maps, with values in `ℝ^ι` -/

variable (ι : Type) [Fintype ι]

/-- **(M4), `ℝ⁺`**: `(a, h) ↦ f(· - R/2) h` is sc-smooth on `{|a| < 1/2} ⊕ H^{ℓ,δ}(ℝ⁺ × S¹, ℝ^ι)`. -/
theorem isScSmooth_cutPP : IsScSmooth (famDom (vecSc ι (Hp)) (Metric.ball (0 : ℂ) (1 / 2)))
    (famMap fun a => vecOp (ι := ι) (cutPP ℓ δ h0 hmono hf a)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_vec (isScFam_cutPP hf n)

/-- **(M4), `ℝ⁻`**. -/
theorem isScSmooth_cutNN : IsScSmooth (famDom (vecSc ι (Hn)) (Metric.ball (0 : ℂ) (1 / 2)))
    (famMap fun a => vecOp (ι := ι) (cutNN ℓ δ h0 hmono hf a)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_vec (isScFam_cutNN hf n)

/-- **(M5), `ℝ⁻ → ℝ⁺`**. -/
theorem isScSmooth_cutPN : IsScSmooth (famDom (vecSc ι (Hn)) (Metric.ball (0 : ℂ) (stepRad N)))
    (famMap fun a => vecOp (ι := ι) (cutPN ℓ δ h0 hmono hf a)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_vec (isScFam_cutPN hf n)

/-- **(M5), `ℝ⁺ → ℝ⁻`**. -/
theorem isScSmooth_cutNP : IsScSmooth (famDom (vecSc ι (Hp)) (Metric.ball (0 : ℂ) (stepRad N)))
    (famMap fun a => vecOp (ι := ι) (cutNP ℓ δ h0 hmono hf a)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_vec (isScFam_cutNP hf n)

end Fams

/-- **The shifted filtration** (`i = 1` in the strong bundles): a family in the class for every `n`
also gives an sc-smooth map for the levels `X_{m+1}`, `Y_{m+1}`. -/
theorem isScSmooth_shift {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {X Y : ScBanach} {B : Set W} {T : W → ScOperator X Y} (hB : IsOpen B)
    (h : ∀ n, IsScFam n W X Y B T) :
    IsScSmooth (famDom X.shift B) (famMap fun a => (T a).shift) :=
  isScSmooth_famMap hB fun n => (h n).shift

end SFT
