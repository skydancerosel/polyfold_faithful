import SFT.Orbit.LoopTrace
import SFT.Orbit.CutoffGlue

/-!
# The trace on the middle circle, and the averages

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, §1.2, (M1), (M2), and
§3.3.  The gluing parameter is `a = |a| e^{-2πiϑ}`, `R = φ(|a|)`; the half-cylinders carry the spaces
`H^{ℓ,δ}(ℝ^± × S¹)`, `ℓ ≥ 2`, with levels `H^{ℓ+m,δ_m}`.

* `trX a h = h(R/2, ·)` for `h` on `ℝ⁺ × S¹`, and `trY a h = h(-R/2, · - ϑ)` for `h` on `ℝ⁻ × S¹`, with
  values in `C(S¹)` (`loopSc`, levels `C^m(S¹)`), and `0` at `a = 0`.  The values are
  `trX_coe`, `trY_coe`, for the continuous representative of `h`.
* **`isScFam_trX`, `isScFam_trY`**: these families are in the class `IsScFam n` on `|a| < 1/2` for every
  `n`; `isScSmooth_trX`, `isScSmooth_trY`: the maps `(a, h) ↦ h(R/2, ·)` and
  `(a, h) ↦ h(-R/2, · - ϑ)` are sc-smooth, for values in `ℝ^ι`.
* `avX`, `avY`: the averages `∮ h(R/2, t) dt`, `∮ h(-R/2, t) dt` of (M2), `0` at `a = 0`, with
  `isScSmooth_avX`, `isScSmooth_avY`.  Only `δ₀ ≥ 0` is used here.
* `asympOp`: the asymptotic constant of (M1), a continuous linear map.
* `midLoop_eq_trX`: the middle loop is the trace of `½ g(s - R/2)(h^x + h^y(s - R, t - ϑ))`, `g(0) = 1`.
* `midLoop`: the middle loop `½ (h^x(R/2, t) + h^y(-R/2, t - ϑ))` of a pair, and
  **`isScSmooth_loop_functional`**: for a function `G(w, e)`, smooth on an open subset of
  `W × C⁰(S¹, ℝ^ι)` with `W` and the target finite dimensional, and sc-smooth `α`, `e`, the map
  `x ↦ G(α x, e x)` is sc-smooth.  This is the form used for the average `A_Φ`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open GWMemoir GWMemoir.Neck
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace SFT

/-! ## 1. Operators from the restriction spaces to another space -/

section Quot

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Y : ScBanach}

/-- `T` vanishes on the functions vanishing on `I × S¹`. -/
def Kills (T : ScOperator (scCylOff ℓ δ h0 hmono) Y) (I : Set ℝ) : Prop :=
  ∀ m (u : (scCylOff ℓ δ h0 hmono) m), Van I (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u) → T m u = 0

open scoped Classical in
/-- The operator `[u]_I ↦ T u`, if `T` vanishes on the functions vanishing on `I × S¹` (and `0`
otherwise). -/
def quotOp (T : ScOperator (scCylOff ℓ δ h0 hmono) Y) (I : Set ℝ) (hI : MeasurableSet I) :
    ScOperator (scRestrOff ℓ δ h0 hmono I hI) Y :=
  if h : Kills T I then
    { lvl := fun m => ((scCylOff ℓ δ h0 hmono).levelSub (vanishHOff ℓ δ h0 hmono I hI) m).liftQL
        (T m) fun u hu => h m u (memLo.1 hu)
      incl_comm := fun m x => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
        exact T.incl_comm m x }
  else ScOperator.zeroOp _ _

lemma quotOp_mk {T : ScOperator (scCylOff ℓ δ h0 hmono) Y} {I : Set ℝ} (h : Kills T I)
    (hI : MeasurableSet I) (m : ℕ) (u : (scCylOff ℓ δ h0 hmono) m) :
    quotOp T I hI m (resQ ℓ δ h0 hmono I hI m u) = T m u := by
  rw [quotOp, dif_pos h]; rfl

/-- A family on a restriction space which is an order-zero term on representatives, and `0` at
`a = 0`, is in the class. -/
theorem isScFam_of_rep' {I : Set ℝ} {hI : MeasurableSet I}
    (t : Term0K δ h0 hmono (scCylOff ℓ δ h0 hmono) Y)
    {T : ℂ → ScOperator (scRestrOff ℓ δ h0 hmono I hI) Y}
    (hT0 : ∀ m x, T 0 m (resQ ℓ δ h0 hmono I hI m x) = 0)
    (hT : ∀ a, a ≠ 0 → ‖a‖ < 1 / 2 → ∀ m x, T a m (resQ ℓ δ h0 hmono I hI m x) =
      t.op (cc a) m x) (n : ℕ) :
    IsScFam n ℂ (scRestrOff ℓ δ h0 hmono I hI) Y (Metric.ball 0 (1 / 2)) T := by
  have h1 := isScFam_fam0K t n
  rw [ballπ_id] at h1
  refine IsScFam.descend Metric.isOpen_ball (resQ ℓ δ h0 hmono I hI)
    (resQ_surjective ℓ δ h0 hmono I hI) (fun a ha m x => ?_) h1
  rcases eq_or_ne a 0 with rfl | h
  · have h3 := fam0K_of_not t (show (0 : ℂ) ∉ omgA from fun h => h.1 rfl) m x
    rw [hT0]; exact h3.symm
  · rw [hT a h (by simpa using ha)]
    simp only [fam0K, if_pos (mem_omgA h ha)]

end Quot

/-! ## 2. The terms on the full cylinder -/

section Terms

lemma reach_winK {γ : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hγ : ∀ c : ℝ × ℝ, 0 ≤ c.1 → |(γ c).1| = c.1 / 2) :
    Reach winK 0 γ := by
  refine ⟨8, by norm_num, fun c hc s hs => ?_⟩
  have h1 : |s| ≤ 4 := by
    refine abs_le.2 ⟨?_, ?_⟩
    · refine ge_of_not_ev_left (fun s hs => winK_zero ?_) hs
      rw [abs_of_nonpos (by linarith)]; linarith
    · refine le_of_not_ev_right (fun s hs => winK_zero ?_) hs
      rw [abs_of_nonneg (by linarith)]; exact hs
  have h2 := hγ c (by linarith)
  have h3 := abs_sub_abs_le_abs_sub (γ c).1 s
  rw [abs_sub_comm] at h3
  simp only [zero_apply, Prod.fst_zero, add_zero]
  exact ⟨by linarith [abs_nonneg (s - (γ c).1)], by linarith⟩

lemma abs_lB (c : ℝ × ℝ) (hc : 0 ≤ c.1) : |(lB c).1| = c.1 / 2 := by
  rw [lB_apply]; simp only [abs_neg, abs_div, abs_two, abs_of_nonneg hc]

lemma abs_lC (c : ℝ × ℝ) (hc : 0 ≤ c.1) : |(lC c).1| = c.1 / 2 := by
  rw [lC_apply]; simp only [abs_div, abs_two, abs_of_nonneg hc]

lemma per_0B (M : MidK) : StK.Per ⟨M, 0, lB⟩ := by
  intro c j n d hd x
  simp only [stK, ContinuousLinearMap.comp_apply, lB_apply]; rfl

lemma per_0C (M : MidK) : StK.Per ⟨M, 0, lC⟩ := by
  intro c j n d hd x
  simp only [stK, ContinuousLinearMap.comp_apply, lC_apply, shH_int]; rfl

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ)

/-- `h ↦ h(R/2, ·)`. -/
def tTrX : Term0K δ h0 hmono (Zs δ h0 hmono ℓ) loopSc where
  s := ⟨mulMidK winK mult_winK, 0, lB⟩
  hdec := dec_of_reach _ δ h0 hmono (reach_winK abs_lB)
  hunif := unif_of_reach _ δ h0 hmono (reach_winK abs_lB)
  hper := per_0B _
  k := ℓ
  L := rest0 ℓ δ h0 hmono hℓ
  R := ScOperator.id _

/-- `h ↦ h(-R/2, · - ϑ)`. -/
def tTrY : Term0K δ h0 hmono (Zs δ h0 hmono ℓ) loopSc where
  s := ⟨mulMidK winK mult_winK, 0, lC⟩
  hdec := dec_of_reach _ δ h0 hmono (reach_winK abs_lC)
  hunif := unif_of_reach _ δ h0 hmono (reach_winK abs_lC)
  hper := per_0C _
  k := ℓ
  L := rest0 ℓ δ h0 hmono hℓ
  R := ScOperator.id _

variable {ℓ δ h0 hmono hℓ}

lemma tTrX_op (c : ℝ × ℝ) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    (tTrX ℓ δ h0 hmono hℓ).op c m u = rest0 ℓ δ h0 hmono hℓ m (shH (-(c.1 / 2)) 0 u) := by
  change rest0 ℓ δ h0 hmono hℓ m (shH 0 0 (mulHL winK (mult_winK (ℓ + m)) (shH (lB c).1 (lB c).2 u))) = _
  rw [shH_zero_zero, rest0_mulHL _ _ (winK_one (by norm_num)), lB_apply]

lemma tTrY_op (c : ℝ × ℝ) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    (tTrY ℓ δ h0 hmono hℓ).op c m u = rest0 ℓ δ h0 hmono hℓ m (shH (c.1 / 2) c.2 u) := by
  change rest0 ℓ δ h0 hmono hℓ m (shH 0 0 (mulHL winK (mult_winK (ℓ + m)) (shH (lC c).1 (lC c).2 u))) = _
  rw [shH_zero_zero, rest0_mulHL _ _ (winK_one (by norm_num)), lC_apply]

end Terms

/-! ## 3. The trace maps on the half-cylinders -/

section Trace

private lemma ite_lvl {X Y : ScBanach} {p : Prop} [Decidable p] {A B : ScOperator X Y} (h : ¬ p)
    (m : ℕ) (x : X m) : (if p then A else B : ScOperator X Y) m x = B m x := by rw [if_neg h]

private lemma ite_lvl' {X Y : ScBanach} {p : Prop} [Decidable p] {A B : ScOperator X Y} (h : p)
    (m : ℕ) (x : X m) : (if p then A else B : ScOperator X Y) m x = A m x := by rw [if_pos h]

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ)

local notation "Hp" => scHalfPosOff ℓ δ h0 hmono
local notation "Hn" => scHalfNegOff ℓ δ h0 hmono

/-- **The trace** `h ↦ h(R/2, ·)` for `h` on `ℝ⁺ × S¹`, and `0` for `a = 0`. -/
def trX (a : ℂ) : ScOperator (Hp) loopSc :=
  if a = 0 then ScOperator.zeroOp _ _ else
    quotOp ((rest0 ℓ δ h0 hmono hℓ).comp (Trans257.tr257_shSc δ h0 hmono ℓ (-(glLength a / 2), 0)))
      (Ioi 0) measurableSet_Ioi

/-- **The trace** `h ↦ h(-R/2, · - ϑ)` for `h` on `ℝ⁻ × S¹`, and `0` for `a = 0`. -/
def trY (a : ℂ) : ScOperator (Hn) loopSc :=
  if a = 0 then ScOperator.zeroOp _ _ else
    quotOp ((rest0 ℓ δ h0 hmono hℓ).comp
      (Trans257.tr257_shSc δ h0 hmono ℓ (glLength a / 2, glTwist a))) (Iio 0) measurableSet_Iio

variable {ℓ δ h0 hmono hℓ}

@[simp] lemma trX_zero (m : ℕ) (x : (Hp) m) : trX ℓ δ h0 hmono hℓ 0 m x = 0 := ite_lvl' rfl m x
@[simp] lemma trY_zero (m : ℕ) (x : (Hn) m) : trY ℓ δ h0 hmono hℓ 0 m x = 0 := ite_lvl' rfl m x

lemma glLength_half_pos {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) : 0 < glLength a / 2 := by
  linarith [four_lt_glLength ha ha']

lemma kills_trX {r : ℝ} (hr : 0 < r) :
    Kills ((rest0 ℓ δ h0 hmono hℓ).comp (Trans257.tr257_shSc δ h0 hmono ℓ (-r, 0))) (Ioi 0) := by
  intro m v hv
  have h1 : Van (Ioi (-r)) (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (shH (-r) 0 v)) :=
    van_shH hv _ _ fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith
  have h2 : (0 : ℝ) ∈ Ioi (-r) := by simpa using hr
  exact rest0_eq_zero (h0 := h0) (hmono := hmono) (hk := hℓ) m (shH (-r) 0 v) isOpen_Ioi h2 h1

lemma kills_trY {r : ℝ} (hr : 0 < r) (ϑ : ℝ) :
    Kills ((rest0 ℓ δ h0 hmono hℓ).comp (Trans257.tr257_shSc δ h0 hmono ℓ (r, ϑ))) (Iio 0) := by
  intro m v hv
  have h1 : Van (Iio r) (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (shH r ϑ v)) :=
    van_shH hv _ _ fun s hs => by simp only [mem_Iio] at hs ⊢; linarith
  exact rest0_eq_zero (h0 := h0) (hmono := hmono) (hk := hℓ) m (shH r ϑ v) isOpen_Iio hr h1

lemma trX_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ)
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    trX ℓ δ h0 hmono hℓ a m (qPo ℓ δ h0 hmono m u) =
      rest0 ℓ δ h0 hmono hℓ m (shH (-(glLength a / 2)) 0 u) := by
  exact (ite_lvl ha m _).trans (quotOp_mk (kills_trX (glLength_half_pos ha ha')) _ m u)

lemma trY_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ)
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    trY ℓ δ h0 hmono hℓ a m (qNo ℓ δ h0 hmono m u) =
      rest0 ℓ δ h0 hmono hℓ m (shH (glLength a / 2) (glTwist a) u) := by
  exact (ite_lvl ha m _).trans (quotOp_mk (kills_trY (glLength_half_pos ha ha') _) _ m u)

/-- A continuous periodic representative of the shifted function. -/
lemma rep_shH {n : ℕ} {d : ℝ} {hd : 0 ≤ d} (u : H n hd) {g : ℝ × ℝ → ℝ}
    (hper : ∀ s t, g (s, t + 1) = g (s, t)) (hug : valCLM n hd u =ᵐ[cyl] g) (R ϑ : ℝ) :
    valCLM n hd (shH R ϑ u) =ᵐ[cyl] fun x => g (x.1 - R, x.2 - ϑ) := by
  have h2 := (measurePreserving_shT R ϑ).quasiMeasurePreserving.ae_eq_comp hug
  refine (val_shH R ϑ u).trans (h2.trans (Eventually.of_forall fun x => ?_))
  obtain ⟨n, hn⟩ := rot_int ϑ x.2
  simp only [Function.comp, Neck.shT]
  rw [hn, gwIsoQ_rep_perInt hper]

/-- **The value of `trX`**: `h(R/2, t)`, for the continuous representative `g` of `h`. -/
theorem trX_coe {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ)
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hper : ∀ s t, g (s, t + 1) = g (s, t))
    (hug : valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u =ᵐ[cyl] g) (t : ℝ) :
    (show loopLvl m from trX ℓ δ h0 hmono hℓ a m (qPo ℓ δ h0 hmono m u)).1 0 (t : UnitAddCircle) =
      g (glLength a / 2, t) := by
  rw [trX_mk ha ha']
  refine (rest0_coe (h0 := h0) (hmono := hmono) (hk := hℓ) m _ (g := fun x => g (x.1 - -(glLength a / 2), x.2 - 0))
    (hg.comp (by fun_prop)) (fun s t => ?_) (rep_shH u hper hug _ _) t).trans ?_
  · simp only [sub_zero]; exact hper _ _
  · simp

/-- **The value of `trY`**: `h(-R/2, t - ϑ)`, for the continuous representative `g` of `h`. -/
theorem trY_coe {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ)
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hper : ∀ s t, g (s, t + 1) = g (s, t))
    (hug : valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u =ᵐ[cyl] g) (t : ℝ) :
    (show loopLvl m from trY ℓ δ h0 hmono hℓ a m (qNo ℓ δ h0 hmono m u)).1 0 (t : UnitAddCircle) =
      g (-(glLength a / 2), t - glTwist a) := by
  rw [trY_mk ha ha']
  refine (rest0_coe (h0 := h0) (hmono := hmono) (hk := hℓ) m _ (g := fun x => g (x.1 - glLength a / 2, x.2 - glTwist a))
    (hg.comp (by fun_prop)) (fun s t => ?_) (rep_shH u hper hug _ _) t).trans ?_
  · simp only [add_sub_right_comm]; exact hper _ _
  · simp

/-- **The trace family on `ℝ⁺`** is in the class for every `n`. -/
theorem isScFam_trX (n : ℕ) :
    IsScFam n ℂ (Hp) loopSc (Metric.ball 0 (1 / 2)) (trX ℓ δ h0 hmono hℓ) :=
  isScFam_of_rep' (I := Ioi 0) (tTrX ℓ δ h0 hmono hℓ)
    (fun m x => trX_zero (hℓ := hℓ) m (qPo ℓ δ h0 hmono m x))
    (fun a ha ha' m x => (trX_mk (h0 := h0) (hmono := hmono) (hℓ := hℓ) ha ha' m x).trans
      (tTrX_op (h0 := h0) (hmono := hmono) (hℓ := hℓ) (cc a) m x).symm) n

/-- **The trace family on `ℝ⁻`** is in the class for every `n`. -/
theorem isScFam_trY (n : ℕ) :
    IsScFam n ℂ (Hn) loopSc (Metric.ball 0 (1 / 2)) (trY ℓ δ h0 hmono hℓ) :=
  isScFam_of_rep' (I := Iio 0) (tTrY ℓ δ h0 hmono hℓ)
    (fun m x => trY_zero (hℓ := hℓ) m (qNo ℓ δ h0 hmono m x))
    (fun a ha ha' m x => (trY_mk (h0 := h0) (hmono := hmono) (hℓ := hℓ) ha ha' m x).trans
      (tTrY_op (h0 := h0) (hmono := hmono) (hℓ := hℓ) (cc a) m x).symm) n

/-! ## 4. The averages (M2) -/

variable (ℓ δ h0 hmono hℓ) in
/-- **The average** `h ↦ ∮ h(R/2, t) dt`, and `0` for `a = 0`. -/
def avX (a : ℂ) : ScOperator (Hp) (ScBanach.const ℝ) := loopAvg.comp (trX ℓ δ h0 hmono hℓ a)

variable (ℓ δ h0 hmono hℓ) in
/-- **The average** `h ↦ ∮ h(-R/2, t) dt`, and `0` for `a = 0`. -/
def avY (a : ℂ) : ScOperator (Hn) (ScBanach.const ℝ) := loopAvg.comp (trY ℓ δ h0 hmono hℓ a)

lemma avX_apply (a : ℂ) (m : ℕ) (x : (Hp) m) : avX ℓ δ h0 hmono hℓ a m x =
    loopAvg m (trX ℓ δ h0 hmono hℓ a m x) := rfl
lemma avY_apply (a : ℂ) (m : ℕ) (x : (Hn) m) : avY ℓ δ h0 hmono hℓ a m x =
    loopAvg m (trY ℓ δ h0 hmono hℓ a m x) := rfl

@[simp] lemma avX_zero (m : ℕ) (x : (Hp) m) : avX ℓ δ h0 hmono hℓ 0 m x = 0 := by
  rw [avX_apply, trX_zero]; exact map_zero _
@[simp] lemma avY_zero (m : ℕ) (x : (Hn) m) : avY ℓ δ h0 hmono hℓ 0 m x = 0 := by
  rw [avY_apply, trY_zero]; exact map_zero _

/-- The average is the circle average `[h]_{R/2}`. -/
theorem avX_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ)
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    avX ℓ δ h0 hmono hℓ a m (qPo ℓ δ h0 hmono m u) =
      trH (by omega : 1 ≤ ℓ + m) (glLength a / 2) u := by
  rw [avX_apply, trX_mk ha ha', loopAvg_rest0, trH_shH, zero_sub, neg_neg]

/-- The average is the circle average `[h]_{-R/2}`; the rotation by `ϑ` has no effect. -/
theorem avY_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ)
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    avY ℓ δ h0 hmono hℓ a m (qNo ℓ δ h0 hmono m u) =
      trH (by omega : 1 ≤ ℓ + m) (-(glLength a / 2)) u := by
  rw [avY_apply, trY_mk ha ha', loopAvg_rest0, trH_shH, zero_sub]

/-- **(M2) on `ℝ⁺`**, in the class for every `n`. -/
theorem isScFam_avX (n : ℕ) :
    IsScFam n ℂ (Hp) (ScBanach.const ℝ) (Metric.ball 0 (1 / 2)) (avX ℓ δ h0 hmono hℓ) :=
  (isScFam_trX n).sandwich loopAvg (ScOperator.id _)

/-- **(M2) on `ℝ⁻`**, in the class for every `n`. -/
theorem isScFam_avY (n : ℕ) :
    IsScFam n ℂ (Hn) (ScBanach.const ℝ) (Metric.ball 0 (1 / 2)) (avY ℓ δ h0 hmono hℓ) :=
  (isScFam_trY n).sandwich loopAvg (ScOperator.id _)

/-! ## 5. The sc-smooth maps, with values in `ℝ^ι` -/

variable (ι : Type) [Fintype ι]

/-- `(ℝ)^ι = ℝ^ι`. -/
def vecConst : ScOperator (vecSc ι (ScBanach.const ℝ)) (ScBanach.const (ι → ℝ)) where
  lvl _ := ContinuousLinearMap.id ℝ (ι → ℝ)
  incl_comm _ _ := rfl

lemma vecConst_apply (m : ℕ) (x : (vecSc ι (ScBanach.const ℝ)) m) :
    vecConst ι m x = fun i => x i := rfl

/-- **The trace map is sc-smooth**: `(a, h) ↦ h(R/2, ·)`, `{|a| < 1/2} ⊕ H^{ℓ,δ}(ℝ⁺ × S¹, ℝ^ι) → C(S¹, ℝ^ι)`. -/
theorem isScSmooth_trX : IsScSmooth (famDom (vecSc ι (Hp)) (Metric.ball (0 : ℂ) (1 / 2)))
    (famMap fun a => vecOp (ι := ι) (trX ℓ δ h0 hmono hℓ a)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_vec (isScFam_trX n)

/-- **The trace map is sc-smooth**: `(a, h) ↦ h(-R/2, · - ϑ)`,
`{|a| < 1/2} ⊕ H^{ℓ,δ}(ℝ⁻ × S¹, ℝ^ι) → C(S¹, ℝ^ι)`. -/
theorem isScSmooth_trY : IsScSmooth (famDom (vecSc ι (Hn)) (Metric.ball (0 : ℂ) (1 / 2)))
    (famMap fun a => vecOp (ι := ι) (trY ℓ δ h0 hmono hℓ a)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_vec (isScFam_trY n)

/-- **(M2), `ℝ⁺`**: `(a, h) ↦ ∮ h(R/2, t) dt ∈ ℝ^ι` is sc-smooth. -/
theorem isScSmooth_avX : IsScSmooth (famDom (vecSc ι (Hp)) (Metric.ball (0 : ℂ) (1 / 2)))
    (famMap fun a => (vecConst ι).comp (vecOp (ι := ι) (avX ℓ δ h0 hmono hℓ a))) :=
  isScSmooth_famMap Metric.isOpen_ball fun n =>
    (isScFam_vec (isScFam_avX n)).sandwich (vecConst ι) (ScOperator.id _)

/-- **(M2), `ℝ⁻`**: `(a, h) ↦ ∮ h(-R/2, t) dt ∈ ℝ^ι` is sc-smooth. -/
theorem isScSmooth_avY : IsScSmooth (famDom (vecSc ι (Hn)) (Metric.ball (0 : ℂ) (1 / 2)))
    (famMap fun a => (vecConst ι).comp (vecOp (ι := ι) (avY ℓ δ h0 hmono hℓ a))) :=
  isScSmooth_famMap Metric.isOpen_ball fun n =>
    (isScFam_vec (isScFam_avY n)).sandwich (vecConst ι) (ScOperator.id _)

/-! ## 6. The middle loop of a pair -/

variable (ℓ δ h0 hmono hℓ) in
/-- **The middle loop** `½ (h^x(R/2, ·) + h^y(-R/2, · - ϑ))` of a pair `(h^x, h^y)`, and `0` for `a = 0`. -/
def midLoop (a : ℂ) : ScOperator ((vecSc ι (Hp)).prod (vecSc ι (Hn))) (vecSc ι loopSc) :=
  smulSc (1 / 2) ((vecOp (trX ℓ δ h0 hmono hℓ a)).comp (fstSc _ _) +
    (vecOp (trY ℓ δ h0 hmono hℓ a)).comp (sndSc _ _))

lemma midLoop_apply (a : ℂ) (m : ℕ) (x : ((vecSc ι (Hp)).prod (vecSc ι (Hn))) m) (i : ι) :
    midLoop ℓ δ h0 hmono hℓ ι a m x i =
      (1 / 2 : ℝ) • (trX ℓ δ h0 hmono hℓ a m (x.1 i) + trY ℓ δ h0 hmono hℓ a m (x.2 i)) := rfl

theorem isScFam_midLoop (n : ℕ) :
    IsScFam n ℂ ((vecSc ι (Hp)).prod (vecSc ι (Hn))) (vecSc ι loopSc) (Metric.ball 0 (1 / 2))
      (midLoop ℓ δ h0 hmono hℓ ι) :=
  isScFam_smul (1 / 2) (((isScFam_vec (isScFam_trX n)).sandwich (ScOperator.id _) (fstSc _ _)).add
    ((isScFam_vec (isScFam_trY n)).sandwich (ScOperator.id _) (sndSc _ _)))

/-- **The middle loop is sc-smooth** in `(a, h)`. -/
theorem isScSmooth_midLoop :
    IsScSmooth (famDom ((vecSc ι (Hp)).prod (vecSc ι (Hn))) (Metric.ball (0 : ℂ) (1 / 2)))
      (famMap (midLoop ℓ δ h0 hmono hℓ ι)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_midLoop ι n

/-! ### The middle loop as the trace of one function -/

/-- `(f(· - R/2) h)(R/2, ·) = f(0) h(R/2, ·)`. -/
theorem trX_cutPP {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N) {a : ℂ} (ha : a ≠ 0)
    (ha' : ‖a‖ < 1 / 2) (m : ℕ) (x : (Hp) m) :
    trX ℓ δ h0 hmono hℓ a m (cutPP ℓ δ h0 hmono hf a m x) =
      f 0 • trX ℓ δ h0 hmono hℓ a m x := by
  obtain ⟨u, rfl⟩ : ∃ u, qPo ℓ δ h0 hmono m u = x := Submodule.mkQ_surjective _ x
  rw [cutPP_mk hf ha, trX_mk ha ha', trX_mk ha ha', ← rest0_mulHL_smul m (hf.mult (ℓ + m)),
    shH_mulHL _ (hf.mult (ℓ + m)) _ _ fun s => by ring_nf]

/-- `(f(· - R/2) h(· - R, · - ϑ))(R/2, ·) = f(0) h(-R/2, · - ϑ)`. -/
theorem trX_cutPN {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N) {a : ℂ} (ha : a ≠ 0)
    (ha' : ‖a‖ < stepRad N) (m : ℕ) (y : (Hn) m) :
    trX ℓ δ h0 hmono hℓ a m (cutPN ℓ δ h0 hmono hf a m y) =
      f 0 • trY ℓ δ h0 hmono hℓ a m y := by
  have h2 := ha'.trans_le (stepRad_le N)
  obtain ⟨u, rfl⟩ : ∃ u, qNo ℓ δ h0 hmono m u = y := Submodule.mkQ_surjective _ y
  rw [cutPN_mk hf ha ha', trX_mk ha h2, trY_mk ha h2, ← rest0_mulHL_smul m (hf.mult (ℓ + m)),
    shH_mulHL _ (hf.mult (ℓ + m)) _ _ fun s => by ring_nf, shH_comp_shH, zero_add,
    show -(glLength a / 2) + glLength a = glLength a / 2 by ring]

/-- **The middle loop is the trace of** `𝓗 = ½ g(s - R/2) (h^x + h^y(s - R, t - ϑ))` on `ℝ⁺ × S¹`, for a
cut-off `g` with `g(0) = 1`: `𝓗(R/2, ·) = ½ (h^x(R/2, ·) + h^y(-R/2, · - ϑ))`. -/
theorem midLoop_eq_trX {g : ℝ → ℝ} {c N : ℝ} (hg : IsStep g c N) (hg0 : g 0 = 1) {a : ℂ}
    (ha' : ‖a‖ < stepRad N) (m : ℕ) (x : ((vecSc ι (Hp)).prod (vecSc ι (Hn))) m) (i : ι) :
    midLoop ℓ δ h0 hmono hℓ ι a m x i = trX ℓ δ h0 hmono hℓ a m ((1 / 2 : ℝ) •
      (cutPP ℓ δ h0 hmono hg a m (x.1 i) + cutPN ℓ δ h0 hmono hg a m (x.2 i))) := by
  rw [midLoop_apply, map_smul, map_add]
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [trX_zero, trY_zero]
  · rw [trX_cutPP hg ha (ha'.trans_le (stepRad_le N)), trX_cutPN hg ha ha', hg0, one_smul, one_smul]

end Trace

/-! ## 7. Functions of the middle loop -/

section Functional

variable (ι : Type) [Fintype ι]

/-- The loop in `ℝ^ι` with the components `x i ∈ C⁰(S¹)`. -/
def loopBundle : (vecSc ι loopSc) 0 →L[ℝ] C(UnitAddCircle, ι → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun t i => (show loopLvl 0 from x i).1 0 t,
          continuous_pi fun i => ((show loopLvl 0 from x i).1 0).continuous⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun x => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      refine (((show loopLvl 0 from x i).1 0).norm_coe_le_norm t).trans ?_
      exact (norm_le_pi_norm (show loopLvl 0 from x i).1 0).trans
        (norm_le_pi_norm (f := fun i => (show loopLvl 0 from x i)) i)

lemma loopBundle_apply (x : (vecSc ι loopSc) 0) (t : UnitAddCircle) (i : ι) :
    loopBundle ι x t i = (show loopLvl 0 from x i).1 0 t := rfl

variable {ι}

/-- **Smooth functions of a loop and finitely many parameters.**  Let `G` be a smooth function on an
open subset `O` of `W × C⁰(S¹, ℝ^ι)` with values in `V`, `W` and `V` finite dimensional.  If
`α : U → W` and `e : U → C(S¹, ℝ^ι)` are sc-smooth and `(α, e)(U) ⊆ O`, then
`x ↦ G(α x, e x)` is sc-smooth. -/
theorem isScSmooth_loop_functional {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {O : Set (W × C(UnitAddCircle, ι → ℝ))} (hO : IsOpen O)
    {G : W × C(UnitAddCircle, ι → ℝ) → V} (hG : ContDiffOn ℝ ∞ G O) {E : ScBanach}
    {U : Set (E 0)} (hU : IsScDomain E U) {α : E 0 → W} {e : E 0 → (vecSc ι loopSc) 0}
    (hα : IsScSmooth (E := E) (F := ScBanach.const W) U α)
    (he : IsScSmooth (E := E) (F := vecSc ι loopSc) U e)
    (hmaps : ∀ x ∈ U, (α x, loopBundle ι (e x)) ∈ O) :
    IsScSmooth (E := E) (F := ScBanach.const V) U fun x => G (α x, loopBundle ι (e x)) := by
  let P : ((ScBanach.const W).prod (vecSc ι loopSc)) 0 →L[ℝ] W × C(UnitAddCircle, ι → ℝ) :=
    (ContinuousLinearMap.id ℝ W).prodMap (loopBundle ι)
  have hdom : IsScDomain ((ScBanach.const W).prod (vecSc ι loopSc)) (P ⁻¹' O) := by
    have := (isScDomain_univ ((ScBanach.const W).prod (vecSc ι loopSc))).inter_isOpen
      (hO.preimage P.continuous)
    rwa [univ_inter] at this
  have h1 : IsScSmooth (E := (ScBanach.const W).prod (vecSc ι loopSc)) (F := ScBanach.const V)
      (P ⁻¹' O) (G ∘ P) :=
    IsScSmooth.of_contDiffOn_finiteDimensional hdom
      (hG.comp P.contDiff.contDiffOn fun _ hx => hx)
  exact IsScSmooth.comp hU hdom h1 (hα.scPair hU he) fun x hx => hmaps x hx

end Functional

/-! ## 8. The asymptotic constant (M1) -/

section Asymptotic

variable (ι : Type) [Fintype ι]

/-- **(M1)**: on `ℝ^ι ⊕ X`, the maps `c + r` with asymptotic constant `c` and decaying part `r ∈ X`, the
asymptotic constant is the continuous linear map `(c, r) ↦ c`. -/
def asympOp (X : ScBanach) : ScOperator ((ScBanach.const (ι → ℝ)).prod X) (ScBanach.const (ι → ℝ)) :=
  fstSc _ _

theorem isScSmooth_asympOp (X : ScBanach) :
    IsScSmooth (univ : Set (((ScBanach.const (ι → ℝ)).prod X) 0)) (asympOp ι X 0) :=
  (asympOp ι X).isScSmooth (isScDomain_univ _)

end Asymptotic

end SFT
