import SFT.Orbit.TraceTerms

/-!
# The mixed rank-one terms (M3)

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, §1.2, (M3): for a cut-off `f`
(`IsStep f c N`: smooth, `f = c` near `-∞`, `f = 0` near `+∞`) the map
`(a, h) ↦ f(s - R/2) · ∮ h(R/2, t) dt`, with `0` at `a = 0`, is sc-smooth.

The four variants are treated together.  The average is the one of `h` on `ℝ⁺ × S¹` at `R/2` (`avX`) or
the one of `h` on `ℝ⁻ × S¹` at `-R/2` (`avY`), and the cut-off is `f(s - R/2)` on `ℝ⁺ × S¹` or
`f(-s' - R/2)` on `ℝ⁻ × S¹`:

* `rkPP : H^{ℓ,δ}(ℝ⁺ × S¹) → H^{ℓ',δ}(ℝ⁺ × S¹)`, `rkPN` from `ℝ⁻` to `ℝ⁺`, `rkNP` from `ℝ⁺` to `ℝ⁻`, `rkNN`;
  the values are `rkPP_mk`, …, and `val_stepVec`; the value at `a = 0` is `0`.
* **`isScFam_rkPP`**, …: the families are in the class `IsScFam n` on `|a| < 1/2` for every `n`, and
  **`isScSmooth_rkPP`**, …: the maps are sc-smooth, for values in `ℝ^ι`.

The orders `ℓ ≥ 2` of the source and `ℓ'` of the target are independent.  Here `δ₀ > 0` is used: on level
`m` the norm of `f(· - R/2)` grows like `e^{δ_m R/2}` and the average decays like `e^{-δ_m R/2}`, so the
operators are bounded, and they tend to `0` with the loss of one level (`isScFam_rankOne`).
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open GWMemoir GWMemoir.Neck GWMemoir.Neck.Glue249
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace SFT

/-! ## 1. The general statement -/

section General

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "idC" => ContinuousLinearMap.id ℝ ℂ

/-- The term `x ↦ [x]_{εR/2} · L(v_R)` on `H^{ℓ,δ}`, with the loss of one level. -/
def rkTerm {β : ℝ → ℝ} (ℓ ℓ' : ℕ) (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : |ε| = 1) (v : VecD β) {Y : ScBanach}
    (L : ScOperator (Zs δ h0 hmono ℓ') Y) : RkD δ h0 hmono (β := β) (Zs δ h0 hmono ℓ).shift Y :=
  ⟨ε, hε, ℓ, hℓ, lossSc δ h0 hmono ℓ, v, ℓ', L.comp (sndSc _ _)⟩

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {ℓ ℓ' : ℕ} (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : |ε| = 1)
  {Y : ScBanach} (L : ScOperator (Zs δ h0 hmono ℓ') Y)

omit hβ in
lemma tr_loss (m : ℕ) (σ : ℝ) (ξ : (Zs δ h0 hmono ℓ) (m + 1)) :
    trH (hk_m hℓ m) σ (lossSc δ h0 hmono ℓ m ξ) =
      trH (hk_m hℓ m) σ ((Zs δ h0 hmono ℓ).incl m ξ) := trH_eq_of_val _ _ σ rfl

lemma rkTerm_apply (v : VecD β) (c : ℝ) {a : ℂ} (ha : a ∈ omg (idC)) (m : ℕ)
    (ξ : (Zs δ h0 hmono ℓ) (m + 1)) :
    rkFam hβ (idC) (fun _ => c) (rkTerm ℓ ℓ' hℓ hε v L) a m ξ =
      c • (trH (hk_m hℓ m) (ε * glLength a / 2) ((Zs δ h0 hmono ℓ).incl m ξ) •
        L m (v.vval hβ (ℓ' + m) (hdm m) (glLength a))) := by
  refine (rkFam_of_mem hβ (rkTerm ℓ ℓ' hℓ hε v L) ha m ξ).trans ?_
  exact congrArg (fun r : ℝ => c • (r • L m (v.vval hβ (ℓ' + m) (hdm m) (glLength a))))
    (tr_loss hℓ m _ ξ)

lemma coefB_const (c : ℝ) : CoefB (idC) fun _ => c := (Coef.const 0 (idC) c).coefB

/-- The derivative of a term. -/
lemma rkTerm_hasFDerivAt (hδ : 0 < δ 0) (v : VecD β) (c : ℝ) {a : ℂ} (ha : a ∈ ballπ (idC)) (m : ℕ)
    (ξ : (Zs δ h0 hmono ℓ) (m + 1)) :
    ∃ L' : ℂ →L[ℝ] Y m, HasFDerivAt (fun a' => rkFam hβ (idC) (fun _ => c)
        (rkTerm ℓ ℓ' hℓ hε v L) a' m ξ) L' a ∧
      ∀ b, L' b = rkDerL hβ (rkTerm ℓ ℓ' hℓ hε v L) (idC) (fun _ => c) (dsW δ h0 hmono ℓ) (a, b) m ξ :=
  rkFam_hasFDerivAt_lossy hβ hδ (rkTerm ℓ ℓ' hℓ hε v L) (coefB_const c)
    (fun _ _ => differentiableAt_const _) (dsW δ h0 hmono ℓ) ha m ξ ξ rfl rfl

include hε in
/-- **Rank-one terms, general form.**  Let `A(a)[u] = [u]_{εR/2}` be the circle average on a quotient of
`H^{ℓ,δ}(ℝ × S¹)`, `A(0) = 0`, and let `V(a) 1` be the class of `c v₁ + v₂`, with `v₁`, `v₂` plateaux or
shifted bumps.  Then `a ↦ V(a) ∘ A(a)` is in the class for every `n`. -/
theorem isScFam_rankOne (hδ : 0 < δ 0) (c : ℝ) (v₁ v₂ : VecD β) {X : ScBanach}
    (Q : ScOperator (Zs δ h0 hmono ℓ) X) (hQ : ∀ m, Function.Surjective (Q m))
    {A : ℂ → ScOperator X (ScBanach.const ℝ)} (hA0 : ∀ m x, A 0 m x = 0)
    (hA : ∀ a, a ≠ 0 → ‖a‖ < 1 / 2 → ∀ m (u : H (ℓ + m) (hdm m)),
      A a m (Q m u) = trH (hk_m hℓ m) (ε * glLength a / 2) u)
    {V : ℂ → ScOperator (ScBanach.const ℝ) Y}
    (hV : ∀ a, a ≠ 0 → ‖a‖ < 1 / 2 → ∀ m (r : ℝ), V a m r =
      r • (c • L m (v₁.vval hβ (ℓ' + m) (hdm m) (glLength a)) +
        L m (v₂.vval hβ (ℓ' + m) (hdm m) (glLength a)))) (n : ℕ) :
    IsScFam n ℂ X Y (Metric.ball 0 (1 / 2)) (fun a => (V a).comp (A a)) := by
  set S : ℂ → ScOperator (Zs δ h0 hmono ℓ) Y := fun a => ((V a).comp (A a)).comp Q with hS
  have hSv : ∀ a, a ≠ 0 → ‖a‖ < 1 / 2 → ∀ m (u : H (ℓ + m) (hdm m)), S a m u =
      trH (hk_m hℓ m) (ε * glLength a / 2) u •
        (c • L m (v₁.vval hβ (ℓ' + m) (hdm m) (glLength a)) +
          L m (v₂.vval hβ (ℓ' + m) (hdm m) (glLength a))) := fun a ha ha' m u =>
    (congrArg (V a m) (hA a ha ha' m u)).trans (hV a ha ha' m _)
  have hS0 : ∀ m u, S 0 m u = 0 := fun m u =>
    (congrArg (V 0 m) (hA0 m (Q m u))).trans (map_zero _)
  refine IsScFam.descend Metric.isOpen_ball Q hQ (S := S) (fun _ _ _ _ => rfl) ?_
  rw [← ballπ_id]
  refine isScFam_of_unif (T' := fun q =>
    rkDerL hβ (rkTerm ℓ ℓ' hℓ hε v₁ L) (idC) (fun _ => c) (dsW δ h0 hmono ℓ) q +
      rkDerL hβ (rkTerm ℓ ℓ' hℓ hε v₂ L) (idC) (fun _ => (1 : ℝ)) (dsW δ h0 hmono ℓ) q)
    (fun m a₀ _ => ?_) (fun m ξ a ha => ?_) (fun n => ?_) n
  · -- the uniform bound on each level
    have hdm0 : 0 < δ m := lt_of_lt_of_le hδ (hmono.monotone (Nat.zero_le m))
    obtain ⟨K₀, hK₀, htr⟩ := trH_abs_le (hd := hdm m) (hk_m hℓ m)
    obtain ⟨K₁, hK₁, hv₁⟩ := v₁.vval_bound hβ (n := ℓ' + m) (hd := hdm m) hdm0
    obtain ⟨K₂, hK₂, hv₂⟩ := v₂.vval_bound hβ (n := ℓ' + m) (hd := hdm m) hdm0
    refine ⟨K₀ * Real.exp (δ m) * ((|c| * K₁ + K₂) * ‖L m‖), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha u
    rcases eq_or_ne a 0 with rfl | h
    · rw [hS0, norm_zero]; positivity
    have ha' : ‖a‖ < 1 / 2 := by rw [ballπ_id] at ha; simpa using ha
    have hR : 0 ≤ glLength a := by linarith [glLength_half_pos h ha']
    rw [hSv a h ha' m u, norm_smul, Real.norm_eq_abs]
    set E := Real.exp (δ m * glLength a / 2)
    have hE : 0 < E := Real.exp_pos _
    have h1 : |trH (hk_m hℓ m) (ε * glLength a / 2) u| ≤ K₀ * (Real.exp (δ m) * E⁻¹) * ‖u‖ := by
      refine (htr _ u).trans (le_of_eq ?_)
      have : |ε * glLength a / 2| = glLength a / 2 := by
        rw [abs_div, abs_mul, hε, one_mul, abs_of_nonneg hR, abs_two]
      rw [this, ← Real.exp_neg, ← Real.exp_add]
      congr 3; ring
    have h2 : ‖c • L m (v₁.vval hβ (ℓ' + m) (hdm m) (glLength a)) +
        L m (v₂.vval hβ (ℓ' + m) (hdm m) (glLength a))‖ ≤ (|c| * K₁ + K₂) * ‖L m‖ * E := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have e1 := (L m).le_opNorm_of_le (hv₁ _ hR)
      have e2 := (L m).le_opNorm_of_le (hv₂ _ hR)
      have e3 := mul_le_mul_of_nonneg_left e1 (abs_nonneg c)
      calc _ ≤ |c| * (‖L m‖ * (K₁ * E)) + ‖L m‖ * (K₂ * E) := add_le_add e3 e2
        _ = _ := by ring
    calc _ ≤ K₀ * (Real.exp (δ m) * E⁻¹) * ‖u‖ * ((|c| * K₁ + K₂) * ‖L m‖ * E) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = K₀ * Real.exp (δ m) * ((|c| * K₁ + K₂) * ‖L m‖) * ‖u‖ * (E⁻¹ * E) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hE.ne', mul_one]
  · -- the derivative, with the loss of one level
    obtain ⟨L₁, h₁, e₁⟩ := rkTerm_hasFDerivAt (h0 := h0) (hmono := hmono) hβ hℓ hε L hδ v₁ c ha m ξ
    obtain ⟨L₂, h₂, e₂⟩ := rkTerm_hasFDerivAt (h0 := h0) (hmono := hmono) hβ hℓ hε L hδ v₂ 1 ha m ξ
    refine ⟨L₁ + L₂, (h₁.add h₂).congr_of_eventuallyEq ?_, fun b => ?_⟩
    · filter_upwards [(isOpen_ballπ (idC)).mem_nhds ha] with a' ha'
      rcases eq_or_ne a' 0 with rfl | h
      · have h3 : (0 : ℂ) ∉ omg (idC) := fun h => h.1 rfl
        exact (hS0 m _).trans (by
          simp only [Pi.add_apply, rkFam_of_not hβ _ h3, add_zero])
      · have h3 : a' ∈ omg (idC) := ⟨h, ha'⟩
        refine (hSv a' h ha' m _).trans ?_
        simp only [Pi.add_apply]
        rw [rkTerm_apply hβ hℓ hε L v₁ c h3, rkTerm_apply hβ hℓ hε L v₂ 1 h3, one_smul, smul_add,
          smul_comm c]
    · rw [add_apply, e₁, e₂]; rfl
  · rw [← ballπ_fst]
    exact (isScFam_rkDerL hβ hδ _ (Coef.const (n + 1) (idC) c) _).add
      (isScFam_rkDerL hβ hδ _ (Coef.const (n + 1) (idC) (1 : ℝ)) _)

end General

/-! ## 2. The cut-off as a vector -/

section StepVec

variable {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N)
include hf

/-- `(s, t) ↦ ρ(εs) f(εs - r)`, `ρ = 1` on `s ≥ -1/2` and `ρ = 0` on `s ≤ -1`, is a test function. -/
lemma isTest_step {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (r : ℝ) :
    IsTest fun x : ℝ × ℝ => trCut (ε * x.1) * f (ε * x.1 - r) := by
  refine isTest_of_s (χ := fun s => trCut (ε * s) * f (ε * s - r)) (R := 1 + |N + r|) ?_ fun s hs => ?_
  · exact (contDiff_trCut.comp (contDiff_const.mul contDiff_id)).mul
      (hf.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  · have h1 : |ε * s| = |s| := by rcases hε with rfl | rfl <;> simp
    rw [← h1] at hs
    rcases le_abs.1 hs with h | h
    · rw [hf.right _ (by linarith [le_abs_self (N + r)]), mul_zero]
    · rw [trCut_eq_zero (by linarith [abs_nonneg (N + r)]), zero_mul]

/-- **The vector `f(εs - r)`** in `H^{n,d}`: a function which equals `f(εs - r)` on `εs ≥ 0`. -/
def stepVec (n : ℕ) {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (r : ℝ) : H n hd :=
  toH n hd (isTest_step hf hε r)

/-- **The value** of `stepVec` on `εs > 0` is `f(εs - r)`. -/
lemma val_stepVec {n : ℕ} {d : ℝ} {hd : 0 ≤ d} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (r : ℝ) :
    ∀ᵐ x ∂cyl, 0 < ε * x.1 → valCLM n hd (stepVec hf n hd hε r) x = f (ε * x.1 - r) := by
  filter_upwards [Neck.val_toH (m := n) (hδ := hd) (isTest_step hf hε r)] with x hx h
  rw [stepVec, hx, trCut_eq_one (by linarith), one_mul]

omit hf in
lemma platD_one {β : ℝ → ℝ} (hβ : IsCutoff β) : PlatD β (fun y => y) 1 :=
  ⟨contDiff_id, Or.inl rfl, fun s' hs => hβ.zero_of_ge (by linarith)⟩

omit hf in
lemma platD_neg_one {β : ℝ → ℝ} (hβ : IsCutoff β) : PlatD β (fun y => 1 - y) (-1) :=
  ⟨contDiff_const.sub contDiff_id, Or.inr rfl, fun s' hs => by
    rw [hβ.one_of_le _ (by linarith), sub_self]⟩

/-- `(s,t) ↦ (f - cβ)(εs)` is a test function. -/
lemma isTest_bumpPart {β : ℝ → ℝ} (hβ : IsCutoff β) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsTest fun x : ℝ × ℝ => f (ε * x.1) - c * β (ε * x.1) := by
  refine isTest_of_s (χ := fun s => f (ε * s) - c * β (ε * s)) (R := max N 1) ?_ fun s hs => ?_
  · exact (hf.smooth.comp (contDiff_const.mul contDiff_id)).sub
      (contDiff_const.mul (hβ.smooth.comp (contDiff_const.mul contDiff_id)))
  · have h1 : |ε * s| = |s| := by rcases hε with rfl | rfl <;> simp
    rw [← h1] at hs
    rcases le_abs.1 hs with h | h
    · rw [hf.right _ ((le_max_left _ _).trans h), hβ.zero_of_ge ((le_max_right _ _).trans h),
        mul_zero, sub_zero]
    · rw [hf.left _ (by linarith [le_max_left N 1]), hβ.one_of_le _ (by linarith [le_max_right N 1]),
        mul_one, sub_self]

/-- The bump `(f - cβ)(ε s - R/2)`. -/
def bumpV {β : ℝ → ℝ} (hβ : IsCutoff β) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : VecD β :=
  .bump _ (isTest_bumpPart hf hβ hε) (ε / 2)
    (VecD.abs_half (by rcases hε with rfl | rfl <;> norm_num))

omit hf in
lemma beta_symm {β : ℝ → ℝ} (hβ : IsCutoff β) (s : ℝ) : 1 - β s = β (-s) := by
  linarith [hβ.symm s]

/-- **The splitting** `f = cβ + (f - cβ)`: on `εs > 0` the vector `f(εs - R/2)` is `c` times a plateau plus
a shifted bump. -/
lemma van_split {β : ℝ → ℝ} (hβ : IsCutoff β) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {F : ℝ → ℝ}
    (hF : PlatD β F ε) (hFv : ∀ s, F (β s) = β (ε * s)) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (R : ℝ) :
    Van {s | 0 < ε * s} (valCLM n hd (stepVec hf n hd hε (R / 2) -
      (c • (VecD.plat F ε hF).vval hβ n hd R + (bumpV hf hβ hε).vval hβ n hd R))) := by
  have e2 : ε * ε = 1 := hF.sq
  have hb := rep_shH (hd := hd) (toH n hd (isTest_bumpPart hf hβ hε))
    (g := fun x => f (ε * x.1) - c * β (ε * x.1)) (fun _ _ => rfl)
    (Neck.val_toH _) (ε / 2 * R) 0
  have hp := Neck.val_toH (m := n) (hδ := hd) (isTest_plat hβ hF R)
  have hs := val_stepVec hf (n := n) (hd := hd) hε (R / 2)
  have hcomb : valCLM n hd (stepVec hf n hd hε (R / 2) -
      (c • (VecD.plat F ε hF).vval hβ n hd R + (bumpV hf hβ hε).vval hβ n hd R)) =ᵐ[cyl]
      fun x => valCLM n hd (stepVec hf n hd hε (R / 2)) x -
        (c * valCLM n hd (toH n hd (isTest_plat hβ hF R)) x +
          valCLM n hd (shH (ε / 2 * R) 0 (toH n hd (isTest_bumpPart hf hβ hε))) x) := by
    rw [map_sub, map_add, map_smul]
    filter_upwards [Lp.coeFn_sub (valCLM n hd (stepVec hf n hd hε (R / 2)))
        (c • valCLM n hd ((VecD.plat F ε hF).vval hβ n hd R) +
          valCLM n hd ((bumpV hf hβ hε).vval hβ n hd R)),
      Lp.coeFn_add (c • valCLM n hd ((VecD.plat F ε hF).vval hβ n hd R))
        (valCLM n hd ((bumpV hf hβ hε).vval hβ n hd R)),
      Lp.coeFn_smul c (valCLM n hd ((VecD.plat F ε hF).vval hβ n hd R))] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3]; rfl
  have key : ∀ᵐ x ∂cyl, 0 < ε * x.1 → valCLM n hd (stepVec hf n hd hε (R / 2) -
      (c • (VecD.plat F ε hF).vval hβ n hd R + (bumpV hf hβ hε).vval hβ n hd R)) x = 0 := by
    filter_upwards [hcomb, hb, hp, hs] with x h1 h2 h3 h4 hx
    rw [h1, h2, h3, h4 hx]
    simp only [plat]
    rw [trCut_eq_one (by linarith), one_mul, hFv]
    have e3 : ε * (x.1 - ε / 2 * R) = ε * x.1 - R / 2 := by linear_combination (-(R / 2)) * e2
    rw [e3]; ring
  exact key

end StepVec

/-! ## 3. The four families -/

section Four

variable {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N)
variable (ℓ ℓ' : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ)

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "Hp" => scHalfPosOff ℓ δ h0 hmono
local notation "Hn" => scHalfNegOff ℓ δ h0 hmono
local notation "Hp'" => scHalfPosOff ℓ' δ h0 hmono
local notation "Hn'" => scHalfNegOff ℓ' δ h0 hmono

/-- `r ↦ r · [f(s - e)]`, from `ℝ` to `H^{ℓ',δ}(ℝ⁺ × S¹)`. -/
def stepP (e : ℝ) : ScOperator (ScBanach.const ℝ) (Hp') where
  lvl m := (ContinuousLinearMap.id ℝ ℝ).smulRight
    (qPo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (hdm m) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) e))
  incl_comm m (r : ℝ) := by
    have key : (Hp').incl m (qPo ℓ' δ h0 hmono (m + 1)
        (stepVec hf (ℓ' + (m + 1)) (hdm (m + 1)) (Or.inl rfl) e)) =
        qPo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (hdm m) (Or.inl rfl) e) :=
      ((resQ ℓ' δ h0 hmono (Ioi 0) measurableSet_Ioi).incl_comm m _).trans
        (congrArg (qPo ℓ' δ h0 hmono m) (valCLM_injective (val_toH_eq _)))
    change (Hp').incl m (r • qPo ℓ' δ h0 hmono (m + 1) _) = r • qPo ℓ' δ h0 hmono m _
    rw [map_smul, key]

/-- `r ↦ r · [f(-s' - e)]`, from `ℝ` to `H^{ℓ',δ}(ℝ⁻ × S¹)`. -/
def stepN (e : ℝ) : ScOperator (ScBanach.const ℝ) (Hn') where
  lvl m := (ContinuousLinearMap.id ℝ ℝ).smulRight
    (qNo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (hdm m) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) e))
  incl_comm m (r : ℝ) := by
    have key : (Hn').incl m (qNo ℓ' δ h0 hmono (m + 1)
        (stepVec hf (ℓ' + (m + 1)) (hdm (m + 1)) (Or.inr rfl) e)) =
        qNo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (hdm m) (Or.inr rfl) e) :=
      ((resQ ℓ' δ h0 hmono (Iio 0) measurableSet_Iio).incl_comm m _).trans
        (congrArg (qNo ℓ' δ h0 hmono m) (valCLM_injective (val_toH_eq _)))
    change (Hn').incl m (r • qNo ℓ' δ h0 hmono (m + 1) _) = r • qNo ℓ' δ h0 hmono m _
    rw [map_smul, key]

/-- **(M3)**: `h ↦ f(s - R/2) ∮ h(R/2, t) dt`, `h` on `ℝ⁺ × S¹`, the result on `ℝ⁺ × S¹`; `0` for `a = 0`. -/
def rkPP (a : ℂ) : ScOperator (Hp) (Hp') :=
  (stepP hf ℓ' δ h0 hmono (glLength a / 2)).comp (avX ℓ δ h0 hmono hℓ a)

/-- **(M3)**: `h ↦ f(s - R/2) ∮ h(-R/2, t') dt'`, `h` on `ℝ⁻ × S¹`, the result on `ℝ⁺ × S¹`. -/
def rkPN (a : ℂ) : ScOperator (Hn) (Hp') :=
  (stepP hf ℓ' δ h0 hmono (glLength a / 2)).comp (avY ℓ δ h0 hmono hℓ a)

/-- **(M3)**: `h ↦ f(-s' - R/2) ∮ h(R/2, t) dt`, `h` on `ℝ⁺ × S¹`, the result on `ℝ⁻ × S¹`. -/
def rkNP (a : ℂ) : ScOperator (Hp) (Hn') :=
  (stepN hf ℓ' δ h0 hmono (glLength a / 2)).comp (avX ℓ δ h0 hmono hℓ a)

/-- **(M3)**: `h ↦ f(-s' - R/2) ∮ h(-R/2, t') dt'`, `h` on `ℝ⁻ × S¹`, the result on `ℝ⁻ × S¹`. -/
def rkNN (a : ℂ) : ScOperator (Hn) (Hn') :=
  (stepN hf ℓ' δ h0 hmono (glLength a / 2)).comp (avY ℓ δ h0 hmono hℓ a)

variable {ℓ ℓ' δ h0 hmono hℓ}

/-- The value of `stepP`; see `val_stepVec` for the vector. -/
lemma stepP_apply (e : ℝ) (m : ℕ) (r : ℝ) : stepP hf ℓ' δ h0 hmono e m r =
    r • qPo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (hdm m) (Or.inl rfl) e) := rfl

/-- The value of `stepN`; see `val_stepVec` for the vector. -/
lemma stepN_apply (e : ℝ) (m : ℕ) (r : ℝ) : stepN hf ℓ' δ h0 hmono e m r =
    r • qNo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (hdm m) (Or.inr rfl) e) := rfl

/-- **The value**, for every `a`: the average times the cut-off. -/
theorem rkPP_apply (a : ℂ) (m : ℕ) (x : (Hp) m) : rkPP hf ℓ ℓ' δ h0 hmono hℓ a m x =
    (show ℝ from avX ℓ δ h0 hmono hℓ a m x) •
      qPo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (hdm m) (Or.inl rfl) (glLength a / 2)) := rfl

theorem rkPN_apply (a : ℂ) (m : ℕ) (x : (Hn) m) : rkPN hf ℓ ℓ' δ h0 hmono hℓ a m x =
    (show ℝ from avY ℓ δ h0 hmono hℓ a m x) •
      qPo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (hdm m) (Or.inl rfl) (glLength a / 2)) := rfl

theorem rkNP_apply (a : ℂ) (m : ℕ) (x : (Hp) m) : rkNP hf ℓ ℓ' δ h0 hmono hℓ a m x =
    (show ℝ from avX ℓ δ h0 hmono hℓ a m x) •
      qNo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (hdm m) (Or.inr rfl) (glLength a / 2)) := rfl

theorem rkNN_apply (a : ℂ) (m : ℕ) (x : (Hn) m) : rkNN hf ℓ ℓ' δ h0 hmono hℓ a m x =
    (show ℝ from avY ℓ δ h0 hmono hℓ a m x) •
      qNo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (hdm m) (Or.inr rfl) (glLength a / 2)) := rfl

@[simp] lemma rkPP_zero (m : ℕ) (x : (Hp) m) : rkPP hf ℓ ℓ' δ h0 hmono hℓ 0 m x = 0 :=
  (congrArg (stepP hf ℓ' δ h0 hmono _ m) (avX_zero m x)).trans (map_zero _)
@[simp] lemma rkPN_zero (m : ℕ) (x : (Hn) m) : rkPN hf ℓ ℓ' δ h0 hmono hℓ 0 m x = 0 :=
  (congrArg (stepP hf ℓ' δ h0 hmono _ m) (avY_zero m x)).trans (map_zero _)
@[simp] lemma rkNP_zero (m : ℕ) (x : (Hp) m) : rkNP hf ℓ ℓ' δ h0 hmono hℓ 0 m x = 0 :=
  (congrArg (stepN hf ℓ' δ h0 hmono _ m) (avX_zero m x)).trans (map_zero _)
@[simp] lemma rkNN_zero (m : ℕ) (x : (Hn) m) : rkNN hf ℓ ℓ' δ h0 hmono hℓ 0 m x = 0 :=
  (congrArg (stepN hf ℓ' δ h0 hmono _ m) (avY_zero m x)).trans (map_zero _)

lemma stepP_split (R : ℝ) (m : ℕ) :
    qPo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (hdm m) (Or.inl rfl) (R / 2)) =
      c • qPo ℓ' δ h0 hmono m ((VecD.plat _ 1 (platD_one isCutoff_stdCutoff)).vval
        isCutoff_stdCutoff (ℓ' + m) (hdm m) R) +
      qPo ℓ' δ h0 hmono m ((bumpV hf isCutoff_stdCutoff (Or.inl rfl)).vval
        isCutoff_stdCutoff (ℓ' + m) (hdm m) R) := by
  have h := van_split hf isCutoff_stdCutoff (Or.inl rfl) (platD_one isCutoff_stdCutoff)
    (fun s => by rw [one_mul]) (ℓ' + m) (hdm m) R
  have h1 := (resQ_eq_zero (ℓ := ℓ') (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioi 0)
    (hI := measurableSet_Ioi) (m := m)).2 (h.mono fun x hx hs => hx (by simpa using hs))
  rw [← map_smul, ← map_add, ← sub_eq_zero, ← map_sub]
  exact h1

lemma stepN_split (R : ℝ) (m : ℕ) :
    qNo ℓ' δ h0 hmono m (stepVec hf (ℓ' + m) (hdm m) (Or.inr rfl) (R / 2)) =
      c • qNo ℓ' δ h0 hmono m ((VecD.plat _ (-1) (platD_neg_one isCutoff_stdCutoff)).vval
        isCutoff_stdCutoff (ℓ' + m) (hdm m) R) +
      qNo ℓ' δ h0 hmono m ((bumpV hf isCutoff_stdCutoff (Or.inr rfl)).vval
        isCutoff_stdCutoff (ℓ' + m) (hdm m) R) := by
  have h := van_split hf isCutoff_stdCutoff (Or.inr rfl) (platD_neg_one isCutoff_stdCutoff)
    (fun s => by rw [beta_symm isCutoff_stdCutoff, neg_one_mul]) (ℓ' + m) (hdm m) R
  have h1 := (resQ_eq_zero (ℓ := ℓ') (δ := δ) (h0 := h0) (hmono := hmono) (I := Iio 0)
    (hI := measurableSet_Iio) (m := m)).2 (h.mono fun x hx hs => hx (by simpa using hs))
  rw [← map_smul, ← map_add, ← sub_eq_zero, ← map_sub]
  exact h1

lemma avX_tr {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ) (u : H (ℓ + m) (hdm m)) :
    avX ℓ δ h0 hmono hℓ a m (qPo ℓ δ h0 hmono m u) =
      trH (hk_m (by omega : 1 ≤ ℓ) m) (1 * glLength a / 2) u :=
  (avX_mk ha ha' m u).trans (congrArg (fun σ => trH _ σ u) (by ring))

lemma avY_tr {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ) (u : H (ℓ + m) (hdm m)) :
    avY ℓ δ h0 hmono hℓ a m (qNo ℓ δ h0 hmono m u) =
      trH (hk_m (by omega : 1 ≤ ℓ) m) (-1 * glLength a / 2) u :=
  (avY_mk ha ha' m u).trans (congrArg (fun σ => trH _ σ u) (by ring))

/-- **(M3), `ℝ⁺ → ℝ⁺`**, in the class for every `n`. -/
theorem isScFam_rkPP (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ (Hp) (Hp') (Metric.ball 0 (1 / 2)) (rkPP hf ℓ ℓ' δ h0 hmono hℓ) :=
  isScFam_rankOne isCutoff_stdCutoff (by omega) (by norm_num)
    (resQ ℓ' δ h0 hmono (Ioi 0) measurableSet_Ioi) hδ c _ _
    (resQ ℓ δ h0 hmono (Ioi 0) measurableSet_Ioi) (resQ_surjective _ _ _ _ _ _)
    (fun m x => avX_zero m x) (fun _ ha ha' m u => avX_tr ha ha' m u)
    (fun a _ _ m r => congrArg (r • ·) (stepP_split hf (glLength a) m)) n

/-- **(M3), `ℝ⁻ → ℝ⁺`**, in the class for every `n`. -/
theorem isScFam_rkPN (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ (Hn) (Hp') (Metric.ball 0 (1 / 2)) (rkPN hf ℓ ℓ' δ h0 hmono hℓ) :=
  isScFam_rankOne isCutoff_stdCutoff (by omega) (by norm_num)
    (resQ ℓ' δ h0 hmono (Ioi 0) measurableSet_Ioi) hδ c _ _
    (resQ ℓ δ h0 hmono (Iio 0) measurableSet_Iio) (resQ_surjective _ _ _ _ _ _)
    (fun m x => avY_zero m x) (fun _ ha ha' m u => avY_tr ha ha' m u)
    (fun a _ _ m r => congrArg (r • ·) (stepP_split hf (glLength a) m)) n

/-- **(M3), `ℝ⁺ → ℝ⁻`**, in the class for every `n`. -/
theorem isScFam_rkNP (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ (Hp) (Hn') (Metric.ball 0 (1 / 2)) (rkNP hf ℓ ℓ' δ h0 hmono hℓ) :=
  isScFam_rankOne isCutoff_stdCutoff (by omega) (by norm_num)
    (resQ ℓ' δ h0 hmono (Iio 0) measurableSet_Iio) hδ c _ _
    (resQ ℓ δ h0 hmono (Ioi 0) measurableSet_Ioi) (resQ_surjective _ _ _ _ _ _)
    (fun m x => avX_zero m x) (fun _ ha ha' m u => avX_tr ha ha' m u)
    (fun a _ _ m r => congrArg (r • ·) (stepN_split hf (glLength a) m)) n

/-- **(M3), `ℝ⁻ → ℝ⁻`**, in the class for every `n`. -/
theorem isScFam_rkNN (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ (Hn) (Hn') (Metric.ball 0 (1 / 2)) (rkNN hf ℓ ℓ' δ h0 hmono hℓ) :=
  isScFam_rankOne isCutoff_stdCutoff (by omega) (by norm_num)
    (resQ ℓ' δ h0 hmono (Iio 0) measurableSet_Iio) hδ c _ _
    (resQ ℓ δ h0 hmono (Iio 0) measurableSet_Iio) (resQ_surjective _ _ _ _ _ _)
    (fun m x => avY_zero m x) (fun _ ha ha' m u => avY_tr ha ha' m u)
    (fun a _ _ m r => congrArg (r • ·) (stepN_split hf (glLength a) m)) n

/-! ## 4. The sc-smooth maps, with values in `ℝ^ι` -/

variable (ι : Type) [Fintype ι]

/-- **(M3), `ℝ⁺ → ℝ⁺`**: `(a, h) ↦ f(s - R/2) ∮ h(R/2, t) dt` is sc-smooth, `0` at `a = 0`. -/
theorem isScSmooth_rkPP (hδ : 0 < δ 0) :
    IsScSmooth (famDom (vecSc ι (Hp)) (Metric.ball (0 : ℂ) (1 / 2)))
      (famMap fun a => vecOp (ι := ι) (rkPP hf ℓ ℓ' δ h0 hmono hℓ a)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_vec (isScFam_rkPP hf hδ n)

/-- **(M3), `ℝ⁻ → ℝ⁺`**: `(a, h) ↦ f(s - R/2) ∮ h(-R/2, t') dt'` is sc-smooth, `0` at `a = 0`. -/
theorem isScSmooth_rkPN (hδ : 0 < δ 0) :
    IsScSmooth (famDom (vecSc ι (Hn)) (Metric.ball (0 : ℂ) (1 / 2)))
      (famMap fun a => vecOp (ι := ι) (rkPN hf ℓ ℓ' δ h0 hmono hℓ a)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_vec (isScFam_rkPN hf hδ n)

/-- **(M3), `ℝ⁺ → ℝ⁻`**: `(a, h) ↦ f(-s' - R/2) ∮ h(R/2, t) dt` is sc-smooth, `0` at `a = 0`. -/
theorem isScSmooth_rkNP (hδ : 0 < δ 0) :
    IsScSmooth (famDom (vecSc ι (Hp)) (Metric.ball (0 : ℂ) (1 / 2)))
      (famMap fun a => vecOp (ι := ι) (rkNP hf ℓ ℓ' δ h0 hmono hℓ a)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_vec (isScFam_rkNP hf hδ n)

/-- **(M3), `ℝ⁻ → ℝ⁻`**: `(a, h) ↦ f(-s' - R/2) ∮ h(-R/2, t') dt'` is sc-smooth, `0` at `a = 0`. -/
theorem isScSmooth_rkNN (hδ : 0 < δ 0) :
    IsScSmooth (famDom (vecSc ι (Hn)) (Metric.ball (0 : ℂ) (1 / 2)))
      (famMap fun a => vecOp (ι := ι) (rkNN hf ℓ ℓ' δ h0 hmono hℓ a)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_vec (isScFam_rkNN hf hδ n)

end Four

end SFT
