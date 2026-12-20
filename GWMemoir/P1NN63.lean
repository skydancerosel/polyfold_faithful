import GWMemoir.P1NN62
import GWMemoir.GlueFilledOps
import GWMemoir.LevelsNodesFredholm

/-!
# The window around the middle of the neck: extraction and placement families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 47–52, the
cylinder `Z_a`, `R = φ(|a|)`, the shifts `u(s − R, t − ϑ)`), for the transitions between two
ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (Lemmas 3.14–3.17, Prop 3.12, Thm 3.13).

The deviation of the convex combination under a target change (`GWMemoir.P1NN61`) lives on the
window `|s − R/2| ≤ 1` of the neck.  It is read in the window coordinate `σ = s − R/2` through

* the **extraction** `u ↦ ψ(σ) u(σ + R/2, t)` and `v ↦ ψ(σ) v(σ − R/2, t − ϑ)` (`ψ = 1` on
  `[−3, 3]`, `0` for `|σ| ≥ 5`), of size `e^{−δ_m R/2}` on `H^{3+m,δ_m}`
  (`p1ndt_norm_psi_shH_le`), possibly with the factor `e^{κR}`;
* the **placement** `z ↦ e^{−2κR} z(s − R/2, t)` and `z ↦ e^{−2κR} z(s + R/2, t + ϑ)`, of size
  `e^{(δ_m/2 − 2κ)R}`.

Both are shift families of `GWMemoir.P1NN62` (`P1ndtXT`), hence in the class `IsScFam n`, under
the condition on the weights (`P1ndtWt δ κ D`): `2κ < δ_0`, `δ_m ≤ D < 4κ` for all `m`.  The
weights `δ_m = π − 1/(m + 2)` of the nodal levels satisfy it with `κ = 1`, `D = π`
(`p1ndtWt_nodeWeights`).

* `p1ndtPsi`, `p1ndtChi`: the cut-offs; `p1ndtMulSc`: multiplication by `ψ` on `Zs 3`;
* `p1ndtAU`, `p1ndtAV`, `p1ndtAP`, `p1ndtAM`: the shifts `(∓R/2, 0)`, `(R/2, ϑ)`, `(−R/2, −ϑ)`;
* `p1ndtExtU`, `p1ndtExtV` (`ν ∈ {0, κ}`), `p1ndtPlP`, `p1ndtPlM` (`ν = −2κ`): the data;
* `isScFam_p1ndtExtU` etc.: the families with coefficient `1` are in `IsScFam n`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open scoped ContDiff ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The cut-offs -/

/-- `ψ`: `1` on `[−3, 3]`, `0` for `|s| ≥ 5`. -/
def p1ndtPsi : ℝ → ℝ := (exists_win (ρ := 3) (by norm_num)).choose

lemma p1ndt_psi_spec : ContDiff ℝ ∞ p1ndtPsi ∧ (∀ s, 3 + 2 ≤ |s| → p1ndtPsi s = 0) ∧
    (∀ s ∈ Icc (-3 : ℝ) 3, p1ndtPsi s = 1) :=
  (exists_win (ρ := 3) (by norm_num)).choose_spec

/-- `χ`: `1` on `[−1, 1]`, `0` for `|s| ≥ 3`. -/
def p1ndtChi : ℝ → ℝ := (exists_win (ρ := 1) (by norm_num)).choose

lemma p1ndt_chi_spec : ContDiff ℝ ∞ p1ndtChi ∧ (∀ s, 1 + 2 ≤ |s| → p1ndtChi s = 0) ∧
    (∀ s ∈ Icc (-1 : ℝ) 1, p1ndtChi s = 1) :=
  (exists_win (ρ := 1) (by norm_num)).choose_spec

lemma p1ndt_mult_psi (m : ℕ) : Mult m p1ndtPsi :=
  mult_of_hasCompactSupport p1ndt_psi_spec.1 (win_hasCompactSupport p1ndt_psi_spec.2.1) m

/-- `ψ = 1` where `χ ≠ 0`. -/
lemma p1ndt_psi_of_chi {s : ℝ} (h : p1ndtChi s ≠ 0) : p1ndtPsi s = 1 := by
  refine p1ndt_psi_spec.2.2 s ?_
  by_contra hs
  refine h (p1ndt_chi_spec.2.1 s ?_)
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with hs | hs
  · rw [le_abs']; left; linarith
  · rw [le_abs']; right; linarith

/-! ## 2. The decay of the extraction -/

section Decay

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- A bound for the derivatives of `ψ` up to order `k`. -/
def p1ndtCψ (k : ℕ) : ℝ := max (p1ndt_mult_psi k).bdd.choose 0

lemma p1ndt_cψ_spec (k : ℕ) : ∀ i ≤ k, ∀ s, |iteratedDeriv i p1ndtPsi s| ≤ p1ndtCψ k :=
  fun i hi s => ((p1ndt_mult_psi k).bdd.choose_spec i hi s).trans (le_max_left _ _)

/-- The constant of the extraction bound. -/
def p1ndtKψ (k : ℕ) (d : ℝ) : ℝ :=
  multK k (p1ndtCψ k * Real.exp (10 * d)) * Fintype.card (CylinderSobolev.idx k)

lemma p1ndtKψ_nonneg (k : ℕ) (d : ℝ) : 0 ≤ p1ndtKψ k d := by
  unfold p1ndtKψ
  have : 0 ≤ p1ndtCψ k := le_max_right _ _
  exact mul_nonneg (multK_nonneg k (by positivity)) (Nat.cast_nonneg _)

/-- **The extraction is small**: `‖ψ(s) u(s − c, t − θ)‖_{k,d} ≤ K e^{−d|c|} ‖u‖_{k,d}`. -/
theorem p1ndt_norm_psi_shH_le (c θ : ℝ) (u : H k hd) :
    ‖mulHL (hδ := hd) p1ndtPsi (p1ndt_mult_psi k) (shH c θ u)‖ ≤
      p1ndtKψ k d * Real.exp (-(d * |c|)) * ‖u‖ := by
  set B : ℝ := Real.exp (10 * d) * Real.exp (-(d * |c|))
  set M : ℝ := p1ndtCψ k * B
  have hC0 : 0 ≤ p1ndtCψ k := le_max_right _ _
  have hB : 0 ≤ B := by positivity
  have hω : Measurable fun s => guE d (s - c) := measurable_guE_sub d c
  have hcase : ∀ i ≤ k, ∀ s, iteratedDeriv i p1ndtPsi s = 0 ∨
      guE d s ≤ B * guE d (s - c) := by
    intro i _ s
    by_cases hs : 5 < |s|
    · left
      exact win_deriv_zero (fun s h => p1ndt_psi_spec.2.1 s (by norm_num; linarith)) i hs
    · right
      push_neg at hs
      simp only [B, guE, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : |c| ≤ |s| + |s - c| := by
        have := abs_sub s (s - c)
        rwa [sub_sub_cancel] at this
      nlinarith [abs_nonneg s, abs_nonneg (s - c)]
  have hM : ∀ i ≤ k, ∀ s, |guE d s * iteratedDeriv i p1ndtPsi s| ≤
      (p1ndtCψ k * B) * |(fun s => guE d (s - c)) s| :=
    multHyp hC0 hB (p1ndt_cψ_spec k) (fun s => (guE_pos d s).le) hcase
  have h1 := ofReal_norm_le_guSum (mulHL (hδ := hd) p1ndtPsi (p1ndt_mult_psi k) (shH c θ u))
  have h2 := guSum_mulHL hω (p1ndt_mult_psi k) (mul_nonneg hC0 hB) hM (shH c θ u)
  have h3 : guSum (fun s => guE d (s - c)) (shH c θ u) ≤ guSum (guE d) u :=
    guSum_shH (measurable_guE d) (fun s => le_rfl) θ u
  have h4 := guSum_guE_le u
  have h5 : ENNReal.ofReal ‖mulHL (hδ := hd) p1ndtPsi (p1ndt_mult_psi k) (shH c θ u)‖ ≤
      ENNReal.ofReal (p1ndtKψ k d * Real.exp (-(d * |c|)) * ‖u‖) := by
    refine h1.trans (h2.trans ((mul_le_mul_right h3 _).trans
      ((mul_le_mul_right h4 _).trans (le_of_eq ?_))))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (multK_nonneg k (mul_nonneg hC0 hB))]
    congr 1
    simp only [p1ndtKψ, multK, M, B]
    ring
  exact (ENNReal.ofReal_le_ofReal_iff (by
    exact mul_nonneg (mul_nonneg (p1ndtKψ_nonneg k d) (Real.exp_pos _).le)
      (norm_nonneg _))).1 h5

end Decay

/-! ## 3. The weights -/

/-- **The condition on the weights**: `2κ < δ_0` (extraction with `e^{κR}`) and
`δ_m ≤ D < 4κ` (placement with `e^{−2κR}`). -/
structure P1ndtWt (δ : ℕ → ℝ) (κ D : ℝ) : Prop where
  pos : 0 < κ
  lo : 2 * κ < δ 0
  bdd : ∀ m, δ m ≤ D
  hi : D < 4 * κ

/-- **The weights of the nodal levels satisfy the condition** with `κ = 1`, `D = π`. -/
theorem p1ndtWt_nodeWeights : P1ndtWt nodeWeights 1 Real.pi := by
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  refine ⟨one_pos, ?_, fun m => ?_, by linarith⟩
  · simp only [nodeWeights, Nat.cast_zero, zero_add]; linarith
  · simp only [nodeWeights]
    have : 0 < 1 / ((m : ℝ) + 2) := by positivity
    linarith

/-! ## 4. The shifts -/

/-- `c ↦ (−c₁/2, 0)`. -/
def p1ndtAU : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-(1 / 2 : ℝ)) • (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- `c ↦ (c₁/2, c₂)`. -/
def p1ndtAV : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- `c ↦ (c₁/2, 0)`. -/
def p1ndtAP : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- `c ↦ (−c₁/2, −c₂)`. -/
def p1ndtAM : ℝ × ℝ →L[ℝ] ℝ × ℝ := -p1ndtAV

@[simp] lemma p1ndtAU_apply (c : ℝ × ℝ) : p1ndtAU c = (-(c.1 / 2), 0) := by
  simp [p1ndtAU]; ring
@[simp] lemma p1ndtAV_apply (c : ℝ × ℝ) : p1ndtAV c = (c.1 / 2, c.2) := by
  simp [p1ndtAV]; ring
@[simp] lemma p1ndtAP_apply (c : ℝ × ℝ) : p1ndtAP c = (c.1 / 2, 0) := by
  simp [p1ndtAP]; ring
@[simp] lemma p1ndtAM_apply (c : ℝ × ℝ) : p1ndtAM c = (-(c.1 / 2), -c.2) := by
  simp [p1ndtAM]

/-! ## 5. The data -/

section Data

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {κ D : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m

variable (δ h0 hmono) in
/-- Multiplication by `ψ` on `Zs 3`. -/
def p1ndtMulSc : ScOperator (Zs δ h0 hmono 3) (Zs δ h0 hmono 3) :=
  ofValSc (fun m => mulHL p1ndtPsi (p1ndt_mult_psi (3 + m)))
    fun _ x y h => val_mulHL_eq _ _ _ x y h

lemma p1ndtMulSc_apply (m : ℕ) (z : (Zs δ h0 hmono 3) m) :
    p1ndtMulSc δ h0 hmono m z = (mulHL p1ndtPsi (p1ndt_mult_psi (3 + m)) :
      H (3 + m) (hdm m) →L[ℝ] H (3 + m) (hdm m)) z := rfl

lemma p1ndt_sh_per_U (c : ℝ × ℝ) (j : ℤ) (m : ℕ) (z : (Zs δ h0 hmono 3) m) :
    p1ndtSh δ h0 hmono 3 (p1ndtAU (c.1, c.2 + j)) m z = p1ndtSh δ h0 hmono 3 (p1ndtAU c) m z := by
  simp

lemma p1ndt_sh_per_P (c : ℝ × ℝ) (j : ℤ) (m : ℕ) (z : (Zs δ h0 hmono 3) m) :
    p1ndtSh δ h0 hmono 3 (p1ndtAP (c.1, c.2 + j)) m z = p1ndtSh δ h0 hmono 3 (p1ndtAP c) m z := by
  simp

lemma p1ndt_sh_per_V (c : ℝ × ℝ) (j : ℤ) (m : ℕ) (z : (Zs δ h0 hmono 3) m) :
    p1ndtSh δ h0 hmono 3 (p1ndtAV (c.1, c.2 + j)) m z = p1ndtSh δ h0 hmono 3 (p1ndtAV c) m z := by
  rw [p1ndtSh_apply, p1ndtSh_apply, p1ndtAV_apply, p1ndtAV_apply]
  exact shH_int _ _ j z

lemma p1ndt_sh_per_M (c : ℝ × ℝ) (j : ℤ) (m : ℕ) (z : (Zs δ h0 hmono 3) m) :
    p1ndtSh δ h0 hmono 3 (p1ndtAM (c.1, c.2 + j)) m z = p1ndtSh δ h0 hmono 3 (p1ndtAM c) m z := by
  rw [p1ndtSh_apply, p1ndtSh_apply, p1ndtAM_apply, p1ndtAM_apply]
  have e : -(c.2 + (j : ℝ)) = -c.2 + ((-j : ℤ) : ℝ) := by push_cast; ring
  simp only at e ⊢
  rw [e]
  exact shH_int _ _ (-j) z

/-- The extraction bound in exponential form. -/
lemma p1ndt_ext_dec (hW : P1ndtWt δ κ D) {ν : ℝ} (hν : ν ≤ κ) (α : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hα : ∀ c : ℝ × ℝ, |(α c).1| = c.1 / 2 ∨ c.1 < 0) :
    ∀ m, ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, 2 ≤ c.1 → ∀ z : (Zs δ h0 hmono 3) m,
      Real.exp (ν * c.1) * ‖p1ndtMulSc δ h0 hmono m (p1ndtSh δ h0 hmono 3 (α c) m z)‖ ≤
        K * Real.exp (-((δ 0 / 2 - κ) * c.1)) * ‖z‖ := by
  refine fun m => ⟨p1ndtKψ (3 + m) (δ m), p1ndtKψ_nonneg _ _, fun c hc z => ?_⟩
  rw [p1ndtMulSc_apply, p1ndtSh_apply]
  have hb := p1ndt_norm_psi_shH_le (hd := hdm m) (α c).1 (α c).2 z
  have hαc : |(α c).1| = c.1 / 2 := (hα c).resolve_right (by linarith)
  rw [hαc] at hb
  have hδm : δ 0 ≤ δ m := hmono.monotone (Nat.zero_le m)
  have he : Real.exp (ν * c.1) * Real.exp (-(δ m * (c.1 / 2))) ≤
      Real.exp (-((δ 0 / 2 - κ) * c.1)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc Real.exp (ν * c.1) * ‖(mulHL p1ndtPsi (p1ndt_mult_psi (3 + m)) :
        H (3 + m) (hdm m) →L[ℝ] H (3 + m) (hdm m)) (shH (α c).1 (α c).2 z)‖
      ≤ Real.exp (ν * c.1) * (p1ndtKψ (3 + m) (δ m) * Real.exp (-(δ m * (c.1 / 2))) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = p1ndtKψ (3 + m) (δ m) * (Real.exp (ν * c.1) * Real.exp (-(δ m * (c.1 / 2)))) * ‖z‖ := by
        ring
    _ ≤ p1ndtKψ (3 + m) (δ m) * Real.exp (-((δ 0 / 2 - κ) * c.1)) * ‖z‖ := by
        gcongr
        exact p1ndtKψ_nonneg _ _

/-- The placement bound in exponential form. -/
lemma p1ndt_pl_dec (hW : P1ndtWt δ κ D) (α : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hα : ∀ c : ℝ × ℝ, |(α c).1| = c.1 / 2 ∨ c.1 < 0) :
    ∀ m, ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, 2 ≤ c.1 → ∀ z : (Zs δ h0 hmono 3) m,
      Real.exp (-(2 * κ) * c.1) * ‖ScOperator.id (Zs δ h0 hmono 3) m
        (p1ndtSh δ h0 hmono 3 (α c) m z)‖ ≤ K * Real.exp (-((2 * κ - D / 2) * c.1)) * ‖z‖ := by
  refine fun m => ⟨Fintype.card (CylinderSobolev.idx (3 + m)), Nat.cast_nonneg _,
    fun c hc z => ?_⟩
  change Real.exp (-(2 * κ) * c.1) * ‖p1ndtSh δ h0 hmono 3 (α c) m z‖ ≤ _
  rw [p1ndtSh_apply]
  have hb := norm_shH_le (k := 3 + m) (hd := hdm m) (α c).1 (α c).2 z
  have hαc : |(α c).1| = c.1 / 2 := (hα c).resolve_right (by linarith)
  rw [hαc] at hb
  have hδm : δ m ≤ D := hW.bdd m
  have he : Real.exp (-(2 * κ) * c.1) * Real.exp (δ m * (c.1 / 2)) ≤
      Real.exp (-((2 * κ - D / 2) * c.1)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc Real.exp (-(2 * κ) * c.1) * ‖(shH (α c).1 (α c).2 :
        H (3 + m) (hdm m) →L[ℝ] H (3 + m) (hdm m)) z‖
      ≤ Real.exp (-(2 * κ) * c.1) * (Fintype.card (CylinderSobolev.idx (3 + m)) *
          Real.exp (δ m * (c.1 / 2)) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = Fintype.card (CylinderSobolev.idx (3 + m)) * (Real.exp (-(2 * κ) * c.1) *
          Real.exp (δ m * (c.1 / 2))) * ‖z‖ := by ring
    _ ≤ Fintype.card (CylinderSobolev.idx (3 + m)) * Real.exp (-((2 * κ - D / 2) * c.1)) * ‖z‖ := by
        gcongr

lemma p1ndt_absU (c : ℝ × ℝ) : |(p1ndtAU c).1| = c.1 / 2 ∨ c.1 < 0 := by
  rcases lt_or_ge c.1 0 with h | h
  · exact Or.inr h
  · left; simp only [p1ndtAU_apply, abs_neg]; exact abs_of_nonneg (by linarith)

lemma p1ndt_absV (c : ℝ × ℝ) : |(p1ndtAV c).1| = c.1 / 2 ∨ c.1 < 0 := by
  rcases lt_or_ge c.1 0 with h | h
  · exact Or.inr h
  · left; simp only [p1ndtAV_apply]; exact abs_of_nonneg (by linarith)

lemma p1ndt_absP (c : ℝ × ℝ) : |(p1ndtAP c).1| = c.1 / 2 ∨ c.1 < 0 := by
  rcases lt_or_ge c.1 0 with h | h
  · exact Or.inr h
  · left; simp only [p1ndtAP_apply]; exact abs_of_nonneg (by linarith)

lemma p1ndt_absM (c : ℝ × ℝ) : |(p1ndtAM c).1| = c.1 / 2 ∨ c.1 < 0 := by
  rcases lt_or_ge c.1 0 with h | h
  · exact Or.inr h
  · left; simp only [p1ndtAM_apply, abs_neg]; exact abs_of_nonneg (by linarith)

variable (δ h0 hmono)

/-- **Extraction from the plus side**: `u ↦ e^{νR} ψ(σ) u(σ + R/2, t)`. -/
def p1ndtExtU (hW : P1ndtWt δ κ D) (ν : ℝ) (hν : ν ≤ κ) : P1ndtXT δ h0 hmono (Zs δ h0 hmono 3) where
  k := 3
  L := p1ndtMulSc δ h0 hmono
  α := p1ndtAU
  ν := ν
  dec := ⟨δ 0 / 2 - κ, by linarith [hW.lo],
    p1ndt_ext_dec (h0 := h0) (hmono := hmono) hW hν p1ndtAU p1ndt_absU⟩
  per := p1ndt_sh_per_U

/-- **Extraction from the minus side**: `v ↦ e^{νR} ψ(σ) v(σ − R/2, t − ϑ)`. -/
def p1ndtExtV (hW : P1ndtWt δ κ D) (ν : ℝ) (hν : ν ≤ κ) : P1ndtXT δ h0 hmono (Zs δ h0 hmono 3) where
  k := 3
  L := p1ndtMulSc δ h0 hmono
  α := p1ndtAV
  ν := ν
  dec := ⟨δ 0 / 2 - κ, by linarith [hW.lo],
    p1ndt_ext_dec (h0 := h0) (hmono := hmono) hW hν p1ndtAV p1ndt_absV⟩
  per := p1ndt_sh_per_V

/-- **Placement on the plus side**: `z ↦ e^{−2κR} z(s − R/2, t)`. -/
def p1ndtPlP (hW : P1ndtWt δ κ D) : P1ndtXT δ h0 hmono (Zs δ h0 hmono 3) where
  k := 3
  L := ScOperator.id _
  α := p1ndtAP
  ν := -(2 * κ)
  dec := ⟨2 * κ - D / 2, by linarith [hW.hi],
    p1ndt_pl_dec (h0 := h0) (hmono := hmono) hW p1ndtAP p1ndt_absP⟩
  per := p1ndt_sh_per_P

/-- **Placement on the minus side**: `z ↦ e^{−2κR} z(s' + R/2, t' + ϑ)`. -/
def p1ndtPlM (hW : P1ndtWt δ κ D) : P1ndtXT δ h0 hmono (Zs δ h0 hmono 3) where
  k := 3
  L := ScOperator.id _
  α := p1ndtAM
  ν := -(2 * κ)
  dec := ⟨2 * κ - D / 2, by linarith [hW.hi],
    p1ndt_pl_dec (h0 := h0) (hmono := hmono) hW p1ndtAM p1ndt_absM⟩
  per := p1ndt_sh_per_M

end Data

/-! ## 6. The families -/

section Fam

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {κ D : ℝ}

/-- The parameter set `0 < |a| < 1/2` and its closure point `a = 0`: `B = {|a| < 1/2}`. -/
abbrev p1ndtBall : Set ℂ := ballπ (ContinuousLinearMap.id ℝ ℂ)

/-- A shift family with coefficient `1`, on `ℂ`. -/
abbrev p1ndtF {Y : ScBanach} (t : P1ndtXT δ h0 hmono Y) : ℂ → ScOperator (Zs δ h0 hmono t.k) Y :=
  p1ndtFam (ContinuousLinearMap.id ℝ ℂ) (fun _ => (1 : ℝ)) t

theorem isScFam_p1ndtF {Y : ScBanach} (t : P1ndtXT δ h0 hmono Y) (n : ℕ) :
    IsScFam n ℂ (Zs δ h0 hmono t.k) Y p1ndtBall (p1ndtF t) :=
  isScFam_p1ndt n _ t (Coef.const n _ 1)

/-- At `a = 0` (and off the ball) the families vanish. -/
lemma p1ndtF_zero {Y : ScBanach} (t : P1ndtXT δ h0 hmono Y) (m : ℕ) (x : (Zs δ h0 hmono t.k) m) :
    p1ndtF t 0 m x = 0 :=
  p1ndtFam_of_not t (fun h => h.1 rfl) m x

/-- For `0 < |a| < 1/2`: `e^{νR} L(τ_{α(R, ϑ)} x)`. -/
lemma p1ndtF_of_mem {Y : ScBanach} (t : P1ndtXT δ h0 hmono Y) {a : ℂ} (ha : a ≠ 0)
    (ha' : ‖a‖ < 1 / 2) (m : ℕ) (x : (Zs δ h0 hmono t.k) m) :
    p1ndtF t a m x = Real.exp (t.ν * glLength a) •
      t.L m (p1ndtSh δ h0 hmono t.k (t.α (cc a)) m x) := by
  have : a ∈ omg (ContinuousLinearMap.id ℝ ℂ) := ⟨ha, ha'⟩
  rw [p1ndtF, p1ndtFam_of_mem t this, one_mul]; rfl

end Fam

end GWMemoir
