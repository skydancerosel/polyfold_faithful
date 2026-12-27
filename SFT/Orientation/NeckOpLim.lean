import SFT.Orientation.NeckFill
import SFT.Orientation.FillOps
import SFT.Orientation.FillLift
import SFT.Building.NeckRead
import SFT.Building.IndexSpliceSurface

/-!
# The patched operator on a surface with long necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 2.50, §18.4; HWZ, *Applications of Polyfold Theory I*, §4.3–4.5.

`D + ∑_n η'_n (L_n - L_n(0)) ρ_n` is the operator `D` on the surface with the filled operators `L_n` in the necks. For long necks it is near `(1 + ∑_n Q_n)(D + ∑_n A_n)`, with the operators `A_n` of order zero and the changes `Q_n` of the values from `NeckAlgebra`.

* `tendsto_ordS`: `A_n → 0` strongly.
* `tendsto_op_haf`: the patched operator is near `(1 + ∑_n η'_n (1 - ρ_a) ρ'_n)(D + Z + ∑_n A_n)`, `Z` a compact operator.
* `tgtS`: the change `1 + ∑_n η'_n (κ̂_a - ρ_a) ρ'_n` of the target; `exists_tgtS_bound`: it is bounded near the building.
* **`tendsto_tgt_op`**: after the change of the target the patched operator is near `(1 + ∑_n Q_n)(D + Z + ∑_n A_n)` in the operator norm.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric Module
open GWMemoir GWMemoir.Neck Polyfold Polyfold.CylinderSobolev SFT.Fredholm SFT.Filler

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle
open SFT.Orbit (CRData)

/-! ## 1. The two parts of the change of the values -/

section Ops

variable {ι : Type} [Fintype ι] {ℓ : ℕ} {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `1 - ρ_a`. -/
def hafOp (a : ℂ) (m : ℕ) : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m := ContinuousLinearMap.id ℝ _ - rhoOp ℓ δ h0 hmono hβ a m

/-- `κ̂_a - ρ_a`. -/
def difOp (a : ℂ) (m : ℕ) : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m := SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m - rhoOp ℓ δ h0 hmono hβ a m

variable {h0 hmono} {m : ℕ}

theorem hafOp_apply (a : ℂ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : hafOp h0 hmono hβ a m x = x - rhoOp ℓ δ h0 hmono hβ a m x := rfl

theorem difOp_apply (a : ℂ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : difOp h0 hmono hβ a m x = SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x - rhoOp ℓ δ h0 hmono hβ a m x := rfl

/-- `Q_a = (κ̂_a - ρ_a) + (1 - ρ_a)`. -/
theorem difOp_add_hafOp (a : ℂ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : difOp h0 hmono hβ a m x + hafOp h0 hmono hβ a m x = chgOp h0 hmono hβ a m x := by
  rw [difOp_apply, hafOp_apply, chgOp_apply]; module

/-- `(κ̂_a - ρ_a)(1 - ρ_a) = 0`. -/
theorem difOp_hafOp {a : ℂ} (ha : ‖a‖ < 1 / 4) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : difOp h0 hmono hβ a m (hafOp h0 hmono hβ a m x) = 0 := by
  rw [difOp_apply, hafOp_apply, map_sub, map_sub, gluCut_rhoOp (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := Option ι) hβ ha x, rhoOp_idem (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := Option ι) hβ (ha.trans (by norm_num)) m x, sub_self, sub_self, sub_self]

variable (hk : 2 ≤ ℓ + m) {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}

include hβ ha ha' in
/-- `ρ_a x = x` if `x` is zero for `s ≥ R/2 - 3`. -/
theorem rhoOp_eq_self (hL : 6 ≤ glLength a) (hf : IsRep hk x f) (hf0 : ∀ b (y : ℝ × ℝ), 0 < y.1 → glLength a / 2 - 3 ≤ y.1 → f b y = 0) : rhoOp ℓ δ h0 hmono hβ a m x = x := by
  obtain ⟨f₂, h2⟩ := SFT.Filler.exists_isRep_one hk (rhoOp ℓ δ h0 hmono hβ a m x)
  refine h2.unique hf fun b y hy => ?_
  rcases le_or_gt y.1 (glLength a / 2 - 1) with h | h
  · exact rhoOp_near hβ hk ha ha' hf h2 b hy h
  rw [hf0 b y hy (by linarith)]
  rcases le_or_gt (glLength a / 2 + 1) y.1 with h' | h'
  · exact rhoOp_far hβ hk ha ha' h2 b h'
  have key : ∀ z : ℝ × ℝ, glLength a / 2 - 1 < z.1 → z.1 < glLength a / 2 + 1 → f₂ true z = 0 ∧ f₂ false ((glLength a, glTwist a) - z) = 0 := fun z hz1 hz2 => by
    have k1 := gluR_rhoOp hk hβ ha (ha'.trans (by norm_num)) hf h2 (y := z) ⟨by linarith, by linarith⟩
    have k2 := antR_rhoOp hk hβ ha (ha'.trans (by norm_num)) h2 z
    rw [gluR, gluR, hf0 true z (by linarith) (by linarith), hf0 (!true) _ (by simp only [Prod.fst_sub]; linarith) (by simp only [Prod.fst_sub]; linarith), smul_zero, smul_zero, add_zero] at k1
    rw [antR] at k2
    change β (z.1 - glLength a / 2) • f₂ true z + (1 - β (z.1 - glLength a / 2)) • f₂ false ((glLength a, glTwist a) - z) = 0 at k1
    set b := β (z.1 - glLength a / 2)
    have hΔ : b ^ 2 + (1 - b) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * b - 1)]
    constructor
    · refine (smul_eq_zero.1 ?_).resolve_left hΔ
      linear_combination (norm := module) b • k1 - (1 - b) • k2
    · refine (smul_eq_zero.1 ?_).resolve_left hΔ
      linear_combination (norm := module) (1 - b) • k1 + b • k2
  cases b
  · have := (key ((glLength a, glTwist a) - y) (by simp only [Prod.fst_sub]; linarith) (by simp only [Prod.fst_sub]; linarith)).2
    rwa [sub_sub_cancel] at this
  · exact (key y h h').1

include ha ha' in
theorem hafOp_eq_zero (hL : 6 ≤ glLength a) (hf : IsRep hk x f) (hf0 : ∀ b (y : ℝ × ℝ), 0 < y.1 → glLength a / 2 - 3 ≤ y.1 → f b y = 0) : hafOp h0 hmono hβ a m x = 0 := by
  rw [hafOp_apply, rhoOp_eq_self hβ hk ha ha' hL hf hf0, sub_self]

include ha ha' in
theorem difOp_eq_zero (hL : 6 ≤ glLength a) (hf : IsRep hk x f) (hf0 : ∀ b (y : ℝ × ℝ), 0 < y.1 → glLength a / 2 - 3 ≤ y.1 → f b y = 0) : difOp h0 hmono hβ a m x = 0 := by
  have h1 := difOp_add_hafOp (h0 := h0) (hmono := hmono) hβ a x
  rwa [hafOp_eq_zero hβ hk ha ha' hL hf hf0, add_zero, chgOp_eq_zero hβ hk ha ha' hL hf hf0] at h1

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ] (N : NeckData P (Option ι) κ) (h1 : (0 : P) ∈ N.D)

variable (h0 hmono m) in
include h1 in
/-- `ρ_{a(v)}` and `κ̂_{a(v)}` are bounded for `v` near `0`. -/
theorem exists_part_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in 𝓝 (0 : P), ‖hafOp (ι := ι) (ℓ := ℓ) h0 hmono hβ (N.a v) m‖ ≤ C ∧ ‖difOp (ι := ι) (ℓ := ℓ) h0 hmono hβ (N.a v) m‖ ≤ C := by
  have hD := N.isOpen_D.mem_nhds h1
  obtain ⟨C₁, hC₁, r₁, hr₁, g1⟩ := exists_uniform_bound hD (T := fun v => SFT.gluCut ℓ δ h0 hmono hβ (Option ι) (N.a v) m) ((N.isScFam_a (SFT.quarter_le_stepRad (by norm_num)) (isScFam_gluCut (ℓ := ℓ) (h0 := h0) (hmono := hmono) (ι := Option ι) hβ 0)).famC m)
  obtain ⟨C₂, hC₂, r₂, hr₂, g2⟩ := exists_uniform_bound hD (T := fun v => rhoOp ℓ δ h0 hmono hβ (N.a v) m) ((N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0 hmono (ι := Option ι) hβ 0)).famC m)
  refine ⟨1 + C₁ + C₂, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hr₁, Metric.ball_mem_nhds 0 hr₂] with v h1 h2
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [hafOp_apply]
    nlinarith [norm_sub_le x (rhoOp ℓ δ h0 hmono hβ (N.a v) m x), g2 v (mem_ball_zero_iff.1 h2) x, norm_nonneg x]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [difOp_apply]
    nlinarith [norm_sub_le (SFT.gluCut ℓ δ h0 hmono hβ (Option ι) (N.a v) m x) (rhoOp ℓ δ h0 hmono hβ (N.a v) m x), g1 v (mem_ball_zero_iff.1 h1) x, g2 v (mem_ball_zero_iff.1 h2) x, norm_nonneg x]

include h1 in
/-- `(1 - ρ_{a(v)}) x → 0`. -/
theorem tendsto_hafOp (ha : N.a 0 = 0) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : Tendsto (fun v => hafOp h0 hmono hβ (N.a v) m x) (𝓝 0) (𝓝 0) := by
  have hD := N.isOpen_D.mem_nhds h1
  have c2 := (N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0 hmono (ι := Option ι) hβ 0)).famC m
  have c := (c2.comp (f := fun v : P => (v, x)) (s := N.D) (by fun_prop) fun v hv => ⟨hv, mem_univ _⟩).continuousAt hD
  have c' : Tendsto (fun v => rhoOp ℓ δ h0 hmono hβ (N.a v) m x) (𝓝 0) (𝓝 x) := by
    have := c.tendsto
    simp only [comp_apply] at this
    rwa [ha, rhoOp_zero] at this
  have := tendsto_const_nhds (x := x).sub c'
  rwa [sub_self] at this

/-- `1 - ρ_a` is a projection. -/
theorem hafOp_idem {a : ℂ} (ha : ‖a‖ < 1 / 4) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : hafOp h0 hmono hβ a m (hafOp h0 hmono hβ a m x) = hafOp h0 hmono hβ a m x := by
  rw [hafOp_apply, hafOp_apply, map_sub, rhoOp_idem (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := Option ι) hβ (ha.trans (by norm_num)) m x, sub_self, sub_zero]

end Ops

section Strong

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ] {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) {τ : ℝ} (hC : IsCRNeck N Dx Dy τ) (h1 : (0 : P) ∈ N.D ∩ N.C) (ha : N.a 0 = 0)

include hh hC h1 ha in
/-- **`N_v x → 0`** for `v → 0`, `a(v) ≠ 0`. -/
theorem tendsto_neckN_strong (m : ℕ) (x : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : Tendsto (fun v => neckN N Dx Dy hℓ δ h0 hmono hβ v m x) (neckFilter N) (𝓝 0) := by
  have t0 : Tendsto (fun v : P => v) (neckFilter N) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨C, -, hC'⟩ := exists_part_bound (ℓ := ℓ) h0.le hmono (m := m) hβ N h1.1
  have hsm : ∀ᶠ v in neckFilter N, ‖N.a v‖ < 1 / 4 := by filter_upwards [self_mem_nhdsWithin] with v hv using N.small _ hv.1.1
  have e2 : linGlued N Dx Dy hℓ δ h0 hmono hβ hh 0 m = linPairAt Dx Dy hℓ δ h0 hmono 0 hh m := ContinuousLinearMap.ext fun k => linGlued_of_zero N Dx Dy hℓ δ h0 hmono hβ hh ha m k
  refine tendsto_order_strong (L := fun v => linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m) (L₀ := linPairAt Dx Dy hℓ δ h0 hmono 0 hh m) (p := fun v => if ‖N.a v‖ < 1 / 4 then hafOp h0.le hmono hβ (N.a v) m else 0) (fun v y => ?_) ⟨max C 0, ?_⟩ (fun y => ?_) ?_ x ?_
  · by_cases h : ‖N.a v‖ < 1 / 4
    · simp only [if_pos h]; exact hafOp_idem hβ h y
    · simp only [if_neg h, _root_.zero_apply]
  · filter_upwards [t0.eventually hC'] with v hv
    split_ifs
    · exact hv.1.trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _
  · refine ((tendsto_hafOp hβ N h1.1 ha y).comp t0).congr' ?_
    filter_upwards [hsm] with v hv
    simp only [if_pos hv]; rfl
  · refine (tendsto_linGlued_neckN hℓ δ h0 hmono hβ hh hC h1 ha m).congr' ?_
    filter_upwards [hsm] with v hv
    simp only [if_pos hv]
    refine congrArg (fun T => ‖_ - ContinuousLinearMap.comp T _‖) (ContinuousLinearMap.ext fun x => ?_)
    rw [dblOp_apply]; change _ = x + (x - _); module
  · rw [← e2]
    have h2 : Tendsto (fun v : ↥(N.D ∩ N.C) => linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m x) (𝓝 ⟨0, h1⟩) (𝓝 (linGlued N Dx Dy hℓ δ h0 hmono hβ hh 0 m x)) := (strongly_linGlued N Dx Dy hℓ δ h0 hmono hβ hh ⟨0, h1⟩ m).tendsto_apply x
    have h3 : Tendsto (fun v => linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m x) (𝓝[N.D ∩ N.C] 0) (𝓝 (linGlued N Dx Dy hℓ δ h0 hmono hβ hh 0 m x)) := by
      rw [nhdsWithin_eq_map_subtype_coe h1]
      exact tendsto_map'_iff.2 h2
    exact h3.mono_left (nhdsWithin_mono _ fun v hv => hv.1)

end Strong

/-! ## 2. The operators on the surface -/

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] {𝒮 : NeckSystem B A 𝒩 ι} {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {hB : B.IsMatched}
  (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {κ P' : 𝒩 → Type} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] [∀ n, NormedAddCommGroup (P' n)] [∀ n, NormedSpace ℝ (P' n)] [∀ n, FiniteDimensional ℝ (P' n)] {N : ∀ n, NeckData (P' n) (Option ι) (κ n)} {Dx Dy : ∀ n, CRData (P' n) ι} (h0 : ∀ n, 0 < 𝒮.δ n 0)
  {τ : 𝒩 → ℝ} (hC : ∀ n, IsCRNeck (N n) (Dx n) (Dy n) (τ n)) (h1 : ∀ n, (0 : P' n) ∈ (N n).D ∩ (N n).C) (ha0 : ∀ n, (N n).a 0 = 0)
  {h₀ : ∀ n, (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) 0} (hh : ∀ n m, h₀ n ∈ range ((pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)).toBase m))

/-- `η' (1 - ρ_a) ρ'`. -/
def hafS (n : 𝒩) (a : ℂ) : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m := (M n).η' m ∘L hafOp (𝒮.h0 n) (𝒮.hmono n) hβ a m ∘L (M n).ρ' m

/-- `η' (κ̂_a - ρ_a) ρ'`. -/
def difS (n : 𝒩) (a : ℂ) : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m := (M n).η' m ∘L difOp (𝒮.h0 n) (𝒮.hmono n) hβ a m ∘L (M n).ρ' m

/-- The operators in the neck see only the part where the cut-off functions are `1`. -/
theorem part_cut (n : 𝒩) {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) (hL : 6 ≤ glLength a) (hs : (𝒮.𝒯 n).s₀ + 5 ≤ glLength a / 2) (x : (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m) :
    hafOp (𝒮.h0 n) (𝒮.hmono n) hβ a m ((M n).ρ' m ((M n).η' m x)) = hafOp (𝒮.h0 n) (𝒮.hmono n) hβ a m x ∧ difOp (𝒮.h0 n) (𝒮.hmono n) hβ a m ((M n).ρ' m ((M n).η' m x)) = difOp (𝒮.h0 n) (𝒮.hmono n) hβ a m x := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨f, hf⟩ := SFT.Filler.exists_isRep_one hk x
  have h2 : IsRep hk ((-1 : ℝ) • x + (M n).ρ' m ((M n).η' m x)) fun b y => (-1 : ℝ) • f b y + ((𝒮.𝒯 n).κ y.1 * (𝒮.𝒯 n).κ y.1) • f b y := hf.lin (NeckSystem.isMulOp_ρη' (M n) m hk x f hf) (-1)
  have e : (M n).ρ' m ((M n).η' m x) - x = (-1 : ℝ) • x + (M n).ρ' m ((M n).η' m x) := by rw [neg_one_smul, sub_eq_add_neg, add_comm]
  rw [← e] at h2
  have h3 : ∀ b (y : ℝ × ℝ), 0 < y.1 → glLength a / 2 - 3 ≤ y.1 → (-1 : ℝ) • f b y + ((𝒮.𝒯 n).κ y.1 * (𝒮.𝒯 n).κ y.1) • f b y = 0 := fun b y _ hy => by
    rw [(𝒮.𝒯 n).κ_one (by linarith)]; module
  constructor
  · rw [← sub_eq_zero, ← map_sub]; exact hafOp_eq_zero hβ hk ha ha' hL h2 h3
  · rw [← sub_eq_zero, ← map_sub]; exact difOp_eq_zero hβ hk ha ha' hL h2 h3

variable [DecidableEq 𝒩]

/-- `(1 + ∑ η'(κ̂ - ρ)ρ')(1 + ∑ η'(1 - ρ)ρ') = 1 + ∑ Q`. -/
theorem dif_comp_haf {a : 𝒩 → ℂ} (ha : ∀ n, a n ≠ 0) (ha' : ∀ n, ‖a n‖ < 1 / 4) (hL : ∀ n, 6 ≤ glLength (a n)) (hs : ∀ n, (𝒮.𝒯 n).s₀ + 5 ≤ glLength (a n) / 2) (y : (B.sp ℓ hℓ) m) :
    (y + ∑ n, hafS M hβ n (a n) y) + ∑ n, difS M hβ n (a n) (y + ∑ k, hafS M hβ k (a k) y) = y + ∑ n, chgS 𝒮 m n (M n) hβ (a n) y := by
  have h1 : ∀ n, difS M hβ n (a n) (y + ∑ k, hafS M hβ k (a k) y) = difS M hβ n (a n) y := fun n => by
    rw [map_add, map_sum, Finset.sum_eq_zero, add_zero]
    intro k _
    by_cases hk : n = k
    · subst hk
      change (M n).η' m (difOp (𝒮.h0 n) (𝒮.hmono n) hβ (a n) m ((M n).ρ' m ((M n).η' m (hafOp (𝒮.h0 n) (𝒮.hmono n) hβ (a n) m ((M n).ρ' m y))))) = 0
      rw [(part_cut M hβ n (ha n) (ha' n) (hL n) (hs n) _).2, difOp_hafOp hβ (ha' n), map_zero]
    · have := (𝒮.necks M (P := fun _ => ℝ) fun n _ => NeckData.inPair (ι := Option ι) hℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n)).disj' n k hk m (hafOp (𝒮.h0 k) (𝒮.hmono k) hβ (a k) m ((M k).ρ' m y))
      change (M n).η' m (difOp (𝒮.h0 n) (𝒮.hmono n) hβ (a n) m ((M n).ρ' m ((M k).η' m (hafOp (𝒮.h0 k) (𝒮.hmono k) hβ (a k) m ((M k).ρ' m y))))) = 0
      rw [show (M n).ρ' m ((M k).η' m _) = 0 from this, map_zero, map_zero]
  simp only [h1]
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (y + ·) (Finset.sum_congr rfl fun n _ => ?_)
  rw [add_comm]
  exact (map_add ((M n).η' m) _ _).symm.trans (congrArg ((M n).η' m) (difOp_add_hafOp hβ (a n) ((M n).ρ' m y)))

/-! ## 3. The comparison -/

omit [Fintype 𝒩] [DecidableEq 𝒩] in
include hC h1 ha0 hh in
/-- **The operators of order zero tend strongly to `0`.** -/
theorem tendsto_ordS (n : 𝒩) {I : Type*} {l : Filter I} {v : I → P' n} (hv0 : Tendsto v l (𝓝 0)) (hv : ∀ᶠ i in l, v i ∈ (N n).D ∩ (N n).C ∧ (N n).a (v i) ≠ 0) (x : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) :
    Tendsto (fun i => ordS 𝒮 m n (M n) hβ (N n) (Dx n) (Dy n) (h0 n) (v i) x) l (𝓝 0) := by
  have h2 := (tendsto_neckN_strong hℓ (𝒮.δ n) (h0 n) (𝒮.hmono n) hβ (hh n) (hC n) (h1 n) (ha0 n) m ((M n).ρ m x)).comp (tendsto_nhdsWithin_iff.2 ⟨hv0, hv⟩)
  have h3 := (((M n).η' m).continuous.tendsto 0).comp h2
  rwa [map_zero] at h3

variable {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)] (α : ∀ n, V n →L[ℝ] P' n)
  {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)

variable (N Dx Dy) in
/-- The filled operators in the necks, over the gluing parameters. -/
abbrev glFam (n : 𝒩) (b : V n) : ScOperator (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) := linGlued (N n) (Dx n) (Dy n) hℓ (𝒮.δ n) (h0 n) (𝒮.hmono n) hβ (hh n) (α n b)

set_option maxHeartbeats 1000000 in
include hC h1 ha0 hD in
/-- **The patched operator is asymptotic to `(1 + ∑ η'(1 - ρ)ρ')(D + Z + ∑ A_n)`.** -/
theorem tendsto_op_haf (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) (hloc : ∀ n, (𝒮.𝒯 n).IsLocal (glFam (hℓ := hℓ) hβ (N := N) (Dx := Dx) (Dy := Dy) h0 hh α n 0)) {Z : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m} (hZ : IsCompactOperator Z)
    {I : Type*} {l : Filter I} {b : I → ∀ n, V n} (hb : Tendsto b l (𝓝 0)) (hv : ∀ n, ∀ᶠ i in l, α n (b i n) ∈ (N n).D ∩ (N n).C ∧ (N n).a (α n (b i n)) ≠ 0) :
    Tendsto (fun i => ‖(𝒮.necks M (glFam (hℓ := hℓ) hβ (N := N) (Dx := Dx) (Dy := Dy) h0 hh α)).op D 0 (b i) m + Z - fillLim (D m + Z) (fun n => ordS 𝒮 m n (M n) hβ (N n) (Dx n) (Dy n) (h0 n) (α n (b i n))) fun n => hafS M hβ n ((N n).a (α n (b i n)))‖) l (𝓝 0) := by
  set H := 𝒮.necks M (glFam (hℓ := hℓ) hβ (N := N) (Dx := Dx) (Dy := Dy) h0 hh α)
  have hv0 : ∀ n, Tendsto (fun i => α n (b i n)) l (𝓝 0) := fun n => by
    have h2 := ((α n).continuous.tendsto 0).comp ((continuous_apply n).tendsto _ |>.comp hb)
    rwa [map_zero] at h2
  have hR : ∀ n, Tendsto (fun i => glLength ((N n).a (α n (b i n)))) l atTop := fun n => by
    have c : ContinuousAt (N n).a 0 := (N n).smooth_a.continuousOn.continuousAt ((N n).isOpen_D.mem_nhds (h1 n).1)
    refine tendsto_glLength_of ((hv n).mono fun i h => h.2) ?_
    have := c.tendsto.comp (hv0 n)
    rwa [ha0 n] at this
  have hs : ∀ n, ∀ᶠ i in l, ‖(N n).a (α n (b i n))‖ < 1 / 4 := fun n => by
    filter_upwards [hv n] with i hi using (N n).small _ hi.1.1
  have hnf : ∀ n, Tendsto (fun i => α n (b i n)) l (neckFilter (N n)) := fun n => tendsto_nhdsWithin_iff.2 ⟨hv0 n, hv n⟩
  have key := H.tendsto_op_fillLim_add D 0 m (l := Filter.map b l) (N := fun n p => neckN (N n) (Dx n) (Dy n) hℓ (𝒮.δ n) (h0 n) (𝒮.hmono n) hβ (α n (p n)) m) (q := fun n p => hafOp (𝒮.h0 n) (𝒮.hmono n) hβ ((N n).a (α n (p n))) m)
    (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n y => ?_) (fun n => ?_) hZ
  · exact tendsto_map'_iff.1 key
  · refine tendsto_map'_iff.2 (((tendsto_linGlued_neckN hℓ (𝒮.δ n) (h0 n) (𝒮.hmono n) hβ (hh n) (hC n) (h1 n) (ha0 n) m).comp (hnf n)).congr fun i => ?_)
    change ‖linGlued (N n) (Dx n) (Dy n) hℓ (𝒮.δ n) (h0 n) (𝒮.hmono n) hβ (hh n) (α n (b i n)) m - _‖ = ‖linGlued (N n) (Dx n) (Dy n) hℓ (𝒮.δ n) (h0 n) (𝒮.hmono n) hβ (hh n) (α n (b i n)) m - _‖
    have e : dblOp (ι := ι) (ℓ := ℓ) (h0 n).le (𝒮.hmono n) hβ ((N n).a (α n (b i n))) m = ContinuousLinearMap.id ℝ _ + hafOp (𝒮.h0 n) (𝒮.hmono n) hβ ((N n).a (α n (b i n))) m := ContinuousLinearMap.ext fun x => by
      rw [dblOp_apply]; change _ = x + (x - _); module
    have e2 : H.L n 0 m = linPairAt (Dx n) (Dy n) hℓ (𝒮.δ n) (h0 n) (𝒮.hmono n) 0 (hh n) m := by
      change linGlued (N n) (Dx n) (Dy n) hℓ (𝒮.δ n) (h0 n) (𝒮.hmono n) hβ (hh n) (α n 0) m = _
      rw [map_zero]
      exact ContinuousLinearMap.ext fun k => linGlued_of_zero (N n) (Dx n) (Dy n) hℓ (𝒮.δ n) (h0 n) (𝒮.hmono n) hβ (hh n) (ha0 n) m k
    rw [e, ← e2]
    rfl
  · exact EndSystem.EndBundle.Frame.isCompactOperator_of_raises ((M n).read hD (hloc n) hΓ m)
  · obtain ⟨C, -, h2⟩ := exists_part_bound (ℓ := ℓ) (𝒮.h0 n) (𝒮.hmono n) (m := m) hβ (N n) (h1 n).1
    exact ⟨C, eventually_map.2 (((hv0 n).eventually h2).mono fun i hi => hi.1)⟩
  · exact tendsto_map'_iff.2 ((tendsto_hafOp (ℓ := ℓ) (h0 := 𝒮.h0 n) (hmono := 𝒮.hmono n) hβ (N n) (h1 n).1 (ha0 n) y).comp (hv0 n))
  · refine eventually_map.2 ?_
    filter_upwards [hv n, hs n, (hR n).eventually_ge_atTop 6, (hR n).eventually_ge_atTop (2 * ((𝒮.𝒯 n).s₀ + 5))] with i a1 a2 a3 a4 y
    exact (part_cut M hβ n a1.2 a2 a3 (by linarith) y).1

/-- The change of the target on the surface, `1 + ∑ η'(κ̂ - ρ)ρ'`. -/
def tgtS (a : 𝒩 → ℂ) : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m := ContinuousLinearMap.id ℝ _ + ∑ n, difS M hβ n (a n)

omit [DecidableEq 𝒩] in
theorem tgtS_apply (a : 𝒩 → ℂ) (y : (B.sp ℓ hℓ) m) : tgtS M hβ a y = y + ∑ n, difS M hβ n (a n) y := by
  rw [tgtS, _root_.add_apply, _root_.sum_apply]; rfl

omit [DecidableEq 𝒩] in
include h1 in
/-- The change of the target is bounded near the building. -/
theorem exists_tgtS_bound {I : Type*} {l : Filter I} {v : I → ∀ n, P' n} (hv0 : ∀ n, Tendsto (fun i => v i n) l (𝓝 0)) : ∃ K : ℝ, ∀ᶠ i in l, ‖tgtS (m := m) M hβ (fun n => (N n).a (v i n))‖ ≤ K := by
  choose C hC0 hCb using fun n => exists_part_bound (ℓ := ℓ) (𝒮.h0 n) (𝒮.hmono n) (m := m) hβ (N n) (h1 n).1
  refine ⟨1 + ∑ n, ‖(M n).η' m‖ * (C n * ‖(M n).ρ' m‖), ?_⟩
  filter_upwards [eventually_all.2 fun n => (hv0 n).eventually (hCb n)] with i hi
  refine (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hi n).2 (norm_nonneg _))) (norm_nonneg _))

set_option maxHeartbeats 1000000 in
include hC h1 ha0 hD in
/-- **The comparison for the values in the fibres of the glued bundle**: after the change of the target the patched operator is asymptotic to `(1 + ∑ Q_n)(D + Z + ∑ A_n)`. -/
theorem tendsto_tgt_op (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) (hloc : ∀ n, (𝒮.𝒯 n).IsLocal (glFam (hℓ := hℓ) hβ (N := N) (Dx := Dx) (Dy := Dy) h0 hh α n 0)) {Z : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m} (hZ : IsCompactOperator Z)
    {I : Type*} {l : Filter I} {b : I → ∀ n, V n} (hb : Tendsto b l (𝓝 0)) (hv : ∀ n, ∀ᶠ i in l, α n (b i n) ∈ (N n).D ∩ (N n).C ∧ (N n).a (α n (b i n)) ≠ 0) :
    Tendsto (fun i => ‖tgtS M hβ (fun n => (N n).a (α n (b i n))) ∘L ((𝒮.necks M (glFam (hℓ := hℓ) hβ (N := N) (Dx := Dx) (Dy := Dy) h0 hh α)).op D 0 (b i) m + Z) -
      fillLim (D m + Z) (fun n => ordS 𝒮 m n (M n) hβ (N n) (Dx n) (Dy n) (h0 n) (α n (b i n))) fun n => chgS 𝒮 m n (M n) hβ ((N n).a (α n (b i n)))‖) l (𝓝 0) := by
  have hv0 : ∀ n, Tendsto (fun i => α n (b i n)) l (𝓝 0) := fun n => by
    have h2 := ((α n).continuous.tendsto 0).comp ((continuous_apply n).tendsto _ |>.comp hb)
    rwa [map_zero] at h2
  have hR : ∀ n, Tendsto (fun i => glLength ((N n).a (α n (b i n)))) l atTop := fun n => by
    have c : ContinuousAt (N n).a 0 := (N n).smooth_a.continuousOn.continuousAt ((N n).isOpen_D.mem_nhds (h1 n).1)
    refine tendsto_glLength_of ((hv n).mono fun i h => h.2) ?_
    have := c.tendsto.comp (hv0 n)
    rwa [ha0 n] at this
  obtain ⟨K, hK⟩ := exists_tgtS_bound (m := m) M hβ (N := N) h1 hv0
  have t := (tendsto_op_haf M hβ h0 hC h1 ha0 hh α hD hΓ hloc hZ hb hv).const_mul K
  rw [mul_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [hK, eventually_all.2 hv, eventually_all.2 fun n => (hR n).eventually_ge_atTop 6, eventually_all.2 fun n => (hR n).eventually_ge_atTop (2 * ((𝒮.𝒯 n).s₀ + 5))] with i a1 a2 a3 a4
  refine le_trans (le_of_eq (congrArg _ ?_)) ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right a1 (norm_nonneg _)))
  refine ContinuousLinearMap.ext fun v => ?_
  have e1 := dif_comp_haf M hβ (fun n => (a2 n).2) (fun n => (N n).small _ (a2 n).1.1) a3 (fun n => by linarith [a4 n]) ((D m + Z) v + ∑ n, ordS 𝒮 m n (M n) hβ (N n) (Dx n) (Dy n) (h0 n) (α n (b i n)) v)
  rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply, map_sub]
  refine congrArg _ ?_
  rw [fillLim_apply, fillLim_apply, tgtS_apply]
  exact e1.symm

end SFT.Orientation
