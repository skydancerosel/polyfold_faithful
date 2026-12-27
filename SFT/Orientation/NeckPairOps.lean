import SFT.Filler.NeckLocality
import SFT.Filler.NeckLocalParAt
import SFT.Filler.SectionGauge

/-!
# The filled operator on a neck in terms of the operator at the broken curve

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, Theorem 11.3, §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4–§4.5.

Let `𝓛'_v` be the filled operators on a neck and `𝓛'_0` the pair of operators at the broken curve `h₀`. For `a(v) ≠ 0` let `ρ_v` be the projection of the values onto the glued part. The operators `𝓛'_v` do not converge in the
norm, but they are asymptotic to `(2 - ρ_v)(𝓛'_0 + N_v)`, where the operators `N_v` depend only on the trivial cylinder and not on the curve. In `(2 - ρ_v)` the factor `2` on the anti-glued part comes from the factor `½` in the
Cauchy–Riemann operator, which the filler does not have.

* `exists_cutOps`, `tendsto_cutOp_incl`: the cut-off functions `χ(s - σ)` are uniformly bounded and tend to `0` for `σ → ∞` on the next level.
* `exists_linPairAt_far`: the operator at `h₀` and the operator at the trivial cylinder are close far out, in the operator norm.
* `neckN`: the operator `N_v`; `neckN_spec`: `(2 - ρ_v)(D_v + N_v)` is the filled operator over the trivial cylinder.
* **`tendsto_linGlued_neckN`**: `‖𝓛'_v - (2 - ρ_v)(𝓛'_0 + N_v)‖ → 0` for `v → 0`, `a(v) ≠ 0`, on every level.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff glTwist glLength)
open SFT.Orbit (vecE CRData linAt)

noncomputable section

namespace SFT.Filler

variable {ι : Type} [Fintype ι]

/-! ## 1. Cut-off functions far out -/

section Cut

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ}

/-- The representatives do not depend on the level. -/
theorem IsRep.toBase (h2 : 2 ≤ ℓ) : ∀ {m : ℕ} {hk : 2 ≤ ℓ + m} {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}, IsRep hk x f →
    IsRep (show 2 ≤ ℓ + 0 from h2) ((pairSc ℓ δ h0 hmono (Option ι)).toBase m x) f
  | 0, _, _, _, h => h
  | m + 1, _, x, f, h => by
    rw [ScScale.toBase_succ]
    exact IsRep.toBase h2 (h.incl (hk := by omega))

/-- **The multiplications with `χ(s - σ)`** are uniformly bounded. -/
theorem exists_cutOps (hk : 2 ≤ ℓ + m) : ∃ c : ℝ → (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m, (∃ C, ∀ σ, ‖c σ‖ ≤ C) ∧ ∀ σ, IsCutOp σ (c σ) := by
  obtain ⟨T, hT, h⟩ := exists_opFamily (ι := ι) (Λ := ℝ) (h0 := h0) (h0' := h0) (hmono := hmono) (hmono' := hmono) hk hk (fun σ f b y => cutAt 3 (y.1 - σ) • f b y)
    (fun κ e f hf => by
      have h3 : UniSmooth (fun (_ : κ × Bool) _ => 1) fun i (x : ℝ × ℝ) => cutAt 3 (x.1 - e i.1) := by
        have := uniSmooth_cut (ι := κ × Bool) (contDiff_cutAt 3) (S := univ) isClosed_univ (fun s hs => absurd (mem_univ s) hs) (a₁ := 3) (a₂ := 4) (c₁ := 0) (c₂ := 1)
          (fun s hs => cutAt_zero hs) (fun s hs => cutAt_one (by linarith)) fun i => e i.1
        simpa only [indicator_univ] using this
      exact hf.smul (GWMemoir.Neck.δ_nonneg δ h0 hmono m) h3 (fun _ _ => zero_le_one) (K := 1) fun _ _ => le_rfl)
    (fun _ r f f' _ _ b y _ => by module) (fun _ f f' e b y hy => by rw [e b y hy])
  exact ⟨T, hT, fun σ _ x f hf => h σ x f hf⟩

/-- **`χ(s - σ) x → 0`** for `σ → ∞`, in the norm of the level `m`, if `x` is in the level `m + 1`. -/
theorem tendsto_cutOp_incl (hk : 2 ≤ ℓ + m) {c : ℝ → (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m} (hc : ∀ σ, IsCutOp σ (c σ)) (x : (pairSc ℓ δ h0 hmono (Option ι)) (m + 1)) :
    Tendsto (fun σ => c σ ((pairSc ℓ δ h0 hmono (Option ι)).incl m x)) atTop (𝓝 0) := by
  set d := δ (m + 1) - δ m
  have hd : 0 < d := sub_pos.2 (hmono (Nat.lt_succ_self m))
  have hδ := GWMemoir.Neck.δ_nonneg δ h0 hmono m
  have hδ' := GWMemoir.Neck.δ_nonneg δ h0 hmono (m + 1)
  have hk' : 2 ≤ ℓ + (m + 1) := by omega
  obtain ⟨T, ⟨C, hT⟩, h⟩ := exists_opFamily (ι := ι) (Λ := {σ : ℝ // 0 ≤ σ}) (h0 := h0) (h0' := h0) (hmono := hmono) (hmono' := hmono) hk' hk (fun σ f b y => (Real.exp (d * σ.1) • cutAt 3 (y.1 - σ.1)) • f b y)
    (fun κ e f hf => by
      have h3 : UniSmooth (fun (i : κ × Bool) x => (Ici (3 : ℝ)).indicator (fun _ => (1 : ℝ)) (x.1 - (e i.1).1)) fun i (x : ℝ × ℝ) => cutAt 3 (x.1 - (e i.1).1) :=
        uniSmooth_cut (ι := κ × Bool) (contDiff_cutAt 3) (S := Ici 3) isClosed_Ici (fun s hs => cutAt_zero (not_le.1 hs).le) (a₁ := 3) (a₂ := 4) (c₁ := 0) (c₂ := 1)
          (fun s hs => cutAt_zero hs) (fun s hs => cutAt_one (by linarith)) fun i => (e i.1).1
      have h4 := h3.scale (fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _) (a := fun i => Real.exp (d * (e i.1).1)) fun _ => (Real.exp_pos _).le
      refine (hf.mono (k' := ℓ + m) (by omega) hδ' le_rfl).smul hδ h4 (fun _ _ => mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ => zero_le_one) _)) (K := 1) fun i x => ?_
      by_cases hx : x.1 - (e i.1).1 ∈ Ici (3 : ℝ)
      · have h5 : (e i.1).1 ≤ |x.1| := by have := le_abs_self x.1; have : (3 : ℝ) ≤ x.1 - (e i.1).1 := hx; linarith
        rw [indicator_of_mem hx, mul_one, one_mul, wt, wt, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h6 : δ (m + 1) = d + δ m := (sub_add_cancel _ _).symm
        rw [h6, add_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_left h5 hd.le) _
      · rw [indicator_of_notMem hx, mul_zero, zero_mul, one_mul]; exact (wt_pos _ _).le)
    (fun _ r f f' _ _ b y _ => by module) (fun _ f f' e b y hy => by rw [e b y hy])
  have hb : ∀ σ, 0 ≤ σ → ‖c σ ((pairSc ℓ δ h0 hmono (Option ι)).incl m x)‖ ≤ Real.exp (-(d * σ)) * (C * ‖x‖) := fun σ hσ => by
    obtain ⟨f, hf⟩ := exists_isRep_one hk' x
    have e1 : c σ ((pairSc ℓ δ h0 hmono (Option ι)).incl m x) = Real.exp (-(d * σ)) • T ⟨σ, hσ⟩ x := by
      have h7 := (h ⟨σ, hσ⟩ x f hf).lin (h ⟨σ, hσ⟩ x f hf) (Real.exp (-(d * σ)) - 1)
      have e2 : (Real.exp (-(d * σ)) - 1) • T ⟨σ, hσ⟩ x + T ⟨σ, hσ⟩ x = Real.exp (-(d * σ)) • T ⟨σ, hσ⟩ x := by module
      rw [e2] at h7
      refine (hc σ hk _ f hf.incl).unique h7 fun b y _ => ?_
      have e3 : Real.exp (-(d * σ)) * Real.exp (d * σ) = 1 := by rw [← Real.exp_add]; simp
      have e4 : (Real.exp (-(d * σ)) - 1) • ((Real.exp (d * σ) • cutAt 3 (y.1 - σ)) • f b y) + (Real.exp (d * σ) • cutAt 3 (y.1 - σ)) • f b y =
          (Real.exp (-(d * σ)) * Real.exp (d * σ)) • (cutAt 3 (y.1 - σ) • f b y) := by module
      exact (e4.trans (by rw [e3, one_smul])).symm
    rw [e1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (((T ⟨σ, hσ⟩).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hT _) (norm_nonneg _))) (Real.exp_pos _).le
  refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono hb) ?_
  have h8 : Tendsto (fun σ : ℝ => Real.exp (-(d * σ))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd)
  simpa using h8.mul_const (C * ‖x‖)

end Cut

/-! ## 2. The operators far out -/

section Far

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) (Dx Dy : CRData P ι)
  {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))

/-- `0` is on all levels. -/
theorem zero_mem_levels (m : ℕ) : (0 : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0) ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m) := ⟨0, map_zero _⟩

theorem choose_zero (m : ℕ) : (zero_mem_levels (ι := ι) (ℓ := ℓ) δ h0 hmono m).choose = 0 :=
  (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase_injective m ((zero_mem_levels (ι := ι) (ℓ := ℓ) δ h0 hmono m).choose_spec.trans (map_zero _).symm)

/-- **Far out the operator at `h₀` is close to the operator at the trivial cylinder**: `‖(D(h₀) - D(0)) χ(s - σ)‖ → 0` for `σ → ∞`, on every level. -/
theorem exists_linPairAt_far (p : P) (m : ℕ) (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∀ c : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m, IsCutOp σ c → ‖c‖ ≤ B →
    ‖(linPairAt Dx Dy hℓ δ h0 hmono p hh m - linPairAt Dx Dy hℓ δ h0 hmono p (zero_mem_levels δ h0 hmono) m).comp c‖ ≤ ε := by
  let X := pairSc (ℓ + 1) δ h0.le hmono (Option ι)
  have hk : ∀ M, 2 ≤ ℓ + 1 + M := fun M => by omega
  choose C hCb hC using fun M => exists_cutOps (ι := ι) (h0 := h0.le) (hmono := hmono) (hk M)
  -- the cut pair is on all levels
  have hw : ∀ σ M, X.toBase M (C M σ (hh M).choose) = C 0 σ h₀ := fun σ M => by
    obtain ⟨f, hf⟩ := exists_isRep_one (hk M) (hh M).choose
    have h1 := (hC M σ (hk M) _ f hf).toBase (by omega)
    have h2 := hf.toBase (by omega : 2 ≤ ℓ + 1)
    rw [(hh M).choose_spec] at h2
    exact h1.unique (hC 0 σ (hk 0) _ f h2) fun _ _ _ => rfl
  have hw' : ∀ σ M, C 0 σ h₀ ∈ range (X.toBase M) := fun σ M => ⟨_, hw σ M⟩
  have hc : ∀ σ M, (hw' σ M).choose = C M σ (hh M).choose := fun σ M => X.toBase_injective M ((hw' σ M).choose_spec.trans (hw σ M).symm)
  -- its norm tends to zero
  have t1 : Tendsto (fun σ => C m σ (hh m).choose) atTop (𝓝 0) := by
    have e : (hh m).choose = X.incl m (hh (m + 1)).choose := X.toBase_injective m (by rw [← ScScale.toBase_succ, (hh (m + 1)).choose_spec, (hh m).choose_spec])
    rw [e]; exact tendsto_cutOp_incl (hk m) (hC m) _
  have t2 : Tendsto (fun σ => ‖linPairAt Dx Dy hℓ δ h0 hmono p (hw' σ) m - linPairAt Dx Dy hℓ δ h0 hmono p (zero_mem_levels δ h0 hmono) m‖) atTop (𝓝 0) := by
    have h1 : Continuous fun w : X m => (fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (p, w)).comp (ContinuousLinearMap.inr ℝ P (X m)) :=
      (((contDiff_crPair Dx Dy hℓ δ h0 hmono m).continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
    have h2 := ((h1.sub (continuous_const (y := (fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (p, 0)).comp (ContinuousLinearMap.inr ℝ P (X m))))).norm.tendsto 0).comp t1
    simp only [Pi.sub_apply, sub_self, norm_zero] at h2
    refine h2.congr fun σ => ?_
    change _ = ‖(fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (p, (hw' σ m).choose)).comp (ContinuousLinearMap.inr ℝ P (X m)) - (fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (p, (zero_mem_levels δ h0 hmono m).choose)).comp (ContinuousLinearMap.inr ℝ P (X m))‖
    rw [hc, choose_zero δ h0 hmono]; rfl
  obtain ⟨σ₁, hσ₁⟩ := eventually_atTop.1 (t2.eventually (gt_mem_nhds (show 0 < ε / (|B| + 1) by positivity)))
  refine ⟨max σ₁ 0 + 2, by positivity, fun σ hσ c hcσ hcb => ?_⟩
  have h3 := hσ₁ (σ - 2) (by linarith [le_max_left σ₁ 0])
  have hσ2 : 2 ≤ σ := by linarith [le_max_right σ₁ 0]
  -- the two pairs agree where the cut-off function is not zero
  have key : (linPairAt Dx Dy hℓ δ h0 hmono p hh m).comp c = (linPairAt Dx Dy hℓ δ h0 hmono p (hw' (σ - 2)) m).comp c := by
    refine ContinuousLinearMap.ext fun k => ?_
    have hk0 : 2 ≤ ℓ + m := by omega
    obtain ⟨f, hf⟩ := exists_isRep_one (hk m) k
    obtain ⟨f₀, hf₀⟩ := exists_isRep_one (hk m) (hh m).choose
    have hf₁ : IsRep (hk m) (hw' (σ - 2) m).choose fun b y => cutAt 3 (y.1 - (σ - 2)) • f₀ b y := by rw [hc]; exact hC m _ (hk m) _ f₀ hf₀
    have hcf := hcσ (hk m) _ f hf
    obtain ⟨g, hg⟩ := exists_isRep_one hk0 (linPairAt Dx Dy hℓ δ h0 hmono p hh m (c k))
    obtain ⟨g', hg'⟩ := exists_isRep_one hk0 (linPairAt Dx Dy hℓ δ h0 hmono p (hw' (σ - 2)) m (c k))
    refine hg.unique hg' fun b y hy => ?_
    have r1 := linPairAt_rep hℓ hh p hf₀ hcf hg hy
    have r2 := linPairAt_rep hℓ (hw' (σ - 2)) p hf₁ hcf hg' hy
    rcases lt_or_ge y.1 (σ + 3) with h | h
    · cases b
      · rw [r1.2, r2.2, linAt_zero, linAt_zero]
        all_goals
          filter_upwards [(continuous_fst.neg.tendsto (-y)).eventually (gt_mem_nhds (show -(-y).1 < σ + 3 by simpa using h))] with z hz
          have hz' : -z.1 < σ + 3 := hz
          rw [cutAt_zero (by simp only [Prod.fst_neg]; linarith), zero_smul]
      · rw [r1.1, r2.1, linAt_zero, linAt_zero]
        all_goals
          filter_upwards [(continuous_fst.tendsto y).eventually (gt_mem_nhds h)] with z hz
          rw [cutAt_zero (by linarith), zero_smul]
    · cases b
      · rw [r1.2, r2.2]
        refine linAt_congr ?_ (Eventually.of_forall fun _ => rfl)
        filter_upwards [(continuous_fst.neg.tendsto (-y)).eventually (lt_mem_nhds (show σ + 2 < -(-y).1 by simp only [Prod.fst_neg, neg_neg]; linarith))] with z hz
        have hz' : σ + 2 < -z.1 := hz
        simp only [Pi.add_apply]
        rw [cutAt_one (by simp only [Prod.fst_neg]; linarith), one_smul]
      · rw [r1.1, r2.1]
        refine linAt_congr ?_ (Eventually.of_forall fun _ => rfl)
        filter_upwards [(continuous_fst.tendsto y).eventually (lt_mem_nhds (show σ + 2 < y.1 by linarith))] with z hz
        simp only [Pi.add_apply]
        rw [cutAt_one (by linarith), one_smul]
  rw [ContinuousLinearMap.sub_comp, key, ← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul h3.le (hcb.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) (by positivity)).trans (le_of_eq (div_mul_cancel₀ _ (by positivity))))

end Far

/-! ## 3. The operator `N_v` -/

section Dbl

variable {ℓ : ℕ} {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `2 - ρ_a`: the factor `2` on the anti-glued part of the values. -/
def dblOp (a : ℂ) (m : ℕ) : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m := (2 : ℝ) • ContinuousLinearMap.id ℝ _ - rhoOp ℓ δ h0 hmono hβ a m

/-- `½ (1 + ρ_a)`, the inverse of `2 - ρ_a`. -/
def hlfOp (a : ℂ) (m : ℕ) : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + rhoOp ℓ δ h0 hmono hβ a m)

theorem dblOp_apply (a : ℂ) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : dblOp h0 hmono hβ a m x = (2 : ℝ) • x - rhoOp ℓ δ h0 hmono hβ a m x := rfl

theorem hlfOp_apply (a : ℂ) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : hlfOp h0 hmono hβ a m x = (1 / 2 : ℝ) • (x + rhoOp ℓ δ h0 hmono hβ a m x) := rfl

theorem dblOp_hlfOp {a : ℂ} (ha : ‖a‖ < 1 / 2) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : dblOp h0 hmono hβ a m (hlfOp h0 hmono hβ a m x) = x := by
  rw [dblOp_apply, hlfOp_apply, map_smul, map_add, rhoOp_idem hβ ha]; module

theorem hlfOp_dblOp {a : ℂ} (ha : ‖a‖ < 1 / 2) (m : ℕ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : hlfOp h0 hmono hβ a m (dblOp h0 hmono hβ a m x) = x := by
  rw [hlfOp_apply, dblOp_apply, map_sub, map_smul, rhoOp_idem hβ ha]; module

end Dbl

section Main

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))

/-- **The operator `N_v` in the neck**: `(2 - ρ_v)(D_v + N_v)` is the filled operator over the trivial cylinder, `D_v` the pair of operators there. It does not depend on the curve. -/
def neckN (v : P) (m : ℕ) : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  (hlfOp h0.le hmono hβ (N.a v) m).comp (linGlued N Dx Dy hℓ δ h0 hmono hβ (zero_mem_levels δ h0 hmono) v m) - linPairAt Dx Dy hℓ δ h0 hmono v (zero_mem_levels δ h0 hmono) m

theorem neckN_spec {v : P} (hv : ‖N.a v‖ < 1 / 2) (m : ℕ) : (dblOp h0.le hmono hβ (N.a v) m).comp (linPairAt Dx Dy hℓ δ h0 hmono v (zero_mem_levels δ h0 hmono) m + neckN N Dx Dy hℓ δ h0 hmono hβ v m) =
    linGlued N Dx Dy hℓ δ h0 hmono hβ (zero_mem_levels δ h0 hmono) v m := by
  rw [neckN, add_sub_cancel]
  exact ContinuousLinearMap.ext fun k => dblOp_hlfOp h0.le hmono hβ hv m _

variable {N Dx Dy} {T : ℝ} (hC : IsCRNeck N Dx Dy T) (h1 : (0 : P) ∈ N.D ∩ N.C) (ha : N.a 0 = 0)

omit [Fintype ι] [FiniteDimensional ℝ P] [Fintype κ] [DecidableEq κ] in
/-- The estimate behind `tendsto_linGlued_neckN`: `Γ` changes nothing where `χ ≠ 0`, `c = 1 - χ`. -/
theorem norm_split_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G G₀ L L₁ L₀ L₀₁ L' n : X →L[ℝ] Y} {ρ : Y →L[ℝ] Y} {Γ χ c : X →L[ℝ] X}
    (h1 : ∀ k, G k - G₀ k = ρ (L' (Γ k) - L₀ (Γ k))) (h2 : ∀ k, (2 : ℝ) • (L₀ k + n k) - ρ (L₀ k + n k) = G₀ k) (h3 : ∀ k, ρ (L (χ k) - L₀ (χ k)) = L (χ k) - L₀ (χ k)) (h4 : ∀ k, χ (Γ k) = χ k) (h5 : ∀ k, χ k + c k = k)
    {Cρ CΓ q : ℝ} (hρ : ‖ρ‖ ≤ Cρ) (hΓ : ‖Γ‖ ≤ CΓ) (hq : ‖(L₁ - L₀₁).comp c‖ ≤ q) :
    ‖G - ((2 : ℝ) • ContinuousLinearMap.id ℝ Y - ρ).comp (L₁ + n)‖ ≤ Cρ * ((‖L' - L₁‖ + ‖L₀ - L₀₁‖) * CΓ) + 2 * (1 + Cρ) * ((‖L - L₁‖ + ‖L₀ - L₀₁‖) * ‖χ‖) + (2 + Cρ) * ‖L₀ - L₀₁‖ + (Cρ * CΓ + (2 + Cρ)) * q := by
  have hCρ := (norm_nonneg _).trans hρ
  have hCΓ := (norm_nonneg _).trans hΓ
  have hq0 := (norm_nonneg _).trans hq
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_
  have e1 : ∀ A : X →L[ℝ] Y, A k = A (χ k) + A (c k) := fun A => by rw [← map_add, h5]
  have e2 : ∀ A : X →L[ℝ] Y, A (Γ k) = A (χ k) + A (c (Γ k)) := fun A => by rw [← h4 k, ← map_add, h5]
  have key : (G - ((2 : ℝ) • ContinuousLinearMap.id ℝ Y - ρ).comp (L₁ + n)) k = ρ ((L' - L₁) (Γ k) - (L₀ - L₀₁) (Γ k)) + (2 : ℝ) • (((L - L₁) (χ k) - (L₀ - L₀₁) (χ k)) - ρ ((L - L₁) (χ k) - (L₀ - L₀₁) (χ k))) +
      ((2 : ℝ) • (L₀ - L₀₁) k - ρ ((L₀ - L₀₁) k)) + (ρ ((L₁ - L₀₁).comp c (Γ k)) - ((2 : ℝ) • (L₁ - L₀₁).comp c k - ρ ((L₁ - L₀₁).comp c k))) := by
    have a3 := h3 k
    change G k - ((2 : ℝ) • (L₁ k + n k) - ρ (L₁ k + n k)) = ρ (L' (Γ k) - L₁ (Γ k) - (L₀ (Γ k) - L₀₁ (Γ k))) + (2 : ℝ) • ((L (χ k) - L₁ (χ k) - (L₀ (χ k) - L₀₁ (χ k))) - ρ (L (χ k) - L₁ (χ k) - (L₀ (χ k) - L₀₁ (χ k)))) +
      ((2 : ℝ) • (L₀ k - L₀₁ k) - ρ (L₀ k - L₀₁ k)) + (ρ (L₁ (c (Γ k)) - L₀₁ (c (Γ k))) - ((2 : ℝ) • (L₁ (c k) - L₀₁ (c k)) - ρ (L₁ (c k) - L₀₁ (c k))))
    rw [← sub_add_cancel (G k) (G₀ k), h1, ← h2, e1 L₁, e1 L₀₁, e2 L₁, e2 L₀₁]
    simp only [map_add, map_sub] at a3 ⊢
    linear_combination (norm := module) (2 : ℝ) • a3
  have nρ : ∀ y, ‖ρ y‖ ≤ Cρ * ‖y‖ := fun y => (ρ.le_opNorm y).trans (mul_le_mul_of_nonneg_right hρ (norm_nonneg _))
  have nΓ : ‖Γ k‖ ≤ CΓ * ‖k‖ := (Γ.le_opNorm k).trans (mul_le_mul_of_nonneg_right hΓ (norm_nonneg _))
  have nq : ∀ x, ‖(L₁ - L₀₁).comp c x‖ ≤ q * ‖x‖ := fun x => (((L₁ - L₀₁).comp c).le_opNorm x).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  have n2 : ∀ y : Y, ‖(2 : ℝ) • y - ρ y‖ ≤ (2 + Cρ) * ‖y‖ := fun y => (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_two, add_mul]; exact add_le_add_right (nρ y) _)
  have b1 : ‖ρ ((L' - L₁) (Γ k) - (L₀ - L₀₁) (Γ k))‖ ≤ Cρ * ((‖L' - L₁‖ + ‖L₀ - L₀₁‖) * CΓ) * ‖k‖ := by
    refine (nρ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (((norm_sub_le _ _).trans (add_le_add ((L' - L₁).le_opNorm _) ((L₀ - L₀₁).le_opNorm _))).trans ?_) hCρ
    rw [← add_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left nΓ (by positivity)
  have b2 : ‖(2 : ℝ) • (((L - L₁) (χ k) - (L₀ - L₀₁) (χ k)) - ρ ((L - L₁) (χ k) - (L₀ - L₀₁) (χ k)))‖ ≤ 2 * (1 + Cρ) * ((‖L - L₁‖ + ‖L₀ - L₀₁‖) * ‖χ‖) * ‖k‖ := by
    have c1 : ‖(L - L₁) (χ k) - (L₀ - L₀₁) (χ k)‖ ≤ (‖L - L₁‖ + ‖L₀ - L₀₁‖) * ‖χ‖ * ‖k‖ := by
      refine ((norm_sub_le _ _).trans (add_le_add ((L - L₁).le_opNorm _) ((L₀ - L₀₁).le_opNorm _))).trans ?_
      rw [← add_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (χ.le_opNorm k) (by positivity)
    have c2 := (norm_sub_le _ _).trans (add_le_add_right (nρ ((L - L₁) (χ k) - (L₀ - L₀₁) (χ k))) ‖(L - L₁) (χ k) - (L₀ - L₀₁) (χ k)‖)
    rw [norm_smul, Real.norm_two, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (c2.trans ?_) zero_le_two
    rw [← one_add_mul]; exact mul_le_mul_of_nonneg_left c1 (by positivity)
  have b3 : ‖(2 : ℝ) • (L₀ - L₀₁) k - ρ ((L₀ - L₀₁) k)‖ ≤ (2 + Cρ) * ‖L₀ - L₀₁‖ * ‖k‖ := (n2 _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((L₀ - L₀₁).le_opNorm k) (by positivity))
  have b4 : ‖ρ ((L₁ - L₀₁).comp c (Γ k)) - ((2 : ℝ) • (L₁ - L₀₁).comp c k - ρ ((L₁ - L₀₁).comp c k))‖ ≤ (Cρ * CΓ + (2 + Cρ)) * q * ‖k‖ := by
    have c1 : ‖ρ ((L₁ - L₀₁).comp c (Γ k))‖ ≤ Cρ * (q * (CΓ * ‖k‖)) := (nρ _).trans (mul_le_mul_of_nonneg_left ((nq _).trans (mul_le_mul_of_nonneg_left nΓ hq0)) hCρ)
    have c2 : ‖(2 : ℝ) • (L₁ - L₀₁).comp c k - ρ ((L₁ - L₀₁).comp c k)‖ ≤ (2 + Cρ) * (q * ‖k‖) := (n2 _).trans (mul_le_mul_of_nonneg_left (nq k) (by positivity))
    exact (norm_sub_le _ _).trans ((add_le_add c1 c2).trans (le_of_eq (by ring)))
  rw [key, add_mul, add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)) b4)

/-- The points near `0` with a long neck. -/
abbrev neckFilter (N : NeckData P (Option ι) κ) : Filter P := 𝓝[{v | v ∈ N.D ∩ N.C ∧ N.a v ≠ 0}] 0

include hC h1 ha in
/-- **The filled operators on a neck are asymptotic to `(2 - ρ_v)(𝓛'_0 + N_v)`** for `v → 0`, `a(v) ≠ 0`, in the operator norm, on every level. -/
theorem tendsto_linGlued_neckN (m : ℕ) : Tendsto (fun v => ‖linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m -
    (dblOp h0.le hmono hβ (N.a v) m).comp (linPairAt Dx Dy hℓ δ h0 hmono 0 hh m + neckN N Dx Dy hℓ δ h0 hmono hβ v m)‖) (neckFilter N) (𝓝 0) := by
  set hz := zero_mem_levels (ι := ι) (ℓ := ℓ) δ h0 hmono
  let X := pairSc (ℓ + 1) δ h0.le hmono (Option ι)
  let Y := pairSc ℓ δ h0.le hmono (Option ι)
  let Γ : P → X m →L[ℝ] X m := fun v => gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m
  let ρ : P → Y m →L[ℝ] Y m := fun v => rhoOp ℓ δ h0.le hmono hβ (N.a v) m
  let L : P → X m →L[ℝ] Y m := fun v => linPairAt Dx Dy hℓ δ h0 hmono v hh m
  let L₀ : P → X m →L[ℝ] Y m := fun v => linPairAt Dx Dy hℓ δ h0 hmono v hz m
  let L' : P → X m →L[ℝ] Y m := fun v => linPairAt Dx Dy hℓ δ h0 hmono v (cut_mem δ h0 hmono hβ hh (N.a v)) m
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  have hD := N.isOpen_D.mem_nhds h1.1
  have hle : neckFilter N ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hmem : ∀ᶠ v in neckFilter N, v ∈ N.D ∩ N.C ∧ N.a v ≠ 0 := self_mem_nhdsWithin
  obtain ⟨CΓ, hCΓ, r₁, hr₁, g1⟩ := exists_uniform_bound hD (T := Γ) ((N.isScFam_a (SFT.quarter_le_stepRad (by norm_num)) (isScFam_gluCut (ℓ := ℓ + 1) (h0 := h0.le) (hmono := hmono) (ι := Option ι) hβ 0)).famC m)
  obtain ⟨Cρ, hCρ, r₂, hr₂, g2⟩ := exists_uniform_bound hD (T := ρ) ((N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ 0)).famC m)
  have bΓ : ∀ᶠ v in neckFilter N, ‖Γ v‖ ≤ CΓ := by
    filter_upwards [hle (Metric.ball_mem_nhds 0 hr₁)] with v hv
    exact ContinuousLinearMap.opNorm_le_bound _ hCΓ.le (g1 v (mem_ball_zero_iff.1 hv))
  have bρ : ∀ᶠ v in neckFilter N, ‖ρ v‖ ≤ Cρ := by
    filter_upwards [hle (Metric.ball_mem_nhds 0 hr₂)] with v hv
    exact ContinuousLinearMap.opNorm_le_bound _ hCρ.le (g2 v (mem_ball_zero_iff.1 hv))
  -- the operators without gluing depend continuously on the parameters
  have t1 : Tendsto (fun v => ‖L v - L 0‖) (neckFilter N) (𝓝 0) := (tendsto_linPairAt Dx Dy hℓ δ h0 hmono hh m).mono_left hle
  have t2 : Tendsto (fun v => ‖L₀ v - L₀ 0‖) (neckFilter N) (𝓝 0) := (tendsto_linPairAt Dx Dy hℓ δ h0 hmono hz m).mono_left hle
  have t3 : Tendsto (fun v => ‖L' v - L 0‖) (neckFilter N) (𝓝 0) := by
    have c1 := (N.isScFam_a (SFT.quarter_le_stepRad (by norm_num)) (isScFam_gluCut (ℓ := ℓ + 1) (h0 := h0.le) (hmono := hmono) (ι := Option ι) hβ 0)).famC m
    have c2 : ContinuousAt (fun q : P × X m => Γ q.1 q.2) (0, (hh m).choose) := c1.continuousAt (prod_mem_nhds hD univ_mem)
    have c3 : ContinuousAt (fun v => Γ v (hh m).choose) 0 := ContinuousAt.comp (f := fun v : P => (v, (hh m).choose)) (x := 0) c2 (by fun_prop)
    have e0 : Γ 0 (hh m).choose = (hh m).choose := by change SFT.gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a 0) m _ = _; rw [ha]; exact SFT.gluCut_zero (ℓ := ℓ + 1) (δ := δ) (h0 := h0.le) (hmono := hmono) (ι := Option ι) hβ m _
    have h2 : Continuous fun x : P × X m => (fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) x).comp (ContinuousLinearMap.inr ℝ P (X m)) := ((contDiff_crPair Dx Dy hℓ δ h0 hmono m).continuous_fderiv (by simp)).clm_comp continuous_const
    have c4 : ContinuousAt (fun v => (fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (v, Γ v (hh m).choose)).comp (ContinuousLinearMap.inr ℝ P (X m))) 0 :=
      ContinuousAt.comp (f := fun v : P => (v, Γ v (hh m).choose)) (x := 0) h2.continuousAt (continuousAt_id.prodMk c3)
    have c5 := ((c4.sub (continuousAt_const (y := L 0))).norm.tendsto).mono_left hle
    simp only [Pi.sub_apply, e0] at c5
    have e1 : (fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (0, (hh m).choose)).comp (ContinuousLinearMap.inr ℝ P (X m)) - L 0 = 0 := sub_self _
    rw [e1, norm_zero] at c5
    refine c5.congr fun v => ?_
    change _ = ‖(fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (v, (cut_mem δ h0 hmono hβ hh (N.a v) m).choose)).comp (ContinuousLinearMap.inr ℝ P (X m)) - L 0‖
    rw [choose_cut δ h0 hmono hβ hh]
  obtain ⟨c, ⟨B, hB⟩, hc⟩ := exists_cutOps (ι := ι) (h0 := h0.le) (hmono := hmono) hk1
  set Q := L 0 - L₀ 0
  -- the exact form of the difference
  have hdiff : ∀ v, linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m - linGlued N Dx Dy hℓ δ h0 hmono hβ hz v m = (ρ v).comp ((L' v - L₀ v).comp (Γ v)) := fun v => by
    refine ContinuousLinearMap.ext fun k => ?_
    have e1 : linGlued N Dx Dy hℓ δ h0 hmono hβ hz v m k = ρ v (L₀ v (Γ v k)) + N.fillOp hℓ δ h0.le hmono hβ v m k := by
      have e2 : linPairAt Dx Dy hℓ δ h0 hmono v (cut_mem δ h0 hmono hβ hz (N.a v)) m = L₀ v := by
        change (fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (v, (cut_mem δ h0 hmono hβ hz (N.a v) m).choose)).comp _ = (fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (v, (hz m).choose)).comp _
        rw [choose_cut δ h0 hmono hβ hz, choose_zero δ h0 hmono, map_zero]
      rw [← e2]; rfl
    have e3 : linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m k = ρ v (L' v (Γ v k)) + N.fillOp hℓ δ h0.le hmono hβ v m k := rfl
    rw [_root_.sub_apply, e1, e3]
    change _ = ρ v (L' v (Γ v k) - L₀ v (Γ v k))
    rw [map_sub]; abel
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  -- the constants
  set K := Cρ * CΓ + (2 + Cρ) + 1
  have hK : 0 < K := by positivity
  obtain ⟨σ, hσ0, hσ⟩ := exists_linPairAt_far hℓ δ h0 hmono Dx Dy hh 0 m B (show 0 < ε / (4 * K) by positivity)
  have q1 : ‖Q.comp (c σ)‖ ≤ ε / (4 * K) := hσ σ le_rfl (c σ) (hc σ) (hB σ)
  set χ := ContinuousLinearMap.id ℝ (X m) - c σ
  have hχ : IsMulOp (fun _ y => 1 - cutAt 3 (y.1 - σ)) χ := isMulOp_one_sub (hc σ)
  have hφ : ∀ (_ : Bool) (y : ℝ × ℝ), σ + 4 ≤ y.1 → 1 - cutAt 3 (y.1 - σ) = 0 := fun _ y hy => by rw [cutAt_one (by linarith), sub_self]
  obtain ⟨r₃, hr₃, g3⟩ := exists_length_ge (N := N) h1 ha (2 * σ + 14)
  have hlen : ∀ᶠ v in neckFilter N, 2 * σ + 14 ≤ glLength (N.a v) := by
    filter_upwards [hle (Metric.ball_mem_nhds 0 hr₃), hmem] with v hv hv'
    exact g3 v (mem_ball_zero_iff.1 hv) hv'.2
  have t4 : Tendsto (fun v => Cρ * ((‖L' v - L 0‖ + ‖L₀ v - L₀ 0‖) * CΓ) + (2 * (1 + Cρ)) * ((‖L v - L 0‖ + ‖L₀ v - L₀ 0‖) * ‖χ‖) + (2 + Cρ) * ‖L₀ v - L₀ 0‖) (neckFilter N) (𝓝 0) := by
    have := (((t3.add t2).mul_const CΓ).const_mul Cρ).add ((((t1.add t2).mul_const ‖χ‖).const_mul (2 * (1 + Cρ)))) |>.add (t2.const_mul (2 + Cρ))
    simpa using this
  filter_upwards [hmem, bΓ, bρ, hlen, t4.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))] with v hv b1 b2 b3 b4
  have hv4 : ‖N.a v‖ < 1 / 4 := N.small v hv.1.1
  -- the pair is not changed before the middle
  have hχΓ : ∀ k, χ (Γ v k) = χ k := fun k => by
    obtain ⟨f, hf⟩ := exists_isRep_one hk1 k
    obtain ⟨g, hg⟩ := exists_isRep_one hk1 (Γ v k)
    refine (hχ hk1 _ g hg).unique (hχ hk1 _ f hf) fun b y hy => ?_
    rcases le_total y.1 (σ + 4) with h | h
    · rw [gluCut_far hβ hv.2 hv4 hf hg b hy (by linarith)]
    · beta_reduce; rw [hφ b y h, zero_smul, zero_smul]
  have hann : ∀ k, ρ v (L v (χ k) - L₀ v (χ k)) = L v (χ k) - L₀ v (χ k) := fun k => by
    have a1 := congrArg (fun A : X m →L[ℝ] Y m => A k) (linGlued_mulOp hC hℓ δ h0 hmono hβ hh hφ hv.1 (by linarith) (fun _ => by linarith) hχ)
    have a2 := congrArg (fun A : X m →L[ℝ] Y m => A k) (linGlued_mulOp hC hℓ δ h0 hmono hβ hz hφ hv.1 (by linarith) (fun _ => by linarith) hχ)
    have a3 := congrArg (fun A : X m →L[ℝ] Y m => A (χ k)) (hdiff v)
    have a4 : L v (χ k) - L₀ v (χ k) = ρ v ((L' v - L₀ v) (Γ v (χ k))) := by rw [← show _ = L v (χ k) from a1, ← show _ = L₀ v (χ k) from a2]; exact a3
    rw [a4]; exact rhoOp_idem hβ (hv4.trans (by norm_num)) m _
  have hsum : ∀ k, χ k + c σ k = k := fun k => sub_add_cancel _ _
  have a1 : ∀ k, linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m k - linGlued N Dx Dy hℓ δ h0 hmono hβ hz v m k = ρ v (L' v (Γ v k) - L₀ v (Γ v k)) := fun k => congrArg (fun A : X m →L[ℝ] Y m => A k) (hdiff v)
  have a2 : ∀ k, (2 : ℝ) • (L₀ v k + neckN N Dx Dy hℓ δ h0 hmono hβ v m k) - ρ v (L₀ v k + neckN N Dx Dy hℓ δ h0 hmono hβ v m k) = linGlued N Dx Dy hℓ δ h0 hmono hβ hz v m k := fun k =>
    congrArg (fun A : X m →L[ℝ] Y m => A k) (neckN_spec N Dx Dy hℓ δ h0 hmono hβ (hv4.trans (by norm_num)) m)
  have a3 := norm_split_le (G := linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m) (L₁ := L 0) (L₀₁ := L₀ 0) a1 a2 hann hχΓ (fun k => sub_add_cancel _ _) b2 b1 q1
  have a4 : (Cρ * CΓ + (2 + Cρ)) * (ε / (4 * K)) ≤ ε / 4 := by
    have : (Cρ * CΓ + (2 + Cρ)) * (ε / (4 * K)) ≤ K * (ε / (4 * K)) := mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (by positivity)
    exact this.trans (le_of_eq (by field_simp))
  rw [dist_zero_right, norm_norm]
  exact a3.trans_lt (by linarith)

end Main

end SFT.Filler
