import SFT.Fredholm.LoopNeck

/-!
# The left remainder of the parametrix on a neck over a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
§4.3–§4.5 (the case of a node).  The notation is that of `SFT.Fredholm.LoopNeck`; `K` is the space of the asymptotic constants.

* `LoopNeck.antSol_op`: for `h` with asymptotic constants in `K` the solution of the anti-glued part of `𝒯 h` is `⊖ h`.
* **`LoopNeck.par_op`**, **`LoopNeck.left_bound`**: `par (𝒯 h) - h` is a bounded constant in `K` plus a function bounded in `H^{k+2,δ'}`, for all weights
  `0 < δ' < ρ`, uniformly in the lengths, the twists and the phases.
* **`LoopNeck.par_lin`**, `LoopNeck.parC_lin`: the parametrix is linear.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real NNReal ENNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff IsCutoff βa F3 F4)

noncomputable section

namespace SFT.Fredholm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {k : ℕ} {δ δ' : ℝ}

namespace LoopNeck

open NeckData

variable {D : LoopNeck E ι} {ξ ξ' h : ι → ℝ × ℝ → E} {c₀ : ι → E}

/-! ## 1. The filled operator on functions with asymptotic constants -/

lemma avg_glu_inv (H : D.IsFar k δ h c₀) (i : ι) : D.avg (D.glu h) (D.inv i) = D.avg (D.glu h) i :=
  avg_inv (rf_glu h) (glu_per H) i

/-- `⊕̂ (𝒯 h) = L (⊕ h)` and `⊖̂ (𝒯 h) = (∂_s + J ∂_t + S) ⊖ h`. -/
lemma gluF_op (H : D.IsFar k δ h c₀) : D.gluF (D.op h) = D.lin (D.glu h) ∧
    D.antF (D.op h) = fun i x => (2 : ℝ) • dbarS D.J (D.S i) (D.ant (D.avg (D.glu h)) h i) x := by
  refine gluF_of (rf_lin (rf_glu h)) (fun i x => ?_) fun i x => rfl
  change (2 : ℝ) • dbarS D.J (D.S (D.inv i)) (D.ant (D.avg (D.glu h)) h (D.inv i)) (D.c i - x) = _
  have e : D.ant (D.avg (D.glu h)) h (D.inv i) = fun y => (-1 : ℝ) • D.ant (D.avg (D.glu h)) h i (D.c i - y) := funext fun y => by
    have := rf_ant (avg_glu_inv H) h i (D.c i - y)
    rw [neg_one_smul, ← this, rf, sub_sub_cancel]
  rw [e, dbarS_const_smul, S_inv_eq, dbarS_reflect, sub_sub_cancel]
  simp

/-- The solution of the anti-glued part is `⊖ h`. -/
lemma antSol_op (H : D.IsFar k δ h c₀) (hc : ∀ i, D.pr (c₀ i) = c₀ i) (hk : 3 ≤ k) (h0 : 0 < δ) (i : ι) :
    D.antSol (D.op h) i = (D.avg (D.glu h) i - c₀ i, fun y =>
      D.ant (D.avg (D.glu h)) h i (y + D.c₂ i) - (D.avg (D.glu h) i - c₀ i)) := by
  have hpd : D.pr (D.avg (D.glu h) i - c₀ i) = D.avg (D.glu h) i - c₀ i := by rw [map_sub, pr_avg, hc]
  refine D.cls.sol_eq (Sc_mem i) ⟨hpd, δ, h0, ?_, fun p => ?_⟩
  · set d := D.avg (D.glu h) i - c₀ i with hd
    have u : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → UniSmooth (fun (_ : Unit) _ => 1) fun _ (x : ℝ × ℝ) => φ (D.β x.1) := fun {φ} hφ => by
      have := (phi_single (D := D.toNeckData) hφ i).comp_affine (Or.inl rfl) fun _ => D.c₂ i
      simpa [b_eq, c₂] using this
    have a := ((H.cls (D.inv i)).mono hk h0.le le_rfl).smul_affine (Or.inr rfl) (D.c₂ i) (u contDiff_id)
    have b := ((H.cls i).mono hk h0.le le_rfl).smul_affine (Or.inl rfl) (D.c₂ i)
      (u (φ := fun b => -(1 - b)) (contDiff_const.sub contDiff_id).neg)
    have e := CylClass.of_cut (k := 3) (δ := δ) (b := fun s => 2 * (stdCutoff s - D.β s))
      (contDiff_const.mul (isCutoff_stdCutoff.smooth.sub D.isCutoff.smooth)) (r := 1) zero_le_one
      (fun s hs => by
        rcases lt_or_ge s (-1) with h | h
        · rw [isCutoff_stdCutoff.one_of_le _ h.le, D.isCutoff.one_of_le _ h.le]; simp
        · have h' : 1 < s := by
            by_contra h'; exact hs ⟨h, not_lt.1 h'⟩
          rw [isCutoff_stdCutoff.zero_of_ge h'.le, D.isCutoff.zero_of_ge h'.le]; simp) h0.le d
    refine ((a.add b).add e).congr' fun y => ?_
    have h8 := D.R_le i
    have e1 : D.c₂ i + (-1 : ℝ) • y = D.c i - (y + D.c₂ i) := by rw [← c₂_add]; module
    have e2 : D.c₂ i + (1 : ℝ) • y = y + D.c₂ i := by module
    have e3 : D.b i (y + D.c₂ i) = D.β y.1 := by rw [b_eq, c₂]; simp
    have e4 : D.β y.1 * capCut (D.c i - (y + D.c₂ i)).1 = D.β y.1 := by
      rcases le_or_gt y.1 1 with h | h
      · rw [capCut_one, mul_one]
        simp only [c, c₂, Prod.fst_sub, Prod.fst_add]; linarith
      · rw [D.isCutoff.zero_of_ge h.le, zero_mul]
    have e5 : (1 - D.β y.1) * capCut (y + D.c₂ i).1 = 1 - D.β y.1 := by
      rcases le_or_gt (-1) y.1 with h | h
      · rw [capCut_one, mul_one]
        simp only [c₂, Prod.fst_add]; linarith
      · rw [D.isCutoff.one_of_le _ h.le]; simp
    simp only [ant, rf, H.inv, e1, e2, e3, id]
    have e6 : ∀ v : E, D.β y.1 • (capCut (D.c i - (y + D.c₂ i)).1 • v) = D.β y.1 • v := fun v => by rw [smul_smul, e4]
    have e7 : ∀ v : E, -(1 - D.β y.1) • (capCut (y + D.c₂ i).1 • v) = -(1 - D.β y.1) • v :=
      fun v => by rw [neg_smul, neg_smul, smul_smul, e5]
    rw [smul_sub (D.β y.1), smul_sub (-(1 - D.β y.1)), e6, e7, hd]
    module
  · have hn : ∀ t, D.Sc i t (-(D.avg (D.glu h) i - c₀ i)) = 0 := fun t => by
      rw [map_neg, D.cls.const (Sc_mem i) hpd, neg_zero]
    rw [show (fun y => D.ant (D.avg (D.glu h)) h i (y + D.c₂ i) - (D.avg (D.glu h) i - c₀ i)) =
      fun y => D.ant (D.avg (D.glu h)) h i (y + D.c₂ i) + -(D.avg (D.glu h) i - c₀ i) from
      funext fun y => sub_eq_add_neg _ _, dbarS_add_const hn,
      show D.Sc i = fun t => D.S i (t + (D.c₂ i).2) from rfl, dbarS_shift D.J (D.S i), antC, (gluF_op H).2]
    simp only [smul_smul]
    norm_num

/-! ## 2. The glued part -/

/-- The solutions with right side `½ β_a (∂_s + J ∂_t + S) v`, `v = Ψ (⊕ h)`, give `v` up to a constant. -/
theorem two_gau (H : D.IsFar k δ h c₀) (hk : 3 ≤ k) (h0 : 0 < δ) (h1 : δ < D.gap)
    {G : ι → ℝ × ℝ → E} {k' : ℕ} (hk' : 2 ≤ k') (hG : UniCyl k' δ G)
    (e : ∀ i x, G i x = D.b i x • dbarS D.J (D.S i) (D.gau h i) x) (i : ι) (x : ℝ × ℝ) :
    D.two G i x = D.gau h i x - (2 : ℝ) • (loopSol D.J (D.S i) D.pr (G i)).1 := by
  set κ := (loopSol D.J (D.S i) D.pr (G i)).1 with hκ
  set κ' := (loopSol D.J (D.S (D.inv i)) D.pr (G (D.inv i))).1 with hκ'
  have t1 := D.cls.loopSol_spec (D.S_mem i) h0 h1 hk' (hG.member i)
  have t2 := D.cls.loopSol_spec (D.S_mem (D.inv i)) h0 h1 hk' (hG.member (D.inv i))
  have s1 := t1.1.mono (show 3 ≤ k' + 1 by omega) h0.le le_rfl
  have s2 := t2.1.mono (show 3 ≤ k' + 1 by omega) h0.le le_rfl
  have h8 := D.R_le i
  have a := CylClass.smul_affine s2 (Or.inr rfl) (D.c i) (UniSmooth.const (c := fun _ : Unit => (1 : ℝ)) (C := 1) fun _ => by simp)
  have v : CylClass 3 δ (D.gau h i) := ((glu_class H h0.le i).mono hk h0.le le_rfl).mul_bdd (D.smooth_Ψ.reindex fun _ => i)
  have d := CylClass.of_cut (k := 3) (δ := δ)
    (b := fun s => 2 * (1 - stdCutoff s - stdCutoff (D.R i - s)))
    (contDiff_const.mul ((contDiff_const.sub isCutoff_stdCutoff.smooth).sub
      (isCutoff_stdCutoff.smooth.comp (contDiff_const.sub contDiff_id)))) (r := D.R i + 1)
    (by linarith) (fun s hs => by
      rcases lt_or_ge s (-1) with h | h
      · rw [isCutoff_stdCutoff.one_of_le _ h.le, isCutoff_stdCutoff.zero_of_ge (by linarith)]; simp
      · have h' : D.R i + 1 < s := by
          by_contra h'; exact hs ⟨by linarith, not_lt.1 h'⟩
        rw [isCutoff_stdCutoff.zero_of_ge (by linarith), isCutoff_stdCutoff.one_of_le _ (by linarith)]
        simp) h0.le κ'
  have key : IsLoopSol D.J (D.S i) D.pr (fun _ => 0) (κ - κ', fun y => (D.two G i y - D.gau h i y) + (2 : ℝ) • κ') := by
    refine ⟨by rw [map_sub, t1.2.1, t2.2.1], δ, h0, ?_, fun p => ?_⟩
    · refine (((CylClass.add s1 a).sub v).add d).congr' fun y => ?_
      have e1 : D.c i + (-1 : ℝ) • y = D.c i - y := by module
      simp only [e1, one_smul, two, ← hκ, ← hκ', show (D.c i - y).1 = D.R i - y.1 from rfl]
      module
    · have e2 : dbarS D.J (D.S (D.inv i)) (D.gau h (D.inv i)) (D.c i - p) = -dbarS D.J (D.S i) (D.gau h i) p := by
        rw [show D.gau h (D.inv i) = fun y => D.gau h i (D.c i - y) from funext fun y => gau_refl h i y, S_inv_eq, dbarS_reflect,
          sub_sub_cancel]
      have hn : ∀ t, D.S i t ((2 : ℝ) • κ') = 0 := fun t => S_const i t (by rw [map_smul, t2.2.1])
      rw [dbarS_add_const hn, dbarS_sub (differentiable_two h0 h1 hk' hG i p)
        (differentiable_gau H hk h0.le i p), dbarS_two h0 h1 hk' hG, e, e, b_refl, e2]
      module
  have k1 := D.cls.eq_zero (D.S_mem i) key
  have k2 : κ = κ' := sub_eq_zero.1 (congrArg Prod.fst k1)
  have k3 : (D.two G i x - D.gau h i x) + (2 : ℝ) • κ' = 0 := congrFun (congrArg Prod.snd k1) x
  rw [← k2] at k3
  rw [← sub_eq_zero, ← k3]; abel

/-- **The parametrix on the filled operator**: there are functions `N` and constants `κ ∈ K` with
`par (𝒯 h) - h = (N̄ - 2κ) + F₃(β_a) (N - N̄)`, `N̄` the projection of the mean value of `N` in the middle of the neck, which are bounded in `H^{k+2,δ'}`. -/
theorem par_op (hk : 2 ≤ k) (h0 : 0 < δ) (h1 : δ < D.gap) (h0' : 0 < δ') (h1' : δ' < D.gap)
    (hρ : δ' < D.ρ) (hz : ∀ i x, x.1 ≤ 2 → h i x = 0) (hi : ∀ i, c₀ (D.inv i) = c₀ i) (hc : ∀ i, D.pr (c₀ i) = c₀ i)
    (hh : UniCyl (k + 1) δ fun i x => h i x - capCut x.1 • c₀ i) {C : ℝ} (hC : ∀ i, ‖c₀ i‖ ≤ C) (hop : UniCyl k δ (D.op h)) :
    ∃ (N : ι → ℝ × ℝ → E) (κ : ι → E), UniNeck (k + 2) δ' D.R N ∧ (∃ C', ∀ i, ‖κ i‖ ≤ C') ∧
      (∀ i, D.parC (D.op h) i = c₀ i + (D.avg N i - (2 : ℝ) • κ i)) ∧
      ∀ i x, D.par (D.op h) i x - h i x = (D.avg N i - (2 : ℝ) • κ i) + F3 (D.b i x) • (N i x - D.avg N i) := by
  have H : D.IsFar (k + 1) δ h c₀ := ⟨hz, hi, fun i => hh.member i⟩
  have hzer := uni_zer H h0 h0' hρ hh hC
  set δ₀ := min δ δ' with hδ₀
  have p0 : 0 < δ₀ := lt_min h0 h0'
  have p1 : δ₀ < D.gap := (min_le_left _ _).trans_lt h1
  have hr := uni_rhs (D := D.toNeckData) h0.le hop
  have z0 := hzer.mono (Nat.le_succ k) p0.le (min_le_right δ δ')
  have hG := (hr.mono le_rfl p0.le (min_le_left δ δ')).sub z0
  have eG : ∀ i x, D.b i x • D.Ψ i x (D.gluF (D.op h) i x) - D.zer h i x = D.b i x • dbarS D.J (D.S i) (D.gau h i) x := fun i x => by
    rw [(gluF_op H).1, lin, map_add, D.Ψ_Φ, zer, smul_add, add_sub_cancel_right]
    rfl
  obtain ⟨Cκ, hκ⟩ := (D.cls.uniCyl_loopSol p0 p1 hk D.S_mem hG).1
  set κ : ι → E := fun i => (loopSol D.J (D.S i) D.pr fun x => D.b i x • D.Ψ i x (D.gluF (D.op h) i x) - D.zer h i x).1 with hκd
  have hκp : ∀ i, D.pr (κ i) = κ i := fun i => (D.cls.loopSol_spec (D.S_mem i) p0 p1 hk (hG.member i)).2.1
  have hw : ∀ i x, D.w (D.op h) i x = D.gau h i x - (2 : ℝ) • κ i + D.two (D.zer h) i x := fun i x => by
    have H0 : D.IsFar (k + 1) δ₀ h c₀ := ⟨hz, hi, fun i => (H.cls i).mono le_rfl p0.le (min_le_left _ _)⟩
    rw [← two_gau H0 (by omega) p0 p1 hk hG eG i x, w]
    have hs : ∀ j, loopSol D.J (D.S j) D.pr (fun x => D.b j x • D.Ψ j x (D.gluF (D.op h) j x)) =
        loopSol D.J (D.S j) D.pr (fun x => D.b j x • D.Ψ j x (D.gluF (D.op h) j x) - D.zer h j x) +
          loopSol D.J (D.S j) D.pr (D.zer h j) := fun j => by
      have := (D.cls.loopSol_spec (D.S_mem j) p0 p1 hk (hG.member j)).2.add
        (D.cls.loopSol_spec (D.S_mem j) p0 p1 hk (z0.member j)).2
      simp only [sub_add_cancel] at this
      exact D.cls.sol_eq (D.S_mem j) this
    simp only [two, hs, Prod.snd_add, Pi.add_apply]
    abel
  -- the function `N`
  set N : ι → ℝ × ℝ → E := fun i x => D.Φ i x (D.two (D.zer h) i x) - (D.Φ i x - D.A i) ((2 : ℝ) • κ i) with hNd
  have hN : UniNeck (k + 2) δ' D.R N := by
    have hκ2 : ∀ i, ‖(2 : ℝ) • κ i‖ ≤ 2 * Cκ := fun i => by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (hκ i) zero_le_two
    exact ((uniNeck_two h0' h1' (by omega) hzer).mul_one D.R_le h0'.le D.uniSmooth_Φ).sub (UniNeck.of_smooth D.R_le h0'.le hρ
      (D.smooth_Φ.apply_one (fun _ _ => neckWt_nonneg _ _) (UniSmooth.const hκ2)))
  obtain ⟨CA, hCA⟩ := D.A_le
  set κ' : ι → E := fun i => D.A i (κ i) with hκ'
  have hκp' : ∀ i, D.pr (κ' i) = κ' i := fun i => by
    have := D.A_pr i (κ i)
    rw [hκp] at this
    exact this
  have hq : ∀ i x, D.q (D.op h) i x = D.glu h i x + (N i x + -((2 : ℝ) • κ' i)) := fun i x => by
    rw [q, hw, map_add, map_sub, gau, D.Φ_Ψ, hNd]
    simp only [sub_apply, map_smul, hκ']
    module
  have cN : ∀ i, Continuous (N i) := fun i => by
    have a1 := (differentiable_Φ (D := D.toNeckData) i).continuous
    have a2 := (differentiable_two (D := D) h0' h1' (by omega) hzer i).continuous
    exact (a1.clm_apply a2).sub ((a1.sub continuous_const).clm_apply continuous_const)
  have hm : ∀ i, D.avg (D.q (D.op h)) i = D.avg (D.glu h) i + (D.avg N i - (2 : ℝ) • κ' i) := fun i => by
    have hm0 : D.mean (D.q (D.op h)) i = D.mean (D.glu h) i + (D.mean N i - (2 : ℝ) • κ' i) := by
      rw [show D.q (D.op h) = fun i x => D.glu h i x + (N i x + -((2 : ℝ) • κ' i)) from
          funext fun i => funext fun x => hq i x,
        mean_add (q := D.glu h) (q' := fun i x => N i x + -((2 : ℝ) • κ' i))
          (fun i => (glu_class H h0.le i).cont) (fun i => (cN i).add continuous_const),
        mean_add_const (q := N) (q' := fun i x => N i x + -((2 : ℝ) • κ' i)) cN
          (fun i => -((2 : ℝ) • κ' i)) fun i t => rfl, ← sub_eq_add_neg]
    rw [avg, hm0, map_add, map_sub, map_smul, hκp']; rfl
  have ha := antSol_op H hc (by omega) h0
  refine ⟨N, κ', hN, ⟨CA * Cκ, fun i => (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hCA i) (hκ i) (norm_nonneg _) ((norm_nonneg _).trans (hCA i)))⟩, fun i => ?_, fun i x => ?_⟩
  · rw [parC, hm, ha]; module
  · have e1 : D.P (D.op h) i x = D.ant (D.avg (D.glu h)) h i x := by
      rw [P, ha]
      simp only [sub_add_cancel]
    rw [par, hm, hq, e1]
    conv_lhs => rw [glu_ant (D := D.toNeckData) (D.avg (D.glu h)) h i x]
    module

/-- **The left remainder gains a derivative, and the weight up to `ρ`**, uniformly: `par (𝒯 h) - h` is a bounded constant, the same at the two ends, plus a
function bounded in `H^{k+2,δ'}`. -/
theorem left_bound (hk : 2 ≤ k) (h0 : 0 < δ) (h1 : δ < D.gap) (h0' : 0 < δ') (h1' : δ' < D.gap)
    (hρ : δ' < D.ρ) (hz : ∀ i x, x.1 ≤ 2 → h i x = 0) (hi : ∀ i, c₀ (D.inv i) = c₀ i) (hc : ∀ i, D.pr (c₀ i) = c₀ i)
    (hh : UniCyl (k + 1) δ fun i x => h i x - capCut x.1 • c₀ i) {C : ℝ} (hC : ∀ i, ‖c₀ i‖ ≤ C) (hop : UniCyl k δ (D.op h)) :
    (∃ C', ∀ i, ‖D.parC (D.op h) i - c₀ i‖ ≤ C') ∧
      UniHalf (k + 2) δ' fun i x => D.par (D.op h) i x - h i x - (D.parC (D.op h) i - c₀ i) := by
  obtain ⟨N, κ, hN, ⟨Cκ, hκ⟩, e1, e2⟩ := par_op hk h0 h1 h0' h1' hρ hz hi hc hh hC hop
  obtain ⟨B, hB0, hB⟩ := exists_avg (D := D) (by omega) h0'.le hN
  refine ⟨⟨B + 2 * Cκ, fun i => ?_⟩, ?_⟩
  · rw [e1, add_sub_cancel_left]
    refine (norm_sub_le _ _).trans (add_le_add ((hB i).trans ?_) ?_)
    · refine mul_le_of_le_one_right hB0 (Real.exp_le_one_iff.2 ?_)
      have := D.R_le i
      nlinarith
    · rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (hκ i) zero_le_two
  · have h2 := (hN.sub (UniNeck.of_const h0' hB)).smul_one (D.uniSmooth_phi Neck.contDiff_F3)
    refine (h2.toHalf fun i x hx => ?_).congr fun i x _ => ?_
    · rw [b_zero hx, Neck.F3_zero, zero_smul]
    · rw [e1, e2]; abel

/-! ## 3. Linearity -/

lemma gluF_lin (r : ℝ) (i : ι) (x : ℝ × ℝ) : D.gluF (fun i x => r • ξ i x + ξ' i x) i x = r • D.gluF ξ i x + D.gluF ξ' i x := by
  simp only [gluF, rf]; module

lemma w_lin (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ') (r : ℝ) (i : ι) (x : ℝ × ℝ) :
    D.w (fun i x => r • ξ i x + ξ' i x) i x = r • D.w ξ i x + D.w ξ' i x := by
  have h2 := fun i => D.cls.loopSol_lin (D.S_mem i) h0 h1 hk ((uni_rhs (D := D.toNeckData) h0.le hξ).member i)
    ((uni_rhs (D := D.toNeckData) h0.le hξ').member i) r
  have h3 : ∀ i, (fun x => D.b i x • D.Ψ i x (D.gluF (fun i x => r • ξ i x + ξ' i x) i x)) =
      fun x => r • (D.b i x • D.Ψ i x (D.gluF ξ i x)) + D.b i x • D.Ψ i x (D.gluF ξ' i x) := fun i => funext fun x => by
    rw [gluF_lin, map_add, map_smul]; module
  simp only [w, two, h3, h2, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
  module

lemma q_lin (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ') (r : ℝ) (i : ι) (x : ℝ × ℝ) :
    D.q (fun i x => r • ξ i x + ξ' i x) i x = r • D.q ξ i x + D.q ξ' i x := by
  rw [q, w_lin h0 h1 hk hξ hξ', map_add, map_smul]; rfl

lemma continuous_q (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) : Continuous (D.q ξ i) :=
  ((D.uniSmooth_Φ).smooth i).continuous.clm_apply (differentiable_two (D := D) h0 h1 hk (uni_rhs h0.le hξ) i).continuous

lemma avg_q_lin (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ') (r : ℝ) (i : ι) :
    D.avg (D.q fun i x => r • ξ i x + ξ' i x) i = r • D.avg (D.q ξ) i + D.avg (D.q ξ') i := by
  have h2 : D.q (fun i x => r • ξ i x + ξ' i x) = fun i x => r • D.q ξ i x + D.q ξ' i x :=
    funext fun i => funext fun x => q_lin h0 h1 hk hξ hξ' r i x
  have h3 : D.mean (fun i x => r • D.q ξ i x) i = r • D.mean (D.q ξ) i := integral_smul r _
  rw [avg, h2, mean_add (q := fun i x => r • D.q ξ i x) (fun i => (continuous_q h0 h1 hk hξ i).const_smul r)
    (continuous_q h0 h1 hk hξ'), h3, map_add, map_smul]
  rfl

lemma antSol_lin (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ') (r : ℝ) (i : ι) :
    D.antSol (fun i x => r • ξ i x + ξ' i x) i = r • D.antSol ξ i + D.antSol ξ' i := by
  refine Eq.trans ?_ (D.cls.loopSol_lin (Sc_mem i) h0 h1 hk (antC_class (D := D.toNeckData) i h0.le hξ)
    (antC_class (D := D.toNeckData) i h0.le hξ') r)
  rw [antSol]
  refine congrArg _ (funext fun y => ?_)
  simp only [antC, antF, rf]
  module

theorem par_lin (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ') (r : ℝ) (i : ι) (x : ℝ × ℝ) :
    D.par (fun i x => r • ξ i x + ξ' i x) i x = r • D.par ξ i x + D.par ξ' i x := by
  have h2 : D.P (fun i x => r • ξ i x + ξ' i x) i x = r • D.P ξ i x + D.P ξ' i x := by
    rw [P, antSol_lin h0 h1 hk hξ hξ' r i]
    simp only [P, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    module
  simp only [par, avg_q_lin h0 h1 hk hξ hξ' r i, q_lin h0 h1 hk hξ hξ' r i x, h2]
  module

theorem parC_lin (h0 : 0 < δ) (h1 : δ < D.gap) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ') (r : ℝ) (i : ι) :
    D.parC (fun i x => r • ξ i x + ξ' i x) i = r • D.parC ξ i + D.parC ξ' i := by
  rw [parC, avg_q_lin h0 h1 hk hξ hξ' r i, antSol_lin h0 h1 hk hξ hξ' r i, parC, parC, Prod.fst_add, Prod.smul_fst]
  module

end LoopNeck

end SFT.Fredholm
