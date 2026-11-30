import GWMemoir.SobolevCompNC1JC
import GWMemoir.SaQFredJVSc2

/-!
# Multiplication by `a(c + r)` as a `C¹` map of `(c, r)`, with derivative Lipschitz on bounded sets

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2), (3)
(pp. 107, 168–169) and Thm 5.7 (p. 164), on the cylinder `ℝ × S¹`.  For `3 ≤ k`, `2 ≤ j ≤ k`,
`δ ≥ 0` and smooth `a : ℝⁿ → ℝ`, the multiplication operator `g ↦ a(c + r) g` on `H^{j,δ}`, with
`c ∈ ℝⁿ` constant and `r ∈ (H^{k,δ})ⁿ`, is the map `B(p, q) = DA(p) q` of the memoir's proof
read with `p = c + r`.

## Reading

1. **The shifted composition `Φ(c, r) = G(c + r) - G(c)`** (`sobCompN_compShift`) has the
   derivative `(ĉ, r̂) ↦ Σ_l ĉ_l S_l(c, r) + Σ_l ∂_l G(c + r) r̂_l`
   (`sobCompNC1J_hasStrictFDerivAt`), with `S_l(c, r) = ∂_l G(c + r) - ∂_l G(c)`.  `S_l` is
   Lipschitz on bounded sets jointly in `(c, r)` (`saQJV_S_lip`, from `sobCompN_compShift_lip`
   and `sobCompNC1J_shP_lip`), so **the derivative of `Φ` is Lipschitz on bounded sets**
   (`saQJV_dPhi_lip`).
2. **The multiplication operator** `M_a(c, r) = a(c) · id + mul(Φ_a(c, r))` on `H^{j,δ}`
   (`saQJV_mul1`), with `mul : H^{k,δ} → L(H^{j,δ}, H^{j,δ})` the bounded bilinear product of
   Thm 5.7 (`mulL`, `saQJV_mulM`), represents `g ↦ a(c + r) g` (`saQJV_val_mul1`).  It is
   differentiable with derivative `(ĉ, r̂) ↦ (Da(c) ĉ) · id + mul(DΦ_a(c, r)(ĉ, r̂))`
   (`saQJV_hasFDerivAt_mul1`), which represents multiplication by
   `Σ_l ∂_l a(c + r) (ĉ_l + r̂_l)`, the memoir's `B(p, q) = DA(p) q` (`saQJV_val_dmul1`); it is
   `C¹` (`saQJV_contDiff_mul1`), and its derivative is Lipschitz on bounded sets
   (`saQJV_dmul1_lip`).
3. **Finite sums** `(g_i) ↦ Σ_i a_i(c + r) g_i` (`saQJV_mulOp`): the same three statements
   (`saQJV_val_mulOp`, `saQJV_hasFDerivAt_mulOp`, `saQJV_val_dmulOp`, `saQJV_contDiff_mulOp`,
   `saQJV_dmulOp_lip`),
   and `saQJV_mulOp_zero`: the operator vanishes at `(0, 0)` when every `a_i(0) = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology NNReal
open Set Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg GWMemoir.SobCompN GWMemoir.SobCompNC1
open GWMemoir.SobAlg.CompC1 (mulB val_mulB)

noncomputable section

namespace GWMemoir

variable {n : ℕ}

/-! ## 1. The derivative of the shifted composition is Lipschitz on bounded sets -/

section DPhi

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)

/-- **`S_l(c, r) = ∂_l G(c + r) - ∂_l G(c)` is Lipschitz on bounded sets** in `(c, r)`. -/
theorem saQJV_S_lip (l : Fin n) (ρ R : ℝ) : ∃ L, 0 ≤ L ∧ ∀ c c' : Fin n → ℝ,
    ∀ r r' : Fin n → H k hδ, ‖c‖ ≤ ρ → ‖c'‖ ≤ ρ → ‖r‖ ≤ R → ‖r'‖ ≤ R →
      ‖sobCompNC1J_S hk hδ hG l c r - sobCompNC1J_S hk hδ hG l c' r'‖ ≤
        L * (‖c - c'‖ + ‖r - r'‖) := by
  obtain ⟨L1, hL1, h1⟩ := sobCompN_compShift_lip hk hδ (sobCompNC1_contDiff_pd hG l) ρ R
  obtain ⟨C, hC0, hC⟩ := sobCompNC1J_shP_lip hk hδ (sobCompNC1J_contDiff_Fpd hG l) (p := n) ρ R
  refine ⟨L1 + C * max R 0, by positivity, fun c c' r r' hc hc' hr hr' => ?_⟩
  have hρ : 0 ≤ ρ := (norm_nonneg c).trans hc
  have e : sobCompNC1J_S hk hδ hG l c r - sobCompNC1J_S hk hδ hG l c' r' =
      (sobCompNC1J_S hk hδ hG l c r - sobCompNC1J_S hk hδ hG l c r') +
      (sobCompNC1J_S hk hδ hG l c r' - sobCompNC1J_S hk hδ hG l c' r') := by abel
  have t1 : ‖sobCompNC1J_S hk hδ hG l c r - sobCompNC1J_S hk hδ hG l c r'‖ ≤ L1 * ‖r - r'‖ :=
    h1 c hc r r' hr hr'
  have t2 : ‖sobCompNC1J_S hk hδ hG l c r' - sobCompNC1J_S hk hδ hG l c' r'‖ ≤
      C * ‖c - c'‖ * ‖r'‖ := by
    rw [sobCompNC1J_S_eq_shP, sobCompNC1J_S_eq_shP]
    exact hC c c' 0 hc hc' (by rw [norm_zero]; exact hρ) r' hr'
  have hrR : ‖r'‖ ≤ max R 0 := hr'.trans (le_max_left _ _)
  have t3 : C * ‖c - c'‖ * ‖r'‖ ≤ C * max R 0 * ‖c - c'‖ := by
    rw [mul_right_comm]; gcongr
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hn1 := norm_nonneg (c - c')
  have hn2 := norm_nonneg (r - r')
  nlinarith [mul_nonneg hL1 hn1, mul_nonneg (mul_nonneg hC0 (le_max_right R 0)) hn2]

/-- The derivative `h ↦ Σ_l ∂_l G(c + r) h_l` of `r ↦ G(c + r) - G(c)`, written with
`∂_l G(c + r) = ∂_l G(c) + S_l(c, r)`. -/
lemma saQJV_dComp_apply (c : Fin n → ℝ) (r h : Fin n → H k hδ) :
    sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG c) r h =
      ∑ l, (sobCompNC1_pd G l c • h l + mulB hk hδ (sobCompNC1J_S hk hδ hG l c r) (h l)) := by
  rw [sobCompNC1_dComp_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [sobCompNC1_dCompL, sobCompNC1_pd_Gc, add_zero, sobCompNC1_dG1_Gc hk hδ hG]
  rfl

/-- The derivative of `Φ(c, r) = G(c + r) - G(c)` at `z = (c, r)`. -/
def saQJV_dPhi (z : (Fin n → ℝ) × (Fin n → H k hδ)) :
    ((Fin n → ℝ) × (Fin n → H k hδ)) →L[ℝ] H k hδ :=
  (sobCompNC1J_Dc hk hδ hG z.1 z.2).coprod
    (sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG z.1) z.2)

lemma saQJV_hasFDerivAt_Phi (z : (Fin n → ℝ) × (Fin n → H k hδ)) :
    HasFDerivAt (fun z : (Fin n → ℝ) × (Fin n → H k hδ) => sobCompN_compShift hk hδ hG z.1 z.2)
      (saQJV_dPhi hk hδ hG z) z :=
  (sobCompNC1J_hasStrictFDerivAt hk hδ hG z).hasFDerivAt

/-- `‖A.coprod B‖ ≤ ‖A‖ + ‖B‖`. -/
lemma saQJV_norm_coprod_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) : ‖A.coprod B‖ ≤ ‖A‖ + ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [ContinuousLinearMap.coprod_apply]
  refine (norm_add_le _ _).trans ?_
  have h1 := A.le_opNorm x.1
  have h2 := B.le_opNorm x.2
  have h3 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have h4 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
  nlinarith [norm_nonneg A, norm_nonneg B]

/-- **The derivative of `Φ` is Lipschitz on bounded sets.** -/
theorem saQJV_dPhi_lip (R : ℝ) : ∃ L, 0 ≤ L ∧ ∀ z z' : (Fin n → ℝ) × (Fin n → H k hδ),
    ‖z‖ ≤ R → ‖z'‖ ≤ R → ‖saQJV_dPhi hk hδ hG z - saQJV_dPhi hk hδ hG z'‖ ≤ L * ‖z - z'‖ := by
  choose LS hLS0 hLS using fun l => saQJV_S_lip hk hδ hG l R R
  have hpd : ∀ l, ∃ K : ℝ≥0, LipschitzOnWith K (sobCompNC1_pd G l) (closedBall 0 (max R 0)) :=
    fun l => ((sobCompNC1_contDiff_pd hG l).contDiffOn).exists_lipschitzOnWith (by simp)
      (convex_closedBall _ _) (isCompact_closedBall _ _)
  choose Kp hKp using hpd
  set M := ‖(mulB hk hδ : H k hδ →L[ℝ] H k hδ →L[ℝ] H k hδ)‖ with hM
  refine ⟨∑ l, (2 * LS l + (Kp l : ℝ) + M * (2 * LS l)), by
    refine Finset.sum_nonneg fun l _ => ?_
    have := hLS0 l
    positivity, fun z z' hz hz' => ?_⟩
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hz1 : ‖z.1‖ ≤ R := (norm_fst_le z).trans hz
  have hz2 : ‖z.2‖ ≤ R := (norm_snd_le z).trans hz
  have hz1' : ‖z'.1‖ ≤ R := (norm_fst_le z').trans hz'
  have hz2' : ‖z'.2‖ ≤ R := (norm_snd_le z').trans hz'
  have hd1 : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := norm_fst_le (z - z')
  have hd2 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := norm_snd_le (z - z')
  set D := ‖z - z'‖
  have hS : ∀ l, ‖sobCompNC1J_S hk hδ hG l z.1 z.2 - sobCompNC1J_S hk hδ hG l z'.1 z'.2‖ ≤
      2 * LS l * D := fun l => (hLS l _ _ _ _ hz1 hz1' hz2 hz2').trans (by
        have := hLS0 l; nlinarith)
  have hP : ∀ l, |sobCompNC1_pd G l z.1 - sobCompNC1_pd G l z'.1| ≤ Kp l * D := fun l => by
    have h := (hKp l).dist_le_mul z.1 (by simp [hz1, max_eq_left hR])
      z'.1 (by simp [hz1', max_eq_left hR])
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h.trans (by gcongr)
  -- the `c`-partials
  have hDc : ‖sobCompNC1J_Dc hk hδ hG z.1 z.2 - sobCompNC1J_Dc hk hδ hG z'.1 z'.2‖ ≤
      ∑ l, 2 * LS l * D := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun l _ => by
      have := hLS0 l; positivity) fun ĉ => ?_
    rw [sub_apply, sobCompNC1J_Dc_apply, sobCompNC1J_Dc_apply,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [← smul_sub, norm_smul]
    calc ‖ĉ l‖ * _ ≤ ‖ĉ‖ * (2 * LS l * D) :=
          mul_le_mul (norm_le_pi_norm ĉ l) (hS l) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  -- the `r`-partials
  have hDr : ‖sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG z.1) z.2 -
      sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG z'.1) z'.2‖ ≤
      ∑ l, ((Kp l : ℝ) + M * (2 * LS l)) * D := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun l _ => by
      have := hLS0 l; positivity) fun h => ?_
    rw [sub_apply, saQJV_dComp_apply hk hδ hG, saQJV_dComp_apply hk hδ hG,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have e : sobCompNC1_pd G l z.1 • h l + mulB hk hδ (sobCompNC1J_S hk hδ hG l z.1 z.2) (h l) -
        (sobCompNC1_pd G l z'.1 • h l + mulB hk hδ (sobCompNC1J_S hk hδ hG l z'.1 z'.2) (h l)) =
        (sobCompNC1_pd G l z.1 - sobCompNC1_pd G l z'.1) • h l +
          mulB hk hδ (sobCompNC1J_S hk hδ hG l z.1 z.2 - sobCompNC1J_S hk hδ hG l z'.1 z'.2)
            (h l) := by
      rw [map_sub, sub_apply, sub_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have hl : ‖h l‖ ≤ ‖h‖ := norm_le_pi_norm h l
    have m1 : ‖(sobCompNC1_pd G l z.1 - sobCompNC1_pd G l z'.1) • h l‖ ≤ Kp l * D * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hP l) hl (norm_nonneg _) (by positivity)
    have m2 : ‖mulB hk hδ (sobCompNC1J_S hk hδ hG l z.1 z.2 -
        sobCompNC1J_S hk hδ hG l z'.1 z'.2) (h l)‖ ≤ M * (2 * LS l * D) * ‖h‖ := by
      refine ((mulB hk hδ).le_opNorm₂ _ _).trans ?_
      have := hLS0 l
      gcongr
      exact hS l
    nlinarith [m1, m2]
  have e : saQJV_dPhi hk hδ hG z - saQJV_dPhi hk hδ hG z' =
      (sobCompNC1J_Dc hk hδ hG z.1 z.2 - sobCompNC1J_Dc hk hδ hG z'.1 z'.2).coprod
        (sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG z.1) z.2 -
          sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG z'.1) z'.2) := by
    ext <;> simp [saQJV_dPhi]
  rw [e]
  refine (saQJV_norm_coprod_le _ _).trans ((add_le_add hDc hDr).trans (le_of_eq ?_))
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => by ring

end DPhi

/-! ## 2. The multiplication operator `g ↦ a(c + r) g` -/

section Mul1

variable {δ : ℝ} {k j : ℕ} (hk : 3 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k) (hδ : 0 ≤ δ)

/-- **The product of Thm 5.7 as a bounded bilinear map** `H^{k,δ} × H^{j,δ} → H^{j,δ}`. -/
def saQJV_mulM : H k hδ →L[ℝ] H j hδ →L[ℝ] H j hδ :=
  (ContinuousLinearMap.compL ℝ (H j hδ) (H j (add_nonneg hδ hδ)) (H j hδ)
    (inclH hδ (add_nonneg hδ hδ) le_rfl (le_add_of_nonneg_right hδ))).comp
    (mulL hk hj hjk hδ hδ)

lemma saQJV_val_mulM (u : H k hδ) (g : H j hδ) :
    (H.val (saQJV_mulM hk hj hjk hδ u g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => H.val u x * H.val g x :=
  val_mulH hk hj hjk hδ hδ u g

variable {a : (Fin n → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)

/-- **Multiplication by `a(c + r)`** on `H^{j,δ}`: `a(c) · id + mul(a(c + r) - a(c))`. -/
def saQJV_mul1 (z : (Fin n → ℝ) × (Fin n → H k hδ)) : H j hδ →L[ℝ] H j hδ :=
  a z.1 • ContinuousLinearMap.id ℝ (H j hδ) +
    saQJV_mulM hk hj hjk hδ (sobCompN_compShift hk hδ ha z.1 z.2)

/-- `M_a(c, r) g` represents `a(c + r) g`. -/
lemma saQJV_val_mul1 (z : (Fin n → ℝ) × (Fin n → H k hδ)) (g : H j hδ) :
    (H.val (saQJV_mul1 hk hj hjk hδ ha z g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => a (z.1 + fun l => H.val (z.2 l) x) * H.val g x := by
  filter_upwards [val_add_ae (a z.1 • g)
      (saQJV_mulM hk hj hjk hδ (sobCompN_compShift hk hδ ha z.1 z.2) g),
    val_smul_ae (a z.1) g, saQJV_val_mulM hk hj hjk hδ (sobCompN_compShift hk hδ ha z.1 z.2) g,
    sobCompN_val_compShift hk hδ ha z.1 z.2] with x h1 h2 h3 h4
  change H.val (a z.1 • g + saQJV_mulM hk hj hjk hδ _ g) x = _
  rw [h1, h2, h3, h4, smul_eq_mul]
  ring

/-- The derivative of `M_a` at `z`. -/
def saQJV_dmul1 (z : (Fin n → ℝ) × (Fin n → H k hδ)) :
    ((Fin n → ℝ) × (Fin n → H k hδ)) →L[ℝ] (H j hδ →L[ℝ] H j hδ) :=
  ((fderiv ℝ a z.1).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight
      (ContinuousLinearMap.id ℝ (H j hδ)) +
    (saQJV_mulM hk hj hjk hδ).comp (saQJV_dPhi hk hδ ha z)

theorem saQJV_hasFDerivAt_mul1 (z : (Fin n → ℝ) × (Fin n → H k hδ)) :
    HasFDerivAt (saQJV_mul1 hk hj hjk hδ ha) (saQJV_dmul1 hk hj hjk hδ ha z) z := by
  have h1 : HasFDerivAt (fun z : (Fin n → ℝ) × (Fin n → H k hδ) => a z.1)
      ((fderiv ℝ a z.1).comp (ContinuousLinearMap.fst ℝ _ _)) z :=
    ((ha.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z hasFDerivAt_fst
  exact (h1.smul_const (ContinuousLinearMap.id ℝ (H j hδ))).add
    ((saQJV_mulM hk hj hjk hδ).hasFDerivAt.comp z (saQJV_hasFDerivAt_Phi hk hδ ha z))

/-- A finite sum in `H^{k,δ}` represents the sum of the representatives. -/
lemma saQJV_val_sum {ι : Type*} [Fintype ι] {m : ℕ} {d : ℝ} {hd : 0 ≤ d} (f : ι → H m hd)
    (F : ι → ℝ × ℝ → ℝ) (h : ∀ i, (H.val (f i) : ℝ × ℝ → ℝ) =ᵐ[cyl] F i) :
    (H.val (∑ i, f i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ i, F i x := by
  have e : H.val (∑ i, f i) = ∑ i, H.val (f i) := map_sum (valCLM m hd) f Finset.univ
  rw [e]
  filter_upwards [saQW_coeFn_sum Finset.univ fun i => H.val (f i), ae_all_iff.2 h] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => h2 i

/-- **The derivative of `M_a` is multiplication by `DA(c + r)(ĉ + r̂)`** (the memoir's (5.65),
`DL_a(u) û · η = B(⊕_a u, ⊕_a û) ⊕̂_a η` with `B(p, q) = DA(p) q`):
`DM_a(c, r)(ĉ, r̂) g` represents `Σ_l ∂_l a(c + r) (ĉ_l + r̂_l) · g`. -/
lemma saQJV_val_dmul1 (z w : (Fin n → ℝ) × (Fin n → H k hδ)) (g : H j hδ) :
    (H.val (saQJV_dmul1 hk hj hjk hδ ha z w g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => (∑ l, sobCompNC1_pd a l (z.1 + fun l' => H.val (z.2 l') x) *
        (w.1 l + H.val (w.2 l) x)) * H.val g x := by
  set S := fun l => sobCompNC1J_S hk hδ ha l z.1 z.2
  have e1 : saQJV_dmul1 hk hj hjk hδ ha z w g = fderiv ℝ a z.1 w.1 • g +
      saQJV_mulM hk hj hjk hδ (saQJV_dPhi hk hδ ha z w) g := by
    simp [saQJV_dmul1]
  have e2 : saQJV_dPhi hk hδ ha z w = ∑ l, w.1 l • S l +
      ∑ l, (sobCompNC1_pd a l z.1 • w.2 l + mulB hk hδ (S l) (w.2 l)) := by
    simp only [saQJV_dPhi, ContinuousLinearMap.coprod_apply, sobCompNC1J_Dc_apply,
      saQJV_dComp_apply hk hδ ha, S]
  have hS : ∀ l, (H.val (S l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      sobCompNC1_pd a l (z.1 + fun l' => H.val (z.2 l') x) - sobCompNC1_pd a l z.1 := fun l =>
    sobCompN_val_compShift hk hδ (sobCompNC1_contDiff_pd ha l) z.1 z.2
  have h1 := saQJV_val_sum (fun l => w.1 l • S l) _ fun l => (val_smul_ae (w.1 l) (S l))
  have h2 := saQJV_val_sum (fun l => sobCompNC1_pd a l z.1 • w.2 l + mulB hk hδ (S l) (w.2 l))
    _ fun l => val_add_ae _ _
  have h3 : (H.val (saQJV_dPhi hk hδ ha z w) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      (H.val (∑ l, w.1 l • S l) : ℝ × ℝ → ℝ) x +
        (H.val (∑ l, (sobCompNC1_pd a l z.1 • w.2 l + mulB hk hδ (S l) (w.2 l))) :
          ℝ × ℝ → ℝ) x := by
    rw [e2]; exact val_add_ae _ _
  rw [e1]
  filter_upwards [val_add_ae (fderiv ℝ a z.1 w.1 • g)
      (saQJV_mulM hk hj hjk hδ (saQJV_dPhi hk hδ ha z w) g),
    val_smul_ae (fderiv ℝ a z.1 w.1) g,
    saQJV_val_mulM hk hj hjk hδ (saQJV_dPhi hk hδ ha z w) g, h3, h1, h2, ae_all_iff.2 hS,
    ae_all_iff.2 fun l => val_smul_ae (sobCompNC1_pd a l z.1) (w.2 l),
    ae_all_iff.2 fun l => val_mulB hk hδ (S l) (w.2 l)] with x a1 a2 a3 a4 a5 a6 a7 a8 a9
  rw [a1, a2, a3, a4, a5, a6, smul_eq_mul, sobCompNC1_fderiv_eq_sum]
  simp only [a7, a8, a9, smul_eq_mul]
  have key : ∑ l, sobCompNC1_pd a l z.1 * w.1 l + (∑ l, w.1 l *
      (sobCompNC1_pd a l (z.1 + fun l' => H.val (z.2 l') x) - sobCompNC1_pd a l z.1) +
      ∑ l, (sobCompNC1_pd a l z.1 * H.val (w.2 l) x +
        (sobCompNC1_pd a l (z.1 + fun l' => H.val (z.2 l') x) - sobCompNC1_pd a l z.1) *
          H.val (w.2 l) x)) =
      ∑ l, sobCompNC1_pd a l (z.1 + fun l' => H.val (z.2 l') x) *
        (w.1 l + H.val (w.2 l) x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [← key]
  ring

/-- **`M_a` is `C¹`** on `ℝⁿ × (H^{k,δ})ⁿ`. -/
theorem saQJV_contDiff_mul1 : ContDiff ℝ 1 (saQJV_mul1 hk hj hjk hδ ha) := by
  have h1 : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × (Fin n → H k hδ) => a z.1) :=
    (ha.of_le (by simp)).comp contDiff_fst
  exact (h1.smul contDiff_const).add
    ((saQJV_mulM hk hj hjk hδ).contDiff.comp (sobCompNC1J_contDiff_one hk hδ ha))

/-- **The derivative of `M_a` is Lipschitz on bounded sets.** -/
theorem saQJV_dmul1_lip (R : ℝ) : ∃ L, 0 ≤ L ∧ ∀ z z' : (Fin n → ℝ) × (Fin n → H k hδ),
    ‖z‖ ≤ R → ‖z'‖ ≤ R →
      ‖saQJV_dmul1 hk hj hjk hδ ha z - saQJV_dmul1 hk hj hjk hδ ha z'‖ ≤ L * ‖z - z'‖ := by
  obtain ⟨LΦ, hLΦ0, hLΦ⟩ := saQJV_dPhi_lip hk hδ ha R
  obtain ⟨Ka, hKa⟩ := ((ha.fderiv_right (m := ∞) le_rfl).contDiffOn
    (s := closedBall (0 : Fin n → ℝ) (max R 0))).exists_lipschitzOnWith (by simp)
      (convex_closedBall _ _) (isCompact_closedBall _ _)
  set M := ‖saQJV_mulM hk hj hjk hδ‖
  refine ⟨(Ka : ℝ) * ‖ContinuousLinearMap.id ℝ (H j hδ)‖ + M * LΦ, by positivity,
    fun z z' hz hz' => ?_⟩
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hz1 : ‖z.1‖ ≤ R := (norm_fst_le z).trans hz
  have hz1' : ‖z'.1‖ ≤ R := (norm_fst_le z').trans hz'
  have hd1 : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := norm_fst_le (z - z')
  have hA : ‖fderiv ℝ a z.1 - fderiv ℝ a z'.1‖ ≤ Ka * ‖z - z'‖ := by
    have h := hKa.dist_le_mul z.1 (by simp [hz1, max_eq_left hR])
      z'.1 (by simp [hz1', max_eq_left hR])
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (by gcongr)
  have e : saQJV_dmul1 hk hj hjk hδ ha z - saQJV_dmul1 hk hj hjk hδ ha z' =
      ((fderiv ℝ a z.1 - fderiv ℝ a z'.1).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight
          (ContinuousLinearMap.id ℝ (H j hδ)) +
        (saQJV_mulM hk hj hjk hδ).comp (saQJV_dPhi hk hδ ha z - saQJV_dPhi hk hδ ha z') := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [saQJV_dmul1, sub_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, map_sub, sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖((fderiv ℝ a z.1 - fderiv ℝ a z'.1).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → H k hδ))).smulRight
      (ContinuousLinearMap.id ℝ (H j hδ))‖ ≤
      Ka * ‖z - z'‖ * ‖ContinuousLinearMap.id ℝ (H j hδ)‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    gcongr
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ _ _)
      (norm_nonneg _)).trans ?_
    rw [mul_one]; exact hA
  have t2 : ‖(saQJV_mulM hk hj hjk hδ).comp (saQJV_dPhi hk hδ ha z - saQJV_dPhi hk hδ ha z')‖ ≤
      M * (LΦ * ‖z - z'‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hLΦ z z' hz hz')
  nlinarith [t1, t2]

end Mul1

/-! ## 3. Finite sums `(g_i) ↦ Σ_i a_i(c + r) g_i` -/

section MulOp

variable {δ : ℝ} {k j : ℕ} (hk : 3 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k) (hδ : 0 ≤ δ)
variable {ι : Type*} [Fintype ι] {a : ι → (Fin n → ℝ) → ℝ}
  (ha : ∀ i, ContDiff ℝ ∞ (a i))

/-- `T ↦ T ∘ proj_i`, `L(H, H) → L(H^ι, H)`. -/
abbrev saQJV_prj (i : ι) : (H j hδ →L[ℝ] H j hδ) →L[ℝ] ((ι → H j hδ) →L[ℝ] H j hδ) :=
  (ContinuousLinearMap.compL ℝ (ι → H j hδ) (H j hδ) (H j hδ)).flip
    (ContinuousLinearMap.proj i)

/-- **`(g_i) ↦ Σ_i a_i(c + r) g_i`** on `(H^{j,δ})^ι`. -/
def saQJV_mulOp (z : (Fin n → ℝ) × (Fin n → H k hδ)) : (ι → H j hδ) →L[ℝ] H j hδ :=
  ∑ i, saQJV_prj hδ i (saQJV_mul1 hk hj hjk hδ (ha i) z)

lemma saQJV_mulOp_apply (z : (Fin n → ℝ) × (Fin n → H k hδ)) (g : ι → H j hδ) :
    saQJV_mulOp hk hj hjk hδ ha z g = ∑ i, saQJV_mul1 hk hj hjk hδ (ha i) z (g i) := by
  simp [saQJV_mulOp]

/-- `saQJV_mulOp` represents `Σ_i a_i(c + r) g_i`. -/
lemma saQJV_val_mulOp (z : (Fin n → ℝ) × (Fin n → H k hδ)) (g : ι → H j hδ) :
    (H.val (saQJV_mulOp hk hj hjk hδ ha z g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ i, a i (z.1 + fun l => H.val (z.2 l) x) * H.val (g i) x := by
  rw [saQJV_mulOp_apply]
  have e : H.val (∑ i, saQJV_mul1 hk hj hjk hδ (ha i) z (g i)) =
      ∑ i, H.val (saQJV_mul1 hk hj hjk hδ (ha i) z (g i)) :=
    map_sum (valCLM j hδ) _ Finset.univ
  rw [e]
  filter_upwards [saQW_coeFn_sum Finset.univ fun i =>
      H.val (saQJV_mul1 hk hj hjk hδ (ha i) z (g i)),
    ae_all_iff.2 fun i => saQJV_val_mul1 hk hj hjk hδ (ha i) z (g i)] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => h2 i

/-- The derivative of `saQJV_mulOp` at `z`. -/
def saQJV_dmulOp (z : (Fin n → ℝ) × (Fin n → H k hδ)) :
    ((Fin n → ℝ) × (Fin n → H k hδ)) →L[ℝ] ((ι → H j hδ) →L[ℝ] H j hδ) :=
  ∑ i, (saQJV_prj hδ i).comp (saQJV_dmul1 hk hj hjk hδ (ha i) z)

theorem saQJV_hasFDerivAt_mulOp (z : (Fin n → ℝ) × (Fin n → H k hδ)) :
    HasFDerivAt (saQJV_mulOp hk hj hjk hδ ha) (saQJV_dmulOp hk hj hjk hδ ha z) z := by
  have h := HasFDerivAt.sum (u := Finset.univ) fun i _ =>
    (saQJV_prj hδ i).hasFDerivAt.comp z (saQJV_hasFDerivAt_mul1 hk hj hjk hδ (ha i) z)
  have e : saQJV_mulOp hk hj hjk hδ ha =
      ∑ i, ⇑(saQJV_prj hδ i) ∘ saQJV_mul1 hk hj hjk hδ (ha i) := by
    funext z'
    simp [saQJV_mulOp, Finset.sum_apply]
  rw [e]
  exact h

/-- **The derivative of `saQJV_mulOp`** represents
`Σ_i (Σ_l ∂_l a_i(c + r) (ĉ_l + r̂_l)) g_i`. -/
lemma saQJV_val_dmulOp (z w : (Fin n → ℝ) × (Fin n → H k hδ)) (g : ι → H j hδ) :
    (H.val (saQJV_dmulOp hk hj hjk hδ ha z w g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ i, (∑ l, sobCompNC1_pd (a i) l (z.1 + fun l' => H.val (z.2 l') x) *
        (w.1 l + H.val (w.2 l) x)) * H.val (g i) x := by
  have e : saQJV_dmulOp hk hj hjk hδ ha z w g =
      ∑ i, saQJV_dmul1 hk hj hjk hδ (ha i) z w (g i) := by
    simp [saQJV_dmulOp]
  rw [e]
  exact saQJV_val_sum _ _ fun i => saQJV_val_dmul1 hk hj hjk hδ (ha i) z w (g i)

/-- **`saQJV_mulOp` is `C¹`.** -/
theorem saQJV_contDiff_mulOp : ContDiff ℝ 1 (saQJV_mulOp hk hj hjk hδ ha) := by
  have h : ContDiff ℝ 1 fun z : (Fin n → ℝ) × (Fin n → H k hδ) =>
      ∑ i, saQJV_prj hδ i (saQJV_mul1 hk hj hjk hδ (ha i) z) :=
    ContDiff.sum fun i _ => (saQJV_prj hδ i).contDiff.comp
      (saQJV_contDiff_mul1 hk hj hjk hδ (ha i))
  exact h

/-- **The derivative of `saQJV_mulOp` is Lipschitz on bounded sets.** -/
theorem saQJV_dmulOp_lip (R : ℝ) : ∃ L, 0 ≤ L ∧ ∀ z z' : (Fin n → ℝ) × (Fin n → H k hδ),
    ‖z‖ ≤ R → ‖z'‖ ≤ R →
      ‖saQJV_dmulOp hk hj hjk hδ ha z - saQJV_dmulOp hk hj hjk hδ ha z'‖ ≤ L * ‖z - z'‖ := by
  choose L hL0 hL using fun i => saQJV_dmul1_lip hk hj hjk hδ (ha i) R
  refine ⟨∑ i, ‖saQJV_prj (j := j) hδ (ι := ι) i‖ * L i, Finset.sum_nonneg fun i _ => by
    have := hL0 i; positivity, fun z z' hz hz' => ?_⟩
  rw [saQJV_dmulOp, saQJV_dmulOp, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc]
  gcongr
  exact hL i z z' hz hz'

/-- The operator vanishes at `(0, 0)` when every `a_i(0) = 0`. -/
lemma saQJV_mulOp_zero (ha0 : ∀ i, a i 0 = 0) : saQJV_mulOp hk hj hjk hδ ha 0 = 0 := by
  have hS : ∀ i, sobCompN_compShift hk hδ (ha i) (0 : Fin n → ℝ) 0 = 0 := fun i => by
    obtain ⟨C, -, hC⟩ := sobCompN_compShift_le hk hδ (ha i) 0 0
    have h := hC 0 (by simp) 0 (by simp)
    rw [norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  simp [saQJV_mulOp, saQJV_mul1, ha0, hS]

end MulOp

end GWMemoir
