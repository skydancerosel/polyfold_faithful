import SFT.Filler.AverageNorm
import SFT.Filler.AntiGluing
import SFT.Fredholm.UniformDerivative

/-!
# The mean values over the middle loop, as functions of the gluing parameter and of the map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

For the data `N` of a neck the coefficients `λ(p, h)` of the projection of the neck are linear in `h`, and they are `0` if `a(p) = 0`.

* **`NeckData.strict_lam`**: `(p, h) ↦ λ(p, h)` is strictly differentiable at `(p₀, h₀)`, for `a(p₀) = 0`, on the space `H^{3,δ₀}`; the derivative does not depend on `h`. The derivative in `p` is that of a family of operators on `H^{2,δ₀/2}`; one derivative and one half of the weight are used for it.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped ContDiff
open Set Filter Topology MeasureTheory
open SFT.Fredholm (StrongAt)
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

/-! ## 1. A family of operators which is `0` in the limit -/

/-- **Strict differentiability of `(p, ξ) ↦ T(p) ξ`**, for `ξ` of one level more, at a parameter where the norm of `T` tends to `0`. -/
theorem hasStrictFDerivAt_fam {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {X : ScBanach} {B : Set W} (hB : IsOpen B) {T : W → ScOperator X (ScBanach.const V)}
    (hT : IsScFam 1 W X (ScBanach.const V) B T) {p₀ : W} (hp : p₀ ∈ B) (h0 : Tendsto (fun p => ‖T p 0‖) (𝓝 p₀) (𝓝 0)) (ξ₀ : X 1) :
    ∃ L : W →L[ℝ] V, HasStrictFDerivAt (fun q : W × X 1 => (show X 0 →L[ℝ] V from T q.1 0) (X.incl 0 q.2)) (L.comp (ContinuousLinearMap.fst ℝ W (X 1))) (p₀, ξ₀) := by
  obtain ⟨-, T', hD, hC⟩ := hT
  have hD' : ∀ (ξ : X 1), ∀ a ∈ B, ∃ L : W →L[ℝ] V, HasFDerivAt (fun a' => (show X 0 →L[ℝ] V from T a' 0) (X.incl 0 ξ)) L a ∧ ∀ b, L b = (show V from T' (a, b) 0 ξ) := fun ξ a ha => hD 0 ξ a ha
  choose! L hL using hD'
  -- the derivative in `p` is continuous in `(p, ξ)`
  have hc : ContinuousAt (fun q : W × X 1 => L q.2 q.1) (p₀, ξ₀) := by
    refine (continuousAt_clm_apply (𝕜 := ℝ)).2 fun b => ?_
    have h1 : ContinuousOn (fun q : (W × W) × X 1 => (show V from T' q.1 0 q.2)) ((B ×ˢ univ) ×ˢ univ) := hC 0
    have h2 : ContinuousAt (fun q : (W × W) × X 1 => (show V from T' q.1 0 q.2)) ((p₀, b), ξ₀) := h1.continuousAt (((hB.prod isOpen_univ).prod isOpen_univ).mem_nhds ⟨⟨hp, mem_univ _⟩, mem_univ _⟩)
    have h3 : ContinuousAt (fun q : W × X 1 => ((q.1, b), q.2)) (p₀, ξ₀) := by fun_prop
    refine (ContinuousAt.comp (g := fun q : (W × W) × X 1 => (show V from T' q.1 0 q.2)) (f := fun q : W × X 1 => ((q.1, b), q.2)) h2 h3).congr ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds (hB.mem_nhds hp)] with q hq
    exact ((hL q.2 q.1 hq).2 b).symm
  refine ⟨L ξ₀ p₀, hasStrictFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)⟩
  have hK : 0 < ‖X.incl 0‖ + 1 := by positivity
  have hε2 : 0 < ε / 2 := by positivity
  have h1 := Metric.continuousAt_iff'.1 hc (ε / 2) hε2
  have h2 : ∀ᶠ p in 𝓝 p₀, ‖(show X 0 →L[ℝ] V from T p 0)‖ < ε / 2 / (‖X.incl 0‖ + 1) := h0.eventually (gt_mem_nhds (by positivity))
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and ((continuousAt_fst (p := (p₀, ξ₀))).eventually (h2.and (hB.mem_nhds hp))))
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds (p₀, ξ₀) hr) (Metric.ball_mem_nhds (p₀, ξ₀) hr)] with ⟨⟨p, ξ⟩, ⟨p', ξ'⟩⟩ hq
  obtain ⟨q1, q2⟩ := hq
  have q1' : p ∈ Metric.ball p₀ r ∧ ξ ∈ Metric.ball ξ₀ r := by rw [← ball_prod_same] at q1; exact q1
  have q2' : p' ∈ Metric.ball p₀ r ∧ ξ' ∈ Metric.ball ξ₀ r := by rw [← ball_prod_same] at q2; exact q2
  have hin : ∀ w ∈ Metric.ball p₀ r, (w, ξ') ∈ Metric.ball (p₀, ξ₀) r := fun w hw => by rw [← ball_prod_same]; exact ⟨hw, q2'.2⟩
  have a1 : ‖(show X 0 →L[ℝ] V from T p 0) (X.incl 0 (ξ - ξ'))‖ ≤ ε / 2 * ‖ξ - ξ'‖ := by
    have e1 := (h3 _ q1).2.1.le
    calc _ ≤ ‖(show X 0 →L[ℝ] V from T p 0)‖ * (‖X.incl 0‖ * ‖ξ - ξ'‖) := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ (ε / 2 / (‖X.incl 0‖ + 1)) * ((‖X.incl 0‖ + 1) * ‖ξ - ξ'‖) := by gcongr; linarith
      _ = ε / 2 * ‖ξ - ξ'‖ := by field_simp
  have a2 : ‖(show X 0 →L[ℝ] V from T p 0) (X.incl 0 ξ') - (show X 0 →L[ℝ] V from T p' 0) (X.incl 0 ξ') - L ξ₀ p₀ (p - p')‖ ≤ ε / 2 * ‖p - p'‖ := by
    refine (convex_ball p₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun a' => (show X 0 →L[ℝ] V from T a' 0) (X.incl 0 ξ')) (f' := fun w => L ξ' w) (fun w hw => ((hL ξ' w (h3 _ (hin w hw)).2.2).1).hasFDerivWithinAt) (fun w hw => ?_) q2'.1 q1'.1
    rw [← dist_eq_norm]; exact (h3 _ (hin w hw)).1.le
  have n1 : ‖ξ - ξ'‖ ≤ ‖((p, ξ) : W × X 1) - (p', ξ')‖ := norm_snd_le ((p, ξ) - (p', ξ'))
  have n2 : ‖p - p'‖ ≤ ‖((p, ξ) : W × X 1) - (p', ξ')‖ := norm_fst_le ((p, ξ) - (p', ξ'))
  have e : (show X 0 →L[ℝ] V from T p 0) (X.incl 0 ξ) - (show X 0 →L[ℝ] V from T p' 0) (X.incl 0 ξ') - (L ξ₀ p₀).comp (ContinuousLinearMap.fst ℝ W (X 1)) ((p, ξ) - (p', ξ')) =
      (show X 0 →L[ℝ] V from T p 0) (X.incl 0 (ξ - ξ')) + ((show X 0 →L[ℝ] V from T p 0) (X.incl 0 ξ') - (show X 0 →L[ℝ] V from T p' 0) (X.incl 0 ξ') - L ξ₀ p₀ (p - p')) := by
    have e0 : (L ξ₀ p₀).comp (ContinuousLinearMap.fst ℝ W (X 1)) ((p, ξ) - (p', ξ')) = L ξ₀ p₀ (p - p') := rfl
    have e2 : ∀ a b c d : V, a - c - d = (a - b) + (b - c - d) := fun a b c d => by abel
    rw [e0, map_sub (X.incl 0)]
    refine (congrArg₂ (fun u v : V => u - v) rfl rfl).trans ((e2 _ ((show X 0 →L[ℝ] V from T p 0) (X.incl 0 ξ')) _ _).trans (congrArg (· + _) (ContinuousLinearMap.map_sub _ _ _).symm))
  refine (congrArg norm e).trans_le ((norm_add_le _ _).trans ((add_le_add a1 a2).trans ?_))
  nlinarith [norm_nonneg (ξ - ξ'), norm_nonneg (p - p')]

/-! ## 2. The coefficients of the projection of a neck -/

section Lam

/-- The weights `δ₀/2, δ₀, δ₁, …`. -/
def preWt (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => δ 0 / 2
  | n + 1 => δ n

lemma preWt_pos {δ : ℕ → ℝ} (h : 0 < δ 0) : 0 < preWt δ 0 := half_pos h

lemma preWt_mono {δ : ℕ → ℝ} (h : 0 < δ 0) (hmono : StrictMono δ) : StrictMono (preWt δ) := strictMono_nat_of_lt_succ fun n => by
  cases n with
  | zero => exact half_lt_self h
  | succ n => exact hmono (Nat.lt_succ_self n)

variable {P ι κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι] [Fintype κ] [DecidableEq κ] (N : NeckData P ι κ)

/-- The coefficient `λ_j(p, ·)` as an operator. -/
def NeckData.lamOp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (j : κ) (p : P) : ScOperator (pairSc ℓ δ h0 hmono ι) (ScBanach.const ℝ) :=
  (smulSc (1 / 2) (((avX ℓ δ h0 hmono hℓ (N.a p)).comp ((SFT.projOp (fun _ => scHalfPosOff ℓ δ h0 hmono) j).comp (fstSc _ _))) +
    ((avY ℓ δ h0 hmono hℓ (N.a p)).comp ((SFT.projOp (fun _ => scHalfNegOff ℓ δ h0 hmono) j).comp (sndSc _ _))))).comp (N.yOp hℓ δ h0 hmono p)

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

theorem NeckData.isScFam_lamOp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j : κ) (n : ℕ) : IsScFam n P (pairSc ℓ δ h0 hmono ι) (ScBanach.const ℝ) N.D (N.lamOp hℓ δ h0 hmono j) :=
  IsScFam.comp N.isOpen_D (isScFam_smul (1 / 2) (((N.isScFam_a (by norm_num) (isScFam_avX (h0 := h0) (hmono := hmono) (hℓ := hℓ) n)).sandwich (ScOperator.id _) _).add
    ((N.isScFam_a (by norm_num) (isScFam_avY (h0 := h0) (hmono := hmono) (hℓ := hℓ) n)).sandwich (ScOperator.id _) _))) (N.isScFam_yOp hℓ n)

/-- `λ(p, ·)` on the level `m`. -/
lemma NeckData.lamOp_apply {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j : κ) (p : P) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) :
    (show ℝ from N.lamOp hℓ δ h0 hmono j p m x) = N.lam hℓ δ h0 hmono p m x j := by rw [N.lam_apply]; rfl

/-- The norm of `λ(p, ·)` tends to `0`. -/
theorem NeckData.tendsto_norm_lamOp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hδ : 0 < δ 0) (j : κ) {p₀ : P} (hp : p₀ ∈ N.D) (ha : N.a p₀ = 0) (m : ℕ) :
    Tendsto (fun p => ‖N.lamOp hℓ δ h0 hmono j p m‖) (𝓝 p₀) (𝓝 0) := by
  have h1 : Tendsto (fun p => ‖lamAv ℓ δ h0 hmono hℓ κ (N.a p) m j‖) (𝓝 p₀) (𝓝 0) := by
    have h2 : Tendsto N.a (𝓝 p₀) (𝓝 0) := ha ▸ (N.smooth_a.continuousOn.continuousAt (N.isOpen_D.mem_nhds hp)).tendsto
    exact (tendsto_norm_lamAv (h0 := h0) (hmono := hmono) (hℓ := hℓ) hδ m j).comp h2
  have hs : StrongAt (fun p => N.yOp hℓ δ h0 hmono p m) p₀ := StrongAt.of_continuousOn (N.isOpen_D.mem_nhds hp) ((N.isScFam_yOp (h0 := h0) (hmono := hmono) hℓ 0).famC m)
  obtain ⟨C, -, h3⟩ := hs.exists_bound
  have h4 := h1.mul_const C
  rw [zero_mul] at h4
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h3.mono fun p hp => ?_) h4
  refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ((lamAv ℓ δ h0 hmono hℓ κ (N.a p) m j).comp (N.yOp hℓ δ h0 hmono p m))) fun x => ?_) ?_
  · exact (congrArg (fun r : ℝ => ‖r‖) ((N.lamOp_apply hℓ j p m x).trans (N.lam_eq_lamAv p m x j))).trans_le (ContinuousLinearMap.le_opNorm ((lamAv ℓ δ h0 hmono hℓ κ (N.a p) m j).comp (N.yOp hℓ δ h0 hmono p m)) x)
  exact (ContinuousLinearMap.opNorm_comp_le (lamAv ℓ δ h0 hmono hℓ κ (N.a p) m j) (N.yOp hℓ δ h0 hmono p m)).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))

lemma avX_pre (hδ : 0 < δ 0) {a : ℂ} (ha : ‖a‖ < 1 / 2) (x : (scHalfPosOff 3 δ h0 hmono) 0) :
    (show ℝ from avX 3 δ h0 hmono (by norm_num) a 0 x) = avX 2 (preWt δ) (preWt_pos hδ).le (preWt_mono hδ hmono) le_rfl a 1 x := by
  rcases eq_or_ne a 0 with rfl | h1
  · exact (avX_zero 0 x).trans (avX_zero (ℓ := 2) (δ := preWt δ) (h0 := (preWt_pos hδ).le) (hmono := preWt_mono hδ hmono) (hℓ := le_rfl) 1 x).symm
  obtain ⟨u, rfl⟩ : ∃ v, qPo 3 δ h0 hmono 0 v = x := Submodule.mkQ_surjective _ x
  exact (avX_mk (hℓ := by norm_num) h1 ha 0 u).trans (avX_mk (ℓ := 2) (δ := preWt δ) (h0 := (preWt_pos hδ).le) (hmono := preWt_mono hδ hmono) (hℓ := le_rfl) h1 ha 1 u).symm

lemma avY_pre (hδ : 0 < δ 0) {a : ℂ} (ha : ‖a‖ < 1 / 2) (x : (scHalfNegOff 3 δ h0 hmono) 0) :
    (show ℝ from avY 3 δ h0 hmono (by norm_num) a 0 x) = avY 2 (preWt δ) (preWt_pos hδ).le (preWt_mono hδ hmono) le_rfl a 1 x := by
  rcases eq_or_ne a 0 with rfl | h1
  · exact (avY_zero 0 x).trans (avY_zero (ℓ := 2) (δ := preWt δ) (h0 := (preWt_pos hδ).le) (hmono := preWt_mono hδ hmono) (hℓ := le_rfl) 1 x).symm
  obtain ⟨u, rfl⟩ : ∃ v, qNo 3 δ h0 hmono 0 v = x := Submodule.mkQ_surjective _ x
  exact (avY_mk (hℓ := by norm_num) h1 ha 0 u).trans (avY_mk (ℓ := 2) (δ := preWt δ) (h0 := (preWt_pos hδ).le) (hmono := preWt_mono hδ hmono) (hℓ := le_rfl) h1 ha 1 u).symm

lemma NeckData.yOp_pre (hδ : 0 < δ 0) (p : P) (x : (pairSc 3 δ h0 hmono ι) 0) :
    N.yOp (ℓ := 3) (by norm_num) δ h0 hmono p 0 x = N.yOp (ℓ := 2) le_rfl (preWt δ) (preWt_pos hδ).le (preWt_mono hδ hmono) p 1 x := by
  obtain ⟨u, v, rfl⟩ := exists_pr 0 x
  exact (N.yOp_pr (δ := δ) (h0 := h0) (hmono := hmono) (ℓ := 3) (by norm_num) p 0 u v).trans (N.yOp_pr (δ := preWt δ) (h0 := (preWt_pos hδ).le) (hmono := preWt_mono hδ hmono) (ℓ := 2) le_rfl p 1 u v).symm

/-- `λ(p, ·)` on `H^{3,δ₀}` is the restriction of `λ(p, ·)` on `H^{2,δ₀/2}`. -/
theorem NeckData.lam_pre (hδ : 0 < δ 0) (j : κ) {p : P} (hp : p ∈ N.D) (x : (pairSc 3 δ h0 hmono ι) 0) :
    N.lam (ℓ := 3) (by norm_num) δ h0 hmono p 0 x j = N.lam (ℓ := 2) le_rfl (preWt δ) (preWt_pos hδ).le (preWt_mono hδ hmono) p 1 x j := by
  have h1 : ‖N.a p‖ < 1 / 2 := (N.small p hp).trans (by norm_num)
  have h2 := N.yOp_pre (h0 := h0) (hmono := hmono) hδ p x
  refine (N.lam_apply (by norm_num) δ h0 hmono p 0 x j).trans (Eq.trans ?_ (N.lam_apply le_rfl (preWt δ) (preWt_pos hδ).le (preWt_mono hδ hmono) p 1 x j).symm)
  refine congrArg (1 / 2 * ·) (congrArg₂ (· + ·) ((avX_pre hδ h1 _).trans ?_) ((avY_pre hδ h1 _).trans ?_))
  · exact congrArg (fun y : (pairSc 2 (preWt δ) (preWt_pos hδ).le (preWt_mono hδ hmono) κ) 1 => (show ℝ from avX 2 (preWt δ) (preWt_pos hδ).le (preWt_mono hδ hmono) le_rfl (N.a p) 1 (y.1 j))) h2
  · exact congrArg (fun y : (pairSc 2 (preWt δ) (preWt_pos hδ).le (preWt_mono hδ hmono) κ) 1 => (show ℝ from avY 2 (preWt δ) (preWt_pos hδ).le (preWt_mono hδ hmono) le_rfl (N.a p) 1 (y.2 j))) h2

/-- `λ_j` on the space of one level more. -/
theorem NeckData.strict_lamOp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hδ : 0 < δ 0) (j : κ) {p₀ : P} (hp : p₀ ∈ N.D) (ha : N.a p₀ = 0) (x₀ : (pairSc ℓ δ h0 hmono ι) 1) :
    ∃ L : P →L[ℝ] ℝ, HasStrictFDerivAt (fun q : P × (pairSc ℓ δ h0 hmono ι) 1 => N.lam hℓ δ h0 hmono q.1 1 q.2 j) (L.comp (ContinuousLinearMap.fst ℝ P ((pairSc ℓ δ h0 hmono ι) 1))) (p₀, x₀) := by
  obtain ⟨L, h2⟩ := hasStrictFDerivAt_fam N.isOpen_D (N.isScFam_lamOp (h0 := h0) (hmono := hmono) hℓ j 1) hp (N.tendsto_norm_lamOp hℓ hδ j hp ha 0) x₀
  refine ⟨L, h2.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)⟩
  have h3 := (N.lamOp hℓ δ h0 hmono j q.1).incl_comm 0 q.2
  exact h3.symm.trans (N.lamOp_apply hℓ j q.1 1 q.2)

/-- The identity `H^{3,δ₀} = H^{2+1,δ₀}`. -/
def preL (hδ : 0 < δ 0) : (pairSc 3 δ h0 hmono ι) 0 →L[ℝ] (pairSc 2 (preWt δ) (preWt_pos hδ).le (preWt_mono hδ hmono) ι) 1 := ContinuousLinearMap.id ℝ ((pairSc 3 δ h0 hmono ι) 0)

/-- **The coefficients `λ(p, h)` are strictly differentiable in `(p, h)`** at a parameter with `a(p₀) = 0`; the derivative does not depend on `h`. -/
theorem NeckData.strict_lam (hδ : 0 < δ 0) {p₀ : P} (hp : p₀ ∈ N.D) (ha : N.a p₀ = 0) (x₀ : (pairSc 3 δ h0 hmono ι) 0) (j : κ) :
    ∃ L : P →L[ℝ] ℝ, HasStrictFDerivAt (fun q : P × (pairSc 3 δ h0 hmono ι) 0 => N.lam (ℓ := 3) (by norm_num) δ h0 hmono q.1 0 q.2 j) (L.comp (ContinuousLinearMap.fst ℝ P ((pairSc 3 δ h0 hmono ι) 0))) (p₀, x₀) := by
  obtain ⟨L, h2⟩ := N.strict_lamOp (h0 := (preWt_pos hδ).le) (hmono := preWt_mono hδ hmono) le_rfl (preWt_pos hδ) j hp ha (preL (h0 := h0) (ι := ι) hδ x₀)
  have h3 := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (p₀, x₀))).prodMk (((preL (h0 := h0) (hmono := hmono) (ι := ι) hδ).hasStrictFDerivAt (x := x₀)).comp (p₀, x₀) hasStrictFDerivAt_snd)
  have h4 := HasStrictFDerivAt.comp (p₀, x₀) h2 h3
  refine ⟨L, (h4.congr_of_eventuallyEq ?_).congr_fderiv ?_⟩
  · exact ((continuousAt_fst (p := (p₀, x₀))).eventually (N.isOpen_D.mem_nhds hp)).mono fun q hq => (N.lam_pre hδ j hq q.2).symm
  · ext q <;> rfl

end Lam

end SFT.Filler
