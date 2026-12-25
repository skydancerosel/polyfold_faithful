import SFT.Fredholm.PatchedOperators
import SFT.Fredholm.ConstantSummand
import GWMemoir.SobolevAlgebraH

/-!
# Coefficients which converge with all derivatives give operators which converge in the norm

Preparation for the filled section near a building (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 3.1.11).  The parameters of
the domains, the nodal values, the asymptotic constants `c^x`, `c^y` and the phase `m` occur in the linearized operators only in the coefficients.

* `CoefTendsto A q₀`: `A(q) → A(q₀)` in every `C^k(ℝ × S¹)`.
* **`coefTendsto_of_contDiff`**: this holds if `A` is smooth in `(q, s, t)`, periodic in `t`, and if on the ends `|s| ≥ L` the derivatives of `A(q)` are near the ones of `A(q₀)`; there is no condition on the part `|s| ≤ L`, by compactness.
* **`tendsto_norm_mulMat`**, **`tendsto_norm_pOp`**: the multiplications and the operators `N^t ∂_t + N⁰` converge in the operator norm, on every level.
* **`tendsto_norm_patched`**: the same for the operators `∑_a E_a T_a(q) R_a` which are patched with fixed operators `E_a`, `R_a`.
* **`Contracts.change_coefficients`**: so the estimate `Contracts` holds with the linear family at the coefficients `A(q₀)` if it holds with the family at the coefficients `A(q)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck

noncomputable section

namespace SFT.Fredholm

variable {Q : Type*} [TopologicalSpace Q] {q₀ : Q}

/-- **`A(q) → A(q₀)` with all derivatives**, uniformly on `ℝ × S¹`. -/
def CoefTendsto (A : Q → ℝ × ℝ → ℝ) (q₀ : Q) : Prop := ∀ k : ℕ, ∀ ε > 0, ∀ᶠ q in 𝓝 q₀, CkLe k ε fun x => A q x - A q₀ x

/-! ## 1. A criterion -/

section Criterion

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {q₀ : Q}

lemma contDiff_iter_joint (v : ℝ × ℝ) (n : ℕ) : ∀ {B : Q → ℝ × ℝ → ℝ}, (ContDiff ℝ ∞ fun x : Q × (ℝ × ℝ) => B x.1 x.2) →
    ContDiff ℝ ∞ fun x : Q × (ℝ × ℝ) => (fun φ : ℝ × ℝ → ℝ => fun y => fderiv ℝ φ y v)^[n] (B x.1) x.2 := by
  induction n with
  | zero => exact fun hB => hB
  | succ n ih =>
    intro B hB
    refine ih (B := fun q y => fderiv ℝ (B q) y v) ?_
    have e : (fun x : Q × (ℝ × ℝ) => fderiv ℝ (B x.1) x.2 v) = fun x => fderiv ℝ (fun x : Q × (ℝ × ℝ) => B x.1 x.2) x (0, v) := funext fun x => by
      have h1 : HasFDerivAt (B x.1) ((fderiv ℝ (fun x : Q × (ℝ × ℝ) => B x.1 x.2) x).comp (ContinuousLinearMap.inr ℝ Q (ℝ × ℝ))) x.2 :=
        ((hB.differentiable (by simp) (x.1, x.2)).hasFDerivAt).comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)
      rw [h1.fderiv]; rfl
    rw [e]
    exact (hB.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The derivatives `D^α A(q)` are smooth in `(q, s, t)`. -/
lemma contDiff_pD_joint {A : Q → ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ fun x : Q × (ℝ × ℝ) => A x.1 x.2) (a b : ℕ) : ContDiff ℝ ∞ fun x : Q × (ℝ × ℝ) => pD a b (A x.1) x.2 :=
  contDiff_iter_joint (1, 0) a (B := fun q => (fun φ : ℝ × ℝ → ℝ => fun y => fderiv ℝ φ y (0, 1))^[b] (A q)) (contDiff_iter_joint (0, 1) b hA)

lemma iter_periodic (v : ℝ × ℝ) (n : ℕ) : ∀ {f : ℝ × ℝ → ℝ}, (∀ x, f (x + (0, 1)) = f x) → ∀ x, (fun φ : ℝ × ℝ → ℝ => fun y => fderiv ℝ φ y v)^[n] f (x + (0, 1)) = (fun φ : ℝ × ℝ → ℝ => fun y => fderiv ℝ φ y v)^[n] f x := by
  induction n with
  | zero => exact fun hf => hf
  | succ n ih =>
    intro f hf
    refine ih (f := fun y => fderiv ℝ f y v) fun x => ?_
    have h1 : (fun y => f (y + (0, 1))) = f := funext hf
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) ((0, 1) : ℝ × ℝ)
    rw [h1] at h2
    change fderiv ℝ f (x + (0, 1)) v = fderiv ℝ f x v
    rw [h2]

lemma pD_periodic {f : ℝ × ℝ → ℝ} (hf : ∀ s t, f (s, t + 1) = f (s, t)) (a b : ℕ) (s t : ℝ) : pD a b f (s, t + 1) = pD a b f (s, t) := by
  have h := iter_periodic (1, 0) a (iter_periodic (0, 1) b (f := f) fun x => by have := hf x.1 x.2; simpa [Prod.add_def] using this) (s, t)
  rw [Prod.mk_add_mk, add_zero] at h
  exact h

/-- **A criterion**: `A` is smooth in `(q, s, t)` and periodic in `t`, and on the ends the derivatives of `A(q)` are near the ones of `A(q₀)`, for `q` near `q₀` and `|s|` large. -/
theorem coefTendsto_of_contDiff {A : Q → ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ fun x : Q × (ℝ × ℝ) => A x.1 x.2) (hper : ∀ q s t, A q (s, t + 1) = A q (s, t))
    (hend : ∀ a b, ∀ ε > 0, ∃ L : ℝ, ∀ᶠ q in 𝓝 q₀, ∀ x : ℝ × ℝ, L ≤ |x.1| → |pD a b (A q) x - pD a b (A q₀) x| ≤ ε) : CoefTendsto A q₀ := by
  intro k ε hε
  have h1 : ∀ a b, ∀ᶠ q in 𝓝 q₀, ∀ x, |pD a b (fun x => A q x - A q₀ x) x| ≤ ε := fun a b => by
    obtain ⟨L, hL⟩ := hend a b ε hε
    have hc := (contDiff_pD_joint hA a b).continuous
    have h2 : ∀ᶠ q in 𝓝 q₀, ∀ x ∈ Icc (-L) L ×ˢ Icc (0 : ℝ) 1, |pD a b (A q) x - pD a b (A q₀) x| < ε := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun x _ => ?_
      have h3 : Continuous fun z : Q × (ℝ × ℝ) => |pD a b (A z.1) z.2 - pD a b (A q₀) z.2| := (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).abs
      exact h3.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
    filter_upwards [hL, h2] with q a1 a2 x
    have hs : ∀ q, ContDiff ℝ ∞ (A q) := fun q => hA.comp (contDiff_const.prodMk contDiff_id)
    rw [pD_sub (hs q) (hs q₀)]
    rcases le_or_gt L |x.1| with h | h
    · exact a1 x h
    · have hp : Function.Periodic (fun t => |pD a b (A q) (x.1, t) - pD a b (A q₀) (x.1, t)|) 1 := fun t => by simp only [pD_periodic (hper _)]
      obtain ⟨t, ht, h4⟩ := hp.exists_mem_Ico₀ one_pos x.2
      exact h4.le.trans (a2 (x.1, t) ⟨abs_le.1 h.le, ht.1, ht.2.le⟩).le
  have h2 : ∀ᶠ q in 𝓝 q₀, ∀ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), ∀ x, |pD p.1 p.2 (fun x => A q x - A q₀ x) x| ≤ ε :=
    (Filter.eventually_all_finset _).2 fun p _ => h1 p.1 p.2
  filter_upwards [h2] with q h3 a b hab x
  exact h3 (a, b) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩) x

/-- **Example**: `A(q) = f(q) B(s, t)`, for a continuous function `f`. -/
theorem coefTendsto_example {Q : Type*} [TopologicalSpace Q] {q₀ : Q} {f : Q → ℝ} (hf : ContinuousAt f q₀) {B : ℝ × ℝ → ℝ} (hB : IsCoef B) : CoefTendsto (fun q x => f q * B x) q₀ := fun k ε hε => by
  obtain ⟨M, hM⟩ := hB.exists_ckLe k
  have hM' := hM.nonneg
  have h1 : Tendsto (fun q => |f q - f q₀| * M) (𝓝 q₀) (𝓝 0) := by
    have h2 : Tendsto (fun q => f q - f q₀) (𝓝 q₀) (𝓝 0) := by simpa using hf.tendsto.sub_const (f q₀)
    simpa using h2.abs.mul_const M
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with q hq a b hab x
  have e : (fun x => f q * B x - f q₀ * B x) = fun x => (f q - f q₀) * B x := by funext x; ring
  have key : ∀ (c : ℝ) (v : ℝ × ℝ) (n : ℕ) (g : ℝ × ℝ → ℝ), (fun φ : ℝ × ℝ → ℝ => fun y => fderiv ℝ φ y v)^[n] (fun x => c * g x) = fun x => c * (fun φ : ℝ × ℝ → ℝ => fun y => fderiv ℝ φ y v)^[n] g x := fun c v n => by
    induction n with
    | zero => exact fun g => rfl
    | succ n ih =>
      intro g
      have h3 : (fun y => fderiv ℝ (fun x => c * g x) y v) = fun y => c * fderiv ℝ g y v := funext fun y => by
        change fderiv ℝ (c • g) y v = _
        rw [fderiv_const_smul_field]; rfl
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      rw [h3, ih]
  have e2 : pD a b (fun x => (f q - f q₀) * B x) x = (f q - f q₀) * pD a b B x :=
    congrFun ((congrArg (fun g => (fun φ : ℝ × ℝ → ℝ => fun y => fderiv ℝ φ y (1, 0))^[a] g) (key _ (0, 1) b B)).trans (key _ (1, 0) a _)) x
  rw [e, e2, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hM a b hab x) (abs_nonneg _)).trans hq.le

end Criterion

/-! ## 2. Convergence of the operators -/

variable {δ : ℝ} {hδ : 0 ≤ δ} {n k : ℕ}

lemma isCoef_sub {A B : ℝ × ℝ → ℝ} (hA : IsCoef A) (hB : IsCoef B) : IsCoef fun x => A x - B x where
  smPer := ⟨hA.smPer.1.sub hB.smPer.1, fun s t => by simp only [hA.smPer.2, hB.smPer.2]⟩
  bdd a b := by
    obtain ⟨C, hC⟩ := hA.bdd a b
    obtain ⟨C', hC'⟩ := hB.bdd a b
    refine ⟨C + C', fun x => ?_⟩
    rw [pD_sub hA.smPer.1 hB.smPer.1]
    exact (abs_sub _ _).trans (add_le_add (hC x) (hC' x))

lemma mulF_sub {A B : ℝ × ℝ → ℝ} (hA : IsCoef A) (hB : IsCoef B) (u : H k hδ) : mulF k hδ (fun x => A x - B x) (isCoef_sub hA hB) u = mulF k hδ A hA u - mulF k hδ B hB u := by
  refine valCLM_injective (Lp.ext ?_)
  filter_upwards [val_mulF (isCoef_sub hA hB) u, val_mulF hA u, val_mulF hB u, val_sub_ae (mulF k hδ A hA u) (mulF k hδ B hB u)] with x e1 e2 e3 e4
  refine e1.trans (Eq.trans ?_ e4.symm)
  rw [show H.val (mulF k hδ A hA u) x = _ from e2, show H.val (mulF k hδ B hB u) x = _ from e3, sub_mul]

/-- **The multiplications converge in the norm**, on every level. -/
theorem tendsto_norm_mulMat {B : Q → Fin n → Fin n → ℝ × ℝ → ℝ} (hB : ∀ q, IsCoefMat (B q)) (h : ∀ i l, CoefTendsto (fun q => B q i l) q₀) (k : ℕ) :
    Tendsto (fun q => ‖mulMat k hδ (B q) (hB q) - mulMat k hδ (B q₀) (hB q₀)‖) (𝓝 q₀) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < ε / (n * 4 ^ k + 1) := by positivity
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun l => h i l k _ hc] with q h1
  have e : mulMat k hδ (B q) (hB q) - mulMat k hδ (B q₀) (hB q₀) = mulMat k hδ (fun i l x => B q i l x - B q₀ i l x) fun i l => isCoef_sub (hB q i l) (hB q₀ i l) := by
    refine ContinuousLinearMap.ext fun u => funext fun i => ?_
    change mulMat k hδ (B q) (hB q) u i - mulMat k hδ (B q₀) (hB q₀) u i = _
    rw [mulMat_apply, mulMat_apply, mulMat_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => (mulF_sub _ _ _).symm
  rw [Real.dist_eq, sub_zero, abs_norm, e]
  refine (norm_mulMat_le (hδ := hδ) _ hc.le h1).trans_lt ?_
  rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- **The operators `N^t ∂_t + N⁰` converge in the norm**, on every level. -/
theorem tendsto_norm_pOp {Nt N0 : Q → Fin n → Fin n → ℝ × ℝ → ℝ} (ht : ∀ q, IsCoefMat (Nt q)) (h0 : ∀ q, IsCoefMat (N0 q)) (h1 : ∀ i l, CoefTendsto (fun q => Nt q i l) q₀) (h2 : ∀ i l, CoefTendsto (fun q => N0 q i l) q₀) (k : ℕ) :
    Tendsto (fun q => ‖pOp hδ k (Nt q) (N0 q) (ht q) (h0 q) - pOp hδ k (Nt q₀) (N0 q₀) (ht q₀) (h0 q₀)‖) (𝓝 q₀) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < ε / (2 * n * 4 ^ k + 1) := by positivity
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun l => h1 i l k _ hc, eventually_all.2 fun i => eventually_all.2 fun l => h2 i l k _ hc] with q a1 a2
  have e : pOp hδ k (Nt q) (N0 q) (ht q) (h0 q) - pOp hδ k (Nt q₀) (N0 q₀) (ht q₀) (h0 q₀) = pOp hδ k (fun i l x => Nt q i l x - Nt q₀ i l x) (fun i l x => N0 q i l x - N0 q₀ i l x)
      (fun i l => isCoef_sub (ht q i l) (ht q₀ i l)) fun i l => isCoef_sub (h0 q i l) (h0 q₀ i l) := by
    refine ContinuousLinearMap.ext fun u => funext fun i => ?_
    change pOp hδ k (Nt q) (N0 q) (ht q) (h0 q) u i - pOp hδ k (Nt q₀) (N0 q₀) (ht q₀) (h0 q₀) u i = _
    rw [pOp_apply, pOp_apply, pOp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mulF_sub (ht q i l) (ht q₀ i l), mulF_sub (h0 q i l) (h0 q₀ i l)]
    abel
  rw [Real.dist_eq, sub_zero, abs_norm, e]
  refine (norm_pOp_le (hδ := hδ) hc.le a1 a2).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- **Patched operators**: `∑_a E_a T_a(q) R_a` converges in the norm if all `T_a(q)` do. -/
theorem tendsto_norm_patched {𝒜 : Type*} (s : Finset 𝒜) {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {X Y : 𝒜 → Type*} [∀ a, NormedAddCommGroup (X a)] [∀ a, NormedSpace ℝ (X a)]
    [∀ a, NormedAddCommGroup (Y a)] [∀ a, NormedSpace ℝ (Y a)] (R : ∀ a, V →L[ℝ] X a) (E : ∀ a, Y a →L[ℝ] W) {T : ∀ a, Q → X a →L[ℝ] Y a} (h : ∀ a ∈ s, Tendsto (fun q => ‖T a q - T a q₀‖) (𝓝 q₀) (𝓝 0)) :
    Tendsto (fun q => ‖(∑ a ∈ s, (E a).comp ((T a q).comp (R a))) - ∑ a ∈ s, (E a).comp ((T a q₀).comp (R a))‖) (𝓝 q₀) (𝓝 0) := by
  have h1 : Tendsto (fun q => ∑ a ∈ s, ‖E a‖ * (‖T a q - T a q₀‖ * ‖R a‖)) (𝓝 q₀) (𝓝 0) := by
    have h2 := tendsto_finsetSum s fun a ha => ((h a ha).mul_const ‖R a‖).const_mul ‖E a‖
    simpa using h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) h1
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have e : (E a).comp ((T a q).comp (R a)) - (E a).comp ((T a q₀).comp (R a)) = (E a).comp ((T a q - T a q₀).comp (R a)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp
  rw [e]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

/-- **The coefficients may be taken at `q₀`**: if the maps have the estimate with `S_q + T(q)`, and `T(q) → T(q₀)` in the norm, then they have it with `S_q + T(q₀)`. -/
theorem Contracts.change_coefficients {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Q → V → W} {S T : Q → V →L[ℝ] W} (h : Contracts f (fun q => S q + T q) q₀)
    (hT : Tendsto (fun q => ‖T q - T q₀‖) (𝓝 q₀) (𝓝 0)) : Contracts f (fun q => S q + T q₀) q₀ :=
  h.perturb (hT.congr fun q => by rw [add_sub_add_left_eq_sub, norm_sub_rev])

end SFT.Fredholm
