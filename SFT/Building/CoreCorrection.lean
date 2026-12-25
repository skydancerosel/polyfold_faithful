import SFT.Building.CoreEstimate
import SFT.Building.NeckVariables

/-!
# The estimate on the core after a small correction of the argument

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The filled section on a neck contains the projection onto the image of the gluing at fixed parameters.  On the part of the half cylinders which belongs to the core this projection subtracts from `x` the average of `x` over the middle loop, times the constants.
The coefficients are `a_b(q_b(c, x))`, where `a_b` is the mean value over the middle loop and `q_b(c, x)` is the reading of the section, multiplied with loops which depend on the phase, hence on `c`.  The norm of `a_b` tends to `0` for `b → b₀`, but `a_b` is not continuously
differentiable in `b` on a fixed level.  So the correction is not a part of the smooth coefficients, but it can be put into the small term of `Contracts`.

* `contracts_smul_small`: `x ↦ a_b(q_b(x)) X_b(x)` with `‖a_b‖ → 0` has the estimate with the family `0`; `LipNear`, `lipNear_of_strict`: the condition on `q` and `X`.
* `CoreLocalAt.comp`: substitution `(c', x') = r_b(c, x)` in the estimate near a point.
* **`CoreLocalAt.correct`**: the values of `f_b(c, x)` near `y` are those of `f̃_b(c, x - ∑_j a_{b,j}(q_{b,j}(c, x)) X_{b,j}(c, x))`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped ContDiff
open SFT.Fredholm

noncomputable section

namespace SFT.Fredholm

variable {G C E V : Type*} [TopologicalSpace G] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {b₀ : G}

/-- The maps `X_b` are bounded and Lipschitz near `0`, with one constant for all `b` near `b₀`. -/
def LipNear (X : G → C → V) (b₀ : G) : Prop :=
  ∃ M > 0, ∃ r > 0, ∀ᶠ b in 𝓝 b₀, ∀ c c' : C, ‖c‖ < r → ‖c'‖ < r → ‖X b c‖ ≤ M ∧ ‖X b c - X b c'‖ ≤ M * ‖c - c'‖

/-- This holds for a map of `(θ(b), c)` which is strictly differentiable at the centre. -/
theorem lipNear_of_strict {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {θ : G → Λ} (hθ : ContinuousAt θ b₀) {X : Λ × C → V} {T : Λ × C →L[ℝ] V} (hX : HasStrictFDerivAt X T (θ b₀, 0)) : LipNear (fun b c => X (θ b, c)) b₀ := by
  obtain ⟨r₁, hr₁, h1⟩ := contracts_of_strict hX 1 one_pos
  have h2 : ∀ᶠ q : Λ × C in 𝓝 (θ b₀, 0), ‖X q‖ < ‖X (θ b₀, 0)‖ + 1 := hX.continuousAt.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r₂, hr₂, h3⟩ := Metric.eventually_nhds_iff.1 h2
  let S := T.comp (ContinuousLinearMap.inr ℝ Λ C)
  refine ⟨‖X (θ b₀, 0)‖ + 1 + ‖S‖, by positivity, min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  filter_upwards [hθ.eventually h1, hθ.eventually (ball_mem_nhds _ hr₂)] with b a1 a2 c c' hc hc'
  constructor
  · have h4 : dist ((θ b, c) : Λ × C) (θ b₀, 0) < r₂ := by rw [Prod.dist_eq]; exact max_lt a2 (by rw [dist_zero_right]; exact hc.trans_le (min_le_right _ _))
    linarith [h3 h4, norm_nonneg S]
  · have h5 := a1 c c' (hc.trans_le (min_le_left _ _)) (hc'.trans_le (min_le_left _ _))
    have h6 : ‖S (c - c')‖ ≤ ‖S‖ * ‖c - c'‖ := S.le_opNorm _
    have h7 := norm_le_norm_add_norm_sub' (X (θ b, c) - X (θ b, c')) (S (c - c'))
    have h8 : 0 ≤ ‖X (θ b₀, 0)‖ * ‖c - c'‖ := by positivity
    calc _ ≤ _ := h7
      _ ≤ ‖S‖ * ‖c - c'‖ + 1 * ‖c - c'‖ := add_le_add h6 h5
      _ ≤ _ := by linarith

/-- **A small functional times a vector**: `x ↦ a_b(q_b(x)) X_b(x)` has the estimate with the family `0`, if `‖a_b‖ → 0` and `q`, `X` satisfy `LipNear`. No continuity of `a` in `b` is needed. -/
theorem contracts_smul_small {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {a : G → Z →L[ℝ] ℝ} (ha : Tendsto (fun b => ‖a b‖) (𝓝 b₀) (𝓝 0)) {q : G → C → Z} (hq : LipNear q b₀) {X : G → C → V} (hX : LipNear X b₀) :
    Contracts (fun b x => a b (q b x) • X b x) (fun _ => 0) b₀ := fun ε hε => by
  obtain ⟨M, hM, r, hr, h⟩ := hX
  obtain ⟨M', hM', r', hr', h'⟩ := hq
  have hδ : 0 < ε / (2 * M' * M) := by positivity
  refine ⟨min r r', lt_min hr hr', ?_⟩
  filter_upwards [h, h', ha.eventually (gt_mem_nhds hδ)] with b h1 h2 h3 x x' hx hx'
  obtain ⟨c1, c2⟩ := h1 x x' (hx.trans_le (min_le_left _ _)) (hx'.trans_le (min_le_left _ _))
  obtain ⟨-, c3⟩ := h2 x x' (hx.trans_le (min_le_right _ _)) (hx'.trans_le (min_le_right _ _))
  obtain ⟨c4, -⟩ := h2 x' x (hx'.trans_le (min_le_right _ _)) (hx.trans_le (min_le_right _ _))
  have d1 : ‖a b (q b x) - a b (q b x')‖ ≤ ε / (2 * M' * M) * (M' * ‖x - x'‖) := by
    rw [← map_sub]; exact ((a b).le_opNorm _).trans (mul_le_mul h3.le c3 (norm_nonneg _) hδ.le)
  have d2 : ‖a b (q b x')‖ ≤ ε / (2 * M' * M) * M' := ((a b).le_opNorm _).trans (mul_le_mul h3.le c4 (norm_nonneg _) hδ.le)
  have e1 : a b (q b x) • X b x - a b (q b x') • X b x' - (0 : C →L[ℝ] V) (x - x') = (a b (q b x) - a b (q b x')) • X b x + a b (q b x') • (X b x - X b x') := by
    rw [_root_.zero_apply]; module
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have f1 : ‖a b (q b x) - a b (q b x')‖ * ‖X b x‖ ≤ ε / (2 * M' * M) * (M' * ‖x - x'‖) * M := mul_le_mul d1 c1 (norm_nonneg _) (by positivity)
  have f2 : ‖a b (q b x')‖ * ‖X b x - X b x'‖ ≤ ε / (2 * M' * M) * M' * (M * ‖x - x'‖) := mul_le_mul d2 c2 (norm_nonneg _) (by positivity)
  have e2 : ε / (2 * M' * M) * (M' * ‖x - x'‖) * M + ε / (2 * M' * M) * M' * (M * ‖x - x'‖) = ε * ‖x - x'‖ := by field_simp; ring
  linarith

/-- The value at `0` tends to `0`. -/
theorem tendsto_smul_small {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {a : G → Z →L[ℝ] ℝ} (ha : Tendsto (fun b => ‖a b‖) (𝓝 b₀) (𝓝 0)) {q : G → C → Z} (hq : LipNear q b₀) {X : G → C → V} (hX : LipNear X b₀) :
    Tendsto (fun b => a b (q b 0) • X b 0) (𝓝 b₀) (𝓝 0) := by
  obtain ⟨M, hM, r, hr, h⟩ := hX
  obtain ⟨M', hM', r', hr', h'⟩ := hq
  have h2 : Tendsto (fun b => ‖a b‖ * M' * M) (𝓝 b₀) (𝓝 0) := by simpa using (ha.mul_const M').mul_const M
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [h, h'] with b h1 h2
  rw [norm_smul]
  exact mul_le_mul (((a b).le_opNorm _).trans (mul_le_mul_of_nonneg_left (h2 0 0 (by simpa using hr') (by simpa using hr')).1 (norm_nonneg _))) (h1 0 0 (by simpa using hr) (by simpa using hr)).1 (norm_nonneg _) (by positivity)

/-- The values are small for small arguments. -/
theorem Contracts.eventually_small {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FirstCountableTopology G] [CompleteSpace V] {r : G → V → V'} {R : G → V →L[ℝ] V'} (hr : Contracts r R b₀) (hR : StrongAt R b₀)
    (h0 : Tendsto (fun b => r b 0) (𝓝 b₀) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ b in 𝓝 b₀, ∀ x, ‖x‖ < δ → ‖r b x‖ < ε := by
  obtain ⟨B, hB, b1⟩ := hR.exists_bound
  obtain ⟨δ, hδ, c⟩ := hr 1 one_pos
  refine ⟨min δ (ε / (2 * (B + 1))), by positivity, ?_⟩
  filter_upwards [b1, c, h0.eventually (ball_mem_nhds 0 (half_pos hε))] with b b1 c d x hx
  have h1 := c x 0 (hx.trans_le (min_le_left _ _)) (by rwa [norm_zero])
  rw [sub_zero] at h1
  have h2 : ‖R b x‖ ≤ B * ‖x‖ := ((R b).le_opNorm x).trans (mul_le_mul_of_nonneg_right b1 (norm_nonneg _))
  have h3 := hx.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h3
  have h4 : r b x = (r b x - r b 0 - R b x) + R b x + r b 0 := by abel
  have h5 := norm_add₃_le (a := r b x - r b 0 - R b x) (b := R b x) (c := r b 0)
  rw [← h4] at h5
  have h6 : ‖r b 0‖ < ε / 2 := mem_ball_zero_iff.1 d
  linarith

end SFT.Fredholm

namespace SFT

open EndSystem GWMemoir GWMemoir.General

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} {G : Type*} [TopologicalSpace G] [FirstCountableTopology G] {b₀ : G} {y : X.S}
  {C E : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Substitution**: near `y` the values of `f_b(c, x)` are those of `f̃_b(r_b(c, x))`, where `r_b` has the estimate with the family `P_b c + (0, J x)`, `P` strongly continuous, and `r_b(0) → 0`. -/
theorem CoreLocalAt.comp {C' E' : Type*} [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {f' : G → C' × E' → (B.sp ℓ hℓ) m} (h : CoreLocalAt B hℓ m b₀ f' y)
    {r : G → C × E → C' × E'} {P : G → C →L[ℝ] C' × E'} {J : E →L[ℝ] E'} (hr : Contracts r (fun b => (P b).coprod ((ContinuousLinearMap.inr ℝ C' E').comp J)) b₀) (hP : StrongAt P b₀) (h0 : Tendsto (fun b => r b 0) (𝓝 b₀) (𝓝 0))
    {f : G → C × E → (B.sp ℓ hℓ) m} {U : Set X.S} (hU : IsOpen U) (hy : y ∈ U) (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × E, ‖x‖ < ε → ∀ z ∈ U, B.ev hℓ m z (f b x) = B.ev hℓ m z (f' b (r b x))) : CoreLocalAt B hℓ m b₀ f y := by
  obtain ⟨U', hU', hy', N, K, A, hK, hN, ε', hε', he'⟩ := h
  obtain ⟨ε, hε, he⟩ := e
  have hKA : StrongAt (fun b => (K b).coprod A) b₀ := fun z =>
    (((hK.comp (StrongAt.const (ContinuousLinearMap.fst ℝ C' E'))).add ((StrongAt.const A).comp (StrongAt.const (ContinuousLinearMap.snd ℝ C' E')))) z).congr (Eventually.of_forall fun _ => rfl)
  have hR : StrongAt (fun b => (P b).coprod ((ContinuousLinearMap.inr ℝ C' E').comp J)) b₀ := fun z =>
    (((hP.comp (StrongAt.const (ContinuousLinearMap.fst ℝ C E))).add ((StrongAt.const ((ContinuousLinearMap.inr ℝ C' E').comp J)).comp (StrongAt.const (ContinuousLinearMap.snd ℝ C E)))) z).congr (Eventually.of_forall fun _ => rfl)
  obtain ⟨δ, hδ, hs⟩ := hr.eventually_small hR h0 hε'
  refine ⟨U ∩ U', hU.inter hU', ⟨hy, hy'⟩, fun b x => N b (r b x), fun b => ((K b).coprod A).comp (P b), A.comp J, hKA.comp hP, ?_, min ε δ, lt_min hε hδ, ?_⟩
  · have h1 := hN.comp_contracts hKA hr hR h0
    have e1 : (fun b => ((K b).coprod A).comp ((P b).coprod ((ContinuousLinearMap.inr ℝ C' E').comp J))) = fun b => (((K b).coprod A).comp (P b)).coprod (A.comp J) := funext fun b => ContinuousLinearMap.ext fun x => by
      simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, map_add, ContinuousLinearMap.inr_apply, map_zero, zero_add]
    rw [e1] at h1
    exact h1
  · filter_upwards [he, he', hs] with b h1 h2 h3 x hx z hz
    rw [h1 x (hx.trans_le (min_le_left _ _)) z hz.1, h2 _ (h3 x (hx.trans_le (min_le_right _ _))) z hz.2]

/-- **The estimate near `y` after a small correction**: near `y` the values of `f_b(c, x)` are those of `f̃_b(c, x - ∑_j a_{b,j}(q_{b,j}(c, x)) Y_{b,j}(c, x))`, where `‖a_{b,j}‖ → 0` for `b → b₀`, and `q_{b,j}`, `Y_{b,j}` are bounded and Lipschitz near `0`, uniformly in `b`.
Continuity or differentiability of `a` in `b` is not needed. -/
theorem CoreLocalAt.correct {f' : G → C × E → (B.sp ℓ hℓ) m} (h : CoreLocalAt B hℓ m b₀ f' y) {J : Type*} [Fintype J] {Z : J → Type*} [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)] {a : ∀ j, G → Z j →L[ℝ] ℝ} (ha : ∀ j, Tendsto (fun b => ‖a j b‖) (𝓝 b₀) (𝓝 0))
    {q : ∀ j, G → C × E → Z j} (hq : ∀ j, LipNear (q j) b₀) {Y : J → G → C × E → E} (hY : ∀ j, LipNear (Y j) b₀) {f : G → C × E → (B.sp ℓ hℓ) m} {U : Set X.S} (hU : IsOpen U) (hy : y ∈ U)
    (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × E, ‖x‖ < ε → ∀ z ∈ U, B.ev hℓ m z (f b x) = B.ev hℓ m z (f' b (x.1, x.2 - ∑ j, a j b (q j b x) • Y j b x))) : CoreLocalAt B hℓ m b₀ f y := by
  let R : C × E →L[ℝ] C × E := (ContinuousLinearMap.inl ℝ C E).coprod ((ContinuousLinearMap.inr ℝ C E).comp (ContinuousLinearMap.id ℝ E))
  have hRx : ∀ x, R x = x := fun x => Prod.ext (add_zero _) (zero_add _)
  have s1 : Contracts (fun b (x : C × E) => ∑ j, a j b (q j b x) • Y j b x) (fun _ => ∑ _j : J, (0 : C × E →L[ℝ] E)) b₀ := Contracts.sum Finset.univ fun j _ => contracts_smul_small (ha j) (hq j) (hY j)
  have s2 := s1.comp (-ContinuousLinearMap.inr ℝ C E) (ContinuousLinearMap.id ℝ _)
  have s3 := (contracts_const_iff.2 R.hasStrictFDerivAt : Contracts (fun _ : G => ⇑R) (fun _ => R) b₀).add s2
  have e1 : ∀ b x, ((x.1, x.2 - ∑ j, a j b (q j b x) • Y j b x) : C × E) = R x + (-ContinuousLinearMap.inr ℝ C E) (∑ j, a j b (q j b x) • Y j b x) := fun b x => by
    rw [hRx]
    refine Prod.ext ?_ ?_
    · change x.1 = x.1 + -(0 : C); simp
    · change _ = x.2 + -_; rw [sub_eq_add_neg]; rfl
  have s4 : Contracts (fun b (x : C × E) => ((x.1, x.2 - ∑ j, a j b (q j b x) • Y j b x) : C × E)) (fun _ => R) b₀ := by
    simp only [e1]
    simpa only [Finset.sum_const_zero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, ContinuousLinearMap.id_apply] using s3
  refine h.comp (r := fun b x => (x.1, x.2 - ∑ j, a j b (q j b x) • Y j b x)) (P := fun _ => ContinuousLinearMap.inl ℝ C E) (J := ContinuousLinearMap.id ℝ E) s4 (StrongAt.const _) ?_ hU hy e
  -- the values at `0`
  have h3 : Tendsto (fun b => ∑ j, a j b (q j b 0) • Y j b 0) (𝓝 b₀) (𝓝 0) := by simpa using tendsto_finsetSum Finset.univ fun j _ => tendsto_smul_small (ha j) (hq j) (hY j)
  have h4 : Tendsto (fun b => ((0 : C), (0 : E) - ∑ j, a j b (q j b 0) • Y j b 0)) (𝓝 b₀) (𝓝 ((0 : C), (0 : E) - 0)) := tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.sub h3)
  rw [sub_zero] at h4
  exact h4

/-- **Example**: for every `f̃` with the estimate near `y` the map after the correction has the estimate. -/
theorem CoreLocalAt.correct_example {f' : G → C × E → (B.sp ℓ hℓ) m} (h : CoreLocalAt B hℓ m b₀ f' y) {J : Type*} [Fintype J] {Z : J → Type*} [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)] {a : ∀ j, G → Z j →L[ℝ] ℝ} (ha : ∀ j, Tendsto (fun b => ‖a j b‖) (𝓝 b₀) (𝓝 0))
    {q : ∀ j, G → C × E → Z j} (hq : ∀ j, LipNear (q j) b₀) {Y : J → G → C × E → E} (hY : ∀ j, LipNear (Y j) b₀) : CoreLocalAt B hℓ m b₀ (fun b x => f' b (x.1, x.2 - ∑ j, a j b (q j b x) • Y j b x)) y :=
  h.correct ha hq hY isOpen_univ (mem_univ y) ⟨1, one_pos, Eventually.of_forall fun _ _ _ _ _ => rfl⟩

end SFT
