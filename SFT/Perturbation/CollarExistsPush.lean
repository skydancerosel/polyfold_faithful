import SFT.Perturbation.CollarExistsInput
import SFT.Perturbation.DecompositionForms
import SFT.Perturbation.DecompositionUnique

/-!
# The collar formula for sums of push-forward forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4.

`D` is an exact decomposition of `α` into buildings `β_b`. For forms `η_b` on `β_b` which vanish at the points of depth `> ℓ`, let `θ_b` be the forms on `α` with `IsPushForm D b ℓ η_b θ_b`.

* `isCoreForm_sum`: the restrictions of `∑_b θ_b` to the pieces are the `η_b`.
* `isCoreForm_iff_eq_sum`: a form `e` on `α` has the restrictions `η_b` if and only if `e = ∑_b θ_b`.
* **`IsCollarValue.eq_sum`**: if `Λ_b(β_b, ·)` has the values `σ^b_i` at the forms `η^b_i`, then the value of the collar formula at `e` is `∑_I σ_I [e = ∑_b θ^b_{I(b)}]`, `σ_I = ∏_b σ^b_{I(b)}`. So the sums `∑_b θ^b_{I(b)}` are the branches.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT.Decomposition

open NodedSurface SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [HasProperEmbedding E Q] {δ : WeightSequence J} {K : Type} [Fintype K]
  {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)}

theorem eval_sum {ι : Type} (s : Finset ι) (e : ι → α.Forms) (y : α.dom.S) (v : E2) : (∑ i ∈ s, e i).eval y v = ∑ i ∈ s, (e i).eval y v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Building.Forms.eval_add, ih]

/-- The images of the cores are disjoint, and `Θ` is injective on each. -/
theorem IsExact.core_inj (hD : D.IsExact N) (hL : 0 < L) {b b' : K} {y : (β b).dom.S} {y' : (β b').dom.S} (hy : y ∈ D.core b) (hy' : y' ∈ D.core b') (h : D.Θ ⟨b, y⟩ = D.Θ ⟨b', y'⟩) : (⟨b, y⟩ : Σ b, (β b).dom.S) = ⟨b', y'⟩ :=
  hD.shallow_injOn hL (core_shallow (by linarith) hy) (core_shallow (by linarith) hy') h

variable {ℓ : ℝ} {η : ∀ b, (β b).Forms} {θ : K → α.Forms}

/-- The values of the sum at the points of the cores. -/
theorem eval_sum_core (hD : D.IsExact N) (hL : 0 < L) (hθ : ∀ b, D.IsPushForm b ℓ (η b) (θ b)) (hη : ∀ b, ∀ y ∉ D.depthLE ℓ b, ∀ v, (η b).eval y v = 0) {b : K} {y : (β b).dom.S} (hy : y ∈ D.core b) (v : E2) :
    (∑ b, θ b).eval (D.Θ ⟨b, y⟩) (tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y v) = (η b).eval y v := by
  classical
  rw [eval_sum, Finset.sum_eq_single b (fun b' _ hb => (hθ b').off _ (fun y' hy' h => hb (congrArg Sigma.fst (hD.core_inj hL hy' hy h))) _) fun h => absurd (Finset.mem_univ b) h]
  by_cases h : y ∈ D.depthLE ℓ b
  · exact (hθ b).eq y h v
  · obtain ⟨c, hc⟩ := (hθ b).mul y hy
    rw [hc, hη b y h, smul_zero]

/-- **The restrictions of `∑_b θ_b` to the pieces are the `η_b`.** -/
theorem isCoreForm_sum (hD : D.IsExact N) (hL : 0 < L) (hℓ : ℓ ≤ L) (hθ : ∀ b, D.IsPushForm b ℓ (η b) (θ b)) (hη : ∀ b, ∀ y ∉ D.depthLE ℓ b, ∀ v, (η b).eval y v = 0) : D.IsCoreForm (∑ b, θ b) η where
  core b y hy v := (eval_sum_core hD hL hθ hη hy v).symm
  zero b y hy v := hη b y (fun h => hy (D.depthLE_mono hℓ b h)) v
  off x hx v := by
    rw [eval_sum]
    exact Finset.sum_eq_zero fun b _ => (hθ b).off x (hx b) v

/-- A form is determined by its restrictions to the pieces. -/
theorem IsCoreForm.form_unique (hD : D.IsExact N) (hL : 0 < L) {e e' : α.Forms} (h : D.IsCoreForm e η) (h' : D.IsCoreForm e' η) : e = e' := Building.Forms.ext_eval fun x v => by
  by_cases hx : ∃ b, ∃ y ∈ D.core b, D.Θ ⟨b, y⟩ = x
  · obtain ⟨b, y, hy, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := (hD.isLocalHolIso hL (core_shallow (by linarith) hy)).tm_surjective v
    rw [← h.core b y hy, ← h'.core b y hy]
  · push Not at hx
    rw [h.off x hx, h'.off x hx]

/-- **A form has the restrictions `η_b` if and only if it is `∑_b θ_b`.** -/
theorem isCoreForm_iff_eq_sum (hD : D.IsExact N) (hL : 0 < L) (hℓ : ℓ ≤ L) (hθ : ∀ b, D.IsPushForm b ℓ (η b) (θ b)) (hη : ∀ b, ∀ y ∉ D.depthLE ℓ b, ∀ v, (η b).eval y v = 0) {e : α.Forms} : D.IsCoreForm e η ↔ e = ∑ b, θ b :=
  ⟨fun h => h.form_unique hD hL (isCoreForm_sum hD hL hℓ hθ hη), fun h => h ▸ isCoreForm_sum hD hL hℓ hθ hη⟩

open Classical in
/-- **The value of the collar formula, by branches.** Let `Λ_b(β_b, η) = ∑_i σ^b_i [η = η^b_i]` for all forms `η` on `β_b`, where the `η^b_i` vanish at the points of depth `> ℓ`, and let `θ^b_i` be their push-forwards. Then the collar formula has at `e` the value `∑_I (∏_b σ^b_{I(b)}) [e = ∑_b θ^b_{I(b)}]`. -/
theorem IsCollarValue.eq_sum (hD : D.IsExact N) (hL : 0 < L) (hℓ : ℓ ≤ L) {k : K → ℕ} {ηs : ∀ b, Fin (k b) → (β b).Forms} {θs : ∀ b, Fin (k b) → α.Forms} {τ : ∀ b, Fin (k b) → ℚ≥0} (hθ : ∀ b i, D.IsPushForm b ℓ (ηs b i) (θs b i))
    (hη : ∀ b i, ∀ y ∉ D.depthLE ℓ b, ∀ v, (ηs b i).eval y v = 0) {Λb : K → FormSpace δ → ℚ≥0} (hΛ : ∀ b (η : (β b).Forms), Λb b (formClass (β b) η) = ∑ i, if η = ηs b i then τ b i else 0) {e : α.Forms} {x : ℚ≥0} (h : D.IsCollarValue Λb e x) :
    x = ∑ I : (∀ b, Fin (k b)), if e = ∑ b, θs b (I b) then ∏ b, τ b (I b) else 0 := by
  have h1 : ∀ I : (∀ b, Fin (k b)), D.IsCoreForm e (fun b => ηs b (I b)) ↔ e = ∑ b, θs b (I b) := fun I => isCoreForm_iff_eq_sum hD hL hℓ (fun b => hθ b (I b)) fun b => hη b (I b)
  by_cases hb : ∃ eb, D.IsCoreForm e eb
  · obtain ⟨eb, hb⟩ := hb
    rw [h.1 eb hb]
    simp only [hΛ]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr (Fintype.piFinset_univ) fun I _ => ?_
    by_cases h2 : ∀ b, eb b = ηs b (I b)
    · rw [if_pos ((h1 I).1 (funext h2 ▸ hb))]
      exact Finset.prod_congr rfl fun b _ => if_pos (h2 b)
    · rw [if_neg fun h3 => h2 fun b => congrFun (hb.unique D ((h1 I).2 h3)) b]
      push Not at h2
      obtain ⟨b, h2⟩ := h2
      exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg h2)
  · rw [h.2 hb]
    exact (Finset.sum_eq_zero fun I _ => if_neg fun h3 => hb ⟨_, (h1 I).2 h3⟩).symm

end SFT.Decomposition
