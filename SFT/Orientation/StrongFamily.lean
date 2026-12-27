import SFT.Building.EndSections
import SFT.Building.EndModels
import SFT.Building.FormOperators
import SFT.Building.MapSpaceTransition
import SFT.Fredholm.CoefficientBounds
import GWMemoir.General.CompactnessNeckMaps
import GWMemoir.General.CompactnessNeckNorm
import GWMemoir.General.TransversalConstraint

/-!
# Families of substitutions with coefficients: bounds on every level

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §13 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §1.1 and §2.2 (sc-continuity of the action by reparametrization).

Let `e_t` be a family of diffeomorphisms of the surface `S`, smooth in `(t, y)`, which fixes the points of `W` and is a rotation `(s, t') ↦ (s, t' + ϑ(t))` near them. The operators `v ↦ c_t (v ∘ e_t)` do not depend continuously on `t`
in the operator norm. They depend continuously on `t` in the strong sense, that is, for each `v`, and their norms are locally bounded. This file has the two estimates; the statements for forms and sections are in
`SFT.Orientation.StrongFamily2`.

* **`strong_of_level`**: a family of operators is strongly continuous if its norms are locally bounded on the levels `m` and `m + 1` and the values at the points are continuous in `t`. For `v` of level `m + 1` this is the compactness of the
  inclusion of the levels; for all `v` of level `m` it follows from the density of `E_{m+1}` and the bounds on level `m`.
* `EndBdd`: families of functions on the half-cylinder with derivatives which are bounded locally uniformly in `t`; `StrongCoeff`: families of coefficients on `S`.
* **`StrongCoeff.exists_bound`**: the multiplication by `c_t` is bounded on every level, locally uniformly in `t`.
* `StrongSubst`: the families `e_t`. **`StrongSubst.exists_shift`**: `(t, v) ↦ v ∘ e_t` is sc-smooth for maps `v` which vanish at the points of `W`; **`StrongSubst.exists_bound`**: the bounds on every level.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Orientation

open NodedSurface GWMemoir.Comp51

/-! ## 1. Strong continuity from bounds on two levels -/

/-- **Strong continuity from bounds.** Let `T_t : E_m → E'_m` have locally bounded norms, let `T_t` map `E_{m+1}` to `E'_{m+1}` with locally bounded norms, and let the values `Λ_i(T_t v)` be continuous in `t`, for continuous maps `Λ_i` which separate
the points of `E'_m`. Then `t ↦ T_t v` is continuous for every `v ∈ E_m`. For `v` of level `m + 1` this follows from the compact inclusion `E'_{m+1} → E'_m`; the last step, to all `v ∈ E_m`, needs that `E_{m+1}` is dense in `E_m`, and the bounds on level `m`. -/
theorem strong_of_level {P : Type*} [TopologicalSpace P] {t₀ : P} {E E' : ScBanach} {m : ℕ} {ι G : Type*} [TopologicalSpace G] [T2Space G] {Λ : ι → E' m → G}
    (hΛ : ∀ i, Continuous (Λ i)) (sep : ∀ v w, (∀ i, Λ i v = Λ i w) → v = w) {T : P → E m →L[ℝ] E' m} (h0 : ∃ M, ∀ᶠ t in 𝓝 t₀, ‖T t‖ ≤ M)
    (h1 : ∃ M, ∀ᶠ t in 𝓝 t₀, ∀ v : E (m + 1), ∃ w : E' (m + 1), E'.incl m w = T t (E.incl m v) ∧ ‖w‖ ≤ M * ‖v‖)
    (hc : ∀ i v, ContinuousAt (fun t => Λ i (T t v)) t₀) (v : E m) : ContinuousAt (fun t => T t v) t₀ := by
  obtain ⟨M, hM⟩ := h0
  obtain ⟨M₁, hM₁⟩ := h1
  have key : ∀ v : E (m + 1), ContinuousAt (fun t => T t (E.incl m v)) t₀ := fun v => by
    have hK := (E'.incl_isCompactOperator m).isCompact_closure_image_closedBall (M₁ * ‖v‖)
    refine hK.tendsto_nhds_of_unique_mapClusterPt (hM₁.mono fun t ht => ?_) fun x _ hx => sep _ _ fun i => ?_
    · obtain ⟨w, h2, h3⟩ := ht v
      rw [← h2]
      exact subset_closure ⟨w, mem_closedBall_zero_iff.2 h3, rfl⟩
    · have h2 : MapClusterPt (Λ i x) (𝓝 t₀) fun t => Λ i (T t (E.incl m v)) := hx.continuousAt_comp (hΛ i).continuousAt
      by_contra hne
      obtain ⟨U, V, hU, hV, hUV⟩ := t2_separation_nhds hne
      obtain ⟨t, h4, h5⟩ := ((mapClusterPt_iff_frequently.1 h2 U hU).and_eventually ((hc i (E.incl m v)).eventually hV)).exists
      exact Set.disjoint_left.1 hUV h4 h5
  have hd : v ∈ closure (range (E.incl m)) := closure_mono (fun x hx => by
    obtain ⟨y, hy⟩ := E.exists_inclK_of_mem_smoothLvl hx 1
    exact ⟨y, hy⟩) (E.dense_smooth m v)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM.self_of_nhds
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (3 * (M + 1)) := by positivity
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.1 hd _ hδ
  have hu' : ∀ t, ‖T t‖ ≤ M → ‖T t (v - E.incl m u)‖ < ε / 3 := fun t ht => by
    rw [dist_eq_norm] at hu
    calc ‖T t (v - E.incl m u)‖ ≤ M * ‖v - E.incl m u‖ := (T t).le_of_opNorm_le ht _
      _ ≤ M * (ε / (3 * (M + 1))) := mul_le_mul_of_nonneg_left hu.le hM0
      _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_right (lt_add_one M) hδ
      _ = ε / 3 := by field_simp
  filter_upwards [hM, Metric.tendsto_nhds.1 (key u) (ε / 3) (by positivity)] with t h2 h3
  rw [dist_eq_norm] at h3 ⊢
  have e : T t v - T t₀ v = T t (v - E.incl m u) + (T t (E.incl m u) - T t₀ (E.incl m u)) - T t₀ (v - E.incl m u) := by simp only [map_sub]; abel
  rw [e]
  linarith [norm_sub_le (T t (v - E.incl m u) + (T t (E.incl m u) - T t₀ (E.incl m u))) (T t₀ (v - E.incl m u)),
    norm_add_le (T t (v - E.incl m u)) (T t (E.incl m u) - T t₀ (E.incl m u)), hu' t h2, hu' t₀ hM.self_of_nhds]

/-! ## 2. Bounds at the ends which are uniform in the parameter -/

section EndBdd

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {t₀ : ℝ}

/-- For `t` near `t₀` the functions `f_t` are smooth for `s ≥ s₀`, and all derivatives are bounded there, uniformly in `t`. -/
def EndBdd (t₀ : ℝ) (f : ℝ → ℝ × ℝ → V) : Prop :=
  ∃ s₀ : ℝ, (∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContDiffAt ℝ ∞ (f t) p) ∧ ∀ k : ℕ, ∃ C, ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ‖iteratedFDeriv ℝ k (f t) p‖ ≤ C

namespace EndBdd
variable {f f' : ℝ → ℝ × ℝ → V}

/-- The constants for the derivatives of order at most `k`. -/
lemma bound_le {f : ℝ → ℝ × ℝ → V} {s₀ : ℝ} (h : ∀ k : ℕ, ∃ C, ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ‖iteratedFDeriv ℝ k (f t) p‖ ≤ C) (k : ℕ) :
    ∃ C, 1 ≤ C ∧ ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ∀ i ≤ k, ‖iteratedFDeriv ℝ i (f t) p‖ ≤ C := by
  choose C hC using h
  refine ⟨1 + ∑ i ∈ Finset.range (k + 1), |C i|, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _), ?_⟩
  filter_upwards [(Finset.range (k + 1)).eventually_all.2 fun i _ => hC i] with t ht p hp i hi
  have h1 : i ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  have h2 := Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) h1
  linarith [ht i h1 p hp, le_abs_self (C i)]

theorem congr (h : EndBdd t₀ f) {s₁ : ℝ} (hf : ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → f t p = f' t p) : EndBdd t₀ f' := by
  obtain ⟨s₀, h1, h2⟩ := h
  have key : ∀ {t}, (∀ p : ℝ × ℝ, s₁ ≤ p.1 → f t p = f' t p) → ∀ p : ℝ × ℝ, max s₀ (s₁ + 1) ≤ p.1 → f' t =ᶠ[𝓝 p] f t := fun {t} ht p hp => by
    have h3 : s₁ < p.1 := by linarith [(le_max_right _ _).trans hp]
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h3)] with q hq using (ht q hq.le).symm
  refine ⟨max s₀ (s₁ + 1), ?_, fun k => ?_⟩
  · filter_upwards [h1, hf] with t h3 h4 p hp using (h3 p ((le_max_left _ _).trans hp)).congr_of_eventuallyEq (key h4 p hp)
  · obtain ⟨C, hC⟩ := h2 k
    refine ⟨C, ?_⟩
    filter_upwards [hC, hf] with t h3 h4 p hp
    rw [(key h4 p hp).iteratedFDeriv ℝ k |>.self_of_nhds]
    exact h3 p ((le_max_left _ _).trans hp)

theorem map {g : V → V'} {K : Set V} (hK : IsCompact K) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (hf : EndBdd t₀ f) {s₁ : ℝ}
    (hfK : ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → f t p ∈ K) : EndBdd t₀ fun t p => g (f t p) := by
  obtain ⟨s₀, h1, h2⟩ := hf
  refine ⟨max s₀ s₁, ?_, fun k => ?_⟩
  · filter_upwards [h1, hfK] with t h3 h4 p hp
    exact (hg _ (h4 p ((le_max_right _ _).trans hp))).comp p (h3 p ((le_max_left _ _).trans hp))
  · obtain ⟨D, hD1, hD⟩ := bound_le h2 k
    have h3 : ∀ i : ℕ, ∃ C, ∀ x ∈ K, ‖iteratedFDeriv ℝ i g x‖ ≤ C := fun i => hK.exists_bound_of_continuousOn fun x hx =>
      ((hg x hx).iteratedFDeriv_right (m := 0) (i := i) (by rw [zero_add]; exact_mod_cast le_top)).continuousAt.continuousWithinAt
    choose C hC using h3
    refine ⟨k.factorial * (∑ i ∈ Finset.range (k + 1), |C i|) * D ^ k, ?_⟩
    filter_upwards [h1, hfK, hD] with t h3 h4 h5 p hp
    refine norm_iteratedFDeriv_comp_le_at (hg _ (h4 p ((le_max_right _ _).trans hp))) (h3 p ((le_max_left _ _).trans hp)) k (fun i hi => ?_) fun i hi1 hi => ?_
    · exact (hC i _ (h4 p ((le_max_right _ _).trans hp))).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
    · exact (h5 p ((le_max_left _ _).trans hp) i hi).trans (le_self_pow₀ hD1 (by omega))

theorem exists_ball (hf : EndBdd t₀ f) : ∃ R s₁ : ℝ, 0 ≤ R ∧ ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → f t p ∈ closedBall (0 : V) R := by
  obtain ⟨s₀, -, h2⟩ := hf
  obtain ⟨C, hC⟩ := h2 0
  refine ⟨|C|, s₀, abs_nonneg _, hC.mono fun t ht p hp => mem_closedBall_zero_iff.2 ?_⟩
  have := ht p hp
  rw [norm_iteratedFDeriv_zero] at this
  exact this.trans (le_abs_self C)

theorem comp [ProperSpace V] {g : V → V'} (hg : ContDiff ℝ ∞ g) (hf : EndBdd t₀ f) : EndBdd t₀ fun t p => g (f t p) := by
  obtain ⟨R, s₁, -, h⟩ := hf.exists_ball
  exact hf.map (isCompact_closedBall 0 R) (fun x _ => hg.contDiffAt) h

theorem clm (hf : EndBdd t₀ f) (L : V →L[ℝ] V') : EndBdd t₀ fun t p => L (f t p) := by
  obtain ⟨s₀, h1, h2⟩ := hf
  refine ⟨s₀, h1.mono fun t ht p hp => L.contDiff.contDiffAt.comp p (ht p hp), fun k => ?_⟩
  obtain ⟨C, hC⟩ := h2 k
  refine ⟨‖L‖ * C, ?_⟩
  filter_upwards [h1, hC] with t h3 h4 p hp
  have h5 := L.norm_iteratedFDeriv_comp_left (f := f t) (x := p) (n := k) (h3 p hp) (by exact_mod_cast le_top)
  exact h5.trans (mul_le_mul_of_nonneg_left (h4 p hp) (norm_nonneg _))

theorem add (hf : EndBdd t₀ f) (hf' : EndBdd t₀ f') : EndBdd t₀ fun t p => f t p + f' t p := by
  obtain ⟨s₀, h1, h2⟩ := hf
  obtain ⟨s₁, h3, h4⟩ := hf'
  refine ⟨max s₀ s₁, ?_, fun k => ?_⟩
  · filter_upwards [h1, h3] with t a b p hp using (a p ((le_max_left _ _).trans hp)).add (b p ((le_max_right _ _).trans hp))
  · obtain ⟨C, hC⟩ := h2 k
    obtain ⟨C', hC'⟩ := h4 k
    refine ⟨C + C', ?_⟩
    filter_upwards [h1, h3, hC, hC'] with t a b c d p hp
    have e := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := k) ((a p ((le_max_left _ _).trans hp)).of_le (leInfty k)) ((b p ((le_max_right _ _).trans hp)).of_le (leInfty k))
    change ‖iteratedFDeriv ℝ k (f t + f' t) p‖ ≤ _
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (c p ((le_max_left _ _).trans hp)) (d p ((le_max_right _ _).trans hp)))

theorem prodMk {h : ℝ → ℝ × ℝ → V'} (hf : EndBdd t₀ f) (hh : EndBdd t₀ h) : EndBdd t₀ fun t p => (f t p, h t p) :=
  ((hf.clm (ContinuousLinearMap.inl ℝ V V')).add (hh.clm (ContinuousLinearMap.inr ℝ V V'))).congr (s₁ := 0) (Eventually.of_forall fun t p _ => by simp)

theorem of_bddEnd {g : ℝ × ℝ → V} (h : BddEnd g) : EndBdd t₀ fun _ => g := by
  obtain ⟨g', s₀, h1, -, h3⟩ := h
  have h4 : EndBdd t₀ fun _ => g' := ⟨s₀, Eventually.of_forall fun _ p _ => h1.smooth.contDiffAt, fun k => by
    obtain ⟨C, -, hC⟩ := h1.bound k
    exact ⟨C, Eventually.of_forall fun _ p hp => (hC p hp).trans (mul_one _).le⟩⟩
  exact h4.congr (Eventually.of_forall fun _ p hp => (h3 p hp).symm)

/-- **Substitutions** `p ↦ p + r_t(p)` with bounded `r_t`. -/
theorem subst (hf : EndBdd t₀ f) {r : ℝ → ℝ × ℝ → ℝ × ℝ} (hr : EndBdd t₀ r) : EndBdd t₀ fun t p => f t (p + r t p) := by
  obtain ⟨R, s₂, hR, h5⟩ := hr.exists_ball
  obtain ⟨s₀, h1, h2⟩ := hf
  obtain ⟨s₁, h3, h4⟩ := hr
  have hs : ∀ {p : ℝ × ℝ}, max (max s₁ s₂) (s₀ + R) ≤ p.1 → s₁ ≤ p.1 ∧ s₂ ≤ p.1 ∧ s₀ + R ≤ p.1 := fun hp =>
    ⟨(max_le_iff.1 (max_le_iff.1 hp).1).1, (max_le_iff.1 (max_le_iff.1 hp).1).2, (max_le_iff.1 hp).2⟩
  have hin : ∀ {t} {p : ℝ × ℝ}, (∀ p : ℝ × ℝ, s₂ ≤ p.1 → r t p ∈ closedBall (0 : ℝ × ℝ) R) → max (max s₁ s₂) (s₀ + R) ≤ p.1 → s₀ ≤ (p + r t p).1 := fun {t p} ht hp => by
    have h6 := (norm_fst_le (r t p)).trans (mem_closedBall_zero_iff.1 (ht p (hs hp).2.1))
    rw [Real.norm_eq_abs] at h6
    rw [Prod.fst_add]
    linarith [neg_abs_le (r t p).1, (hs hp).2.2]
  refine ⟨max (max s₁ s₂) (s₀ + R), ?_, fun k => ?_⟩
  · filter_upwards [h1, h3, h5] with t a b c p hp
    exact ContDiffAt.comp (g := f t) (f := fun p => p + r t p) p (a _ (hin c hp)) (contDiffAt_id.add (b p (hs hp).1))
  · obtain ⟨C, hC1, hC⟩ := bound_le h2 k
    obtain ⟨D, hD1, hD⟩ := bound_le h4 k
    refine ⟨k.factorial * C * (1 + D) ^ k, ?_⟩
    filter_upwards [h1, h3, h5, hC, hD] with t a b c d e p hp
    refine norm_iteratedFDeriv_comp_le_at (g := f t) (f := fun p => p + r t p) (a _ (hin c hp)) (contDiffAt_id.add (b p (hs hp).1)) k (fun i hi => d _ (hin c hp) i hi) fun i hi1 hi => ?_
    have e1 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := i) (f := fun p : ℝ × ℝ => p) (g := r t) (x := p) contDiffAt_id ((b p (hs hp).1).of_le (leInfty i))
    change ‖iteratedFDeriv ℝ i ((fun p : ℝ × ℝ => p) + r t) p‖ ≤ _
    rw [e1]
    have e3 : ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => p) p‖ ≤ 1 := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      have e2 : fderiv ℝ (fun p : ℝ × ℝ => p) = fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ) := funext fun p => fderiv_fun_id
      rw [e2]
      rcases j with - | j
      · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
      · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp
    exact ((norm_add_le _ _).trans (add_le_add e3 (e p (hs hp).1 i hi))).trans (le_self_pow₀ (by linarith) (by omega))

end EndBdd
end EndBdd

/-! ## 3. Families of coefficients -/

section Coeff
variable {X : NodedSurface} {W : EndSystem X} {φ : X.S → OpenPartialHomeomorph X.S ℂ} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

variable (W φ) in
/-- **A family of coefficients** `c_t`: smooth in `(t, y)` for `y` off the points of `W`, and in the polar coordinates of `φ x` at `x ∈ W` all derivatives in `(s, t')` are bounded for `s ≥ s₀`, locally uniformly in `t`. -/
structure StrongCoeff (c : ℝ → X.S → V) : Prop where
  smooth : ∀ t, ∀ y ∉ W.pts, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) ∞ (fun q : ℝ × X.S => c q.1 q.2) (t, y)
  bdd : ∀ t₀, ∀ x ∈ W.pts, ∃ s₀ : ℝ, ∀ k : ℕ, ∃ C, ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ‖iteratedFDeriv ℝ k (fun p => c t (X.polar (φ x) p)) p‖ ≤ C

/-- Polar coordinates and a parameter. -/
lemma contMDiffAt_param_polar {ψ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hψ : X.IsHolChart ψ x) (t : ℝ) {p : ℝ × ℝ} (hp : expPolar p ∈ ψ.target) :
    ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) ∞ (fun q : ℝ × (ℝ × ℝ) => (q.1, X.polar ψ q.2)) (t, p) := by
  refine ContMDiffAt.prodMk contDiff_fst.contMDiff.contMDiffAt ?_
  exact ContMDiffAt.comp (g := ψ.symm) (f := fun q : ℝ × (ℝ × ℝ) => expPolar q.2) (t, p) (hψ.smooth_symm _ hp) (contDiff_expPolar.comp contDiff_snd).contMDiff.contMDiffAt

namespace StrongCoeff
variable {c d : ℝ → X.S → V}

/-- In polar coordinates `c` is smooth in all variables. -/
theorem contDiffAt (h : StrongCoeff W φ c) {ψ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hψ : X.IsHolChart ψ x) (t : ℝ) {p : ℝ × ℝ} (hp : expPolar p ∈ ψ.target)
    (hW : X.polar ψ p ∉ W.pts) : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => c q.1 (X.polar ψ q.2)) (t, p) :=
  contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun q : ℝ × X.S => c q.1 q.2) (t, p) (h.smooth t _ hW) (contMDiffAt_param_polar hψ t hp))

theorem endBdd (h : StrongCoeff W φ c) {x : X.S} (hx : x ∈ W.pts) (hφ : X.IsHolChart (φ x) x) (t₀ : ℝ) : EndBdd t₀ fun t p => c t (X.polar (φ x) p) := by
  obtain ⟨s₀, h1⟩ := h.bdd t₀ x hx
  obtain ⟨s₁, h2⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  refine ⟨max s₀ s₁, Eventually.of_forall fun t p hp => ?_, fun k => ?_⟩
  · obtain ⟨h3, h4⟩ := h2 p ((le_max_right _ _).trans hp)
    exact (h.contDiffAt hφ t h3 h4).comp p (contDiffAt_const.prodMk contDiffAt_id)
  · obtain ⟨C, hC⟩ := h1 k
    exact ⟨C, hC.mono fun t ht p hp => ht p ((le_max_left _ _).trans hp)⟩

/-- The conditions in terms of `EndBdd`. -/
theorem of_endBdd (h : ∀ t, ∀ y ∉ W.pts, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) ∞ (fun q : ℝ × X.S => c q.1 q.2) (t, y))
    (h' : ∀ t₀, ∀ x ∈ W.pts, EndBdd t₀ fun t p => c t (X.polar (φ x) p)) : StrongCoeff W φ c :=
  ⟨h, fun t₀ x hx => (h' t₀ x hx).imp fun _ h => h.2⟩

/-- The bounds in another coordinate. -/
theorem endBdd_chart (h : StrongCoeff W φ c) {x : X.S} (hx : x ∈ W.pts) (hφ : X.IsHolChart (φ x) x) {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : X.IsHolChart ψ x) (t₀ : ℝ) :
    EndBdd t₀ fun t p => c t (X.polar ψ p) := by
  obtain ⟨g, hg, -, s₀, h1⟩ := hφ.exists_change hψ
  have h2 : ContDiff ℝ ∞ fun z => ((g z).re, (g z).im) := (Complex.reCLM.contDiff.comp hg).prodMk (Complex.imCLM.contDiff.comp hg)
  refine ((h.endBdd hx hφ t₀).subst (r := fun _ p => ((g (expPolar p)).re, (g (expPolar p)).im))
    (EndBdd.of_bddEnd (bddEnd_polar (Eventually.of_forall fun z => h2.contDiffAt)))).congr (s₁ := s₀) (Eventually.of_forall fun t p hp => ?_)
  rw [(h1 p hp).2.2]; rfl

variable (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x)
include hφ

theorem comp [ProperSpace V] (h : StrongCoeff W φ c) {g : V → V'} (hg : ContDiff ℝ ∞ g) : StrongCoeff W φ fun t y => g (c t y) :=
  .of_endBdd (fun t y hy => hg.contMDiff.contMDiffAt.comp (t, y) (h.smooth t y hy)) fun t₀ x hx => (h.endBdd hx (hφ x hx) t₀).comp hg

theorem clm (h : StrongCoeff W φ c) (L : V →L[ℝ] V') : StrongCoeff W φ fun t y => L (c t y) :=
  .of_endBdd (fun t y hy => L.contDiff.contMDiff.contMDiffAt.comp (t, y) (h.smooth t y hy)) fun t₀ x hx => (h.endBdd hx (hφ x hx) t₀).clm L

theorem prodMk {d : ℝ → X.S → V'} (h : StrongCoeff W φ c) (h' : StrongCoeff W φ d) : StrongCoeff W φ fun t y => (c t y, d t y) :=
  .of_endBdd (fun t y hy => (h.smooth t y hy).prodMk_space (h'.smooth t y hy)) fun t₀ x hx => (h.endBdd hx (hφ x hx) t₀).prodMk (h'.endBdd hx (hφ x hx) t₀)

/-- Each `c_t` is a coefficient. -/
theorem isCoeff (h : StrongCoeff W φ c) (t : ℝ) : W.IsCoeff (c t) := by
  refine EndSystem.isCoeff_iff_exists.2 ⟨fun y hy => ContMDiffAt.comp (g := fun q : ℝ × X.S => c q.1 q.2) (f := fun y => (t, y)) y (h.smooth t y hy) (contMDiffAt_const.prodMk contMDiffAt_id),
    fun x hx => ⟨φ x, hφ x hx, ?_⟩⟩
  obtain ⟨s₀, h1, h2⟩ := h.endBdd hx (hφ x hx) t
  have h1 := h1.self_of_nhds
  let b : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (p.1 - (s₀ + 1))
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)
  have hb0 : ∀ p : ℝ × ℝ, p.1 < s₀ + 1 → (fun p => b p • c t (X.polar (φ x) p)) =ᶠ[𝓝 p] fun _ => 0 := fun p hp => by
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    simp only [b]; rw [Real.smoothTransition.zero_of_nonpos (by linarith [show q.1 < s₀ + 1 from hq]), zero_smul]
  have hb1 : ∀ p : ℝ × ℝ, s₀ + 2 ≤ p.1 → b p • c t (X.polar (φ x) p) = c t (X.polar (φ x) p) := fun p hp => by
    simp only [b]; rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  refine ⟨fun p => b p • c t (X.polar (φ x) p), s₀ + 3, ⟨contDiff_iff_contDiffAt.2 fun p => ?_, fun k => ?_⟩, fun s τ => by simp only [b, X.polar_add_one], fun p hp => (hb1 p (by linarith)).symm⟩
  · by_cases hp : p.1 < s₀ + 1
    · exact contDiffAt_const.congr_of_eventuallyEq (hb0 p hp)
    · exact hb.contDiffAt.smul (h1 p (by linarith [not_lt.1 hp]))
  · obtain ⟨C, hC⟩ := h2 k
    refine ⟨|C|, abs_nonneg _, fun p hp => ?_⟩
    have hp' : s₀ + 3 ≤ p.1 := hp
    have e : (fun p => b p • c t (X.polar (φ x) p)) =ᶠ[𝓝 p] fun p => c t (X.polar (φ x) p) := by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show s₀ + 2 < p.1 by linarith))] with q hq using hb1 q (le_of_lt hq)
    rw [(e.iteratedFDeriv ℝ k).self_of_nhds, mul_one]
    exact (hC.self_of_nhds p (by linarith)).trans (le_abs_self C)

theorem of_isCoeff {a : X.S → V} (h : W.IsCoeff a) : StrongCoeff W φ fun _ => a :=
  .of_endBdd (fun t y hy => (h.smooth y hy).comp (t, y) contMDiffAt_snd) fun _ x hx => .of_bddEnd (h.bdd x hx _ (hφ x hx))

end StrongCoeff

/-! ## 4. Multiplication -/

/-- **The coefficients in the charts of the covering**, with bounds which are uniform in `t`. -/
theorem StrongCoeff.exists_coef {q : ℝ → X.S → ℝ} (h : StrongCoeff W φ q) (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) (A : W.Cover) (a : A.Idx) (t₀ : ℝ) (k : ℕ) :
    ∃ C, ∀ᶠ t in 𝓝 t₀, ∃ Q : ℝ × ℝ → ℝ, SFT.Fredholm.IsCoef Q ∧ SFT.Fredholm.CkLe k C Q ∧ ∀ p : ℝ × ℝ, A.cut a p.1 ≠ 0 → Q p = q t (A.pol a p) := by
  -- the coordinates for `s > -η`
  obtain ⟨η, hη, hη1, hin⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ p : ℝ × ℝ, -η < p.1 → expPolar p ∈ (A.ch a).target ∧ A.pol a p ∉ W.pts := by
    obtain ⟨ε, hε, h1⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open (A.ch a).open_target (A.target a)
    have h2 : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    refine ⟨min 1 (Real.log (1 + ε) / (2 * Real.pi)), lt_min one_pos (by positivity), min_le_left _ _, fun p hp => ?_⟩
    have h3 : ‖expPolar p‖ < 1 + ε := by
      rw [GWMemoir.norm_expPolar, ← Real.exp_log (show 0 < 1 + ε by linarith)]
      refine Real.exp_lt_exp.2 ?_
      have h4 : -p.1 < Real.log (1 + ε) / (2 * Real.pi) := by linarith [min_le_right 1 (Real.log (1 + ε) / (2 * Real.pi))]
      rw [lt_div_iff₀ (by positivity)] at h4
      linarith
    have h5 : expPolar p ∈ (A.ch a).target := h1 (by
      rw [thickening_closedBall hε zero_le_one]
      exact mem_ball_zero_iff.2 (by linarith))
    refine ⟨h5, fun hW => ?_⟩
    have h6 : A.pol a p ∈ (A.ch a).source := (A.ch a).map_target h5
    rcases a with j | x
    · exact Set.disjoint_left.1 (A.ann_avoid j) h6 hW
    · have h7 : A.pol (Sum.inr x) p = x.1 := congrArg Subtype.val (A.neck_sep x ⟨_, hW⟩ h6)
      have h8 : A.ch (Sum.inr x) (A.pol (Sum.inr x) p) = expPolar p := (A.ch (Sum.inr x)).right_inv h5
      rw [h7] at h8
      exact expPolar_ne_zero p (h8.symm.trans (A.neck_hol x).2.1)
  -- the cut-off
  obtain ⟨b, hb, hb0, hb1, hbe⟩ : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ s ≤ -(η / 2), b s = 0) ∧ (∀ s, A.cut a s ≠ 0 → b s = 1) ∧
      ((∃ x, a = Sum.inr x ∧ ∀ s, 0 ≤ s → b s = 1) ∨ ∀ s, 4 ≤ s → b s = 0) := by
    have h1 : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (s * (2 / η) + 1) := Real.smoothTransition.contDiff.comp (by fun_prop)
    have h2 : ∀ s ≤ -(η / 2), Real.smoothTransition (s * (2 / η) + 1) = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by
      have h3 : s * (2 / η) ≤ -(η / 2) * (2 / η) := mul_le_mul_of_nonneg_right hs (by positivity)
      have h4 : -(η / 2) * (2 / η) = -1 := by field_simp
      linarith)
    have h3 : ∀ s : ℝ, 0 ≤ s → Real.smoothTransition (s * (2 / η) + 1) = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by
      have : 0 ≤ s * (2 / η) := by positivity
      linarith)
    rcases a with j | x
    · refine ⟨fun s => Real.smoothTransition (s * (2 / η) + 1) * Real.smoothTransition (4 - s), h1.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)),
        fun s hs => by beta_reduce; rw [h2 s hs, zero_mul], fun s hs => ?_, Or.inr fun s hs => by beta_reduce; rw [Real.smoothTransition.zero_of_nonpos (x := 4 - s) (by linarith), mul_zero]⟩
      have h4 := A.pos_of_cut hs
      have h5 : s ≤ 3 := by
        by_contra hcon
        refine hs ?_
        change Real.smoothTransition s * (1 - Real.smoothTransition (s - 2)) = 0
        rw [Real.smoothTransition.one_of_one_le (x := s - 2) (by linarith), sub_self, mul_zero]
      beta_reduce
      rw [h3 s h4.le, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    · exact ⟨_, h1, h2, fun s hs => h3 s (A.pos_of_cut hs).le, Or.inl ⟨x, rfl, h3⟩⟩
  let G : ℝ → ℝ × ℝ → ℝ := fun t p => b p.1 * q t (A.pol a p)
  have hz : ∀ p : ℝ × ℝ, p.1 < -(η / 2) → ∀ᶠ p' in 𝓝 p, b p'.1 = 0 := fun p hp =>
    (continuous_fst.continuousAt.eventually (gt_mem_nhds hp)).mono fun p' h1 => hb0 _ (le_of_lt h1)
  have hGs : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => G x.1 x.2 := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : -η < x.2.1
    · obtain ⟨h1, h2⟩ := hin x.2 hx
      exact (hb.contDiffAt.comp x (contDiffAt_fst.comp x contDiffAt_snd)).mul (h.contDiffAt (A.isHol a) x.1 h1 h2)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hz x.2 (by linarith))] with y hy
      simp only [G, hy, zero_mul]
  have hGt : ∀ t, ContDiff ℝ ∞ (G t) := fun t => hGs.comp (contDiff_const.prodMk contDiff_id)
  have hper : ∀ t, SmPer (G t) := fun t => ⟨hGt t, fun s τ => by simp only [G, A.pol_add_one]⟩
  have hend : ∀ t₁, EndBdd t₁ G := fun t₁ => by
    rcases hbe with ⟨x, rfl, hx⟩ | hx
    · exact (h.endBdd_chart x.2 (hφ _ x.2) (A.neck_hol x) t₁).congr (s₁ := 0) (Eventually.of_forall fun t p hp => by simp only [G, hx _ hp, one_mul]; rfl)
    · exact (EndBdd.of_bddEnd (.const (0 : ℝ))).congr (s₁ := 4) (Eventually.of_forall fun t p hp => by simp only [G, hx _ hp, zero_mul])
  have key : ∀ t₁ (n : ℕ), ∃ C, ∀ᶠ t in 𝓝 t₁, SFT.Fredholm.CkLe n C (G t) := fun t₁ n => by
    obtain ⟨s₀, -, h2⟩ := hend t₁
    obtain ⟨C, hC1, hC⟩ := EndBdd.bound_le h2 n
    have hK : IsCompact (Icc (t₁ - 1) (t₁ + 1) ×ˢ (Icc (-1 : ℝ) s₀ ×ˢ Icc (0 : ℝ) 1)) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    choose D hD using fun i : ℕ => hK.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ i fun x : ℝ × (ℝ × ℝ) => G x.1 x.2)
      (hGs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
    refine ⟨C + ∑ i ∈ Finset.range (n + 1), |D i|, ?_⟩
    filter_upwards [hC, Icc_mem_nhds (show t₁ - 1 < t₁ by linarith) (show t₁ < t₁ + 1 by linarith)] with t h3 h4 i j hij x
    have hS : 0 ≤ ∑ i ∈ Finset.range (n + 1), |D i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [show x = (x.1, x.2) from rfl, SFT.Fredholm.smPer_fract (SFT.Fredholm.pD_smPer (hper t) i j)]
    set y : ℝ × ℝ := (x.1, Int.fract x.2) with hy
    have h5 : |Polyfold.CylinderSobolev.pD i j (G t) y| ≤ ‖iteratedFDeriv ℝ (i + j) (G t) y‖ := by
      have := norm_iteratedFDeriv_pD_le (hGt t) i j 0 y
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add] at this
    refine h5.trans ?_
    by_cases h6 : s₀ ≤ y.1
    · linarith [h3 y h6 (i + j) hij]
    by_cases h7 : y.1 < -1
    · have h8 : G t =ᶠ[𝓝 y] fun _ => 0 := (hz y (by linarith)).mono fun p hp => by simp only [G, hp, zero_mul]
      rw [(h8.iteratedFDeriv ℝ (i + j)).self_of_nhds, iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero]
      linarith
    · have h8 : ‖iteratedFDeriv ℝ (i + j) (G t) y‖ ≤ ‖iteratedFDeriv ℝ (i + j) (fun x : ℝ × (ℝ × ℝ) => G x.1 x.2) (t, y)‖ := by
        let Gh : ℝ × (ℝ × ℝ) → ℝ := fun x => G x.1 x.2
        have hGh : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => Gh ((t, 0) + x) := hGs.comp (contDiff_const.add contDiff_id)
        have h9 := norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (x := y)
          hGh.contDiffAt (i + j)
        rw [iteratedFDeriv_comp_add_left] at h9
        simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at h9
        exact h9.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (ℝ × ℝ))))
      have h9 := hD (i + j) (t, y) ⟨h4, ⟨not_lt.1 h7, (not_le.1 h6).le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have h10 := Finset.single_le_sum (f := fun i => |D i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hij))
      have h11 := le_abs_self (D (i + j))
      linarith
  obtain ⟨C, hC⟩ := key t₀ k
  refine ⟨C, hC.mono fun t ht => ⟨G t, ⟨hper t, fun i j => ?_⟩, ht, fun p hp => by simp only [G, hb1 _ hp, one_mul]⟩⟩
  obtain ⟨C', hC'⟩ := key t (i + j)
  exact ⟨C', hC'.self_of_nhds i j le_rfl⟩

open EndSystem.Cover in
/-- **Multiplication by `q_t` is bounded on every level, uniformly for `t` near `t₀`.** -/
theorem StrongCoeff.exists_bound_spR {q : ℝ → X.S → ℝ} (h : StrongCoeff W φ q) (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) (t₀ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝 t₀, ∀ v w : (W.spR ℓ hℓ) m, (∀ x ∈ W.pts, EndSystem.evR hℓ m x v = 0) → (∀ x ∈ W.pts, EndSystem.evR hℓ m x w = 0) →
      (∀ y ∉ W.pts, EndSystem.evR hℓ m y w = q t y * EndSystem.evR hℓ m y v) → ‖w‖ ≤ C * ‖v‖ := by
  choose C hC using fun a => h.exists_coef hφ W.cov a t₀ (ℓ + m)
  have hS : 0 ≤ ∑ a, |C a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  refine ⟨4 ^ (ℓ + m) * ∑ a, |C a|, by positivity, ?_⟩
  filter_upwards [Filter.eventually_all.2 hC] with t ht v w hv hw hvw
  have hrep : ∀ u : (W.spR ℓ hℓ) m, (∀ x ∈ W.pts, EndSystem.evR hℓ m x u = 0) → (∀ a p, evC (two_le hℓ m) (blk u.1 a) p = W.cov.cut a p.1 * EndSystem.evR hℓ m (W.cov.pol a p) u) ∧ ∀ x, cst u.1 x = 0 := fun u hu => by
    have h1 : IsRep hℓ (fun y => EndSystem.evR hℓ m y u) ((W.cov.blocks ℓ).toBase m u.1) := u.2.1
    have hl : ∀ a : W.cov.Idx, lim a (fun y => EndSystem.evR hℓ m y u) = 0 := by
      rintro (j | x)
      · rfl
      · exact hu _ x.2
    refine ⟨fun a p => ?_, fun x => ?_⟩
    · have h2 := h1.1 a p
      rw [ev_toBase, rep, hl, sub_zero] at h2
      exact h2
    · rw [← cst_toBase]; exact (h1.2 x).trans (hu _ x.2)
  have hblk : ∀ a, ‖blk w.1 a‖ ≤ 4 ^ (ℓ + m) * (∑ a, |C a|) * ‖v‖ := fun a => by
    obtain ⟨Q, h1, h2, h3⟩ := ht a
    have e : blk w.1 a = SFT.Fredholm.mulF (ℓ + m) _ Q h1 (blk v.1 a) := evC_injective (two_le hℓ m) (funext fun p => by
      rw [SFT.Mdl.evC_mulF, (hrep w hw).1, (hrep v hv).1]
      by_cases hp : W.cov.cut a p.1 = 0
      · rw [hp]; ring
      · rw [h3 p hp, hvw _ (W.cov.pol_notMem (W.cov.pos_of_cut hp).le)]; ring)
    rw [e]
    refine (SFT.Fredholm.norm_mulF_le (ℓ + m) h1 h2 _).trans ?_
    have h4 : ‖blk v.1 a‖ ≤ ‖v‖ := (norm_le_pi_norm v.1.1 a).trans (norm_fst_le v.1)
    have h5 : C a ≤ ∑ a, |C a| := (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |C a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h5 (by positivity)) h4 (norm_nonneg _) (by positivity)
  have hB : 0 ≤ 4 ^ (ℓ + m) * (∑ a, |C a|) * ‖v‖ := by positivity
  refine max_le ((pi_norm_le_iff_of_nonneg hB).2 hblk) ((pi_norm_le_iff_of_nonneg hB).2 fun x => ?_)
  have := (hrep w hw).2 x
  change ‖cst w.1 x‖ ≤ _
  rw [this, norm_zero]; exact hB

/-- The same for maps with values in finite-dimensional spaces. -/
theorem StrongCoeff.exists_bound {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {Λ : ℝ → X.S → F →L[ℝ] G} (h : StrongCoeff W φ Λ) (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) (t₀ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝 t₀, ∀ (v : (W.free.sp F ℓ hℓ) m) (w : (W.free.sp G ℓ hℓ) m),
      (∀ y ∉ W.pts, W.free.ev G hℓ m y w = Λ t y (W.free.ev F hℓ m y v)) → ‖w‖ ≤ C * ‖v‖ := by
  have hp := EndSystem.free_pts W
  have h1 : ∀ i j, StrongCoeff W.free φ fun t y => p1wiCo G i (Λ t y (Module.finBasis ℝ F j)) := fun i j => by
    have h2 := h.clm hφ ((p1wiCo G i).comp (ContinuousLinearMap.apply ℝ G (Module.finBasis ℝ F j)))
    exact ⟨by rw [hp]; exact h2.smooth, by rw [hp]; exact h2.bdd⟩
  choose C h0 hC using fun i j => (h1 i j).exists_bound_spR (by rw [hp]; exact hφ) hℓ m t₀
  have hS : 0 ≤ ∑ i, ∑ j, C i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 i j
  refine ⟨∑ i, ∑ j, C i j, hS, ?_⟩
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (hC i)] with t ht v w hvw
  have hv0 : ∀ x ∈ W.free.pts, ∀ j, EndSystem.evR hℓ m x (v j) = 0 := fun x hx j => by
    rw [← EndSystem.coord_ev, (EndSystem.mem_free.1 (EndSystem.ev_mem v)).1 x (hp ▸ hx), map_zero]
  have hw0 : ∀ x ∈ W.free.pts, ∀ j, EndSystem.evR hℓ m x (w j) = 0 := fun x hx j => by
    rw [← EndSystem.coord_ev, (EndSystem.mem_free.1 (EndSystem.ev_mem w)).1 x (hp ▸ hx), map_zero]
  -- the products
  have h3 : ∀ i j, ∃ u : (W.free.spR ℓ hℓ) m, ∀ y, EndSystem.evR hℓ m y u = p1wiCo G i (Λ t y (Module.finBasis ℝ F j)) * EndSystem.evR hℓ m y (v j) := fun i j => by
    have h5 := (((h1 i j).isCoeff (by rw [hp]; exact hφ) t).clm (ContinuousLinearMap.mul ℝ ℝ))
    have h6 : (fun y => ContinuousLinearMap.mul ℝ ℝ (p1wiCo G i (Λ t y (Module.finBasis ℝ F j))) (EndSystem.evR hℓ m y (v j))) ∈ W.free.maps ℝ ℓ hℓ m :=
      EndSystem.IsCoeff.mul_mem (W := W) (A := fun y => ContinuousLinearMap.mul ℝ ℝ (p1wiCo G i (Λ t y (Module.finBasis ℝ F j))))
        ⟨by rw [← hp]; exact h5.smooth, by rw [← hp]; exact h5.bdd⟩ (EndSystem.evR_mem _ (v j))
    exact EndSystem.exists_evR _ h6
  choose u hu using h3
  have h4 : ∀ i, w i = ∑ j, u i j := fun i => EndSystem.evR_injective _ fun y => by
    rw [map_sum]
    simp only [hu]
    by_cases hy : y ∈ W.free.pts
    · rw [hw0 y hy]; simp only [hv0 y hy, mul_zero, Finset.sum_const_zero]
    · rw [← EndSystem.coord_ev, hvw y (hp ▸ hy), EndSystem.ev_apply, map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [h4 i]
  calc ‖∑ j, u i j‖ ≤ ∑ j, ‖u i j‖ := norm_sum_le _ _
    _ ≤ ∑ j, C i j * ‖v‖ := Finset.sum_le_sum fun j _ => (ht i j (v j) (u i j) (fun x hx => hv0 x hx j) (fun x hx => by rw [hu, hv0 x hx, mul_zero]) fun y _ => hu i j y).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (h0 i j))
    _ = (∑ j, C i j) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i, ∑ j, C i j) * ‖v‖ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, C i j) (fun i _ => Finset.sum_nonneg fun j _ => h0 i j) (Finset.mem_univ i)) (norm_nonneg _)

end Coeff

/-! ## 5. Maps in polar coordinates -/

section Read
variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ψ : OpenPartialHomeomorph X.S ℂ} {x : X.S} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {b : ℝ → ℝ} {a : ℝ}

/-- The values `b(s) f(σ(s, t))` on the cylinder. -/
def mapVal (ψ : OpenPartialHomeomorph X.S ℂ) (b : ℝ → ℝ) (f : X.S → F) (p : ℝ × ℝ) : F := b p.1 • f (X.polar ψ p)

lemma mapVal_add_one (ψ : OpenPartialHomeomorph X.S ℂ) (b : ℝ → ℝ) (f : X.S → F) (s t : ℝ) : mapVal ψ b f (s, t + 1) = mapVal ψ b f (s, t) := by
  simp only [mapVal, NodedSurface.polar_add_one]

include hℓ in
/-- The values are of the class of `W`. -/
theorem exists_H_map (h : IsReadCut W ψ x δ b a) {f : X.S → F} {m : ℕ} (hf : f ∈ W.free.maps F ℓ hℓ m) (L : F →L[ℝ] ℝ) :
    ∃ u : H (ℓ + m) (Neck.δ_nonneg δ h0 hmono m), evC (hℓ.trans (Nat.le_add_right ℓ m)) u = fun p => L (mapVal ψ b f p) := by
  have h2 : 2 ≤ ℓ + m := hℓ.trans (Nat.le_add_right ℓ m)
  refine exists_H_of_end h2 (fun s t => by rw [mapVal_add_one]) (fun p => ?_) (a := a) (fun p hp => by rw [mapVal, h.zero _ hp, zero_smul, map_zero]) ?_
  · by_cases hp : p.1 ∈ tsupport b
    · have ha : a ≤ p.1 := by
        by_contra hlt
        exact (notMem_tsupport_iff_eventuallyEq.2 (by
          filter_upwards [gt_mem_nhds (not_le.1 hlt)] with s hs using h.zero s hs.le)) hp
      obtain ⟨h3, h4⟩ := h.mem p ha hp
      have h5 := NodedSurface.polar_of_hloc h.hol h3 (NodedSurface.hloc_clm ((EndSystem.mem_free.1 hf).2.2 _ h4) L)
      refine (h5.smul (h := fun q : ℝ × ℝ => b q.1) (Eventually.of_forall fun q => h.smooth.contDiffAt.comp q contDiffAt_fst)).congr (Eventually.of_forall fun q => ?_)
      simp only [mapVal, map_smul]
    · refine (sobInvAt_const saGL (0 : ℝ) p).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually ((isClosed_tsupport b).isOpen_compl.mem_nhds hp)] with q hq
      rw [mapVal, image_eq_zero_of_notMem_tsupport hq, zero_smul, map_zero]
  · rcases h.end_ with ⟨C, hC⟩ | ⟨hc, hw, C, hC⟩
    · refine (EndSystem.p1WiEnd_zero (F := ℝ) (Neck.δ_nonneg δ h0 hmono m)).congr (s₁ := C) fun p hp => ?_
      rw [mapVal, hC _ hp, zero_smul, map_zero]
    · have h3 : EndClass (ℓ + m) (W.w m x) (fun p => L (f (X.polar ψ p))) 0 := by
        have h6 := EndSystem.free_end hf hc h.hol
        have h7 : EndClass (ℓ + m) (W.w m x) (fun p => f (X.polar ψ p)) 0 := by rw [EndClass]; simpa only [sub_zero] using h6
        simpa only [map_zero] using h7.clm L
      have h4 := h3.mono_weight (Neck.δ_nonneg δ h0 hmono m) (hw m)
      rw [EndClass] at h4
      refine P1WiEnd.congr h4 (s₁ := C) fun p hp => ?_
      rw [mapVal, hC _ hp, one_smul, sub_zero]

/-- The values are sc-operators into the functions on the cylinder. -/
theorem exists_op_map (h : IsReadCut W ψ x δ b a) (L : F →L[ℝ] ℝ) : ∃ T : ScOperator (W.free.sp F ℓ hℓ) (Neck.Zs δ h0 hmono ℓ),
    ∀ (v : (W.free.sp F ℓ hℓ) 0) p, evC (k := ℓ + 0) hℓ (T 0 v) p = L (mapVal ψ b (fun y => W.free.ev F hℓ 0 y v) p) := by
  obtain ⟨T, hT⟩ := exists_scOperator_of_functionals (E := W.free.sp F ℓ hℓ) (E' := Neck.Zs δ h0 hmono ℓ)
    (Λ := fun p : ℝ × ℝ => evL (k := ℓ + 0) (hd := Neck.δ_nonneg δ h0 hmono 0) hℓ p) (fun v hv => evC_injective (k := ℓ + 0) hℓ (funext fun p => (hv p).trans (map_zero (evL _ p)).symm))
    (fun p => b p.1 • (L ∘L W.free.ev F hℓ 0 (X.polar ψ p))) fun m v => by
      obtain ⟨u, hu⟩ := exists_H_map hℓ h (h0 := h0) (hmono := hmono) (EndSystem.ev_mem v) L
      refine ⟨u, fun p => ?_⟩
      have h1 : evC (k := ℓ + 0) hℓ ((Neck.scCylOff ℓ δ h0 hmono).toBase m u) = evC (hℓ.trans (Nat.le_add_right ℓ m)) u := evC_congr_val _ _ (Neck.val_toBaseOff ℓ δ h0 hmono m u)
      refine (congrFun h1 p).trans ((congrFun hu p).trans ?_)
      simp only [mapVal, map_smul, _root_.smul_apply, ContinuousLinearMap.comp_apply, EndSystem.ev_toBase]
  exact ⟨T, fun v p => (hT v p).trans (by simp only [mapVal, map_smul, _root_.smul_apply, ContinuousLinearMap.comp_apply])⟩

variable {Z : ScBanach} {O : Set (Z 0)} {u : Z 0 → (W.free.sp F ℓ hℓ) 0}

/-- **The values of an sc-smooth family of maps are an sc-smooth family on the cylinder.** -/
theorem isScCyl_map (h : IsReadCut W ψ x δ b a) (hO : IsScDomain Z O) (hu : IsScSmooth O u) :
    IsScCyl δ h0 hmono ℓ O fun z => mapVal ψ b fun y => W.free.ev F hℓ 0 y (u z) := fun L => by
  obtain ⟨T, hT⟩ := exists_op_map hℓ h (h0 := h0) (hmono := hmono) L
  refine ⟨fun z => T 0 (u z), IsScSmooth.comp hO (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hu (mapsTo_univ _ _), fun z _ => ?_⟩
  filter_upwards [evC_ae (k := ℓ + 0) hℓ (T 0 (u z))] with p hp
  exact hp.trans (hT _ p)

/-- The values are continuous. -/
theorem continuous_mapVal (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (h : IsReadCut W ψ x δ b a) (v : (W.free.sp F ℓ hℓ) 0) : Continuous (mapVal ψ b fun y => W.free.ev F hℓ 0 y v) := by
  have h1 : ∀ i, Continuous fun p => p1wiCo F i (mapVal ψ b (fun y => W.free.ev F hℓ 0 y v) p) := fun i => by
    obtain ⟨w, hw⟩ := exists_H_map hℓ h (h0 := h0) (hmono := hmono) (EndSystem.ev_mem v) (p1wiCo F i)
    rw [← hw]; exact continuous_evC _ w
  have h2 : (mapVal ψ b fun y => W.free.ev F hℓ 0 y v) = fun p => ∑ i, p1wiCo F i (mapVal ψ b (fun y => W.free.ev F hℓ 0 y v) p) • Module.finBasis ℝ F i := funext fun p => (p1wiCo_sum _).symm
  rw [h2]
  exact continuous_finsetSum _ fun i _ => (h1 i).smul continuous_const

/-- **The rotation by a smooth function of the parameter.** -/
theorem isScCyl_rotate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (hO : IsScDomain Z O) {G : Z 0 → ℝ × ℝ → V} (hG : IsScCyl δ h0 hmono ℓ O G)
    (hper : ∀ z ∈ O, ∀ s t, G z (s, t + 1) = G z (s, t)) {θ : Z 0 → ℝ} (hθ : IsScSmooth (F := ScBanach.const ℝ) O θ) :
    IsScCyl δ h0 hmono ℓ O fun z p => G z (p.1, p.2 + θ z) := by
  have e : ∀ p : ℝ, (fun x : ℝ × ℝ => c51_nf (fun τ : ℝ => ((0, τ) : ℝ × ℝ)) (fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ × ℝ)) (p, x)) = fun x => x + (0, p) := fun p => funext fun x => add_zero _
  have hNF : c51_NormalForm (univ : Set ℝ) (fun τ => ((0, τ) : ℝ × ℝ)) (fun _ => (0 : ℝ × ℝ)) := by
    refine ⟨isOpen_univ, contDiff_const.prodMk contDiff_id, contDiff_const, fun _ _ _ => rfl, c51_Bdd.const _ _, fun p₀ _ ε hε => ⟨0, Eventually.of_forall fun p x _ => ?_⟩, fun p _ => ?_, fun p _ x => ?_⟩
    · simpa using hε.le
    · rw [e]
      exact fun x y k hk => ⟨k, by
        have h1 := congrArg Prod.fst hk
        have h2 := congrArg Prod.snd hk
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2
        ext
        · simpa using h1
        · simp only [Prod.snd_add]; linarith⟩
    · rw [e, fderiv_add_const, fderiv_fun_id]
      change LinearMap.det (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ≠ 0
      rw [LinearMap.det_id]; exact one_ne_zero
  refine (hG.compCyl hO hper (P := ℝ) hθ (fun _ _ => mem_univ _) hNF.mapHyp).congr fun z _ => funext fun p => ?_
  rw [c51_nf, add_zero]
  exact congrArg (G z) (Prod.ext (add_zero _) rfl)

/-- **The family `(x, v) ↦ v(e_θ(x)(y))` near a point off `W`.** -/
theorem scFormAt_map {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (hO : IsOpen O) {x₀ : Z 0} (hx₀ : x₀ ∈ O) (hu : IsScSmooth O u)
    {θ : Z 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) O θ) {G : P × ℂ → X.S} {z₀ : ℂ} (hW : G (θ x₀, z₀) ∉ W.pts)
    (hG : ∀ᶠ q in 𝓝 (θ x₀, z₀), ContMDiffAt 𝓘(ℝ, P × ℂ) 𝓘(ℝ, E2) ∞ G q) (hi : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => G (θ x₀, z)) z₀)) :
    ScFormAt ℓ δ h0 hmono (fun x z => W.free.ev F hℓ 0 (G (θ x, z)) (u x)) x₀ z₀ := by
  have hd := isScDomain_open (X := Z) hO
  set y₀ := G (θ x₀, z₀) with hy₀
  obtain ⟨ψ, x₁, hψ, ht, hs, hys, hyv⟩ := NodedSurface.exists_shifted_chart y₀ (EndSystem.eventually_notMem hW)
  set z₁ : ℂ := ψ y₀ with hz₁
  have hn₀ : ‖z₁‖ = Real.exp (-3 * Real.pi) := by rw [hyv, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpi := Real.pi_pos
  have hne : z₁ ≠ 0 := norm_pos_iff.1 (by rw [hn₀]; exact Real.exp_pos _)
  let b : ℝ → ℝ := fun s => Real.smoothTransition s * Real.smoothTransition (3 - s)
  have hb1 : ∀ s, 1 ≤ s → s ≤ 2 → b s = 1 := fun s h1 h2 => by
    simp only [b]; rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have hread : IsReadCut W ψ x₁ δ b 0 := by
    refine ⟨hψ, Real.smoothTransition.contDiff.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)), fun s h1 => ?_, fun p hp _ => ?_, Or.inl ⟨3, fun s h1 => ?_⟩⟩
    · simp only [b]; rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
    · have h1 : expPolar p ∈ ψ.target := ht (mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith)))
      exact ⟨h1, hs (ψ.map_target h1)⟩
    · simp only [b]; rw [Real.smoothTransition.zero_of_nonpos (x := 3 - s) (by linarith), mul_zero]
  have hC := isScCyl_map hℓ hread (h0 := h0) (hmono := hmono) hd hu
  have hz₁t : z₁ ∈ ψ.target := ψ.map_source hys
  have hnear : ∀ᶠ w in 𝓝 z₁, w ∈ ψ.target ∧ Real.exp (-2 * Real.pi * 2) < ‖w‖ ∧ ‖w‖ < Real.exp (-2 * Real.pi * 1) := by
    have h1 : ∀ᶠ w in 𝓝 z₁, Real.exp (-2 * Real.pi * 2) < ‖w‖ := continuous_norm.continuousAt.eventually (lt_mem_nhds (by change _ < ‖z₁‖; rw [hn₀]; exact Real.exp_lt_exp.2 (by nlinarith)))
    have h2 : ∀ᶠ w in 𝓝 z₁, ‖w‖ < Real.exp (-2 * Real.pi * 1) := continuous_norm.continuousAt.eventually (gt_mem_nhds (by change ‖z₁‖ < _; rw [hn₀]; exact Real.exp_lt_exp.2 (by nlinarith)))
    filter_upwards [ψ.open_target.mem_nhds hz₁t, h1, h2] with w a1 a3 a4 using ⟨a1, a3, a4⟩
  have h1 : ScFormAt ℓ δ h0 hmono (fun x w => W.free.ev F hℓ 0 (ψ.symm w) (u x)) x₀ z₁ := by
    refine scFormAt_of_isScCyl hO hC (fun x _ s t => mapVal_add_one _ _ _ _ _) hx₀ hne ?_
    filter_upwards [(continuousAt_snd (p := (x₀, z₁))).eventually hnear] with q hq p hp
    have h2 := hq.2
    rw [← hp, GWMemoir.norm_expPolar] at h2
    have h3 := Real.exp_lt_exp.1 h2.1
    have h4 := Real.exp_lt_exp.1 h2.2
    rw [mapVal, hb1 p.1 (by nlinarith) (by nlinarith), one_smul, ← hp]; rfl
  have hGc : ContinuousAt G (θ x₀, z₀) := hG.self_of_nhds.continuousAt
  have hin : ∀ᶠ q in 𝓝 (θ x₀, z₀), G q ∈ ψ.source := hGc.eventually (ψ.open_source.mem_nhds hys)
  have hz : ∀ᶠ q in 𝓝 (θ x₀, z₀), ContDiffAt ℝ ∞ (fun q => ψ (G q)) q := by
    filter_upwards [hG, hin] with q h2 h3
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := ψ) q (hψ.smooth _ h3) h2)
  have h2 := h1.comp hO hx₀ hθ (G := fun q => ψ (G q)) hz rfl (by
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => G (θ x₀, z)) z₀ :=
      (ContMDiffAt.comp (g := G) (f := fun z : ℂ => (θ x₀, z)) z₀ hG.self_of_nhds (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id))).mdifferentiableAt (by simp)
    have h4 := (hψ.hasMFDerivAt hys).comp z₀ h3.hasMFDerivAt
    let B : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => G (θ x₀, z)) z₀
    have h5 : HasFDerivAt (ψ ∘ fun z => G (θ x₀, z)) ((X.dφ ψ y₀).comp B) z₀ :=
      hasMFDerivAt_iff_hasFDerivAt.1 h4
    have h6 : fderiv ℝ (fun z => ψ (G (θ x₀, z))) z₀ = _ := h5.fderiv
    rw [h6]
    refine Injective.comp (g := X.dφ ψ y₀) (fun v w hvw => ?_) hi
    rw [← hψ.vec_dφ hys v, ← hψ.vec_dφ hys w, hvw])
  refine h2.congr ?_
  have hθc : ContinuousAt θ x₀ := (continuousOn_of_isScSmooth hθ).continuousAt (hO.mem_nhds hx₀)
  have h3 : Tendsto (fun q : Z 0 × ℂ => (θ q.1, q.2)) (𝓝 (x₀, z₀)) (𝓝 (θ x₀, z₀)) := (hθc.comp continuousAt_fst).prodMk continuousAt_snd
  filter_upwards [h3.eventually hin] with q hq
  rw [ψ.left_inv hq]
end Read

/-! ## 6. Substitutions -/

section Shift
variable {X : NodedSurface} {W : EndSystem X} {φ : X.S → OpenPartialHomeomorph X.S ℂ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable (W φ) in
/-- **A family of substitutions**: diffeomorphisms `e_t`, smooth in `(t, y)` with their inverses `e'_t`, which fix the points of `W` and are the rotation by `ϑ(t)` in the polar coordinates of `φ x` near `x ∈ W`. -/
structure StrongSubst (e e' : ℝ → X.S → X.S) : Prop where
  chart : ∀ x ∈ W.pts, X.IsHolChart (φ x) x
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ fun q : ℝ × X.S => e q.1 q.2
  smooth' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ fun q : ℝ × X.S => e' q.1 q.2
  left : ∀ t y, e' t (e t y) = y
  right : ∀ t y, e t (e' t y) = y
  fix : ∀ t, ∀ x ∈ W.pts, e t x = x
  rot : ∀ t₀, ∀ x ∈ W.pts, ∃ (ϑ : ℝ → ℝ) (s₀ : ℝ), ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ϑ t ∧ ∀ p : ℝ × ℝ, s₀ ≤ p.1 → e t (X.polar (φ x) p) = X.polar (φ x) (p.1, p.2 + ϑ t)

variable {e e' : ℝ → X.S → X.S}

/-- Points off `W` stay off `W`. -/
lemma StrongSubst.notMem (he : StrongSubst W φ e e') (t : ℝ) {y : X.S} (hy : y ∉ W.pts) : e t y ∉ W.pts := fun h => hy (by
  have h1 : e t y = y := by
    have h2 := congrArg (e' t) (he.fix t _ h)
    rwa [he.left, he.left] at h2
  rwa [h1] at h)

/-- A small disc at a point in which the polar coordinates are those of a given chart, translated in `s`. -/
lemma exists_disk_translate {κ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hκ : X.IsHolChart κ x) : ∃ (ψ : OpenPartialHomeomorph X.S ℂ) (σ : ℝ), W.IsDisk ψ x ∧
    ∀ p : ℝ × ℝ, X.polar ψ p = X.polar κ (p.1 + σ, p.2) := by
  have hne : Nonempty X.S := ⟨x⟩
  have hU : (W.pts \ {x})ᶜ ∈ 𝓝 x := (W.finite_pts.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨κ', h1, h2, h3, hsym⟩ : ∃ κ' : OpenPartialHomeomorph X.conn.S ℂ, x ∈ κ'.source ∧ κ' x = 0 ∧ P1soHolChart X.conn κ' ∧ ∀ z, κ'.symm z = κ.symm z :=
    ⟨κ, hκ.1, hκ.2.1, hκ.holChart, fun _ => rfl⟩
  obtain ⟨r, hr, h4⟩ := exists_scaled (X := X.conn) h1 h2 hU
  refine ⟨scaledChart (X := X.conn) κ' r hr (interior (W.pts \ {x})ᶜ) isOpen_interior, -Real.log r / (2 * Real.pi),
    ⟨(isHol_scaledChart (X := X.conn) h3).isHolChart ?_ ?_, (closedBall_subset_closedBall one_le_two).trans (h4 r hr le_rfl), fun y hy hys _ => ?_⟩, fun p => ?_⟩
  · rw [scaledChart_source]; exact ⟨h1, mem_interior_iff_mem_nhds.2 hU⟩
  · exact (scaledChart_apply (X := X.conn) x).trans (by rw [h2, smul_zero])
  · rw [scaledChart_source] at hys
    by_contra hcon
    exact interior_subset hys.2 ⟨hy, hcon⟩
  · refine ((scaledChart_symm (X := X.conn) (expPolar p)).trans (hsym _)).trans (congrArg κ.symm ?_)
    have h6 : r = Real.exp (Real.log r) := (Real.exp_log hr).symm
    rw [Complex.real_smul, expPolar, expPolar]
    nth_rewrite 1 [h6]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring

/-- **`(t, v) ↦ v ∘ e_t` is sc-smooth**, for maps `v` which vanish at the points of `W`. -/
theorem StrongSubst.exists_shift (he : StrongSubst W φ e e') {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (t₀ : ℝ) :
    ∃ (N : Set ℝ) (A : ℝ → (W.free.sp F ℓ hℓ) 0 →L[ℝ] (W.free.sp F ℓ hℓ) 0), IsOpen N ∧ t₀ ∈ N ∧
      IsScSmooth (E := (ScBanach.const ℝ).prod (W.free.sp F ℓ hℓ)) (F := W.free.sp F ℓ hℓ) (N ×ˢ univ) (fun p => A p.1 p.2) ∧
      ∀ t ∈ N, ∀ v y, W.free.ev F hℓ 0 y (A t v) = W.free.ev F hℓ 0 (e t y) v := by
  classical
  have hp := EndSystem.free_pts W
  have : Finite W.pts := W.finite_pts
  choose ϑ s₀ hrot using fun x : W.pts => he.rot t₀ x.1 x.2
  obtain ⟨N₀, hN₀, hN₀o, htN⟩ := _root_.eventually_nhds_iff.1 (Filter.eventually_all.2 hrot)
  let E := W.free.sp F ℓ hℓ
  let Z : ScBanach := (ScBanach.const ℝ).prod E
  let O : Set (Z 0) := N₀ ×ˢ (univ : Set (E 0))
  have hO : IsOpen O := hN₀o.prod isOpen_univ
  have hd := isScDomain_open (X := Z) hO
  have hx₀ : ((t₀, 0) : Z 0) ∈ O := ⟨htN, mem_univ _⟩
  have hθ : IsScSmooth (E := Z) (F := ScBanach.const ℝ) O fun q => q.1 := ((ScBanach.const ℝ).prodFstOp E).isScSmooth hd
  have hu : IsScSmooth (E := Z) (F := E) O fun q => q.2 := ((ScBanach.const ℝ).prodSndOp E).isScSmooth hd
  let f : Z 0 → X.S → F := fun q y => W.free.ev F hℓ 0 (e q.1 y) q.2
  have hv0 : ∀ (v : E 0), ∀ x ∈ W.pts, W.free.ev F hℓ 0 x v = 0 := fun v x hx => (EndSystem.mem_free.1 (EndSystem.ev_mem v)).1 x hx
  have het : ∀ t, Continuous (e t) := fun t => he.smooth.continuous.comp (Continuous.prodMk_right t)
  have h0 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) := by simp
  have hmono : StrictMono fun m : ℕ => (m : ℝ) := Nat.strictMono_cast
  obtain ⟨O₁, hO₁, hx₁, -, u, hus, huv⟩ := W.free.exists_isScSmooth_of_local hℓ (δ := fun m : ℕ => (m : ℝ)) (h0 := h0) (hmono := hmono) (Z := Z) (f := f) hO hx₀
    (fun c κ hκ z hz hzW => by
      rw [hp] at hzW
      have hG : ∀ t : ℝ, ∀ᶠ q in 𝓝 ((t, z) : ℝ × ℂ), ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E2) ∞ (fun q : ℝ × ℂ => e q.1 (κ.symm q.2)) q := fun t => by
        filter_upwards [(continuousAt_snd (p := (t, z))).eventually (κ.open_target.mem_nhds hz)] with q hq
        refine ContMDiffAt.comp (g := fun q : ℝ × X.S => e q.1 q.2) (f := fun q : ℝ × ℂ => (q.1, κ.symm q.2)) q he.smooth.contMDiffAt (ContMDiffAt.prodMk contDiff_fst.contMDiff.contMDiffAt ?_)
        exact ContMDiffAt.comp (g := κ.symm) (f := Prod.snd) q (hκ.smooth_symm _ hq) contDiff_snd.contMDiff.contMDiffAt
      refine scFormAt_map hℓ (P := ℝ) (G := fun q => e q.1 (κ.symm q.2)) hO hx₀ hu hθ (he.notMem _ hzW) (hG t₀) ?_
      -- the left inverse
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => e t₀ (κ.symm z)) z :=
        (ContMDiffAt.comp (g := fun q : ℝ × ℂ => e q.1 (κ.symm q.2)) (f := fun z : ℂ => (t₀, z)) z (hG t₀).self_of_nhds (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id))).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => κ (e' t₀ y)) (e t₀ (κ.symm z)) := by
        have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (e' t₀) (e t₀ (κ.symm z)) :=
          ContMDiffAt.comp (g := fun q : ℝ × X.S => e' q.1 q.2) (f := fun y => (t₀, y)) _ he.smooth'.contMDiffAt (contMDiffAt_const.prodMk contMDiffAt_id)
        exact (ContMDiffAt.comp (g := κ) (f := e' t₀) _ (hκ.smooth _ (by rw [he.left]; exact κ.map_target hz)) h3).mdifferentiableAt (by simp)
      have h3 := h2.hasMFDerivAt.comp z h1.hasMFDerivAt
      have h4 : ((fun y => κ (e' t₀ y)) ∘ fun z => e t₀ (κ.symm z)) =ᶠ[𝓝 z] id := by
        filter_upwards [κ.open_target.mem_nhds hz] with w hw
        simp only [comp_apply, he.left, κ.right_inv hw, id]
      have h5 := hasMFDerivAt_unique (h3.congr_of_eventuallyEq h4.symm) (hasMFDerivAt_id z)
      exact Function.LeftInverse.injective (g := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => κ (e' t₀ y)) (e t₀ (κ.symm z))) fun v => congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h5)
    (fun y _ => Eventually.of_forall fun q => ((EndSystem.mem_maps.1 (EndSystem.ev_mem q.1.2)).1.comp (het _)).continuousAt)
    (fun q _ y hy => by
      have hy' : y ∈ W.pts := hy
      simp only [f]; rw [he.fix _ _ hy', hv0 _ _ hy'])
    (fun q _ y y' h => absurd h (notMem_empty _))
    (fun z hz => (isScSmooth_const_val hd (0 : F)).congr hd fun q _ => by
      simp only [f]; rw [he.fix _ _ (hp ▸ hz), hv0 _ _ (hp ▸ hz)])
    (fun z hz => by
      have hz' : z ∈ W.pts := hp ▸ hz
      obtain ⟨ψ, σ, hψ, hpol⟩ := exists_disk_translate (W := W) (he.chart z hz')
      set x : W.pts := ⟨z, hz'⟩
      let a : ℝ := max 0 (s₀ x - σ)
      let b : ℝ → ℝ := fun s => Real.smoothTransition (s - a)
      have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
      have hb1 : ∀ s, a + 1 ≤ s → b s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by linarith)
      have ha : 0 ≤ a := le_max_left _ _
      have hread : IsReadCut W ψ z (fun m => W.w m z) b a := by
        refine ⟨hψ.hol, hb, fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith), fun p hp _ => ?_, Or.inr ⟨hz', fun _ => le_rfl, a + 1, hb1⟩⟩
        have h1 : expPolar p ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))
        have h2 := hψ.target h1
        refine ⟨h2, fun h3 => ?_⟩
        have h4 : ψ (X.polar ψ p) = expPolar p := ψ.right_inv h2
        have h5 := hψ.sep _ h3 (ψ.map_target h2) (by rw [h4]; exact mem_closedBall_zero_iff.1 h1)
        rw [h5, hψ.hol.2.1] at h4
        exact expPolar_ne_zero p h4.symm
      have hϑ : IsScSmooth (E := Z) (F := ScBanach.const ℝ) O fun q => ϑ x q.1 := by
        refine isScSmooth_of_contDiffOn (𝓔 := Z) hO fun m => ?_
        intro q hq
        have hq' : ((ScBanach.const ℝ).toBase m q.1) ∈ N₀ := by
          have := (show Z.toBase m q ∈ O from hq)
          rw [show Z.toBase m q = _ from ScBanach.prod_toBase _ _ m q] at this
          exact this.1
        rw [ScBanach.const_toBase] at hq'
        have h6 : (fun v : Z m => ϑ x (Z.toBase m v).1) = fun v : Z m => ϑ x ((v : ℝ × E m).1) := funext fun v => by
          rw [show Z.toBase m v = _ from ScBanach.prod_toBase _ _ m v]; exact congrArg (ϑ x) (ScBanach.const_toBase ℝ m _)
        rw [h6]
        exact (((hN₀ _ hq' x).1.of_le (by exact_mod_cast le_top)).comp q (contDiffAt_fst (𝕜 := ℝ) (E := ℝ) (F := E m) (p := q))).contDiffWithinAt
      refine ⟨ψ, a + 1, fun q p => mapVal ψ b (fun y => W.free.ev F hℓ 0 y q.2) (p.1, p.2 + ϑ x q.1), hψ.free, by linarith,
        isScCyl_rotate hd (isScCyl_map hℓ hread (h0 := W.w_nonneg 0 z) (hmono := W.mono z) hd hu) (fun q _ s t => mapVal_add_one _ _ _ _ _) hϑ, fun q hq => ⟨⟨?_, fun s t => ?_⟩, fun p hp => ?_⟩⟩
      · exact (continuous_mapVal hℓ (W.w_nonneg 0 z) (W.mono z) hread q.2).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
      · have := mapVal_add_one ψ b (fun y => W.free.ev F hℓ 0 y q.2) s (t + ϑ x q.1)
        simp only
        rw [← this]; congr 2; ring
      · have h7 : a ≤ p.1 := by linarith
        simp only [f, mapVal]
        rw [hb1 _ hp, one_smul, he.fix _ _ hz', hv0 _ _ hz', sub_zero, hpol, hpol, (hN₀ q.1 hq.1 x).2 _ (by linarith [le_max_right 0 (s₀ x - σ)])])
  let L : ℝ → E 0 →ₗ[ℝ] X.S → F := fun t => { toFun := fun v y => W.free.ev F hℓ 0 (e t y) v, map_add' := fun v w => funext fun y => map_add _ _ _, map_smul' := fun c v => funext fun y => map_smul _ _ _ }
  let j : E 0 →ₗ[ℝ] X.S → F := { toFun := fun v y => W.free.ev F hℓ 0 y v, map_add' := fun v w => funext fun y => map_add _ _ _, map_smul' := fun c v => funext fun y => map_smul _ _ _ }
  obtain ⟨N, A, h1, h2, h3, h4⟩ := exists_linear (P := ScBanach.const ℝ) (E := E) (F := E) (t₀ := t₀) j (fun v w h => EndSystem.ev_injective fun y => congrFun h y) L hO₁ hx₁ hus fun q hq => funext fun y => huv q hq y
  exact ⟨N, A, h1, h2, h3, fun t ht v y => congrFun (h4 t ht v) y⟩

/-- **The substitution is bounded on every level, uniformly for `t` near `t₀`.** -/
theorem StrongSubst.exists_bound (he : StrongSubst W φ e e') {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) (t₀ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝 t₀, ∀ v : (W.free.sp F ℓ hℓ) m, ∃ w : (W.free.sp F ℓ hℓ) m, (∀ y, W.free.ev F hℓ m y w = W.free.ev F hℓ m (e t y) v) ∧ ‖w‖ ≤ C * ‖v‖ := by
  obtain ⟨N, A, hN, ht₀, hA, hv⟩ := he.exists_shift (F := F) hℓ t₀
  let E := W.free.sp F ℓ hℓ
  let Z : ScBanach := (ScBanach.const ℝ).prod E
  let f : Z 0 → E 0 := fun p => A p.1 p.2
  have h0 : IsSc0 Z E (N ×ˢ univ) f := hA.isSc1.isSc0
  have hb : ∀ q : Z m, Z.toBase m q = ((q.1, E.toBase m q.2) : ℝ × E 0) := fun q => (ScBanach.prod_toBase (ScBanach.const ℝ) E m q).trans (Prod.ext (ScBanach.const_toBase ℝ m _) rfl)
  have hin : ∀ q : Z m, (show ℝ from q.1) ∈ N → q ∈ Z.lvlSet (N ×ˢ univ) m := fun q hq => by
    rw [ScBanach.mem_lvlSet, hb]; exact ⟨hq, mem_univ _⟩
  have hf : ∀ q : Z m, (show ℝ from q.1) ∈ N → ∀ y, W.free.ev F hℓ m y (levelMap f m q) = W.free.ev F hℓ m (e q.1 y) q.2 := fun q hq y => by
    rw [← EndSystem.ev_toBase, h0.toBase_levelMap (hin q hq), hb, hv _ hq]
    exact EndSystem.ev_toBase _ _
  have hz : levelMap f m ((t₀, 0) : ℝ × E m) = 0 := EndSystem.ev_injective fun y => by rw [hf (t₀, 0) ht₀, map_zero, map_zero]
  have hc : ContinuousAt (levelMap f m) ((t₀, 0) : ℝ × E m) := by
    refine ContinuousOn.continuousAt (h0.continuousOn m) ?_
    exact mem_of_superset ((hN.preimage continuous_fst).mem_nhds (show ((t₀, 0) : ℝ × E m) ∈ Prod.fst ⁻¹' N from ht₀)) fun q hq => hin q hq
  have h1 : ∀ᶠ q : ℝ × E m in 𝓝 (t₀, 0), ‖levelMap f m q‖ < 1 := by
    have := hc.norm.eventually (gt_mem_nhds (show ‖levelMap f m ((t₀, 0) : ℝ × E m)‖ < 1 by rw [hz, norm_zero]; exact one_pos))
    exact this
  obtain ⟨O, hO, M, hM, hOM⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.1 hM
  refine ⟨2 / ε, by positivity, ?_⟩
  filter_upwards [hO, hN.mem_nhds ht₀] with t h2 h3 v
  by_cases hv0 : v = 0
  · subst hv0
    exact ⟨0, fun y => by rw [map_zero, map_zero], by simp⟩
  have hv1 : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set r : ℝ := ε / (2 * ‖v‖)
  have hr : 0 < r := by positivity
  have h4 : r • v ∈ ball (0 : E m) ε := mem_ball_zero_iff.2 (by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    have : r * ‖v‖ = ε / 2 := by simp only [r]; field_simp
    linarith)
  have h5 : ‖levelMap f m ((t, r • v) : ℝ × E m)‖ < 1 := hOM (Set.mk_mem_prod h2 (hεM h4))
  refine ⟨r⁻¹ • levelMap f m ((t, r • v) : ℝ × E m), fun y => ?_, ?_⟩
  · rw [map_smul, hf ((t, r • v) : ℝ × E m) h3]
    change r⁻¹ • W.free.ev F hℓ m (e t y) (r • v) = _
    rw [map_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    calc r⁻¹ * ‖levelMap f m ((t, r • v) : ℝ × E m)‖ ≤ r⁻¹ * 1 := mul_le_mul_of_nonneg_left h5.le (by positivity)
      _ = 2 / ε * ‖v‖ := by simp only [r]; field_simp

/-- The constant family is a family of substitutions. -/
theorem strongSubst_id (h : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) : StrongSubst W φ (fun _ y => y) fun _ y => y :=
  ⟨h, contMDiff_snd, contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => ⟨fun _ => 0, 0, Eventually.of_forall fun _ => ⟨contDiffAt_const, fun _ _ => by rw [add_zero]⟩⟩⟩

/-- The inverse family. -/
theorem StrongSubst.inv (he : StrongSubst W φ e e') : StrongSubst W φ e' e := by
  refine ⟨he.chart, he.smooth', he.smooth, he.right, he.left, fun t x hx => ?_, fun t₀ x hx => ?_⟩
  · have h := he.left t x
    rwa [he.fix t x hx] at h
  · obtain ⟨ϑ, s₀, h⟩ := he.rot t₀ x hx
    refine ⟨fun t => -ϑ t, s₀, h.mono fun t ht => ⟨ht.1.neg, fun p hp => ?_⟩⟩
    have h1 := ht.2 (p.1, p.2 + -ϑ t) hp
    rw [show (p.1, p.2 + -ϑ t + ϑ t) = p from Prod.ext rfl (by simp)] at h1
    rw [← h1, he.left]

end Shift

end SFT.Orientation
