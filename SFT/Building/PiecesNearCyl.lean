import SFT.Building.PiecesNearNeck
import SFT.Building.PiecesNearRead

/-!
# Holomorphic ends and necks: from convergence on compact parts to the weighted norms of the charts

Hofer–Wysocki–Zehnder, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv
1808.07147, Lecture 8 and §18.3.  The argument is ours.

* `LocTendsto`: convergence in `H³` on every bounded part of a half-cylinder.
* `exists_decaysOn_of_cyl`: the decay theorem for holomorphic cylinders, in the form which is needed for the charts, seen from both ends of a finite cylinder.
* `tendsto_params`: the asymptotic constants converge.
* **`exists_end_of_holomorphic`**: holomorphic half-cylinders near a trivial cylinder, which converge in `H³` on every bounded part, have asymptotic constants and remainders which converge in the
  parameters and in the full weighted norm `H^{3,δ₀}` of our charts.
* **`exists_neck_of_holomorphic`**: the same at an interface pair, for necks of finite or infinite length.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

variable {N : ℕ}

/-! ## 1. Trivial cylinders -/

/-- `k` with the sign of the end. -/
def sgnK (b : Bool) (k : ℕ) : ℤ := if b then (k : ℤ) else -(k : ℤ)

lemma cast_sgnK (b : Bool) (k : ℕ) : (sgnK b k : ℝ) = sgn b * k := by cases b <;> simp [sgnK, sgn_true, sgn_false]

/-- The trivial cylinder read by `Φ`, in the notation of the charts. -/
theorem stdCyl_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] (b : Bool) (P : PeriodicOrbit E Q) (Φ : Q → RN N) (γ : S1 → Q) (c m : ℝ) (p : ℝ × ℝ) :
    stdCyl b P Φ γ (c, m) p = stdEnd (loopR (Φ ∘ γ)) (sgn b * P.T) (sgnK b P.k) c (sgn b * P.k * m) p := by
  refine Prod.ext rfl ?_
  change Φ (γ _) = Φ (γ _)
  rw [cast_sgnK]; congr 3; ring

lemma contDiff_stdEnd {γ : ℝ → RN N} (hγ : ContDiff ℝ ∞ γ) (τ : ℝ) (κ : ℤ) (c m : ℝ) : ContDiff ℝ ∞ (stdEnd γ τ κ c m) :=
  ((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk (hγ.comp ((contDiff_const.mul contDiff_snd).add contDiff_const))

/-- **Trivial cylinders depend continuously on the constants**, with all derivatives, uniformly on the cylinder. -/
theorem eventually_stdEnd {γ : ℝ → RN N} (hγ : ContDiff ℝ ∞ γ) (hper : ∀ t, γ (t + 1) = γ t) (τ : ℝ) {κ : ℤ} (hκ : κ ≠ 0) {ι : Type*} {l : Filter ι} {c m : ι → ℝ} {c₀ m₀ : ℝ} (hc : Tendsto c l (𝓝 c₀))
    (hm : Tendsto m l (𝓝 m₀)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ j ≤ k, ∀ p, ‖iteratedFDeriv ℝ j (fun x => stdEnd γ τ κ c₀ m₀ x - stdEnd γ τ κ (c i) (m i) x) p‖ ≤ ε := by
  set Y : ℝ × ℝ → Tgt N := fun x => (0, γ (κ * x.2)) with hY
  have hYs : ContDiff ℝ ∞ Y := contDiff_const.prodMk (hγ.comp (contDiff_const.mul contDiff_snd))
  have hκ' : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ
  have hz : ∀ t, Y (t + (0, 1)) = Y t := fun t => by
    have h1 := (show Function.Periodic γ 1 from hper).int_mul κ (κ * t.2)
    refine Prod.ext rfl ?_
    change γ (κ * (t.2 + 1)) = γ (κ * t.2)
    rw [mul_add, h1]
  have hs : ∀ (s : ℝ) t, Y (t + (s, 0)) = Y t := fun s t => by refine Prod.ext rfl ?_; change γ (κ * (t.2 + 0)) = _; rw [add_zero]
  have hD : ∀ (j : ℕ) (q : ℝ × ℝ), (∀ t, Y (t + q) = Y t) → ∀ p, iteratedFDeriv ℝ j Y (p + q) = iteratedFDeriv ℝ j Y p := fun j q h p => by
    rw [← iteratedFDeriv_comp_add_right]; congr 1; exact funext h
  -- the derivatives are uniformly continuous
  have hu : ∀ j : ℕ, ∃ η, 0 < η ∧ ∀ (p : ℝ × ℝ) (h : ℝ), |h| < η → ‖iteratedFDeriv ℝ j Y (p + (0, h)) - iteratedFDeriv ℝ j Y p‖ ≤ ε / 2 := fun j => by
    have h1 : Continuous fun t : ℝ => iteratedFDeriv ℝ j Y (0, t) := (hYs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp (by fun_prop)
    have h2 : Function.Periodic (fun t : ℝ => iteratedFDeriv ℝ j Y (0, t)) 1 := fun t => by
      have := hD j (0, 1) hz (0, t)
      rwa [Prod.mk_add_mk, add_zero] at this
    have h2' : UniformContinuous fun t : ℝ => iteratedFDeriv ℝ j Y (0, t) := by
      have g1 : Continuous (h2.lift : S1 → _) := continuous_coinduced_dom.2 h1
      have g2 : UniformContinuous ((↑) : ℝ → S1) := uniformContinuous_addMonoidHom_of_continuous (f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (AddCircle.continuous_mk' 1)
      exact (CompactSpace.uniformContinuous_of_continuous g1).comp g2
    obtain ⟨η, hη, h3⟩ := Metric.uniformContinuous_iff.1 h2' (ε / 2) (half_pos hε)
    refine ⟨η, hη, fun p h hh => ?_⟩
    have e : ∀ t, iteratedFDeriv ℝ j Y (p.1, t) = iteratedFDeriv ℝ j Y (0, t) := fun t => by
      have := hD j (p.1, 0) (hs p.1) (0, t)
      rwa [Prod.mk_add_mk, add_zero, zero_add] at this
    have h4 : dist (iteratedFDeriv ℝ j Y (0, p.2 + h)) (iteratedFDeriv ℝ j Y (0, p.2)) < ε / 2 := h3 (a := p.2 + h) (b := p.2) (by rw [Real.dist_eq, add_sub_cancel_left]; exact hh)
    have e1 : p + (0, h) = (p.1, p.2 + h) := Prod.ext (add_zero _) rfl
    rw [e1, e, show p = (p.1, p.2) from rfl, e, ← dist_eq_norm]
    exact h4.le
  choose η hη hη' using hu
  have h1 : ∀ᶠ i in l, ∀ j ∈ Finset.range (k + 1), |(m i - m₀) / κ| < η j := (Filter.eventually_all_finset _).2 fun j _ => by
    have h2 : Tendsto (fun i => |(m i - m₀) / κ|) l (𝓝 0) := by simpa using ((hm.sub_const m₀).div_const (κ : ℝ)).abs
    exact h2.eventually_lt_const (hη j)
  have h2 : ∀ᶠ i in l, |c₀ - c i| < ε / 2 := by
    have h3 : Tendsto (fun i => |c₀ - c i|) l (𝓝 0) := by simpa using (hc.const_sub c₀).abs
    exact h3.eventually_lt_const (half_pos hε)
  filter_upwards [h1, h2] with i h3 h4 j hj p
  have e : (fun x => stdEnd γ τ κ c₀ m₀ x - stdEnd γ τ κ (c i) (m i) x) = fun x => ((Y (x + (0, m₀ / κ)) - Y (x + (0, m₀ / κ) + (0, (m i - m₀) / κ))) + ((c₀ - c i, 0) : Tgt N)) := funext fun x => by
    refine Prod.ext ?_ ?_
    · change τ * x.1 + c₀ - (τ * x.1 + c i) = (0 - 0) + (c₀ - c i); ring
    · change γ (κ * x.2 + m₀) - γ (κ * x.2 + m i) = γ (κ * (x.2 + m₀ / κ)) - γ (κ * (x.2 + m₀ / κ + (m i - m₀) / κ)) + 0
      rw [add_zero]; congr 2 <;> field_simp
      ring
  have s1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => Y (x + (0, m₀ / κ)) := hYs.comp (contDiff_id.add contDiff_const)
  have s2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => Y (x + (0, m₀ / κ) + (0, (m i - m₀) / κ)) := hYs.comp ((contDiff_id.add contDiff_const).add contDiff_const)
  have a1 : iteratedFDeriv ℝ j (fun x : ℝ × ℝ => Y (x + (0, m₀ / κ)) - Y (x + (0, m₀ / κ) + (0, (m i - m₀) / κ))) p =
      iteratedFDeriv ℝ j Y (p + (0, m₀ / κ)) - iteratedFDeriv ℝ j Y (p + (0, m₀ / κ) + (0, (m i - m₀) / κ)) := by
    have e1 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := j) (x := p) (s1.contDiffAt.of_le (leInfty j)) (s2.contDiffAt.of_le (leInfty j))
    refine e1.trans (congrArg₂ (· - ·) (iteratedFDeriv_comp_add_right (f := Y) j _ p) ?_)
    have e2 : (fun x : ℝ × ℝ => Y (x + (0, m₀ / κ) + (0, (m i - m₀) / κ))) = fun x => Y (x + ((0, m₀ / κ) + (0, (m i - m₀) / κ))) := funext fun x => by rw [add_assoc]
    rw [e2, add_assoc]
    exact iteratedFDeriv_comp_add_right (f := Y) j _ p
  have a2 := hη' j (p + (0, m₀ / κ)) _ (h3 j (Finset.mem_range.2 (by omega)))
  have a3 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (x := p) ((s1.sub s2).contDiffAt.of_le (leInfty j)) (contDiffAt_const (c := ((c₀ - c i, 0) : Tgt N)))
  rw [e]
  refine (le_of_eq (congrArg norm a3)).trans ((norm_add_le _ _).trans ?_)
  have a4 : ‖iteratedFDeriv ℝ j (fun _ : ℝ × ℝ => ((c₀ - c i, 0) : Tgt N)) p‖ ≤ ε / 2 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero]; refine max_le h4.le ?_; rw [norm_zero]; exact (half_pos hε).le
    · rw [iteratedFDeriv_const_of_ne hj0.ne', Pi.zero_apply, norm_zero]; exact (half_pos hε).le
  have a5 : ‖iteratedFDeriv ℝ j (fun x : ℝ × ℝ => Y (x + (0, m₀ / κ)) - Y (x + (0, m₀ / κ) + (0, (m i - m₀) / κ))) p‖ ≤ ε / 2 := by rw [a1, norm_sub_rev]; exact a2
  linarith

/-! ## 2. Convergence of the constants -/

/-- **The asymptotic constants converge.**  The maps `w_i` converge on the circles `{s} × S¹`, `s` large, to a map with the constants `c₀`, `m₀` and the remainder `g₀`, which tends to `0`; they are
uniformly near trivial cylinders with the constants `c_i`, `m_i`, up to the middle of the neck if the neck is finite. Then `c_i → c₀`, and `m_i → m₀` up to integers. -/
theorem tendsto_params {γ₀ : S1 → RN N} (hγ : Continuous γ₀) (hinj : Injective γ₀) {τ : ℝ} {κ : ℤ} {ι : Type*} {l : Filter ι} {c m : ι → ℝ} {c₀ m₀ : ℝ} {w : ι → ℝ × ℝ → Tgt N} {g₀ : ℝ × ℝ → Tgt N}
    (hg : ∀ ε, 0 < ε → ∀ᶠ s : ℝ in atTop, ‖g₀ (s, 0)‖ ≤ ε) (hw : ∀ s : ℝ, 0 ≤ s → ∀ ε, 0 < ε → ∀ᶠ i in l, ‖w i (s, 0) - (stdEnd (loopR γ₀) τ κ c₀ m₀ (s, 0) + g₀ (s, 0))‖ ≤ ε)
    {S M μ : ℝ} (hμ : 0 < μ) {b : ι → Prop} {R : ι → ℝ} (hR : ∀ ℓ, ∀ᶠ i in l, b i → ℓ < R i)
    (tail : ∀ᶠ i in l, ∀ s : ℝ, S < s → (b i → s < R i / 2 + 2) → ‖w i (s, 0) - stdEnd (loopR γ₀) τ κ (c i) (m i) (s, 0)‖ ≤ M * Real.exp (-(μ * s))) :
    Tendsto c l (𝓝 c₀) ∧ ∃ n : ι → ℤ, Tendsto (fun i => m i + n i) l (𝓝 m₀) := by
  have key : ∀ ε, 0 < ε → ∀ᶠ i in l, |c i - c₀| ≤ ε ∧ ‖γ₀ (m i : S1) - γ₀ (m₀ : S1)‖ ≤ ε := fun ε hε => by
    have h1 : Tendsto (fun s : ℝ => M * Real.exp (-(μ * s))) atTop (𝓝 (M * 0)) := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)).const_mul M
    rw [mul_zero] at h1
    obtain ⟨s, h2, h3, h4, h5⟩ := ((hg (ε / 3) (by positivity)).and ((h1.eventually_le_const (show 0 < ε / 3 by positivity)).and ((eventually_gt_atTop S).and (eventually_ge_atTop 0)))).exists
    filter_upwards [hw s h5 (ε / 3) (by positivity), tail, hR (2 * s)] with i h6 h7 h8
    have h9 := (h7 s h4 fun hb => by linarith [h8 hb]).trans h3
    have h10 : ‖stdEnd (loopR γ₀) τ κ (c i) (m i) (s, 0) - stdEnd (loopR γ₀) τ κ c₀ m₀ (s, 0)‖ ≤ ε := by
      have e : stdEnd (loopR γ₀) τ κ (c i) (m i) (s, 0) - stdEnd (loopR γ₀) τ κ c₀ m₀ (s, 0) =
          (w i (s, 0) - (stdEnd (loopR γ₀) τ κ c₀ m₀ (s, 0) + g₀ (s, 0))) - (w i (s, 0) - stdEnd (loopR γ₀) τ κ (c i) (m i) (s, 0)) + g₀ (s, 0) := by abel
      rw [e]
      have a1 := norm_add_le ((w i (s, 0) - (stdEnd (loopR γ₀) τ κ c₀ m₀ (s, 0) + g₀ (s, 0))) - (w i (s, 0) - stdEnd (loopR γ₀) τ κ (c i) (m i) (s, 0))) (g₀ (s, 0))
      have a2 := norm_sub_le (w i (s, 0) - (stdEnd (loopR γ₀) τ κ c₀ m₀ (s, 0) + g₀ (s, 0))) (w i (s, 0) - stdEnd (loopR γ₀) τ κ (c i) (m i) (s, 0))
      linarith
    have e1 : stdEnd (loopR γ₀) τ κ (c i) (m i) (s, 0) - stdEnd (loopR γ₀) τ κ c₀ m₀ (s, 0) = (c i - c₀, γ₀ (m i : S1) - γ₀ (m₀ : S1)) := by
      refine Prod.ext ?_ ?_
      · change τ * s + c i - (τ * s + c₀) = _; ring
      · change γ₀ ((κ * 0 + m i : ℝ) : S1) - γ₀ ((κ * 0 + m₀ : ℝ) : S1) = _
        rw [mul_zero, zero_add, zero_add]
    rw [e1] at h10
    exact ⟨(norm_fst_le _).trans h10, (norm_snd_le _).trans h10⟩
  have hc : Tendsto c l (𝓝 c₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (ε / 2) (half_pos hε)] with i hi
    rw [Real.dist_eq]; linarith [hi.1]
  have h1 : Tendsto (fun i => γ₀ (m i : S1)) l (𝓝 (γ₀ (m₀ : S1))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (ε / 2) (half_pos hε)] with i hi
    rw [dist_eq_norm]; linarith [hi.2]
  have h2 : Tendsto (fun i => (m i : S1)) l (𝓝 (m₀ : S1)) := (hγ.isClosedEmbedding hinj).isInducing.tendsto_nhds_iff.2 h1
  have h3 : Tendsto (fun i => ‖((m i - m₀ : ℝ) : S1)‖) l (𝓝 0) := by
    have h4 := (h2.sub_const (m₀ : S1)).norm
    simpa using h4
  refine ⟨hc, fun i => -round (m i - m₀), ?_⟩
  have h5 : Tendsto (fun i => m i - m₀ - round (m i - m₀)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [UnitAddCircle.norm_eq, Real.norm_eq_abs] using h3
  have h6 := h5.add_const m₀
  rw [zero_add] at h6
  exact h6.congr fun i => by push_cast; ring

/-- The standard map does not change if an integer is added to the phase. -/
lemma stdEnd_add_int (γ₀ : S1 → RN N) (τ : ℝ) (κ : ℤ) (c m : ℝ) (n : ℤ) : stdEnd (loopR γ₀) τ κ c (m + n) = stdEnd (loopR γ₀) τ κ c m := funext fun p => by
  refine Prod.ext rfl ?_
  change loopR γ₀ (κ * p.2 + (m + n)) = loopR γ₀ (κ * p.2 + m)
  have h := (show Function.Periodic (loopR γ₀) 1 from loopR_per γ₀).int_mul n (κ * p.2 + m)
  rw [mul_one] at h
  rw [← add_assoc, h]

/-! ## 3. Convergence on bounded parts of a half-cylinder -/

/-- **Convergence on every bounded part**: `f_i → ev h₀` in `X` on `[0, ℓ] × S¹` for all `ℓ`, where `ev h` is the function on `[0, ∞) × S¹` of an element `h` of the space `X`. -/
def LocTendsto {X : Type} [TopologicalSpace X] (ev : X → ℝ × ℝ → Tgt N) {ι : Type*} (l : Filter ι) (f : ι → ℝ × ℝ → Tgt N) (h₀ : X) : Prop :=
  ∀ ℓ : ℝ, ∃ (g : ι → X) (g₀ : X), Tendsto g l (𝓝 g₀) ∧ (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → ev (g i) p = f i p) ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → ev g₀ p = ev h₀ p

/-- **The space `X` of functions on the half-cylinder** has the properties of `H^{3,δ₀}([0, ∞) × S¹)` which are used below. The positive and the negative half-cylinders are `halfEv_pos` and `halfEv_neg`. -/
structure HalfEv (δ₀ : ℝ) {X : Type} [NormedAddCommGroup X] (ev : X → ℝ × ℝ → Tgt N) {ι : Type*} (l : Filter ι) : Prop where
  add : ∀ x y p, ev (x + y) p = ev x p + ev y p
  bound : ∃ C, ∀ x p, ‖ev x p‖ ≤ C * ‖x‖
  small : ∀ x ε, 0 < ε → ∀ᶠ s : ℝ in atTop, ‖ev x (s, 0)‖ ≤ ε
  /-- convergence of the derivatives gives converging elements -/
  window : ∀ {f : ι → ℝ × ℝ → Tgt N} {f₀ : ℝ × ℝ → Tgt N} {ℓ η : ℝ}, 0 < η →
    (∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) (Ioo (-η) (ℓ + η) ×ˢ univ) ∧ ∀ s t, s ∈ Ioo (-η) (ℓ + η) → f i (s, t + 1) = f i (s, t)) →
    (ContDiffOn ℝ ∞ f₀ (Ioo (-η) (ℓ + η) ×ˢ univ) ∧ ∀ s t, s ∈ Ioo (-η) (ℓ + η) → f₀ (s, t + 1) = f₀ (s, t)) →
    (∀ ε, 0 < ε → ∀ᶠ i in l, ∀ j ≤ 3, ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-η) (ℓ + η) → ‖iteratedFDeriv ℝ j (fun x => f i x - f₀ x) p‖ ≤ ε) →
    ∃ (g : ι → X) (g₀ : X), Tendsto g l (𝓝 g₀) ∧ (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → ev (g i) p = f i p) ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → ev g₀ p = f₀ p
  /-- convergence on bounded parts and uniform decay give convergence -/
  conv : ∀ {μ : ℝ}, δ₀ < μ → ∀ {f : ι → ℝ × ℝ → Tgt N} {h₀ : X} {S M : ℝ}, (∀ᶠ i in l, DecaysOn S M μ False 0 (f i)) → LocTendsto ev l f h₀ →
    ∃ h : ι → X, Tendsto h l (𝓝 h₀) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → ev (h i) p = f i p

section Ev

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {ι : Type*} {l : Filter ι}

/-- The function on `[0, ∞) × S¹` of an element of the space at a positive end. -/
def evP (h : (posSc N δ h0 hmono) 0) (p : ℝ × ℝ) : Tgt N := halfP h (upP p)

/-- The function on `[0, ∞) × S¹`, in the coordinates `(-s, -t)`, of an element of the space at a negative end. -/
def evN (h : (negSc N δ h0 hmono) 0) (p : ℝ × ℝ) : Tgt N := halfN h (dnP p)

lemma repC_small {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (u : H k hd) {ε : ℝ} (hε : 0 < ε) : ∃ r : ℝ, ∀ x : ℝ × S1, r ≤ |x.1| → |repC hk u x| ≤ ε := by
  obtain ⟨C, hC, h1⟩ := abs_repC_le (hd := hd) hk
  have h2 : Tendsto (fun n : ℕ => C * ‖mulHL (chi n) (chi_mult k n) u - u‖) atTop (𝓝 (C * 0)) := (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_cut u)).const_mul C
  rw [mul_zero] at h2
  obtain ⟨n, hn⟩ := (h2.eventually_le_const hε).exists
  refine ⟨2 * ((n : ℝ) + 1) + 1, fun x hx => ?_⟩
  have h3 := (h1 (mulHL (chi n) (chi_mult k n) u - u) x).trans hn
  have h4 : repC hk (mulHL (chi n) (chi_mult k n) u - u) x = -repC hk u x := by
    have h5 := chi_deriv_zero_out n 0 (show 2 * ((n : ℝ) + 1) < |x.1| by linarith)
    rw [iteratedDeriv_zero] at h5
    rw [sub_eq_add_neg, ← neg_one_smul ℝ u, repC_add, Pi.add_apply, repC_mulHL, h5, repC_smul, Pi.smul_apply, zero_mul, zero_add, neg_one_smul]
  rwa [h4, abs_neg] at h3

lemma exists_bound_ofCrd : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Tgt N) (A : ℝ), 0 ≤ A → (∀ c, |crd c v| ≤ A) → ‖v‖ ≤ C * A := by
  refine ⟨1 + ∑ _c : Fin N, 1, by positivity, fun v A hA h => ?_⟩
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]
    exact (h none).trans (le_mul_of_one_le_left hA (by simp))
  · have h1 : v.2 = ∑ c, EuclideanSpace.single c (v.2 c) := by
      ext c'
      simp [PiLp.single_apply]
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _c : Fin N, A := Finset.sum_le_sum fun c _ => by rw [EuclideanSpace.norm_single, Real.norm_eq_abs]; exact h (some c)
      _ = (∑ _c : Fin N, (1 : ℝ)) * A := by rw [Finset.sum_mul]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hA

lemma crd_window {f : ι → ℝ × ℝ → Tgt N} {f₀ : ℝ × ℝ → Tgt N} {ℓ η : ℝ}
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) (Ioo (-η) (ℓ + η) ×ˢ univ) ∧ ∀ s t, s ∈ Ioo (-η) (ℓ + η) → f i (s, t + 1) = f i (s, t))
    (hf₀ : ContDiffOn ℝ ∞ f₀ (Ioo (-η) (ℓ + η) ×ˢ univ) ∧ ∀ s t, s ∈ Ioo (-η) (ℓ + η) → f₀ (s, t + 1) = f₀ (s, t))
    (hc : ∀ ε, 0 < ε → ∀ᶠ i in l, ∀ j ≤ 3, ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-η) (ℓ + η) → ‖iteratedFDeriv ℝ j (fun x => f i x - f₀ x) p‖ ≤ ε) (hη : 0 < η) (c : Option (Fin N)) :
    ∃ (g : ι → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (g₀ : H (3 + 0) (δ_nonneg δ h0 hmono 0)), Tendsto g l (𝓝 g₀) ∧
      (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → repC (two_le_three_add 0) (g i) (p.1, ((p.2 : ℝ) : S1)) = crd c (f i p)) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → repC (two_le_three_add 0) g₀ (p.1, ((p.2 : ℝ) : S1)) = crd c (f₀ p) := by
  have hop : IsOpen (Ioo (-η) (ℓ + η) ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  refine exists_H_window (two_le_three_add 0) (δ_nonneg δ h0 hmono 0) hη (f := fun i p => crd c (f i p)) (f₀ := fun p => crd c (f₀ p)) ?_ ⟨(crdL' c).contDiff.comp_contDiffOn hf₀.1, fun s t hs => by rw [hf₀.2 s t hs]⟩
    fun ε hε => ?_
  · filter_upwards [hf] with i hi using ⟨(crdL' c).contDiff.comp_contDiffOn hi.1, fun s t hs => by rw [hi.2 s t hs]⟩
  · have hC : 0 < ‖crdL' (N := N) c‖ + 1 := by positivity
    filter_upwards [hf, hc (ε / (‖crdL' (N := N) c‖ + 1)) (by positivity)] with i h1 h2 j hj p hp
    have hp' : p ∈ Ioo (-η) (ℓ + η) ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
    have e : (fun x => crd c (f i x) - crd c (f₀ x)) = fun x => crdL' c (f i x - f₀ x) := funext fun x => (map_sub (crdL' c) _ _).symm
    rw [e]
    have h3 := (crdL' (N := N) c).norm_iteratedFDeriv_comp_left (((h1.1.contDiffAt (hop.mem_nhds hp')).sub (hf₀.1.contDiffAt (hop.mem_nhds hp'))).of_le (leInfty j)) le_rfl
    refine h3.trans ((mul_le_mul (le_add_of_nonneg_right zero_le_one) (h2 j hj p hp) (norm_nonneg _) hC.le).trans_eq ?_)
    field_simp

lemma upP_eq {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ((upP p).1.1, (upP p).2) = (p.1, ((p.2 : ℝ) : S1)) := Prod.ext (max_eq_left hp) rfl

lemma dnP_eq {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ((dnP p).1.1, (dnP p).2) = (-p.1, -((p.2 : ℝ) : S1)) := by
  refine Prod.ext ?_ (AddCircle.coe_neg _)
  change (clampN p.1 : Iic (0 : ℝ)).1 = -p.1
  rw [clampN_of_nonneg hp]

variable (N δ h0 hmono l) in
/-- The space at a positive end. -/
theorem halfEv_pos : HalfEv (δ 0) (evP (N := N) (δ := δ) (h0 := h0) (hmono := hmono)) l where
  add x y p := halfP_add x y _
  bound := by
    obtain ⟨C₁, h1, h2⟩ := abs_fnC_le (modP δ h0 hmono) halfPos (two_le_three_add 0)
    obtain ⟨C₂, h3, h4⟩ := exists_bound_ofCrd (N := N)
    refine ⟨C₂ * C₁, fun x p => ?_⟩
    rw [mul_assoc]
    refine h4 _ _ (by positivity) fun c => ?_
    rw [evP, halfP, crd_ofCrd]
    exact (h2 _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm x c) h1)
  small x ε hε := by
    obtain ⟨u, rfl⟩ := exists_repP x
    obtain ⟨C₂, h3, h4⟩ := exists_bound_ofCrd (N := N)
    choose r hr using fun c => repC_small (two_le_three_add 0) (u c) (show 0 < ε / (C₂ + 1) by positivity)
    filter_upwards [eventually_all.2 fun c => eventually_ge_atTop (r c), eventually_ge_atTop 0] with s h5 h6
    refine (h4 _ (ε / (C₂ + 1)) (by positivity) fun c => ?_).trans ?_
    · change |crd c (halfP _ (upP (s, 0)))| ≤ _
      rw [crd_halfP_mk, upP_eq (p := (s, 0)) h6]
      exact hr c _ ((h5 c).trans (le_abs_self s))
    · rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  window {f f₀ ℓ η} hη hf hf₀ hc := by
    choose g g₀ h1 h2 h3 using crd_window (δ := δ) (h0 := h0) (hmono := hmono) hf hf₀ hc hη
    refine ⟨fun i c => qPo 3 δ h0 hmono 0 (g c i), fun c => qPo 3 δ h0 hmono 0 (g₀ c), tendsto_pi_nhds.2 fun c => ((qPo 3 δ h0 hmono 0).continuous.tendsto _).comp (h1 c), ?_, fun p hp hp' => ?_⟩
    · filter_upwards [eventually_all.2 h2] with i hi p hp hp'
      exact crd_ext fun c => by change crd c (halfP _ (upP p)) = _; rw [crd_halfP_mk, upP_eq hp, hi c p hp hp']
    · exact crd_ext fun c => by change crd c (halfP _ (upP p)) = _; rw [crd_halfP_mk, upP_eq hp, h3 c p hp hp']
  conv hμ _ _ _ _ h1 h2 := exists_end_tendsto hμ h1 h2

lemma halfN_add (h h' : (negSc N δ h0 hmono) 0) (p : HalfN) : halfN (h + h') p = halfN h p + halfN h' p := by
  obtain ⟨u, rfl⟩ := exists_repN h
  obtain ⟨u', rfl⟩ := exists_repN h'
  let v : (negSc N δ h0 hmono) 0 := fun c => qNo 3 δ h0 hmono 0 (u c)
  let v' : (negSc N δ h0 hmono) 0 := fun c => qNo 3 δ h0 hmono 0 (u' c)
  have e : v + v' = fun c => qNo 3 δ h0 hmono 0 (u c + u' c) := funext fun c => (map_add (qNo 3 δ h0 hmono 0) (u c) (u' c)).symm
  refine (congrArg (fun h => halfN h p) e).trans ?_
  exact crd_ext fun c => by rw [crd_add, crd_halfN_mk, crd_halfN_mk, crd_halfN_mk, repC_add, Pi.add_apply]

variable (N δ h0 hmono l) in
/-- The space at a negative end, in the coordinates `(-s, -t)`. -/
theorem halfEv_neg : HalfEv (δ 0) (evN (N := N) (δ := δ) (h0 := h0) (hmono := hmono)) l where
  add x y p := halfN_add x y _
  bound := by
    obtain ⟨C₁, h1, h2⟩ := abs_fnC_le (modN δ h0 hmono) halfNeg (two_le_three_add 0)
    obtain ⟨C₂, h3, h4⟩ := exists_bound_ofCrd (N := N)
    refine ⟨C₂ * C₁, fun x p => ?_⟩
    rw [mul_assoc]
    refine h4 _ _ (by positivity) fun c => ?_
    rw [evN, halfN, crd_ofCrd]
    exact (h2 _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm x c) h1)
  small x ε hε := by
    obtain ⟨u, rfl⟩ := exists_repN x
    obtain ⟨C₂, h3, h4⟩ := exists_bound_ofCrd (N := N)
    choose r hr using fun c => repC_small (two_le_three_add 0) (u c) (show 0 < ε / (C₂ + 1) by positivity)
    filter_upwards [eventually_all.2 fun c => eventually_ge_atTop (r c), eventually_ge_atTop 0] with s h5 h6
    refine (h4 _ (ε / (C₂ + 1)) (by positivity) fun c => ?_).trans ?_
    · change |crd c (halfN _ (dnP (s, 0)))| ≤ _
      rw [crd_halfN_mk, dnP_eq (p := (s, 0)) h6]
      exact hr c _ (by rw [abs_neg]; exact (h5 c).trans (le_abs_self s))
    · rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  window {f f₀ ℓ η} hη hf hf₀ hc := by
    choose g g₀ h1 h2 h3 using crd_window (δ := δ) (h0 := h0) (hmono := hmono) hf hf₀ hc hη
    refine ⟨fun i c => qNo 3 δ h0 hmono 0 (reflH 0 0 (g c i)), fun c => qNo 3 δ h0 hmono 0 (reflH 0 0 (g₀ c)),
      tendsto_pi_nhds.2 fun c => ((qNo 3 δ h0 hmono 0).continuous.tendsto _).comp (((reflH 0 0).continuous.tendsto _).comp (h1 c)), ?_, fun p hp hp' => ?_⟩
    · filter_upwards [eventually_all.2 h2] with i hi p hp hp'
      exact crd_ext fun c => by change crd c (halfN _ (dnP p)) = _; rw [crd_halfN_mk, dnP_eq hp, repC_reflH, neg_neg, neg_neg, hi c p hp hp']
    · exact crd_ext fun c => by change crd c (halfN _ (dnP p)) = _; rw [crd_halfN_mk, dnP_eq hp, repC_reflH, neg_neg, neg_neg, h3 c p hp hp']
  conv hμ _ _ _ _ h1 h2 := exists_end_tendsto_neg hμ h1 h2

variable {δ₀ : ℝ} {X : Type} [NormedAddCommGroup X] {ev : X → ℝ × ℝ → Tgt N}

/-- Convergence on the circles. -/
theorem HalfEv.circles (hX : HalfEv δ₀ ev l) {f : ι → ℝ × ℝ → Tgt N} {h₀ : X} (h : LocTendsto ev l f h₀) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ s → ‖f i p - ev h₀ p‖ ≤ ε := by
  obtain ⟨g, g₀, h1, h2, h3⟩ := h s
  obtain ⟨C, hC⟩ := hX.bound
  have h4 : Tendsto (fun i => C * ‖g i - g₀‖) l (𝓝 (C * 0)) := (tendsto_iff_norm_sub_tendsto_zero.1 h1).const_mul C
  rw [mul_zero] at h4
  filter_upwards [h2, h4.eventually_le_const hε] with i h5 h6 p hp hp'
  have e : ev (g i) p = ev (g i - g₀) p + ev g₀ p := by rw [← hX.add, sub_add_cancel]
  rw [← h5 p hp hp', ← h3 p hp hp', e, add_sub_cancel_right]
  exact (hC _ _).trans h6

/-- **Changing the constants**: a term which tends to `0` with its derivatives does not change convergence on bounded parts. -/
theorem HalfEv.add_small (hX : HalfEv δ₀ ev l) {f f' : ι → ℝ × ℝ → Tgt N} {h₀ : X} (h : LocTendsto ev l f h₀) (hs : ∀ i, ContDiff ℝ ∞ (f' i)) (hp : ∀ i s t, f' i (s, t + 1) = f' i (s, t))
    (hc : ∀ ε, 0 < ε → ∀ᶠ i in l, ∀ j ≤ 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (f' i) p‖ ≤ ε) : LocTendsto ev l (fun i p => f i p + f' i p) h₀ := fun ℓ => by
  obtain ⟨g, g₀, h1, h2, h3⟩ := h ℓ
  obtain ⟨e, e₀, h4, h5, h6⟩ := hX.window (f := f') (f₀ := fun _ => 0) (ℓ := ℓ) one_pos (Eventually.of_forall fun i => ⟨(hs i).contDiffOn, fun s t _ => hp i s t⟩) ⟨contDiffOn_const, fun _ _ _ => rfl⟩
    fun ε hε => by filter_upwards [hc ε hε] with i hi j hj p _; simpa only [sub_zero] using hi j hj p
  refine ⟨fun i => g i + e i, g₀ + e₀, h1.add h4, ?_, fun p hp hp' => by rw [hX.add, h3 p hp hp', h6 p hp hp', add_zero]⟩
  filter_upwards [h2, h5] with i h7 h8 p hp hp'
  rw [hX.add, h7 p hp hp', h8 p hp hp']

/-- **Convergence of the derivatives up to order `3`, uniformly on bounded parts, is convergence on bounded parts.**  The maps `w_i` and `w` are smooth for `s > -η`. -/
theorem HalfEv.locTendsto_of_smooth (hX : HalfEv δ₀ ev l) {w : ι → ℝ × ℝ → Tgt N} {w₀ Z : ℝ × ℝ → Tgt N} {h₀ : X} {η : ℝ} (hη : 0 < η)
    (hw : ∀ᶠ i in l, ContDiffOn ℝ ∞ (w i) (Ioi (-η) ×ˢ univ) ∧ ∀ s t, w i (s, t + 1) = w i (s, t)) (hw₀ : ContDiffOn ℝ ∞ w₀ (Ioi (-η) ×ˢ univ) ∧ ∀ s t, w₀ (s, t + 1) = w₀ (s, t))
    (hZ : ContDiff ℝ ∞ Z ∧ ∀ s t, Z (s, t + 1) = Z (s, t)) (h₀Z : ∀ p : ℝ × ℝ, 0 ≤ p.1 → w₀ p = Z p + ev h₀ p)
    (hc : ∀ ℓ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j ≤ 3, ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-η) ℓ → ‖iteratedFDeriv ℝ j (fun x => w i x - w₀ x) p‖ ≤ ε) :
    LocTendsto ev l (fun i p => w i p - Z p) h₀ := fun ℓ => by
  have hs : Ioo (-η) (ℓ + η) ×ˢ (univ : Set ℝ) ⊆ Ioi (-η) ×ˢ univ := prod_mono (fun x hx => hx.1) Subset.rfl
  obtain ⟨g, g₀, h1, h2, h3⟩ := hX.window (f := fun i p => w i p - Z p) (f₀ := fun p => w₀ p - Z p) (ℓ := ℓ) hη
    (hw.mono fun i hi => ⟨(hi.1.mono hs).sub hZ.1.contDiffOn, fun s t _ => by simp only [hi.2, hZ.2]⟩) ⟨(hw₀.1.mono hs).sub hZ.1.contDiffOn, fun s t _ => by simp only [hw₀.2, hZ.2]⟩
    fun ε hε => by filter_upwards [hc (ℓ + η) ε hε] with i hi j hj p hp; simpa only [sub_sub_sub_cancel_right] using hi j hj p hp
  exact ⟨g, g₀, h1, h2, fun p hp hp' => by rw [h3 p hp hp', h₀Z p hp, add_sub_cancel_left]⟩

end Ev

end SFT
