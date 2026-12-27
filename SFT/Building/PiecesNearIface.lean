import SFT.Building.PiecesNearGrad

/-!
# Ends and necks near those of a building: loops at an interface

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (gluing with `β`); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147,
Lectures 7, 8 (the maps `(r, c^x, c^y, m, ϑ, h)` at an interface).

* **`exists_nearAt_endP`**, **`exists_nearAt_endN`**: maps on ends with converging remainders satisfy `NearAt B ρ` from some depth on; `B` does not depend on `ρ`, and the depth does not depend on the index.
* **`exists_nearAt_iface`**: the same at an interface with converging parameters: on the neck between the depth `S₀` at the lower end and the depth `S₀` at the upper end if `r > 0`, and on both ends if `r = 0`.
* `NearCyl.of_nearAt`: `NearAt` at all circles gives the hypothesis `NearCyl` of the convergence theorems for holomorphic ends and necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

variable {N : ℕ} {γ : ℝ → RN N} {τ : ℝ} {κ : ℤ} {B ρ : ℝ} {f g : ℝ × ℝ → Tgt N} {s : ℝ}

/-! ## 1. Operations -/

/-- The property is local. -/
lemma NearAt.congr (h : NearAt γ τ κ B ρ f s) (he : ∀ t, g =ᶠ[𝓝 (s, t)] f) : NearAt γ τ κ B ρ g s :=
  ⟨by obtain ⟨c, m, h1⟩ := h.1; exact ⟨c, m, fun t => by rw [(he t).self_of_nhds]; exact h1 t⟩, fun t => ⟨(h.2 t).1.congr_of_eventuallyEq (he t), by rw [(he t).fderiv_eq]; exact (h.2 t).2⟩⟩

/-- **The same map read from the other end of a neck**, up to a shift of the floor. -/
lemma NearAt.reflect {R ϑ a : ℝ} (h : NearAt γ τ κ B ρ f (R - s)) : NearAt γ (-τ) (-κ) B ρ (fun p => tShift a (f (R - p.1, ϑ - p.2))) s := by
  refine ⟨?_, fun t => ?_⟩
  · obtain ⟨c, m, h1⟩ := h.1
    refine ⟨τ * R + c + a, κ * ϑ + m, fun t => ?_⟩
    have e : tShift a (f (R - s, ϑ - t)) - stdEnd γ (-τ) (-κ) (τ * R + c + a) (κ * ϑ + m) (s, t) = f (R - s, ϑ - t) - stdEnd γ τ κ c m (R - s, ϑ - t) := by
      refine Prod.ext ?_ ?_
      · simp only [tShift, stdEnd, Prod.fst_sub, Prod.fst_add]; ring
      · simp only [tShift, stdEnd, Prod.snd_sub, Prod.snd_add, Int.cast_neg]
        congr 2; ring
    rw [e]; exact h1 _
  · obtain ⟨h1, h2⟩ := h.2 (ϑ - t)
    have h3 : HasFDerivAt (fun p : ℝ × ℝ => ((R, ϑ) : ℝ × ℝ) - p) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, t) := by simpa using (hasFDerivAt_id (𝕜 := ℝ) (s, t)).const_sub ((R, ϑ) : ℝ × ℝ)
    have h4 : HasFDerivAt (fun p : ℝ × ℝ => f ((R, ϑ) - p)) (fderiv ℝ f (R - s, ϑ - t) ∘L (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) (s, t) := h1.hasFDerivAt.comp (s, t) h3
    obtain ⟨v, hv⟩ : ∃ v : Tgt N, ∀ x, tShift a x = x + v := ⟨(a, 0), fun x => Prod.ext rfl (add_zero _).symm⟩
    have h5 : HasFDerivAt (fun p : ℝ × ℝ => tShift a (f (R - p.1, ϑ - p.2))) (fderiv ℝ f (R - s, ϑ - t) ∘L (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) (s, t) := by
      simp only [hv]; exact h4.add_const v
    refine ⟨h5.differentiableAt, ?_⟩
    rw [h5.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans h2)
    rw [norm_neg]; exact ContinuousLinearMap.norm_id_le

/-- A trivial cylinder plus a small remainder with a bounded gradient. -/
lemma nearAt_of_remainder {C D : ℝ} (hγ : ContDiff ℝ ∞ γ) (hC : ∀ c m p, ‖fderiv ℝ (stdEnd γ τ κ c m) p‖ ≤ C) {c m : ℝ} {w : ℝ × ℝ → Tgt N} (he : ∀ t, f =ᶠ[𝓝 (s, t)] fun p => stdEnd γ τ κ c m p + w p)
    (hw : ∀ t, ‖w (s, t)‖ ≤ ρ) (hw' : ∀ t, DifferentiableAt ℝ w (s, t) ∧ ‖fderiv ℝ w (s, t)‖ ≤ D) : NearAt γ τ κ (C + D) ρ f s := by
  refine NearAt.congr ⟨⟨c, m, fun t => by rw [add_sub_cancel_left]; exact hw t⟩, fun t => ?_⟩ he
  have h1 : DifferentiableAt ℝ (stdEnd γ τ κ c m) (s, t) := (contDiff_stdEnd hγ τ κ c m).differentiable (by simp) _
  refine ⟨h1.add (hw' t).1, ?_⟩
  have h2 := h1.hasFDerivAt.add (hw' t).1.hasFDerivAt
  have h3 : fderiv ℝ (fun p => stdEnd γ τ κ c m p + w p) (s, t) = _ := h2.fderiv
  rw [h3]
  exact (norm_add_le _ _).trans (add_le_add (hC _ _ _) (hw' t).2)

/-! ## 2. The ends -/

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {ι : Type*} {l : Filter ι}

/-- Convergent remainders at positive ends are uniformly small for large `s`, with bounded gradients. -/
theorem uniform_evP {h : ι → (posSc N δ h0 hmono) 0} {h₀ : (posSc N δ h0 hmono) 0} (hh : Tendsto h l (𝓝 h₀)) : ∃ D, 0 ≤ D ∧
    (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 < p.1 → DifferentiableAt ℝ (evP (h i)) p ∧ ‖fderiv ℝ (evP (h i)) p‖ ≤ D ∧ ‖evP (h i) p‖ ≤ D) ∧
      ∀ ε S, 0 < ε → (∀ p : ℝ × ℝ, S ≤ p.1 → ‖evP h₀ p‖ ≤ ε / 2) → ∀ᶠ i in l, ∀ p : ℝ × ℝ, S ≤ p.1 → ‖evP (h i) p‖ ≤ ε := by
  obtain ⟨C, hC, h1⟩ := exists_fderiv_evP (N := N) (h0 := h0) (hmono := hmono)
  obtain ⟨C', h2⟩ := (halfEv_pos N δ h0 hmono l).bound
  have h3 : ∀ᶠ i in l, ‖h i‖ ≤ ‖h₀‖ + 1 := hh.norm.eventually_le_const (by linarith)
  refine ⟨(C + |C'|) * (‖h₀‖ + 1), by positivity, ?_, fun ε S hε h4 => ?_⟩
  · filter_upwards [h3] with i hi p hp
    refine ⟨(h1 _ p hp).1, (h1 _ p hp).2.trans ?_, (h2 _ p).trans ?_⟩
    · exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) hi (norm_nonneg _) (by positivity)
    · exact mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left hC)) hi (norm_nonneg _) (by positivity)
  · have h5 : Tendsto (fun i => |C'| * ‖h i - h₀‖) l (𝓝 (|C'| * 0)) := (tendsto_iff_norm_sub_tendsto_zero.1 hh).const_mul _
    rw [mul_zero] at h5
    filter_upwards [h5.eventually_le_const (half_pos hε)] with i hi p hp
    have e : evP (h i) p = evP (h i - h₀) p + evP h₀ p := by rw [← (halfEv_pos N δ h0 hmono l).add, sub_add_cancel]
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (((h2 _ p).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))).trans hi) (h4 p hp)).trans_eq (add_halves ε))

/-- The same at negative ends, in the coordinates `(-s, -t)`. -/
theorem uniform_evN {h : ι → (negSc N δ h0 hmono) 0} {h₀ : (negSc N δ h0 hmono) 0} (hh : Tendsto h l (𝓝 h₀)) : ∃ D, 0 ≤ D ∧
    (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 < p.1 → DifferentiableAt ℝ (evN (h i)) p ∧ ‖fderiv ℝ (evN (h i)) p‖ ≤ D ∧ ‖evN (h i) p‖ ≤ D) ∧
      ∀ ε S, 0 < ε → (∀ p : ℝ × ℝ, S ≤ p.1 → ‖evN h₀ p‖ ≤ ε / 2) → ∀ᶠ i in l, ∀ p : ℝ × ℝ, S ≤ p.1 → ‖evN (h i) p‖ ≤ ε := by
  obtain ⟨C, hC, h1⟩ := exists_fderiv_evN (N := N) (h0 := h0) (hmono := hmono)
  obtain ⟨C', h2⟩ := (halfEv_neg N δ h0 hmono l).bound
  have h3 : ∀ᶠ i in l, ‖h i‖ ≤ ‖h₀‖ + 1 := hh.norm.eventually_le_const (by linarith)
  refine ⟨(C + |C'|) * (‖h₀‖ + 1), by positivity, ?_, fun ε S hε h4 => ?_⟩
  · filter_upwards [h3] with i hi p hp
    refine ⟨(h1 _ p hp).1, (h1 _ p hp).2.trans ?_, (h2 _ p).trans ?_⟩
    · exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) hi (norm_nonneg _) (by positivity)
    · exact mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left hC)) hi (norm_nonneg _) (by positivity)
  · have h5 : Tendsto (fun i => |C'| * ‖h i - h₀‖) l (𝓝 (|C'| * 0)) := (tendsto_iff_norm_sub_tendsto_zero.1 hh).const_mul _
    rw [mul_zero] at h5
    filter_upwards [h5.eventually_le_const (half_pos hε)] with i hi p hp
    have e : evN (h i) p = evN (h i - h₀) p + evN h₀ p := by rw [← (halfEv_neg N δ h0 hmono l).add, sub_add_cancel]
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (((h2 _ p).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))).trans hi) (h4 p hp)).trans_eq (add_halves ε))

/-- **The positive ends**: from some depth on, uniformly in the index, the loops are near those of trivial cylinders. -/
theorem exists_nearAt_endP (hγ : ContDiff ℝ ∞ γ) (hper : ∀ t, γ (t + 1) = γ t) (τ : ℝ) (κ : ℤ) {h : ι → (posSc N δ h0 hmono) 0} {h₀ : (posSc N δ h0 hmono) 0} (hh : Tendsto h l (𝓝 h₀)) :
    ∃ B, 0 ≤ B ∧ ∀ ρ, 0 < ρ → ∃ S₀, 0 ≤ S₀ ∧ ∀ᶠ i in l, ∀ (c m : ℝ) (f : ℝ × ℝ → Tgt N), (∀ p : ℝ × ℝ, 0 ≤ p.1 → f p = stdEnd γ τ κ c m p + evP (h i) p) → ∀ s, S₀ < s → NearAt γ τ κ B ρ f s := by
  obtain ⟨C, hC, h1⟩ := exists_fderiv_stdEnd hγ hper τ κ
  obtain ⟨D, hD, h2, h3⟩ := uniform_evP hh
  refine ⟨C + D, by positivity, fun ρ hρ => ?_⟩
  obtain ⟨S, hS, h4'⟩ := tail_evP h₀ (half_pos hρ)
  have h4 := h3 ρ S hρ h4'
  refine ⟨S, hS, ?_⟩
  filter_upwards [h2, h4] with i h5 h6 c m f hf s hs
  refine nearAt_of_remainder (c := c) (m := m) hγ h1 (fun t => ?_) (fun t => h6 (s, t) hs.le) fun t => ⟨(h5 (s, t) (hS.trans_lt hs)).1, (h5 (s, t) (hS.trans_lt hs)).2.1⟩
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (hS.trans_lt hs))] with q hq using hf q hq.le

/-- **The negative ends**, in the coordinates `(-s, -t)`. -/
theorem exists_nearAt_endN (hγ : ContDiff ℝ ∞ γ) (hper : ∀ t, γ (t + 1) = γ t) (τ : ℝ) (κ : ℤ) {h : ι → (negSc N δ h0 hmono) 0} {h₀ : (negSc N δ h0 hmono) 0} (hh : Tendsto h l (𝓝 h₀)) :
    ∃ B, 0 ≤ B ∧ ∀ ρ, 0 < ρ → ∃ S₀, 0 ≤ S₀ ∧ ∀ᶠ i in l, ∀ (c m : ℝ) (f : ℝ × ℝ → Tgt N), (∀ p : ℝ × ℝ, 0 ≤ p.1 → f p = stdEnd γ τ κ c m p + evN (h i) p) → ∀ s, S₀ < s → NearAt γ τ κ B ρ f s := by
  obtain ⟨C, hC, h1⟩ := exists_fderiv_stdEnd hγ hper τ κ
  obtain ⟨D, hD, h2, h3⟩ := uniform_evN hh
  refine ⟨C + D, by positivity, fun ρ hρ => ?_⟩
  obtain ⟨S, hS, h4'⟩ := tail_evN h₀ (half_pos hρ)
  have h4 := h3 ρ S hρ h4'
  refine ⟨S, hS, ?_⟩
  filter_upwards [h2, h4] with i h5 h6 c m f hf s hs
  refine nearAt_of_remainder (c := c) (m := m) hγ h1 (fun t => ?_) (fun t => h6 (s, t) hs.le) fun t => ⟨(h5 (s, t) (hS.trans_lt hs)).1, (h5 (s, t) (hS.trans_lt hs)).2.1⟩
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (hS.trans_lt hs))] with q hq using hf q hq.le

/-! ## 3. The interfaces -/

lemma exists_deriv_cutoff {β : ℝ → ℝ} (hβ : IsCutoff β) : ∃ K, 0 ≤ K ∧ ∀ s, |deriv β s| ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hβ.smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨|C|, abs_nonneg _, fun s => ?_⟩
  rcases lt_or_ge s (-1) with h | h
  · have e : β =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [isOpen_Iio.mem_nhds h] with x hx using hβ.one_of_le x (le_of_lt hx)
    rw [e.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _
  rcases lt_or_ge 1 s with h' | h'
  · have e : β =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [isOpen_Ioi.mem_nhds h'] with x hx using hβ.zero_of_ge (le_of_lt hx)
    rw [e.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _
  · exact (hC s ⟨h, h'⟩).trans (le_abs_self _)

/-- A cut-off function of `s` times a function with bounded values and gradients. -/
lemma fderiv_cut {χ : ℝ → ℝ} {K D : ℝ} (hK : 0 ≤ K) {w : ℝ × ℝ → Tgt N} {p : ℝ × ℝ} (h1 : DifferentiableAt ℝ χ p.1) (h2 : |χ p.1| ≤ 1) (h3 : |deriv χ p.1| ≤ K)
    (hw : DifferentiableAt ℝ w p) (hw1 : ‖fderiv ℝ w p‖ ≤ D) (hw2 : ‖w p‖ ≤ D) : DifferentiableAt ℝ (fun q => χ q.1 • w q) p ∧ ‖fderiv ℝ (fun q => χ q.1 • w q) p‖ ≤ (1 + K) * D := by
  have h4 : HasFDerivAt (fun q : ℝ × ℝ => χ q.1) (deriv χ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := h1.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  have h5 := h4.smul hw.hasFDerivAt
  refine ⟨h5.differentiableAt, ?_⟩
  have h6 : fderiv ℝ (fun q => χ q.1 • w q) p = _ := h5.fderiv
  rw [h6]
  have hD : 0 ≤ D := (norm_nonneg _).trans hw2
  refine (norm_add_le _ _).trans ?_
  have a1 : ‖χ p.1 • fderiv ℝ w p‖ ≤ 1 * D := by rw [norm_smul]; exact mul_le_mul h2 hw1 (norm_nonneg _) zero_le_one
  have a2 : ‖(deriv χ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w p)‖ ≤ K * D := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    refine mul_le_mul ?_ hw2 (norm_nonneg _) hK
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans h3
  linarith

/-- **The interfaces**: `r_i → 0`, `P_i → P₀`, `h_i → h₀`.  There is a bound `B` for the gradient such that for every `ρ`, and for depths `S₁`, `S₂` from which on the remainders of the limit are at most `ρ/4`
at the lower and at the upper end, eventually all loops at depth `> S₁` at the lower and `> S₂` at the upper end are `ρ`-near those of trivial cylinders: on the neck of length `R_i` if `r_i > 0`, on the two
half-cylinders if `r_i = 0`. -/
theorem exists_nearAt_iface' {β : ℝ → ℝ} (hβ : IsCutoff β) {o : WOrbitRN N} {γ₀ : S1 → RN N} (hγ : ContDiff ℝ ∞ (loopR γ₀)) {r : ι → ℝ} {P : ι → W4} {P₀ : W4} {h : ι → (WeightedOrbit.sc o) 0}
    {h₀ : (WeightedOrbit.sc o) 0} (hr : Tendsto r l (𝓝 0)) (hP : Tendsto P l (𝓝 P₀)) (hh : Tendsto h l (𝓝 h₀)) :
    ∃ B, 0 ≤ B ∧ ∀ ρ S₁ S₂, 0 < ρ → 0 ≤ S₁ → 0 ≤ S₂ → (∀ p : ℝ × ℝ, S₁ ≤ p.1 → ‖evP (h0 := o.δ_pos.le) (hmono := o.δ_mono) (fun c => (h₀ c).1) p‖ ≤ ρ / 2 / 2) →
      (∀ p : ℝ × ℝ, S₂ ≤ p.1 → ‖evN (h0 := o.δ_pos.le) (hmono := o.δ_mono) (fun c => (h₀ c).2) p‖ ≤ ρ / 2 / 2) → ∀ᶠ i in l, ∀ vx vy : ℂ → Tgt N, IsIfaceVal β o γ₀ (r i) (P i) (h i) vx vy →
      (0 < r i → (∀ s, S₁ < s → s < glLength (parGl o.T (r i, P i)) - S₂ → NearAt (loopR γ₀) o.T o.k B ρ (fun p => vx (expPolar p)) s) ∧
        ∀ s, S₂ < s → s < glLength (parGl o.T (r i, P i)) - S₁ → NearAt (loopR γ₀) (-o.T) (-(o.k : ℤ)) B ρ (fun p => vy (expPolar p)) s) ∧
      (r i = 0 → (∀ s, S₁ < s → NearAt (loopR γ₀) o.T o.k B ρ (fun p => vx (expPolar p)) s) ∧ ∀ s, S₂ < s → NearAt (loopR γ₀) (-o.T) (-(o.k : ℤ)) B ρ (fun p => vy (expPolar p)) s) := by
  have hper := loopR_per γ₀
  obtain ⟨C₁, hC₁, k1⟩ := exists_fderiv_stdEnd hγ hper o.T o.k
  obtain ⟨C₂, hC₂, k2⟩ := exists_fderiv_stdEnd hγ hper (-o.T) (-(o.k : ℤ))
  obtain ⟨D₁, hD₁, a1, a2⟩ := uniform_evP (h := fun i c => (h i c).1) (h₀ := fun c => (h₀ c).1) (h0 := o.δ_pos.le) (hmono := o.δ_mono)
    (tendsto_pi_nhds.2 fun c => (continuous_fst.tendsto _).comp ((tendsto_pi_nhds.1 hh) c))
  obtain ⟨D₂, hD₂, b1, b2⟩ := uniform_evN (h := fun i c => (h i c).2) (h₀ := fun c => (h₀ c).2) (h0 := o.δ_pos.le) (hmono := o.δ_mono)
    (tendsto_pi_nhds.2 fun c => (continuous_snd.tendsto _).comp ((tendsto_pi_nhds.1 hh) c))
  obtain ⟨K, hK, hK'⟩ := exists_deriv_cutoff hβ
  have hK0 : D₁ ≤ (1 + K) * D₁ := le_mul_of_one_le_left hD₁ (by linarith)
  have hK1 : D₂ ≤ (1 + K) * D₂ := le_mul_of_one_le_left hD₂ (by linarith)
  refine ⟨C₁ + C₂ + ((1 + K) * D₁ + (1 + K) * D₂), by positivity, fun ρ S₁ S₂ hρ hS₁ hS₂ ta tb => ?_⟩
  have a3 := a2 (ρ / 2) S₁ (half_pos hρ) ta
  have b3 := b2 (ρ / 2) S₂ (half_pos hρ) tb
  filter_upwards [a1, a3, b1, b3, eventually_neck o hr hP 0] with i ha ha' hb hb' hd vx vy hv
  refine ⟨fun hri => ?_, fun hri => ⟨fun s s1 => ?_, fun s s2 => ?_⟩⟩
  · set R := glLength (parGl o.T (r i, P i)) with hR
    set ϑ := glTwist (parGl o.T (r i, P i)) with hϑ
    have low : ∀ s, S₁ < s → s < R - S₂ → NearAt (loopR γ₀) o.T o.k (C₁ + ((1 + K) * D₁ + (1 + K) * D₂)) ρ (fun p => vx (expPolar p)) s := by
      intro s s1 hs'
      have s2 : S₂ < R - s := by linarith
      have hχ' : ∀ x, |β x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hβ.mem x).1], (hβ.mem x).2⟩
      have hdβ : ∀ x, DifferentiableAt ℝ β x := fun x => hβ.smooth.differentiable (by simp) x
      refine nearAt_of_remainder (w := fun p => β (p.1 - R / 2) • evP (fun c => (h i c).1) p + β (-(p.1 - R / 2)) • evN (fun c => (h i c).2) (R - p.1, ϑ - p.2)) (c := (P i).1) (m := (P i).2.2.1) hγ k1
        (fun t => ?_) (fun t => ?_) fun t => ?_
      · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (hS₁.trans_lt s1)), continuous_fst.continuousAt.eventually (gt_mem_nhds (show s < R by linarith))] with q hq hq'
        rw [hv.neck hri q hq.le hq']
        have e2 := stdEnd_rev (k := o.k) hper o.T_pos hri hd.1 0 q
        rw [Int.cast_zero, add_zero] at e2
        have e3 : tShift (expProfile (r i)) (ifY o γ₀ (P i) (h i) (R - q.1, ϑ - q.2)) = stdEnd (loopR γ₀) o.T o.k (P i).1 (P i).2.2.1 q + evN (fun c => (h i c).2) (R - q.1, ϑ - q.2) := by
          change tShift _ (stdEnd _ _ _ _ _ _ + evN (fun c => (h i c).2) _) = _
          rw [e2]
          exact Prod.ext (by simp only [tShift, Prod.fst_add, Prod.fst_sub]; ring) (by simp only [tShift, Prod.snd_add, Prod.snd_sub, sub_zero])
        change β _ • (stdEnd _ _ _ _ _ _ + evP (fun c => (h i c).1) _) + _ • tShift _ _ = _
        rw [e3]
        have e4 : β (-(q.1 - R / 2)) = 1 - β (q.1 - R / 2) := by linarith [hβ.symm (q.1 - R / 2)]
        rw [e4]; module
      · refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_halves ρ))
        · rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ' _)).trans (ha' (s, t) s1.le)
        · rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ' _)).trans (hb' (R - s, ϑ - t) s2.le)
      · have c1 := fderiv_cut (χ := fun x => β (x - R / 2)) (p := (s, t)) hK ((hdβ _).comp s (differentiableAt_id.sub_const _)) (hχ' _) (by rw [deriv_comp_sub_const]; exact hK' _)
          (ha (s, t) (hS₁.trans_lt s1)).1 (ha (s, t) (hS₁.trans_lt s1)).2.1 (ha (s, t) (hS₁.trans_lt s1)).2.2
        obtain ⟨d1, d2, d3⟩ := hb (R - s, ϑ - t) (hS₂.trans_lt s2)
        have h3 : HasFDerivAt (fun p : ℝ × ℝ => ((R, ϑ) : ℝ × ℝ) - p) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, t) := by simpa using (hasFDerivAt_id (𝕜 := ℝ) (s, t)).const_sub ((R, ϑ) : ℝ × ℝ)
        have h4 : HasFDerivAt (fun p : ℝ × ℝ => evN (fun c => (h i c).2) (R - p.1, ϑ - p.2)) (fderiv ℝ (evN fun c => (h i c).2) (R - s, ϑ - t) ∘L (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) (s, t) :=
          HasFDerivAt.comp (g := evN fun c => (h i c).2) (f := fun p : ℝ × ℝ => ((R, ϑ) : ℝ × ℝ) - p) (s, t) d1.hasFDerivAt h3
        have h5 : ‖fderiv ℝ (fun p : ℝ × ℝ => evN (fun c => (h i c).2) (R - p.1, ϑ - p.2)) (s, t)‖ ≤ D₂ := by
          rw [h4.fderiv]
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans d2)
          rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
        have hsub : HasDerivAt (fun x : ℝ => -(x - R / 2)) (-1) s := ((hasDerivAt_id s).sub_const (R / 2)).neg
        have hder := (hdβ (-(s - R / 2))).hasDerivAt.comp s hsub
        have c2 := fderiv_cut (χ := fun x => β (-(x - R / 2))) (p := (s, t)) hK hder.differentiableAt (hχ' _) (by
          have : deriv (fun x => β (-(x - R / 2))) s = _ := hder.deriv
          rw [this, mul_neg_one, abs_neg]; exact hK' _) h4.differentiableAt h5 d3
        refine ⟨c1.1.add c2.1, ?_⟩
        have c3 : fderiv ℝ (fun p : ℝ × ℝ => β (p.1 - R / 2) • evP (fun c => (h i c).1) p + β (-(p.1 - R / 2)) • evN (fun c => (h i c).2) (R - p.1, ϑ - p.2)) (s, t) = _ := fderiv_add c1.1 c2.1
        rw [c3]
        exact (norm_add_le _ _).trans (add_le_add c1.2 c2.2)
    refine ⟨fun s hs hs' => (low s hs hs').mono (by linarith) le_rfl, fun s hs hs' => ?_⟩
    have s0 : 0 < s := hS₂.trans_lt hs
    have s1 : s < R := by linarith
    have h1 := (low (R - s) (by linarith) (by linarith)).reflect (ϑ := ϑ) (a := -expProfile (r i))
    refine NearAt.congr (h1.mono (by linarith) le_rfl) fun t => ?_
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds s0), continuous_fst.continuousAt.eventually (gt_mem_nhds s1)] with q hq hq'
    change vy (expPolar q) = tShift (-expProfile (r i)) (vx (expPolar (R - q.1, ϑ - q.2)))
    have h2 := hv.rev hri (R - q.1, ϑ - q.2) (by change 0 < R - q.1; linarith) (by change R - q.1 < R; linarith)
    rw [h2]
    change _ = tShift _ (tShift _ (vy (expPolar (R - (R - q.1), ϑ - (ϑ - q.2)))))
    rw [sub_sub_cancel, sub_sub_cancel]
    exact Prod.ext (by simp only [tShift]; ring) rfl
  · refine (nearAt_of_remainder (c := (P i).1) (m := (P i).2.2.1) (w := evP fun c => (h i c).1) hγ k1 (fun t => ?_) (fun t => (ha' (s, t) s1.le).trans (by linarith)) fun t =>
        ⟨(ha (s, t) (hS₁.trans_lt s1)).1, (ha (s, t) (hS₁.trans_lt s1)).2.1⟩).mono (by linarith) le_rfl
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (hS₁.trans_lt s1))] with q hq using (hv.zero hri q hq.le).1
  · refine (nearAt_of_remainder (c := (P i).2.1) (m := (P i).2.2.1 + o.k * (P i).2.2.2) (w := evN fun c => (h i c).2) hγ k2 (fun t => ?_) (fun t => (hb' (s, t) s2.le).trans (by linarith)) fun t =>
        ⟨(hb (s, t) (hS₂.trans_lt s2)).1, (hb (s, t) (hS₂.trans_lt s2)).2.1⟩).mono (by linarith) le_rfl
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (hS₂.trans_lt s2))] with q hq using (hv.zero hri q hq.le).2

/-- **The interfaces, with one depth `S₀`** for both ends. -/
theorem exists_nearAt_iface {β : ℝ → ℝ} (hβ : IsCutoff β) {o : WOrbitRN N} {γ₀ : S1 → RN N} (hγ : ContDiff ℝ ∞ (loopR γ₀)) {r : ι → ℝ} {P : ι → W4} {P₀ : W4} {h : ι → (WeightedOrbit.sc o) 0}
    {h₀ : (WeightedOrbit.sc o) 0} (hr : Tendsto r l (𝓝 0)) (hP : Tendsto P l (𝓝 P₀)) (hh : Tendsto h l (𝓝 h₀)) :
    ∃ B, 0 ≤ B ∧ ∀ ρ, 0 < ρ → ∃ S₀, 0 ≤ S₀ ∧ ∀ᶠ i in l, ∀ vx vy : ℂ → Tgt N, IsIfaceVal β o γ₀ (r i) (P i) (h i) vx vy →
      (∀ s, S₀ < s → (0 < r i → s < glLength (parGl o.T (r i, P i)) - S₀) → 0 ≤ r i → NearAt (loopR γ₀) o.T o.k B ρ (fun p => vx (expPolar p)) s ∧
        NearAt (loopR γ₀) (-o.T) (-(o.k : ℤ)) B ρ (fun p => vy (expPolar p)) s) := by
  obtain ⟨B, hB, h1⟩ := exists_nearAt_iface' hβ hγ hr hP hh
  refine ⟨B, hB, fun ρ hρ => ?_⟩
  obtain ⟨S₁, hS₁, a1⟩ := tail_evP (h0 := o.δ_pos.le) (hmono := o.δ_mono) (fun c => (h₀ c).1) (half_pos (half_pos hρ))
  obtain ⟨S₂, hS₂, a2⟩ := tail_evN (h0 := o.δ_pos.le) (hmono := o.δ_mono) (fun c => (h₀ c).2) (half_pos (half_pos hρ))
  have m1 := le_max_left S₁ S₂
  have m2 := le_max_right S₁ S₂
  refine ⟨max S₁ S₂, hS₁.trans m1, ?_⟩
  filter_upwards [h1 ρ S₁ S₂ hρ hS₁ hS₂ a1 a2] with i hi vx vy hv s hs hs' h0
  rcases h0.eq_or_lt with h2 | h2
  · exact ⟨((hi vx vy hv).2 h2.symm).1 s (by linarith), ((hi vx vy hv).2 h2.symm).2 s (by linarith)⟩
  · have := hs' h2
    exact ⟨((hi vx vy hv).1 h2).1 s (by linarith) (by linarith), ((hi vx vy hv).1 h2).2 s (by linarith) (by linarith)⟩

/-! ## 4. The hypothesis of the convergence theorems -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

/-- **`NearCyl` from the loops**: a holomorphic cylinder with the property `NearAt` at all its circles. -/
theorem NearCyl.of_nearAt {Φ : Q → RN N} {γ : S1 → Q} {b : Bool} {I : Set ℝ} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (hol : IsJCyl J I a u)
    (h : ∀ s ∈ I, NearAt (loopR (Φ ∘ γ)) (sgn b * P.T) (sgnK b P.k) B ρ (fun p => (a p, Φ (u p))) s) : NearCyl J P Φ γ b B ρ I a u := by
  refine ⟨hol, fun p hp => ((h p.1 hp.1).2 p.2).2, fun s hs => ?_⟩
  obtain ⟨c, m, h1⟩ := (h s hs).1
  have hk : (sgn b * P.k : ℝ) ≠ 0 := mul_ne_zero (by cases b <;> simp [sgn_true, sgn_false]) (by have := P.one_le; positivity)
  refine ⟨(c, m / (sgn b * P.k)), fun t => ?_⟩
  rw [stdCyl_eq, mul_div_cancel₀ _ hk]
  exact h1 t

end SFT
