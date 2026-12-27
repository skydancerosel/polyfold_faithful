import SFT.Perturbation.PieceLimitsChain
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The order of finitely many levels

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 7.3 and 10.1 (the floors of a limit building); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field
Theory* (arXiv 1808.07147), Lecture 8 and Section 17.

Given are finitely many real sequences `σ_t`, `t ∈ T` (the levels of the floors of several buildings in one floor of a glued building) and an ultrafilter `𝒰`. Along `𝒰` each difference `σ_s - σ_t` has a
limit in `[-∞, ∞]`. The relation "the limit is finite" is an equivalence relation, and its classes are ordered by "the limit is `-∞`".

* **`exists_scales`**: there are `M` and a map `f` of `T` onto `{0, …, M}` such that `σ_s - σ_t` has a finite limit for `f s = f t` and tends to `∞` for `f t < f s`. This is given by the structure
  `Scales`: with a representative `t_m` of each class, and with the limits `d_s` of `σ_s - σ_{t_m}`, `m = f s`.
* `Scales.lt_iff`: `f s < f t` if and only if `σ_t - σ_s → ∞`; `Scales.strictMono`: `f` is strictly increasing on a building whose interfaces have gluing parameters tending to `0`.
* **`Scales.exists_par`**: with `φ` the exponential gluing profile, there are gluing parameters `r_m → 0`, one for each interface, with `φ(r_m) = σ_{t_{m+1}} - σ_{t_m}`; the sum of `φ(r_m)` over the
  interfaces between the floors `i ≤ j` is `σ_{t_j} - σ_{t_i}`.
* `exists_expProfile_eq`: `φ` maps `(0, 1)` onto `(0, ∞)`.
* `scales_example`: the levels `0, 1, n` have two classes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT

/-! ## 1. The exponential gluing profile is onto -/

/-- **The profile `φ(r) = e^{1/r} - e` maps `(0, 1)` onto `(0, ∞)`.** -/
theorem exists_expProfile_eq {L : ℝ} (hL : 0 < L) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ expProfile r = L := by
  have h1 : 1 < Real.log (L + Real.exp 1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith
  have h0 : 0 < Real.log (L + Real.exp 1) := one_pos.trans h1
  refine ⟨(Real.log (L + Real.exp 1))⁻¹, inv_pos.2 h0, inv_lt_one_of_one_lt₀ h1, ?_⟩
  simp only [expProfile, inv_inv]
  rw [Real.exp_log (by positivity)]; ring

/-- If `φ(r_i) → ∞` and `r_i ∈ (0, 1)`, then `r_i → 0`. -/
theorem tendsto_zero_of_expProfile {ι : Type*} {l : Filter ι} {r : ι → ℝ} (h0 : ∀ᶠ i in l, 0 < r i) (h : Tendsto (fun i => expProfile (r i)) l atTop) : Tendsto r l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => h0.mono fun i hi => ha.trans hi, fun a ha => ?_⟩
  filter_upwards [h0, h.eventually_gt_atTop (expProfile a)] with i h1 h2
  exact (expProfile_lt_iff ha h1).1 h2

/-! ## 2. The classes of levels -/

variable {T ι : Type*} {𝒰 : Ultrafilter ι} {σ : T → ι → ℝ}

/-- Along an ultrafilter a real function which is bounded for most indices has a limit. -/
theorem exists_tendsto_of_bounded {g : ι → ℝ} {a b : ℝ} (h : ∀ᶠ i in (𝒰 : Filter ι), a ≤ g i ∧ g i ≤ b) : ∃ c, Tendsto g 𝒰 (𝓝 c) := by
  have h1 : ((𝒰.map g : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc a b) := by
    rw [le_principal_iff, Ultrafilter.coe_map]; exact h
  obtain ⟨c, -, hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ h1
  exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩

/-- A real function which does not tend to `∞` along an ultrafilter is bounded above for most indices. -/
theorem exists_le_of_not_atTop {g : ι → ℝ} (h : ¬Tendsto g 𝒰 atTop) : ∃ C, ∀ᶠ i in (𝒰 : Filter ι), g i ≤ C := by
  rw [tendsto_atTop, not_forall] at h
  obtain ⟨C, hC⟩ := h
  exact ⟨C, (Ultrafilter.eventually_not.2 hC).mono fun i hi => (not_le.1 hi).le⟩

/-- **The classes of the levels `σ_t`**, numbered from below by `0, …, M`: the class `f t` of `t`, a representative `t_m` of each class, and the limits `d_t` of `σ_t - σ_{t_m}` for `m = f t`. -/
structure Scales (𝒰 : Ultrafilter ι) (σ : T → ι → ℝ) (M : ℕ) where
  /-- the class of a level -/
  f : T → Fin (M + 1)
  /-- the representatives -/
  rep : Fin (M + 1) → T
  /-- the limits of the differences to the representatives -/
  d : T → ℝ
  f_rep : ∀ m, f (rep m) = m
  tendsto : ∀ t, Tendsto (fun i => σ t i - σ (rep (f t)) i) 𝒰 (𝓝 (d t))
  atTop : ∀ s t, f s < f t → Tendsto (fun i => σ t i - σ s i) 𝒰 atTop

/-- **Finitely many levels have finitely many ordered classes.** -/
theorem exists_scales [Finite T] [Nonempty T] (𝒰 : Ultrafilter ι) (σ : T → ι → ℝ) : ∃ M, Nonempty (Scales 𝒰 σ M) := by
  classical
  -- `s ≤ t` if `σ_s - σ_t` is bounded above
  let P : Preorder T :=
    { le := fun s t => ∃ C, ∀ᶠ i in (𝒰 : Filter ι), σ s i - σ t i ≤ C
      le_refl := fun s => ⟨0, Eventually.of_forall fun i => by simp⟩
      le_trans := fun s t u ⟨C, hC⟩ ⟨D, hD⟩ => ⟨C + D, by filter_upwards [hC, hD] with i h1 h2; linarith⟩ }
  have tot : ∀ s t : T, s ≤ t ∨ t ≤ s := fun s t => by
    by_cases h : Tendsto (fun i => σ s i - σ t i) 𝒰 Filter.atTop
    · refine Or.inr ⟨0, ?_⟩
      filter_upwards [h.eventually_ge_atTop 0] with i hi
      linarith
    · exact Or.inl (exists_le_of_not_atTop h)
  have : Std.Total (α := T) (· ≤ ·) := ⟨tot⟩
  let A := Antisymmetrization T (· ≤ ·)
  let _ : LinearOrder A := inferInstance
  have : Finite A := Finite.of_surjective (toAntisymmetrization (α := T) (· ≤ ·)) (Quotient.mk_surjective)
  let _ : Fintype A := Fintype.ofFinite A
  have : Nonempty A := ‹Nonempty T›.map (toAntisymmetrization (· ≤ ·))
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card A = M + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e : Fin (M + 1) ≃o A := Fintype.orderIsoFinOfCardEq A hM
  let f : T → Fin (M + 1) := fun t => e.symm (toAntisymmetrization (· ≤ ·) t)
  let rep : Fin (M + 1) → T := fun m => ofAntisymmetrization (· ≤ ·) (e m)
  have hf : ∀ m, f (rep m) = m := fun m => by
    simp only [f, rep, toAntisymmetrization_ofAntisymmetrization, OrderIso.symm_apply_apply]
  have hle : ∀ s t, f s ≤ f t ↔ s ≤ t := fun s t => by
    simp only [f, OrderIso.le_iff_le]
    exact Iff.rfl
  have hd : ∀ t, ∃ c, Tendsto (fun i => σ t i - σ (rep (f t)) i) 𝒰 (𝓝 c) := fun t => by
    obtain ⟨C, hC⟩ := (hle t (rep (f t))).1 (hf _).ge
    obtain ⟨D, hD⟩ := (hle (rep (f t)) t).1 (hf _).le
    exact exists_tendsto_of_bounded (a := -D) (b := C) (by filter_upwards [hC, hD] with i h1 h2; exact ⟨by linarith, h1⟩)
  choose d hd using hd
  refine ⟨M, ⟨⟨f, rep, d, hf, hd, fun s t h => ?_⟩⟩⟩
  by_contra h1
  exact not_le.2 h ((hle t s).2 (exists_le_of_not_atTop h1))

namespace Scales

variable {M : ℕ} (S : Scales 𝒰 σ M)
include S

/-- Two levels of one class have a finite distance in the limit. -/
theorem tendsto_sub {s t : T} (h : S.f s = S.f t) : Tendsto (fun i => σ t i - σ s i) 𝒰 (𝓝 (S.d t - S.d s)) := by
  have h1 := (S.tendsto t).sub (S.tendsto s)
  rw [h] at h1
  exact h1.congr fun i => by ring

/-- **The class of `s` lies below the class of `t` if and only if `σ_t - σ_s → ∞`.** -/
theorem lt_iff {s t : T} : S.f s < S.f t ↔ Tendsto (fun i => σ t i - σ s i) 𝒰 Filter.atTop := by
  refine ⟨S.atTop s t, fun h => ?_⟩
  rcases lt_trichotomy (S.f s) (S.f t) with h1 | h1 | h1
  · exact h1
  · exact absurd h (not_tendsto_atTop_of_tendsto_nhds (S.tendsto_sub h1))
  · have h2 := S.atTop t s h1
    obtain ⟨i, h3, h4⟩ := ((h.eventually_gt_atTop 0).and (h2.eventually_gt_atTop 0)).exists
    linarith

theorem d_rep (m : Fin (M + 1)) : S.d (S.rep m) = 0 := by
  have h := S.tendsto (S.rep m)
  rw [S.f_rep] at h
  exact tendsto_nhds_unique h (by simp)

/-- **The classes are strictly increasing along the floors of one building**, if consecutive levels `τ_j`, `τ_{j+1}` differ by `φ(ρ_j)` with `ρ_j → 0`, `ρ_j > 0`. -/
theorem strictMono {n : ℕ} (τ : Fin (n + 1) → T) {ρ : ι → Fin n → ℝ} (h0 : ∀ᶠ i in (𝒰 : Filter ι), ∀ j, 0 < ρ i j) (hρ : Tendsto ρ 𝒰 (𝓝 0))
    (h : ∀ᶠ i in (𝒰 : Filter ι), ∀ j : Fin n, σ (τ j.succ) i - σ (τ j.castSucc) i = expProfile (ρ i j)) : StrictMono (S.f ∘ τ) := by
  refine Fin.strictMono_iff_lt_succ.2 fun j => S.lt_iff.2 (tendsto_atTop.2 fun C => ?_)
  obtain ⟨a, ha, h1⟩ := exists_lt_expProfile C
  filter_upwards [h0, h, (tendsto_pi_nhds.1 hρ j).eventually (gt_mem_nhds ha)] with i h2 h3 h4
  rw [h3 j]
  exact (h1 _ (h2 j) h4).le

/-- **One gluing parameter for each interface between the classes**: `r_m → 0`, `φ(r_m) = σ_{t_{m+1}} - σ_{t_m}`, and the sums of the `φ(r_m)` are the differences of the levels. -/
theorem exists_par : ∃ r : ι → Fin M → ℝ, (∀ i m, 0 ≤ r i m ∧ r i m < 1) ∧ Tendsto r 𝒰 (𝓝 0) ∧
    ∀ᶠ i in (𝒰 : Filter ι), (∀ m, 0 < r i m ∧ expProfile (r i m) = σ (S.rep m.succ) i - σ (S.rep m.castSucc) i) ∧
      ∀ a b : Fin (M + 1), a ≤ b → profSum (r i) a b = σ (S.rep b) i - σ (S.rep a) i := by
  classical
  have ex : ∀ i (m : Fin M), ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (0 < σ (S.rep m.succ) i - σ (S.rep m.castSucc) i → 0 < r ∧ expProfile r = σ (S.rep m.succ) i - σ (S.rep m.castSucc) i) := fun i m => by
    by_cases h : 0 < σ (S.rep m.succ) i - σ (S.rep m.castSucc) i
    · obtain ⟨r, h1, h2, h3⟩ := exists_expProfile_eq h
      exact ⟨r, h1.le, h2, fun _ => ⟨h1, h3⟩⟩
    · exact ⟨0, le_rfl, one_pos, fun h' => absurd h' h⟩
  choose r h0 h1 h2 using ex
  have top : ∀ m : Fin M, Tendsto (fun i => σ (S.rep m.succ) i - σ (S.rep m.castSucc) i) 𝒰 Filter.atTop := fun m =>
    S.atTop _ _ (by rw [S.f_rep, S.f_rep]; exact Fin.castSucc_lt_succ)
  have ev : ∀ᶠ i in (𝒰 : Filter ι), ∀ m, 0 < r i m ∧ expProfile (r i m) = σ (S.rep m.succ) i - σ (S.rep m.castSucc) i :=
    eventually_all.2 fun m => ((top m).eventually_gt_atTop 0).mono fun i hi => h2 i m hi
  refine ⟨r, fun i m => ⟨h0 i m, h1 i m⟩, tendsto_pi_nhds.2 fun m => tendsto_zero_of_expProfile (ev.mono fun i hi => (hi m).1)
    ((top m).congr' (ev.mono fun i hi => (hi m).2.symm)), ev.mono fun i hi => ⟨hi, fun a b => ?_⟩⟩
  induction b using Fin.induction with
  | zero => intro h; obtain rfl : a = 0 := le_antisymm h (Fin.zero_le _); rw [sub_self, profSum_self]
  | succ m ih =>
    intro h
    rcases h.eq_or_lt with rfl | h3
    · rw [sub_self, profSum_self]
    have h4 : a ≤ m.castSucc := Fin.le_castSucc_iff.2 h3
    have h5 := ih h4
    rw [Fin.val_castSucc] at h5
    rw [Fin.val_succ, profSum_succ (r i) m h4, h5, (hi m).2]; ring

end Scales

/-! ## 3. An example -/

/-- The levels `0`, `1`, `n` on the natural numbers have two classes: `0` and `1` are in the lower class, `n` is in the upper class. -/
theorem scales_example (𝒰 : Ultrafilter ℕ) (h : (𝒰 : Filter ℕ) ≤ atTop) {M : ℕ} (S : Scales 𝒰 (![fun _ => 0, fun _ => 1, fun n => (n : ℝ)] : Fin 3 → ℕ → ℝ) M) :
    S.f 0 = S.f 1 ∧ S.f 0 < S.f 2 := by
  have h1 : ∀ s t : Fin 3, ∀ c : ℝ, (∀ i, (![fun _ => 0, fun _ => 1, fun n => (n : ℝ)] : Fin 3 → ℕ → ℝ) t i - (![fun _ => 0, fun _ => 1, fun n => (n : ℝ)] : Fin 3 → ℕ → ℝ) s i = c) → ¬S.f s < S.f t :=
    fun s t c hc hlt => not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds (x := c)) ((S.lt_iff.1 hlt).congr hc)
  refine ⟨le_antisymm (not_lt.1 (h1 1 0 (-1) fun i => by simp)) (not_lt.1 (h1 0 1 1 fun i => by simp)), S.lt_iff.2 ?_⟩
  refine (tendsto_natCast_atTop_atTop.mono_left h).congr fun i => ?_
  simp

end SFT
