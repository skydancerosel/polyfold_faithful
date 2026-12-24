import SFT.Fredholm.EndDecay
import SFT.Orbit.ProperRetraction
import GWMemoir.NcAnyCompC1

/-!
# Smooth maps on `ℝ × ℝ` whose derivatives are bounded by a weight

Preparation for the linearization along maps which are exponentially asymptotic to periodic orbits (Fish–Hofer, *Lectures on Polyfolds and
Symplectic Field Theory*, §6.3, §18.3).  Everything here is elementary calculus and ours.

* `DomBy D w f`: `f : ℝ × ℝ → X` is smooth and `‖D^k f(x)‖ ≤ C_k w(x)` for `x ∈ D`, for every `k`.
* `DomBy.add`, `DomBy.sub`, `DomBy.clm_apply`, `DomBy.clm_comp`: sums and products; `DomBy.fderiv_apply`: derivatives.
* **`DomBy.comp_one`**: `𝓕 ∘ f` has bounded derivatives if `f` has, with values in a compact set `K`, and `𝓕` is smooth near `K`.
* **`DomBy.comp_sub`**: `𝓕 ∘ f - 𝓕 ∘ g` is dominated by `w` if `f - g` is, and `f`, `g` have bounded derivatives (Hadamard's lemma).
* `strip`, `DomBy.abs_pD_le`: for maps which are `1`-periodic in `t` it is enough to know the estimates for `0 ≤ t ≤ 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Fredholm

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Set (ℝ × ℝ)} {w w' : ℝ × ℝ → ℝ}

/-- `f` is smooth, and on `D` all its derivatives are bounded by multiples of `w`. -/
structure DomBy (D : Set (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (f : ℝ × ℝ → X) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ x ∈ D, ‖iteratedFDeriv ℝ k f x‖ ≤ C * w x

namespace DomBy

variable {f g : ℝ × ℝ → X}

theorem congr (h : DomBy D w f) (e : g = f) : DomBy D w g := e ▸ h

theorem mono (h : DomBy D w f) {c : ℝ} (hc : 0 ≤ c) (hw : ∀ x ∈ D, w x ≤ c * w' x) : DomBy D w' f :=
  ⟨h.smooth, fun k => by
    obtain ⟨C, h0, hC⟩ := h.bound k
    exact ⟨C * c, mul_nonneg h0 hc, fun x hx => (hC x hx).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw x hx) h0)⟩⟩

theorem subset {D' : Set (ℝ × ℝ)} (h : DomBy D w f) (hD : D' ⊆ D) : DomBy D' w f :=
  ⟨h.smooth, fun k => by obtain ⟨C, h0, hC⟩ := h.bound k; exact ⟨C, h0, fun x hx => hC x (hD hx)⟩⟩

theorem union {D' : Set (ℝ × ℝ)} (h : DomBy D w f) (h' : DomBy D' w f) (hw : ∀ x, 0 ≤ w x) : DomBy (D ∪ D') w f :=
  ⟨h.smooth, fun k => by
    obtain ⟨C, h0, hC⟩ := h.bound k
    obtain ⟨C', h0', hC'⟩ := h'.bound k
    refine ⟨C + C', by positivity, fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact (hC x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (hw x))
    · exact (hC' x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (hw x))⟩

/-- On a compact set every smooth map is dominated by a positive continuous weight. -/
theorem of_isCompact (hf : ContDiff ℝ ∞ f) (hD : IsCompact D) (hw : Continuous w) (h0 : ∀ x, 0 < w x) : DomBy D w f :=
  ⟨hf, fun k => by
    have hc : Continuous fun x => ‖iteratedFDeriv ℝ k f x‖ / w x :=
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.div hw fun x => (h0 x).ne'
    obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨|C|, abs_nonneg _, fun x hx => ?_⟩
    rw [← div_le_iff₀ (h0 x)]
    exact (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans (hC x hx)).trans (le_abs_self C))⟩

theorem zero_fun : DomBy D w fun _ => (0 : X) :=
  ⟨contDiff_const, fun k => ⟨0, le_rfl, fun x _ => by
    have : iteratedFDeriv ℝ k (fun _ : ℝ × ℝ => (0 : X)) = 0 := iteratedFDeriv_fun_zero
    rw [this]; simp⟩⟩

theorem const (c : X) : DomBy D (fun _ => 1) fun _ => c :=
  ⟨contDiff_const, fun k => ⟨‖c‖, norm_nonneg _, fun x _ => by
    rcases k with _ | k
    · simp
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp⟩⟩

theorem add (hf : DomBy D w f) (hg : DomBy D w g) : DomBy D w fun x => f x + g x :=
  ⟨hf.smooth.add hg.smooth, fun k => by
    obtain ⟨C, h0, hC⟩ := hf.bound k
    obtain ⟨C', h0', hC'⟩ := hg.bound k
    refine ⟨C + C', by positivity, fun x hx => ?_⟩
    have : iteratedFDeriv ℝ k (fun x => f x + g x) x = iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k g x :=
      iteratedFDeriv_add_apply (hf.smooth.contDiffAt.of_le (by exact_mod_cast le_top)) (hg.smooth.contDiffAt.of_le (by exact_mod_cast le_top))
    rw [this, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC x hx) (hC' x hx))⟩

/-- A fixed linear map. -/
theorem clm (hf : DomBy D w f) (L : X →L[ℝ] Y) : DomBy D w fun x => L (f x) :=
  ⟨L.contDiff.comp hf.smooth, fun k => by
    obtain ⟨C, h0, hC⟩ := hf.bound k
    refine ⟨‖L‖ * C, by positivity, fun x hx => ?_⟩
    rw [mul_assoc]
    exact (L.norm_iteratedFDeriv_comp_left hf.smooth.contDiffAt (by exact_mod_cast le_top)).trans
      (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _))⟩

theorem neg (hf : DomBy D w f) : DomBy D w fun x => -f x := (hf.clm (-ContinuousLinearMap.id ℝ X)).congr (by funext x; simp)

theorem sub (hf : DomBy D w f) (hg : DomBy D w g) : DomBy D w fun x => f x - g x :=
  (hf.add hg.neg).congr (by funext x; rw [sub_eq_add_neg])

/-- **Products.** -/
theorem bilin (B : X →L[ℝ] Y →L[ℝ] Z) {g : ℝ × ℝ → Y} (hf : DomBy D w f) (hg : DomBy D w' g) (hw : ∀ x ∈ D, 0 ≤ w x) :
    DomBy D (fun x => w x * w' x) fun x => B (f x) (g x) :=
  ⟨B.isBoundedBilinearMap.contDiff.comp (hf.smooth.prodMk hg.smooth), fun k => by
    choose C h0 hC using hf.bound
    choose C' h0' hC' using hg.bound
    refine ⟨‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C i * C' (k - i),
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h0 _)) (h0' _)), fun x hx => ?_⟩
    refine (B.norm_iteratedFDeriv_le_of_bilinear hf.smooth hg.smooth x (n := k) (by exact_mod_cast le_top)).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg _)
    have h1 := mul_le_mul (hC i x hx) (hC' (k - i) x hx) (norm_nonneg _) (mul_nonneg (h0 i) (hw x hx))
    calc _ = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖) := by ring
      _ ≤ (k.choose i : ℝ) * (C i * w x * (C' (k - i) * w' x)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = _ := by ring⟩

theorem clm_apply {A : ℝ × ℝ → X →L[ℝ] Y} (hA : DomBy D (fun _ => 1) A) (hf : DomBy D w f) : DomBy D w fun x => A x (f x) := by
  have := bilin (ContinuousLinearMap.id ℝ (X →L[ℝ] Y)) hA hf fun _ _ => zero_le_one
  simpa only [one_mul] using! this

theorem clm_apply' {A : ℝ × ℝ → X →L[ℝ] Y} (hA : DomBy D w A) (hf : DomBy D (fun _ => 1) f) (hw : ∀ x ∈ D, 0 ≤ w x) :
    DomBy D w fun x => A x (f x) := by
  have := bilin (ContinuousLinearMap.id ℝ (X →L[ℝ] Y)) hA hf hw
  simpa only [mul_one] using! this

theorem clm_comp {A : ℝ × ℝ → Y →L[ℝ] Z} {B : ℝ × ℝ → X →L[ℝ] Y} (hA : DomBy D (fun _ => 1) A) (hB : DomBy D w B) :
    DomBy D w fun x => (A x).comp (B x) := by
  have := bilin (ContinuousLinearMap.compL ℝ X Y Z) hA hB fun _ _ => zero_le_one
  simpa only [one_mul] using! this

theorem clm_comp' {A : ℝ × ℝ → Y →L[ℝ] Z} {B : ℝ × ℝ → X →L[ℝ] Y} (hA : DomBy D w A) (hB : DomBy D (fun _ => 1) B) (hw : ∀ x ∈ D, 0 ≤ w x) :
    DomBy D w fun x => (A x).comp (B x) := by
  have := bilin (ContinuousLinearMap.compL ℝ X Y Z) hA hB hw
  simpa only [mul_one] using! this

theorem prodMk {g : ℝ × ℝ → Y} (hf : DomBy D w f) (hg : DomBy D w g) : DomBy D w fun x => (f x, g x) :=
  ((hf.clm (ContinuousLinearMap.inl ℝ X Y)).add (hg.clm (ContinuousLinearMap.inr ℝ X Y))).congr (by funext x; simp)

/-- **Derivatives.** -/
theorem fderiv (hf : DomBy D w f) : DomBy D w (fderiv ℝ f) :=
  ⟨hf.smooth.fderiv_right (by simp), fun k => by
    obtain ⟨C, h0, hC⟩ := hf.bound (k + 1)
    exact ⟨C, h0, fun x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hC x hx⟩⟩

theorem fderiv_apply (hf : DomBy D w f) (v : ℝ × ℝ) : DomBy D w fun x => _root_.fderiv ℝ f x v :=
  hf.fderiv.clm (ContinuousLinearMap.apply ℝ X v)

theorem norm_le (hf : DomBy D w f) : ∃ C, 0 ≤ C ∧ ∀ x ∈ D, ‖f x‖ ≤ C * w x := by
  obtain ⟨C, h0, hC⟩ := hf.bound 0
  exact ⟨C, h0, fun x hx => by simpa using hC x hx⟩

end DomBy

/-! ### Compositions -/

/-- **Bounded compositions**, `𝓕` smooth everywhere. -/
theorem DomBy.comp_bounded {𝓕 : X → Y} (h𝓕 : ContDiff ℝ ∞ 𝓕) {f : ℝ × ℝ → X} (hf : DomBy D (fun _ => 1) f) {K : Set X} (hK : IsCompact K)
    (hfK : ∀ x ∈ D, f x ∈ K) : DomBy D (fun _ => 1) fun x => 𝓕 (f x) := by
  refine ⟨h𝓕.comp hf.smooth, fun k => ?_⟩
  choose C h0 hC using hf.bound
  have h1 : ∀ i, ∃ B, ∀ y ∈ K, ‖iteratedFDeriv ℝ i 𝓕 y‖ ≤ B := fun i =>
    hK.exists_bound_of_continuousOn (h𝓕.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose B hB using h1
  set M := 1 + ∑ i ∈ Finset.range (k + 1), C i
  set M' := ∑ i ∈ Finset.range (k + 1), |B i|
  have hM1 : 1 ≤ M := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (k + 1)) => h0 i; linarith
  have hM' : 0 ≤ M' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨k.factorial * M' * M ^ k, by positivity, fun x hx => ?_⟩
  rw [mul_one]
  refine norm_iteratedFDeriv_comp_le (g := 𝓕) (f := f) (N := ∞) h𝓕 hf.smooth (by exact_mod_cast le_top) x (fun i hi => ?_) fun i h1 hi => ?_
  · exact (hB i _ (hfK x hx)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
  · have h2 := hC i x hx
    rw [mul_one] at h2
    have h3 : C i ≤ M := by
      have := Finset.single_le_sum (f := C) (fun i _ => h0 i) (Finset.mem_range.2 (by omega : i < k + 1))
      linarith
    exact (h2.trans h3).trans (le_self_pow₀ hM1 (by omega))

section Finite

variable [FiniteDimensional ℝ X]

theorem DomBy.exists_ball {f : ℝ × ℝ → X} (hf : DomBy D (fun _ => 1) f) : ∃ R, ∀ x ∈ D, f x ∈ Metric.closedBall (0 : X) R := by
  obtain ⟨C, -, hC⟩ := hf.norm_le
  exact ⟨C, fun x hx => by simpa using hC x hx⟩

/-- **Bounded compositions**, `𝓕` smooth everywhere. -/
theorem DomBy.comp_one {𝓕 : X → Y} (h𝓕 : ContDiff ℝ ∞ 𝓕) {f : ℝ × ℝ → X} (hf : DomBy D (fun _ => 1) f) :
    DomBy D (fun _ => 1) fun x => 𝓕 (f x) := by
  obtain ⟨R, hR⟩ := hf.exists_ball
  exact hf.comp_bounded h𝓕 (isCompact_closedBall 0 R) hR

/-- A map which is smooth near a compact set agrees near this set with a map which is smooth everywhere. -/
theorem exists_global {U K : Set X} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {𝓕 : X → Y} (h𝓕 : ContDiffOn ℝ ∞ 𝓕 U) :
    ∃ (𝓖 : X → Y) (O : Set X), ContDiff ℝ ∞ 𝓖 ∧ IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ ∀ y ∈ O, 𝓖 y = 𝓕 y := by
  obtain ⟨χ, O, h1, h2, h3, h3', h4, h5, -⟩ := exists_contDiff_cutoff hK.isClosed hU hKU
  exact ⟨fun y => χ y • 𝓕 y, O, contDiff_cutoff_smul h1 hU h5 h𝓕, h2, h3, h3', fun y hy => by simp only [h4 y hy, one_smul]⟩

end Finite

section Hadamard

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y]

/-- **Hadamard's lemma**: `𝓕(a + h) - 𝓕(a) = 𝓗(a, h) h` with a smooth `𝓗`. -/
theorem exists_hadamard {𝓕 : X → Y} (h𝓕 : ContDiff ℝ ∞ 𝓕) : ∃ 𝓗 : X × X → X →L[ℝ] Y, ContDiff ℝ ∞ 𝓗 ∧
    ∀ a h, 𝓕 (a + h) - 𝓕 a = 𝓗 (a, h) h := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ 𝓕) := h𝓕.fderiv_right (by simp)
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  refine ⟨fun p => ∫ s in (0 : ℝ)..1, fderiv ℝ 𝓕 (p.1 + s • p.2), GWMemoir.NcAny.contDiff_integral01_infty
    (f := fun (p : X × X) (s : ℝ) => fderiv ℝ 𝓕 (p.1 + s • p.2)) (hd.comp ((contDiff_fst.comp contDiff_fst).add
      (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))), fun a h => ?_⟩
  have hc : Continuous fun s : ℝ => fderiv ℝ 𝓕 (a + s • h) := hd.continuous.comp (by fun_prop)
  have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => 𝓕 (a + s • h)) (fderiv ℝ 𝓕 (a + s • h) h) s := fun s _ => by
    have h2 : HasDerivAt (fun s : ℝ => a + s • h) h s := by simpa using ((hasDerivAt_id s).smul_const h).const_add a
    exact ((h𝓕.differentiable (by simp)) (a + s • h)).hasFDerivAt.comp_hasDerivAt s h2
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 ((hc.clm_apply continuous_const).intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero] at h3
  rw [← h3]
  have h4 : IntervalIntegrable (fun s : ℝ => fderiv ℝ 𝓕 (a + s • h)) volume 0 1 := hc.intervalIntegrable 0 1
  exact (ContinuousLinearMap.intervalIntegral_apply h4 h).symm

/-- **Differences of compositions.** -/
theorem DomBy.comp_sub {𝓕 : X → Y} (h𝓕 : ContDiff ℝ ∞ 𝓕) {f g : ℝ × ℝ → X} (hf : DomBy D (fun _ => 1) f) (hg : DomBy D (fun _ => 1) g)
    (h : DomBy D w fun x => f x - g x) : DomBy D w fun x => 𝓕 (f x) - 𝓕 (g x) := by
  obtain ⟨𝓗, h1, h2⟩ := exists_hadamard h𝓕
  refine (((hg.prodMk (hf.sub hg)).comp_one h1).clm_apply h).congr (funext fun x => ?_)
  rw [← h2, add_sub_cancel]

end Hadamard

/-! ### Real functions which are periodic in `t` -/

/-- The part of the strip `0 ≤ t ≤ 1` over `I`. -/
def strip (I : Set ℝ) : Set (ℝ × ℝ) := I ×ˢ Icc (0 : ℝ) 1

theorem DomBy.pD {f : ℝ × ℝ → ℝ} (hf : DomBy D w f) (a b : ℕ) : DomBy D w (pD a b f) := by
  have h1 : ∀ (v : ℝ × ℝ) (g : ℝ × ℝ → ℝ), DomBy D w g → ∀ j : ℕ, DomBy D w ((fun g : ℝ × ℝ → ℝ => fun x => _root_.fderiv ℝ g x v)^[j] g) :=
    fun v g hg j => by
      induction j with
      | zero => exact hg
      | succ j ih => rw [Function.iterate_succ_apply']; exact ih.fderiv_apply v
  exact h1 (1, 0) _ (h1 (0, 1) _ hf b) a

theorem pD_smPer {f : ℝ × ℝ → ℝ} (hf : SmPer f) (a b : ℕ) : SmPer (pD a b f) := by
  have h1 : ∀ b, SmPer (Dt^[b] f) := fun b => by
    induction b with
    | zero => exact hf
    | succ b ih => rw [Function.iterate_succ_apply']; exact ih.dt
  have h2 : ∀ a, SmPer (Ds^[a] (Dt^[b] f)) := fun a => by
    induction a with
    | zero => exact h1 b
    | succ a ih => rw [Function.iterate_succ_apply']; exact ih.ds
  exact h2 a

theorem smPer_fract {f : ℝ × ℝ → ℝ} (hf : SmPer f) (s t : ℝ) : f (s, t) = f (s, Int.fract t) := by
  have h : Function.Periodic (fun t => f (s, t)) 1 := hf.2 s
  have h1 := h.sub_int_mul_eq (x := t) ⌊t⌋
  rw [mul_one] at h1
  exact h1.symm

/-- The estimates on the whole region over `I`. -/
theorem DomBy.abs_pD_le {f : ℝ × ℝ → ℝ} {I : Set ℝ} {ρ : ℝ → ℝ} (hf : DomBy (strip I) (fun x => ρ x.1) f) (hp : SmPer f) (a b : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ × ℝ, x.1 ∈ I → |Polyfold.CylinderSobolev.pD a b f x| ≤ C * ρ x.1 := by
  obtain ⟨C, h0, hC⟩ := (hf.pD a b).norm_le
  refine ⟨C, h0, fun x hx => ?_⟩
  have := hC (x.1, Int.fract x.2) ⟨hx, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [Real.norm_eq_abs, ← smPer_fract (pD_smPer hp a b)] at this
  exact this

theorem DomBy.isCoef {f : ℝ × ℝ → ℝ} (hf : DomBy (strip univ) (fun _ => 1) f) (hp : ∀ s t, f (s, t + 1) = f (s, t)) : IsCoef f := by
  have h : SmPer f := ⟨hf.smooth, hp⟩
  refine ⟨h, fun a b => ?_⟩
  obtain ⟨C, -, hC⟩ := DomBy.abs_pD_le (ρ := fun _ => 1) hf h a b
  exact ⟨C, fun x => by simpa using hC x (mem_univ _)⟩

/-- Extension from `s ≥ R` to `s ≥ 0`, and the same at the other end. -/
theorem DomBy.extend {f : ℝ × ℝ → X} {I I' : Set ℝ} {ρ : ℝ × ℝ → ℝ} (hf : DomBy (strip I) ρ f) (hρ : Continuous ρ) (h0 : ∀ x, 0 < ρ x)
    {R : ℝ} (h : I' ⊆ I ∪ Icc (-R) R) : DomBy (strip I') ρ f := by
  have h1 : DomBy (strip (Icc (-R) R)) ρ f := .of_isCompact hf.smooth (isCompact_Icc.prod isCompact_Icc) hρ h0
  refine (hf.union h1 fun x => (h0 x).le).subset fun x hx => ?_
  rcases h hx.1 with h2 | h2
  · exact Or.inl ⟨h2, hx.2⟩
  · exact Or.inr ⟨h2, hx.2⟩

end SFT.Fredholm
