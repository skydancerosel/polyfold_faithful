import SFT.Fredholm.EndCalculus
import SFT.Fredholm.CylinderIndex

/-!
# Exponential convergence at the ends of the cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.3, ask maps `ũ : ℝ × S¹ → ℝ × Q` to be asymptotic to periodic orbits with a decay in
`H^{3+m,δ_m}`, `m = 0, 1, …`.  For smooth maps this is written here with pointwise estimates:

* `EndLim δ I f g`: `f(s, t) - g(t)` and all its derivatives are bounded by multiples of `e^{-δ_m |s|}` for `s ∈ I`, for every `m`; here `I = [0, ∞)` or
  `(-∞, 0]`.
* The class is closed under smooth operations: `EndLim.prodMk`, **`EndLim.comp`**, **`EndLim.comp_on`** (for maps defined on an open set), `EndLim.ds`,
  `EndLim.dt`, `EndLim.clm_apply`, `EndLim.clm_comp`.
* **`endLim_hasEnds`**: matrices `Z(s, t)` with `Z → S_±` in this sense satisfy the condition `HasEnds`;
  `EndLim.isEndDecaying`: a real function with the limits `0` at both ends is `IsEndDecaying`, hence lies in all spaces `H^{k,δ_m}` (`smoothW_of_endLim`).

These notions and the proofs are ours; they are elementary calculus.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {δ : ℕ → ℝ} {I : Set ℝ}

/-- The weight `e^{-ρ|s|}`. -/
def expW (ρ : ℝ) (x : ℝ × ℝ) : ℝ := Real.exp (-(ρ * |x.1|))

theorem expW_pos (ρ : ℝ) (x : ℝ × ℝ) : 0 < expW ρ x := Real.exp_pos _

theorem expW_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ × ℝ) : expW ρ x ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hρ (abs_nonneg _)))

theorem continuous_expW (ρ : ℝ) : Continuous (expW ρ) := by unfold expW; fun_prop

/-- **`f(s, t) → g(t)` for `|s| → ∞`, `s ∈ I`, with all derivatives, faster than every `e^{-δ_m|s|}`** (up to constants). -/
structure EndLim (δ : ℕ → ℝ) (I : Set ℝ) (f : ℝ × ℝ → X) (g : ℝ → X) : Prop where
  pos : ∀ m, 0 < δ m
  smooth : ContDiff ℝ ∞ f
  smooth_lim : ContDiff ℝ ∞ g
  dec : ∀ m, DomBy (strip I) (expW (δ m)) fun x => f x - g x.2

/-- Functions of `t`. -/
theorem DomBy.of_t {g : ℝ → X} (hg : ContDiff ℝ ∞ g) (I : Set ℝ) : DomBy (strip I) (fun _ => 1) fun x => g x.2 := by
  refine ⟨hg.comp contDiff_snd, fun k => ?_⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  refine ⟨|B| * ∏ _ : Fin k, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖, by positivity, fun x hx => ?_⟩
  rw [mul_one]
  have := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right hg x (i := k) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ k (g ∘ ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) x‖ ≤ _
  rw [this]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (mul_le_mul_of_nonneg_right ((hB _ hx.2).trans (le_abs_self _)) (by positivity))

namespace EndLim

variable {f : ℝ × ℝ → X} {g : ℝ → X}

theorem congr (h : EndLim δ I f g) {f' : ℝ × ℝ → X} {g' : ℝ → X} (e : f' = f) (e' : g' = g) : EndLim δ I f' g' := e ▸ e' ▸ h

theorem lim_bounded (h : EndLim δ I f g) : DomBy (strip I) (fun _ => 1) fun x => g x.2 := .of_t h.smooth_lim I

theorem bounded (h : EndLim δ I f g) : DomBy (strip I) (fun _ => 1) f :=
  (((h.dec 0).mono (w' := fun _ => 1) zero_le_one fun x _hx => by rw [one_mul]; exact expW_le_one (h.pos 0).le x).add h.lim_bounded).congr
    (funext fun x => (sub_add_cancel _ _).symm)

theorem of_t (hδ : ∀ m, 0 < δ m) (hg : ContDiff ℝ ∞ g) : EndLim δ I (fun x => g x.2) g :=
  ⟨hδ, hg.comp contDiff_snd, hg, fun _ => (DomBy.zero_fun).congr (funext fun _ => sub_self _)⟩

theorem const (hδ : ∀ m, 0 < δ m) (c : X) : EndLim δ I (fun _ => c) fun _ => c := of_t hδ contDiff_const

theorem prodMk {f' : ℝ × ℝ → Y} {g' : ℝ → Y} (h : EndLim δ I f g) (h' : EndLim δ I f' g') : EndLim δ I (fun x => (f x, f' x)) fun t => (g t, g' t) :=
  ⟨h.pos, h.smooth.prodMk h'.smooth, h.smooth_lim.prodMk h'.smooth_lim, fun m => (h.dec m).prodMk (h'.dec m)⟩

theorem clm (h : EndLim δ I f g) (L : X →L[ℝ] Y) : EndLim δ I (fun x => L (f x)) fun t => L (g t) :=
  ⟨h.pos, L.contDiff.comp h.smooth, L.contDiff.comp h.smooth_lim, fun m => ((h.dec m).clm L).congr (funext fun x => (map_sub L _ _).symm)⟩

theorem subset {I' : Set ℝ} (h : EndLim δ I f g) (hI : I' ⊆ I) : EndLim δ I' f g :=
  ⟨h.pos, h.smooth, h.smooth_lim, fun m => (h.dec m).subset (prod_mono hI le_rfl)⟩

/-- Only large `|s|` matter. -/
theorem extend {I' : Set ℝ} (h : EndLim δ I f g) {R : ℝ} (hI : I' ⊆ I ∪ Icc (-R) R) : EndLim δ I' f g :=
  ⟨h.pos, h.smooth, h.smooth_lim, fun m => (h.dec m).extend (continuous_expW _) (expW_pos _) hI⟩

/-- A function which agrees with `f` outside of a compact interval has the same limit. -/
theorem of_eq {f' : ℝ × ℝ → X} (h : EndLim δ I f g) (hf' : ContDiff ℝ ∞ f') {R : ℝ} (e : ∀ x : ℝ × ℝ, x.1 ∈ I → R < |x.1| → f' x = f x) (ho : IsOpen {s : ℝ | s ∈ I ∧ R < |s|}) :
    EndLim δ I f' g := by
  have h1 : EndLim δ {s : ℝ | s ∈ I ∧ R < |s|} f' g := by
    refine ⟨h.pos, hf', h.smooth_lim, fun m => ⟨hf'.sub (h.smooth_lim.comp contDiff_snd), fun k => ?_⟩⟩
    obtain ⟨C, h0, hC⟩ := (h.dec m).bound k
    refine ⟨C, h0, fun x hx => ?_⟩
    have h2 : (fun x : ℝ × ℝ => f' x - g x.2) =ᶠ[𝓝 x] fun x => f x - g x.2 := by
      filter_upwards [(ho.preimage continuous_fst).mem_nhds hx.1] with y hy
      rw [e y hy.1 hy.2]
    rw [(h2.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hC x ⟨hx.1.1, hx.2⟩
  refine h1.extend (R := R) fun s hs => ?_
  by_cases h2 : R < |s|
  · exact Or.inl ⟨hs, h2⟩
  · exact Or.inr (abs_le.1 (not_lt.1 h2))

section Comp

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- **Compositions with smooth maps.** -/
theorem comp {𝓕 : X → Y} (h𝓕 : ContDiff ℝ ∞ 𝓕) (h : EndLim δ I f g) : EndLim δ I (fun x => 𝓕 (f x)) fun t => 𝓕 (g t) :=
  ⟨h.pos, h𝓕.comp h.smooth, h𝓕.comp h.smooth_lim, fun m => DomBy.comp_sub h𝓕 h.bounded h.lim_bounded (h.dec m)⟩

/-- `f` is close to its limit. -/
theorem exists_near (h : EndLim δ I f g) {ε : ℝ} (hε : 0 < ε) : ∃ R, 0 ≤ R ∧ ∀ x ∈ strip I, R ≤ |x.1| → ‖f x - g x.2‖ ≤ ε := by
  obtain ⟨C, h0, hC⟩ := (h.dec 0).norm_le
  have h1 : Tendsto (fun r : ℝ => C * Real.exp (-(δ 0 * r))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (h.pos 0))).const_mul C
  rw [mul_zero] at h1
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  exact ⟨max R 0, le_max_right _ _, fun x hx hs => (hC x hx).trans (hR _ ((le_max_left _ _).trans hs)).le⟩

/-- **Compositions with maps which are smooth on an open set.** -/
theorem comp_on {U : Set X} (hU : IsOpen U) {𝓕 : X → Y} (h𝓕 : ContDiffOn ℝ ∞ 𝓕 U) (h : EndLim δ I f g) (hI : IsClosed I) (hf : ∀ x, f x ∈ U) (hg : ∀ t, g t ∈ U) :
    EndLim δ I (fun x => 𝓕 (f x)) fun t => 𝓕 (g t) := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have hK : IsCompact (g '' Icc 0 1) := isCompact_Icc.image h.smooth_lim.continuous
  obtain ⟨ε, hε, h1⟩ := hK.exists_cthickening_subset_open hU (by rintro _ ⟨t, -, rfl⟩; exact hg t)
  obtain ⟨R, hR0, hR⟩ := h.exists_near hε
  let K := Metric.cthickening ε (g '' Icc 0 1) ∪ f '' (strip (I ∩ Icc (-R) R))
  have hKc : IsCompact K := (hK.cthickening).union (((isCompact_Icc.inter_left hI).prod isCompact_Icc).image h.smooth.continuous)
  have hKU : K ⊆ U := union_subset h1 (by rintro _ ⟨x, -, rfl⟩; exact hf x)
  obtain ⟨𝓖, O, h2, h3, h4, h4', h5⟩ := exists_global hU hKc hKU h𝓕
  have h6 := h.comp h2
  have hfK : ∀ x ∈ strip I, f x ∈ K := fun x hx => by
    by_cases hs : R ≤ |x.1|
    · refine Or.inl (Metric.mem_cthickening_of_dist_le _ (g x.2) _ _ ⟨x.2, hx.2, rfl⟩ ?_)
      rw [dist_eq_norm]; exact hR x hx hs
    · exact Or.inr ⟨x, ⟨⟨hx.1, abs_le.1 (not_le.1 hs).le⟩, hx.2⟩, rfl⟩
  refine ⟨h.pos, contDiffOn_univ.1 (h𝓕.comp h.smooth.contDiffOn fun x _ => hf x), contDiffOn_univ.1 (h𝓕.comp h.smooth_lim.contDiffOn fun t _ => hg t), fun m => ⟨?_, fun k => ?_⟩⟩
  · exact (contDiffOn_univ.1 (h𝓕.comp h.smooth.contDiffOn fun x _ => hf x)).sub ((contDiffOn_univ.1 (h𝓕.comp h.smooth_lim.contDiffOn fun t _ => hg t)).comp contDiff_snd)
  · obtain ⟨C, h0, hC⟩ := (h6.dec m).bound k
    refine ⟨C, h0, fun x hx => ?_⟩
    have h7 : (fun x : ℝ × ℝ => 𝓕 (f x) - 𝓕 (g x.2)) =ᶠ[𝓝 x] fun x => 𝓖 (f x) - 𝓖 (g x.2) := by
      filter_upwards [(h3.preimage h.smooth.continuous).mem_nhds (h4 (hfK x hx)),
        (h3.preimage (h.smooth_lim.continuous.comp continuous_snd)).mem_nhds
          (h4 (Or.inl (Metric.self_subset_cthickening _ ⟨x.2, hx.2, rfl⟩)))] with y hy hy'
      rw [h5 _ hy, h5 (g y.2) hy']
    rw [(h7.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hC x hx

theorem add {f' : ℝ × ℝ → X} {g' : ℝ → X} (h : EndLim δ I f g) (h' : EndLim δ I f' g') : EndLim δ I (fun x => f x + f' x) fun t => g t + g' t :=
  (h.prodMk h').comp (𝓕 := fun p : X × X => p.1 + p.2) (contDiff_fst.add contDiff_snd)

theorem neg (h : EndLim δ I f g) : EndLim δ I (fun x => -f x) fun t => -g t := h.comp (𝓕 := fun p : X => -p) contDiff_neg

theorem sub {f' : ℝ × ℝ → X} {g' : ℝ → X} (h : EndLim δ I f g) (h' : EndLim δ I f' g') : EndLim δ I (fun x => f x - f' x) fun t => g t - g' t :=
  (h.prodMk h').comp (𝓕 := fun p : X × X => p.1 - p.2) (contDiff_fst.sub contDiff_snd)

theorem smul {a : ℝ × ℝ → ℝ} {b : ℝ → ℝ} (h' : EndLim δ I a b) (h : EndLim δ I f g) : EndLim δ I (fun x => a x • f x) fun t => b t • g t :=
  (h'.prodMk h).comp (𝓕 := fun p : ℝ × X => p.1 • p.2) (contDiff_fst.smul contDiff_snd)

theorem clm_apply {A : ℝ × ℝ → X →L[ℝ] Y} {B : ℝ → X →L[ℝ] Y} (hA : EndLim δ I A B) (h : EndLim δ I f g) : EndLim δ I (fun x => A x (f x)) fun t => B t (g t) :=
  (hA.prodMk h).comp (𝓕 := fun p : (X →L[ℝ] Y) × X => p.1 p.2) (contDiff_fst.clm_apply contDiff_snd)

theorem clm_comp [FiniteDimensional ℝ Z] {A : ℝ × ℝ → Y →L[ℝ] Z} {B : ℝ → Y →L[ℝ] Z} {A' : ℝ × ℝ → X →L[ℝ] Y} {B' : ℝ → X →L[ℝ] Y} (hA : EndLim δ I A B)
    (h : EndLim δ I A' B') : EndLim δ I (fun x => (A x).comp (A' x)) fun t => (B t).comp (B' t) :=
  (hA.prodMk h).comp (𝓕 := fun p : (Y →L[ℝ] Z) × (X →L[ℝ] Y) => p.1.comp p.2) (contDiff_fst.clm_comp contDiff_snd)

end Comp

/-- The derivative in the direction `s`. -/
theorem ds (h : EndLim δ I f g) : EndLim δ I (fun x => fderiv ℝ f x (1, 0)) fun _ => 0 := by
  refine ⟨h.pos, (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const, contDiff_const, fun m => ((h.dec m).fderiv_apply (1, 0)).congr (funext fun x => ?_)⟩
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => g x.2) ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g x.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    ((h.smooth_lim.differentiable (by simp) x.2).hasDerivAt.hasFDerivAt).comp x hasFDerivAt_snd
  have h2 := ((h.smooth.differentiable (by simp) x).hasFDerivAt.sub h1).fderiv
  change _ = fderiv ℝ (f - fun x : ℝ × ℝ => g x.2) x (1, 0)
  rw [h2]; simp

/-- The derivative in the direction `t`. -/
theorem dt (h : EndLim δ I f g) : EndLim δ I (fun x => fderiv ℝ f x (0, 1)) (deriv g) := by
  refine ⟨h.pos, (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const, ?_, fun m => ((h.dec m).fderiv_apply (0, 1)).congr (funext fun x => ?_)⟩
  · exact (contDiff_infty_iff_deriv.1 h.smooth_lim).2
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => g x.2) ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g x.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    ((h.smooth_lim.differentiable (by simp) x.2).hasDerivAt.hasFDerivAt).comp x hasFDerivAt_snd
  have h2 := ((h.smooth.differentiable (by simp) x).hasFDerivAt.sub h1).fderiv
  change _ = fderiv ℝ (f - fun x : ℝ × ℝ => g x.2) x (0, 1)
  rw [h2]; simp

end EndLim

/-! ### Real functions -/

theorem union_ends : (Ici (0 : ℝ) ∪ Iic 0) = univ := by rw [union_comm]; exact Iic_union_Ici

theorem isCoef_of_endLim {f : ℝ × ℝ → ℝ} {g g' : ℝ → ℝ} (h : EndLim δ (Ici 0) f g) (h' : EndLim δ (Iic 0) f g') (hp : ∀ s t, f (s, t + 1) = f (s, t)) : IsCoef f := by
  refine DomBy.isCoef ?_ hp
  have := h.bounded.union h'.bounded fun _ => zero_le_one
  rwa [strip, strip, ← union_prod, union_ends] at this

theorem isEndDecaying_of_endLim {f : ℝ × ℝ → ℝ} (h : EndLim δ (Ici 0) f fun _ => 0) (h' : EndLim δ (Iic 0) f fun _ => 0) (hp : ∀ s t, f (s, t + 1) = f (s, t)) (m : ℕ) :
    IsEndDecaying (δ m) f := by
  have h1 : DomBy (strip univ) (expW (δ m)) f := by
    have := (h.dec m).union (h'.dec m) fun x => (expW_pos _ x).le
    rw [strip, strip, ← union_prod, union_ends] at this
    exact this.congr (funext fun x => (sub_zero _).symm)
  refine ⟨⟨h.smooth, hp⟩, fun a b => ?_⟩
  obtain ⟨C, -, hC⟩ := DomBy.abs_pD_le (ρ := fun s => Real.exp (-(δ m * |s|))) h1 ⟨h.smooth, hp⟩ a b
  exact ⟨C, fun x => by rw [neg_mul]; exact hC x (mem_univ _)⟩

/-- **A function with the limits `0` at both ends lies in all the spaces `H^{k,δ_m}`.** -/
theorem smoothW_of_endLim (hmono : StrictMono δ) {f : ℝ × ℝ → ℝ} (h : EndLim δ (Ici 0) f fun _ => 0) (h' : EndLim δ (Iic 0) f fun _ => 0)
    (hp : ∀ s t, f (s, t + 1) = f (s, t)) (m : ℕ) : SmoothW (δ m) f :=
  (isEndDecaying_of_endLim h h' hp (m + 1)).smoothW (hmono (Nat.lt_succ_self m))

/-- Uniform smallness of the derivatives far out. -/
theorem EndLim.exists_small {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ} (h : EndLim δ I f g) (hf : ∀ s t, f (s, t + 1) = f (s, t)) (hg : ∀ t, g (t + 1) = g t) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, ∀ x : ℝ × ℝ, x.1 ∈ I → r ≤ |x.1| → ∀ a a', a + a' ≤ k → |pD a a' (fun y => f y - g y.2) x| ≤ ε := by
  have hp : SmPer fun y : ℝ × ℝ => f y - g y.2 := ⟨h.smooth.sub (h.smooth_lim.comp contDiff_snd), fun s t => by simp only [hf, hg]⟩
  choose C h0 hC using fun a b => DomBy.abs_pD_le (ρ := fun s => Real.exp (-(δ 0 * |s|))) (h.dec 0) hp a b
  set M := ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), C p.1 p.2 with hM
  have h1 : Tendsto (fun r : ℝ => M * Real.exp (-(δ 0 * r))) atTop (𝓝 (M * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (h.pos 0))).const_mul M
  rw [mul_zero] at h1
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨R, fun x hx hr a a' ha => (hC a a' x hx).trans (le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (hR _ hr).le)⟩
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => C p.1 p.2) (a := (a, a')) (fun _ _ => h0 _ _) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)

/-! ### Matrices -/

section Matrix

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V)

/-- The matrix of `Z(s, t) ∈ End(V)`. -/
def matE (A : ℝ × ℝ → V →L[ℝ] V) (i l : Fin n) (x : ℝ × ℝ) : ℝ := ⟪b i, A x (b l)⟫

variable {b}

theorem EndLim.entry {A : ℝ × ℝ → V →L[ℝ] V} {B : ℝ → V →L[ℝ] V} (h : EndLim δ I A B) (i l : Fin n) : EndLim δ I (matE b A i l) fun t => ⟪b i, B t (b l)⟫ :=
  h.comp (𝓕 := fun M : V →L[ℝ] V => ⟪b i, M (b l)⟫) (contDiff_const.inner ℝ (contDiff_id.clm_apply contDiff_const))

/-- **Convergence of the term of order zero gives the condition `HasEnds`.** -/
theorem endLim_hasEnds {A : ℝ × ℝ → V →L[ℝ] V} (hA : ∀ s t, A (s, t + 1) = A (s, t)) {Sm Sp : C(S¹, V →L[ℝ] V)} (hp : EndLim δ (Ici 0) A fun t => Sp (t : S¹))
    (hm : EndLim δ (Iic 0) A fun t => Sm (t : S¹)) : HasEnds b Sm Sp (matE b A) := by
  have hper : ∀ (i l : Fin n) s t, matE b A i l (s, t + 1) = matE b A i l (s, t) := fun i l s t => by simp only [matE, hA]
  have hS : ∀ (S : C(S¹, V →L[ℝ] V)) (i l : Fin n) (t : ℝ), ⟪b i, S ((t + 1 : ℝ) : S¹) (b l)⟫ = ⟪b i, S (t : S¹) (b l)⟫ := fun S i l t => by
    rw [AddCircle.coe_add_period]
  have key : ∀ (I : Set ℝ) (S : C(S¹, V →L[ℝ] V)), EndLim δ I A (fun t => S (t : S¹)) → ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ r, 0 < r ∧
      ∀ i l (x : ℝ × ℝ), x.1 ∈ I → r ≤ |x.1| → ∀ a a', a + a' ≤ k → |pD a a' (fun y => matE b A i l y + -1 * matS b S i l y) x| ≤ ε := fun I S h k ε hε => by
    choose r hr using fun i l => (h.entry (b := b) i l).exists_small (hper i l) (hS S i l) k hε
    refine ⟨1 + ∑ i, ∑ l, |r i l|, by positivity, fun i l x hx hx' a a' ha => ?_⟩
    have h1 : r i l ≤ |x.1| := by
      have h2 : |r i l| ≤ ∑ l, |r i l| := Finset.single_le_sum (f := fun l => |r i l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
      have h3 : ∑ l, |r i l| ≤ ∑ i, ∑ l, |r i l| := Finset.single_le_sum (f := fun i => ∑ l, |r i l|) (fun _ _ => by positivity) (Finset.mem_univ i)
      linarith [le_abs_self (r i l)]
    have h4 : (fun y => matE b A i l y + -1 * matS b S i l y) = fun y => matE b A i l y - ⟪b i, S (y.2 : S¹) (b l)⟫ := funext fun y => by rw [matS]; ring
    rw [h4]
    exact hr i l x hx h1 a a' ha
  refine ⟨fun i l => isCoef_of_endLim (hp.entry i l) (hm.entry i l) (hper i l), fun k ε hε => ?_, fun k ε hε => ?_⟩
  · obtain ⟨r, h0, hr⟩ := key _ Sp hp k ε hε
    exact ⟨r, fun i l x hx => hr i l x (h0.le.trans hx) (hx.trans (le_abs_self _))⟩
  · obtain ⟨r, h0, hr⟩ := key _ Sm hm k ε hε
    exact ⟨r, fun i l x hx => hr i l x (show x.1 ≤ 0 by linarith) (by linarith [neg_abs_le x.1])⟩

end Matrix

end SFT.Fredholm
