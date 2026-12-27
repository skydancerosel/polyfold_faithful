import SFT.Building.IndexOrbitCompare

/-!
# Enough smooth forms off the ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 (the strong bundle and the linearized operators).

* `EndBundle.IsOffForm`: the forms with values in the bundle which are smooth and vanish near the points with weights (the punctures and the nodal points); they lie in the spaces of forms of all levels
  (`IsOffForm.mem_forms`).
* **`dense_offForms`**: on every level they are dense.
* **`exists_enough`**: for an sc-Fredholm operator `T` into the space of forms there are finitely many such forms `s_1, …, s_N` which are, on every level, linearly independent and span a complement of the
  image of `T`; the forms do not depend on the level.
* `IsOffForm.exists_bound`: in given coordinates at the points with weights they vanish for `s ≥ L - 1`, for one `L`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {ℓ m : ℕ} {hℓ : 2 ≤ ℓ}

/-! ## 1. The forms -/

/-- The form is smooth near `y`, read in the chosen coordinate at `y`. -/
def SmAt (ξ : X.S → E2 →L[ℝ] F) (y : X.S) : Prop := SmNear (fun z => ξ z (X.vec (ch y) z 1)) y

variable (B) in
/-- **The forms with values in the bundle which are smooth and vanish near the points with weights.** -/
structure IsOffForm (ξ : X.S → E2 →L[ℝ] F) : Prop where
  form : B.IsForm ξ
  smooth : ∀ y ∉ W.pts, SmAt ξ y
  zero : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, ξ z = 0

/-- Smoothness may be read in any coordinate. -/
theorem smAt_of_chart {ξ : X.S → E2 →L[ℝ] F} (h : B.IsForm ξ) {φ : OpenPartialHomeomorph X.S ℂ} {x y : X.S} (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) (hyW : y ∉ W.pts)
    (h1 : SmNear (fun z => ξ z (X.vec φ z 1)) y) : SmAt ξ y := by
  have hc : SmNear (fun z => X.dφ φ z (X.vec (ch y) z 1)) y := by
    filter_upwards [(ch y).open_source.mem_nhds (hol_ch y).1, φ.open_source.mem_nhds hy] with z a1 a2
    exact hφ.smooth_factor (hol_ch y) a2 a1 (contMDiffAt_const (c := (1 : ℂ)))
  have hK : SmNear B.K y := (EndSystem.eventually_notMem hyW).mono fun z hz => B.K_coeff.smooth z hz
  have h2 := ((hc.clm Complex.reCLM).smul h1).add ((hc.clm (-Complex.imCLM)).smul (hK.apply h1))
  refine SmNear.congr h2 ?_
  filter_upwards [φ.open_source.mem_nhds hy, EndSystem.eventually_notMem hyW] with z a2 a3
  have h3 := form_vecK h hφ a2 a3 (X.dφ φ z (X.vec (ch y) z 1))
  rw [hφ.vec_dφ a2] at h3
  rw [h3, sub_eq_add_neg, ← neg_smul]; rfl

theorem IsOffForm.add {ξ ξ' : X.S → E2 →L[ℝ] F} (h : B.IsOffForm ξ) (h' : B.IsOffForm ξ') : B.IsOffForm (ξ + ξ') where
  form := h.form.add h'.form
  smooth y hy := (h.smooth y hy).add (h'.smooth y hy)
  zero x hx := by filter_upwards [h.zero x hx, h'.zero x hx] with z a1 a2; rw [Pi.add_apply, a1, a2, add_zero]

theorem IsOffForm.smul {ξ : X.S → E2 →L[ℝ] F} (h : B.IsOffForm ξ) (c : ℝ) : B.IsOffForm (c • ξ) where
  form := h.form.smul c
  smooth y hy := (smNear_const c y).smul (h.smooth y hy)
  zero x hx := by filter_upwards [h.zero x hx] with z a1; rw [Pi.smul_apply, a1, smul_zero]

variable (B) in
theorem isOffForm_zero : B.IsOffForm 0 where
  form := ⟨fun _ _ _ => by simp, fun _ _ => rfl⟩
  smooth y _ := smNear_const (0 : F) y
  zero _ _ := Eventually.of_forall fun _ => rfl

/-- **These forms are in the spaces of all levels.** -/
theorem IsOffForm.mem_forms {ξ : X.S → E2 →L[ℝ] F} (h : B.IsOffForm ξ) (ℓ m : ℕ) : ξ ∈ B.forms ℓ m := by
  refine ⟨h.form, fun x hx => ⟨ch x, hol_ch x, ?_⟩, fun y hy => ⟨ch y, hol_ch y, hloc_of_contMDiff _ (h.smooth y hy)⟩⟩
  obtain ⟨s, hs⟩ := (hol_ch x).exists_polar_mem (nhdsWithin_le_nhds (h.zero x hx))
  have h1 := (B.forms ℓ m).zero_mem
  exact (forms_end h1 hx (hol_ch x)).congr (s₁ := s) fun p hp => by rw [show ξ (X.polar (ch x) p) = 0 from (hs p hp).2]; rfl

/-- In given coordinates finitely many of these forms vanish on `{s ≥ L - 1}`, for one `L`. -/
theorem IsOffForm.exists_bound {κ : Type} [Finite κ] {s : κ → X.S → E2 →L[ℝ] F} (h : ∀ i, B.IsOffForm (s i)) (φ : X.S → OpenPartialHomeomorph X.S ℂ) (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) :
    ∃ L : ℝ, ∀ i, ∀ x ∈ W.pts, ∀ p : ℝ × ℝ, L - 1 ≤ p.1 → s i (X.polar (φ x) p) = 0 := by
  have h1 : ∀ x : W.pts, ∃ L : ℝ, ∀ p : ℝ × ℝ, L ≤ p.1 → ∀ i, s i (X.polar (φ x) p) = 0 := fun x => by
    obtain ⟨L, hL⟩ := (hφ x.1 x.2).exists_polar_mem (nhdsWithin_le_nhds (eventually_all.2 fun i => (h i).zero x.1 x.2))
    exact ⟨L, fun p hp => (hL p hp).2⟩
  choose L hL using h1
  let _ : Fintype W.pts := W.finite_pts.fintype
  refine ⟨∑ x, |L x| + 1, fun i x hx p hp => hL ⟨x, hx⟩ p ?_ i⟩
  have h2 := Finset.single_le_sum (f := fun x => |L x|) (fun i _ => abs_nonneg _) (Finset.mem_univ (⟨x, hx⟩ : W.pts))
  beta_reduce at h2
  linarith [le_abs_self (L ⟨x, hx⟩)]

variable (B ℓ m) in
/-- The subspace of these forms on the level `m`. -/
def offForms (hℓ : 2 ≤ ℓ) : Submodule ℝ ((B.sp ℓ hℓ) m) where
  carrier := {v | B.IsOffForm fun y => B.ev hℓ m y v}
  add_mem' {v w} h h' := by
    have := IsOffForm.add h h'
    change B.IsOffForm fun y => B.ev hℓ m y (v + w)
    simp only [map_add]; exact this
  zero_mem' := by
    change B.IsOffForm fun y => B.ev hℓ m y 0
    simp only [map_zero]; exact B.isOffForm_zero
  smul_mem' c v h := by
    have := IsOffForm.smul h c
    change B.IsOffForm fun y => B.ev hℓ m y (c • v)
    simp only [map_smul]; exact this

/-! ## 2. Forms which come from the half-cylinder -/

section Push

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A)

/-- The values of a tuple of test functions. -/
lemma val_test' {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) {ψ : Fin (finrank ℝ V) → ℝ × ℝ → ℝ} (hψ : ∀ i, IsTest (ψ i)) (p : ℝ × ℝ) :
    Mdl.val (V := V) (hd := hd) hk (fun i => toH k hd (hψ i)) p = ∑ i, ψ i p • Mdl.bas V i := by
  rw [Mdl.val_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evC_eq hk (toH k hd (hψ i)) (hψ i).smooth.continuous (hψ i).periodic ((hψ i).memLp 2).coeFn_toLp]

/-- **A form which comes from test functions is smooth and vanishes near the points with weights.** -/
theorem isOffForm_push (χ : W.Cut Φ.U) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) {ψ : Fin (finrank ℝ V) → ℝ × ℝ → ℝ} (hψ : ∀ i, IsTest (ψ i)) :
    B.IsOffForm (Φ.pushF χ.χ hk (fun i => toH k hd (hψ i) : Mdl.Sp V k hd)) := by
  set u : Mdl.Sp V k hd := fun i => toH k hd (hψ i) with hu
  let G : ℝ × ℝ → V := fun p => ∑ i, ψ i p • Mdl.bas V i
  have hG : ContDiff ℝ ∞ G := ContDiff.sum fun i _ => (hψ i).smooth.smul contDiff_const
  have hper : ∀ s t, G (s, t + 1) = G (s, t) := fun s t => by simp only [G, (hψ _).periodic]
  have hval : ∀ z ∈ Φ.U, z ∉ W.pts → Mdl.pval hk u (Φ.φ z) = G (SFT.cyl (Φ.φ z)) := fun z hz hzW => by
    conv_lhs => rw [← SFT.expPolar_cyl (Φ.ne_zero hz hzW)]
    rw [Mdl.pval_expPolar, val_test' hk hψ]
  have hform : B.IsForm (Φ.pushF χ.χ hk u) := ⟨fun y hy v => by
    by_cases hs : y ∈ tsupport χ.χ
    · rw [Frame.pushF, if_neg hy]; exact antiForm_anti B hy Φ.hφ (Φ.sub (χ.supp hs)) _ v
    · rw [Φ.pushF_off χ hk u hs]; simp, fun y hy => if_pos hy⟩
  refine ⟨hform, fun y hy => ?_, fun x hx => ?_⟩
  · by_cases hys : y ∈ tsupport χ.χ
    · have hU := χ.supp hys
      refine smAt_of_chart hform Φ.hφ (Φ.sub hU) hy ?_
      -- the coefficient on `∂_s`
      have hP : SmNear (Φ.push χ.χ hk u) y := by
        filter_upwards [(Φ.isOpen.mem_nhds hU), EndSystem.eventually_notMem hy, Filter.Eventually.eventually_nhds (p := fun z => z ∈ Φ.U) (Φ.isOpen.mem_nhds hU), (EndSystem.eventually_notMem hy).eventually_nhds] with z b1 b2 b3 b4
        have a2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ (fun z => G (SFT.cyl (Φ.φ z))) z := contMDiffAt_cyl (Φ.hφ.smooth z (Φ.sub b1)) (Φ.ne_zero b1 b2) hG.contMDiff hper
        refine ((χ.smooth z).smul ((Φ.smooth z b1 b2).clm_apply a2)).congr_of_eventuallyEq ?_
        filter_upwards [b3, b4] with z' c1 c2
        rw [Frame.push, hval z' c1 c2]; rfl
      let c : X.S → ℂ := fun z => (-2 * Real.pi * Φ.φ z)⁻¹
      have hc : SmNear c y := by
        filter_upwards [(Φ.isOpen.mem_nhds hU), EndSystem.eventually_notMem hy] with z b1 b2
        have a0 : (-2 * Real.pi * Φ.φ z : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) (Φ.ne_zero b1 b2)
        exact (contDiffAt_inv ℝ a0).contMDiffAt.comp z (smooth_ds Φ.hφ (Φ.sub b1)).self_of_nhds
      have hK : SmNear B.K y := (EndSystem.eventually_notMem hy).mono fun z hz => B.K_coeff.smooth z hz
      refine SmNear.congr (((hc.clm Complex.reCLM).smul hP).add ((hc.clm (-Complex.imCLM)).smul (hK.apply hP))) ?_
      filter_upwards [Φ.isOpen.mem_nhds hU, EndSystem.eventually_notMem hy] with z b1 b2
      have b3 : (-2 * Real.pi * Φ.φ z : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) (Φ.ne_zero b1 b2)
      have b4 := Φ.pushF_ds χ hk u b1 b2
      rw [NodedSurface.ds, form_vecK hform Φ.hφ (Φ.sub b1) b2] at b4
      set w := Φ.pushF χ.χ hk u z (X.vec Φ.φ z 1) with hw
      have b5 : B.P z w = w := hform.proj b2 _
      have b6 : B.K z (B.K z w) = -w := by rw [B.K_K z b2, b5]
      have b7 : c z * (-2 * Real.pi * Φ.φ z) = 1 := inv_mul_cancel₀ b3
      set d₀ : ℂ := -2 * Real.pi * Φ.φ z with hd₀
      have r1 : (c z).re * d₀.re - (c z).im * d₀.im = 1 := by simpa using congrArg Complex.re b7
      have r2 : (c z).re * d₀.im + (c z).im * d₀.re = 0 := by simpa using congrArg Complex.im b7
      change w = (c z).re • Φ.push χ.χ hk u z + (-(c z).im) • B.K z (Φ.push χ.χ hk u z)
      rw [← b4, map_sub, map_smul, map_smul, b6]
      have e : (c z).re • (d₀.re • w - d₀.im • B.K z w) + (-(c z).im) • (d₀.re • B.K z w - d₀.im • -w) =
          ((c z).re * d₀.re - (c z).im * d₀.im) • w - ((c z).re * d₀.im + (c z).im * d₀.re) • B.K z w := by module
      rw [e, r1, r2, one_smul, zero_smul, sub_zero]
    · refine SmNear.congr (smNear_const (0 : F) y) ?_
      filter_upwards [(isClosed_tsupport χ.χ).isOpen_compl.mem_nhds hys] with z hz
      rw [Φ.pushF_off χ hk u hz]; rfl
  · by_cases hxs : x ∈ tsupport χ.χ
    · -- near the centre the test functions vanish
      have hxx : x = Φ.x := Φ.pt x (χ.supp hxs) hx
      choose R hR using fun i => (hψ i).bddSupp
      obtain ⟨R₀, hR₀⟩ : ∃ R₀, ∀ i, R i ≤ R₀ := ⟨∑ i, |R i|, fun i => (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |R i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))⟩
      have h1 : ∀ᶠ z in 𝓝 x, ‖Φ.φ z‖ < Real.exp (-2 * Real.pi * max R₀ 0) := by
        have h2 : ContinuousAt (fun z => ‖Φ.φ z‖) x := (Φ.φ.continuousAt (Φ.sub (χ.supp hxs))).norm
        refine h2.eventually (gt_mem_nhds ?_)
        beta_reduce
        rw [hxx, Φ.hφ.2.1, norm_zero]; exact Real.exp_pos _
      filter_upwards [h1, Φ.isOpen.mem_nhds (χ.supp hxs)] with z a1 a2
      by_cases hz : z ∈ W.pts
      · exact hform.zero z hz
      · have h3 : max R₀ 0 < (SFT.cyl (Φ.φ z)).1 := by
          rw [← SFT.expPolar_cyl (Φ.ne_zero a2 hz), GWMemoir.norm_expPolar, Real.exp_lt_exp] at a1
          nlinarith [Real.pi_pos]
        have h4 : G (SFT.cyl (Φ.φ z)) = 0 := Finset.sum_eq_zero fun i _ => by
          rw [show SFT.cyl (Φ.φ z) = ((SFT.cyl (Φ.φ z)).1, (SFT.cyl (Φ.φ z)).2) from rfl, hR i _ _ (((hR₀ i).trans (le_max_left _ _)).trans_lt (h3.trans_le (le_abs_self _))), zero_smul]
        rw [Frame.pushF, if_neg hz, Frame.push, hval z a2 hz, h4, map_zero, smul_zero, map_zero]
    · filter_upwards [(isClosed_tsupport χ.χ).isOpen_compl.mem_nhds hxs] with z hz using Φ.pushF_off χ hk u hz

/-- **The forms which come from the half-cylinder are limits of such forms.** -/
theorem push_mem_closure' (χ : W.Cut Φ.U) {f : Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le →L[ℝ] (B.sp ℓ hℓ) m}
    (hf : ∀ u y, B.ev hℓ m y (f u) = (1 / 2 : ℝ) • Φ.pushF χ.χ (show 2 ≤ ℓ + m by omega) u y) (u : Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le) :
    f u ∈ (offForms B ℓ m hℓ).topologicalClosure := by
  have hD : Dense (univ.pi fun _ : Fin (finrank ℝ V) => {v : H (ℓ + m) (W.w_pos m Φ.x).le | ∃ ψ, ∃ hψ : IsTest ψ, v = toH (ℓ + m) (W.w_pos m Φ.x).le hψ}) :=
    dense_pi univ fun _ _ => dense_test (ℓ + m) _
  refine map_mem_closure f.continuous (hD u) fun w hw => ?_
  choose ψ hψ hw' using fun i => hw i (mem_univ i)
  have e : w = fun i => toH (ℓ + m) (W.w_pos m Φ.x).le (hψ i) := funext hw'
  have h1 := (isOffForm_push Φ χ (hd := (W.w_pos m Φ.x).le) (show 2 ≤ ℓ + m by omega) hψ).smul (1 / 2)
  rw [← e] at h1
  change B.IsOffForm fun y => B.ev hℓ m y (f w)
  simp only [hf]; exact h1

/-- `χ² ξ` comes from the half-cylinder. -/
lemma push_read' (χ : W.Cut Φ.U) {f : Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le →L[ℝ] (B.sp ℓ hℓ) m} {r : (B.sp ℓ hℓ) m →L[ℝ] Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le}
    (hf : ∀ u y, B.ev hℓ m y (f u) = (1 / 2 : ℝ) • Φ.pushF χ.χ (show 2 ≤ ℓ + m by omega) u y)
    (hr : ∀ ξ p, Mdl.val (show 2 ≤ ℓ + m by omega) (r ξ) p = Frame.rd Φ.φ (fun y => (2 * χ.χ y) • Φ.Λ' y (B.ev hℓ m y ξ (X.ds Φ.φ y))) p) (v : (B.sp ℓ hℓ) m) (y : X.S) :
    B.ev hℓ m y (f (r v)) = (χ.χ y * χ.χ y) • B.ev hℓ m y v := by
  have hk : 2 ≤ ℓ + m := by omega
  by_cases hy : y ∈ W.pts
  · rw [ev_of_pt hy, ev_of_pt hy, smul_zero]
  by_cases hs : y ∈ tsupport χ.χ
  · have hU := χ.supp hs
    obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl hU hy
    have f0 := (B.ev_mem_forms v).1
    refine Φ.form_ext (B.ev_mem_forms (f (r v))).1 (ξ' := (χ.χ y * χ.χ y) • fun y => B.ev hℓ m y v) (f0.smul _) hU hy ?_
    beta_reduce
    rw [hf, _root_.smul_apply, Φ.pushF_ds χ hk _ hU hy, Frame.push, ← hp, Mdl.pval_expPolar, hr, Φ.rd_mem hpU, hpy, map_smul, Φ.proj y hU hy, f0.proj hy, smul_smul, smul_smul,
      Pi.smul_apply, _root_.smul_apply]
    congr 1; ring
  · rw [hf, Φ.pushF_off χ hk _ hs, image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_smul, smul_zero]

end Push

/-! ## 3. Density -/

/-- A smooth point of the space of forms is a smooth form off the points with weights. -/
theorem smAt_ev {v : (B.sp ℓ hℓ) m} (hv : v ∈ (B.sp ℓ hℓ).smoothLvl m) {y : X.S} (hy : y ∉ W.pts) : SmAt (fun z => B.ev hℓ m z v) y := by
  have h1 := smNear_ev (B := B) (v := (B.sp ℓ hℓ).toBase m v) hv (hol_ch y) (hol_ch y).1 hy
  refine SmNear.congr h1 (Eventually.of_forall fun z => ?_)
  rw [B.ev_base]

/-- **The forms which are smooth and vanish near the points with weights are dense** in the forms of every level. -/
theorem dense_offForms (hB : B.IsMatched) (hA : B.IsZeroOrder A) (h : B.IsAsymptotic A) (hℓ : 2 ≤ ℓ) (m : ℕ) : Dense (offForms B ℓ m hℓ : Set ((B.sp ℓ hℓ) m)) := by
  classical
  have hE := h.exists_frame hB hA
  have key : ∀ x : W.pts, ∃ (χ : X.S → ℝ) (T : (B.sp ℓ hℓ) m → (B.sp ℓ hℓ) m), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ᶠ z in 𝓝 x.1, χ z = 1) ∧
      (∀ x' ∈ W.pts, x' ≠ x.1 → ∀ᶠ z in 𝓝 x', χ z = 0) ∧ (∀ v, T v ∈ (offForms B ℓ m hℓ).topologicalClosure) ∧
      ∀ v y, B.ev hℓ m y (T v) = (χ y * χ y) • B.ev hℓ m y v := fun x => by
    obtain ⟨U, hxU, V, i1, i2, i3, Φ, rfl⟩ := hE x.1 x.2
    obtain ⟨χ, h1⟩ := W.exists_cut (C := {x.1}) isClosed_singleton Φ.isOpen (singleton_subset_iff.2 hxU)
    obtain ⟨r, hr⟩ := Φ.exists_readForm χ hℓ m
    obtain ⟨f, hf⟩ := Φ.exists_pushForm χ hℓ m
    refine ⟨χ.χ, fun v => f (r v), χ.smooth, ?_, fun x' hx' hne => ?_, fun v => push_mem_closure' Φ χ hf _, fun v y => push_read' Φ χ hf hr v y⟩
    · filter_upwards [χ.near _ x.2] with z hz using hz.trans (h1 _ rfl)
    · have h2 : x' ∉ tsupport χ.χ := fun h => hne ((Φ.pt x' (χ.supp h) hx').trans (Φ.pt x.1 hxU x.2).symm)
      filter_upwards [(isClosed_tsupport χ.χ).isOpen_compl.mem_nhds h2] with z hz using image_eq_zero_of_notMem_tsupport hz
  choose χ T a1 a2 a3 a4 a5 using key
  let _ : Fintype W.pts := W.finite_pts.fintype
  have hs : ((B.sp ℓ hℓ).smoothLvl m : Set ((B.sp ℓ hℓ) m)) ⊆ (offForms B ℓ m hℓ).topologicalClosure := fun v hv => by
    let g : X.S → ℝ := fun y => 1 - ∑ x, χ x y * χ x y
    have hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ g := contMDiff_const.sub (contMDiff_finsetSum fun x _ => (a1 x).mul (a1 x))
    have e1 : ∀ y, B.ev hℓ m y (v - ∑ x, T x v) = g y • B.ev hℓ m y v := fun y => by
      rw [map_sub, map_sum, Finset.sum_congr rfl fun x _ => a5 x v y, ← Finset.sum_smul, sub_smul, one_smul]
    have h1 : v - ∑ x, T x v ∈ offForms B ℓ m hℓ := by
      refine ⟨(B.ev_mem_forms (v - ∑ x, T x v)).1, fun y hy => ?_, fun x hx => ?_⟩
      · have h2 : SmNear g y := Eventually.of_forall fun z => hg z
        refine SmNear.congr (h2.smul (smAt_ev hv hy)) (Eventually.of_forall fun z => ?_)
        beta_reduce
        rw [e1]; rfl
      · have h2 : ∀ᶠ z in 𝓝 x, ∀ x' : W.pts, x'.1 ≠ x → χ x' z = 0 := Filter.eventually_all.2 fun x' => by
          by_cases h : x'.1 = x
          · exact Eventually.of_forall fun _ h' => absurd h h'
          · filter_upwards [a3 x' x hx (Ne.symm h)] with z hz _ using hz
        filter_upwards [h2, a2 ⟨x, hx⟩] with z b1 b2
        have h3 : ∑ x', χ x' z * χ x' z = 1 := by
          rw [Finset.sum_eq_single ⟨x, hx⟩ (fun x' _ hne => by rw [b1 x' fun h => hne (Subtype.ext h), mul_zero]) fun h => absurd (Finset.mem_univ _) h, b2, mul_one]
        rw [e1, show g z = 0 by simp only [g, h3, sub_self], zero_smul]
    have h2 := add_mem ((offForms B ℓ m hℓ).le_topologicalClosure h1) (Submodule.sum_mem _ fun x _ => a4 x v : ∑ x, T x v ∈ (offForms B ℓ m hℓ).topologicalClosure)
    rwa [sub_add_cancel] at h2
  exact dense_closure.1 (((B.sp ℓ hℓ).dense_smooth m).mono hs)

/-! ## 4. Complements of the image -/

/-- **The forms can be taken zero on a set `Y`** if every form which is smooth and vanishes near the points with weights is, up to an element of the image of `T`, a form of the same kind which vanishes on
`Y`. -/
theorem exists_enough_off (hB : B.IsMatched) (hA : B.IsZeroOrder A) (h : B.IsAsymptotic A) (hℓ : 2 ≤ ℓ) {E : ScBanach} {T : ScOperator E (B.sp ℓ hℓ)} (hT : IsScFredholm T) {Y : Set X.S}
    (hY : ∀ v ∈ offForms B ℓ 0 hℓ, ∃ n ∈ offForms B ℓ 0 hℓ, (∀ y ∈ Y, B.ev hℓ 0 y n = 0) ∧ ∃ e, T 0 e = v - n) :
    ∃ (N : ℕ) (s : Fin N → X.S → E2 →L[ℝ] F), (∀ i, B.IsOffForm (s i)) ∧ (∀ i, ∀ y ∈ Y, s i y = 0) ∧ ∀ m, ∃ σ : Fin N → (B.sp ℓ hℓ) m, (∀ i y, B.ev hℓ m y (σ i) = s i y) ∧ LinearIndependent ℝ σ ∧
      IsCompl (LinearMap.range (T m : E m →ₗ[ℝ] (B.sp ℓ hℓ) m)) (Submodule.span ℝ (range σ)) := by
  classical
  obtain ⟨S⟩ := id hT
  set R := LinearMap.range (T 0 : E 0 →ₗ[ℝ] (B.sp ℓ hℓ) 0) with hR
  have hcl : IsClosed (R : Set ((B.sp ℓ hℓ) 0)) := (S.isFredholm 0).isClosed_range
  have hfd : FiniteDimensional ℝ (((B.sp ℓ hℓ) 0) ⧸ R) := (S.isFredholm 0).finite_coker
  have hr0 : ∀ r ∈ R, R.mkQ r = 0 := fun r hr => (Submodule.Quotient.mk_eq_zero R).2 hr
  have hπ : ∀ q, ∃ v ∈ offForms B ℓ 0 hℓ, (∀ y ∈ Y, B.ev hℓ 0 y v = 0) ∧ R.mkQ v = q := fun q => by
    obtain ⟨b, rfl⟩ := R.mkQ_surjective q
    obtain ⟨r, hr, n, hn, rfl⟩ := sup_range_eq_top_of_dense hcl (dense_offForms hB hA h hℓ 0) b
    obtain ⟨n', hn', h1, h2⟩ := hY n hn
    refine ⟨n', hn', h1, ?_⟩
    have h3 : R.mkQ (n - n') = 0 := hr0 _ h2
    rw [map_sub, sub_eq_zero] at h3
    rw [map_add, hr0 r hr, zero_add, h3]
  let b := Module.finBasis ℝ (((B.sp ℓ hℓ) 0) ⧸ R)
  choose v hv hvY hv' using fun i => hπ (b i)
  refine ⟨_, fun i y => B.ev hℓ 0 y (v i), hv, hvY, fun m => ?_⟩
  choose σ hσ using fun i => B.exists_form (hℓ := hℓ) ((hv i).mem_forms ℓ m)
  have hσv : ∀ i, (B.sp ℓ hℓ).toBase m (σ i) = v i := fun i => B.ev_inj fun y => by rw [B.ev_base, hσ]
  refine ⟨σ, hσ, ?_, ?_⟩
  · have h1 : LinearIndependent ℝ fun i => R.mkQ ((B.sp ℓ hℓ).toBase m (σ i)) := by simp only [hσv, hv']; exact b.linearIndependent
    exact LinearIndependent.of_comp (R.mkQ ∘ₗ ((B.sp ℓ hℓ).toBase m : (B.sp ℓ hℓ) m →ₗ[ℝ] (B.sp ℓ hℓ) 0)) h1
  · have hsum : ∀ c : Fin _ → ℝ, R.mkQ ((B.sp ℓ hℓ).toBase m (∑ i, c i • σ i)) = ∑ i, c i • b i := fun c => by
      simp only [map_sum, map_smul, hσv, hv']
    constructor
    · rw [Submodule.disjoint_def]
      rintro x ⟨e, rfl⟩ hx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
      have h1 := hsum c
      rw [hc] at h1
      have h2 : R.mkQ ((B.sp ℓ hℓ).toBase m (T m e)) = 0 := by
        rw [T.toBase_comm]; exact (Submodule.Quotient.mk_eq_zero R).2 ⟨_, rfl⟩
      have h3 := Fintype.linearIndependent_iff.1 b.linearIndependent c (h1.symm.trans h2)
      rw [← hc]; simp [h3]
    · rw [codisjoint_iff, eq_top_iff]
      rintro x -
      set c := b.repr (R.mkQ ((B.sp ℓ hℓ).toBase m x)) with hc
      have h1 : R.mkQ ((B.sp ℓ hℓ).toBase m (x - ∑ i, c i • σ i)) = 0 := by
        rw [map_sub, map_sub, hsum, sub_eq_zero]; exact (b.sum_repr _).symm
      obtain ⟨e, he⟩ := (Submodule.Quotient.mk_eq_zero R).1 h1
      obtain ⟨e', rfl⟩ := proposition_1_1_10 S (e := e) (m := m) ⟨_, he.symm⟩
      refine Submodule.mem_sup.2 ⟨T m e', ⟨e', rfl⟩, ∑ i, c i • σ i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
      have h2 : T m e' = x - ∑ i, c i • σ i := (B.sp ℓ hℓ).toBase_injective m (by rw [T.toBase_comm]; exact he)
      rw [h2, sub_add_cancel]

/-- **Finitely many smooth forms which vanish near the points with weights complement the image of an sc-Fredholm operator**, on all levels at once. -/
theorem exists_enough (hB : B.IsMatched) (hA : B.IsZeroOrder A) (h : B.IsAsymptotic A) (hℓ : 2 ≤ ℓ) {E : ScBanach} {T : ScOperator E (B.sp ℓ hℓ)} (hT : IsScFredholm T) :
    ∃ (N : ℕ) (s : Fin N → X.S → E2 →L[ℝ] F), (∀ i, B.IsOffForm (s i)) ∧ ∀ m, ∃ σ : Fin N → (B.sp ℓ hℓ) m, (∀ i y, B.ev hℓ m y (σ i) = s i y) ∧ LinearIndependent ℝ σ ∧
      IsCompl (LinearMap.range (T m : E m →ₗ[ℝ] (B.sp ℓ hℓ) m)) (Submodule.span ℝ (range σ)) := by
  obtain ⟨N, s, h1, -, h2⟩ := exists_enough_off (Y := ∅) hB hA h hℓ hT fun v hv => ⟨v, hv, fun _ h => h.elim, 0, by rw [map_zero, sub_self]⟩
  exact ⟨N, s, h1, h2⟩

end SFT.EndSystem.EndBundle
