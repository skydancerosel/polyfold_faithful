import SFT.Building.IndexCloseSec
import SFT.Building.BuildingLinearized

/-!
# The smooth forms on the closed surface are dense

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The forms with values in the trivial bundle, with weights at the punctures and at the nodal points, contain the smooth forms on the closed surface; these are dense. Off the points with weights the
smooth points of the sc-Banach space are smooth; near a point with weights a form is read on the half-cylinder, where the test functions are dense.

* `contMDiffAt_ev`: a smooth point of the space of forms is smooth off the points with weights.
* `isSmoothF_of_off`: a form which is smooth off the points with weights and zero near them extends smoothly.
* `smoothForms`: the subspace of the smooth forms; `push_mem_closure`: forms which come from the half-cylinder are in its closure.
* **`dense_smoothForms`**: the smooth forms are dense.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {ℓ : ℕ} {hℓ : 2 ≤ ℓ}

/-! ## 1. Forms which are smooth off the points with weights -/

/-- **A form which is smooth off the points with weights and vanishes near them** extends smoothly. -/
theorem isSmoothF_of_off {ξ : X.S → E2 →L[ℝ] F} (h : (triv W F).IsForm ξ) (h0 : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, ξ z = 0)
    (h1 : ∀ y ∉ W.pts, ∃ (x : X.S) (φ : OpenPartialHomeomorph X.S ℂ), X.IsHolChart φ x ∧ y ∈ φ.source ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun z => ξ z (X.vec φ z 1)) y) : IsSmoothF W ξ := by
  -- the coefficient is smooth in every coordinate
  have key : ∀ {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ}, X.IsHolChart φ x → ∀ y ∈ φ.source, y ∉ W.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun z => ξ z (X.vec φ z 1)) y := by
    intro x φ hφ y hy hyW
    obtain ⟨x', φ', hφ', hy', a1⟩ := h1 y hyW
    refine (smooth_csmul (smooth_conj (hφ'.smooth_factor hφ hy' hy (contMDiffAt_const (c := (1 : ℂ))))) a1).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hy, φ'.open_source.mem_nhds hy', EndSystem.eventually_notMem hyW] with z b1 b2 b3
    rw [← form_vec h hφ' b2 b3, hφ'.vec_dφ b2]
  refine ⟨h, fun y => ?_⟩
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  by_cases hy : y ∈ W.pts
  · refine ⟨φ, hφ, fun _ => 0, Eventually.of_forall fun _ => contMDiffAt_const, ?_⟩
    filter_upwards [h0 y hy] with z hz _
    rw [hz]; rfl
  · refine ⟨φ, hφ, fun z => ξ z (X.vec φ z 1), ?_, Eventually.of_forall fun _ _ => rfl⟩
    filter_upwards [φ.open_source.mem_nhds hφ.1, EndSystem.eventually_notMem hy] with z a1 a2 using key hφ z a1 a2

/-- **A smooth point of the space of forms is smooth** off the points with weights. -/
theorem contMDiffAt_ev {v : ((triv W F).sp ℓ hℓ) 0} (hv : v ∈ ((triv W F).sp ℓ hℓ).smooth) {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {y : X.S} (hy : y ∈ φ.source)
    (hyW : y ∉ W.pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun z => (triv W F).ev hℓ 0 z v (X.vec φ z 1)) y := by
  have h1 : ∀ k : ℕ, ∀ z ∈ φ.source, z ∉ W.pts → SobInvHloc (ℓ + k) (fun z => (triv W F).ev hℓ 0 z v (X.vec φ z 1)) z := fun k z hz hzW => by
    obtain ⟨w, hw⟩ := ((triv W F).sp ℓ hℓ).mem_smoothLvl_iff.1 (show v ∈ ((triv W F).sp ℓ hℓ).smoothLvl 0 from hv) k
    have h2 := (triv W F).ev_mem_forms w
    obtain ⟨φ', a1, a2⟩ := h2.2.2 z hzW
    have h3 := h2.1.hloc_change hzW a1 hφ a1.1 hz (Eventually.of_forall fun _ => contMDiffAt_const) one_ne_zero (Eventually.of_forall fun _ => contMDiffAt_const) a2 (c' := fun _ => 1)
    refine NodedSurface.hloc_congr h3 (Eventually.of_forall fun z' => ?_)
    beta_reduce
    rw [← (triv W F).ev_base w z', hw]; rfl
  have h2 : ∀ᶠ z in 𝓝 y, z ∈ φ.source ∧ z ∉ W.pts := Filter.Eventually.and (φ.open_source.mem_nhds hy) (EndSystem.eventually_notMem hyW)
  have h3 : ∀ᶠ z in 𝓝 y, ContinuousAt (fun z => (triv W F).ev hℓ 0 z v (X.vec φ z 1)) z := by
    filter_upwards [h2.eventually_nhds] with z hz
    exact (NodedSurface.mdiff_of_hloc (k := ℓ + 1) (by omega) (hz.mono fun z' h' => h1 1 z' h'.1 h'.2)).continuousAt
  exact contMDiffAt_of_hloc h3 fun k => ⟨ℓ + k, by omega, (NodedSurface.isHlocNear_iff_model h3).2 (h1 k y hy hyW)⟩

/-! ## 2. The subspace of the smooth forms -/

lemma IsSmoothF.add {ξ ξ' : X.S → E2 →L[ℝ] F} (h : IsSmoothF W ξ) (h' : IsSmoothF W ξ') : IsSmoothF W (ξ + ξ') := by
  refine ⟨h.form.add h'.form, fun y => ?_⟩
  obtain ⟨φ, hφ, r, a1, a2⟩ := h.read y
  obtain ⟨r', b1, b2⟩ := h'.read_chart hφ hφ.1
  refine ⟨φ, hφ, fun z => r z + r' z, ?_, ?_⟩
  · filter_upwards [a1, b1] with z c1 c2 using c1.add c2
  · filter_upwards [a2, b2] with z c1 c2 hz
    rw [Pi.add_apply, _root_.add_apply, c1 hz, c2 hz]

lemma IsSmoothF.smul {ξ : X.S → E2 →L[ℝ] F} (h : IsSmoothF W ξ) (c : ℝ) : IsSmoothF W (c • ξ) := by
  refine ⟨h.form.smul c, fun y => ?_⟩
  obtain ⟨φ, hφ, r, a1, a2⟩ := h.read y
  refine ⟨φ, hφ, fun z => c • r z, ?_, ?_⟩
  · filter_upwards [a1] with z c1 using (contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := c)).smul c1
  · filter_upwards [a2] with z c1 hz
    rw [Pi.smul_apply, _root_.smul_apply, c1 hz]

variable (W F) in
/-- **The smooth forms** in the space of the forms of level `0`. -/
def smoothForms (hℓ : 2 ≤ ℓ) : Submodule ℝ (((triv W F).sp ℓ hℓ) 0) where
  carrier := {v | IsSmoothF W fun y => (triv W F).ev hℓ 0 y v}
  add_mem' {v w} h h' := by
    have := IsSmoothF.add h h'
    change IsSmoothF W fun y => (triv W F).ev hℓ 0 y (v + w)
    simp only [map_add]; exact this
  zero_mem' := by
    change IsSmoothF W fun y => (triv W F).ev hℓ 0 y 0
    simp only [map_zero]
    exact isSmoothF_of_off ⟨fun y hy v => by simp, fun _ _ => rfl⟩ (fun _ _ => Eventually.of_forall fun _ => rfl) fun y _ => by
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
      exact ⟨y, φ, hφ, hφ.1, contMDiffAt_const⟩
  smul_mem' c v h := by
    have := IsSmoothF.smul h c
    change IsSmoothF W fun y => (triv W F).ev hℓ 0 y (c • v)
    simp only [map_smul]; exact this

/-! ## 3. Forms which come from the half-cylinder -/

section Push

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A : X.S → F →L[ℝ] E2 →L[ℝ] F} (Φ : (triv W F).Frame V A)

/-- The values of a tuple of test functions. -/
lemma val_test {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) {ψ : Fin (finrank ℝ V) → ℝ × ℝ → ℝ} (hψ : ∀ i, IsTest (ψ i)) (p : ℝ × ℝ) :
    Mdl.val (V := V) (hd := hd) hk (fun i => toH k hd (hψ i)) p = ∑ i, ψ i p • Mdl.bas V i := by
  rw [Mdl.val_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evC_eq hk (toH k hd (hψ i)) (hψ i).smooth.continuous (hψ i).periodic ((hψ i).memLp 2).coeFn_toLp]

/-- **A form which comes from test functions is smooth on the closed surface.** -/
theorem isSmoothF_push (χ : W.Cut Φ.U) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) {ψ : Fin (finrank ℝ V) → ℝ × ℝ → ℝ} (hψ : ∀ i, IsTest (ψ i)) :
    IsSmoothF W (Φ.pushF χ.χ hk (fun i => toH k hd (hψ i) : Mdl.Sp V k hd)) := by
  set u : Mdl.Sp V k hd := fun i => toH k hd (hψ i) with hu
  let G : ℝ × ℝ → V := fun p => ∑ i, ψ i p • Mdl.bas V i
  have hG : ContDiff ℝ ∞ G := ContDiff.sum fun i _ => (hψ i).smooth.smul contDiff_const
  have hper : ∀ s t, G (s, t + 1) = G (s, t) := fun s t => by simp only [G, (hψ _).periodic]
  have hval : ∀ z ∈ Φ.U, z ∉ W.pts → Mdl.pval hk u (Φ.φ z) = G (SFT.cyl (Φ.φ z)) := fun z hz hzW => by
    conv_lhs => rw [← SFT.expPolar_cyl (Φ.ne_zero hz hzW)]
    rw [Mdl.pval_expPolar, val_test hk hψ]
  have hform : (triv W F).IsForm (Φ.pushF χ.χ hk u) := ⟨fun y hy v => by
    by_cases hs : y ∈ tsupport χ.χ
    · rw [Frame.pushF, if_neg hy]; exact antiForm_anti _ hy Φ.hφ (Φ.sub (χ.supp hs)) _ v
    · rw [Φ.pushF_off χ hk u hs]; simp, fun y hy => if_pos hy⟩
  refine isSmoothF_of_off hform (fun x hx => ?_) fun y hy => ?_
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
  · by_cases hys : y ∈ tsupport χ.χ
    · have hU := χ.supp hys
      refine ⟨Φ.x, Φ.φ, Φ.hφ, Φ.sub hU, ?_⟩
      have a0 : (-2 * Real.pi * Φ.φ y : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) (Φ.ne_zero hU hy)
      have a1 := smooth_conj ((contDiffAt_inv ℝ a0).contMDiffAt.comp y (smooth_ds Φ.hφ (Φ.sub hU)).self_of_nhds)
      have a2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ (fun z => G (SFT.cyl (Φ.φ z))) y := contMDiffAt_cyl (Φ.hφ.smooth y (Φ.sub hU)) (Φ.ne_zero hU hy) hG.contMDiff hper
      have a3 := (χ.smooth y).smul ((Φ.smooth y hU hy).clm_apply a2)
      refine (smooth_csmul a1 a3).congr_of_eventuallyEq ?_
      filter_upwards [Φ.isOpen.mem_nhds hU, EndSystem.eventually_notMem hy] with z b1 b2
      have b3 : (-2 * Real.pi * Φ.φ z : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) (Φ.ne_zero b1 b2)
      have b4 := Φ.pushF_ds χ hk u b1 b2
      rw [NodedSurface.ds, form_vec hform Φ.hφ (Φ.sub b1) b2] at b4
      have b5 : (starRingEnd ℂ) (-2 * Real.pi * Φ.φ z) ≠ 0 := fun h => b3 ((map_eq_zero _).1 h)
      have b6 : (starRingEnd ℂ) ((-2 * Real.pi * Φ.φ z)⁻¹) • Φ.push χ.χ hk u z = Φ.pushF χ.χ hk u z (X.vec Φ.φ z 1) := by
        rw [← b4, smul_smul, ← map_mul, inv_mul_cancel₀ b3, map_one, one_smul]
      rw [← b6, Frame.push, hval z b1 b2]; rfl
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
      refine ⟨y, φ, hφ, hφ.1, contMDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_⟩
      filter_upwards [(isClosed_tsupport χ.χ).isOpen_compl.mem_nhds hys] with z hz
      rw [Φ.pushF_off χ hk u hz]; rfl

/-- **The forms which come from the half-cylinder are limits of smooth forms.** -/
theorem push_mem_closure (χ : W.Cut Φ.U) {f : Mdl.Sp V (ℓ + 0) (W.w_pos 0 Φ.x).le →L[ℝ] ((triv W F).sp ℓ hℓ) 0}
    (hf : ∀ u y, (triv W F).ev hℓ 0 y (f u) = (1 / 2 : ℝ) • Φ.pushF χ.χ (show 2 ≤ ℓ + 0 by omega) u y) (u : Mdl.Sp V (ℓ + 0) (W.w_pos 0 Φ.x).le) :
    f u ∈ (smoothForms W F hℓ).topologicalClosure := by
  have hD : Dense (univ.pi fun _ : Fin (finrank ℝ V) => {v : H (ℓ + 0) (W.w_pos 0 Φ.x).le | ∃ ψ, ∃ hψ : IsTest ψ, v = toH (ℓ + 0) (W.w_pos 0 Φ.x).le hψ}) :=
    dense_pi univ fun _ _ => dense_test (ℓ + 0) _
  refine map_mem_closure f.continuous (hD u) fun w hw => ?_
  choose ψ hψ hw' using fun i => hw i (mem_univ i)
  have e : w = fun i => toH (ℓ + 0) (W.w_pos 0 Φ.x).le (hψ i) := funext hw'
  have h1 := (isSmoothF_push Φ χ (hd := (W.w_pos 0 Φ.x).le) (show 2 ≤ ℓ + 0 by omega) hψ).smul (1 / 2)
  rw [← e] at h1
  change IsSmoothF W fun y => (triv W F).ev hℓ 0 y (f w)
  simp only [hf]; exact h1

/-- `χ² ξ` comes from the half-cylinder. -/
lemma push_read (χ : W.Cut Φ.U) {f : Mdl.Sp V (ℓ + 0) (W.w_pos 0 Φ.x).le →L[ℝ] ((triv W F).sp ℓ hℓ) 0} {r : ((triv W F).sp ℓ hℓ) 0 →L[ℝ] Mdl.Sp V (ℓ + 0) (W.w_pos 0 Φ.x).le}
    (hf : ∀ u y, (triv W F).ev hℓ 0 y (f u) = (1 / 2 : ℝ) • Φ.pushF χ.χ (show 2 ≤ ℓ + 0 by omega) u y)
    (hr : ∀ ξ p, Mdl.val (show 2 ≤ ℓ + 0 by omega) (r ξ) p = Frame.rd Φ.φ (fun y => (2 * χ.χ y) • Φ.Λ' y ((triv W F).ev hℓ 0 y ξ (X.ds Φ.φ y))) p) (v : ((triv W F).sp ℓ hℓ) 0) (y : X.S) :
    (triv W F).ev hℓ 0 y (f (r v)) = (χ.χ y * χ.χ y) • (triv W F).ev hℓ 0 y v := by
  have hk : 2 ≤ ℓ + 0 := by omega
  by_cases hy : y ∈ W.pts
  · rw [ev_of_pt hy, ev_of_pt hy, smul_zero]
  by_cases hs : y ∈ tsupport χ.χ
  · have hU := χ.supp hs
    obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl hU hy
    have f0 := ((triv W F).ev_mem_forms v).1
    refine Φ.form_ext ((triv W F).ev_mem_forms (f (r v))).1 (ξ' := (χ.χ y * χ.χ y) • fun y => (triv W F).ev hℓ 0 y v) (f0.smul _) hU hy ?_
    beta_reduce
    rw [hf, _root_.smul_apply, Φ.pushF_ds χ hk _ hU hy, Frame.push, ← hp, Mdl.pval_expPolar, hr, Φ.rd_mem hpU, hpy, map_smul, Φ.proj y hU hy, f0.proj hy, smul_smul, smul_smul,
      Pi.smul_apply, _root_.smul_apply]
    congr 1; ring
  · rw [hf, Φ.pushF_off χ hk _ hs, image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_smul, smul_zero]

end Push

/-! ## 4. Density -/

/-- **The smooth forms on the closed surface are dense** in the forms of level `0`. -/
theorem dense_smoothForms (hℓ : 2 ≤ ℓ) : Dense (smoothForms W F hℓ : Set (((triv W F).sp ℓ hℓ) 0)) := by
  classical
  have hE := (isAsymptotic_const W (frameMulI F) frameMulI_sq).exists_frame (isMatched_const W _ _) (isZeroOrder_zero _)
  -- the frames, the cut-off functions and the operators at the points with weights
  have key : ∀ x : W.pts, ∃ (χ : X.S → ℝ) (T : ((triv W F).sp ℓ hℓ) 0 → ((triv W F).sp ℓ hℓ) 0), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ᶠ z in 𝓝 x.1, χ z = 1) ∧
      (∀ x' ∈ W.pts, x' ≠ x.1 → ∀ᶠ z in 𝓝 x', χ z = 0) ∧ (∀ v, T v ∈ (smoothForms W F hℓ).topologicalClosure) ∧
      ∀ v y, (triv W F).ev hℓ 0 y (T v) = (χ y * χ y) • (triv W F).ev hℓ 0 y v := fun x => by
    obtain ⟨U, hxU, V, i1, i2, i3, Φ, rfl⟩ := hE x.1 x.2
    obtain ⟨χ, h1⟩ := W.exists_cut (C := {x.1}) isClosed_singleton Φ.isOpen (singleton_subset_iff.2 hxU)
    obtain ⟨r, hr⟩ := Φ.exists_readForm χ hℓ 0
    obtain ⟨f, hf⟩ := Φ.exists_pushForm χ hℓ 0
    refine ⟨χ.χ, fun v => f (r v), χ.smooth, ?_, fun x' hx' hne => ?_, fun v => push_mem_closure Φ χ hf _, fun v y => push_read Φ χ hf hr v y⟩
    · filter_upwards [χ.near _ x.2] with z hz using hz.trans (h1 _ rfl)
    · have h2 : x' ∉ tsupport χ.χ := fun h => hne ((Φ.pt x' (χ.supp h) hx').trans (Φ.pt x.1 hxU x.2).symm)
      filter_upwards [(isClosed_tsupport χ.χ).isOpen_compl.mem_nhds h2] with z hz using image_eq_zero_of_notMem_tsupport hz
  choose χ T a1 a2 a3 a4 a5 using key
  let _ : Fintype W.pts := W.finite_pts.fintype
  -- the smooth points are in the closure
  have hs : (((triv W F).sp ℓ hℓ).smooth : Set (((triv W F).sp ℓ hℓ) 0)) ⊆ (smoothForms W F hℓ).topologicalClosure := fun v hv => by
    let g : X.S → ℝ := fun y => 1 - ∑ x, χ x y * χ x y
    have hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ g := contMDiff_const.sub (contMDiff_finsetSum fun x _ => (a1 x).mul (a1 x))
    have e1 : ∀ y, (triv W F).ev hℓ 0 y (v - ∑ x, T x v) = g y • (triv W F).ev hℓ 0 y v := fun y => by
      rw [map_sub, map_sum, Finset.sum_congr rfl fun x _ => a5 x v y, ← Finset.sum_smul, sub_smul, one_smul]
    have f0 := ((triv W F).ev_mem_forms v).1
    have h1 : v - ∑ x, T x v ∈ smoothForms W F hℓ := by
      refine isSmoothF_of_off ((triv W F).ev_mem_forms (v - ∑ x, T x v)).1 (fun x hx => ?_) fun y hy => ?_
      · have h2 : ∀ᶠ z in 𝓝 x, ∀ x' : W.pts, x'.1 ≠ x → χ x' z = 0 := Filter.eventually_all.2 fun x' => by
          by_cases h : x'.1 = x
          · exact Eventually.of_forall fun _ h' => absurd h h'
          · filter_upwards [a3 x' x hx (Ne.symm h)] with z hz _ using hz
        filter_upwards [h2, a2 ⟨x, hx⟩] with z b1 b2
        have h3 : ∑ x', χ x' z * χ x' z = 1 := by
          rw [Finset.sum_eq_single ⟨x, hx⟩ (fun x' _ hne => by rw [b1 x' fun h => hne (Subtype.ext h), mul_zero]) fun h => absurd (Finset.mem_univ _) h, b2, mul_one]
        rw [e1, show g z = 0 by simp only [g, h3, sub_self], zero_smul]
      · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
        refine ⟨y, φ, hφ, hφ.1, ?_⟩
        refine ((hg y).smul (contMDiffAt_ev hv hφ hφ.1 hy)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        beta_reduce
        rw [e1]; rfl
    have h2 := add_mem ((smoothForms W F hℓ).le_topologicalClosure h1) (Submodule.sum_mem _ fun x _ => a4 x v : ∑ x, T x v ∈ (smoothForms W F hℓ).topologicalClosure)
    rwa [sub_add_cancel] at h2
  have h3 : Dense (((triv W F).sp ℓ hℓ).smooth : Set (((triv W F).sp ℓ hℓ) 0)) := ((triv W F).sp ℓ hℓ).dense_smooth 0
  exact dense_closure.1 (h3.mono hs)

end SFT.EndSystem.EndBundle
