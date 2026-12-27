import SFT.Orientation.SurfaceModel

/-!
# Compact operators and cut-off functions which move to the ends

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11.

The operator of a surface and the operator of a cylinder differ on an end of the surface by an operator which is compact, since the coefficients converge along the end. In the middle of a long neck such a difference is small in the norm. This is a statement on functionals:

* `tendsto_comp_compact`: if `c_i : Y → Y` are uniformly bounded and `‖g ∘ c_i‖ → 0` for every continuous functional `g`, then `‖L ∘ c_i‖ → 0` for every compact operator `L`.
* `exists_tail`: a functional on `H^{k,δ}(ℝ × S¹)` is small on the functions which vanish for `|s| ≤ n`, `n` large.
* **`tendsto_functional_psiR`**: the cut-off functions of the middle of the neck, `|s - R| ≤ 3` in the coordinates of the ends, satisfy the hypothesis; **`tendsto_compact_psiR`**: hence `‖L ψ_R‖ → 0` for `L` compact.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. Compact operators -/

/-- **Compact operators turn weak convergence of the adjoints into convergence in the norm.** -/
theorem tendsto_comp_compact {Y Z ι : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {l : Filter ι} {c : ι → Y →L[ℝ] Y} {C : ℝ} (hb : ∀ᶠ i in l, ‖c i‖ ≤ C)
    (hc : ∀ g : Y →L[ℝ] ℝ, Tendsto (fun i => ‖g ∘L c i‖) l (𝓝 0)) {L : Y →L[ℝ] Z} (hL : IsCompactOperator L) : Tendsto (fun i => ‖L ∘L c i‖) l (𝓝 0) := by
  obtain ⟨Q, hQ, hQ'⟩ := hL.image_closedBall_subset_compact |C|
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hcon
  have hf : ∃ᶠ i in l, ε ≤ ‖L ∘L c i‖ := by
    refine (not_eventually.1 hcon).mono fun i hi => ?_
    rw [dist_zero_right, norm_norm] at hi; exact not_lt.1 hi
  -- a filter on which the norm stays away from zero
  set l' := l ⊓ 𝓟 {i | ε ≤ ‖L ∘L c i‖} with hl'
  have : l'.NeBot := (frequently_mem_iff_neBot.1 hf)
  have h1 : ∀ i, ε ≤ ‖L ∘L c i‖ → ∃ y : Y, ‖y‖ < 1 ∧ ε / 2 < ‖L (c i y)‖ := fun i hi => by
    obtain ⟨y, hy, hy'⟩ := (L ∘L c i).exists_lt_apply_of_lt_opNorm (show ε / 2 < ‖L ∘L c i‖ by linarith)
    exact ⟨y, hy, hy'⟩
  choose! y hy hy' using h1
  have m : ∀ᶠ i in l', ε ≤ ‖L ∘L c i‖ := mem_inf_of_right (mem_principal_self _)
  have hK : ∀ᶠ i in l', L (c i (y i)) ∈ Q := by
    filter_upwards [m, (hb.filter_mono inf_le_left : ∀ᶠ i in l', ‖c i‖ ≤ C)] with i h2 h3
    refine hQ' ⟨c i (y i), ?_, rfl⟩
    rw [mem_closedBall_zero_iff]
    calc _ ≤ ‖c i‖ * ‖y i‖ := (c i).le_opNorm _
      _ ≤ |C| * 1 := mul_le_mul (h3.trans (le_abs_self C)) (hy i h2).le (norm_nonneg _) (abs_nonneg C)
      _ = |C| := mul_one _
  obtain ⟨z, -, hz⟩ := hQ.exists_mapClusterPt_of_frequently hK.frequently
  have hz1 : ε / 2 ≤ ‖z‖ := (isClosed_le continuous_const continuous_norm).mem_of_mapClusterPt hz (m.mono fun i hi => (hy' i hi).le)
  obtain ⟨g, hg1, hg2⟩ := exists_dual_vector ℝ z (lt_of_lt_of_le (by positivity) hz1).ne'
  have t1 : Tendsto (fun i => g (L (c i (y i)))) l' (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((hc (g ∘L L)).mono_left inf_le_left)
    filter_upwards [m] with i hi
    exact ((((g ∘L L) ∘L c i).le_opNorm (y i)).trans (mul_le_of_le_one_right (norm_nonneg _) (hy i hi).le))
  have t2 : MapClusterPt (g z) l' (fun i => g (L (c i (y i)))) := hz.continuousAt_comp g.continuous.continuousAt
  have t3 : g z = 0 := by
    by_contra hne
    obtain ⟨U, V, oU, oV, hU, hV, hUV⟩ := t2_separation hne
    obtain ⟨i, h1, h2⟩ := ((mapClusterPt_iff_frequently.1 t2 U (oU.mem_nhds hU)).and_eventually (t1.eventually (oV.mem_nhds hV))).exists
    exact disjoint_left.1 hUV h1 h2
  rw [hg2] at t3
  have : ‖z‖ = 0 := by simpa using t3
  linarith

/-! ## 2. Functionals on the Sobolev spaces -/

variable {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- The weighted derivatives of `χ u` vanish where `χ` does. -/
theorem wdv_mulHL_zero {χ : ℝ → ℝ} (hχ : Mult k χ) {r : ℝ} (h0 : ∀ s, |s| < r → χ s = 0) (u : H k hδ) (p : idx k) : ∀ᵐ x ∂cyl, |x.1| < r → (wdv (H.toSub (mulHL χ hχ u)) p) x = 0 := by
  have e : mulHL χ hχ u = mulH χ hχ u := H.ext_ae (by
    filter_upwards [val_mulHL χ hχ u, coeFn_mulχ χ hχ (H.toSub u : Lp ℝ 2 cyl)] with x h1 h2
    rw [h1]; exact h2.symm)
  rw [e]
  filter_upwards [coeFn_wdv (H.toSub (mulH χ hχ u)) p, dv_mulH hχ u p] with x h1 h2 hx
  rw [h1, h2]
  have hU : IsOpen {s : ℝ | |s| < r} := isOpen_lt continuous_abs continuous_const
  have : leib χ (Gu (H.toSub u)) p.1.1 p.1.2 x = 0 := by
    rw [leib]
    exact Finset.sum_eq_zero fun i _ => by rw [iteratedDeriv_zero_of hU h0 i hx]; simp
  rw [this, mul_zero]

/-- **A functional is small on the functions which live far out.** -/
theorem exists_tail (f : H k hδ →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ r : ℝ, ∀ (χ : ℝ → ℝ) (hχ : Mult k χ), (∀ s, |s| < r → χ s = 0) → ∀ u, |f (mulHL χ hχ u)| ≤ ε * ‖mulHL χ hχ u‖ := by
  classical
  -- the functional is given by an element of the sum of the `L²` spaces
  let Φ' : H k hδ →ₗᵢ[ℝ] PiLp 2 (fun _ : idx k => Lp ℝ 2 cyl) := ⟨ΦH k hδ, fun u => rfl⟩
  let eq := Φ'.equivRange
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range Φ'.toLinearMap) (f ∘L (eq.symm.toContinuousLinearEquiv : _ →L[ℝ] H k hδ))
  have g1 : ∀ u, g (ΦH k hδ u) = f u := fun u => by
    have := hg (eq u)
    refine this.trans ?_
    change f (eq.symm (eq u)) = f u
    rw [eq.symm_apply_apply]
  set v := (InnerProductSpace.toDual ℝ (PiLp 2 (fun _ : idx k => Lp ℝ 2 cyl))).symm g
  have g2 : ∀ w, g w = ∑ p, ⟪v p, w p⟫ := fun w => by
    rw [← InnerProductSpace.toDual_symm_apply, PiLp.inner_apply]
  have t : Tendsto (fun n : ℕ => ∑ p, ‖v p - cutR n (v p)‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (idx k)) fun p _ => tendsto_tail (v p)
  obtain ⟨n, hn⟩ := (t.eventually_lt_const hε).exists
  refine ⟨n + 1, fun χ hχ h0 u => ?_⟩
  set w := mulHL χ hχ u with hw
  rw [← g1, g2]
  have h1 : ∀ p : idx k, ⟪v p, ΦH k hδ w p⟫ = ⟪v p - cutR n (v p), ΦH k hδ w p⟫ := fun p => by
    rw [inner_sub_left, eq_comm, sub_eq_self, L2.inner_def]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [Polyfold.CylinderSobolev.coeFn_mulOp (indR n) (aesm_indR n) 1 (abs_indR_le n) (v p), wdv_mulHL_zero hχ h0 u p] with x h2 h3
    change ⟪(cutR n (v p)) x, (wdv (H.toSub w) p) x⟫ = 0
    by_cases hx : |x.1| ≤ n
    · rw [h3 (by linarith), inner_zero_right]
    · rw [cutR, h2, indR, indicator_of_notMem (by exact hx), zero_mul, inner_zero_left]
  calc |∑ p, ⟪v p, ΦH k hδ w p⟫| ≤ ∑ p, |⟪v p, ΦH k hδ w p⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, ‖v p - cutR n (v p)‖ * ‖w‖ := Finset.sum_le_sum fun p _ => by
        rw [h1]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_wdv_le w p) (norm_nonneg _))
    _ = (∑ p, ‖v p - cutR n (v p)‖) * ‖w‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ ε * ‖w‖ := mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

/-! ## 3. The middle of the neck -/

variable {n : ℕ}

theorem mult_shift_all {χ : ℝ → ℝ} (h : ∀ l, Mult l χ) (a : ℝ) (l : ℕ) : Mult l fun s => χ (s - a) := by
  refine ⟨(h l).smooth.comp (contDiff_id.sub contDiff_const), ?_⟩
  obtain ⟨C, hC⟩ := (h l).bdd
  refine ⟨C, fun i hi s => ?_⟩
  rw [iteratedDeriv_comp_sub_const]; exact hC i hi _

/-- The cut-off function of the neck in the coordinate of an end. -/
theorem shH_cut_shH {χ : ℝ → ℝ} (h : ∀ l, Mult l χ) (a : ℝ) (u : H k hδ) : shH a 0 (mulF k hδ _ (isCoef_of_s h) (shH (-a) 0 u)) = mulHL _ (mult_shift_all h a k) u := by
  rw [shH_mulF, shH_comp_shH, add_neg_cancel, add_zero, shH_zero_zero]
  exact mulF_eq_mulHL (mult_shift_all h a) u

/-- **The cut-off functions of the middle of the neck, seen by a functional.** -/
theorem tendsto_functional_psiR (g : P n k hδ →L[ℝ] ℝ) : Tendsto (fun R => ‖g ∘L psiR n k hδ R‖) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC, hC'⟩ := norm_loc_psi n k hδ k
  set C₀ := C * ‖ContinuousLinearMap.id ℝ (P n k hδ)‖
  have hC₀ : 0 ≤ C₀ := by positivity
  let f₁ : Fin n → H k hδ →L[ℝ] ℝ := fun i => g ∘L ContinuousLinearMap.inl ℝ (Fin n → H k hδ) (Fin n → H k hδ) ∘L ContinuousLinearMap.single ℝ (fun _ : Fin n => H k hδ) i
  let f₂ : Fin n → H k hδ →L[ℝ] ℝ := fun i => g ∘L ContinuousLinearMap.inr ℝ (Fin n → H k hδ) (Fin n → H k hδ) ∘L ContinuousLinearMap.single ℝ (fun _ : Fin n => H k hδ) i
  have hg : ∀ w : P n k hδ, g w = ∑ i, f₁ i (w.1 i) + ∑ i, f₂ i (w.2 i) := fun w => by
    have e1 : w = (w.1, 0) + (0, w.2) := Prod.ext (add_zero _).symm (zero_add _).symm
    conv_lhs => rw [e1, map_add]
    have s1 : g (w.1, 0) = ∑ i, f₁ i (w.1 i) := by
      conv_lhs => rw [show g (w.1, 0) = (g ∘L ContinuousLinearMap.inl ℝ (Fin n → H k hδ) (Fin n → H k hδ)) w.1 from rfl, ← Finset.univ_sum_single w.1, map_sum]
      rfl
    have s2 : g (0, w.2) = ∑ i, f₂ i (w.2 i) := by
      conv_lhs => rw [show g (0, w.2) = (g ∘L ContinuousLinearMap.inr ℝ (Fin n → H k hδ) (Fin n → H k hδ)) w.2 from rfl, ← Finset.univ_sum_single w.2, map_sum]
      rfl
    rw [s1, s2]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / (2 * (2 * n + 1) * (C₀ + 1)) with hε'
  have hp : 0 < ε' := by positivity
  choose r₁ hr₁ using fun i => exists_tail (f₁ i) hp
  choose r₂ hr₂ using fun i => exists_tail (f₂ i) hp
  refine ⟨∑ i, |r₁ i| + ∑ i, |r₂ i| + 3, fun R hR => ?_⟩
  have s0 : 0 ≤ ∑ i, |r₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have s0' : 0 ≤ ∑ i, |r₂ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR0 : 0 ≤ R := by linarith
  have b1 : ∀ i, r₁ i + 3 ≤ R := fun i => by
    have := Finset.single_le_sum (f := fun i => |r₁ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact (add_le_add_left ((le_abs_self (r₁ i)).trans this) 3).trans (by linarith)
  have b2 : ∀ i, r₂ i + 3 ≤ R := fun i => by
    have := Finset.single_le_sum (f := fun i => |r₂ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact (add_le_add_left ((le_abs_self (r₂ i)).trans this) 3).trans (by linarith)
  have hn : ∀ u, ‖psiR n k hδ R u‖ ≤ C₀ * ‖u‖ := fun u => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC' _ R hR0) (norm_nonneg _))
  have p1 : ∀ u i, (psiR n k hδ R u).1 i = mulHL _ (mult_shift_all mult_psi R k) (u.1 i) := fun u i => by
    refine Eq.trans ?_ (shH_cut_shH mult_psi R (u.1 i))
    change ((B n k hδ R).symm (psi₂ n k hδ (B n k hδ R u))).1 i = _
    rw [B_symm_apply]; rfl
  have p2 : ∀ u i, (psiR n k hδ R u).2 i = mulHL _ (mult_shift_all mult_psi (-R) k) (u.2 i) := fun u i => by
    have := shH_cut_shH (k := k) (hδ := hδ) mult_psi (-R) (u.2 i)
    rw [neg_neg] at this
    refine Eq.trans ?_ this
    change ((B n k hδ R).symm (psi₂ n k hδ (B n k hδ R u))).2 i = _
    rw [B_symm_apply]; rfl
  have q1 : ∀ i s, |s| < r₁ i → psi (s - R) = 0 := fun i s hs => psi_zero _ (by
    have h1 := (abs_lt.1 hs).2
    have h2 := b1 i
    rw [abs_of_neg (by linarith)]; linarith)
  have q2 : ∀ i s, |s| < r₂ i → psi (s - -R) = 0 := fun i s hs => psi_zero _ (by
    have h1 := (abs_lt.1 hs).1
    have h2 := b2 i
    rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith)
  rw [dist_zero_right, norm_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ 2 * n * (ε' * C₀) by positivity) fun u => ?_) ?_
  · change ‖g (psiR n k hδ R u)‖ ≤ _
    rw [hg, Real.norm_eq_abs]
    have k1 : ∀ i, |f₁ i ((psiR n k hδ R u).1 i)| ≤ ε' * (C₀ * ‖u‖) := fun i => by
      refine Eq.trans_le (by rw [p1]) ((hr₁ i _ (mult_shift_all mult_psi R k) (q1 i) (u.1 i)).trans (mul_le_mul_of_nonneg_left ?_ hp.le))
      rw [← p1]; exact ((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans (hn u)
    have k2 : ∀ i, |f₂ i ((psiR n k hδ R u).2 i)| ≤ ε' * (C₀ * ‖u‖) := fun i => by
      refine Eq.trans_le (by rw [p2]) ((hr₂ i _ (mult_shift_all mult_psi (-R) k) (q2 i) (u.2 i)).trans (mul_le_mul_of_nonneg_left ?_ hp.le))
      rw [← p2]; exact ((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans (hn u)
    have j1 := (Finset.abs_sum_le_sum_abs (fun i => f₁ i ((psiR n k hδ R u).1 i)) Finset.univ).trans (Finset.sum_le_sum fun i _ => k1 i)
    have j2 := (Finset.abs_sum_le_sum_abs (fun i => f₂ i ((psiR n k hδ R u).2 i)) Finset.univ).trans (Finset.sum_le_sum fun i _ => k2 i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at j1 j2
    refine (abs_add_le _ _).trans ((add_le_add j1 j2).trans (le_of_eq (by ring)))
  · have e : 2 * n * (ε' * C₀) = ε * (2 * n * C₀ / (2 * (2 * n + 1) * (C₀ + 1))) := by rw [hε']; ring
    rw [e]
    refine mul_lt_of_lt_one_right hε ?_
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg this hC₀]

/-- **`‖L ψ_R‖ → 0` for a compact operator `L`.** -/
theorem tendsto_compact_psiR {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {L : P n k hδ →L[ℝ] Z} (hL : IsCompactOperator L) : Tendsto (fun R => ‖L ∘L psiR n k hδ R‖) atTop (𝓝 0) := by
  obtain ⟨C, hC, hC'⟩ := norm_loc_psi n k hδ k
  exact tendsto_comp_compact (C := C * ‖ContinuousLinearMap.id ℝ (P n k hδ)‖) (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using hC' _ R hR) tendsto_functional_psiR hL

end SFT.Orientation
