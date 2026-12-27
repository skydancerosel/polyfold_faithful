import SFT.Building.PiecesNearHol

/-!
# Ends and necks near those of a building: gradients and loops

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (gluing with `β`); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147,
Lectures 7, 8 (the maps `(r, c^x, c^y, m, ϑ, h)` at an interface).  `H³ ⊂ C¹` on the cylinder is Sobolev's theorem.

* `exists_fderiv_evP`, `exists_fderiv_evN`: the elements of `H^{3,δ₀}` of the half-cylinders are differentiable for `s > 0`, with the gradient bounded by the norm; `tail_evP`, `tail_evN`: they are small for
  large `s`.
* `NearAt B ρ f s`: at the circle `s` the map `f` has gradient at most `B`, and its loop is `ρ`-near the loop of a trivial cylinder.
* `exists_fderiv_stdEnd`: trivial cylinders have bounded gradient, uniformly in the constants.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT

/-! ## 1. The gradient of the remainders -/

/-- **`H³ ⊂ C¹` on the cylinder**, with the bound for the gradient. -/
theorem exists_fderiv_evC {d : ℝ} (hd : 0 ≤ d) : ∃ C, 0 ≤ C ∧ ∀ (u : H 3 hd) (p : ℝ × ℝ), ‖fderiv ℝ (evC (by norm_num) u) p‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h1⟩ := abs_repC_le (hd := hd) (le_refl 2)
  refine ⟨C * (‖dsH 2 hd‖ + ‖dtH 2 hd‖), by positivity, fun u p => ?_⟩
  obtain ⟨h2, h3⟩ := evC_deriv (le_refl 2) u p
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have a1 : |fderiv ℝ (evC (by norm_num) u) p (1, 0)| ≤ C * (‖dsH 2 hd‖ * ‖u‖) := by
    rw [← h2]; exact (h1 _ _).trans (mul_le_mul_of_nonneg_left ((dsH 2 hd).le_opNorm u) hC)
  have a2 : |fderiv ℝ (evC (by norm_num) u) p (0, 1)| ≤ C * (‖dtH 2 hd‖ * ‖u‖) := by
    rw [← h3]; exact (h1 _ _).trans (mul_le_mul_of_nonneg_left ((dtH 2 hd).le_opNorm u) hC)
  have b1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have b2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  conv_lhs => rw [e, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have c1 := mul_le_mul b1 a1 (abs_nonneg _) (norm_nonneg v)
  have c2 := mul_le_mul b2 a2 (abs_nonneg _) (norm_nonneg v)
  nlinarith

section Ev

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- A function whose coordinates are differentiable with small gradients. -/
lemma exists_fderiv_of_crd : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ × ℝ → Tgt N) (p : ℝ × ℝ) (A : ℝ), 0 ≤ A → (∀ c, DifferentiableAt ℝ (fun q => crd c (f q)) p ∧ ‖fderiv ℝ (fun q => crd c (f q)) p‖ ≤ A) →
    DifferentiableAt ℝ f p ∧ ‖fderiv ℝ f p‖ ≤ C * A := by
  refine ⟨‖((crdE N).symm : (Option (Fin N) → ℝ) →L[ℝ] Tgt N)‖, norm_nonneg _, fun f p A hA h => ?_⟩
  have h1 : HasFDerivAt (fun q => crdE N (f q)) (ContinuousLinearMap.pi fun c => fderiv ℝ (fun q => crd c (f q)) p) p := hasFDerivAt_pi.2 fun c => (h c).1.hasFDerivAt
  have h2 : HasFDerivAt f (((crdE N).symm : (Option (Fin N) → ℝ) →L[ℝ] Tgt N) ∘L ContinuousLinearMap.pi fun c => fderiv ℝ (fun q => crd c (f q)) p) p := by
    have h3 := ((crdE N).symm : (Option (Fin N) → ℝ) →L[ℝ] Tgt N).hasFDerivAt.comp p h1
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun q => ((crdE N).symm_apply_apply (f q)).symm)
  refine ⟨h2.differentiableAt, ?_⟩
  rw [h2.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ hA fun v => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c =>
    ((fderiv ℝ (fun q => crd c (f q)) p).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h c).2 (norm_nonneg v))) (norm_nonneg _))

/-- **The gradient at a positive end.** -/
theorem exists_fderiv_evP : ∃ C, 0 ≤ C ∧ ∀ (h : (posSc N δ h0 hmono) 0) (p : ℝ × ℝ), 0 < p.1 → DifferentiableAt ℝ (evP h) p ∧ ‖fderiv ℝ (evP h) p‖ ≤ C * ‖h‖ := by
  obtain ⟨C₁, h1, h2⟩ := exists_fderiv_evC (δ_nonneg δ h0 hmono 0)
  obtain ⟨C₂, h3, h4⟩ := exists_fderiv_of_crd (N := N)
  obtain ⟨C₃, h5, h6⟩ := (qPo 3 δ h0 hmono 0).exists_preimage_norm_le (Submodule.mkQ_surjective _)
  refine ⟨C₂ * (C₁ * C₃), by positivity, fun h p hp => ?_⟩
  choose u hu hu' using fun c => h6 (h c)
  have e : h = fun c => qPo 3 δ h0 hmono 0 (u c) := (funext hu).symm
  have h7 := h4 (evP h) p (C₁ * C₃ * ‖h‖) (by positivity) fun c => ?_
  · rwa [mul_assoc]
  have h8 : (fun q => crd c (evP h q)) =ᶠ[𝓝 p] evC (by norm_num) (u c) := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    change crd c (halfP h (upP q)) = _
    rw [e, crd_halfP_mk, upP_eq (le_of_lt hq)]; rfl
  refine ⟨((contDiff_evC (le_refl 3) (u c)).differentiable one_ne_zero p).congr_of_eventuallyEq h8, ?_⟩
  rw [h8.fderiv_eq]
  refine (h2 (u c) p).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hu' c).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm h c) h5.le)) h1

/-- **The gradient at a negative end**, in the coordinates `(-s, -t)`. -/
theorem exists_fderiv_evN : ∃ C, 0 ≤ C ∧ ∀ (h : (negSc N δ h0 hmono) 0) (p : ℝ × ℝ), 0 < p.1 → DifferentiableAt ℝ (evN h) p ∧ ‖fderiv ℝ (evN h) p‖ ≤ C * ‖h‖ := by
  obtain ⟨C₁, h1, h2⟩ := exists_fderiv_evC (δ_nonneg δ h0 hmono 0)
  obtain ⟨C₂, h3, h4⟩ := exists_fderiv_of_crd (N := N)
  obtain ⟨C₃, h5, h6⟩ := (qNo 3 δ h0 hmono 0).exists_preimage_norm_le (Submodule.mkQ_surjective _)
  refine ⟨C₂ * (C₁ * C₃), by positivity, fun h p hp => ?_⟩
  choose u hu hu' using fun c => h6 (h c)
  have e : h = fun c => qNo 3 δ h0 hmono 0 (u c) := (funext hu).symm
  have h7 := h4 (evN h) p (C₁ * C₃ * ‖h‖) (by positivity) fun c => ?_
  · rwa [mul_assoc]
  have h8 : (fun q => crd c (evN h q)) =ᶠ[𝓝 p] fun q => evC (by norm_num) (u c) (-q) := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    change crd c (halfN h (dnP q)) = _
    rw [e, crd_halfN_mk, dnP_eq (le_of_lt hq), ← AddCircle.coe_neg]; rfl
  have h9 := ((contDiff_evC (le_refl 3) (u c)).differentiable one_ne_zero (-p)).hasFDerivAt.comp p (hasFDerivAt_id p).neg
  refine ⟨h9.differentiableAt.congr_of_eventuallyEq h8, ?_⟩
  rw [(h9.congr_of_eventuallyEq h8).fderiv]
  refine le_trans ?_ ((h2 (u c) (-p)).trans ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hu' c).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm h c) h5.le)) h1

/-- The elements at a positive end are small for large `s`. -/
theorem tail_evP (h : (posSc N δ h0 hmono) 0) {ε : ℝ} (hε : 0 < ε) : ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖evP h p‖ ≤ ε := by
  obtain ⟨u, rfl⟩ := exists_repP h
  obtain ⟨C₂, h3, h4⟩ := exists_bound_ofCrd (N := N)
  choose r hr using fun c => repC_small (two_le_three_add 0) (u c) (show 0 < ε / (C₂ + 1) by positivity)
  refine ⟨∑ c, |r c|, Finset.sum_nonneg fun c _ => abs_nonneg _, fun p hp => (h4 _ (ε / (C₂ + 1)) (by positivity) fun c => ?_).trans ?_⟩
  · have h5 : r c ≤ p.1 := (le_abs_self _).trans ((Finset.single_le_sum (fun c _ => abs_nonneg (r c)) (Finset.mem_univ c)).trans hp)
    have h6 : 0 ≤ p.1 := (Finset.sum_nonneg fun c _ => abs_nonneg (r c)).trans hp
    change |crd c (halfP _ (upP p))| ≤ _
    rw [crd_halfP_mk, upP_eq h6]
    exact hr c _ (h5.trans (le_abs_self _))
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-- The elements at a negative end are small for large `s`. -/
theorem tail_evN (h : (negSc N δ h0 hmono) 0) {ε : ℝ} (hε : 0 < ε) : ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖evN h p‖ ≤ ε := by
  obtain ⟨u, rfl⟩ := exists_repN h
  obtain ⟨C₂, h3, h4⟩ := exists_bound_ofCrd (N := N)
  choose r hr using fun c => repC_small (two_le_three_add 0) (u c) (show 0 < ε / (C₂ + 1) by positivity)
  refine ⟨∑ c, |r c|, Finset.sum_nonneg fun c _ => abs_nonneg _, fun p hp => (h4 _ (ε / (C₂ + 1)) (by positivity) fun c => ?_).trans ?_⟩
  · have h5 : r c ≤ p.1 := (le_abs_self _).trans ((Finset.single_le_sum (fun c _ => abs_nonneg (r c)) (Finset.mem_univ c)).trans hp)
    have h6 : 0 ≤ p.1 := (Finset.sum_nonneg fun c _ => abs_nonneg (r c)).trans hp
    change |crd c (halfN _ (dnP p))| ≤ _
    rw [crd_halfN_mk, dnP_eq h6]
    exact hr c _ (by rw [abs_neg]; exact h5.trans (le_abs_self _))
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

end Ev

/-! ## 2. Loops near those of a trivial cylinder -/

variable {N : ℕ}

/-- **At the circle `s` the map `f` is near a trivial cylinder**: `f` is differentiable with gradient at most `B`, and its loop is `ρ`-near the loop of a trivial cylinder, which may depend on `s`. -/
def NearAt (γ : ℝ → RN N) (τ : ℝ) (κ : ℤ) (B ρ : ℝ) (f : ℝ × ℝ → Tgt N) (s : ℝ) : Prop :=
  (∃ c m : ℝ, ∀ t, ‖f (s, t) - stdEnd γ τ κ c m (s, t)‖ ≤ ρ) ∧ ∀ t, DifferentiableAt ℝ f (s, t) ∧ ‖fderiv ℝ f (s, t)‖ ≤ B

lemma NearAt.mono {γ : ℝ → RN N} {τ : ℝ} {κ : ℤ} {B B' ρ ρ' : ℝ} {f : ℝ × ℝ → Tgt N} {s : ℝ} (h : NearAt γ τ κ B ρ f s) (hB : B ≤ B') (hρ : ρ ≤ ρ') : NearAt γ τ κ B' ρ' f s :=
  ⟨by obtain ⟨c, m, h1⟩ := h.1; exact ⟨c, m, fun t => (h1 t).trans hρ⟩, fun t => ⟨(h.2 t).1, (h.2 t).2.trans hB⟩⟩

/-- The gradient of the trivial cylinders is bounded uniformly in the constants. -/
theorem exists_fderiv_stdEnd {γ : ℝ → RN N} (hγ : ContDiff ℝ ∞ γ) (hper : ∀ t, γ (t + 1) = γ t) (τ : ℝ) (κ : ℤ) : ∃ C, 0 ≤ C ∧ ∀ c m p, ‖fderiv ℝ (stdEnd γ τ κ c m) p‖ ≤ C := by
  obtain ⟨C, hC, h1⟩ := exists_loop_bound hγ hper 1
  have h2 : ∀ t, ‖fderiv ℝ (fun x : ℝ × ℝ => γ (x.2 + 0)) (0, t)‖ ≤ C := fun t => by rw [← norm_iteratedFDeriv_one]; exact h1 0 (0, t)
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (0 : ℝ × ℝ →L[ℝ] ℝ).prod ((κ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let A' : ℝ × ℝ →L[ℝ] ℝ := τ • ContinuousLinearMap.fst ℝ ℝ ℝ
  refine ⟨‖A'‖ + C * ‖A‖, by positivity, fun c m p => ?_⟩
  have h3 : HasFDerivAt (fun x : ℝ × ℝ => ((0 : ℝ), (κ : ℝ) * x.2 + m)) A p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (κ : ℝ)).add_const m)
  have h4 : HasFDerivAt (fun x : ℝ × ℝ => γ (x.2 + 0)) (fderiv ℝ (fun x : ℝ × ℝ => γ (x.2 + 0)) (0, κ * p.2 + m)) (0, κ * p.2 + m) :=
    ((hγ.comp (contDiff_snd.add contDiff_const)).differentiable (by simp) _).hasFDerivAt
  have h5 : HasFDerivAt (stdEnd γ τ κ c m) (A'.prod (fderiv ℝ (fun x : ℝ × ℝ => γ (x.2 + 0)) (0, κ * p.2 + m) ∘L A)) p := by
    refine (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul τ).add_const c).prodMk ?_
    have h6 := h4.comp p h3
    simpa only [comp_def, add_zero] using h6
  rw [h5.fderiv]
  have h7 : ‖fderiv ℝ (fun x : ℝ × ℝ => γ (x.2 + 0)) (0, κ * p.2 + m) ∘L A‖ ≤ C * ‖A‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (h2 _) (norm_nonneg _))
  rw [ContinuousLinearMap.opNorm_prod]
  exact max_le (le_add_of_nonneg_right (by positivity)) (h7.trans (le_add_of_nonneg_left (norm_nonneg _)))

end SFT
