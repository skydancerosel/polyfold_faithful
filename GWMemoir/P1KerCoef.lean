import GWMemoir.S2LinDeriv
import GWMemoir.S2DegRegConf

/-!
# The zeroth-order coefficient of `D f_id(0)` vanishes for the standard structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (1) (p. 118) at `η = 0`, for `sphere3`, `Q = S²` with the radial local addition,
`J = jStd`, at the centre `u = id`.  In the disc block `(i, d, k)` the linearization
`D f_id(0) h` has the zeroth-order part `β ∑_l ∂_{c_l} P_{kd}(a, 0) rec_l h`
(`GWMemoir.coeFn_s2DF_disc`), with

  `P(x, c) = Γ̃(x, c)⁻¹ ½ (D₁ s2E (x, c) + J̃(s2E (x, c)) D₁ s2E (x, c) j̃(x))`

in the chart of `S²` at the disc centre.  For `J = jStd` this part is `0`:

* `D₂ s2E (x', 0) = 1` for every `x'` (`GWMemoir.s2_D2_zero`), so the mixed second derivative
  `∂_x ∂_c s2E (x, 0)` vanishes, and by the symmetry of second derivatives so does
  `∂_c D₁ s2E (x, 0)` (**`p1k_hasFDerivAt_D1`**);
* the reading `J̃ = s2J jStd z` of the standard structure is constant on the chart
  (`GWMemoir.S2DegLin.s2J_rot_const`), so `J̃(s2E (x, c)) = J̃(x)`;
* `P(x, 0) = ½ (1 + J̃ J̃) = 0`, so the derivative of `Γ̃⁻¹` does not contribute.

Hence `∂_c P(x, 0) = 0` (**`p1k_hasFDerivAt_s2Pm`**), and the cut-off coefficients of the block
map have vanishing `c`-derivatives at the points `(a(p), 0)` of the closed disc
(**`p1k_pG_s2gP`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Polyfold

/-! ## 1. The mixed second derivative of the local addition in a chart -/

/-- **`∂_c D₁ s2E (x, c) = 0` at `c = 0`**: the base derivative of the local addition read in a
chart has vanishing fibre derivative along the zero section. -/
theorem p1k_hasFDerivAt_D1 (z : S2) (x : E2) :
    HasFDerivAt (fun c : E2 => s2D1 z (x, c)) (0 : E2 →L[ℝ] E2 →L[ℝ] E2) 0 := by
  set f := s2E z
  have hcd : ContDiffAt ℝ ∞ f (x, 0) :=
    (contDiffOn_s2E z).contDiffAt ((isOpen_s2Dom z).mem_nhds (zero_mem_s2Dom z x))
  have hsym : IsSymmSndFDerivAt ℝ f (x, 0) := hcd.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ f) (x, 0) :=
    (hcd.fderiv_right (m := 1) (by
      change (((1 : ℕ∞) : ℕ∞ω) + 1) ≤ ((⊤ : ℕ∞) : ℕ∞ω); exact_mod_cast le_top)).differentiableAt
      one_ne_zero
  set D2 := fderiv ℝ (fderiv ℝ f) (x, 0)
  -- the mixed derivative `D2 (inl k) (inr h)` vanishes
  have hmix : ∀ h k : E2, D2 (ContinuousLinearMap.inl ℝ E2 E2 k)
      (ContinuousLinearMap.inr ℝ E2 E2 h) = 0 := by
    intro h k
    have hΦ : HasFDerivAt (fun x' : E2 => fderiv ℝ f (x', 0))
        (D2.comp (ContinuousLinearMap.inl ℝ E2 E2)) x :=
      hd2.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : E2))
    have hψ := (ContinuousLinearMap.apply ℝ E2 (ContinuousLinearMap.inr ℝ E2 E2 h)).hasFDerivAt.comp
      x hΦ
    have hconst : (fun x' : E2 => (ContinuousLinearMap.apply ℝ E2
        (ContinuousLinearMap.inr ℝ E2 E2 h)) (fderiv ℝ f (x', 0))) = fun _ => h := by
      funext x'
      change (fderiv ℝ f (x', 0)).comp (ContinuousLinearMap.inr ℝ E2 E2) h = h
      change s2D2 z (x', 0) h = h
      rw [s2_D2_zero]; rfl
    rw [Function.comp_def, hconst] at hψ
    have e := congrArg (fun T => T k) (hψ.unique (hasFDerivAt_const h x))
    simpa using e
  -- the derivative of `c ↦ D₁ s2E (x, c)`
  have hD : HasFDerivAt (fun c : E2 => fderiv ℝ f (x, c))
      (D2.comp (ContinuousLinearMap.inr ℝ E2 E2)) 0 :=
    hd2.hasFDerivAt.comp (0 : E2) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (0 : E2))
  have h1 := ((ContinuousLinearMap.compL ℝ E2 (E2 × E2) E2).flip
    (ContinuousLinearMap.inl ℝ E2 E2)).hasFDerivAt.comp (0 : E2) hD
  have e : ((ContinuousLinearMap.compL ℝ E2 (E2 × E2) E2).flip
      (ContinuousLinearMap.inl ℝ E2 E2)).comp (D2.comp (ContinuousLinearMap.inr ℝ E2 E2)) = 0 := by
    ext h k : 2
    change D2 (ContinuousLinearMap.inr ℝ E2 E2 h) (ContinuousLinearMap.inl ℝ E2 E2 k) = 0
    rw [hsym.eq]
    exact hmix h k
  rw [e] at h1
  exact h1

/-! ## 2. The zeroth-order coefficient -/

lemma p1k_s2J_const (z : S2) (w w' : E2) : s2J jStd z w = s2J jStd z w' := by
  obtain ⟨b, -, hb⟩ := S2DegLin.s2J_rot_const z
  rw [hb, hb]

/-- **`∂_c P(x, 0) = 0` for `J = jStd`.** -/
theorem p1k_hasFDerivAt_s2Pm (z : S2) (x : E2) :
    HasFDerivAt (fun c : E2 => s2Pm jStd z (x, c)) (0 : E2 →L[ℝ] E2 →L[ℝ] E2) 0 := by
  set R := s2J jStd z x
  set M : E2 → E2 →L[ℝ] E2 := fun c => (1 / 2 : ℝ) • (s2D1 z (x, c) + R ∘L s2D1 z (x, c) ∘L R)
  have hfun : (fun c : E2 => s2Pm jStd z (x, c)) =
      fun c => Ring.inverse (s2Gam jStd z (x, c)) ∘L M c := by
    funext c
    simp only [s2Pm, M, R]
    rw [p1k_s2J_const z (s2E z (x, c)) x]
  -- `M` has derivative `0` at `0`
  set T : (E2 →L[ℝ] E2) →L[ℝ] (E2 →L[ℝ] E2) := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.compL ℝ E2 E2 E2 R).comp ((ContinuousLinearMap.compL ℝ E2 E2 E2).flip R))
  have hM : HasFDerivAt M (0 : E2 →L[ℝ] E2 →L[ℝ] E2) 0 := by
    have h := T.hasFDerivAt.comp (0 : E2) (p1k_hasFDerivAt_D1 z x)
    rw [ContinuousLinearMap.comp_zero] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun c => ?_)
    simp only [Function.comp_apply, T, M, _root_.smul_apply,
      _root_.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  have hM0 : M 0 = 0 := by
    simp only [M, s2_D1_zero, ContinuousLinearMap.id_comp]
    rw [s2J_sq, add_neg_cancel, smul_zero]
  -- the inverse of the transport is differentiable at `0`
  have hgood : (x, (0 : E2)) ∈ s2Good jStd z :=
    ⟨zero_mem_s2Dom z x, by rw [mem_preimage, s2Gam_zero]; exact isUnit_one⟩
  have hInv : DifferentiableAt ℝ (fun c : E2 => Ring.inverse (s2Gam jStd z (x, c))) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun xc => Ring.inverse (s2Gam jStd z xc)) (x, 0) :=
      (contDiffOn_s2GamInv jStd z).contDiffAt (isOpen_s2Good.mem_nhds hgood)
    exact (h1.differentiableAt (by simp)).comp (0 : E2)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (0 : E2)).differentiableAt
  have h := hInv.hasFDerivAt.clm_comp hM
  rw [hM0] at h
  simp only [ContinuousLinearMap.comp_zero, map_zero, ContinuousLinearMap.zero_comp,
    add_zero] at h
  rw [hfun]
  exact h

/-! ## 3. The cut-off coefficients at `(a(p), 0)` -/

lemma p1k_s2cv_line (p : ℝ × ℝ) (l : Fin (Module.finrank ℝ E2)) (t : ℝ) :
    s2cv (s2y0 p + t • NcAny.eV (Sum.inr l)) = t • Module.finBasis ℝ E2 l := by
  have e : s2y0 p + t • NcAny.eV (Sum.inr l) =
      Sum.elim (fun m => s2aPt m p) (fun l' => t * (if l = l' then 1 else 0)) := by
    funext m
    cases m with
    | inl m => simp [s2y0, NcAny.eV]
    | inr l' => simp [s2y0, NcAny.eV]
  rw [e, s2cv_elim, ncAny_vec]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma p1k_s2pt_line {p : ℝ × ℝ} (hp : p ∈ closedDisc) (l : Fin (Module.finrank ℝ E2)) (t : ℝ) :
    s2pt (s2y0 p + t • NcAny.eV (Sum.inr l)) = p := by
  have e : s2y0 p + t • NcAny.eV (Sum.inr l) =
      Sum.elim (fun m => s2aPt m p) (fun l' => t * (if l = l' then 1 else 0)) := by
    funext m
    cases m with
    | inl m => simp [s2y0, NcAny.eV]
    | inr l' => simp [s2y0, NcAny.eV]
  rw [e]
  exact s2pt_aPt hp _

/-- **For `J = jStd` the `c`-derivatives of the coefficient `P_{kd}` vanish at `(a(p), 0)`**, `p`
in the closed disc. -/
theorem p1k_pG_s2gP (z : S2) (ε ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ → (sphere3.place z ε p, c) ∈ s2Good jStd z)
    {p : ℝ × ℝ} (hp : p ∈ closedDisc) (k : Fin (Module.finrank ℝ E2)) (d : Fin 2)
    (l : Fin (Module.finrank ℝ E2)) :
    NcAny.pG (s2gP jStd z ε ε₀ k d) (Sum.inr l) (s2y0 p) = 0 := by
  set G := s2gP jStd z ε ε₀ k d
  have hG : ContDiff ℝ ∞ G := contDiff_s2gP jStd z ε ε₀ hε₀ hW k d
  set v := NcAny.eV (ι := Fin 2 ⊕ Fin (Module.finrank ℝ E2)) (Sum.inr l)
  set γ : ℝ → (Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) := fun t => s2y0 p + t • v
  have hγ : HasDerivAt γ v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (s2y0 p)
    rw [one_smul] at this
    exact this
  have hγ0 : γ 0 = s2y0 p := by simp [γ]
  have h1 : HasDerivAt (G ∘ γ) (fderiv ℝ G (s2y0 p) v) 0 := by
    have := (hG.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    rwa [hγ0] at this
  -- near `t = 0`, `G (γ t) = e_k*(P(place p, t b_l) e_d)`
  set b := Module.finBasis ℝ E2 l
  set x := sphere3.place z ε p
  have hev : (fun t : ℝ => crd k (s2Pm jStd z (x, t • b) (EuclideanSpace.single d 1))) =ᶠ[𝓝 0]
      G ∘ γ := by
    have hc : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • b‖ ≤ ε₀ / 2 := by
      have hcont : Continuous fun t : ℝ => ‖t • b‖ := (continuous_id.smul continuous_const).norm
      have h0 : ‖(0 : ℝ) • b‖ < ε₀ / 2 := by rw [zero_smul, norm_zero]; positivity
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h0)] with t ht using ht.le
    filter_upwards [hc] with t ht
    have hpt := p1k_s2pt_line hp l t
    have hcv := p1k_s2cv_line p l t
    simp only [Function.comp_apply, γ, G]
    rw [s2gP_eq hε₀ (by rw [hpt]; exact hp) (by rw [hcv]; exact ht), s2xc, hpt, hcv]
  have h2 : HasDerivAt (fun t : ℝ => crd k (s2Pm jStd z (x, t • b) (EuclideanSpace.single d 1)))
      0 0 := by
    have hl : HasDerivAt (fun t : ℝ => t • b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
    have hP : HasFDerivAt (fun c : E2 => s2Pm jStd z (x, c)) (0 : E2 →L[ℝ] E2 →L[ℝ] E2)
        ((0 : ℝ) • b) := by rw [zero_smul]; exact p1k_hasFDerivAt_s2Pm z x
    have h3 := hP.comp_hasDerivAt (0 : ℝ) hl
    have h4 := ((crdL k).comp (ContinuousLinearMap.apply ℝ E2
      (EuclideanSpace.single d (1 : ℝ)))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, crdL_apply, _root_.zero_apply,
      map_zero] at h4
    exact h4
  have h5 : HasDerivAt (G ∘ γ) 0 0 := h2.congr_of_eventuallyEq hev.symm
  exact h1.unique h5

end GWMemoir
