import SFT.Building.EndLocalization
import SFT.Orbit.SmoothFamily
import SFT.Orbit.CylinderDerivative
import GWMemoir.NodeFibInj
import GWMemoir.General.CylinderClasses

/-!
# Nonlinear differential operators of first order on a disc without weights

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1 and §18.3; Hofer–Wysocki–Zehnder,
*Applications of Polyfold Theory I*, §4.4 (the part of the Cauchy–Riemann operator away from the nodes and the punctures).

* `evC_deriv`, `fnC_deriv`: the operators `∂_s`, `∂_t` on the spaces `H^{k,δ}` of the (half-)cylinder give the classical derivatives of the
  continuous representatives.
* `rd`: a map on the surface in a holomorphic coordinate; `contDiffAt_rd`: it is of class `C¹` off the points of `W`, for `ℓ ≥ 3`.
* `fnC_compOn`: the values of the composition with a smooth function, at every point.
* **`exists_firstOrder`**: let `g(p, z, f, D)` be smooth, `p` in an open set of a finite-dimensional space, `κ` a cut-off function on the disc `φ` with
  `κ(0) = 0`. Then `(p, h) ↦ κ(z) g(p, z, h, Dh)`, `z = φ(y)`, `Dh` the derivative of `h ∘ φ⁻¹`, maps the space of the maps of class
  `H^{ℓ+1+m}` to the one of class `H^{ℓ+m}`, `ℓ ≥ 2`, and is `C^∞` on every level, jointly in `p` and `h`.

In the proof the disc without its center is a half-cylinder in the coordinates `z = e^{-2π(s+it)}`, and `κ(0) = 0` makes the support compact.
`GWMemoir/General/CylinderClasses.lean` is imported for the comparison of the weak and the classical derivatives (`CylClass.fderiv_s`, `fderiv_t`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (S1)
open SFT.Orbit

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

/-! ## 1. The derivatives of the continuous representatives -/

section Deriv

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- The representative of an element of `H^{k,d}` is in the class of functions of the regularity theory. -/
lemma cylClass_evC (hk : 2 ≤ k) (u : H k hd) : CylClass k d (evC hk u) where
  cont := continuous_evC hk u
  per := evC_per hk u
  cls L := by
    have h1 : P1WiH k d (evC hk u) := ⟨hd, u, evC_ae hk u⟩
    refine (h1.smul (L 1)).congr' fun p => ?_
    have h2 : L (evC hk u p) = evC hk u p * L 1 := by
      conv_lhs => rw [← mul_one (evC hk u p), ← smul_eq_mul, map_smul, smul_eq_mul]
    rw [h2, mul_comm]

lemma contDiff_evC (hk : 3 ≤ k) (u : H k hd) : ContDiff ℝ 1 (evC (by omega) u) :=
  (cylClass_evC (by omega) u).contDiff_one hk

/-- `∂_s u` and `∂_t u` are the classical derivatives. -/
theorem evC_deriv (hk : 2 ≤ k) (a : H (k + 1) hd) (p : ℝ × ℝ) :
    evC hk (dsH k hd a) p = fderiv ℝ (evC (by omega) a) p (1, 0) ∧ evC hk (dtH k hd a) p = fderiv ℝ (evC (by omega) a) p (0, 1) := by
  have h1 := cylClass_evC (show 2 ≤ k + 1 by omega) a
  obtain ⟨h2, h3⟩ := CylClass.fderiv_aux hk h1 hd a (evC_ae _ a)
  have h4 := h1.fderiv_s hk
  have h5 := h1.fderiv_t hk
  exact ⟨congrFun (evC_eq hk _ h4.cont h4.per h2) p, congrFun (evC_eq hk _ h5.cont h5.per h3) p⟩

variable {I J : Set ℝ} {E E' : ScBanach} {M : SobModel I E} {N : SobModel I E'}

/-- **The derivatives of an element of the half-cylinder**: if the function `G` gives the values of `w` over `J`, the values of
`∂_s w` and `∂_t w` over the interior `I` are the derivatives of `G`. -/
theorem fnC_deriv (h : DerivPair M N) (hI : HalfSet I J) {m : ℕ} (hk : 2 ≤ M.k m) (w : E m) {G : ℝ × ℝ → ℝ}
    (hG : ∀ (s : J) (t : ℝ), s.1 ∈ I → fnC J M hk w (s, (t : S1)) = G (s, t)) (s : J) (hs : s.1 ∈ I) (t : ℝ) :
    fnC J N (h.two_le m) (h.ds m w) (s, (t : S1)) = fderiv ℝ G (s, t) (1, 0) ∧
      fnC J N (h.two_le m) (h.dt m w) (s, (t : S1)) = fderiv ℝ G (s, t) (0, 1) := by
  let a : H (N.k m + 1) (N.δ_nonneg m) := inclH (N.δ_nonneg m) (M.δ_nonneg m) (h.succ_le m) (h.δ_le m) (M.lift w)
  have h1 : evC (show 2 ≤ N.k m + 1 by have := h.two_le m; omega) a = evC hk (M.lift w) :=
    evC_congr_val _ _ (valCLM_inclH (N.δ_nonneg m) (M.δ_nonneg m) (h.succ_le m) (h.δ_le m) (M.lift w))
  have h2 : fderiv ℝ (evC hk (M.lift w)) (s, t) = fderiv ℝ G (s, t) := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (hI.isOpen.mem_nhds hs)] with q hq
    exact hG ⟨q.1, hI.sub hq⟩ q.2 hq
  obtain ⟨h3, h4⟩ := evC_deriv (h.two_le m) a (s, t)
  rw [h1, h2] at h3 h4
  constructor
  · rw [← h3]
    exact congrFun (fnC_π N hI (h.two_le m) (h.dsT m (M.lift w))) (s, (t : S1))
  · rw [← h4]
    exact congrFun (fnC_π N hI (h.two_le m) (h.dtT m (M.lift w))) (s, (t : S1))

/-- The inclusion does not change the values. -/
lemma fnC_incl (h : DerivPair M N) (hI : HalfSet I J) {m : ℕ} (hk : 2 ≤ M.k m) (w : E m) (s : J) (t : ℝ) :
    fnC J N (h.two_le m) (h.incl m w) (s, (t : S1)) = fnC J M hk w (s, (t : S1)) := by
  refine (congrFun (fnC_π N hI (h.two_le m) (h.inclT m (M.lift w))) (s, (t : S1))).trans ?_
  exact congrFun (evC_congr_val (h.two_le m) hk (valCLM_inclH (N.δ_nonneg m) (M.δ_nonneg m) (Nat.le_of_succ_le (h.succ_le m))
    (h.δ_le m) (M.lift w))) (s, t)

end Deriv

/-! ## 2. The polar coordinates -/

section Polar

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma hasFDerivAt_expPolar' (p : ℝ × ℝ) : ∃ L : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt expPolar L p ∧
    L (1, 0) = -(2 * Real.pi * expPolar p) ∧ L (0, 1) = -(2 * Real.pi * expPolar p) * Complex.I := by
  refine ⟨_, nodeFib_hasFDerivAt_expPolar p, ?_, ?_⟩
  · simp [expPolar]; ring
  · simp [expPolar]; ring

/-- The linear map `D : ℂ → F` with `D(∂_s) = a`, `D(∂_t) = b` at `z = e^{-2π(s+it)}`, where `∂_s = -2πz`, `∂_t = -2πiz`. -/
def polD (z : ℂ) (a b : F) : ℂ →L[ℝ] F :=
  (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (-(2 * Real.pi * z))⁻¹)).smulRight a +
    (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (-(2 * Real.pi * z))⁻¹)).smulRight b

lemma polD_eq {z : ℂ} (hz : z ≠ 0) (D : ℂ →L[ℝ] F) :
    polD z (D (-(2 * Real.pi * z))) (D (-(2 * Real.pi * z) * Complex.I)) = D := by
  have h0 : -(2 * Real.pi * z) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hz, this]
  refine ContinuousLinearMap.ext fun v => ?_
  set u : ℂ := -(2 * Real.pi * z)
  change (u⁻¹ * v).re • D u + (u⁻¹ * v).im • D (u * Complex.I) = D v
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  rw [Complex.real_smul, Complex.real_smul]
  have h1 : ((u⁻¹ * v).re : ℂ) * u + (u⁻¹ * v).im * (u * Complex.I) = u * (u⁻¹ * v) := by
    conv_rhs => rw [← Complex.re_add_im (u⁻¹ * v)]
    ring
  rw [h1, mul_inv_cancel_left₀ h0]

lemma contDiffAt_polD {z : ℂ} (hz : z ≠ 0) (a b : F) :
    ContDiffAt ℝ ∞ (fun x : ℂ × F × F => polD x.1 x.2.1 x.2.2) (z, a, b) := by
  have h0 : -(2 * Real.pi * z) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hz, this]
  have h1 : ContDiffAt ℝ ∞ (fun x : ℂ × F × F => ContinuousLinearMap.mul ℝ ℂ (-(2 * Real.pi * x.1))⁻¹) (z, a, b) := by
    refine (ContinuousLinearMap.contDiff _).contDiffAt.comp (z, a, b) ?_
    exact ((contDiffAt_inv ℝ h0).comp (z, a, b) (f := fun x : ℂ × F × F => -(2 * Real.pi * x.1))
      ((contDiff_const.mul contDiff_fst).neg).contDiffAt)
  have h2 : ∀ (L : ℂ →L[ℝ] ℝ) (f : ℂ × F × F → F), ContDiff ℝ ∞ f →
      ContDiffAt ℝ ∞ (fun x => (L.comp (ContinuousLinearMap.mul ℝ ℂ (-(2 * Real.pi * x.1))⁻¹)).smulRight (f x)) (z, a, b) :=
    fun L f hf => ((ContinuousLinearMap.smulRightL ℝ ℂ F).isBoundedBilinearMap.contDiff.contDiffAt).comp (z, a, b)
      ((contDiffAt_const.clm_comp h1).prodMk hf.contDiffAt)
  exact (h2 _ _ (contDiff_fst.comp contDiff_snd)).add (h2 _ _ (contDiff_snd.comp contDiff_snd))

end Polar

/-! ## 3. Maps near a point without weight, on a half-cylinder -/

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} {ι : Type} [Fintype ι] {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S}

/-- The map in the coordinate: `z ↦ h(φ⁻¹(z))`. -/
def rd (W : EndSystem X) (hℓ : 2 ≤ ℓ) (φ : OpenPartialHomeomorph X.S ℂ) (h : (W.sp F ℓ hℓ) m) (z : ℂ) : F :=
  W.ev F hℓ m (φ.symm z) h

lemma rd_toBase (h : (W.sp F ℓ hℓ) m) (z : ℂ) : W.rd hℓ φ (m := 0) ((W.sp F ℓ hℓ).toBase m h) z = W.rd hℓ φ h z :=
  ev_toBase h _

/-- For `ℓ ≥ 3` the maps are of class `C¹` off the points of `W`. -/
theorem contDiffAt_rd (hφ : X.IsHolChart φ x) (hℓ3 : 3 ≤ ℓ) (h : (W.sp F ℓ hℓ) m) {z : ℂ} (hz : z ∈ φ.target)
    (hzW : φ.symm z ∉ W.pts) : ContDiffAt ℝ 1 (W.rd hℓ φ h) z := by
  have h1 := (NodedSurface.hloc_iff_chart hφ (φ.map_target hz) _).1 (hloc_of_mem (ev_mem h) hzW)
  rw [φ.right_inv hz] at h1
  exact areaH_contDiffAt_of_sobInvAt sobInv_Lℂ (show 3 ≤ ℓ + m by omega) (φ.open_target.mem_nhds hz)
    ((mem_maps.1 (ev_mem h)).1.comp_continuousOn φ.continuousOn_symm) h1

/-- The product of a map and a cut-off function in `s`, on the half-cylinder. -/
theorem IsDisk.exists_cut (h : W.IsDisk φ x) {f : X.S → ℝ} (hf : f ∈ W.maps ℝ ℓ hℓ m) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {S : ℝ}
    (hS : ∀ s, S ≤ s → χ s = 0) {k : ℕ} {d : ℝ} (hd : 0 ≤ d) (hk : 2 ≤ k) (hkm : k ≤ ℓ + m) :
    ∃ u : H k hd, ∀ p : ℝ × ℝ, 0 ≤ p.1 → evC hk u p = χ p.1 * f (X.polar φ p) := by
  obtain ⟨η, hη, h1⟩ := h.exists_margin
  let χ' : ℝ → ℝ := fun s => β (2 / η * s + 1)
  have hχs : ContDiff ℝ ∞ χ' := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hχ0 : ∀ s, s ≤ -η / 2 → χ' s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by
    have : 2 / η * s ≤ 2 / η * (-η / 2) := mul_le_mul_of_nonneg_left hs (by positivity)
    have h2 : 2 / η * (-η / 2) = -1 := by field_simp
    linarith)
  have hχ1 : ∀ s, 0 ≤ s → χ' s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by
    have : 0 ≤ 2 / η * s := by positivity
    linarith)
  suffices hs : ∃ u : H k hd, evC hk u = fun p => (χ' p.1 * χ p.1) * f (X.polar φ p) by
    obtain ⟨u, hu⟩ := hs
    exact ⟨u, fun p hp => by rw [hu]; simp only [hχ1 _ hp, one_mul]⟩
  refine exists_H_of_end hk (a := -η / 2) (fun s t => by simp only [NodedSurface.polar_add_one]) (fun p => ?_)
    (fun p hp => by rw [hχ0 _ hp, zero_mul, zero_mul]) ?_
  · by_cases hp : p.1 < -η / 2
    · refine (sobInvAt_const saGL (0 : ℝ) p).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      rw [hχ0 _ (le_of_lt hq), zero_mul, zero_mul]
    replace hp : -η < p.1 := by linarith [not_lt.1 hp]
    have h2 := LocClass.mono (X := @NodedSurface.conn X ⟨x⟩) hkm (hloc_of_mem hf (h1 p hp).2)
    have h3 := NodedSurface.polar_of_hloc h.hol (h1 p hp).1 h2
    exact h3.smul (h := fun q : ℝ × ℝ => χ' q.1 * χ q.1)
      (Eventually.of_forall fun q => (hχs.mul hχ).contDiffAt.comp q contDiffAt_fst)
  · have h2 : EndClass k d (fun _ => (0 : ℝ)) 0 := EndClass.const hd (0 : ℝ)
    refine P1WiEnd.congr h2 (s₁ := S) fun p hp => ?_
    rw [hS _ hp, mul_zero, zero_mul, sub_zero]

/-- **The operator `h ↦ χ(s) h(σ(s, t))`** into the functions on `[0, ∞) × S¹`, for a cut-off function `χ` which is `0` for large
`s`; the weights of the half-cylinder are arbitrary. -/
theorem exists_cutOp (h : W.IsDisk φ x) {E : ScBanach} (M : SobModel (Ioi 0) E) (hk : ∀ m, 2 ≤ M.k m) (hkm : ∀ m, M.k m ≤ ℓ + m)
    (e : F ≃L[ℝ] (ι → ℝ)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {S : ℝ} (hS : ∀ s, S ≤ s → χ s = 0) :
    ∃ T : ScOperator (W.sp F ℓ hℓ) (vecSc ι E), ∀ m v i (s : Ici (0 : ℝ)) (t : ℝ), fnC (Ici 0) M (hk m) (T m v i) (s, (t : S1)) =
      χ s * e (W.rd hℓ φ v (expPolar (s, t))) i := by
  have hs := isSide_pos
  obtain ⟨T, hT⟩ := exists_scOperator_of_functionals (E := W.sp F ℓ hℓ) (E' := vecSc ι E)
    (Λ := fun q : ι × Ici (0 : ℝ) × ℝ => (fnL hk hs.half (q.2.1, (q.2.2 : S1))).comp (projOp (fun _ : ι => E) q.1 0))
    (fun v hv => funext fun i => fnC_injective M hs.half hk 0 (funext fun p => by
      obtain ⟨s, t⟩ := p
      obtain ⟨t, rfl⟩ := coeCircle_surj t
      exact (hv (i, s, t)).trans (map_zero (fnL hk hs.half (s, (t : S1)))).symm))
    (fun q => χ q.2.1 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) q.1).comp e.toContinuousLinearMap).comp
      (W.ev F hℓ 0 (X.polar φ (q.2.1, q.2.2)))) fun m v => by
      have hv := ev_mem v
      choose u hu using fun i => h.exists_cut (maps_clm hv ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
        e.toContinuousLinearMap)) hχ hS (M.δ_nonneg m) (hk m) (hkm m)
      choose w hw using fun i => hs.exists_fnC hk (u i)
      obtain ⟨w', hw'⟩ : ∃ w' : (vecSc ι E) m, ∀ i, w' i = w i := ⟨w, fun _ => rfl⟩
      refine ⟨w', fun q => ?_⟩
      obtain ⟨i, s, t⟩ := q
      change fnC (Ici 0) M (hk 0) (((vecSc ι E).toBase m w') i) (s, (t : S1)) =
        χ s * e (W.ev F hℓ 0 (X.polar φ (s, t)) ((W.sp F ℓ hℓ).toBase m v)) i
      rw [vecSc_toBase, fnC_toBase M hs.half (hk m), hw', hw, one_mul, one_mul, hu i (s, t) (show (0 : ℝ) ≤ s from s.2), ev_toBase]
      rfl
  refine ⟨T, fun m v i s t => ?_⟩
  have h1 := hT ((W.sp F ℓ hℓ).toBase m v) (i, s, t)
  rw [← T.toBase_comm] at h1
  change fnC (Ici 0) M (hk 0) (((vecSc ι E).toBase m (T m v)) i) (s, (t : S1)) =
    χ s * e (W.ev F hℓ 0 (X.polar φ (s, t)) ((W.sp F ℓ hℓ).toBase m v)) i at h1
  rwa [vecSc_toBase, fnC_toBase M hs.half (hk m), ev_toBase] at h1

end EndSystem

/-! ## 4. The values of a composition -/

section Comp

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ]
  {I J : Set ℝ} {E : ScBanach} (M : SobModel I E)

/-- **The values of `(p, w) ↦ Ψ(p, t, w(s, t))`**, for the continuous representatives. -/
theorem fnC_compOn (hI : HalfSet I J) {m : ℕ} (hk : 2 ≤ M.k m) {O : Set P} {Ψ : P × ℝ × (κ → ℝ) → ℝ} (hΨ : NemOn (O ×ˢ univ) Ψ)
    (hO : IsOpen O) {p : P} (hp : p ∈ O) (w : κ → E m) (s : J) (t : ℝ) :
    fnC J M hk (M.compOn Ψ m (p, w)) (s, (t : S1)) = Ψ (p, t, fun i => fnC J M hk (w i) (s, (t : S1))) := by
  let f : J → ℝ → ℝ := fun s t => Ψ (p, t, fun i => fnC J M hk (w i) (s, (t : S1)))
  have hper : ∀ s, Function.Periodic (f s) 1 := fun s t => by
    have h1 : ((t + 1 : ℝ) : S1) = (t : S1) := AddCircle.coe_add_period 1 t
    change Ψ (p, t + 1, fun i => fnC J M hk (w i) (s, ((t + 1 : ℝ) : S1))) = _
    rw [h1]
    exact hΨ.periodic _ _ _ ⟨hp, mem_univ _⟩
  have hc : ∀ i, Continuous (fnC J M hk (w i)) := fun i => continuous_restrC _ hk _
  have hcont : Continuous fun x : J × S1 => (hper x.1).lift x.2 := by
    have h : IsOpenQuotientMap (Prod.map (id : J → J) ((↑) : ℝ → S1)) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    rw [← h.continuous_comp_iff]
    refine hΨ.smooth.continuousOn.comp_continuous (f := fun x : J × ℝ => (p, x.2, fun i => fnC J M hk (w i) (x.1, (x.2 : S1)))) ?_
      fun x => ⟨hp, mem_univ _⟩
    exact continuous_const.prodMk (continuous_snd.prodMk (continuous_pi fun i => (hc i).comp
      (continuous_fst.prodMk ((AddCircle.continuous_mk' 1).comp continuous_snd))))
  have hx : (p, w) ∈ M.adm (O ×ˢ univ) m := by rw [M.adm_prod hO]; exact ⟨hp, mem_univ _⟩
  have hi : ∀ᵐ y ∂cyl, ∀ i, M.fn (w i) y = repC hk (M.lift (w i)) (y.1, (y.2 : S1)) := ae_all_iff.2 fun i => repC_ae hk _
  have key := hI.eq_of_ae (continuous_restrC (J := J) (M.δ_nonneg m) hk (M.lift (M.compOn Ψ m (p, w)))) hcont (by
    filter_upwards [M.fn_compOn hΨ hk hx, hi, repC_ae hk (M.lift (M.compOn Ψ m (p, w)))] with y h1 h2 h3 hy
    refine h3.symm.trans ((h1 hy).trans ?_)
    simp only [h2]; rfl)
  exact congrFun key (s, (t : S1))

/-- The values of a function with bounded support. -/
lemma fnC_toH (hI : HalfSet I J) {m : ℕ} (hk : 2 ≤ M.k m) {f : ℝ × ℝ → ℝ} (hf : IsTest f) (s : J) (t : ℝ) :
    fnC J M hk (M.π m (toH _ (M.δ_nonneg m) hf)) (s, (t : S1)) = f (s, t) := by
  rw [fnC_π M hI]
  exact congrFun (evC_eq hk _ hf.smooth.continuous hf.periodic (SobAlg.val_toH_ae (M.δ_nonneg m) hf)) (s, t)

end Comp

/-! ## 5. The operators -/

namespace EndSystem

variable {X : NodedSurface} {W W' : EndSystem X} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {ℓ : ℕ} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S}

/-- A cut-off function which is `0` near the centre and near the boundary of the chart, and `1` on the support of `κ`. -/
lemma IsDisk.exists_larger_cut (h : W.IsDisk φ x) {κ : ℂ → ℝ} (hκ : W.IsCut x κ) (h0 : κ 0 = 0) : ∃ (κ' : ℂ → ℝ) (S : ℝ), 0 ≤ S ∧
    ContDiff ℝ ∞ κ' ∧ (∀ z, κ z ≠ 0 → κ' z = 1 ∧ Real.exp (-2 * Real.pi * S) ≤ ‖z‖) ∧
    ∀ z, (z ∈ φ.target ∧ z ≠ 0) ∨ ∀ᶠ w in 𝓝 z, κ' w = 0 := by
  obtain ⟨r, hr, hrU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open φ.open_target h.target
  rw [thickening_closedBall hr zero_le_one] at hrU
  obtain ⟨a, ha, haκ⟩ := Metric.eventually_nhds_iff_ball.1 hκ.near
  let a' := min a 1
  have ha' : 0 < a' := lt_min ha one_pos
  let f : ContDiffBump (0 : ℂ) := ⟨1, 1 + r / 2, one_pos, by linarith⟩
  let g : ContDiffBump (0 : ℂ) := ⟨a' / 2, a', by linarith, by linarith⟩
  have hne : ∀ z, κ z ≠ 0 → a' ≤ ‖z‖ := fun z hz => by
    by_contra hcon
    exact hz ((haκ z (mem_ball_zero_iff.2 ((not_le.1 hcon).trans_le (min_le_left _ _)))).trans h0)
  refine ⟨fun z => f z * (1 - g z), -Real.log a' / (2 * Real.pi), ?_, f.contDiff.mul (contDiff_const.sub g.contDiff), fun z hz => ⟨?_, ?_⟩, fun z => ?_⟩
  · exact div_nonneg (neg_nonneg.2 (Real.log_nonpos ha'.le (min_le_right _ _))) (by positivity)
  · have h1 : ‖z‖ ≤ 1 := by
      by_contra hcon
      exact hz (hκ.zero z (not_le.1 hcon).le)
    have h2 : g z = 0 := g.zero_of_le_dist (by rw [dist_zero_right]; exact hne z hz)
    change f z * (1 - g z) = 1
    rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1), h2, sub_zero, mul_one]
  · have h1 : -2 * Real.pi * (-Real.log a' / (2 * Real.pi)) = Real.log a' := by field_simp
    rw [h1, Real.exp_log ha']; exact hne z hz
  · by_cases h1 : z = 0
    · refine Or.inr ?_
      rw [h1]
      filter_upwards [closedBall_mem_nhds (0 : ℂ) (show 0 < a' / 2 by linarith)] with w hw
      rw [g.one_of_mem_closedBall hw, sub_self, mul_zero]
    · by_cases h2 : z ∈ φ.target
      · exact Or.inl ⟨h2, h1⟩
      · refine Or.inr ?_
        have h3 : 1 + r / 2 < ‖z‖ := by
          by_contra hcon
          exact h2 (hrU (mem_ball_zero_iff.2 (by linarith [not_lt.1 hcon])))
        filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h3)] with w hw
        rw [f.zero_of_le_dist (by rw [dist_zero_right]; exact hw.le), zero_mul]


/-- The index set of the components `(c, z, h, ∂_s h, ∂_t h)`. -/
abbrev FIdx (ι : Type) : Type := Fin 3 ⊕ (Fin 3 × ι)

section Psi

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Fintype ι]

/-- The coordinate `z` in the components. -/
def fZ (u : FIdx ι → ℝ) : ℂ := Complex.equivRealProdCLM.symm (u (Sum.inl 1), u (Sum.inl 2))

/-- The value (`k = 0`) and the derivatives (`k = 1, 2`) in the components. -/
def fV (e : F ≃L[ℝ] (ι → ℝ)) (k : Fin 3) (u : FIdx ι → ℝ) : F := e.symm fun i => u (Sum.inr (k, i))

/-- The function of the components `(c, z, h, ∂_s h, ∂_t h)`: `c κ'(z) g(p, z, h, D)`. -/
def fPsi (g : P × ℂ × F × (ℂ →L[ℝ] F) → G) (κ' : ℂ → ℝ) (e : F ≃L[ℝ] (ι → ℝ)) (q : P × ℝ × (FIdx ι → ℝ)) : G :=
  (q.2.2 (Sum.inl 0) * κ' (fZ q.2.2)) • g (q.1, fZ q.2.2, fV e 0 q.2.2, polD (fZ q.2.2) (fV e 1 q.2.2) (fV e 2 q.2.2))

lemma contDiff_fZ : ContDiff ℝ ∞ (fZ (ι := ι)) :=
  Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_apply ℝ ℝ _).prodMk (contDiff_apply ℝ ℝ _))

lemma contDiff_fV (e : F ≃L[ℝ] (ι → ℝ)) (k : Fin 3) : ContDiff ℝ ∞ (fV e k) :=
  e.symm.contDiff.comp (contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ _)

/-- The same in general variables. -/
lemma contDiffAt_smul_g {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {a : E' → ℝ} {p : E' → P} {z : E' → ℂ}
    {v v₁ v₂ : E' → F} {q : E'} (ha : ContDiffAt ℝ ∞ a q) (hp : ContDiffAt ℝ ∞ p q) (hz : ContDiffAt ℝ ∞ z q) (hv : ContDiffAt ℝ ∞ v q)
    (hv₁ : ContDiffAt ℝ ∞ v₁ q) (hv₂ : ContDiffAt ℝ ∞ v₂ q) (h0 : z q ≠ 0) {g : P × ℂ × F × (ℂ →L[ℝ] F) → G}
    (hg : ContDiffAt ℝ ∞ g (p q, z q, v q, polD (z q) (v₁ q) (v₂ q))) :
    ContDiffAt ℝ ∞ (fun q => a q • g (p q, z q, v q, polD (z q) (v₁ q) (v₂ q))) q := by
  have h3 : ContDiffAt ℝ ∞ (fun q => polD (z q) (v₁ q) (v₂ q)) q :=
    ContDiffAt.comp q (g := fun x : ℂ × F × F => polD x.1 x.2.1 x.2.2) (f := fun q => (z q, v₁ q, v₂ q)) (contDiffAt_polD h0 _ _)
      (hz.prodMk (hv₁.prodMk hv₂))
  exact ha.smul (ContDiffAt.comp q (g := g) (f := fun q => (p q, z q, v q, polD (z q) (v₁ q) (v₂ q))) hg
    (hp.prodMk (hz.prodMk (hv.prodMk h3))))

lemma contDiffOn_fPsi {O : Set P} (hO : IsOpen O) {U : Set ℂ} (hU : IsOpen U) {g : P × ℂ × F × (ℂ →L[ℝ] F) → G}
    (hg : ContDiffOn ℝ ∞ g (O ×ˢ U ×ˢ univ)) {κ' : ℂ → ℝ} (hκ : ContDiff ℝ ∞ κ')
    (hκ' : ∀ z, (z ∈ U ∧ z ≠ 0) ∨ ∀ᶠ w in 𝓝 z, κ' w = 0) (e : F ≃L[ℝ] (ι → ℝ)) :
    ContDiffOn ℝ ∞ (fPsi g κ' e) (O ×ˢ univ) := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hu : ContDiff ℝ ∞ fun q : P × ℝ × (FIdx ι → ℝ) => q.2.2 := contDiff_snd.comp contDiff_snd
  have hz : ContDiff ℝ ∞ fun q : P × ℝ × (FIdx ι → ℝ) => fZ q.2.2 := contDiff_fZ.comp hu
  have hV : ∀ k, ContDiff ℝ ∞ fun q : P × ℝ × (FIdx ι → ℝ) => fV e k q.2.2 := fun k => (contDiff_fV e k).comp hu
  rcases hκ' (fZ q.2.2) with ⟨h1, h2⟩ | h1
  · exact contDiffAt_smul_g (((contDiff_apply ℝ ℝ (Sum.inl 0)).comp hu).mul (hκ.comp hz)).contDiffAt contDiffAt_fst hz.contDiffAt
      (hV 0).contDiffAt (hV 1).contDiffAt (hV 2).contDiffAt h2 (hg.contDiffAt ((hO.prod (hU.prod isOpen_univ)).mem_nhds ⟨hq.1, h1, mem_univ _⟩))
  · refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [hz.continuous.continuousAt.eventually h1] with q' hq'
    rw [fPsi, hq', mul_zero, zero_smul]

end Psi

/-- **Differential operators of first order, localized on a disc**: `(p, h) ↦ κ(z) g(p, z, h(z), Dh(z))`, `z = φ(y)`, where `g` is smooth
in all variables, `h` is a map of class `H^{ℓ+1+m}_loc` on level `m`, and the cut-off function `κ` is `0` near the centre and off the
disc. The value is of class `H^{ℓ+m}_loc`, and the map is `C^∞` on every level, jointly in the parameter `p` and in `h`. The weights
at the points of `W` and `W'` play no role. -/
theorem exists_firstOrder (hℓ : 2 ≤ ℓ) (h : W.IsDisk φ x) (h' : W'.IsDisk φ x) {κ : ℂ → ℝ} (hκ : W'.IsCut x κ) (hκ0 : κ 0 = 0)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {O : Set P} (hO : IsOpen O)
    {g : P × ℂ × F × (ℂ →L[ℝ] F) → G} (hg : ContDiffOn ℝ ∞ g (O ×ˢ φ.target ×ˢ univ)) :
    ∃ N : ∀ m, P × (W.sp F (ℓ + 1) (by omega)) m → (W'.sp G ℓ hℓ) m, (∀ m, ContDiffOn ℝ ∞ (N m) (O ×ˢ univ)) ∧
      ∀ m, ∀ p ∈ O, ∀ u, (∀ y ∈ φ.source, W'.ev G hℓ m y (N m (p, u)) =
        κ (φ y) • g (p, φ y, W.rd (by omega) φ u (φ y), fderiv ℝ (W.rd (by omega) φ u) (φ y))) ∧
        ∀ y ∉ φ.source, W'.ev G hℓ m y (N m (p, u)) = 0 := by
  have hℓ1 : 2 ≤ ℓ + 1 := by omega
  have hs := isSide_pos
  let δ : ℕ → ℝ := fun m => W'.w m x
  have hδ0 : 0 ≤ δ 0 := W'.w_nonneg 0 x
  have hδ : StrictMono δ := W'.mono x
  let M₁ := SobModel.restr (ℓ + 1) δ hδ0 hδ (Ioi 0) (isOpen_Ioi (a := (0 : ℝ))).measurableSet
  let M₀ := SobModel.restr ℓ δ hδ0 hδ (Ioi 0) (isOpen_Ioi (a := (0 : ℝ))).measurableSet
  have hk1 : ∀ m, 2 ≤ M₁.k m := fun m => show 2 ≤ ℓ + 1 + m by omega
  have hk0 : ∀ m, 2 ≤ M₀.k m := fun m => show 2 ≤ ℓ + m by omega
  have hD : DerivPair M₁ M₀ := derivPair_restr hℓ δ hδ0 hδ isOpen_Ioi
  let e := (Module.finBasis ℝ F).equivFunL
  let e' := (Module.finBasis ℝ G).equivFunL
  let ι := Fin (Module.finrank ℝ F)
  obtain ⟨κ', S, hS0, hκ', h1, h2⟩ := h'.exists_larger_cut hκ hκ0
  have hS1 : 0 ≤ S + 1 := by linarith
  -- the operator into the functions on the half-cylinder
  obtain ⟨T, hT⟩ := exists_cutOp (hℓ := hℓ1) h M₁ hk1 (fun m => le_rfl) e (contDiff_sBump (S + 1)) (S := S + 1 + 1) fun s hs =>
    sBump_zero hS1 (hs.trans (le_abs_self s))
  -- the fixed functions
  let f : Fin 3 → ℝ × ℝ → ℝ := fun k q => sBump (S + 1) q.1 * ![1, (expPolar q).re, (expPolar q).im] k
  have hf : ∀ k, IsTest (f k) := fun k => by
    refine ⟨((contDiff_sBump _).comp contDiff_fst).mul ?_, fun s t => ?_, S + 1 + 1, fun s t hst => ?_⟩
    · fin_cases k
      · exact contDiff_const
      · exact Complex.reCLM.contDiff.comp contDiff_expPolar
      · exact Complex.imCLM.contDiff.comp contDiff_expPolar
    · have : expPolar (s, t + 1) = expPolar (s, t) := expPolar_add_one s t
      simp only [f, this]
    · simp only [f, sBump_zero hS1 hst.le, zero_mul]
  let c : ∀ (_ : Fin 3) (m : ℕ), Neck.scRestrOff ℓ δ hδ0 hδ (Ioi 0) (isOpen_Ioi (a := (0 : ℝ))).measurableSet m := fun k m =>
    M₀.π m (toH _ (M₀.δ_nonneg m) (hf k))
  -- the components
  let U : ∀ m, P × (W.sp F (ℓ + 1) hℓ1) m → P × (FIdx ι → Neck.scRestrOff ℓ δ hδ0 hδ (Ioi 0) (isOpen_Ioi (a := (0 : ℝ))).measurableSet m) :=
    fun m x => (x.1, Sum.elim (fun k => c k m) fun k => ![hD.incl m (T m x.2 k.2), hD.ds m (T m x.2 k.2), hD.dt m (T m x.2 k.2)] k.1)
  have hU : ∀ m, ContDiff ℝ ∞ (U m) := fun m => by
    refine contDiff_fst.prodMk (contDiff_pi.2 fun k => ?_)
    have hTi : ∀ i, ContDiff ℝ ∞ fun x : P × (W.sp F (ℓ + 1) hℓ1) m => T m x.2 i := fun i =>
      (contDiff_apply ℝ _ i).comp ((T m).contDiff.comp contDiff_snd)
    rcases k with k | ⟨k, i⟩
    · exact contDiff_const
    · fin_cases k
      · exact (hD.incl m).contDiff.comp (hTi i)
      · exact (hD.ds m).contDiff.comp (hTi i)
      · exact (hD.dt m).contDiff.comp (hTi i)
  let Ψ : Fin (Module.finrank ℝ G) → P × ℝ × (FIdx ι → ℝ) → ℝ := fun j q => e' (fPsi g κ' e q) j
  have hΨ : ∀ j, NemOn (O ×ˢ univ) (Ψ j) := fun j =>
    { isOpen := hO.prod isOpen_univ
      periodic_dom := fun p t z => Iff.rfl
      smooth := (contDiff_apply ℝ ℝ j).comp_contDiffOn (e'.contDiff.comp_contDiffOn
        (contDiffOn_fPsi hO φ.open_target hg hκ' h2 e))
      periodic := fun p t z _ => rfl
      zero := fun p t _ => by simp [Ψ, fPsi] }
  obtain ⟨η, h3, h4⟩ := exists_extOp (M := M₀) h' hs hk0 e' hℓ hκ (fun m => le_rfl) fun m _ => le_rfl
  refine ⟨fun m x => η m fun j => M₀.compOn (Ψ j) m (U m x), fun m => ?_, fun m p hp u => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · refine (η m).contDiff.comp_contDiffOn (contDiffOn_pi.2 fun j => ?_)
    refine (M₀.contDiffOn_compOn (hΨ j) (hk0 m)).comp (hU m).contDiffOn fun x hx => ?_
    rw [M₀.adm_prod hO]; exact ⟨hx.1, mem_univ _⟩
  · by_cases hκy : κ (φ y) = 0
    · rw [hκy, zero_smul]
      by_cases hy0 : φ y = 0
      · exact h4 m _ y fun _ => Or.inr hy0
      · obtain ⟨q, hq, -⟩ := exists_expPolar_eq hy0
        by_cases hq0 : 0 ≤ q.1
        · refine e'.injective (funext fun j => ?_)
          have h5 := h3 m (fun j => M₀.compOn (Ψ j) m (U m (p, u))) q hq0 j
          have h6 : X.polar φ q = y := by rw [NodedSurface.polar, hq, φ.left_inv hy]
          rw [h6, hq, hκy, zero_mul] at h5
          rw [h5, map_zero]; rfl
        · refine h4 m _ y fun _ => Or.inl ?_
          rw [← hq, GWMemoir.norm_expPolar]
          exact Real.one_le_exp (by nlinarith [Real.pi_pos, not_le.1 hq0])
    · have hy0 : φ y ≠ 0 := fun hcon => hκy (by rw [hcon, hκ0])
      obtain ⟨hκ1, hSy⟩ := h1 _ hκy
      obtain ⟨q, hq, -⟩ := exists_expPolar_eq hy0
      have hq0 : 0 < q.1 := by
        by_contra hcon
        refine hκy (hκ.zero _ ?_)
        rw [← hq, GWMemoir.norm_expPolar]
        exact Real.one_le_exp (by nlinarith [Real.pi_pos, not_lt.1 hcon])
      have hqS : q.1 ≤ S := by
        rw [← hq, GWMemoir.norm_expPolar, Real.exp_le_exp] at hSy
        nlinarith [Real.pi_pos]
      have h6 : X.polar φ q = y := by rw [NodedSurface.polar, hq, φ.left_inv hy]
      refine e'.injective (funext fun j => ?_)
      have h5 := h3 m (fun j => M₀.compOn (Ψ j) m (U m (p, u))) q hq0.le j
      rw [h6, hq] at h5
      refine h5.trans ?_
      simp only [one_mul]
      rw [fnC_compOn M₀ halfPos (hk0 m) (hΨ j) hO hp, map_smul, Pi.smul_apply, smul_eq_mul]
      refine congrArg (κ (φ y) * ·) ?_
      -- the values of the components
      let v : FIdx ι → ℝ := fun i => fnC (Ici 0) M₀ (hk0 m) ((U m (p, u)).2 i) (⟨q.1, hq0.le⟩, (q.2 : S1))
      change e' (fPsi g κ' e (p, q.2, v)) j = _
      have hb : sBump (S + 1) q.1 = 1 := sBump_one hS1 (by rw [abs_of_pos hq0]; linarith)
      have hv : ∀ k, v (Sum.inl k) = ![1, (expPolar q).re, (expPolar q).im] k := fun k => by
        refine (fnC_toH M₀ halfPos (hk0 m) (hf k) ⟨q.1, hq0.le⟩ q.2).trans ?_
        change sBump (S + 1) q.1 * _ = _
        rw [hb, one_mul]
      have hvZ : fZ v = φ y := by
        rw [fZ, hv, hv, ← hq]; rfl
      let G' : ι → ℝ × ℝ → ℝ := fun i q => sBump (S + 1) q.1 * e (W.rd hℓ1 φ u (expPolar q)) i
      have hG' : ∀ i (s : Ici (0 : ℝ)) (t : ℝ), s.1 ∈ Ioi (0 : ℝ) → fnC (Ici 0) M₁ (hk1 m) (T m u i) (s, (t : S1)) = G' i (s, t) :=
        fun i s t _ => hT m u i s t
      have hv0 : fV e 0 v = W.rd hℓ1 φ u (φ y) := by
        refine e.injective (funext fun i => ?_)
        rw [fV, e.apply_symm_apply]
        refine (fnC_incl hD halfPos (hk1 m) (T m u i) ⟨q.1, hq0.le⟩ q.2).trans ((hG' i ⟨q.1, hq0.le⟩ q.2 hq0).trans ?_)
        simp only [G', hb, one_mul, hq]
      have hzt : expPolar q ∈ φ.target := by rw [hq]; exact φ.map_source hy
      have hyW : φ.symm (φ y) ∉ W.pts := by
        rw [← hq]; exact h.polar_notMem hq0.le
      have hrd : HasFDerivAt (W.rd hℓ1 φ u) (fderiv ℝ (W.rd hℓ1 φ u) (φ y)) (expPolar q) := by
        rw [hq]
        exact ((contDiffAt_rd h.hol (by omega) u (φ.map_source hy) hyW).differentiableAt one_ne_zero).hasFDerivAt
      obtain ⟨L, hL, hL1, hL2⟩ := hasFDerivAt_expPolar' q
      have hdG : ∀ i, HasFDerivAt (G' i) (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp e.toContinuousLinearMap).comp
          ((fderiv ℝ (W.rd hℓ1 φ u) (φ y)).comp L)) q := fun i => by
        refine (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp e.toContinuousLinearMap).hasFDerivAt.comp q
          (hrd.comp q hL)).congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually (Ioo_mem_nhds hq0 (show q.1 < S + 1 by linarith))] with q' hq'
        change sBump (S + 1) q'.1 * _ = _
        rw [sBump_one hS1 (by rw [abs_of_pos hq'.1]; exact hq'.2.le), one_mul]; rfl
      have hv1 : fV e 1 v = fderiv ℝ (W.rd hℓ1 φ u) (φ y) (-(2 * Real.pi * φ y)) := by
        refine e.injective (funext fun i => ?_)
        rw [fV, e.apply_symm_apply]
        refine (fnC_deriv hD halfPos (hk1 m) (T m u i) (hG' i) ⟨q.1, hq0.le⟩ hq0 q.2).1.trans ?_
        rw [show ((⟨q.1, hq0.le⟩ : Ici (0 : ℝ)).1, q.2) = q from rfl, (hdG i).fderiv]
        change e (fderiv ℝ (W.rd hℓ1 φ u) (φ y) (L (1, 0))) i = _
        rw [hL1, hq]
      have hv2 : fV e 2 v = fderiv ℝ (W.rd hℓ1 φ u) (φ y) (-(2 * Real.pi * φ y) * Complex.I) := by
        refine e.injective (funext fun i => ?_)
        rw [fV, e.apply_symm_apply]
        refine (fnC_deriv hD halfPos (hk1 m) (T m u i) (hG' i) ⟨q.1, hq0.le⟩ hq0 q.2).2.trans ?_
        rw [show ((⟨q.1, hq0.le⟩ : Ici (0 : ℝ)).1, q.2) = q from rfl, (hdG i).fderiv]
        change e (fderiv ℝ (W.rd hℓ1 φ u) (φ y) (L (0, 1))) i = _
        rw [hL2, hq]
      rw [fPsi]
      change e' ((v (Sum.inl 0) * κ' (fZ v)) • g (p, fZ v, fV e 0 v, polD (fZ v) (fV e 1 v) (fV e 2 v))) j = _
      rw [hvZ, hv0, hv1, hv2, polD_eq hy0, hv, hκ1]
      simp
  · exact h4 m _ y fun hy' => absurd hy' hy

end EndSystem

end SFT
