import SFT.Building.FormLocal
import SFT.Building.InterfaceTransition

/-!
# Local formulas for the transport of forms: the necks and the punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the proof
of Proposition 3.39; the change of the coordinates on a neck is that of Theorem 5.1 there.

* `endForm`: the anti-linear form with given values on `∂_s` in the polar coordinates at a point.
* **`isLocalFamilyOn_endForm`**: an sc-smooth family of functions on the cylinder with the weights at `z'` gives an sc-smooth family of forms near `z'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (theta raise theta_eq_one contDiff_theta val_raise)

noncomputable section

namespace SFT

/-! ## 1. Other weights -/

section Weights

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {δ δ' : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {h0' : 0 ≤ δ' 0} {hmono' : StrictMono δ'} {Z : ScBanach} {k : ℕ}

/-- The multiplication by a cut-off with compact support, into the space with other weights. -/
theorem exists_cutOp (hk : 2 ≤ k) (R : ℝ) : ∃ T : ScOperator (Zs δ h0 hmono k) (Zs δ' h0' hmono' k), ∀ (v : (Zs δ h0 hmono k) 0) p,
    evC (k := k + 0) (hd := Neck.δ_nonneg δ' h0' hmono' 0) hk (T 0 v) p = theta Neck.stdCutoff R p.1 * evC (k := k + 0) (hd := Neck.δ_nonneg δ h0 hmono 0) hk v p := by
  have hχ := Neck.isCutoff_stdCutoff
  obtain ⟨T, hT⟩ := exists_scOperator_of_functionals (E := Zs δ h0 hmono k) (E' := Zs δ' h0' hmono' k) (Λ := fun p : ℝ × ℝ => evL (k := k + 0) (hd := Neck.δ_nonneg δ' h0' hmono' 0) hk p)
    (fun v hv => evC_injective (k := k + 0) hk (funext fun p => (hv p).trans (map_zero (evL (k := k + 0) (hd := Neck.δ_nonneg δ' h0' hmono' 0) hk p)).symm))
    (fun p => theta Neck.stdCutoff R p.1 • evL (k := k + 0) (hd := Neck.δ_nonneg δ h0 hmono 0) hk p) fun m v => by
      have hm : 2 ≤ k + m := hk.trans (Nat.le_add_right k m)
      refine ⟨raise hχ R (k + m) (Neck.δ_nonneg δ h0 hmono m) (Neck.δ_nonneg δ' h0' hmono' m) v, fun p => ?_⟩
      have h1 : evC (k := k + 0) hk ((Zs δ' h0' hmono' k).toBase m (raise hχ R (k + m) (Neck.δ_nonneg δ h0 hmono m) (Neck.δ_nonneg δ' h0' hmono' m) v)) = evC hm (raise hχ R (k + m) (Neck.δ_nonneg δ h0 hmono m) (Neck.δ_nonneg δ' h0' hmono' m) v) :=
        evC_congr_val _ _ (Neck.val_toBaseOff k δ' h0' hmono' m _)
      have h2 : evC (k := k + 0) hk ((Zs δ h0 hmono k).toBase m v) = evC hm v := evC_congr_val _ _ (Neck.val_toBaseOff k δ h0 hmono m v)
      refine (congrFun h1 p).trans ?_
      refine (congrFun (evC_eq hm _ (g := fun p => theta Neck.stdCutoff R p.1 * evC hm v p) (((contDiff_theta hχ R).continuous.comp continuous_fst).mul (continuous_evC hm _))
          (fun s t => congrArg (theta Neck.stdCutoff R s * ·) (evC_per hm v s t)) ?_) p).trans (congrArg (theta Neck.stdCutoff R p.1 * ·) (congrFun h2 p).symm)
      filter_upwards [val_raise hχ R (Neck.δ_nonneg δ h0 hmono m) (Neck.δ_nonneg δ' h0' hmono' m) v, evC_ae hm v] with q h3 h4
      exact h3.trans (congrArg _ h4)
  exact ⟨T, fun v p => hT v p⟩

/-- `scFormAt_of_isScCyl` with other weights. -/
theorem scFormAt_of_isScCyl' (hk : 2 ≤ k) {F : Z 0 → ℝ × ℝ → V} {O : Set (Z 0)} (hO : IsOpen O) (hF : IsScCyl δ h0 hmono k O F)
    (pF : ∀ x ∈ O, ∀ s t, F x (s, t + 1) = F x (s, t)) {x₀ : Z 0} (hx₀ : x₀ ∈ O) {v : Z 0 → ℂ → V} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hv : ∀ᶠ y : Z 0 × ℂ in 𝓝 (x₀, z₀), ∀ p, expPolar p = y.2 → v y.1 y.2 = F y.1 p) : ScFormAt k δ' h0' hmono' v x₀ z₀ := by
  obtain ⟨p₀, hp₀⟩ := General.exists_expPolar hz₀
  have hd := isScDomain_open (X := Z) hO
  obtain ⟨T, hT⟩ := exists_cutOp (δ := δ) (δ' := δ') (h0 := h0) (hmono := hmono) (h0' := h0') (hmono' := hmono') hk (|p₀.1| + 1)
  have h1 : IsScCyl δ' h0' hmono' k O fun x p => theta Neck.stdCutoff (|p₀.1| + 1) p.1 • F x p := fun L => by
    obtain ⟨r, hr, hr'⟩ := hF L
    refine ⟨fun x => T 0 (r x), IsScSmooth.comp hd (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hr (mapsTo_univ _ _), fun x hx => ?_⟩
    filter_upwards [hr' x hx, evC_ae (k := k + 0) hk (r x), evC_ae (k := k + 0) hk (T 0 (r x))] with p h2 h3 h4
    refine h4.trans ((hT _ p).trans ?_)
    rw [map_smul, smul_eq_mul]
    exact congrArg _ (h3.symm.trans h2)
  refine scFormAt_of_isScCyl hO h1 (fun x hx s t => by rw [pF x hx]) hx₀ hz₀ ?_
  have h2 : ∀ᶠ w in 𝓝 z₀, ∀ p : ℝ × ℝ, expPolar p = w → |p.1| ≤ |p₀.1| + 1 := by
    have hpi := Real.pi_pos
    have e : ‖z₀‖ = Real.exp (-2 * Real.pi * p₀.1) := by rw [← hp₀, GWMemoir.norm_expPolar]
    have h3 : ∀ᶠ w : ℂ in 𝓝 z₀, Real.exp (-2 * Real.pi * (p₀.1 + 1)) < ‖w‖ := continuous_norm.continuousAt.eventually (lt_mem_nhds (by change _ < ‖z₀‖; rw [e]; exact Real.exp_lt_exp.2 (by nlinarith)))
    have h4 : ∀ᶠ w : ℂ in 𝓝 z₀, ‖w‖ < Real.exp (-2 * Real.pi * (p₀.1 - 1)) := continuous_norm.continuousAt.eventually (gt_mem_nhds (by change ‖z₀‖ < _; rw [e]; exact Real.exp_lt_exp.2 (by nlinarith)))
    filter_upwards [h3, h4] with w hw hw' p hp
    rw [← hp, GWMemoir.norm_expPolar] at hw hw'
    have a1 := Real.exp_lt_exp.1 hw
    have a2 := Real.exp_lt_exp.1 hw'
    have a3 : p.1 < p₀.1 + 1 := by nlinarith
    have a4 : p₀.1 - 1 < p.1 := by nlinarith
    have a5 := neg_abs_le p₀.1
    have a6 := le_abs_self p₀.1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  filter_upwards [hv, (continuousAt_snd (p := (x₀, z₀))).eventually h2] with q h3 h4 p hp
  rw [h3 p hp, theta_eq_one Neck.isCutoff_stdCutoff _ (h4 p hp), one_smul]

end Weights

/-! ## 2. Forms with given values on `∂_s` -/

section EndForm

variable {X' : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {W' : EndSystem X'}
  {ψ : OpenPartialHomeomorph X'.S ℂ} {z' y : X'.S}

lemma expPolar_polL_log {z : ℂ} (hz : z ≠ 0) : expPolar (polL (Complex.log z)) = z := by
  have h := expPolar_add_polL 0 (Complex.log z)
  rw [zero_add, Complex.exp_log hz] at h
  rw [h, expPolar]; simp

open Classical in
/-- **The anti-linear form with the values `g(s, t)` on `∂_s`** in the polar coordinates of `ψ`, and `0` at the centre. -/
def endForm (X' : NodedSurface) (J₀ : F →L[ℝ] F) (ψ : OpenPartialHomeomorph X'.S ℂ) : (ℝ × ℝ → F) →ₗ[ℝ] X'.S → E2 →L[ℝ] F where
  toFun g y := if ψ y = 0 then 0 else ((conjMul J₀).flip (g (polL (Complex.log (ψ y))))).comp (EndSystem.EndBundle.lam ψ y)
  map_add' g g' := funext fun y => by
    simp only [Pi.add_apply]; split_ifs
    · simp
    · ext v; simp
  map_smul' r g := funext fun y => by
    simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs
    · simp
    · ext v; simp

lemma endForm_zero {g : ℝ × ℝ → F} (h : ψ y = 0) : endForm X' J₀ ψ g y = 0 := if_pos h

lemma endForm_apply {g : ℝ × ℝ → F} (h : ψ y ≠ 0) (v : E2) : endForm X' J₀ ψ g y v = conjMul J₀ (EndSystem.EndBundle.lam ψ y v) (g (polL (Complex.log (ψ y)))) := by
  have h1 : endForm X' J₀ ψ g y = ((conjMul J₀).flip (g (polL (Complex.log (ψ y))))).comp (EndSystem.EndBundle.lam ψ y) := if_neg h
  rw [h1]; rfl

omit [FiniteDimensional ℝ F] in
lemma per_eq {g : ℝ × ℝ → F} (pg : ∀ s t, g (s, t + 1) = g (s, t)) {p q : ℝ × ℝ} (h : expPolar p = expPolar q) : g p = g q := by
  obtain ⟨n, hn⟩ := eq_add_int_of_expPolar_eq h
  have h1 : Function.Periodic (fun t => g (q.1, t)) 1 := fun t => pg _ t
  rw [hn]; simpa using (h1.int_mul n) q.2

/-- The value on `∂_s`. -/
lemma endForm_ds (hψ : X'.IsHolChart ψ z') (hy : y ∈ ψ.source) {g : ℝ × ℝ → F} (pg : ∀ s t, g (s, t + 1) = g (s, t)) {p : ℝ × ℝ} (hp : ψ y = expPolar p) : endForm X' J₀ ψ g y (X'.ds ψ y) = g p := by
  have h0 : ψ y ≠ 0 := by rw [hp]; exact expPolar_ne_zero p
  rw [endForm_apply h0, EndSystem.EndBundle.lam_ds hψ hy h0, conjMul_apply, per_eq pg ((expPolar_polL_log h0).trans hp)]
  simp

include hJ in
lemma endForm_anti (hψ : X'.IsHolChart ψ z') (hy : y ∈ ψ.source) (g : ℝ × ℝ → F) (v : E2) : endForm X' J₀ ψ g y (X'.j.J y v) = -J₀ (endForm X' J₀ ψ g y v) := by
  by_cases h : ψ y = 0
  · simp [endForm_zero h]
  · have h1 : EndSystem.EndBundle.lam ψ y (X'.j.J y v) = Complex.I * EndSystem.EndBundle.lam ψ y v := by
      have h2 : X'.dφ ψ y (X'.j.J y v) = Complex.I * X'.dφ ψ y v := (hψ.2.2 y hy).2 v
      simp only [EndSystem.EndBundle.lam, ContinuousLinearMap.comp_apply, h2, ContinuousLinearMap.mul_apply']; ring
    rw [endForm_apply h, endForm_apply h, h1, conjMul_apply, conjMul_apply]
    simp only [map_sub, map_smul, hJ]
    simp [sub_eq_add_neg, add_comm]

/-- The value on `∂_x`. -/
lemma endForm_vec (hψ : X'.IsHolChart ψ z') (hy : y ∈ ψ.source) (h0 : ψ y ≠ 0) (g : ℝ × ℝ → F) :
    endForm X' J₀ ψ g y (X'.vec ψ y 1) = conjMul J₀ (-2 * Real.pi * ψ y)⁻¹ (g (polL (Complex.log (ψ y)))) := by
  rw [endForm_apply h0, EndSystem.EndBundle.lam, ContinuousLinearMap.comp_apply, hψ.dφ_vec hy]
  simp

/-- A form is given by its values on `∂_s`. -/
lemma endForm_eq (hψ : X'.IsHolChart ψ z') (hy : y ∈ ψ.source) {g : ℝ × ℝ → F} (pg : ∀ s t, g (s, t + 1) = g (s, t)) {p : ℝ × ℝ} (hp : ψ y = expPolar p) {η : E2 →L[ℝ] F}
    (h : ∀ v, η (X'.j.J y v) = -J₀ (η v)) (hg : g p = η (X'.ds ψ y)) : endForm X' J₀ ψ g y = η := by
  have h0 : ψ y ≠ 0 := by rw [hp]; exact expPolar_ne_zero p
  ext1 v
  rw [endForm_apply h0, per_eq pg ((expPolar_polL_log h0).trans hp), hg]
  have h2 := EndSystem.EndBundle.anti_mul (K := J₀) h hψ hy (EndSystem.EndBundle.lam ψ y v) (-2 * Real.pi * ψ y)
  have h1 : (-2 * Real.pi * ψ y : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) h0
  have h3 : v = X'.vec ψ y (EndSystem.EndBundle.lam ψ y v * (-2 * Real.pi * ψ y)) := by
    conv_lhs => rw [← hψ.vec_dφ hy v]
    congr 1
    simp only [EndSystem.EndBundle.lam, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
    field_simp
  conv_rhs => rw [h3, h2]
  rfl

/-- The points of the disc with `s > s₀`, and the centre. -/
def endDisc (ψ : OpenPartialHomeomorph X'.S ℂ) (s₀ : ℝ) : Set X'.S := ψ.source ∩ ψ ⁻¹' ball 0 (Real.exp (-2 * Real.pi * s₀))

lemma isOpen_endDisc (s₀ : ℝ) : IsOpen (endDisc ψ s₀) := ψ.isOpen_inter_preimage isOpen_ball

lemma mem_endDisc_self (hψ : X'.IsHolChart ψ z') (s₀ : ℝ) : z' ∈ endDisc ψ s₀ := ⟨hψ.1, by rw [mem_preimage, hψ.2.1]; exact mem_ball_self (Real.exp_pos _)⟩

lemma lt_of_mem_endDisc {s₀ : ℝ} (hy : y ∈ endDisc ψ s₀) {p : ℝ × ℝ} (hp : ψ y = expPolar p) : s₀ < p.1 := by
  have h := mem_ball_zero_iff.1 hy.2
  rw [hp, GWMemoir.norm_expPolar, Real.exp_lt_exp] at h
  nlinarith [Real.pi_pos]

lemma ne_zero_of_notMem (hψ : W'.IsDisk ψ z') (hz : z' ∈ W'.pts) (hy : y ∈ ψ.source) (h : y ∉ W'.pts) : ψ y ≠ 0 := fun h0 => h (by
  rwa [ψ.injOn hy hψ.hol.1 (h0.trans hψ.hol.2.1.symm)])

lemma eq_of_mem_endDisc (hψ : W'.IsDisk ψ z') {s₀ : ℝ} (hs : 0 ≤ s₀) (hy : y ∈ endDisc ψ s₀) (h : y ∈ W'.pts) : y = z' :=
  hψ.sep y h hy.1 ((mem_ball_zero_iff.1 hy.2).le.trans (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])))

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Z : ScBanach} {x₀ : Z 0} {ℓ : ℕ}

include hJ in
/-- **An sc-smooth family of functions on the cylinder with the weights of `W'` at `z'` gives a family of forms near `z'`** which satisfies the local conditions. -/
theorem isLocalFamilyOn_endForm (hℓ : 2 ≤ ℓ) (hℓ3 : ℓ ≤ 3) (hψ : W'.IsDisk ψ z') (hz : z' ∈ W'.pts) {G : Z 0 → ℝ × ℝ → F} {O : Set (Z 0)} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    (hG : IsScCyl (fun m => W'.w m z') (W'.w_nonneg 0 z') (W'.mono z') ℓ O G) (cG : ∀ x ∈ O, Continuous (G x)) (pG : ∀ x ∈ O, ∀ s t, G x (s, t + 1) = G x (s, t)) {s₀ : ℝ} (hs : 0 ≤ s₀) :
    IsLocalFamilyOn W' J₀ ℓ δ h0 hmono (fun x => endForm X' J₀ ψ (G x)) x₀ O (endDisc ψ s₀) := by
  have hH := hψ.hol
  refine ⟨hO, hx₀, fun x _ y hy _ v => endForm_anti hJ hH hy.1 _ v, fun x _ y hy hyW => endForm_zero (by rw [eq_of_mem_endDisc hψ hs hy hyW, hH.2.1]), fun y hy hyW => ?_, fun y hy hyW => ?_, fun z hz' hzW => ?_⟩
  · have hn := ne_zero_of_notMem hψ hz hy.1 hyW
    refine ⟨ψ, z', hH, hy.1, ?_⟩
    have h1 : ScFormAt ℓ δ h0 hmono (fun x w => G x (polL (Complex.log w))) x₀ (ψ y) := by
      refine scFormAt_of_isScCyl' hℓ hO hG pG hx₀ hn ?_
      filter_upwards [(continuousAt_fst (p := (x₀, ψ y))).eventually (hO.mem_nhds hx₀), (continuousAt_snd (p := (x₀, ψ y))).eventually (isOpen_ne.mem_nhds hn)] with q h2 h3 p hp
      exact per_eq (pG q.1 h2) ((expPolar_polL_log h3).trans hp.symm)
    have hU := isOpen_univ (X := Z 0)
    have hθ : IsScSmooth (F := ScBanach.const ℝ) (univ : Set (Z 0)) fun _ => (0 : ℝ) := isScSmooth_const_val (isScDomain_open hU) _
    refine (scFormAt_mulP h1 hℓ hℓ3 hU (mem_univ x₀) hθ (Φ := fun w => conjMul J₀ (-2 * Real.pi * w.2)⁻¹) ?_).congr ?_
    · filter_upwards [(continuousAt_snd (p := ((0 : ℝ), ψ y))).eventually (isOpen_ne.mem_nhds hn)] with w hw
      have h2 : ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => (-2 * Real.pi * w.2 : ℂ)) w := contDiffAt_const.mul contDiffAt_snd
      exact (conjMul J₀).contDiff.contDiffAt.comp w (h2.inv (mul_ne_zero (by simp [Real.pi_ne_zero]) hw))
    · filter_upwards [(continuousAt_snd (p := (x₀, ψ y))).eventually (ψ.open_target.mem_nhds (ψ.map_source hy.1)), (continuousAt_snd (p := (x₀, ψ y))).eventually (isOpen_ne.mem_nhds hn)] with q h2 h3
      have e := ψ.right_inv h2
      rw [read, endForm_vec hH (ψ.map_target h2) (by rw [e]; exact h3), e]
  · have hn := ne_zero_of_notMem hψ hz hy.1 hyW
    have hs' : ∀ᶠ y' in 𝓝 y, y' ∈ ψ.source ∧ ψ y' ≠ 0 := Filter.Eventually.and (ψ.open_source.mem_nhds hy.1) ((ψ.continuousAt hy.1).eventually (isOpen_ne.mem_nhds hn))
    filter_upwards [(continuousAt_fst (p := (x₀, y))).eventually (hO.mem_nhds hx₀), (continuousAt_snd (p := (x₀, y))).eventually hs'.eventually_nhds] with q h1 h2
    refine ⟨ψ, z', hH, h2.self_of_nhds.1, ?_⟩
    obtain ⟨h3, h4⟩ := h2.self_of_nhds
    -- near `y'` the logarithm is replaced by a continuous one
    have h8 : ψ q.2 / ψ q.2 ∈ Complex.slitPlane := by rw [div_self h4]; exact Complex.one_mem_slitPlane
    have hsl : ∀ᶠ w in 𝓝 q.2, ψ w / ψ q.2 ∈ Complex.slitPlane := ((ψ.continuousAt h3).div_const _).eventually (Complex.isOpen_slitPlane.mem_nhds h8)
    have h5 : ContinuousAt (fun w => conjMul J₀ (-2 * Real.pi * ψ w)⁻¹ (G q.1 (polL (Complex.log (ψ q.2)) + polL (Complex.log (ψ w / ψ q.2))))) q.2 := by
      have c1 : ContinuousAt (fun w => ((-2 * Real.pi * ψ w : ℂ))⁻¹) q.2 := (continuousAt_const.mul (ψ.continuousAt h3)).inv₀ (mul_ne_zero (by simp [Real.pi_ne_zero]) h4)
      have c2 : ContinuousAt (fun w => Complex.log (ψ w / ψ q.2)) q.2 := ((ψ.continuousAt h3).div_const _).clog h8
      have c3 : ContinuousAt (fun w => polL (Complex.log (ψ q.2)) + polL (Complex.log (ψ w / ψ q.2))) q.2 := continuousAt_const.add (ContinuousAt.comp (g := polL) polL.continuous.continuousAt c2)
      exact (ContinuousAt.comp (g := conjMul J₀) (conjMul J₀).continuous.continuousAt c1).clm_apply (ContinuousAt.comp (g := G q.1) (cG q.1 h1).continuousAt c3)
    refine h5.congr ?_
    filter_upwards [h2, hsl] with w h6 h7
    rw [endForm_vec hH h6.1 h6.2]
    congr 1
    refine per_eq (pG q.1 h1) ?_
    rw [expPolar_add_polL, expPolar_polL_log h4, Complex.exp_log (Complex.slitPlane_ne_zero h7), expPolar_polL_log h6.2, mul_div_cancel₀ _ h4]
  · have e := eq_of_mem_endDisc hψ hs hz' hzW
    subst e
    exact ⟨ψ, s₀, G, hψ, hs, hG, fun x hx => ⟨⟨cG x hx, pG x hx⟩, fun p hp => (endForm_ds hH (hψ.polar_mem (hs.trans hp)) (pG x hx) (hψ.apply_polar (hs.trans hp))).symm⟩⟩

end EndForm

end SFT
