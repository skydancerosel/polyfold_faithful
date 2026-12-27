import SFT.Building.IndexOrbitClosed
import SFT.Building.IndexGlobalChange

/-!
# Winding numbers of loops in `ℂ ∖ 0` and determinants of complex linear maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 (the index of the linearized operator) and Lecture 8 (gluing); preparation for the first Chern number
of a glued building.

* `Wind f k`: the loop `f : ℝ → ℂ ∖ 0` of period `1` has the winding number `k`; `Wind.unique`, `Wind.mul`, `Wind.neg`, `Wind.const`, **`Wind.homotopy`**, `Wind.close`, `Wind.of_tendsto`.
* `cdet M`: the determinant over `ℂ` of the complex linear part of `M`; `cdet_comp`, `cdet_ne_zero`, `contDiff_cdet`.
* `wind_unitary`: for a unitary loop `β` the winding number of `det_ℂ β` is the Maslov index `μ_M(β)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped ContDiff

noncomputable section

namespace SFT.Glue

local notation "S¹" => AddCircle (1 : ℝ)

/-! ## 1. Winding numbers -/

/-- **The loop `f : ℝ → ℂ ∖ 0` has the winding number `k`.** -/
def Wind (f : ℝ → ℂ) (k : ℤ) : Prop :=
  Continuous f ∧ (∀ t, f t ≠ 0) ∧ (∀ t, f (t + 1) = f t) ∧ ∃ F : ℝ → ℝ, Continuous F ∧ (∀ t, (F t : S¹) = angle (f t)) ∧ ∀ t, F (t + 1) = F t + k

variable {f g : ℝ → ℂ} {k l : ℤ}

/-- For a map on the circle it is the degree of the angle. -/
theorem wind_of_hasDegree {h : S¹ → ℂ} (hc : Continuous h) (h0 : ∀ t, h t ≠ 0) (hd : HasDegree (fun t => angle (h t)) k) : Wind (fun t => h (t : S¹)) k :=
  ⟨hc.comp continuous_coeCircle, fun _ => h0 _, fun t => by beta_reduce; rw [AddCircle.coe_add_period], hd⟩

theorem Wind.congr (h : Wind f k) (hfg : ∀ t, f t = g t) : Wind g k := (funext hfg : f = g) ▸ h

/-- The function on the circle. -/
def perL (f : ℝ → ℂ) (hp : ∀ t, f (t + 1) = f t) : S¹ → ℂ := Periodic.lift (show Periodic f 1 from hp)

lemma perL_coe (hp : ∀ t, f (t + 1) = f t) (t : ℝ) : perL f hp (t : S¹) = f t := Periodic.lift_coe _ _

theorem continuous_lift (hf : Continuous f) (hp : ∀ t, f (t + 1) = f t) : Continuous (perL f hp) :=
  continuous_of_comp_coeCircle (hf.congr fun t => (perL_coe hp t).symm)

theorem exists_wind (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) (hp : ∀ t, f (t + 1) = f t) : ∃ k, Wind f k := by
  have h1 : ∀ x : S¹, perL f hp x ≠ 0 := fun x => by
    obtain ⟨t, rfl⟩ := surjective_coeCircle x
    rw [perL_coe]; exact h0 t
  obtain ⟨k, hk⟩ := exists_hasDegree (continuous_angle_comp (continuous_lift hf hp) h1)
  exact ⟨k, (wind_of_hasDegree (continuous_lift hf hp) h1 hk).congr fun t => perL_coe _ _⟩

theorem Wind.unique (h1 : Wind f k) (h2 : Wind f l) : k = l := by
  obtain ⟨-, -, -, F, hF, a1, a2⟩ := h1
  obtain ⟨-, -, -, G, hG, b1, b2⟩ := h2
  obtain ⟨n, hn⟩ := exists_int_of_coe_eq hF hG fun t => (a1 t).trans (b1 t).symm
  have h3 := a2 0
  rw [hn, hn, b2] at h3
  have h4 : (l : ℝ) = k := by linarith
  exact_mod_cast h4.symm

theorem Wind.mul (h1 : Wind f k) (h2 : Wind g l) : Wind (fun t => f t * g t) (k + l) := by
  obtain ⟨a, b, c, F, hF, a1, a2⟩ := h1
  obtain ⟨a', b', c', G, hG, b1, b2⟩ := h2
  refine ⟨a.mul a', fun t => mul_ne_zero (b t) (b' t), fun t => by beta_reduce; rw [c, c'], fun t => F t + G t, hF.add hG, fun t => ?_, fun t => ?_⟩
  · rw [AddCircle.coe_add, a1, b1, angle_mul (b t) (b' t)]
  · simp only [a2, b2]; push_cast; ring

theorem Wind.const {c : ℂ} (hc : c ≠ 0) : Wind (fun _ => c) 0 :=
  ⟨continuous_const, fun _ => hc, fun _ => rfl, fun _ => c.arg / (2 * Real.pi), continuous_const, fun _ => (angle_eq_coe c).symm, fun _ => by simp⟩

/-- The loop in the opposite direction, with a phase. -/
theorem Wind.neg (h : Wind f k) (θ : ℝ) : Wind (fun t => f (θ - t)) (-k) := by
  obtain ⟨a, b, c, F, hF, a1, a2⟩ := h
  refine ⟨a.comp (continuous_const.sub continuous_id), fun t => b _, fun t => ?_, fun t => F (θ - t), hF.comp (continuous_const.sub continuous_id), fun t => a1 _, fun t => ?_⟩
  · beta_reduce; rw [← c (θ - (t + 1))]; congr 1; ring
  · have h1 := a2 (θ - (t + 1))
    rw [show θ - (t + 1) + 1 = θ - t by ring] at h1
    beta_reduce; rw [h1]; push_cast; ring

/-- The inverse of a loop. -/
theorem Wind.inv (h : Wind f k) : Wind (fun t => (f t)⁻¹) (-k) := by
  obtain ⟨l, hl⟩ := exists_wind (f := fun t => (f t)⁻¹) (h.1.inv₀ h.2.1) (fun t => inv_ne_zero (h.2.1 t)) fun t => by rw [h.2.2.1]
  have h1 := (h.mul hl).unique ((Wind.const one_ne_zero).congr fun t => (mul_inv_cancel₀ (h.2.1 t)).symm)
  rwa [show -k = l by omega]

/-- **Homotopy invariance**, with a connected parameter space. -/
theorem Wind.homotopy {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {H : X × ℝ → ℂ} (hH : Continuous H) (h0 : ∀ p, H p ≠ 0) (hp : ∀ x t, H (x, t + 1) = H (x, t)) {x : X}
    (h : Wind (fun t => H (x, t)) k) (y : X) : Wind (fun t => H (y, t)) k := by
  let G : X × S¹ → ℂ := fun p => perL (fun t => H (p.1, t)) (hp p.1) p.2
  have hG : ∀ x (t : ℝ), G (x, (t : S¹)) = H (x, t) := fun x t => perL_coe _ _
  have hq : IsOpenQuotientMap (Prod.map id (fun t : ℝ => (t : S¹)) : X × ℝ → X × S¹) :=
    IsOpenQuotientMap.id.prodMap ⟨surjective_coeCircle, continuous_coeCircle, QuotientAddGroup.isOpenMap_coe⟩
  have hGc : Continuous G := hq.isQuotientMap.continuous_iff.2 (hH.congr fun p => (hG p.1 p.2).symm)
  have hG0 : ∀ p, G p ≠ 0 := fun ⟨x, s⟩ => by
    obtain ⟨t, rfl⟩ := surjective_coeCircle s
    rw [hG]; exact h0 _
  have h1 : HasDegree (fun s => angle (G (x, s))) k := by
    obtain ⟨-, -, -, F, hF, a1, a2⟩ := h
    exact ⟨F, hF, fun t => (a1 t).trans (congrArg angle (hG x t).symm), a2⟩
  exact (wind_of_hasDegree (hGc.comp (Continuous.prodMk_right y)) (fun _ => hG0 _) (HasDegree.of_preconnected (continuous_angle_comp hGc hG0) h1 y)).congr fun t => hG y t

/-- Homotopies with the parameter in a preconnected set. -/
theorem Wind.homotopyOn {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {H : X × ℝ → ℂ} (hH : ContinuousOn H (S ×ˢ univ)) (h0 : ∀ x ∈ S, ∀ t, H (x, t) ≠ 0)
    (hp : ∀ x ∈ S, ∀ t, H (x, t + 1) = H (x, t)) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (h : Wind (fun t => H (x, t)) k) : Wind (fun t => H (y, t)) k := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  exact Wind.homotopy (H := fun p : S × ℝ => H (p.1, p.2)) (hH.comp_continuous (by fun_prop) fun p => ⟨p.1.2, mem_univ _⟩) (fun p => h0 _ p.1.2 _) (fun p t => hp _ p.2 t)
    (x := ⟨x, hx⟩) h ⟨y, hy⟩

/-- Loops which are close to each other have the same winding number. -/
theorem Wind.close (h : Wind f k) (hg : Continuous g) (hp : ∀ t, g (t + 1) = g t) (hfg : ∀ t, ‖g t - f t‖ < ‖f t‖) : Wind g k := by
  have h1 := Wind.homotopyOn (S := Icc (0 : ℝ) 1) (H := fun p => f p.2 + (p.1 : ℂ) * (g p.2 - f p.2)) isPreconnected_Icc
    (Continuous.continuousOn (((h.1.comp continuous_snd)).add ((Complex.continuous_ofReal.comp continuous_fst).mul ((hg.comp continuous_snd).sub (h.1.comp continuous_snd)))))
    (fun s hs t h2 => ?_) (fun s _ t => by simp only [hp, h.2.2.1]) (x := 0) (y := 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (k := k) (h.congr fun t => by simp)
  · exact h1.congr fun t => by simp
  · have h3 : ‖f t‖ = ‖(s : ℂ) * (g t - f t)‖ := (congrArg norm (eq_neg_of_add_eq_zero_left h2)).trans (norm_neg _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1] at h3
    nlinarith [hfg t, norm_nonneg (g t - f t), hs.2]

/-- The winding number of a uniform limit. -/
theorem Wind.of_tendsto {h : ℝ → ℝ → ℂ} (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) (hp : ∀ t, f (t + 1) = f t) {s₀ : ℝ} (hw : ∀ s, s₀ ≤ s → Wind (h s) k)
    (hl : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s, s₁ ≤ s → ∀ t, ‖h s t - f t‖ < ε) : Wind f k := by
  obtain ⟨l, hl'⟩ := exists_wind hf h0 hp
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn (nonempty_Icc.2 zero_le_one) hf.norm.continuousOn
  have h1 : ∀ t, ‖f t₀‖ ≤ ‖f t‖ := fun t => by
    have h2 : f (Int.fract t) = f t := by
      have h3 : Periodic f 1 := hp
      have h4 := h3.int_mul ⌊t⌋ (Int.fract t)
      rw [mul_one, Int.fract_add_floor] at h4
      exact h4.symm
    rw [← h2]; exact ht₀ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  obtain ⟨s₁, hs₁⟩ := hl _ (norm_pos_iff.2 (h0 t₀))
  have h5 := hw (max s₀ s₁) (le_max_left _ _)
  have h6 := hl'.close h5.1 h5.2.2.1 fun t => (hs₁ _ (le_max_right _ _) t).trans_le (h1 t)
  rwa [h5.unique h6]

/-! ## 2. The determinant over `ℂ` -/

section Det

variable {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]

/-- The map commutes with `i`. -/
def IsCL (M : F₀ →L[ℝ] F₀) : Prop := ∀ v, M (Complex.I • v) = Complex.I • M v

/-- **The complex linear part.** -/
def clp (M : F₀ →L[ℝ] F₀) : F₀ →ₗ[ℂ] F₀ where
  toFun v := (1 / 2 : ℝ) • (M v - Complex.I • M (Complex.I • v))
  map_add' v w := by simp only [smul_add, map_add]; module
  map_smul' c v := by
    have h1 : c • v = c.re • v + c.im • (Complex.I • v) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul]; rfl
    have h2 : Complex.I • (Complex.I • v) = -v := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have h3 : ∀ w : F₀, c • w = c.re • w + c.im • (Complex.I • w) := fun w => by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul]; rfl
    have h4 : ∀ (r : ℝ) (w : F₀), Complex.I • (r • w) = r • (Complex.I • w) := fun r w => smul_comm _ _ _
    have h5 : ∀ w : F₀, Complex.I • (Complex.I • w) = -w := fun w => by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [RingHom.id_apply]
    rw [h1, h3 ((1 / 2 : ℝ) • _), smul_add, h4, h4, h2]
    simp only [map_add, map_smul, map_neg, smul_add, smul_sub, h4, h5, smul_neg]
    module

lemma clp_apply {M : F₀ →L[ℝ] F₀} (h : IsCL M) (v : F₀) : clp M v = M v := by
  change (1 / 2 : ℝ) • (M v - Complex.I • M (Complex.I • v)) = M v
  rw [h, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num

/-- **The determinant over `ℂ` of the complex linear part.** -/
def cdet (M : F₀ →L[ℝ] F₀) : ℂ := LinearMap.det (clp M)

lemma IsCL.comp {M N : F₀ →L[ℝ] F₀} (hM : IsCL M) (hN : IsCL N) : IsCL (M ∘L N) := fun v => by
  change M (N _) = _
  rw [hN, hM]; rfl

theorem cdet_comp {M N : F₀ →L[ℝ] F₀} (hM : IsCL M) (hN : IsCL N) : cdet (M ∘L N) = cdet M * cdet N := by
  rw [cdet, cdet, cdet, ← map_mul]
  congr 1
  ext v
  change clp (M ∘L N) v = clp M (clp N v)
  rw [clp_apply (hM.comp hN), clp_apply hN, clp_apply hM]; rfl

theorem cdet_id : cdet (ContinuousLinearMap.id ℝ F₀) = 1 := by
  have h : clp (ContinuousLinearMap.id ℝ F₀) = 1 := LinearMap.ext fun v => clp_apply (fun _ => rfl) v
  rw [cdet, h, map_one]

theorem cdet_ne_zero {M : F₀ →L[ℝ] F₀} (hM : IsCL M) (hi : Injective M) : cdet M ≠ 0 := by
  have h1 : Injective (clp M) := fun v w h => hi (by rwa [clp_apply hM, clp_apply hM] at h)
  have h2 : IsUnit (clp M) := (Module.End.isUnit_iff _).2 ⟨h1, LinearMap.injective_iff_surjective.1 h1⟩
  exact ((LinearMap.isUnit_iff_isUnit_det _).1 h2).ne_zero

theorem contDiff_cdet : ContDiff ℝ ∞ (cdet : (F₀ →L[ℝ] F₀) → ℂ) := by
  classical
  let b := finBasis ℂ F₀
  have h1 : (cdet : (F₀ →L[ℝ] F₀) → ℂ) = fun M => ∑ σ : Equiv.Perm (Fin (finrank ℂ F₀)), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, b.repr (clp M (b i)) (σ i) := funext fun M => by
    rw [cdet, ← LinearMap.det_toMatrix b, Matrix.det_apply']
    simp only [LinearMap.toMatrix_apply]
  rw [h1]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  let q : F₀ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (((LinearMap.proj (σ i)).comp (Finsupp.lcoeFun.comp b.repr.toLinearMap) : F₀ →ₗ[ℂ] ℂ).restrictScalars ℝ)
  have hq : ∀ v, q v = b.repr v (σ i) := fun v => rfl
  change ContDiff ℝ ∞ fun M : F₀ →L[ℝ] F₀ => q ((1 / 2 : ℝ) • (M (b i) - Complex.I • M (Complex.I • b i)))
  exact q.contDiff.comp ((((contDiff_id.clm_apply contDiff_const).sub ((contDiff_id.clm_apply contDiff_const).const_smul Complex.I))).const_smul _)

/-- The determinant in a Hermitian space. -/
theorem cdet_conj {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {e : V ≃L[ℝ] F₀} (he : ∀ v, e (J₀.J v) = Complex.I • e v)
    {T : V →L[ℝ] V} (hT : ∀ v, T (J₀.J v) = J₀.J (T v)) : cdet (Global.cj e T) = detC J₀ T := by
  let e' : J₀.Cx ≃ₗ[ℂ] F₀ :=
    { toFun := fun v => e (show V from v)
      map_add' := fun v w => map_add e _ _
      map_smul' := fun c v => by
        have h1 : (c • v : J₀.Cx) = (c.re • (show V from v) + c.im • J₀.J (show V from v) : V) := rfl
        change e (c • v : J₀.Cx) = c • e v
        rw [h1, map_add, map_smul, map_smul, he]
        conv_rhs => rw [← Complex.re_add_im c]
        rw [add_smul, mul_smul]; rfl
      invFun := fun v => e.symm v
      left_inv := fun v => e.symm_apply_apply _
      right_inv := fun v => e.apply_symm_apply v }
  have h1 : clp (Global.cj e T) = e'.conj (cxPart J₀ T) := LinearMap.ext fun v => by
    rw [clp_apply (Global.cj_cplx he hT)]
    change e (T (e.symm v)) = e (clPart J₀ T (e.symm v))
    rw [clPart_of_commute (ContinuousLinearMap.ext hT)]
  rw [cdet, h1, detC, LinearEquiv.conj_apply, LinearMap.comp_assoc]
  exact LinearMap.det_conj _ _

/-- **The winding number of the determinant of a unitary loop is its Maslov index.** -/
theorem wind_unitary {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {e : V ≃L[ℝ] F₀} (he : ∀ v, e (J₀.J v) = Complex.I • e v)
    (β : UnitaryLoop J₀) : Wind (fun t => cdet (Global.cj e (β.U (t : S¹)))) (maslov (spLoop β)) :=
  (wind_of_hasDegree (continuous_detC.comp (continuous_subtype_val.comp (spLoop β).continuous)) (fun _ => detC_ne_zero _) (hasDegree_maslov (spLoop β))).congr
    fun _ => (cdet_conj he (β.complex _)).symm

end Det

end SFT.Glue
