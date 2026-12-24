import GWMemoir.G3B0
import GWMemoir.G2E4
import GWMemoir.G2A9

/-!
# The perturbed zeros of the family of tori

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 4, `∂̄_J`).

If `∂̄_{J₀} u = r · θ`, `r` real, where `θ` has the value `κ(x) · v` on `∂_s` with `κ ≥ 0`, `κ` not
zero, then `r v = 0`: the mean value of `∂̄_{J₀} u` over the torus is zero, and over the nodal
sphere the integral over the cylinder `ℝ × S¹` is zero, since `u` has the same value at the two
nodal points.

* `g3d_kap_cont`, `g3d_kap_mean_pos`: the cut-off is continuous with positive mean value.
* **`g3d_tor_zero`**: `∂̄_{J₀} (π ∘ f) = r · g3Form` on `T_τ` implies `r = 0` or `br τ l = 0`.
* **`g3d_tor_zero_of_rel`**: the same for a stable map isomorphic to one over `T_τ`, with the
  conclusion that it is constant.
* `g3d_cyl_zero`: the statement on the cylinder; **`g3d_node_zero`**, **`g3d_node_zero_obj`**: on
  the nodal sphere, for a section and for a stable map into `E/Λ`.
* **`g3d_chart_zero`**: the statement for the Cauchy–Riemann section over a chart of forms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-off -/

section Kap

variable (N : G3Num) (τ : G1ybSh)

lemma g3d_pt_quot : Topology.IsQuotientMap g3_pt := by
  have h : IsOpenMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  have hc : Continuous ((↑) : ℝ → UnitAddCircle) := AddCircle.continuous_mk' 1
  have hs : Surjective ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.mk_surjective
  exact (h.prodMap h).isQuotientMap (hc.prodMap hc) (hs.prodMap hs)

theorem g3d_kap_cont : Continuous (N.kap τ) := by
  obtain ⟨K, hK, h⟩ := N.kap_smooth
  refine g3d_pt_quot.continuous_iff.2 ?_
  have e : N.kap τ ∘ g3_pt = fun p : ℝ × ℝ => K (τ.1, p) := funext (h τ)
  rw [e]
  exact hK.continuousOn.comp_continuous (by fun_prop) fun p => τ.2

/-- **The mean value of the cut-off is positive.** -/
theorem g3d_kap_mean_pos : 0 < ∫ x, N.kap τ x ∂g2b_haar := by
  have : Measure.IsOpenPosMeasure g2b_haar :=
    inferInstanceAs (Measure.IsOpenPosMeasure
      ((AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle))
  have hc := g3d_kap_cont N τ
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (N.kap_nonneg τ) (N.kap_pos τ).ne'

end Kap

/-! ## 2. The tori -/

section Tor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **If `D_τ f` has the value `κ v`, then `v = 0`**, for a cut-off `κ`. -/
theorem g3d_mean_zero (N : G3Num) (τ : G1ybSh) (J₀ : E →L[ℝ] E) {f : G1yaT → E} (hf : G2bC1 f)
    {v : E} (h : ∀ t, g2b_dbar τ.1 J₀ f t = N.kap τ t • v) : v = 0 := by
  have h1 := g2b_mean_dbar τ.1 J₀ hf
  rw [show g2b_dbar τ.1 J₀ f = fun t => N.kap τ t • v from funext h, g2b_mean,
    integral_smul_const] at h1
  exact (smul_eq_zero.1 h1).resolve_left (g3d_kap_mean_pos N τ).ne'

lemma g3d_mul_eq_zero {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) {z : ℂ}
    {e₀ : E} (he : e₀ ≠ 0) (h : g2d_mul J₀ z e₀ = 0) : z = 0 := by
  by_contra hz
  apply he
  rw [← g2d_mul_inv hsq hz e₀, h, map_zero]

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) (d : ℝ)

/-- **The perturbed zeros over `T_τ`**: `∂̄_{J₀} (π_Λ ∘ f) = r · g3Form` implies `r = 0` or
`br τ l = 0`. -/
theorem g3d_tor_zero (N : G3Num) {e₀ : E} (he : e₀ ≠ 0) (τ : G1ybSh) (l : Fin 24) (r : ℝ)
    {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3)
    (h : (g1ye_map L hsq hskew d τ f hf).dbar (torusJ L J₀ hsq) = r • g3Form N J₀ e₀ τ l) :
    r = 0 ∨ N.br τ l = 0 := by
  have h1 : ∀ t, g2b_dbar τ.1 J₀ f t = N.kap τ t • (r • g2d_mul J₀ (conj (N.br τ l)) e₀) := by
    intro t
    have h2 := g2b_dbar_map L hsq hskew d τ hf t 1
    have h3 : (g1ye_map L hsq hskew d τ f hf).dbar (torusJ L J₀ hsq) t (gwIsoT_E 1) =
        r • (g3Form N J₀ e₀ τ l t (gwIsoT_E 1)) :=
      congrArg (fun ξ : Form E (g1yb_surf τ) => ξ t (gwIsoT_E 1)) h
    have h4 : g3Form N J₀ e₀ τ l t (gwIsoT_E 1) = N.kap τ t • g2d_mul J₀ (conj (N.br τ l)) e₀ := by
      refine (g2d_ofVal_apply (g1yb_surf τ) _ t _).trans ?_
      rw [LinearIsometryEquiv.symm_apply_apply, map_one, g2d_mul_one]
    have h5 : cmulL J₀ (conj (1 : ℂ)) (g2b_dbar τ.1 J₀ f t) = g2b_dbar τ.1 J₀ f t := by
      rw [map_one, cmulL_apply]; simp
    rw [← h5, ← h2, h3, h4, smul_comm]
  have h6 := g3d_mean_zero N τ J₀ (g2b_lift_contDiff_one le_rfl hf) h1
  rcases smul_eq_zero.1 h6 with h7 | h7
  · exact Or.inl h7
  · exact Or.inr ((map_eq_zero _).1 (g3d_mul_eq_zero hsq he h7))

lemma g3d_form_zero (N : G3Num) (e₀ : E) {τ : G1ybSh} {l : Fin 24} {r : ℝ}
    (h : r = 0 ∨ N.br τ l = 0) : r • g3Form N J₀ e₀ τ l = 0 := by
  rcases h with h | h
  · rw [h, zero_smul]
  · funext x
    refine ContinuousLinearMap.ext fun v => ?_
    change r • g3Form N J₀ e₀ τ l x v = 0
    have : g3Form N J₀ e₀ τ l x v = 0 := by
      refine (g2d_ofVal_apply (g1yb_surf τ) _ x v).trans ?_
      have : g2d_mul J₀ (conj (N.br τ l)) e₀ = 0 := by rw [h, map_zero, g2d_mul_apply]; simp
      rw [this, smul_zero, map_zero]
    rw [this, smul_zero]

/-- With the conclusion that `f` is constant. -/
theorem g3d_tor_const (N : G3Num) {e₀ : E} (he : e₀ ≠ 0) (τ : G1ybSh) (l : Fin 24) (r : ℝ)
    {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3)
    (h : (g1ye_map L hsq hskew d τ f hf).dbar (torusJ L J₀ hsq) = r • g3Form N J₀ e₀ τ l) :
    (g1ye_map L hsq hskew d τ f hf).IsHolomorphic (torusJ L J₀ hsq) ∧ ∀ s t, f s = f t := by
  have h1 : (g1ye_map L hsq hskew d τ f hf).IsHolomorphic (torusJ L J₀ hsq) := fun x =>
    congrFun (h.trans (g3d_form_zero N e₀ (g3d_tor_zero L hsq hskew d N he τ l r hf h))) x
  exact ⟨h1, (g2b_map_isHolomorphic_iff L hsq hskew d τ hf).1 h1⟩

variable {L hsq hskew d}

/-- **The perturbed zeros among the stable maps isomorphic to one over `T_τ`**: if the form
`∂̄_{J₀} α` corresponds to `r · g3Form` under an isomorphism `φ : α → (T_τ, 0, π_Λ ∘ f)`, then
`r = 0` or `br τ l = 0`, and the form `∂̄_{J₀} α` is zero. -/
theorem g3d_tor_zero_of_rel (N : G3Num) {e₀ : E} (he : e₀ ≠ 0) (τ : G1ybSh) (l : Fin 24) (r : ℝ)
    {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 d}
    (φ : GWMor (torusOmega L J₀ hsq hskew) 1 3 d) (h1 : φ.1 = α)
    (h2 : φ.2.1 = g1ye_map L hsq hskew d τ f hf)
    (h : G2dRel φ (g2dForm (torusJ L J₀ hsq) α) ⟨g1yb_surf τ, r • g3Form N J₀ e₀ τ l⟩) :
    (r = 0 ∨ N.br τ l = 0) ∧ α.IsHolomorphic (torusJ L J₀ hsq) := by
  have h3 := (g2dForm_rel (torusJ L J₀ hsq) φ h1 h2).unique h
  have h4 : g2dForm (torusJ L J₀ hsq) (g1ye_map L hsq hskew d τ f hf) =
      ⟨g1yb_surf τ, (g1ye_map L hsq hskew d τ f hf).dbar (torusJ L J₀ hsq)⟩ :=
    g2dForm_of_nodes _ rfl
  have h5 : (g1ye_map L hsq hskew d τ f hf).dbar (torusJ L J₀ hsq) = r • g3Form N J₀ e₀ τ l :=
    eq_of_heq (Sigma.mk.inj_iff.1 (h4.symm.trans h3)).2
  refine ⟨g3d_tor_zero L hsq hskew d N he τ l r hf h5, ?_⟩
  have h6 := (g3d_tor_const L hsq hskew d N he τ l r hf h5).1
  obtain ⟨β, γ, g⟩ := φ
  change β = α at h1
  change γ = _ at h2
  subst h1 h2
  exact (StableMap.Iso.isHolomorphic_iff _ g).2 h6

end Tor

/-! ## 3. The cylinder -/

section Cyl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The statement on the cylinder**: `F : ℝ × ℝ → E` of class `C¹`, bounded, periodic in `t`,
with the same limit for `s → ± ∞`, and `½ (∂_s F + J ∂_t F) = κ · v` with `κ ≥ 0` continuous and
positive somewhere on `0 ≤ t ≤ 1`.  Then `v = 0`. -/
theorem g3d_cyl_zero (J : E →L[ℝ] E) {F : ℝ × ℝ → E} (hF : ContDiff ℝ 1 F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) (hper : ∀ s, F (s, 1) = F (s, 0)) {p : E}
    (hp : ∀ t, Tendsto (fun s => F (s, t)) atTop (𝓝 p))
    (hn : ∀ t, Tendsto (fun s => F (-s, t)) atTop (𝓝 p)) {κ : ℝ × ℝ → ℝ} (hκ : Continuous κ)
    (hκ0 : ∀ x, 0 ≤ κ x) {x₀ : ℝ × ℝ} (hx : 0 < κ x₀) (hx1 : x₀.2 ∈ Icc (0 : ℝ) 1) {v : E}
    (h : ∀ x, (1 / 2 : ℝ) • (fderiv ℝ F x (1, 0) + J (fderiv ℝ F x (0, 1))) = κ x • v) :
    v = 0 := by
  have hFc := hF.continuous
  have hd : ∀ x, HasFDerivAt F (fderiv ℝ F x) x := fun x =>
    (hF.differentiable one_ne_zero x).hasFDerivAt
  have h2 : ∀ x, fderiv ℝ F x (1, 0) + (J.comp (fderiv ℝ F x)) (0, 1) = (2 * κ x) • v := by
    intro x
    have := congrArg (fun y => (2 : ℝ) • y) (h x)
    simp only [smul_smul] at this
    norm_num at this
    exact this
  -- the integral over `[-R, R] × [0, 1]`
  have key : ∀ R : ℝ, (∫ s in (-R)..R, ∫ t in (0 : ℝ)..1, 2 * κ (s, t)) • v =
      (∫ t in (0 : ℝ)..1, F (R, t)) - ∫ t in (0 : ℝ)..1, F (-R, t) := by
    intro R
    have h3 := integral2_divergence_prod_of_hasFDerivAt F (fun x => J (F x)) (fun x => fderiv ℝ F x)
      (fun x => J.comp (fderiv ℝ F x)) (-R) 0 R 1 hFc.continuousOn
      (J.continuous.comp hFc).continuousOn (fun x _ => hd x)
      (fun x _ => J.hasFDerivAt.comp x (hd x)) (by
        simp only [h2]
        exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact
          (isCompact_uIcc.prod isCompact_uIcc))
    simp only [h2, hper] at h3
    rw [sub_self, zero_add] at h3
    rw [← h3, ← intervalIntegral.integral_smul_const]
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact (intervalIntegral.integral_smul_const _ _).symm
  -- the limit of the right side
  have hlim : ∀ {G : ℝ → ℝ × ℝ}, (∀ s, Continuous fun t : ℝ => ((G s).1, t)) →
      (∀ t, Tendsto (fun s => F ((G s).1, t)) atTop (𝓝 p)) →
      Tendsto (fun s => ∫ t in (0 : ℝ)..1, F ((G s).1, t)) atTop
        (𝓝 (∫ _ in (0 : ℝ)..1, p)) := by
    intro G hG hGp
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun s => (hFc.comp (hG s)).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ fun t _ => hC _) (by simp)
      (ae_of_all _ fun t _ => hGp t)
  have h4 : Tendsto (fun R : ℝ => (∫ s in (-R)..R, ∫ t in (0 : ℝ)..1, 2 * κ (s, t)) • v) atTop
      (𝓝 0) := by
    have h5 := (hlim (G := fun s => (s, 0)) (fun s => by fun_prop) hp).sub
      (hlim (G := fun s => (-s, 0)) (fun s => by fun_prop) hn)
    rw [sub_self] at h5
    exact h5.congr fun R => (key R).symm
  -- the integrals of `κ` are bounded below
  set I : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, 2 * κ (s, t) with hI
  have hIc : Continuous I := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop) 0 1
  have hI0 : ∀ s, 0 ≤ I s := fun s => intervalIntegral.integral_nonneg zero_le_one fun t _ =>
    mul_nonneg zero_le_two (hκ0 _)
  have hIx : 0 < I x₀.1 := intervalIntegral.integral_pos zero_lt_one
    (Continuous.continuousOn (by fun_prop)) (fun t _ => mul_nonneg zero_le_two (hκ0 _))
    ⟨x₀.2, hx1, mul_pos two_pos hx⟩
  set R₀ : ℝ := |x₀.1| + 1 with hR₀
  have hR0 : 0 < R₀ := by positivity
  have hm : 0 < ∫ s in (-R₀)..R₀, I s := intervalIntegral.integral_pos (by linarith)
    hIc.continuousOn (fun s _ => hI0 s)
    ⟨x₀.1, ⟨by linarith [neg_abs_le x₀.1], by linarith [le_abs_self x₀.1]⟩, hIx⟩
  have h6 : ∀ᶠ R : ℝ in atTop, (∫ s in (-R₀)..R₀, I s) * ‖v‖ ≤
      ‖(∫ s in (-R)..R, ∫ t in (0 : ℝ)..1, 2 * κ (s, t)) • v‖ := by
    filter_upwards [eventually_ge_atTop R₀] with R hR
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_abs_self _)) (norm_nonneg v)
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) hR
      (ae_of_all _ hI0) (hIc.intervalIntegrable _ _)
  have h7 := ge_of_tendsto h4.norm h6
  rw [norm_zero] at h7
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h7 hm)

end Cyl

/-! ## 4. The nodal sphere -/

section Node

lemma g3d_P_top (t : ℝ) : Tendsto (fun s : ℝ => gwIsoCmp_P (s, t)) atTop (𝓝 (pt 2)) := by
  have h1 : Tendsto (fun s : ℝ => expPolar (s, t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : ∀ s : ℝ, ‖expPolar (s, t)‖ = Real.exp (-(2 * Real.pi) * s) := fun s => by
      simp [expPolar, Complex.norm_exp]
    simp only [h2]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
  have h3 : Continuous (nodeU_chart.symm : ℂ → S2) :=
    (contMDiff_holChart_symm (-1) (by norm_num)).continuous
  rw [← nodeSa_chi_symm_zero]
  exact (h3.tendsto 0).comp h1

lemma g3d_P_bot (t : ℝ) : Tendsto (fun s : ℝ => gwIsoCmp_P (-s, t)) atTop (𝓝 (-pt 2)) := by
  have h1 : ∀ s : ℝ, gwIsoCmp_P (-s, t) = gwIso_R (gwIsoCmp_P (s, -t)) := fun s => by
    rw [gwIsoCmp_R_P]; congr 1; ext <;> simp
  simp only [h1]
  have h2 : Continuous (gwIso_R : S2 → S2) := gwIso_R.continuous
  rw [← gwIso_R_pt2]
  exact (h2.tendsto _).comp (g3d_P_top (-t))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)

/-- **The perturbed zeros on the nodal sphere**: for `η` with the same value at the two nodal
points, if the reading of `∂̄η` in the coordinate `s + i t` of `S² \ {±e₂}` is `κ · v` with a
continuous cut-off `κ ≥ 0`, not zero, then `v = 0`. -/
theorem g3d_node_zero (hJ : ∀ x, J.J x = J.J 0) {η : Section E sphereNode} (hη : GwIsoGSec η)
    (hm : (η (pt 2) : E) = η (-pt 2)) {κ : ℝ × ℝ → ℝ} (hκ : Continuous κ) (hκ0 : ∀ x, 0 ≤ κ x)
    {x₀ : ℝ × ℝ} (hx : 0 < κ x₀) (hx1 : x₀.2 ∈ Icc (0 : ℝ) 1) {v : E}
    (h : ∀ x, gwIsoCmp_read (sphereNode.dbar J η) (gwIsoCmp_P x) = κ x • v) : v = 0 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hη.1.continuousOn
  refine g3d_cyl_zero (J.J 0) (g2a_Fp_contDiff hη) (C := C) (fun x => hC _ (mem_univ _))
    (fun s => ?_) (p := η (pt 2)) (fun t => (hη.1.tendsto _).comp (g3d_P_top t)) (fun t => ?_)
    hκ hκ0 hx hx1 fun x => ?_
  · have := gwIsoCmp_P_add_int s 0 1
    simp only [gwIsoCmp_Fp]
    rw [← this]; norm_num
  · rw [hm]
    exact (hη.1.tendsto _).comp (g3d_P_bot t)
  · rw [← h x]
    refine (g2a_Fp_read_dbar J hη x).symm.trans ?_
    exact congrArg (fun ζ : Form E sphereNode => gwIsoCmp_read ζ (gwIsoCmp_P x))
      (g2a_projF_eq J hJ η)

lemma g3d_read_off (ξ : Form E sphereNode) (x : ℝ × ℝ) :
    gwIsoCmp_read (g2dOff sphereNode ξ) (gwIsoCmp_P x) = gwIsoCmp_read ξ (gwIsoCmp_P x) := by
  have h := gwIsoCmp_P_not_nd x
  rw [gwIsoCmp_read_of h, gwIsoCmp_read_of h, g2dOff_of _ fun h' => h ((g2dNd_sphere _).1 h')]

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : Neck.IsCutoff β)

/-- **The perturbed zeros of the node chart over `a = 0`**: if the form `∂̄_{J₀}` (off the nodal
points) of the stable map `(S² / ±e₂, π_Λ ∘ η_v)` is `r · θ`, `r` real, and `θ` has the reading
`κ · w` with a continuous cut-off `κ ≥ 0`, not zero, and `w ≠ 0`, then `r = 0`. -/
theorem g3d_node_zero_obj (x : gwIsoLF_O S j hD hF hδ0 hβ) (ha : x.down.1.1 = 0)
    {κ : ℝ × ℝ → ℝ} (hκ : Continuous κ) (hκ0 : ∀ x, 0 ≤ κ x) {x₀ : ℝ × ℝ} (hx : 0 < κ x₀)
    (hx1 : x₀.2 ∈ Icc (0 : ℝ) 1) {w : E} (hw : w ≠ 0) {θ : Form E sphereNode}
    (hθ : ∀ x, gwIsoCmp_read θ (gwIsoCmp_P x) = κ x • w) (r : ℝ)
    (h : g2dForm (torusJ L J₀ hsq)
      (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ (g1ydNP L S j hD hF hδ0 hβ x)) =
        ⟨sphereNode, r • θ⟩) :
    r = 0 := by
  rw [g1ydNObj_zero L hsq hskew S j hD hS hF hδ0 hδ hβ x ha] at h
  set η := gwIsoU_eta hD x.down.1.2 with hη
  have hη1 : GwIsoGSec η := gwIsoG_sec_eta hD hS x.down.1.2
  have h1 : g2dOff sphereNode (sphereNode.dbar (torusJ L J₀ hsq) (torusPi L ∘ η)) = r • θ :=
    eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have h2 : (sphereNode.dbar (torusJ L J₀ hsq) (torusPi L ∘ η)) =
      sphereNode.dbar (g2b_Jc hsq) η :=
    funext fun y => g2a_dbar_push (g2b_Jc hsq) L hsq sphereNode (fun _ => rfl) hη1.1 y
  rw [h2] at h1
  have h3 : r • w = 0 := g3d_node_zero (g2b_Jc hsq) (fun _ => rfl) hη1
    ((gwIsoU_eta_spec hD x.down.1.2).2.1 _ _ rfl) hκ hκ0 hx hx1 fun y => by
      rw [← g3d_read_off, h1, gwIsoCmp_read_smul, Pi.smul_apply, hθ, smul_comm]
  exact (smul_eq_zero.1 h3).resolve_right hw

end Node

/-! ## 5. The section over a chart of forms -/

section Chart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)} {d : ℝ}
  {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 d)}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {Ψ : (gwSub Ob hfin).Uniformizer} {Φ : GwIsoFormFam} {C : G2dCh Ψ Φ}
  {g : ∀ q, C.data.rep.L q}

/-- **The perturbed zeros over a chart**: if the value at `q` of the Cauchy–Riemann section is read
as `r · g3Form` over an isomorphism from the object of `q` to `(T_τ, 0, π_Λ ∘ f)`, then `r = 0` or
`br τ l = 0`, and the value is `0`. -/
theorem g3d_chart_zero (hg : G2dCR C (torusJ L J₀ hsq) g) (N : G3Num) {e₀ : E} (he : e₀ ≠ 0)
    (τ : G1ybSh) (l : Fin 24) (r : ℝ) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E 3) (q : Ψ.O)
    (φ : GWMor (torusOmega L J₀ hsq hskew) 1 3 d) (h1 : φ.1 = (Ψ.obj q).1)
    (h2 : φ.2.1 = g1ye_map L hsq hskew d τ f hf)
    (h : G2dRel φ (C.sg q (g q).1.down) ⟨g1yb_surf τ, r • g3Form N J₀ e₀ τ l⟩) :
    (r = 0 ∨ N.br τ l = 0) ∧ g q = 0 := by
  rw [hg.val] at h
  obtain ⟨h3, h4⟩ := g3d_tor_zero_of_rel N he τ l r hf φ h1 h2 h
  refine ⟨h3, (hg.zero_iff q).2 ?_⟩
  rw [show (Ψ.obj q).1.dbar (torusJ L J₀ hsq) = 0 from funext h4]
  exact g2dOff_zero _

end Chart

end GWMemoir
