import GWMemoir.P1Hu7

/-!
# The charts at twisted triple points at glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued points),
for genus `0`, three marked points and `Q = S²`.

* `p1hu8_enc`: a space of dimension at most `8` as a retract of `ℝ⁸` by linear maps;
* `p1hu8_mc0`: the chart without twist at a glued point, read in the maps;
* `p1hu8_inj`: the glued map of the twisted chart has an injective derivative at the two slice
  points `Θ_T⁻¹(e₀)`, `Θ_T⁻¹(e₁)`;
* **`p1hu8_mc`**: the twisted chart at a glued point, read in the maps;
* **`p1hu8_chartAt`**: at every point with `a ≠ 0` the twisted chart has a local chart into the
  model at a smooth centre, under the conditions `P1hgOK` and the bound `P1huRad` of the radius.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **A space of dimension at most `8` as a retract of `ℝ⁸`.** -/
lemma p1hu8_enc (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V ≤ 8) :
    ∃ (enc : V →L[ℝ] (Fin 8 → ℝ)) (dec : (Fin 8 → ℝ) →L[ℝ] V), ∀ v, dec (enc v) = v := by
  let b := (Module.finBasis ℝ V).equivFun
  let ι : Fin (Module.finrank ℝ V) → Fin 8 := Fin.castLE hV
  have hι : Injective ι := Fin.castLE_injective hV
  let e₁ : V →ₗ[ℝ] (Fin 8 → ℝ) := (Function.ExtendByZero.linearMap ℝ ι).comp b.toLinearMap
  let d₁ : (Fin 8 → ℝ) →ₗ[ℝ] V := b.symm.toLinearMap.comp (LinearMap.funLeft ℝ ℝ ι)
  refine ⟨LinearMap.toContinuousLinearMap e₁, LinearMap.toContinuousLinearMap d₁, fun v => ?_⟩
  change b.symm (fun j => Function.extend ι (b v) 0 (ι j)) = v
  have : (fun j => Function.extend ι (b v) 0 (ι j)) = b v :=
    funext fun j => hι.extend_apply _ _ _
  rw [this, LinearEquiv.symm_apply_apply]

lemma p1hu8_finrank : Module.finrank ℝ (ℂ × ℂ) ≤ 8 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]; norm_num

section Chart

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hE : P1TripObjE0 C}
  {hEc : P1TripEc C} {h1 : ∀ j, (ntA2 C).s0 j = 1} {D : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D) (hr : P1huRad C D.r)

local notation "β₀" => isCutoff_stdCutoff

/-! ## 1. The chart without twist -/

section Zero

variable (q₀ : p1hgO C β₀ D) (ha : q₀.1.1.2 p1nbJ ≠ 0)
  {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (hDu : DiscsInChartsAt u As) (hat : P1g26Atlas u As) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

include hE hEc h1 h hr hAs hat ha in
/-- **The chart without twist at a glued point, read in the maps.** -/
theorem p1hu8_mc0 (hh₀ : ∀ y, p1g36Tx C hle D.l D.κ₀ p1Std q₀.1 y ∈ ncM_hemi (u y)) :
    ∃ v₀, P1huMC (p1hgO C β₀ D) (p1g36Tx C hle D.l D.κ₀ p1Std)
      (p1g14C hu As hDu δs h0s hmonos) q₀.1 v₀ := by
  set CC := p1g14C hu As hDu δs h0s hmonos with hCC
  set D₁ := p1hu5D C hle hE hEc h1 h hr with hD₁
  set q₁ : (p1g2Psi D₁ (.T 0)).O := p1hu5Q C hle hE hEc h1 h hr q₀ with hq₁
  obtain ⟨B, F, U, hBo, hBΛ, hFs, hUo, hx₀U, hUB, hU⟩ :=
    p1g37_fwd_raw C hle h1 D.l D.κ₀ p1Std (D₁.hΛo 0) (D₁.hΛT 0)
      (isOpen_p1g38U₀ D₁ 0) hu hDu δs h0s hmonos (p1g38_mem_trcDom D₁ 0 q₁)
      (p1g38_mem_t4kΛ D₁ 0 q₁ ha) hh₀
  obtain ⟨-, hc₀, hr₀⟩ := hU _ hx₀U
  obtain ⟨O, G, hOo, hv₀, hGs, hGO, hG⟩ :=
    p1g45_inv D₁ hAs δs h0s hmonos hu hDu hat 0 q₁ ha hr.rad0 hr.rad1 hh₀ hc₀ hr₀
  refine ⟨F q₀.1, ⟨U, F, hUo, hx₀U, hFs.of_subset (p1nsi_isScDomain hUo) hUB, rfl, fun z hz => ?_⟩,
    O, G, hOo, hv₀, hGs, ?_, fun v hv => ⟨hGO v hv, funext (hG v hv).2⟩⟩
  · obtain ⟨hh, hc, hrr⟩ := hU z hz
    exact p1hk8E_eq (C := CC) (F z) hh hc hrr
  · -- the value at the base point
    have hE₀ : p1hk8E CC (F q₀.1) = p1g38Tx D₁ 0 q₁ := p1hk8E_eq (C := CC) (F q₀.1) hh₀ hc₀ hr₀
    set q₂ : (p1g2Psi D₁ (.T 0)).O := ULift.up ⟨G (F q₀.1), hGO _ hv₀⟩ with hq₂
    have hE₂ : p1hk8E CC (F q₀.1) = p1g38Tx D₁ 0 q₂ := (funext (hG _ hv₀).2).symm
    let z : p1ggcO CC.W (‖F q₀.1‖ + 1) :=
      ULift.up ⟨F q₀.1, mem_ball_zero_iff.2 (by linarith)⟩
    have hrep : ∀ q : (p1g2Psi D₁ (.T 0)).O, p1g2A D₁ 0 q ≠ 0 →
        p1hk8E CC (F q₀.1) = p1g38Tx D₁ 0 q →
        p1ggcRep CC (‖F q₀.1‖ + 1) ((p1g2Psi D₁ (.T 0)).obj q).1 z := fun q hq e =>
      p1g38_rep_T D₁ 0 q hq (fun y => by rw [← e]; exact p1hk8E_hemi _ y)
        (by rw [← e]; exact p1hk8E_cont (C := CC) (F q₀.1))
        (by rw [← e]; exact p1hk8E_rep (C := CC) (F q₀.1))
    obtain ⟨f⟩ := p1ggc_rep_iso _ _ _ _ (hrep q₂ (hG _ hv₀).1 hE₂) (hrep q₁ ha hE₀)
    have e : q₂ = q₁ := t4g_eq_of_iso f
    exact congrArg (fun q : (p1g2Psi D₁ (.T 0)).O => q.down.1) e

end Zero

/-! ## 2. The slice points -/

section Slice

variable (q₀ : p1hgO C β₀ D) (ha : q₀.1.1.2 p1nbJ ≠ 0)

lemma p1hu8_sl {k : Fin 3} (hk : k = 0 ∨ k = 1) : P1hgSl (pt k) := by
  rcases hk with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

include hE hEc h1 h hr ha in
/-- The values of the maps without twist at the slice points. -/
theorem p1hu8_val0 {k : Fin 3} (hk : k = 0 ∨ k = 1) :
    p1g36Tx C hle D.l D.κ₀ p1Std q₀.1
      (p1tsThi D.l (p1hu5P D q₀.1).1 (p1hu5P D q₀.1).2 (pt k)) = pt k :=
  (p1g40_Tx_Ys (p1hu5D C hle hE hEc h1 h hr) 0 (p1hu5Q C hle hE hEc h1 h hr q₀) ha hk).trans
    (p1Mob_std _)

include hle hE hEc h1 h hr ha in
/-- The parameters of a glued point. -/
theorem p1hu8_mem : p1hu5P D q₀.1 ∈ p1hu5L D.l D.s :=
  ⟨⟨p1g38_mem_t4kΛ (p1hu5D C hle hE hEc h1 h hr) 0 (p1hu5Q C hle hE hEc h1 h hr q₀) ha,
    p1g38_lam (p1hu5D C hle hE hEc h1 h hr) 0 (p1hu5Q C hle hE hEc h1 h hr q₀)⟩,
    (norm_le_pi_norm q₀.1.1.2 p1nbJ).trans_lt q₀.2.2⟩

include hE hEc h1 h hr ha in
/-- The values of the twisted maps at the slice points. -/
theorem p1hu8_val {k : Fin 3} (hk : k = 0 ∨ k = 1) :
    p1hu5Tx hle D q₀.1 (p1tsThi D.l (p1hu5P D q₀.1).1 (p1hu5P D q₀.1).2 (pt k)) =
      p1Mob (D.A.c (Sum.inl (pt k))) (pt k) := by
  rw [p1hu5Tx, p1hu8_val0 (hle := hle) (hE := hE) (hEc := hEc) (h1 := h1) h hr q₀ ha hk,
    p1hu5_B_Ys D.l (p1hu8_mem (hle := hle) (hE := hE) (hEc := hEc) (h1 := h1) h hr q₀ ha).1.1 hk]

lemma p1hu8_rho_lt {κ e ε : ℝ}
    (H : P1hgRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D κ e ε) : p1hfRho D.s₁ < 1 := by
  have h2 := mul_pos (mul_pos two_pos Real.pi_pos) (add_pos_of_nonneg_of_pos H.len one_pos)
  exact (Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero

include hE hEc h1 h hr ha in
/-- **The twisted glued map has an injective derivative at the slice points.** -/
theorem p1hu8_inj {k : Fin 3} (hk : k = 0 ∨ k = 1) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hu5Tx hle D q₀.1)
      (p1tsThi D.l (p1hu5P D q₀.1).1 (p1hu5P D q₀.1).2 (pt k))) := by
  obtain ⟨κ, e, ε, H⟩ := id h
  set D₁ := p1hu5D C hle hE hEc h1 h hr
  set q₁ : (p1g2Psi D₁ (.T 0)).O := p1hu5Q C hle hE hEc h1 h hr q₀
  set Θ := p1g40ThD D₁ 0 q₁ ha
  have hΘe : (Θ : S2 → S2) = p1tsTh D.l (p1hu5P D q₀.1).1 (p1hu5P D q₀.1).2 :=
    p1g40ThD_eq D₁ 0 q₁ ha
  set y₀ := p1tsThi D.l (p1hu5P D q₀.1).1 (p1hu5P D q₀.1).2 (pt k) with hy₀
  have hΘ : Θ y₀ = pt k := by rw [hΘe]; exact p1tsTh_p1tsThi _ _ _ _
  set x := p1nbIncl C hle q₀.1.2 with hx
  set U := p1hk1U (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    (fun y => D.A.c (Sum.inl y)) x with hU
  have hk2 : (pt k : S2) ≠ pt 2 := by
    rcases hk with rfl | rfl <;> exact fun h => absurd (pt_injective h) (by decide)
  have hs : ‖q₀.1.1.2 p1nbJ‖ < D.s := (p1hu8_mem (hle := hle) (hE := hE) (hEc := hEc) (h1 := h1) h hr q₀ ha).2
  have hev : p1hu5Tx hle D q₀.1 =ᶠ[𝓝 y₀] (U ∘ Θ) := by
    have hm : Θ y₀ ∈ {y : S2 | y = -pt 2 ∨ p1hfRho D.s₁ < ‖nodeU_chart y‖} := by
      rw [hΘ]; right; rw [p1hu5_chi_pt hk]; exact p1hu8_rho_lt H
    filter_upwards [Θ.continuous.continuousAt.preimage_mem_nhds
      ((p1hf_isOpen_far _).mem_nhds hm)] with y hy
    rw [p1hu5_Tx_eq (hE := hE) (hEc := hEc) (h1 := h1) h hr q₀ ha y]
    have hy' : P1hfFar (p1hfRho D.s₁) (p1tsTh D.l (q₀.1.1.2 p1nbJ) (D.κ₀ + q₀.1.1.1) y) := by
      have : Θ y = p1tsTh D.l (q₀.1.1.2 p1nbJ) (D.κ₀ + q₀.1.1.1) y := congrFun hΘe y
      rw [← this]
      exact Or.imp id le_of_lt hy
    rw [p1hu_gl_far H.flat isCutoff_stdCutoff (H.exp_le ha hs) _ hy']
    have : Θ y = p1tsTh D.l (q₀.1.1.2 p1nbJ) (D.κ₀ + q₀.1.1.1) y := congrFun hΘe y
    change _ = U (Θ y)
    rw [this]
    rfl
  have hΘd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y₀ := Θ.contMDiff.mdifferentiableAt (by simp)
  have hUd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U (Θ y₀) := by
    rw [hΘ]
    exact p1hk2_mdiff (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C) h1
      (p1hf_smooth_inl D.A) x hk2
  rw [hev.mfderiv_eq, mfderiv_comp y₀ hUd hΘd]
  have hUi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U (Θ y₀)) := by
    rw [hΘ]
    have p := p1hgParC hle hE q₀
    exact h.nondeg (p1nb_glueCharts C) h1 (p1hg_norm_lt (p1hgParC hle hE q₀))
      (p1hgParC hle hE q₀).zero (p1hu8_sl hk)
  exact hUi.comp (p1g26_mfderiv_diffeo_inj Θ y₀)

end Slice

/-! ## 3. The twisted chart -/

lemma p1hu8_P_smooth (D : P1hgDat) :
    IsScSmooth (E := parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) (F := ScBanach.const (ℂ × ℂ))
      univ (p1hu5P D) := by
  have hf : ContDiff ℝ ∞ fun p : ℂ × (Fin sphTree2.k → ℂ) => ((p.2 p1nbJ, D.κ₀ + p.1) : ℂ × ℂ) :=
    ((contDiff_apply ℝ ℂ p1nbJ).comp contDiff_snd).prodMk (contDiff_const.add contDiff_fst)
  exact p1cc_sm_comp hf isOpen_univ
    ((ScBanach.prodFstOp (ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) (ntEuSc C)).isScSmooth
      (isScDomain_univ _))

variable (q₀ : p1hgO C β₀ D) (ha : q₀.1.1.2 p1nbJ ≠ 0)

include hE hEc h1 h hr ha in
/-- **The twisted chart at a glued point, read in the maps.** -/
theorem p1hu8_mc (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) :
    ∃ (C' : P1ggCentre) (v₀ : C'.W 0), P1huMC (p1hgO C β₀ D) (p1hu5Tx hle D) C' q₀.1 v₀ := by
  obtain ⟨κ, e, ε, H⟩ := id h
  set p₀ : ℂ × ℂ := p1hu5P D q₀.1 with hp₀
  have hpL : p₀ ∈ p1hu5L D.l D.s := p1hu8_mem (hle := hle) (hE := hE) (hEc := hEc) (h1 := h1) h hr q₀ ha
  have hσ : ∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s → Real.exp (-Real.pi * glLength a) ≤ p1hfRho D.s₁ :=
    fun a h0 hs => H.exp_le h0 hs
  have hR := p1hu5_tw H.flat hσ D.l
  have hRi := p1hu5_twInv H.flat hσ D.l
  -- the centres
  have hTc : Continuous (p1g36Tx C hle D.l D.κ₀ p1Std q₀.1) :=
    p1g36_continuous_Tx C hle D.l D.κ₀ p1Std hpL.1.1 hpL.1.2
  have hTc' : Continuous (p1hu5Tx hle D q₀.1) := by
    have h2 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘ fun y : S2 =>
        (p1hu5B D.A D.l p₀ y, p1g36Tx C hle D.l D.κ₀ p1Std q₀.1 y)) :=
      contMDiff_p1Mob.continuous.comp ((p1hu5_B_smooth hR hpL).continuous.prodMk hTc)
    exact h2
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi hTc
  obtain ⟨u', hu', hh'⟩ := p1g6_exists_smooth_hemi hTc'
  obtain ⟨As, hAs, hDu, hDu', hat, hat'⟩ := p1hk7_exists_atlas hu.continuous hu'.continuous
  set C₁ := p1g14C hu As hDu δs h0s hmonos with hC₁
  set C₂ := p1g14C hu' As hDu' δs h0s hmonos with hC₂
  obtain ⟨v₀, M⟩ := p1hu8_mc0 (hE := hE) (hEc := hEc) (h1 := h1) h hr q₀ ha hu hAs hDu hat δs h0s
    hmonos hh
  obtain ⟨enc, dec, hed⟩ := p1hu8_enc (ℂ × ℂ) p1hu8_finrank
  have hE₀ : p1hk8E C₁ v₀ = p1g36Tx C hle D.l D.κ₀ p1Std q₀.1 := by
    obtain ⟨U, F, -, hz, -, hF, hU⟩ := M.fwd
    rw [← hF]; exact hU _ hz
  -- the parameters on the model without twist
  have hval := fun k hk => p1hu8_val0 (hle := hle) (hE := hE) (hEc := hEc) (h1 := h1) h hr q₀ ha (k := k) hk
  have hinj₀ : ∀ k : Fin 3, k = 0 ∨ k = 1 → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C₁ v₀)
      (p1tsThi D.l p₀.1 p₀.2 (pt k))) := fun k hk => by
    rw [hE₀]
    refine (p1g40_Tx_mfderiv_inj (p1hu5D C hle hE hEc h1 h hr) 0 (p1hu5Q C hle hE hEc h1 h hr q₀)
      ha hk ?_).2
    rcases hk with rfl | rfl
    · exact hr.rad0
    · exact hr.rad1
  obtain ⟨-, γ, -, -, -, -, -, hγ⟩ := p1hu6_param (p1hk8_at hu hDu δs h0s hmonos hat) hpL.1 (v₀ := v₀)
    (t₀ := pt 0) (t₁ := pt 1) ((congrFun hE₀ _).trans (hval 0 (Or.inl rfl)))
    ((congrFun hE₀ _).trans (hval 1 (Or.inr rfl))) (hinj₀ 0 (Or.inl rfl)) (hinj₀ 1 (Or.inr rfl))
  refine ⟨C₂, p1hu7_twist hu hu' hDu hDu' δs h0s hmonos M hed hR hRi (p1hu5_B_Bi D.A D.l)
    (p1hu5_Bi_B D.A D.l) (p1hu8_P_smooth D) hpL (fun z y => rfl) hh' fun v₀' hv₀' => ?_⟩
  -- the parameters on the model with twist
  have hinj' : ∀ k : Fin 3, k = 0 ∨ k = 1 → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C₂ v₀')
      (p1tsThi D.l p₀.1 p₀.2 (pt k))) := fun k hk => by
    rw [hv₀']; exact p1hu8_inj (hle := hle) (hE := hE) (hEc := hEc) (h1 := h1) h hr q₀ ha hk
  obtain ⟨O, α, hOo, hvO, hα₀, hαs, hαv, -⟩ := p1hu6_param (p1hk8_at hu' hDu' δs h0s hmonos hat')
    hpL.1 (v₀ := v₀') (t₀ := p1Mob (D.A.c (Sum.inl (pt 0))) (pt 0))
    (t₁ := p1Mob (D.A.c (Sum.inl (pt 1))) (pt 1))
    ((congrFun hv₀' _).trans (p1hu8_val (hle := hle) (hE := hE) (hEc := hEc) (h1 := h1) h hr
      q₀ ha (Or.inl rfl)))
    ((congrFun hv₀' _).trans (p1hu8_val (hle := hle) (hE := hE) (hEc := hEc) (h1 := h1) h hr
      q₀ ha (Or.inr rfl)))
    (hinj' 0 (Or.inl rfl)) (hinj' 1 (Or.inr rfl))
  refine ⟨O, α, hOo, hvO, hα₀, hαs, ?_⟩
  have hαc : ContinuousAt α v₀' := (hαs 0).continuousOn_base.continuousAt (hOo.mem_nhds hvO)
  have c1 : ContinuousAt (fun q : C₂.W 0 × (C₁.W 0 × (ℂ × ℂ)) => q.1) (v₀', (v₀, p₀)) :=
    continuousAt_fst
  have c2 : ContinuousAt (fun q : C₂.W 0 × (C₁.W 0 × (ℂ × ℂ)) => q.2) (v₀', (v₀, p₀)) :=
    continuousAt_snd
  have c3 : ContinuousAt (fun q : C₂.W 0 × (C₁.W 0 × (ℂ × ℂ)) => ((q.2.1, α q.1) :
      C₁.W 0 × (ℂ × ℂ))) (v₀', (v₀, p₀)) :=
    (continuous_fst.continuousAt.comp c2).prodMk (ContinuousAt.comp (g := α)
      (f := fun q : C₂.W 0 × (C₁.W 0 × (ℂ × ℂ)) => q.1) hαc c1)
  have hγ2 : ∀ᶠ p : C₁.W 0 × (ℂ × ℂ) in 𝓝 (v₀, (α v₀' : ℂ × ℂ)),
      p1hk8E C₁ p.1 (p1tsThi D.l p.2.1 p.2.2 (pt 0)) = pt 0 →
        p1hk8E C₁ p.1 (p1tsThi D.l p.2.1 p.2.2 (pt 1)) = pt 1 → γ p.1 = p.2 := by
    rw [hα₀]; exact hγ
  filter_upwards [c1.eventually (hOo.mem_nhds hvO), c2.eventually hγ,
    Filter.Tendsto.eventually c3 hγ2,
    (continuous_snd.continuousAt.comp c2).eventually ((isOpen_p1tvΛ D.l).mem_nhds hpL.1)]
    with q q1 q2 q3 q4 z hz hℓ hTz hw
  have hzL : p1hu5P D z ∈ p1tvΛ D.l := by rw [hℓ]; exact q4
  have hza : z.1.2 p1nbJ ≠ 0 := hzL.1.1
  have k1 : ∀ k : Fin 3, k = 0 ∨ k = 1 →
      p1hk8E C₁ q.2.1 (p1tsThi D.l q.2.2.1 q.2.2.2 (pt k)) = pt k := fun k hk => by
    rw [← hTz, ← hℓ]
    exact p1hu8_val0 (hle := hle) (hE := hE) (hEc := hEc) (h1 := h1) h hr ⟨z, hz⟩ hza hk
  obtain ⟨m1, m2, m3⟩ := hαv q.1 q1
  have k2 : ∀ k : Fin 3, k = 0 ∨ k = 1 →
      p1hk8E C₁ q.2.1 (p1tsThi D.l (α q.1).1 (α q.1).2 (pt k)) = pt k := fun k hk => by
    have m : p1hk8E C₂ q.1 (p1tsThi D.l (α q.1).1 (α q.1).2 (pt k)) =
        p1Mob (D.A.c (Sum.inl (pt k))) (pt k) := by
      rcases hk with rfl | rfl
      · exact m2
      · exact m3
    rw [hw, m, ← p1hu5_B_Ys (T := D.A) D.l m1.1 hk, p1hu5_Bi_B]
  exact (q3 (k2 0 (Or.inl rfl)) (k2 1 (Or.inr rfl))).symm.trans
    (q2 (k1 0 (Or.inl rfl)) (k1 1 (Or.inr rfl)))

/-! ## 4. The local chart into the model -/

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

variable (hle hE h1) in
/-- **The twisted chart as a uniformizer on a larger full subcategory.** -/
abbrev p1huLiftU (hT : p1hgOb C hle hE β₀ h ⊆ ⋃ i, Ob i) : (t4gCat Ob haut).Uniformizer :=
  t4gLiftU hT (p1hgUnif C hle hE h1 β₀ h)

include hEc hr in
/-- **The twisted chart at a triple point has a local chart into the model at a smooth centre at
every glued point.** -/
theorem p1hu8_chartAt (hT : p1hgOb C hle hE β₀ h ⊆ ⋃ i, Ob i)
    (q : (p1huLiftU hle hE h1 h (haut := haut) hT).O) (hq : q.down.1.1.2 p1nbJ ≠ 0) :
    ∃ C', P1gcChartAt C' (p1huLiftU hle hE h1 h (haut := haut) hT) q := by
  obtain ⟨C', v₀, M⟩ := p1hu8_mc (hE := hE) (hEc := hEc) (h1 := h1) h hr q.down hq C.δ C.h0 C.hmono
  have hA : IsOpen {z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0 | z.1.2 p1nbJ ≠ 0} :=
    isOpen_ne_fun ((continuous_apply p1nbJ).comp (continuous_snd.comp continuous_fst))
      continuous_const
  obtain ⟨R, hR, W, τ, Z, g, h1W, h1Z, hτ, hτr, hg, hgr⟩ := p1hu7_loc (d := C.δ 0)
    (p1hg_isScRetract C β₀ D) (p1hgO0 C β₀ D) (q₀ := q) M hA hq
    (ob := fun q => p1hgObj h (p1hgParC hle hE q.down)) fun q hq R z hz =>
      p1hu5_rep (hEc := hEc) (h1 := h1) h hr q.down hq
        (fun y => by rw [← hz]; exact p1hk8E_hemi _ y)
        (by rw [← hz]; exact p1hk8E_cont z.down.1) (by rw [← hz]; exact p1hk8E_rep z.down.1)
  have : Subsingleton (p1huLiftU hle hE h1 h (haut := haut) hT).G :=
    inferInstanceAs (Subsingleton PUnit)
  exact ⟨C', R, hR, p1g30_locChart_of_inv (p1ggc_rep_uniq R) (p1ggc_rep_iso R) h1W hτ hτr h1Z hg
    hgr⟩

end Chart

end GWMemoir
