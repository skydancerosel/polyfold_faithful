import GWMemoir.GwIsoQGermRead

/-!
# Sc-smoothness of the mixed readings at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28), Theorem 3.13 (pp. 69–70).

* `gwIsoQG_prod_isScSmoothOn`, `gwIsoQG_retract_isScSmoothOn_C`: smooth maps on `ℂ × S²`
  and `ℂ`-valued maps on a retract are sc-smooth.
* `gwIsoQG_Fr_contMDiffOn`: the reading `(a, z) ↦ κ_{Q(a)}(c(z))` is smooth on `W × core`.
* `gwIsoQG_sh_isScSmooth`: each shear `sh_m` of the torus is sc-smooth.
* **`gwIsoQG_csFO_of`**, **`gwIsoQG_csOF_of`**: core-smoothness of a germ from a reading
  `g κ_{Q(a)}`, resp. from a reading `sh_m ∘ g` with `m` locally constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Smooth maps on `ℂ × S²` -/

section ProdMan

/-- `ℂ` as an M-polyfold (constant sc-structure). -/
abbrev gwIsoQG_CPoly : MPolyfold ℂ := manifoldMPolyfold 𝓘(ℝ, ℂ) ℂ (Homeomorph.refl ℂ)

instance gwIsoQG_paraCS : ParacompactSpace (ℂ × S2) :=
  MPolyfold.paracompactSpace_prod gwIsoQG_CPoly gwIsoTC_S2Poly

/-- **A smooth map `ℂ × S² ⊇ U → T` is sc-smooth** for the constant sc-structures. -/
theorem gwIsoQG_prod_isScSmoothOn {f : ℂ × S2 → GwIsoPaT} {U : Set (ℂ × S2)} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ f U) :
    (gwIsoQG_CPoly.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoPa_TPoly f U := by
  refine MPolyfold.IsScSmoothOn.of_exists_charts hU hf.continuousOn fun x hx => ?_
  set e₁ := chartAt ℂ x.1
  set e₂ := chartAt E2 x.2
  set e' := chartAt E2 (f x)
  set φ := (manifoldChart 𝓘(ℝ, ℂ) (Homeomorph.refl ℂ) e₁).prod
    (manifoldChart 𝓘(ℝ, E2) (Homeomorph.refl S2) e₂)
  set ψ := manifoldChart 𝓘(ℝ, E2) (Homeomorph.refl GwIsoPaT) e'
  set V : Set (ℂ × S2) := (U ∩ e₁.source ×ˢ e₂.source) ∩ f ⁻¹' e'.source
  have hVo : IsOpen V :=
    (hf.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hU.inter (e₁.open_source.prod e₂.open_source)) e'.open_source
  have hVφ : V ⊆ φ.source := fun y hy => hy.1.2
  refine ⟨φ, ψ, V, (isChart_manifoldChart_chartAt _ x.1).prod
    (isChart_manifoldChart_chartAt _ x.2), isChart_manifoldChart_chartAt _ (f x), hVo,
    ⟨⟨hx, mem_chart_source ℂ x.1, mem_chart_source E2 x.2⟩, mem_chart_source E2 (f x)⟩,
    fun y hy => ⟨hy.1.1, hy.1.2⟩, fun y hy => hy.2, ?_⟩
  obtain ⟨W, hW, hWeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hS : IsOpen (φ '' V) := by
    rw [hWeq]
    exact ((e₁.isOpen_extend_target (I := 𝓘(ℝ, ℂ))).prod
      (e₂.isOpen_extend_target (I := 𝓘(ℝ, E2)))).inter hW
  have hc := (contMDiffOn_iff.1 hf).2 x (f x)
  rw [extChartAt_prod] at hc
  have hU' : IsRelOpenInQuadrant φ.model.E φ.model.C (φ '' V) := by
    refine ⟨?_, φ '' V, hS, ?_⟩
    · change IsPartialQuadrant ((ScBanach.const ℂ).prod (ScBanach.const E2)) (univ ×ˢ univ)
      rw [univ_prod_univ]
      exact isPartialQuadrant_univ _
    · refine (inter_eq_left.2 fun y _ => ?_).symm
      change y ∈ univ ×ˢ univ
      exact ⟨trivial, trivial⟩
  refine (isScSmoothRetractMap_iff_exists hU'.isScRetract).2
    ⟨?_, ScRetraction.id hU', image_id _, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    change ψ (f (φ.symm (φ y))) ∈ ψ.model.O
    rw [φ.symm_apply_apply (hVφ hy)]
    exact ψ.mapsTo_model _ hy.2
  · refine IsScSmooth.of_contDiffOn_finiteDimensional (V := E2) hU'.isScDomain ?_
    refine (hc.mono ?_).congr ?_
    · rintro _ ⟨y, hy, rfl⟩
      have h1 : y.1 ∈ (extChartAt 𝓘(ℝ, ℂ) x.1).source := by
        rw [extChartAt_source]; exact hy.1.2.1
      have h2 : y.2 ∈ (extChartAt 𝓘(ℝ, E2) x.2).source := by
        rw [extChartAt_source]; exact hy.1.2.2
      refine ⟨⟨(extChartAt _ x.1).map_source h1, (extChartAt _ x.2).map_source h2⟩, ?_⟩
      change ((extChartAt 𝓘(ℝ, ℂ) x.1).symm (extChartAt 𝓘(ℝ, ℂ) x.1 y.1),
        (extChartAt 𝓘(ℝ, E2) x.2).symm (extChartAt 𝓘(ℝ, E2) x.2 y.2)) ∈ U ∩ f ⁻¹' _
      rw [(extChartAt _ x.1).left_inv h1, (extChartAt _ x.2).left_inv h2, extChartAt_source]
      exact ⟨hy.1.1, hy.2⟩
    · rintro _ ⟨y, -, rfl⟩
      rfl

end ProdMan

/-! ## 2. Maps from a retract to `ℂ` -/

section RetractC

variable {W : ScBanach} {C O : Set (W 0)}

/-- **A map from a retract M-polyfold to `ℂ`** is sc-smooth when it is the restriction of an
sc-smooth map `g` of the ambient space. -/
theorem gwIsoQG_retract_isScSmoothOn_C (hO : IsScRetract W C O) (o₀ : O)
    {U : Set (ULift.{1} O)} (hU : IsOpen U) {g : W 0 → ℂ} {D : Set (W 0)} (hD : IsScDomain W D)
    (hg : IsScSmooth (F := ScBanach.const ℂ) D g) (hUD : ∀ x ∈ U, x.down.1 ∈ D) :
    (saUPolyR hO o₀).IsScSmoothOn gwIsoQG_CPoly (fun x => g x.down.1) U := by
  have hc : ContinuousOn (fun x : ULift.{1} O => g x.down.1) U :=
    (hg 0).continuousOn_base.comp (continuous_subtype_val.comp continuous_uliftDown).continuousOn
      hUD
  refine MPolyfold.IsScSmoothOn.of_exists_charts hU hc fun x hx => ?_
  set ψ := manifoldChart 𝓘(ℝ, ℂ) (Homeomorph.refl ℂ) (chartAt ℂ (g x.down.1))
  have hψ : ∀ z : ℂ, z ∈ ψ.source := fun z => by
    change z ∈ (chartAt ℂ (g x.down.1)).source
    rw [chartAt_self_eq]
    exact mem_univ _
  refine ⟨saURetractChart hO o₀, ψ, U, (saUPolyR hO o₀).isChart_of_mem (mem_singleton _),
    isChart_manifoldChart_chartAt _ _, hU, hx, fun y hy => ⟨hy, mem_univ _⟩,
    fun _ _ => hψ _, ?_⟩
  refine ⟨fun y _ => ψ.mapsTo_model _ (hψ _), fun R hR => ?_⟩
  have hRU : ∀ y ∈ R.U, ∃ x ∈ U, x.down.1 = R y := fun y hy => by
    have : R y ∈ R.retract := R.apply_mem_retract hy
    rw [hR] at this
    obtain ⟨x, hx, e⟩ := this
    exact ⟨x, hx, e⟩
  have hmaps : MapsTo R R.U D := fun y hy => by
    obtain ⟨x, hx, e⟩ := hRU y hy
    rw [← e]; exact hUD x hx
  refine (hg.comp R.isScDomain hD R.isScSmooth hmaps).congr R.isScDomain fun y hy => ?_
  obtain ⟨x', -, e⟩ := hRU y hy
  have hsymm : (saURetractChart hO o₀).symm (R y) = x' := by
    classical
    change (if h : R y ∈ O then ULift.up.{1} (⟨R y, h⟩ : O) else ULift.up o₀) = x'
    rw [dif_pos (e ▸ x'.down.2)]
    exact ULift.ext _ _ (Subtype.ext e.symm)
  change g (R y) = (chartAt ℂ (g x.down.1)).extend 𝓘(ℝ, ℂ)
    (g ((saURetractChart hO o₀).symm (R y)).down.1)
  rw [hsymm, e, chartAt_self_eq]
  rfl

end RetractC

/-! ## 3. The core reading `(a, z) ↦ κ_{Q(a)}(c(z))` is smooth -/

section FrSmooth

/-- `π_Q(ζ)` in the charts of `T = T_{(1, 0)}`. -/
lemma gwIsoQG_pi_P1 (Q : GwIsoTP) (ζ : ℂ) :
    (gwIsoT_pi Q ζ : GwIsoPaT) =
      gwIsoT_pi gwIsoPa_P1 ⟨ζ.re / Q.L, ζ.im - Q.ϑ * (ζ.re / Q.L)⟩ := by
  rw [← gwIsoT_kap_coe gwIsoPa_P1]
  have h := gwIsoT_kap_coe Q ζ.re ζ.im
  rw [Complex.eta] at h
  rw [← h]
  change ((((ζ.re / Q.L : ℝ)) : UnitAddCircle), ((ζ.im : ℝ) : UnitAddCircle) -
      ((Q.ϑ * (ζ.re / Q.L) : ℝ) : UnitAddCircle)) =
    ((((ζ.re / Q.L) / 1 : ℝ) : UnitAddCircle),
      ((ζ.im - Q.ϑ * (ζ.re / Q.L) : ℝ) : UnitAddCircle) -
        (((0 : ℝ) * ((ζ.re / Q.L) / 1) : ℝ) : UnitAddCircle))
  rw [div_one, zero_mul, AddCircle.coe_sub, AddCircle.coe_zero, sub_zero]

/-- The reading `(a, c) ↦ Λ_{Q(a)}(br(c))` in the coordinates of `T`, with the branch `br` of
`-log/2π` through `ζ₀` at `c₀`. -/
def gwIsoQG_G (a₀ ζ₀ c₀ : ℂ) (p : ℂ × ℂ) : ℂ :=
  ⟨(gwIsoT_br ζ₀ c₀ p.2).re / ((gwIsoT_P a₀).L + (gwIsoPa_shape a₀ p.1).re),
    (gwIsoT_br ζ₀ c₀ p.2).im - ((gwIsoT_P a₀).ϑ + (gwIsoPa_shape a₀ p.1).im) *
      ((gwIsoT_br ζ₀ c₀ p.2).re / ((gwIsoT_P a₀).L + (gwIsoPa_shape a₀ p.1).re))⟩

lemma gwIsoQG_br_exp {c₀ c : ℂ} (hc₀ : c₀ ≠ 0) (hc : c ≠ 0) :
    Complex.exp (-2 * Real.pi * gwIsoT_br (-Complex.log c₀ / (2 * Real.pi)) c₀ c) = c := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [gwIsoT_br, show -2 * (Real.pi : ℂ) * (-Complex.log c₀ / (2 * Real.pi) -
    Complex.log (c / c₀) / (2 * Real.pi)) = Complex.log c₀ + Complex.log (c / c₀) by
      field_simp; ring, Complex.exp_add, Complex.exp_log hc₀,
    Complex.exp_log (div_ne_zero hc hc₀)]
  field_simp

variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

include ha0 ha in
lemma gwIsoQG_L_pos {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) :
    1 < (gwIsoT_P a₀).L + (gwIsoPa_shape a₀ a).re := by
  have h4 := four_lt_glLength ha0 ha
  have hre := (abs_le.1 (Complex.abs_re_le_norm (gwIsoPa_shape a₀ a))).1
  rw [gwIsoT_P_L ha0 ha]
  linarith [hW.2.2]

include ha0 ha in
/-- **The core reading in the coordinates of `T`.** -/
lemma gwIsoQG_Fr_eq {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {z : S2}
    (hz : nodeU_chart z ≠ 0) :
    gwIsoQG_Fr a₀ a z =
      gwIsoT_pi gwIsoPa_P1 (gwIsoQG_G a₀ (-Complex.log c₀ / (2 * Real.pi)) c₀ (a, nodeU_chart z))
    := by
  have hL : (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)).L =
      (gwIsoT_P a₀).L + (gwIsoPa_shape a₀ a).re :=
    max_eq_left (gwIsoQG_L_pos ha0 ha hW).le
  have e1 : gwIsoQG_Fr a₀ a z = gwIsoT_Pm (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)) (nodeU_chart z) :=
    rfl
  rw [e1, gwIsoT_Pm_eq_pi _ hz (gwIsoQG_br_exp hc₀ hz), gwIsoQG_pi_P1, hL]
  rfl

include ha0 ha in
lemma gwIsoQG_G_contDiffAt {ζ₀ c₀ : ℂ} {p : ℂ × ℂ} (hW : p.1 ∈ gwIsoPa_W a₀)
    (hp : p.2 / c₀ ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (gwIsoQG_G a₀ ζ₀ c₀) p := by
  have hbr : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => gwIsoT_br ζ₀ c₀ q.2) p := by
    have h1 : ContDiffAt ℝ ∞ (fun c : ℂ => Complex.log (c / c₀)) p.2 :=
      ((Complex.contDiffAt_log hp).restrict_scalars ℝ).comp p.2
        (contDiff_id.div_const c₀).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (gwIsoT_br ζ₀ c₀) p.2 :=
      contDiffAt_const.sub (h1.div_const _)
    exact h2.comp p contDiffAt_snd
  have hsh : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => gwIsoPa_shape a₀ q.1) p :=
    ((gwIsoPa_shape_contDiffOn a₀).contDiffAt
      ((gwIsoPa_isOpen_V a₀).mem_nhds hW.1)).comp p contDiffAt_fst
  have hre : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (gwIsoT_br ζ₀ c₀ q.2).re) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p hbr
  have him : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (gwIsoT_br ζ₀ c₀ q.2).im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p hbr
  have hL : ContDiffAt ℝ ∞
      (fun q : ℂ × ℂ => (gwIsoT_P a₀).L + (gwIsoPa_shape a₀ q.1).re) p :=
    contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.comp p hsh)
  have hϑ : ContDiffAt ℝ ∞
      (fun q : ℂ × ℂ => (gwIsoT_P a₀).ϑ + (gwIsoPa_shape a₀ q.1).im) p :=
    contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp p hsh)
  have hL0 : (gwIsoT_P a₀).L + (gwIsoPa_shape a₀ p.1).re ≠ 0 :=
    (zero_lt_one.trans (gwIsoQG_L_pos ha0 ha hW)).ne'
  have hu := hre.div hL hL0
  have hv := him.sub (hϑ.mul hu)
  have e : gwIsoQG_G a₀ ζ₀ c₀ = fun q =>
      (((gwIsoT_br ζ₀ c₀ q.2).re / ((gwIsoT_P a₀).L + (gwIsoPa_shape a₀ q.1).re) : ℝ) : ℂ) +
        (((gwIsoT_br ζ₀ c₀ q.2).im - ((gwIsoT_P a₀).ϑ + (gwIsoPa_shape a₀ q.1).im) *
          ((gwIsoT_br ζ₀ c₀ q.2).re / ((gwIsoT_P a₀).L + (gwIsoPa_shape a₀ q.1).re)) : ℝ) :
            ℂ) * Complex.I := by
    funext q
    exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p hu).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hv).mul contDiffAt_const)

/-- The open set `W × core` of `ℂ × S²`. -/
def gwIsoQG_WC (a₀ : ℂ) : Set (ℂ × S2) := gwIsoPa_W a₀ ×ˢ gwIsoTC_core

lemma gwIsoQG_isOpen_WC (a₀ : ℂ) : IsOpen (gwIsoQG_WC a₀) :=
  (gwIsoPa_isOpen_W a₀).prod gwIsoTC_isOpen_core

include ha0 ha in
/-- **`(a, z) ↦ κ_{Q(a)}(c(z))` is smooth on `W × core`.** -/
theorem gwIsoQG_Fr_contMDiffOn :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun p : ℂ × S2 => gwIsoQG_Fr a₀ p.1 p.2)
      (gwIsoQG_WC a₀) := by
  rintro ⟨a, z₀⟩ ⟨hW, hz⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hcore : ¬ nodeSa_disc z₀ ∧ ¬ nodeSa_disc (gwIso_R z₀) := hz
  have hc₀ : nodeU_chart z₀ ≠ 0 := gwIsoT_chi_ne_zero ⟨z₀, hcore⟩
  have hn := ((gwIsoT_core_iff z₀).1 hcore).1
  have hsrc : z₀ ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff z₀).2 hn
  have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ nodeU_chart z₀ :=
    contMDiffAt_holChart (s := -1) (hs := by norm_num) hsrc
  set c₀ := nodeU_chart z₀
  set ζ₀ : ℂ := -Complex.log c₀ / (2 * Real.pi)
  have hpair : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : ℂ × S2 => (p.1, nodeU_chart p.2)) (a, z₀) :=
    contMDiffAt_fst.prodMk_space (hχ.comp (a, z₀) contMDiffAt_snd)
  have hslit : c₀ / c₀ ∈ Complex.slitPlane := by
    rw [div_self hc₀]; exact Complex.one_mem_slitPlane
  have hG := ContDiffAt.comp_contMDiffAt (f := fun p : ℂ × S2 => (p.1, nodeU_chart p.2))
    (x := (a, z₀)) (gwIsoQG_G_contDiffAt ha0 ha (ζ₀ := ζ₀) (c₀ := c₀) (p := (a, c₀)) hW
    hslit) hpair
  have hF := (gwIsoT_contMDiffAt_pi (P := gwIsoPa_P1) _).comp (a, z₀) hG
  refine hF.congr_of_eventuallyEq ?_
  have hχc : ContinuousAt (fun p : ℂ × S2 => nodeU_chart p.2) (a, z₀) :=
    hχ.continuousAt.comp continuous_snd.continuousAt
  filter_upwards [(gwIsoQG_isOpen_WC a₀).mem_nhds (show (a, z₀) ∈ gwIsoQG_WC a₀ from ⟨hW, hz⟩),
    hχc.preimage_mem_nhds (isOpen_ne.mem_nhds hc₀)] with p hp hp0
  exact gwIsoQG_Fr_eq ha0 ha hp.1 hc₀ hp0

end FrSmooth

/-! ## 4. The shears `sh_m` of `T` are smooth -/

section Shear

/-- **A self-map of `T` that lifts to a smooth map of `ℂ` is smooth.** -/
lemma gwIsoQG_contMDiff_of_lift {f : GwIsoPaT → GwIsoPaT} {A : ℂ → ℂ}
    (hA : ContDiff ℝ ∞ A) (hf : ∀ ζ, f (gwIsoT_pi gwIsoPa_P1 ζ) = gwIsoT_pi gwIsoPa_P1 (A ζ)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f := by
  intro x
  have hch : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 x) x :=
    (contMDiffOn_chart (x := x)).contMDiffAt
      ((chartAt E2 x).open_source.mem_nhds (mem_chart_source E2 x))
  have hlin : ContDiff ℝ ∞ fun w : E2 => A (gwIsoT_E.symm w) :=
    hA.comp gwIsoT_E.symm.toContinuousLinearEquiv.contDiff
  have hg := (gwIsoT_contMDiffAt_pi (P := gwIsoPa_P1) _).comp x
    (ContDiffAt.comp_contMDiffAt (f := chartAt E2 x) (x := x) hlin.contDiffAt hch)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E2 x).open_source.mem_nhds (mem_chart_source E2 x)] with y hy
  have e : (chartAt E2 x).symm (chartAt E2 x y) = y := (chartAt E2 x).left_inv hy
  change f y = gwIsoT_pi gwIsoPa_P1 (A (gwIsoT_E.symm (chartAt E2 x y)))
  rw [← hf]
  congr 1
  exact e.symm

/-- The shear `sh_m` as a self-map of `T`. -/
def gwIsoQG_shT (m : ℤ) (t : GwIsoPaT) : GwIsoPaT := gwIsoPa_sh m t

/-- **The shear `sh_m(x, y) = (x, y - m x)` of `T` is smooth.** -/
lemma gwIsoQG_sh_contMDiff (m : ℤ) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (gwIsoQG_shT m) := by
  let Q : GwIsoTP := ⟨1, m, le_rfl⟩
  refine gwIsoQG_contMDiff_of_lift (A := fun ζ => ⟨ζ.re / Q.L, ζ.im - Q.ϑ * (ζ.re / Q.L)⟩) ?_
    fun ζ => ?_
  · have e : (fun ζ : ℂ => (⟨ζ.re / Q.L, ζ.im - Q.ϑ * (ζ.re / Q.L)⟩ : ℂ)) = fun ζ =>
        ((ζ.re / Q.L : ℝ) : ℂ) + ((ζ.im - Q.ϑ * (ζ.re / Q.L) : ℝ) : ℂ) * Complex.I := by
      funext ζ
      exact Complex.mk_eq_add_mul_I _ _
    rw [e]
    have hre : ContDiff ℝ ∞ fun ζ : ℂ => ζ.re := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ fun ζ : ℂ => ζ.im := Complex.imCLM.contDiff
    have hu : ContDiff ℝ ∞ fun ζ : ℂ => ζ.re / Q.L := hre.div_const _
    exact (Complex.ofRealCLM.contDiff.comp hu).add
      ((Complex.ofRealCLM.contDiff.comp (him.sub (contDiff_const.mul hu))).mul contDiff_const)
  · have h1 := gwIsoPa_sh_pi (P := gwIsoPa_P1) (Q := Q) rfl (m := m)
      (by change (m : ℝ) = 0 + m; ring) ζ
    exact h1.trans (gwIsoQG_pi_P1 Q ζ)

lemma gwIsoQG_sh_isScSmooth (m : ℤ) :
    gwIsoPa_TPoly.IsScSmoothMap gwIsoPa_TPoly (gwIsoQG_shT m) :=
  gwIsoPa_isScSmoothMap_of_contMDiff (gwIsoQG_sh_contMDiff m)

end Shear

/-! ## 5. Core-smoothness of germs with these readings -/

section CS

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "RT" => gwIsoPa_IsTorPt ha0 (ha)
local notation "RFO" => gwIsoPa_read gwIsoTC_IsCorePt RT
local notation "ROF" => gwIsoPa_read RT (gwIsoPb_IsTorPtB a₀)

/-- `q ↦ a` is sc-smooth on `O`. -/
lemma gwIsoQG_projF_isScSmooth :
    (ΨF).P.IsScSmoothOn gwIsoQG_CPoly (fun q => q.down.1.1) univ := by
  have hfst : IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := ScBanach.const ℂ) univ
      (fun p => p.1) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_fst.contDiffOn
  exact gwIsoQG_retract_isScSmoothOn_C (gwIsoLS_isScRetract_core S j hβ hF hD hδ0)
    (gwIsoLF_o0 S j hD hF hδ0 hβ) isOpen_univ (isScDomain_univ _) hfst fun _ _ => mem_univ _

include ha0 in
/-- **Core-smoothness for `(Ψ, Ψ')`** of a germ whose readings are `z ↦ g κ_{Q(a)}(c(z))`. -/
theorem gwIsoQG_csFO_of (Φ : (ΨF).O → (ΨF).Trans (ΨO)) {V : Set (ΨF).O} (hV : IsOpen V)
    (hVW : ∀ q ∈ V, q.down.1.1 ∈ gwIsoPa_W a₀) (g : Multiplicative (ZMod 2))
    (hr : ∀ q ∈ V, ∀ z ∈ gwIsoTC_core,
      RFO (Φ q).mor.1 z = gwIsoPa_sgn g (gwIsoQG_Fr a₀ q.down.1.1 z)) :
    gwIsoPc_csFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 Φ V := by
  let _ := MPolyfold.paracompactSpace_prod (ΨF).P gwIsoTC_S2Poly
  have hpair : ((ΨF).P.prod gwIsoTC_S2Poly).IsScSmoothOn (gwIsoQG_CPoly.prod gwIsoTC_S2Poly)
      (fun x => (x.1.down.1.1, x.2)) univ :=
    MPolyfold.IsScSmoothOn.prodMk
      (MPolyfold.IsScSmoothOn.comp (g := fun q : (ΨF).O => q.down.1.1) (f := Prod.fst)
        (gwIsoQG_projF_isScSmooth om S j hD hS hF hδ0 hδ hβ ha0 ha1)
        (MPolyfold.isScSmoothMap_fst (ΨF).P gwIsoTC_S2Poly) (mapsTo_univ _ _))
      (MPolyfold.isScSmoothMap_snd (ΨF).P gwIsoTC_S2Poly)
  have hT : (gwIsoQG_CPoly.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoPa_TPoly
      (fun p : ℂ × S2 => gwIsoPa_sgn g (gwIsoQG_Fr a₀ p.1 p.2)) (gwIsoQG_WC a₀) :=
    MPolyfold.IsScSmoothOn.comp (gwIsoPa_sgn_isScSmooth g)
      (gwIsoQG_prod_isScSmoothOn (gwIsoQG_isOpen_WC a₀)
        (gwIsoQG_Fr_contMDiffOn ha0 (gwIsoKP_a1_half hF ha1))) (mapsTo_univ _ _)
  have h := MPolyfold.IsScSmoothOn.comp hT
    (hpair.mono (hV.prod gwIsoTC_isOpen_core) (subset_univ _))
    (fun x hx => ⟨hVW _ hx.1, hx.2⟩)
  unfold gwIsoPc_csFO
  exact h.congr fun x hx => (hr x.1 hx.1 x.2 hx.2).symm

/-- **Core-smoothness for `(Ψ', Ψ)`** of a germ whose readings are locally `t ↦ sh_m(g t)` with
one integer `m` near each point. -/
theorem gwIsoQG_csOF_of (Θ : (ΨO).O → (ΨO).Trans (ΨF)) {V : Set (ΨO).O} (hV : IsOpen V)
    (g : Multiplicative (ZMod 2))
    (hr : ∀ p ∈ V, ∃ m : ℤ, ∀ᶠ p' in 𝓝 p, ∀ t : GwIsoPaT,
      ROF (Θ p').mor.1 t = gwIsoQG_shT m (gwIsoPa_sgn g t)) :
    gwIsoPc_csOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 Θ V := by
  let _ := MPolyfold.paracompactSpace_prod (ΨO).P gwIsoPa_TPoly
  unfold gwIsoPc_csOF
  refine gwIsoRed_isScSmoothOn_of_local (hV.prod isOpen_univ) fun x hx => ?_
  obtain ⟨m, hm⟩ := hr x.1 hx.1
  obtain ⟨N, hNsub, hNo, hxN⟩ := mem_nhds_iff.1 hm
  have hsm : ((ΨO).P.prod gwIsoPa_TPoly).IsScSmoothOn gwIsoPa_TPoly
      (gwIsoQG_shT m ∘ gwIsoPa_sgn g ∘ Prod.snd) (N ×ˢ univ) :=
    (MPolyfold.IsScSmoothMap.comp (gwIsoQG_sh_isScSmooth m)
      (MPolyfold.IsScSmoothMap.comp (gwIsoPa_sgn_isScSmooth g)
        (MPolyfold.isScSmoothMap_snd (ΨO).P gwIsoPa_TPoly))).mono
      (hNo.prod isOpen_univ) (subset_univ _)
  exact ⟨N ×ˢ univ, ⟨hxN, mem_univ _⟩, hsm.congr fun y hy => (hNsub hy.1 y.2).symm⟩

end CS

end GWMemoir
