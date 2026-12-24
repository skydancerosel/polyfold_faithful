import GWMemoir.G3D3
import GWMemoir.G3B2
import GWMemoir.G3C3
import GWMemoir.G2F13

/-!
# The derivative of a local branch at a constant map

2021 book, Definitions 2.6.6 and 15.1.7; memoir, §3.6 (p. 96).

Over `{Re τ > 0} × Y` let `s` be a local sc⁺-section whose value at `(τ, w)` is, for some index `i`
which may depend on `(τ, w)`,

  `r · kap_τ · conj(g_i(τ)) e₀`,  `r ≠ 0`.

At a point `(τ₀, e)`, `e` a constant map, with `s(τ₀, e) = 0`, the derivative of `D_τ w - s` is
`(δτ, δw) ↦ D_τ₀ δw - r · kap_τ₀ · conj(d δτ) e₀` with some `d ≠ 0`.

* `g3d_br_deriv`: near every zero `τ₀` of the 24 values these are smooth functions, up to the order,
  and those which vanish at `τ₀` have a complex derivative `≠ 0` there.
* `g3d_slope`: the derivative along a line; `g3d_cover`: one index serves all directions.
* `g3d_principal_smooth`: the principal part of a local sc⁺-section.
* **`g3d_der_conj`**: the derivative of `D_τ w - s`; **`g3d_onto`**: it is onto if `dim E = 2`.
* **`g3d_onto_iso`**: the statement carried over by a local isomorphism of strong bundles.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology ComplexConjugate
open Set Function Filter Module Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongBundle Polyfold.StrongRetr
  Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. The zeros of the 24 values -/

lemma g3d_den_deriv (A : SL2) (t : ℂ) : HasDerivAt (g1yb_den A) ((A.1 0 1 : ℂ) * Complex.I) t := by
  have h := ((hasDerivAt_id t).const_mul Complex.I).const_mul (A.1 0 1 : ℂ) |>.const_add
    (A.1 0 0 : ℂ)
  refine (h.congr_deriv (by rw [mul_one])).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  exact fun _ => rfl

/-- The derivative of `τ ↦ A τ` is `(p + q i τ)⁻²`. -/
lemma g3d_act_deriv (A : SL2) {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (g1yb_actC A) ((g1yb_den A t) ^ 2)⁻¹ t := by
  have hn := g1yb_den_ne' A ht
  have h := (((hasDerivAt_id t).const_mul (A.1 1 1 : ℂ)).sub_const
    ((A.1 1 0 : ℂ) * Complex.I)).div (g3d_den_deriv A t) hn
  refine h.congr_deriv ?_
  have hd : (A.1 0 0 : ℂ) * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by exact_mod_cast g1yb_det A
  rw [div_eq_iff (pow_ne_zero 2 hn), inv_mul_cancel₀ (pow_ne_zero 2 hn), id]
  rw [g1yb_den]
  linear_combination hd + (A.1 0 1 : ℂ) * A.1 1 0 * Complex.I_mul_I

/-- **The 24 values near a zero**: up to the order they are smooth functions, and the ones which
vanish at `τ₀` have a complex derivative there, which is not zero. -/
theorem g3d_br_deriv (N : G3Num) {τ₀ : G1ybSh} (h0 : ∃ l, N.br τ₀ l = 0) :
    ∃ (V : Set ℂ) (g : Fin 24 → ℂ → ℂ), IsOpen V ∧ τ₀.1 ∈ V ∧ (∀ l, ContinuousAt (g l) τ₀.1) ∧
      (∀ τ : G1ybSh, τ.1 ∈ V → ∃ π : Equiv.Perm (Fin 24), ∀ l, N.br τ (π l) = g l τ.1) ∧
        ∀ l, g l τ₀.1 = 0 → ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (g l) d τ₀.1 := by
  obtain ⟨A, hA⟩ := (N.br_zero τ₀).1 h0
  obtain ⟨V, g, hV, hτV, hg, hπ, hd⟩ := N.br_deriv
  have hτ : A⁻¹ • τ₀ = N.τs := by rw [← hA, inv_smul_smul]
  have ha : g1yb_actC A⁻¹ τ₀.1 = N.τs.1 := by rw [← g1yb_act_val, hτ]
  have hact := g3d_act_deriv A⁻¹ τ₀.2
  have hden := g3d_den_deriv A N.τs.1
  have hden' : HasDerivAt (fun t => g1yb_den A (g1yb_actC A⁻¹ t))
      ((A.1 0 1 : ℂ) * Complex.I * ((g1yb_den A⁻¹ τ₀.1) ^ 2)⁻¹) τ₀.1 :=
    HasDerivAt.comp τ₀.1 (h₂ := g1yb_den A) (h := g1yb_actC A⁻¹) (ha ▸ hden) hact
  have hO : IsOpen {t : ℂ | 0 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcO : ContinuousOn (g1yb_actC A⁻¹) {t : ℂ | 0 < t.re} := fun t ht =>
    (g3d_act_deriv A⁻¹ ht).continuousAt.continuousWithinAt
  have hcg : ∀ l, ContinuousAt (g l) N.τs.1 := fun l =>
    (hg l).continuousOn.continuousAt (hV.mem_nhds hτV)
  refine ⟨{t : ℂ | 0 < t.re} ∩ g1yb_actC A⁻¹ ⁻¹' V,
    fun l t => g1yb_den A (g1yb_actC A⁻¹ t) * g l (g1yb_actC A⁻¹ t),
    hcO.isOpen_inter_preimage hO hV, ⟨τ₀.2, by rw [mem_preimage, ha]; exact hτV⟩, fun l => ?_,
    fun τ hτ' => ?_, fun l hl => ?_⟩
  · exact hden'.continuousAt.mul
      (ContinuousAt.comp (g := g l) (f := g1yb_actC A⁻¹) (ha ▸ hcg l) hact.continuousAt)
  · have e : (A⁻¹ • τ).1 = g1yb_actC A⁻¹ τ.1 := g1yb_act_val _ _
    obtain ⟨π, h1⟩ := hπ (A⁻¹ • τ) (by rw [e]; exact hτ'.2)
    obtain ⟨π', h2⟩ := N.br_smul A (A⁻¹ • τ)
    refine ⟨π.trans π', fun l => ?_⟩
    have h3 := h2 (π l)
    rw [smul_inv_smul, h1, g1yb_c, _root_.inv_inv, e] at h3
    exact h3
  · dsimp only at hl
    rw [ha] at hl
    have hdn : g1yb_den A N.τs.1 ≠ 0 := g1yb_den_ne A N.τs
    have hgl : g l N.τs.1 = 0 := (mul_eq_zero.1 hl).resolve_left hdn
    obtain ⟨d, hd0, hd1⟩ := hd l hgl
    have h4 : HasDerivAt (fun t => g l (g1yb_actC A⁻¹ t))
        (d * ((g1yb_den A⁻¹ τ₀.1) ^ 2)⁻¹) τ₀.1 :=
      HasDerivAt.comp τ₀.1 (h₂ := g l) (h := g1yb_actC A⁻¹) (ha ▸ hd1) hact
    refine ⟨g1yb_den A N.τs.1 * (d * ((g1yb_den A⁻¹ τ₀.1) ^ 2)⁻¹), mul_ne_zero hdn
      (mul_ne_zero hd0 (inv_ne_zero (pow_ne_zero 2 (g1yb_den_ne A⁻¹ τ₀)))), ?_⟩
    refine (hden'.mul h4).congr_deriv ?_
    rw [ha, hgl, mul_zero, zero_add]

/-! ## 2. The derivative along a line -/

section Slope

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} (hJ : ∀ x, J (J x) = -x) {e₀ : E} (he₀ : e₀ ≠ 0) {T : Type}

include hJ he₀ in
/-- **The derivative along a line**: if `F_s(t) = r κ_s(t) conj(g_i(τ + s a)) e₀` with an index `i`
depending on `s`, and `F_0 = 0`, then `F'_0(t) = κ₀(t) · r conj(d_i a) e₀` for an index `i` with
`g_i(τ) = 0`. -/
theorem g3d_slope {n : ℕ} {κ : ℝ → T → ℝ} {κ₀ : T → ℝ}
    (hκ : ∀ t, Tendsto (fun s => κ s t) (𝓝[≠] 0) (𝓝 (κ₀ t))) {t₀ : T} (ht₀ : κ₀ t₀ ≠ 0)
    {g : Fin n → ℂ → ℂ} {τ : ℂ} (a : ℂ) (hg : ∀ i, ContinuousAt (g i) τ) {d : Fin n → ℂ}
    (hd : ∀ i, g i τ = 0 → HasDerivAt (g i) (d i) τ) {r : ℝ} (hr : r ≠ 0) {F : ℝ → T → E}
    {D : T → E} (hF0 : ∀ t, F 0 t = 0) (hF : ∀ t, HasDerivAt (fun s => F s t) (D t) 0)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∃ i, ∀ t,
      F s t = (r * κ s t) • g2d_mul J (conj (g i (τ + s • a))) e₀) :
    ∃ i, g i τ = 0 ∧ ∀ t, D t = κ₀ t • g3dMuC J e₀ r (d i) a := by
  let P : Fin n → ℝ → Prop := fun i s =>
    ∀ t, F s t = (r * κ s t) • g2d_mul J (conj (g i (τ + s • a))) e₀
  obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ s in 𝓝[≠] (0 : ℝ), P i s := by
    by_contra hcon
    simp only [not_exists, not_frequently] at hcon
    obtain ⟨s, ⟨i, hs⟩, hs'⟩ := (h.and (eventually_all.2 hcon)).exists
    exact hs' i hs
  let l : Filter ℝ := 𝓝[≠] (0 : ℝ) ⊓ 𝓟 {s | P i s}
  have hne : NeBot l := frequently_mem_iff_neBot.1 hi
  have hl : l ≤ 𝓝[≠] (0 : ℝ) := inf_le_left
  have hl0 : l ≤ 𝓝 (0 : ℝ) := hl.trans nhdsWithin_le_nhds
  have hP : ∀ᶠ s in l, P i s := mem_inf_of_right (mem_principal_self _)
  have hline : HasDerivAt (fun s : ℝ => τ + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add τ
  have hline0 : τ + (0 : ℝ) • a = τ := by rw [zero_smul, add_zero]
  have hM : ∀ z, g2d_mul J z e₀ = g3dM J e₀ z := fun z => (g3dM_apply e₀ z).symm
  have hgc : ContinuousAt (fun s : ℝ => g i (τ + s • a)) 0 :=
    ContinuousAt.comp (g := g i) (f := fun s : ℝ => τ + s • a) (hline0.symm ▸ hg i)
      hline.continuousAt
  have hgt : Tendsto (fun s : ℝ => g3dM J e₀ (conj (g i (τ + s • a)))) l
      (𝓝 (g3dM J e₀ (conj (g i τ)))) := by
    have h1 := ((g3dM J e₀).continuous.comp Complex.continuous_conj).continuousAt.tendsto.comp
      (hgc.tendsto.mono_left hl0)
    simp only [hline0] at h1
    exact h1
  have h0 : g i τ = 0 := by
    have h1 : Tendsto (fun s => F s t₀) l (𝓝 0) := by
      have := (hF t₀).continuousAt.tendsto.mono_left hl0
      rwa [hF0] at this
    have h2 : Tendsto (fun s => F s t₀) l (𝓝 ((r * κ₀ t₀) • g3dM J e₀ (conj (g i τ)))) :=
      ((((hκ t₀).mono_left hl).const_mul r).smul hgt).congr' (hP.mono fun s hs => by
        change _ = F s t₀
        rw [hs t₀, hM])
    have h3 := tendsto_nhds_unique h2 h1
    have h4 := (smul_eq_zero.1 h3).resolve_left (mul_ne_zero hr ht₀)
    rw [← hM] at h4
    exact (map_eq_zero (starRingEnd ℂ)).1 (g3d_mul_eq_zero (g3d_sq_of hJ) he₀ h4)
  refine ⟨i, h0, fun t => ?_⟩
  have h1 : Tendsto (fun s : ℝ => s⁻¹ • F s t) l (𝓝 (D t)) := by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 (hF t)).mono_left hl
    simpa only [zero_add, hF0, sub_zero] using this
  have h2 : HasDerivAt (fun s : ℝ => g i (τ + s • a)) (d i * a) 0 := by
    have h3 := HasDerivAt.scomp_of_eq (x := (0 : ℝ)) (h := fun s : ℝ => τ + s • a) (g₁ := g i)
      (𝕜 := ℝ) (𝕜' := ℂ) (hd i h0) hline hline0.symm
    rw [smul_eq_mul, mul_comm] at h3
    exact h3
  have h3 : Tendsto (fun s : ℝ => s⁻¹ • g i (τ + s • a)) l (𝓝 (d i * a)) := by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 h2).mono_left hl
    simpa only [zero_add, hline0, h0, sub_zero] using this
  have h4 : Tendsto (fun s : ℝ => (r * κ s t) •
      g3dM J e₀ (conj (s⁻¹ • g i (τ + s • a)))) l
      (𝓝 ((r * κ₀ t) • g3dM J e₀ (conj (d i * a)))) :=
    (((hκ t).mono_left hl).const_mul r).smul
      (((g3dM J e₀).continuous.comp Complex.continuous_conj).continuousAt.tendsto.comp h3)
  have h5 : Tendsto (fun s : ℝ => s⁻¹ • F s t) l
      (𝓝 ((r * κ₀ t) • g3dM J e₀ (conj (d i * a)))) :=
    h4.congr' (hP.mono fun s hs => by
      have e : conj (s⁻¹ • g i (τ + s • a)) = s⁻¹ • conj (g i (τ + s • a)) :=
        Complex.conjCLE.map_smul s⁻¹ (g i (τ + s • a))
      change _ = s⁻¹ • F s t
      rw [hs t, hM, e, map_smul, smul_comm])
  rw [tendsto_nhds_unique h1 h5, g3dMuC_apply, hM, smul_smul, mul_comm]

/-- **One index serves all directions**: a linear map which in every direction is one of finitely
many linear maps is one of them. -/
theorem g3d_cover {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {n : ℕ} {p : Fin n → Prop} {A : V →ₗ[ℝ] W} {B : Fin n → V →ₗ[ℝ] W}
    (h : ∀ v, ∃ i, p i ∧ A v = B i v) : ∃ i, p i ∧ A = B i := by
  classical
  let H : {i // p i} → Submodule ℝ V := fun i => LinearMap.ker (A - B i.1)
  have hu : ⋃ i, (H i : Set V) = univ := by
    refine eq_univ_of_forall fun v => ?_
    obtain ⟨i, hi, hv⟩ := h v
    exact mem_iUnion.2 ⟨⟨i, hi⟩, by
      change (A - B i) v = 0
      rw [LinearMap.sub_apply, hv, sub_self]⟩
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hu
  exact ⟨i.1, i.2, sub_eq_zero.1 (LinearMap.ker_eq_top.1 hi)⟩

end Slope

/-! ## 3. Local sc⁺-sections in a chart -/

section Bun

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-- **The principal part of a local sc⁺-section** is sc-smooth in the charts over its domain. -/
theorem g3d_principal_smooth {s : X → Y} {V : Set X} (hs : B.IsScPlusSectionOn s V)
    {c : StrongBundleChart PX P} (hc : B.IsChart c) (hsub : c.φ.source ⊆ V) :
    IsScSmooth c.U (c.principal s ∘ r c.R) := by
  obtain ⟨hsec, G, hG, hGsm⟩ := hs
  have h0 : PX.IsScSmoothOn B.toMPolyfold0 s V :=
    (MPolyfold.IsScSmoothOn.comp B.isScSmoothMap_oneVal hGsm (mapsTo_univ _ _)).congr
      fun y hy => hG y hy
  have h := h0.smooth c.φ (c.toMChart B.continuous) c.isChart hc.toMChart c.φ.source
    c.φ.isOpen_source (fun x hx => ⟨hsub hx, hx⟩)
    (fun x hx => c.mem_source_of_proj (by rw [hsec x (hsub hx)]; exact hx))
  rw [c.φ.image_source] at h
  have h' : IsScSmoothRetractMap c.φ.model.E c.φ.model.C c.φ.model.O (c.φ.model.E.prod c.F)
      (c.φ.model.C ×ˢ univ) c.K (fun z => (z, c.principal s z)) :=
    h.congr fun z hz => by
      have hzV : c.φ.symm z ∈ c.φ.source := c.φ.symm_mapsTo hz
      refine Prod.ext ?_ rfl
      change (c (s (c.φ.symm z))).1 = z
      rw [c.fst_apply (by rw [hsec _ (hsub hzV)]; exact hzV), hsec _ (hsub hzV),
        c.φ.apply_symm_apply hz]
  have h1 := h'.comp_isScSmooth (c.isRetraction.baseRetraction c.relOpen) c.base_retract
  exact (h1.snd c.relOpen.isScDomain).congr c.relOpen.isScDomain fun _ _ => rfl

theorem g3d_restr_open {c : StrongBundleChart PX P} {V : Set X} (hV : IsOpen V) (hU : IsOpen c.U) :
    IsOpen (c.restrictInter hV).U := by
  have hr : ContinuousOn (r c.R) c.U :=
    (c.isRetraction.baseRetraction c.relOpen).isSc1.isSc0.continuousOn_base
  exact hr.isOpen_inter_preimage hU (c.isOpen_restrictOpen (s := c.φ.source ∩ V)
    inter_subset_left (c.φ.isOpen_source.inter hV))

end Bun

/-! ## 4. The derivative of `D_τ w - s` -/

section Mdl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y Z : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} {S : Z 0 →ₗ[ℝ] (G1yaT → E)}

/-- The cut-off over a shape is smooth. -/
theorem g3d_kap_sm (N : G3Num) (τ : G1ybSh) : G2bSm (N.kap τ) := by
  obtain ⟨K, hK, h⟩ := g3b_kapF_smooth N
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => K (τ.1, p)) univ :=
    hK.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p _ => τ.2
  have e : (fun p => N.kap τ (g1ya_mk p)) = fun p : ℝ × ℝ => K (τ.1, p) := funext fun p => by
    rw [← h τ.1 τ.2, g3b_kapF_sh]
  change ContDiff ℝ ∞ fun p => N.kap τ (g1ya_mk p)
  rw [e]
  exact contDiffOn_univ.1 h1

lemma g3d_kapF_cont (N : G3Num) (τ : G1ybSh) (t : G1yaT) :
    ContinuousAt (fun σ => g3b_kapF N σ t) τ.1 := by
  obtain ⟨K, hK, h⟩ := g3b_kapF_smooth N
  obtain ⟨p, rfl⟩ := g3d_pt_quot.surjective t
  have hO : IsOpen {σ : ℂ | 0 < σ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hO' : IsOpen {z : ℂ × ℝ × ℝ | 0 < z.1.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have h1 : ContinuousAt (fun σ : ℂ => K (σ, p)) τ.1 :=
    ContinuousAt.comp (g := K) (f := fun σ : ℂ => (σ, p))
      (hK.continuousOn.continuousAt (hO'.mem_nhds τ.2)) (by fun_prop)
  exact h1.congr (Filter.eventually_of_mem (hO.mem_nhds τ.2) fun σ hσ => (h σ hσ p).symm)

variable (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) {J : E →L[ℝ] E} (hJ : ∀ x, J (J x) = -x)
  (u₀ : g2b_dom Y)

local notation "PB" => LocalBundle.basePolyfold (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "BB" => LocalBundle.bundle Z (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "SEC" => LocalBundle.sec (U := g2b_dom Y) (g2b_sec hY hZ J)

variable {x : g2b_dom Y} (he : (x : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth)

local notation "CC" => g2b_chart u₀ Z he

lemma g3d_chart_symm {v : (parDom ℂ Y) 0} (hv : v ∈ (CC).U) :
    ((CC).φ.symm v : (parDom ℂ Y) 0) = v + x := by
  have hve := LocalBundle.add_mem_of_mem_centred_U (F := Z) (relOpen_of_isOpen g2b_isOpen_dom) u₀
    (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) he hv.1
  exact (LocalBundle.baseChart (relOpen_of_isOpen g2b_isOpen_dom) u₀).toPartialEquiv.right_inv hve

lemma g3d_chart_full {W : Set (g2b_dom Y)} (hW : IsOpen W) :
    P1olFull ((CC).restrictInter hW) := fun z _ k =>
  LocalBundle.centred_R_apply (F := Z) (relOpen_of_isOpen g2b_isOpen_dom) u₀
    (TrivialBundle.univ_eq_univPres (parDom ℂ Y)) he (z, k)

lemma g3d_chart_open {W : Set (g2b_dom Y)} (hW : IsOpen W) : IsOpen ((CC).restrictInter hW).U :=
  g3d_restr_open hW (by rw [g2b_chart_U]; exact isOpen_parU)

/-- The point of level `1` over the centre of the chart is `0`. -/
lemma g3d_chart_lift {W : Set (g2b_dom Y)} (hW : IsOpen W) :
    MPolyfold.levelLift ((CC).restrictInter hW).φ 1 x = 0 := by
  refine (parDom ℂ Y).toBase_injective 1 ?_
  have h0 : ((CC).restrictInter hW).φ x = (parDom ℂ Y).toBase 1 0 :=
    (g2b_chart_self u₀ he).trans (map_zero _).symm
  exact (Function.invFun_eq (f := (parDom ℂ Y).toBase 1) ⟨0, h0.symm⟩).trans
    (h0.trans rfl)

/-- The principal part of `D_τ w` has at the centre the derivative `(δτ, δw) ↦ D_τ δw`. -/
lemma g3d_loc_deriv {e : E} (hx : R x.1.2 = fun _ => e) :
    HasFDerivAt (g2b_loc hY hZ J x) (g2fD0 hY hZ J x.1.1) 0 := by
  have h1 : DifferentiableAt ℝ (g2b_loc hY hZ J x) 0 :=
    ((g2fG_contDiffOn hY hZ J x.1).contDiffAt ((g2fG_open x.1).mem_nhds (by
      change 0 < (x.1.1 + (0 : ℂ)).re
      rw [add_zero]; exact x.2))).differentiableAt (by simp)
  have h2 : fderiv ℝ (g2b_loc hY hZ J x) 0 = g2fD0 hY hZ J x.1.1 :=
    ContinuousLinearMap.ext fun v => g2fD0_deriv hY hZ x.2 hx v
  exact h2 ▸ h1.hasFDerivAt

include hJ in
lemma g3d_sec_zero {e : E} (hx : R x.1.2 = fun _ => e) : g2b_sec hY hZ J x.1 = 0 :=
  (g2b_op_eq_zero_iff x.2 hY hZ J hJ 0 x.1.2).2 ⟨e, by rw [Y.toBase_zero]; exact hx⟩

include hJ in
/-- **The derivative of `D_τ w - s` at `(τ₀, e)`**, `e` a constant map, for a local sc⁺-section `s`
whose values are, up to the order, `r · kap_τ · conj(g_i(τ)) e₀`: it is
`(δτ, δw) ↦ D_τ₀ δw - r · kap_τ₀ · conj(d δτ) e₀` with `d ≠ 0`. -/
theorem g3d_der_conj (N : G3Num) {W : Set (g2b_dom Y)} (hW : IsOpen W) (hxW : x ∈ W)
    {s' : g2b_dom Y → g2b_dom Y × Z 0}
    (hs' : (BB).IsScPlusSectionOn s' W) {n : ℕ} {g : Fin n → ℂ → ℂ}
    (hg : ∀ i, ContinuousAt (g i) x.1.1)
    (hd : ∀ i, g i x.1.1 = 0 → ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (g i) d x.1.1) {e₀ : E} (he₀ : e₀ ≠ 0)
    {r₀ : ℝ} (hr : r₀ ≠ 0)
    (hval : ∀ y ∈ W, ∃ i, ∀ t, S (s' y).2 t =
      (r₀ * N.kap (g2fsh y) t) • g2d_mul J (conj (g i y.1.1)) e₀)
    {e : E} (hx : R x.1.2 = fun _ => e) (h0 : s' x = SEC x) :
    ∃ d : ℂ, d ≠ 0 ∧ g3cDer ((CC).restrictInter hW) SEC s' x =
      g3dOp hY hZ (g3d_kap_sm N (g2fsh x)) J x.1.1 (g3dMuC J e₀ r₀ d) := by
  classical
  let c := (CC).restrictInter hW
  have hcB : (BB).IsChart c := (g2b_chart_isChart u₀ he).restrictInter hW
  have hfull : P1olFull c := g3d_chart_full u₀ he hW
  have hUo : IsOpen c.U := g3d_chart_open u₀ he hW
  have hxc : x ∈ c.φ.source := ⟨g2b_chart_mem u₀ he, hxW⟩
  have hc0 : c.φ x = (0 : (parDom ℂ Y) 0) := g2b_chart_self u₀ he
  have h0U : (0 : (parDom ℂ Y) 0) ∈ c.U := by
    have h1 : c.φ x ∈ c.φ.model.O := c.φ.mapsTo_model _ hxc
    rw [p1ol_full_O hfull, hc0] at h1
    exact h1
  have hUs : c.U ⊆ (CC).U := (CC).restrictInter_U_subset hW
  have hlift : MPolyfold.levelLift c.φ 1 x = (0 : (parDom ℂ Y) 1) := g3d_chart_lift u₀ he hW
  have hSsm : (BB).IsScSmoothSection SEC :=
    LocalBundle.isScSmoothSection_sec _ u₀ (g2b_sec_isScSmooth hY hZ J)
  have h1 : IsScSmooth c.U (c.principal SEC ∘ r c.R) := by
    have h2 := (hSsm.isScSmoothRetractMap hcB).comp_isScSmooth
      (c.isRetraction.baseRetraction c.relOpen) c.base_retract
    exact (h2.snd c.relOpen.isScDomain).congr c.relOpen.isScDomain fun _ _ => rfl
  have hG : IsSc1 c.U ((fun y => c.principal SEC y - c.principal s' y) ∘ r c.R) :=
    (h1.sub c.relOpen.isScDomain (g3d_principal_smooth hs' hcB fun y hy => hy.2)).isSc1
  let G' : (parDom ℂ Y) 0 →L[ℝ] Z 0 := g3cDer c SEC s' x
  let D₀ : (parDom ℂ Y) 0 →L[ℝ] Z 0 := g2fD0 hY hZ J x.1.1
  have hG' : HasFDerivAt (((fun y => c.principal SEC y - c.principal s' y) ∘ r c.R) ∘
      (parDom ℂ Y).toBase 1) (G'.comp ((parDom ℂ Y).toBase 1)) 0 := by
    have h2 := hG.isSc1With_scDeriv.hasFDerivWithinAt (0 : (parDom ℂ Y) 1)
      (by change (parDom ℂ Y).toBase 1 0 ∈ c.U; rw [map_zero]; exact h0U)
    have h3 : (parDom ℂ Y).lvlSet c.U 1 ∈ 𝓝 (0 : (parDom ℂ Y) 1) :=
      (hUo.preimage ((parDom ℂ Y).toBase 1).continuous).mem_nhds (by
        change (parDom ℂ Y).toBase 1 0 ∈ c.U; rw [map_zero]; exact h0U)
    have h4 := h2.hasFDerivAt h3
    have h5 : G' = scDeriv c.U ((fun y => c.principal SEC y - c.principal s' y) ∘ r c.R)
        (0 : (parDom ℂ Y) 1) := congrArg (scDeriv c.U _) hlift
    rw [h5]
    exact h4
  let ps : (parDom ℂ Y) 0 → Z 0 := c.principal s'
  let pf : (parDom ℂ Y) 0 → Z 0 := c.principal SEC
  have hL : ∀ v : (parDom ℂ Y) 1, HasDerivAt (fun a : ℝ => ps (a • (parDom ℂ Y).toBase 1 v))
      ((D₀ - G') ((parDom ℂ Y).toBase 1 v)) 0 := by
    intro v
    let v₀ : (parDom ℂ Y) 0 := (parDom ℂ Y).toBase 1 v
    have hl1 : HasDerivAt (fun a : ℝ => a • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hl0 : HasDerivAt (fun a : ℝ => a • v₀) v₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v₀
    have h2 : HasDerivAt (fun a : ℝ => ((fun y => pf y - ps y) ∘ r c.R)
        ((parDom ℂ Y).toBase 1 (a • v))) (G' v₀) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hG' hl1 (zero_smul ℝ v).symm
    have h3 : HasDerivAt (fun a : ℝ => g2b_loc hY hZ J x (a • v₀)) (D₀ v₀) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 (g3d_loc_deriv hY hZ hx) hl0 (zero_smul ℝ v₀).symm
    refine (h3.sub h2).congr_of_eventuallyEq ?_
    have h4 : ∀ᶠ a : ℝ in 𝓝 0, a • v₀ ∈ c.U :=
      hl0.continuousAt.eventually_mem (by rw [zero_smul]; exact hUo.mem_nhds h0U)
    filter_upwards [h4] with a ha
    have h5 : pf (a • v₀) = g2b_loc hY hZ J x (a • v₀) :=
      g2b_chart_principal hY hZ J u₀ he (hUs ha)
    have h6 : r c.R ((parDom ℂ Y).toBase 1 (a • v)) = a • v₀ := by
      rw [map_smul]
      exact p1ol_full_r hfull ha
    have h7 := congrArg (fun z : (parDom ℂ Y) 0 => pf z - ps z) h6
    refine Eq.symm ((congrArg (fun z : Z 0 => g2b_loc hY hZ J x (a • v₀) - z) h7).trans ?_)
    dsimp only
    rw [h5, sub_sub_cancel]
  -- the choice of the derivatives
  let d : Fin n → ℂ := fun i => if h : g i x.1.1 = 0 then (hd i h).choose else 0
  have hd0 : ∀ i, g i x.1.1 = 0 → d i ≠ 0 := fun i h => by
    simp only [d, dif_pos h]; exact (hd i h).choose_spec.1
  have hd1 : ∀ i, g i x.1.1 = 0 → HasDerivAt (g i) (d i) x.1.1 := fun i h => by
    simp only [d, dif_pos h]; exact (hd i h).choose_spec.2
  let hκ := g3d_kap_sm N (g2fsh x)
  let B : Fin n → (parDom ℂ Y) 0 →L[ℝ] Z 0 := fun i =>
    ((g3dV hZ hκ 0).comp (g3dMuC J e₀ r₀ (d i))).comp (ContinuousLinearMap.fst ℝ ℂ (Y 0))
  have key : ∀ v : (parDom ℂ Y) 1, ∃ i, g i x.1.1 = 0 ∧
      (D₀ - G') ((parDom ℂ Y).toBase 1 v) = B i ((parDom ℂ Y).toBase 1 v) := by
    intro v
    let v₀ : (parDom ℂ Y) 0 := (parDom ℂ Y).toBase 1 v
    let a₀ : ℂ := (show ℂ × Y 0 from v₀).1
    have hv := hL v
    have hF0 : ps ((0 : ℝ) • v₀) = 0 := by
      have h2 : c.φ.symm (0 : (parDom ℂ Y) 0) = x := by
        rw [← hc0]; exact c.φ.symm_apply_apply hxc
      rw [zero_smul]
      change (c (s' (c.φ.symm (0 : (parDom ℂ Y) 0)))).2 = _
      rw [h2, h0]
      exact g3d_sec_zero hY hZ hJ hx
    obtain ⟨i, hi, hi'⟩ := g3d_slope (T := G1yaT) hJ he₀
      (κ := fun a t => g3b_kapF N (x.1.1 + a • a₀) t) (κ₀ := N.kap (g2fsh x)) (fun t => by
        have h2 : ContinuousAt (fun a : ℝ => x.1.1 + a • a₀) 0 := by fun_prop
        have h3 : ContinuousAt (fun a : ℝ => g3b_kapF N (x.1.1 + a • a₀) t) 0 :=
          ContinuousAt.comp (g := fun σ => g3b_kapF N σ t) (f := fun a : ℝ => x.1.1 + a • a₀)
            (by rw [zero_smul, add_zero]; exact g3d_kapF_cont N (g2fsh x) t) h2
        have h4 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        rw [zero_smul, add_zero, show x.1.1 = (g2fsh x).1 from rfl, g3b_kapF_sh] at h4
        exact h4)
      (t₀ := 0) (N.kap_pos _).ne' (g := g) (τ := x.1.1) a₀ hg hd1 hr
      (F := fun a t => S (ps (a • v₀)) t) (D := S ((D₀ - G') v₀))
      (fun t => by rw [hF0, map_zero]; rfl)
      (fun t => by
        have h2 := (hZ.ev 0 t).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
        have h3 : ∀ z : Z 0, hZ.ev 0 t z = S z t := fun z => by
          rw [G2bRd.ev_apply, Z.toBase_zero]
        rw [h3] at h2
        exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => (h3 _).symm))
      (by
        have h2 : ∀ᶠ a : ℝ in 𝓝 0, a • v₀ ∈ c.U :=
          ContinuousAt.eventually_mem (f := fun a : ℝ => a • v₀) (by fun_prop)
            (by rw [zero_smul]; exact hUo.mem_nhds h0U)
        filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with a ha
        have hO : a • v₀ ∈ c.φ.model.O := by rw [p1ol_full_O hfull]; exact ha
        have hys : c.φ.symm (a • v₀) ∈ c.φ.source := c.φ.symm_mapsTo hO
        obtain ⟨i, hi⟩ := hval _ hys.2
        have h3 : ((c.φ.symm (a • v₀) : g2b_dom Y) : (parDom ℂ Y) 0) = a • v₀ + x :=
          g3d_chart_symm u₀ he (hUs ha)
        have h4 : (c.φ.symm (a • v₀) : g2b_dom Y).1.1 = x.1.1 + a • a₀ := by
          rw [h3, add_comm]; rfl
        refine ⟨i, fun t => ?_⟩
        have h5 := hi t
        rw [h4, ← g3b_kapF_sh, show (g2fsh (c.φ.symm (a • v₀))).1 = x.1.1 + a • a₀ from h4]
          at h5
        exact h5)
    refine ⟨i, hi, hZ.inj (funext fun t => (hi' t).trans ?_)⟩
    exact (congrFun (g3dV_rd0 hZ hκ (g3dMuC J e₀ r₀ (d i) a₀)) t).symm
  obtain ⟨i, hi, hAi⟩ := g3d_cover (V := (parDom ℂ Y) 1) (W := Z 0)
    (p := fun i => g i x.1.1 = 0)
    (A := ((D₀ - G').comp ((parDom ℂ Y).toBase 1) : (parDom ℂ Y) 1 →ₗ[ℝ] Z 0))
    (B := fun i => ((B i).comp ((parDom ℂ Y).toBase 1) : (parDom ℂ Y) 1 →ₗ[ℝ] Z 0)) key
  have h2 : D₀ - G' = B i := ContinuousLinearMap.ext_of_comp_toBase_one (E := parDom ℂ Y)
    (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hAi v)
  refine ⟨d i, hd0 i hi, ?_⟩
  change G' = D₀ - B i
  rw [← h2, sub_sub_cancel]

include hJ in
/-- **The derivative of `D_τ w - s` at `(τ₀, e)` is onto**, `dim E = 2`. -/
theorem g3d_onto (N : G3Num) {W : Set (g2b_dom Y)} (hW : IsOpen W) (hxW : x ∈ W)
    {s' : g2b_dom Y → g2b_dom Y × Z 0}
    (hs' : (BB).IsScPlusSectionOn s' W) {n : ℕ} {g : Fin n → ℂ → ℂ}
    (hg : ∀ i, ContinuousAt (g i) x.1.1)
    (hd : ∀ i, g i x.1.1 = 0 → ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (g i) d x.1.1) {e₀ : E} (he₀ : e₀ ≠ 0)
    {r₀ : ℝ} (hr : r₀ ≠ 0)
    (hval : ∀ y ∈ W, ∃ i, ∀ t, S (s' y).2 t =
      (r₀ * N.kap (g2fsh y) t) • g2d_mul J (conj (g i y.1.1)) e₀)
    {e : E} (hx : R x.1.2 = fun _ => e) (h0 : s' x = SEC x) (hE : finrank ℝ E = 2) :
    G3cOnto ((CC).restrictInter hW) SEC s' x := by
  obtain ⟨d, hd0, hder⟩ := g3d_der_conj hY hZ hJ u₀ he N hW hxW hs' hg hd he₀ hr hval hx h0
  intro w _
  obtain ⟨v, hv⟩ := g3dOp_surj hY hZ (g3d_kap_sm N (g2fsh x)) hJ x.2 (g3d_kap_mean_pos N (g2fsh x))
    (g3d_surj_of_inj hE (g3dMuC_inj hJ he₀ hr hd0)) w
  let c := (CC).restrictInter hW
  have hfull : P1olFull c := g3d_chart_full u₀ he hW
  have hz : MPolyfold.levelLift c.φ 1 x ∈ c.φ.model.E.lvlSet c.U 1 := by
    have h1 : c.φ x ∈ c.φ.model.O := c.φ.mapsTo_model _ ⟨g2b_chart_mem u₀ he, hxW⟩
    rw [p1ol_full_O hfull] at h1
    have h2 : c.φ.model.E.toBase 1 (MPolyfold.levelLift c.φ 1 x) = c.φ x :=
      (congrArg ((parDom ℂ Y).toBase 1) (g3d_chart_lift u₀ he hW)).trans
        ((map_zero _).trans (g2b_chart_self u₀ he).symm)
    change c.φ.model.E.toBase 1 (MPolyfold.levelLift c.φ 1 x) ∈ c.U
    rw [h2]
    exact h1
  have hr1 : scDeriv c.U (r c.R) (MPolyfold.levelLift c.φ 1 x) = ContinuousLinearMap.id ℝ _ :=
    p1ok_scDeriv_of_ev c.relOpen ((c.isRetraction.baseRetraction c.relOpen).isScSmooth.isSc1) hz
      (hasFDerivAt_id _) (eventually_nhdsWithin_of_forall fun u hu => p1ol_full_r hfull hu)
  refine ⟨v, ⟨v, by rw [hr1]; rfl⟩, ?_⟩
  exact (congrArg (fun T : (parDom ℂ Y) 0 →L[ℝ] Z 0 => T v) hder).trans hv

end Mdl

/-! ## 5. Transport by a local isomorphism of strong bundles -/

section Iso

universe u u'

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type u'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {U : Set X} {U' : Set X'}

/-- A local sc⁺-section is carried along a local isomorphism of strong bundles. -/
theorem g3d_scPlus_iso (L : LocalIso B B' U U') {s : X → Y} {W : Set X}
    (hs : B.IsScPlusSectionOn s W) (hW : IsOpen W) (hWU : W ⊆ U) :
    B'.IsScPlusSectionOn (L.Φ ∘ s ∘ L.g) (U' ∩ L.g ⁻¹' W) := by
  obtain ⟨hsec, G, hG, hGs⟩ := hs
  have hO : IsOpen (U' ∩ L.g ⁻¹' W) :=
    L.base.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage L.isOpen_U' hW
  refine ⟨fun y hy => ?_, L.Φ₁ ∘ G ∘ L.g, fun y hy => ?_, ?_⟩
  · have h1 : P (s (L.g y)) = L.g y := hsec _ hy.2
    change P' (L.Φ (s (L.g y))) = y
    rw [L.covers _ (by rw [h1]; exact hWU hy.2), h1, L.base.right_inv y hy.1]
  · have h1 : P (B.oneVal (G (L.g y))) ∈ U := by rw [hG _ hy.2, hsec _ hy.2]; exact hWU hy.2
    change B'.oneVal (L.Φ₁ (G (L.g y))) = L.Φ (s (L.g y))
    rw [L.oneVal_Φ₁ _ h1, hG _ hy.2]
  · have hg : PX'.IsScSmoothOn PX L.g (U' ∩ L.g ⁻¹' W) :=
      L.base.isScSmoothOn_inv.mono hO inter_subset_left
    have hGg := hGs.comp hg (fun y hy => hy.2)
    exact L.one.isScSmoothOn.comp hGg (fun y hy => by
      change P (B.oneVal (G (L.g y))) ∈ U
      rw [hG _ hy.2, hsec _ hy.2]; exact hWU hy.2)

/-- **The derivative of `f - s` in the transported chart** is the one of `f' - Φ ∘ s ∘ ϕ⁻¹`. -/
theorem g3d_der_iso (L : LocalIso B B' U U') {f : X → Y} {f' : X' → Y'}
    (hf : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hf' : B'.IsScSmoothSection f') {s : X → Y} {W : Set X'}
    (hs : B'.IsScPlusSectionOn (L.Φ ∘ s ∘ L.g) W) {c : StrongBundleChart PX' P'}
    (hc : B'.IsChart c) (hsub : c.φ.source ⊆ U') (hcW : c.φ.source ⊆ W) {q : X}
    (hq : L.ϕ q ∈ c.φ.source) (hq1 : L.ϕ q ∈ PX'.levelSet 1) :
    g3cDer (L.transportChart c hsub) f s q = g3cDer c f' (L.Φ ∘ s ∘ L.g) (L.ϕ q) := by
  have h1 : IsScSmooth c.U (c.principal f' ∘ r c.R) := by
    have h2 := (hf'.isScSmoothRetractMap hc).comp_isScSmooth
      (c.isRetraction.baseRetraction c.relOpen) c.base_retract
    exact (h2.snd c.relOpen.isScDomain).congr c.relOpen.isScDomain fun _ _ => rfl
  have h3 := h1.sub c.relOpen.isScDomain (g3d_principal_smooth hs hc hcW)
  have hrO : ∀ z ∈ c.U, r c.R z ∈ c.φ.model.O := fun z hz => by
    rw [← c.r_image]; exact ⟨z, hz, rfl⟩
  have he : EqOn ((fun y => (L.transportChart c hsub).principal f y -
      (L.transportChart c hsub).principal s y) ∘ r c.R)
      ((fun y => c.principal f' y - c.principal (L.Φ ∘ s ∘ L.g) y) ∘ r c.R) c.U := fun z hz =>
    congrArg (fun a : c.F 0 => a - c.principal (L.Φ ∘ s ∘ L.g) (r c.R z))
      (L.principal_transportChart c hsub hf hf'.1 (hrO z hz))
  have h4 : IsScSmooth c.U ((fun y => (L.transportChart c hsub).principal f y -
      (L.transportChart c hsub).principal s y) ∘ r c.R) := h3.congr c.relOpen.isScDomain he.symm
  refine scDeriv_eq_of_eqOn_relOpen c.relOpen h4.isSc1 h3.isSc1 subset_rfl subset_rfl he
    (z := MPolyfold.levelLift c.φ 1 (L.ϕ q)) ?_
  change c.φ.model.E.toBase 1 (MPolyfold.levelLift c.φ 1 (L.ϕ q)) ∈ c.U
  rw [PX'.toBase_levelLift c.isChart hq hq1]
  exact StrongRetr.mem_U_of_mem_O c.isRetraction (c.r_image.symm ▸ c.φ.mapsTo_model _ hq)

theorem g3d_onto_iso (L : LocalIso B B' U U') {f : X → Y} {f' : X' → Y'}
    (hf : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hf' : B'.IsScSmoothSection f') {s : X → Y} {W : Set X'}
    (hs : B'.IsScPlusSectionOn (L.Φ ∘ s ∘ L.g) W) {c : StrongBundleChart PX' P'}
    (hc : B'.IsChart c) (hsub : c.φ.source ⊆ U') (hcW : c.φ.source ⊆ W) {q : X}
    (hq : L.ϕ q ∈ c.φ.source) (hq1 : L.ϕ q ∈ PX'.levelSet 1)
    (h : G3cOnto c f' (L.Φ ∘ s ∘ L.g) (L.ϕ q)) : G3cOnto (L.transportChart c hsub) f s q := by
  intro w hw
  obtain ⟨v, hv, hv'⟩ := h w hw
  exact ⟨v, hv, by rw [g3d_der_iso L hf hf' hs hc hsub hcW hq hq1]; exact hv'⟩

end Iso

end GWMemoir
