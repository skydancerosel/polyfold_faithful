import GWMemoir.P1KerOnto
import GWMemoir.P1Ev
import GWMemoir.TorusCR

/-!
# The bundle data and the per-chart hypotheses of `mb_crProps` and `mb_index_4_6` on the smooth
chart of `Z_{0,3}(ℙ¹, [ℙ¹])`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98),
Propositions 4.7, 4.23, 4.25 (pp. 102–121), Theorem 4.6 (p. 101), for Theorem 1.12 (p. 9) with
genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, on the smooth chart
`O_sm = Conf₃(S²) × (H₀ ∩ B_r)` of `GWMemoir.P1Sm` (`p1SmO`, `p1SmPoly`, `p1SmUnif`).

The fibre over `Ψ_sm(p, ξ)` is the space `F₀` of `(0,1)`-forms along `u = id` (`s2FibSc`), read
through `(dM_p ∘ Γ)⁻¹` (`GWMemoir.P1SmCR`); the bundle is the trivial bundle `O_sm × F₀`
(`cpData`), and the section is `(p, ξ) ↦ s2F ξ` (`p1BunK`).

## Chart data of a filled section with the identity retraction

`chartProps_of_filled`, `fillerIndex_of_filled`: in a strong bundle chart with `R = id`,
`C = E₀` and open `U`, if the principal part is a map `g` with Propositions 4.7, 4.23 and 4.25 on
`U` (`A = 0`, `H = E₀`), then `ChartProps` holds and the filling index is the index of `Dg(0)`.
`cp_chartProps_filled`, `cp_fillerIndex_filled`, `cp_prop_4_7_section_filled`: the same for the
sections `q ↦ (q, (0, k q))` of the trivial bundle `cpB`, from charts of the base.

## The smooth chart

* `p1BunK`: `(p, ξ) ↦ s2F ξ` on `O_sm`;
* `p1SmRChart`: the product chart `p1SmChart` re-centred at a smooth point; in it `p1BunK` reads
  `v ↦ p1SmF(v + e)` (`p1BunK_rchart`);
* **`p1BunData_sm`**: the bundle data `O × F₀` over any uniformizer (`cpData`); `p1G_sm`: the
  section as values in the fibres; `p1_sec_sm`: its lift is `cpSec`;
* **`p1_h47_sm`**, **`p1_hch_sm`**, **`p1_hfi_sm`**: Proposition 4.7, `ChartProps` and the
  filling index `6` at every smooth point, for the uniformizer `p1SmUnif` with `r ≤ s2RegRad A`;
* `p1_hz0_sm_chart`: at a point of `O_sm` where `M_p ∘ ex_id(ξ)` is holomorphic, `s2F ξ = 0`;
  `p1_hz1_sm_chart`: where `s2F ξ = 0` and `f_id(η)` is continuous, `M_p ∘ ex_id(ξ)` is
  holomorphic;
* `p1_sm_witness`: the hypotheses can be met.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold

universe u

/-! ## 1. Chart data of a filled section with the identity retraction -/

section Filled

open Polyfold.StrongRetr Polyfold.StrongBundle

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

lemma filled_isFilling {c : StrongBundleChart PX P} (h0 : (0 : c.φ.model.E 0) ∈ c.U)
    (hR : ∀ p, c.R p = p) {g : c.φ.model.E 0 → c.F 0} (hg : IsScSmooth c.U g)
    (hprinc : ∀ v ∈ c.U, c.principal f v = g v) :
    IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f) g := by
  have h := isFilling2021_of_R_eq_self c.relOpen c.isRetraction hR h0 hg
  obtain ⟨hr, hgerm⟩ := isFilling2021_iff.1 h
  exact isFilling2021_iff.2 ⟨hr, hgerm.congr c.relOpen c.isRetraction h0
    (fun v hv => (hprinc v (mem_U_of_mem_O c.isRetraction hv)).symm) fun _ _ => rfl⟩

lemma filled_zero_lvl {E : ScBanach} {U : Set (E 0)} (h0 : (0 : E 0) ∈ U) :
    (0 : E 1) ∈ E.lvlSet U 1 := by
  rw [ScBanach.mem_lvlSet, map_zero]; exact h0

lemma filled_zero_smooth (E : ScBanach) : (0 : E 1) ∈ E.smoothLvl 1 := by
  change E.toBase 1 0 ∈ E.smooth
  rw [map_zero]; exact E.smooth.zero_mem

/-- **Propositions 4.7, 4.23, 4.25 in a chart with the identity retraction** (memoir
pp. 102–121): if the principal part is a map `g` with Propositions 4.7, 4.23 and 4.25 on the open
set `U` (`A = 0`, `H = E₀`), `C = E₀`, then `ChartProps` holds at `x₀`, with `g` as filling and
`B' = ker Dg(0)`. -/
theorem chartProps_of_filled {c : StrongBundleChart PX P} (hc : B.IsChart c) {x₀ : X}
    (hx : x₀ ∈ c.φ.source) (hx0 : c.φ x₀ = 0) (h0 : (0 : c.φ.model.E 0) ∈ c.U)
    (hUo : IsOpen c.U) (hR : ∀ p, c.R p = p) (hC : c.φ.model.C = univ)
    {g : c.φ.model.E 0 → c.F 0} (h47 : Prop_4_7 c.U g) (h423 : Prop_4_23 c.U g ⊥ ⊤ h47.1)
    (h425 : Prop_4_25 c.U g ⊥ ⊤) (hprinc : ∀ v ∈ c.U, c.principal f v = g v) :
    ChartProps (B := B) f x₀ := by
  classical
  have hfill := filled_isFilling h0 hR h47.1 hprinc
  have hz1 := filled_zero_lvl h0
  have hs1 := filled_zero_smooth c.φ.model.E
  obtain ⟨s⟩ := h423.1.1 0 hz1 hs1
  have := s.finite_K
  have hbot : FiniteDimensional ℝ (⊥ : Submodule ℝ (c.φ.model.E 0)) := inferInstance
  refine ⟨c, hc, hx, hx0, h0, hUo, g, hfill, ⊥, ⊤, h47, h423, h425,
    c.φ.model.E.isScSplitting_bot_top, hbot, s.K, s.X, s.splitE, this, bot_le, le_top, ?_, ?_⟩
  · have key := derivOpAt_zero h47.1 hz1 hs1
    change LinearMap.ker ((scDeriv c.U g (0 : c.φ.model.E 1) :
      c.φ.model.E 0 →L[ℝ] c.F 0) : c.φ.model.E 0 →ₗ[ℝ] c.F 0) ≤ s.K
    rw [← key, s.ker_eq]
  · rw [hC, interior_univ]; exact mem_univ _

/-- **The filling index in a chart with the identity retraction**: the principal part `g` is a
filling, and if `Dg(0)` is sc-Fredholm of index `i`, the filling index at `x₀` is `i`. -/
theorem fillerIndex_of_filled {c : StrongBundleChart PX P} (hc : B.IsChart c) {x₀ : X}
    (hx : x₀ ∈ c.φ.source) (hx0 : c.φ x₀ = 0) (h0 : (0 : c.φ.model.E 0) ∈ c.U)
    (hR : ∀ p, c.R p = p) {g : c.φ.model.E 0 → c.F 0} (hgs : IsScSmooth c.U g) {i : ℤ}
    (hF : IsScFredholm (derivOpAt hgs (filled_zero_lvl h0) (filled_zero_smooth _)))
    (hi : scIndex (derivOpAt hgs (filled_zero_lvl h0) (filled_zero_smooth _)) = i)
    (hprinc : ∀ v ∈ c.U, c.principal f v = g v) :
    Index46FFillerIndex B f x₀ i := by
  have hfill := filled_isFilling h0 hR hgs hprinc
  have key := derivOpAt_zero hgs (filled_zero_lvl h0) (filled_zero_smooth c.φ.model.E)
  refine ⟨c, hc, hx, hx0, h0, g, hfill, hgs, ?_⟩
  rw [← key, ← hi, scIndex_eq_fredholmIndex]
  exact ⟨(isScFredholm_iff.1 hF).1, rfl⟩

end Filled

/-! ## 2. Sections `q ↦ (q, (0, k q))` of the trivial bundle with a nonlinear principal part -/

section ConstPullFilled

open Polyfold.StrongRetr Polyfold.StrongBundle

variable {C : GroupoidalCategory.{1}} {Ψ : C.Uniformizer} {E F : ScBanach}

/-- **Propositions 4.7, 4.23, 4.25 for `q ↦ (q, (0, k q))`** at `x₀`, from a chart `ψ` of `O`
centred at `x₀`, with `C = E₀` and open model, in which `k` reads `g` with Propositions 4.7, 4.23
and 4.25 on the model (`A = 0`, `H = E₀`). -/
theorem cp_chartProps_filled (k : Ψ.O → F 0) {ψ : MChart Ψ.O} (hψ : Ψ.P.IsChart ψ)
    (hC : ψ.model.C = univ) (hOo : IsOpen ψ.model.O) {x₀ : Ψ.O} (hx : x₀ ∈ ψ.source)
    (hx0 : ψ x₀ = 0) {g : ψ.model.E 0 → F 0} (h47 : Prop_4_7 ψ.model.O g)
    (h423 : Prop_4_23 ψ.model.O g ⊥ ⊤ h47.1) (h425 : Prop_4_25 ψ.model.O g ⊥ ⊤)
    (hk : ∀ v ∈ ψ.model.O, k (ψ.symm v) = g v) :
    ChartProps (B := cpB Ψ E F) (cpSec Ψ E F k) x₀ := by
  have hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O := by
    rw [hC]; exact relOpen_of_isOpen hOo
  have h0 : (0 : ψ.model.E 0) ∈ ψ.model.O := by
    rw [← ψ.image_source]; exact ⟨x₀, hx, hx0⟩
  exact chartProps_of_filled (c := (cpChartData ψ hψ hO).toChart (cpSec Ψ E F k x₀))
    (cpChartData_isChart hψ hO _) hx hx0 h0 hOo (fun _ => rfl) hC h47 h423 h425
    fun v hv => hk v hv

/-- **The filling index of `q ↦ (q, (0, k q))`** at `x₀`, in a chart as in
`cp_chartProps_filled`: the index of `Dg(0)`. -/
theorem cp_fillerIndex_filled (k : Ψ.O → F 0) {ψ : MChart Ψ.O} (hψ : Ψ.P.IsChart ψ)
    (hC : ψ.model.C = univ) (hOo : IsOpen ψ.model.O) {x₀ : Ψ.O} (hx : x₀ ∈ ψ.source)
    (hx0 : ψ x₀ = 0) {g : ψ.model.E 0 → F 0} (hgs : IsScSmooth ψ.model.O g)
    (h0 : (0 : ψ.model.E 0) ∈ ψ.model.O) {i : ℤ}
    (hF : IsScFredholm (derivOpAt hgs (filled_zero_lvl h0) (filled_zero_smooth _)))
    (hi : scIndex (derivOpAt hgs (filled_zero_lvl h0) (filled_zero_smooth _)) = i)
    (hk : ∀ v ∈ ψ.model.O, k (ψ.symm v) = g v) :
    Index46FFillerIndex (cpB Ψ E F) (cpSec Ψ E F k) x₀ i := by
  have hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O := by
    rw [hC]; exact relOpen_of_isOpen hOo
  exact fillerIndex_of_filled (c := (cpChartData ψ hψ hO).toChart (cpSec Ψ E F k x₀))
    (cpChartData_isChart hψ hO _) hx hx0 h0 (fun _ => rfl) hgs hF hi fun v hv => hk v hv

/-- **Memoir Proposition 4.7 for `q ↦ (q, (0, k q))`** (p. 102): sc-smooth and regularizing,
when around every point there is a chart of `O` with `C = E₀` and open model in which `k` reads
a map `g` with Proposition 4.7 on the model. -/
theorem cp_prop_4_7_section_filled (k : Ψ.O → F 0)
    (hch : ∀ z, ∃ (ψ : MChart Ψ.O) (_ : Ψ.P.IsChart ψ) (_ : ψ.model.C = univ)
      (_ : IsOpen ψ.model.O) (g : ψ.model.E 0 → F 0),
      Prop_4_7 ψ.model.O g ∧ z ∈ ψ.source ∧ ∀ v ∈ ψ.model.O, k (ψ.symm v) = g v) :
    Prop_4_7_section (cpB Ψ E F) (cpSec Ψ E F k) := by
  classical
  have hkc : Continuous k := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨ψ, hψ, -, hOo, g, h47, hz, hk⟩ := hch z
    have hzO : ψ z ∈ ψ.model.O := by rw [← ψ.image_source]; exact mem_image_of_mem ψ hz
    have hgc : ContinuousAt g (ψ z) :=
      (h47.1.isSc1.isSc0.continuousOn_base).continuousAt (hOo.mem_nhds hzO)
    have h1 : ContinuousAt (fun y => g (ψ y)) z :=
      hgc.comp (ψ.continuousOn_toFun.continuousAt (ψ.isOpen_source.mem_nhds hz))
    refine h1.congr ?_
    filter_upwards [ψ.isOpen_source.mem_nhds hz] with y hy
    have hyO : ψ y ∈ ψ.model.O := by rw [← ψ.image_source]; exact mem_image_of_mem ψ hy
    rw [← hk _ hyO, ψ.symm_apply_apply hy]
  refine ⟨⟨fun _ => rfl, MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ
    ((continuous_id.prodMk (continuous_const.prodMk hkc)).subtype_mk _).continuousOn
    fun z _ => ?_⟩, fun m x _ hfx => ?_⟩
  · obtain ⟨ψ, hψ, hC, hOo, g, h47, hz, hk⟩ := hch z
    have hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O := by
      rw [hC]; exact relOpen_of_isOpen hOo
    set d := cpChartData (E := E) (F := F) ψ hψ hO
    set q₀ := cpSec Ψ E F k z
    refine ⟨ψ, (d.toChart q₀).toMChart (cpB Ψ E F).continuous, ψ.source, hψ,
      (cpB Ψ E F).isChart_toMChart (cpChartData_mem hψ hO q₀), ψ.isOpen_source, hz,
      fun y hy => ⟨mem_univ _, hy⟩, fun y hy => hy, ?_⟩
    rw [ψ.image_source]
    have h2 : IsScSmoothRetractMap ψ.model.E ψ.model.C ψ.model.O F univ univ g :=
      (isScSmoothRetractMap_iff_exists ψ.model.isScRetract).2
        ⟨mapsTo_univ _ _, ScRetraction.id hO, image_id _, h47.1⟩
    have h3 := IsScSmoothRetractMap.scPair (isScSmoothRetractMap_id (C := ψ.model.C)
      ψ.model.O) h2 (O' := (d.toChart q₀).K) (C' := ψ.model.C ×ˢ univ) fun w hw =>
        ⟨(w, g w), ⟨hw, mem_univ _⟩, rfl⟩
    refine h3.congr fun w hw => ?_
    refine Prod.ext ?_ ?_
    · exact (ψ.apply_symm_apply hw).symm
    · exact (hk w hw).symm
  · obtain ⟨ψ, hψ, hC, hOo, g, h47, hz, hk⟩ := hch x
    have hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O := by
      rw [hC]; exact relOpen_of_isOpen hOo
    have h := hfx _ (cpChartData_mem (E := E) (F := F) hψ hO (cpSec Ψ E F k x))
      (show (cpSec Ψ E F k x).1.1 ∈ ψ.source from hz)
    have hxO : ψ x ∈ ψ.model.O := by rw [← ψ.image_source]; exact mem_image_of_mem ψ hz
    have hkx : k x = g (ψ x) := by rw [← hk _ hxO, ψ.symm_apply_apply hz]
    have hm := ‹x ∈ Ψ.P.levelSet m›
    rw [Ψ.P.mem_levelSet_iff hψ hz] at hm ⊢
    obtain ⟨y, hy⟩ := hm
    have hyU : y ∈ ψ.model.E.lvlSet ψ.model.O m := by
      rw [ScBanach.mem_lvlSet, hy]; exact hxO
    have h2 : g (ψ.model.E.toBase m y) ∈ range (F.toBase (m + 1)) := by
      rw [hy, ← hkx]; exact h.2
    have h3 := h47.2 m y hyU h2
    rwa [hy] at h3

end ConstPullFilled

/-! ## 3. The smooth chart -/

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)

local notation "XS" => p1SmX hA δ h0 hmono

/-- **The section on `O_sm`**: `(p, ξ) ↦ s2F ξ`, the Cauchy–Riemann form of `M_p ∘ ex_id(ξ)`
read in the fibre at `u = id` (`p1Sm_section_eq`). -/
def p1BunK (z : p1SmO hA δ h0 hmono r) : (s2FibSc jStd hA δ h0 hmono) 0 :=
  s2F jStd hA G δ h0 hmono z.2.down.1.1

lemma p1SmChart_model_C (p : p1Conf3) : (p1SmChart hA δ h0 hmono hr p).model.C = univ :=
  univ_prod_univ

lemma p1SmChart_isOpen_O (p : p1Conf3) : IsOpen (p1SmChart hA δ h0 hmono hr p).model.O := by
  rw [MChart.prod_model_O]
  exact (chartAt _ p).isOpen_extend_target.prod isOpen_ball

lemma mem_p1SmChart_source (z : p1SmO hA δ h0 hmono r) :
    z ∈ (p1SmChart hA δ h0 hmono hr z.1).source :=
  ⟨mem_manifoldChart_chartAt_source (Homeomorph.refl p1Conf3) z.1, mem_univ _⟩

/-- In the product chart, `p1BunK` reads `p1SmF`. -/
lemma p1BunK_chart (p : p1Conf3) (v : XS 0)
    (hv : v ∈ (p1SmChart hA δ h0 hmono hr p).model.O) :
    p1BunK hA G δ h0 hmono ((p1SmChart hA δ h0 hmono hr p).symm v) =
      p1SmF hA G δ h0 hmono v := by
  have h2 : v.2 ∈ p1SmB hA δ h0 hmono r := hv.2
  have e2 : (saURetractChart (p1sm_isScRetract_ball hA δ h0 hmono r)
      ⟨0, mem_ball_self hr⟩).symm v.2 = ULift.up ⟨v.2, h2⟩ :=
    (saURetractChart (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, mem_ball_self hr⟩).symm_apply_apply
      (x := ULift.up ⟨v.2, h2⟩) (mem_univ _)
  change s2F jStd hA G δ h0 hmono ((saURetractChart (p1sm_isScRetract_ball hA δ h0 hmono r)
      ⟨0, mem_ball_self hr⟩).symm v.2).down.1.1 = _
  rw [e2]
  rfl

lemma p1SmChart_smooth_E (p : p1Conf3) : (p1SmChart hA δ h0 hmono hr p).model.E = XS := rfl

/-- **The product chart re-centred at a smooth point** `e` (2021 Definition 2.5.1, `C = E₀`). -/
def p1SmRChart (p : p1Conf3) (e : XS 0) (he : e ∈ (XS).smooth) : MChart (p1SmO hA δ h0 hmono r) :=
  (p1SmChart hA δ h0 hmono hr p).recentre (TrivialBundle.univPres _)
    ((p1SmChart_model_C hA δ h0 hmono hr p).trans (TrivialBundle.univ_eq_univPres _)) e he

lemma p1SmRChart_model_E (p : p1Conf3) (e : XS 0) (he : e ∈ (XS).smooth) :
    (p1SmRChart hA δ h0 hmono hr p e he).model.E = XS := rfl

lemma p1SmRChart_isChart (p : p1Conf3) (e : XS 0) (he : e ∈ (XS).smooth) :
    (p1SmPoly hA δ h0 hmono hr).IsChart (p1SmRChart hA δ h0 hmono hr p e he) := by
  have := p1SmO_paracompact hA δ h0 hmono hr
  exact MChart.recentre_isChart _ _ _ _ _ (p1SmChart_isChart hA δ h0 hmono hr p)

lemma p1SmRChart_model_C (p : p1Conf3) (e : XS 0) (he : e ∈ (XS).smooth) :
    (p1SmRChart hA δ h0 hmono hr p e he).model.C = univ :=
  ia_partialQuadrantAtWith_eq (TrivialBundle.univ_eq_univPres _) e

lemma p1SmRChart_model_O (p : p1Conf3) (e : XS 0) (he : e ∈ (XS).smooth) :
    (p1SmRChart hA δ h0 hmono hr p e he).model.O =
      (fun v : XS 0 => v - e) '' ((p1SmChart hA δ h0 hmono hr p).model.O ∩
        recentreNbhd (TrivialBundle.univPres XS) e) :=
  MChart.recentre_model_O _ _ _ _ _

lemma p1SmRChart_isOpen_O (p : p1Conf3) (e : XS 0) (he : e ∈ (XS).smooth) :
    IsOpen (p1SmRChart hA δ h0 hmono hr p e he).model.O := by
  rw [p1SmRChart_model_O]
  exact (Homeomorph.subRight e).isOpenMap _
    ((p1SmChart_isOpen_O hA δ h0 hmono hr p).inter (isOpen_recentreNbhd _ e))

lemma p1SmRChart_add_mem (p : p1Conf3) (e : XS 0) (he : e ∈ (XS).smooth) {v : XS 0}
    (hv : v ∈ (p1SmRChart hA δ h0 hmono hr p e he).model.O) :
    v + e ∈ (p1SmChart hA δ h0 hmono hr p).model.O := by
  rw [p1SmRChart_model_O] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [sub_add_cancel]; exact hw.1

lemma p1SmRChart_symm (p : p1Conf3) (e : XS 0) (he : e ∈ (XS).smooth) (v : XS 0) :
    (p1SmRChart hA δ h0 hmono hr p e he).symm v = (p1SmChart hA δ h0 hmono hr p).symm (v + e) :=
  rfl

/-- In the re-centred chart, `p1BunK` reads `v ↦ p1SmF(v + e)`. -/
lemma p1BunK_rchart (p : p1Conf3) (e : XS 0) (he : e ∈ (XS).smooth) (v : XS 0)
    (hv : v ∈ (p1SmRChart hA δ h0 hmono hr p e he).model.O) :
    p1BunK hA G δ h0 hmono ((p1SmRChart hA δ h0 hmono hr p e he).symm v) =
      ncMap_shift (p1SmF hA G δ h0 hmono) e v := by
  rw [p1SmRChart_symm]
  exact p1BunK_chart hA G δ h0 hmono hr p (v + e) (p1SmRChart_add_mem hA δ h0 hmono hr p e he hv)

variable {hA δ h0 hmono hr} in
lemma p1Sm_dom (hrS : r ≤ s2RegRad A) {p : p1Conf3} {v : XS 0}
    (hv : v ∈ (p1SmChart hA δ h0 hmono hr p).model.O) : v ∈ p1SmDomF hA δ h0 hmono := by
  have h : v.2 ∈ p1SmB hA δ h0 hmono r := hv.2
  rw [mem_p1SmDomF]
  exact lt_of_lt_of_le (mem_ball_zero_iff.1 h) hrS

variable {hA δ h0 hmono hr} in
lemma p1SmR_dom (hrS : r ≤ s2RegRad A) {p : p1Conf3} {e : XS 0} {he : e ∈ (XS).smooth}
    {v : XS 0} (hv : v ∈ (p1SmRChart hA δ h0 hmono hr p e he).model.O) :
    v + e ∈ p1SmDomF hA δ h0 hmono := by
  have h := (p1SmRChart_add_mem hA δ h0 hmono hr p e he hv).2
  rw [mem_p1SmDomF]
  exact lt_of_lt_of_le (mem_ball_zero_iff.1 h) hrS

variable {hA δ h0 hmono hr} in
/-- At a smooth point `z` of `O_sm` the product chart value is a smooth vector. -/
lemma p1Sm_smooth_chart {z : p1SmO hA δ h0 hmono r}
    (hz : z ∈ (p1SmPoly hA δ h0 hmono hr).smoothSet) :
    (p1SmChart hA δ h0 hmono hr z.1 z : XS 0) ∈ (XS).smooth :=
  (MPolyfold.mem_smoothSet_iff (p1SmChart_isChart hA δ h0 hmono hr z.1)
    (mem_p1SmChart_source hA δ h0 hmono hr z)).1 hz

variable {hA δ h0 hmono hr} in
lemma p1SmR_mem_source {z : p1SmO hA δ h0 hmono r}
    (hz : z ∈ (p1SmPoly hA δ h0 hmono hr).smoothSet) :
    z ∈ (p1SmRChart hA δ h0 hmono hr z.1 _ (p1Sm_smooth_chart hz)).source :=
  MChart.mem_recentre_source _ _ _ _ _ (mem_p1SmChart_source hA δ h0 hmono hr z) rfl

variable {hA δ h0 hmono hr} in
lemma p1SmR_apply_self {z : p1SmO hA δ h0 hmono r}
    (hz : z ∈ (p1SmPoly hA δ h0 hmono hr).smoothSet) :
    p1SmRChart hA δ h0 hmono hr z.1 _ (p1Sm_smooth_chart hz) z = 0 :=
  MChart.recentre_apply_self _ _ _ _ _ rfl

variable {hA δ h0 hmono hr} in
lemma p1SmR_zero_mem {z : p1SmO hA δ h0 hmono r}
    (hz : z ∈ (p1SmPoly hA δ h0 hmono hr).smoothSet) :
    (0 : XS 0) ∈ (p1SmRChart hA δ h0 hmono hr z.1 _ (p1Sm_smooth_chart hz)).model.O := by
  rw [← (p1SmRChart hA δ h0 hmono hr z.1 _ (p1Sm_smooth_chart hz)).image_source]
  exact ⟨z, p1SmR_mem_source hz, p1SmR_apply_self hz⟩

/-! ### Bundle data, section, Propositions 4.7, 4.23, 4.25 and the filling index -/

/-- The fibre space `F₀` (`(0,1)`-forms along `u = id`), in `Type 1`. -/
abbrev p1BunF_sm : Type 1 := cpFF (s2FibSc jStd hA δ h0 hmono)

/-- **The bundle data on the smooth chart**: the trivial bundle `O × F₀` over a uniformizer
(`cpData`), `F₀` the `(0,1)`-forms of class `(2, δ₀)` along `u = id`. -/
abbrev p1BunData_sm {C : GroupoidalCategory.{1}} (Ψ : C.Uniformizer) :
    GwIsoBunData Ψ (p1BunF_sm hA δ h0 hmono) :=
  cpData Ψ (p1SmX hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono)

variable (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

/-- **The Cauchy–Riemann section on the smooth chart** as values in the fibres:
`(p, ξ) ↦ s2F ξ`. -/
def p1G_sm (x : (ΨS).O) : (p1BunData_sm hA δ h0 hmono (ΨS)).rep.L x :=
  ⟨ULift.up (p1BunK hA G δ h0 hmono x), Submodule.mem_top⟩

theorem p1_sec_sm :
    (fun z => (p1BunData_sm hA δ h0 hmono (ΨS)).lift z (p1G_sm hA G δ h0 hmono hr hrR d z)) =
      cpSec (ΨS) (p1SmX hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono)
        (p1BunK hA G δ h0 hmono) := by
  funext z
  exact (p1BunData_sm hA δ h0 hmono (ΨS)).ext
    ((p1BunData_sm hA δ h0 hmono (ΨS)).p_lift z _)
    ((p1BunData_sm hA δ h0 hmono (ΨS)).ι_lift z _)

variable (hδ : 0 < δ 0) {hr} (hrS : r ≤ s2RegRad A)

include hδ hrS in
/-- The chart data at a smooth point: `p1SmF_props_shift` on the model of the re-centred product
chart. -/
lemma p1Sm_chart_props {z : p1SmO hA δ h0 hmono r}
    (hz : z ∈ (p1SmPoly hA δ h0 hmono hr).smoothSet) :
    ∃ hgs : IsScSmooth (p1SmRChart hA δ h0 hmono hr z.1 _ (p1Sm_smooth_chart hz)).model.O
        (ncMap_shift (p1SmF hA G δ h0 hmono) (p1SmChart hA δ h0 hmono hr z.1 z)),
      Prop_4_7 (p1SmRChart hA δ h0 hmono hr z.1 _ (p1Sm_smooth_chart hz)).model.O
        (ncMap_shift (p1SmF hA G δ h0 hmono) (p1SmChart hA δ h0 hmono hr z.1 z)) ∧
      Prop_4_23 (p1SmRChart hA δ h0 hmono hr z.1 _ (p1Sm_smooth_chart hz)).model.O
        (ncMap_shift (p1SmF hA G δ h0 hmono) (p1SmChart hA δ h0 hmono hr z.1 z)) ⊥ ⊤ hgs ∧
      Prop_4_25 (p1SmRChart hA δ h0 hmono hr z.1 _ (p1Sm_smooth_chart hz)).model.O
        (ncMap_shift (p1SmF hA G δ h0 hmono) (p1SmChart hA δ h0 hmono hr z.1 z)) ⊥ ⊤ ∧
      Prop_4_8 (p1SmRChart hA δ h0 hmono hr z.1 _ (p1Sm_smooth_chart hz)).model.O
        (ncMap_shift (p1SmF hA G δ h0 hmono) (p1SmChart hA δ h0 hmono hr z.1 z)) ∧
      ∀ (x : XS 1)
        (hx : x ∈ (XS).lvlSet (p1SmRChart hA δ h0 hmono hr z.1 _ (p1Sm_smooth_chart hz)).model.O 1)
        (hs : x ∈ (XS).smoothLvl 1),
        IsScFredholm (derivOpAt hgs hx hs) ∧ scIndex (derivOpAt hgs hx hs) = 6 :=
  p1SmF_props_shift hA G δ h0 hmono hδ (p1Sm_smooth_chart hz)
    (p1SmRChart_isOpen_O hA δ h0 hmono hr _ _ _) (p1SmR_zero_mem hz) fun _ hv => p1SmR_dom hrS hv

include hδ hrS in
/-- **Memoir Proposition 4.7 on the smooth chart** (p. 102): the section `(p, ξ) ↦ s2F ξ` of
`O_sm × F₀` is sc-smooth and regularizing (`0 < δ₀`, `r ≤ s2RegRad A`). -/
theorem p1_h47_sm :
    Prop_4_7_section (p1BunData_sm hA δ h0 hmono (ΨS)).B
      (fun z => (p1BunData_sm hA δ h0 hmono (ΨS)).lift z (p1G_sm hA G δ h0 hmono hr hrR d z)) := by
  rw [p1_sec_sm]
  refine cp_prop_4_7_section_filled _ fun z => ?_
  by_cases hz : z ∈ (p1SmPoly hA δ h0 hmono hr).smoothSet
  · obtain ⟨_, h47, -⟩ := p1Sm_chart_props hA G δ h0 hmono hδ hrS hz
    exact ⟨_, p1SmRChart_isChart hA δ h0 hmono hr _ _ _, p1SmRChart_model_C hA δ h0 hmono hr _ _ _,
      p1SmRChart_isOpen_O hA δ h0 hmono hr _ _ _, _, h47, p1SmR_mem_source hz,
      p1BunK_rchart hA G δ h0 hmono hr _ _ _⟩
  · -- at any point: the product chart, in which the section reads `p1SmF`
    obtain ⟨-, h47, -⟩ := p1SmF_props hA G δ h0 hmono hδ
    have hsub : (p1SmChart hA δ h0 hmono hr z.1).model.O ⊆ p1SmDomF hA δ h0 hmono :=
      fun v hv => p1Sm_dom hrS hv
    exact ⟨_, p1SmChart_isChart hA δ h0 hmono hr z.1, p1SmChart_model_C hA δ h0 hmono hr _,
      p1SmChart_isOpen_O hA δ h0 hmono hr _, _,
      h47.of_subset (relOpen_of_isOpen (p1SmChart_isOpen_O hA δ h0 hmono hr z.1)).isScDomain hsub,
      mem_p1SmChart_source hA δ h0 hmono hr z, p1BunK_chart hA G δ h0 hmono hr _⟩

include hδ hrS in
/-- **Memoir Propositions 4.7, 4.23, 4.25 on the smooth chart** (pp. 102–121): `ChartProps` at
every smooth point of `O_sm`, in the re-centred product chart, where the section reads
`v ↦ p1SmF(v + e)` (`0 < δ₀`, `r ≤ s2RegRad A`). -/
theorem p1_hch_sm : ∀ x ∈ (ΨS).P.smoothSet,
    ChartProps (B := (p1BunData_sm hA δ h0 hmono (ΨS)).B)
      (fun z => (p1BunData_sm hA δ h0 hmono (ΨS)).lift z
        (p1G_sm hA G δ h0 hmono hr hrR d z)) x := by
  intro x hx
  rw [p1_sec_sm]
  obtain ⟨_, h47, h423, h425, -⟩ := p1Sm_chart_props hA G δ h0 hmono hδ hrS hx
  exact cp_chartProps_filled _ (p1SmRChart_isChart hA δ h0 hmono hr _ _ _)
    (p1SmRChart_model_C hA δ h0 hmono hr _ _ _) (p1SmRChart_isOpen_O hA δ h0 hmono hr _ _ _)
    (p1SmR_mem_source hx) (p1SmR_apply_self hx) h47 h423 h425
    (p1BunK_rchart hA G δ h0 hmono hr _ _ _)

include hδ hrS in
/-- **The filling index on the smooth chart is `6`** at every smooth point of `O_sm` (memoir
Theorem 4.6, p. 101: `2n(1 − g) + 2c₁(A) + 6g − 6 + 2k = 2 + 4 − 6 + 6`), for `0 < δ₀`,
`r ≤ s2RegRad A`. -/
theorem p1_hfi_sm : ∀ x ∈ (ΨS).P.smoothSet,
    Index46FFillerIndex (p1BunData_sm hA δ h0 hmono (ΨS)).B
      (fun z => (p1BunData_sm hA δ h0 hmono (ΨS)).lift z (p1G_sm hA G δ h0 hmono hr hrR d z)) x
      (6 : ℕ) := by
  intro x hx
  rw [p1_sec_sm]
  obtain ⟨hgs, -, -, -, -, hidx⟩ := p1Sm_chart_props hA G δ h0 hmono hδ hrS hx
  obtain ⟨hF, hi⟩ := hidx 0 (filled_zero_lvl (p1SmR_zero_mem hx)) (filled_zero_smooth _)
  exact cp_fillerIndex_filled _ (p1SmRChart_isChart hA δ h0 hmono hr _ _ _)
    (p1SmRChart_model_C hA δ h0 hmono hr _ _ _) (p1SmRChart_isOpen_O hA δ h0 hmono hr _ _ _)
    (p1SmR_mem_source hx) (p1SmR_apply_self hx) hgs (p1SmR_zero_mem hx) hF (hi.trans (by norm_num))
    (p1BunK_rchart hA G δ h0 hmono hr _ _ _)

/-! ### The zeros in the chart -/

omit hδ in
/-- The Cauchy–Riemann form of the object `Ψ_sm(z)` is that of `M_p ∘ ex_id(ξ)`. -/
lemma p1SmUnif_dbar (z : (ΨS).O) :
    ((ΨS).obj z).1.dbar jStd = sphere3.dbar jStd (p1SmU hA δ h0 hmono z.1 z.2.down.1) := rfl

omit hδ in
include hrS in
/-- **The zeros of the section, first direction**: if `M_p ∘ ex_id(ξ)` is holomorphic, then
`s2F ξ = 0` (`r ≤ s2RegRad A`). -/
theorem p1_hz0_sm_chart (z : (ΨS).O) (h : ((ΨS).obj z).1.dbar jStd = 0) :
    p1G_sm hA G δ h0 hmono hr hrR d z = 0 := by
  rw [p1SmUnif_dbar] at h
  obtain ⟨hc, hrep⟩ := p1H0Sec_spec hA δ h0 hmono z.2.down.1.1
  have hb : z.2.down.1.1 ∈ ball 0 (s2Rad jStd A) := by
    rw [mem_ball, dist_zero_right]
    exact lt_of_lt_of_le (lt_of_lt_of_le (mem_ball_zero_iff.1 z.2.down.2) hrS) (s2RegRad_le_rad A)
  have hex : sphere3.dbar jStd (p1Ex (p1H0Sec hA δ h0 hmono z.2.down.1.1)) = 0 := by
    set η := p1H0Sec hA δ h0 hmono z.2.down.1.1
    have hpt : ∀ y, sphere3.dbar jStd (p1Ex η) y = 0 := fun y => by
      have hy : ((p1MobAut z.1).d (p1Ex η y)).comp (sphere3.dbar jStd (p1Ex η) y) = 0 := by
        have h1 := congrFun h y
        rw [p1SmU_eq_ex, p1Sm_dbar_mob] at h1
        exact h1
      refine ContinuousLinearMap.ext fun v => ?_
      have hv := congrArg (fun L : E2 →L[ℝ] E2 => L v) hy
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at hv
      rw [← (p1MobAut z.1).dinv_d (p1Ex η y) (sphere3.dbar jStd (p1Ex η) y v), hv, map_zero,
        zero_apply]
    exact funext hpt
  have h0F := p1_s2F_eq_zero_of_hol hA G δ h0 hmono hc hb hrep hex
  exact Subtype.ext (ULift.ext _ _ h0F)

omit hδ in
include hrS in
/-- **The zeros of the section, second direction**: if `s2F ξ = 0` and the form `f_id(η)` is
continuous (`η` the continuous section of `ξ`), then `M_p ∘ ex_id(ξ)` is holomorphic
(`r ≤ s2RegRad A`).  The continuity is that of `f_id(η) = Γ⁻¹ ∂̄ ex_id(η)` along `u = id`, not
that of `∂̄` along `M_p ∘ ex_id(ξ)`. -/
theorem p1_hz1_sm_chart (z : (ΨS).O) (hg : p1G_sm hA G δ h0 hmono hr hrR d z = 0)
    (hcont : IsContForm ncMU (s2Fu jStd ncMU (p1H0Sec hA δ h0 hmono z.2.down.1.1))) :
    ((ΨS).obj z).1.dbar jStd = 0 := by
  rw [p1SmUnif_dbar]
  have hξ : ‖z.2.down.1‖ < s2Rad jStd A :=
    lt_of_lt_of_le (lt_of_lt_of_le (mem_ball_zero_iff.1 z.2.down.2) hrS) (s2RegRad_le_rad A)
  have h0F : s2F jStd hA G δ h0 hmono z.2.down.1.1 = 0 :=
    congrArg (fun v => (Subtype.val v).down) hg
  exact (p1Sm_dbar_zero_iff hA G δ h0 hmono z.1 hξ hcont).2 h0F

end Sm

/-! ## 4. Witness -/

/-- **The hypotheses on the smooth chart can be met**: an atlas with discs in the charts, glue
data, the weights `δ_n = n + 1` (`0 < δ₀`) and a radius `0 < r ≤ min (p1SmRad, s2RegRad A)`;
for these the conclusions `p1_h47_sm`, `p1_hch_sm`, `p1_hfi_sm` hold. -/
theorem p1_sm_witness :
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A) (G : GlueData A)
      (r : ℝ) (hr : 0 < r) (hrR : r ≤ p1SmRad hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono),
      0 < s2EtaW8 0 ∧ r ≤ s2RegRad A ∧
      Prop_4_7_section
        (p1BunData_sm hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono
          (p1SmUnif hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono hr hrR 1)).B
        (fun z => (p1BunData_sm hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono
          (p1SmUnif hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono hr hrR 1)).lift z
          (p1G_sm hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono hr hrR 1 z)) := by
  obtain ⟨A, hA⟩ := ncM_discsInCharts_atlas
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hδ : 0 < s2EtaW8 0 := by norm_num [s2EtaW8]
  set r := min (p1SmRad hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) (s2RegRad A)
  have hr : 0 < r := lt_min (p1SmRad_pos hA _ _ _) (s2RegRad_pos A)
  have hrR : r ≤ p1SmRad hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono := min_le_left _ _
  have hrS : r ≤ s2RegRad A := min_le_right _ _
  exact ⟨A, hA, G, r, hr, hrR, hδ, hrS,
    p1_h47_sm hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono hrR 1 hδ hrS⟩

end GWMemoir
