import GWMemoir.TorusFibre
import GWMemoir.TorusModelCharts
import GWMemoir.Index46FMain

/-!
# The Cauchy–Riemann section on `Z_{0,3}(T^{2n})`: Propositions 4.7, 4.23, 4.25

Memoir Theorem 1.12 (p. 9) for the flat torus `T^{2n} = E/Λ` and `A = 0`, `g = 0`, `k = 3`:
the model functor `F = ∂̄_J` of `Z_{0,3}(T^{2n})` satisfies `CRProps`.

* `chartProps_of_shift`: the chart data of Propositions 4.7, 4.23, 4.25 for a section whose
  principal part, in a strong bundle chart with `R = id` and `C = E₀`, is `v ↦ T₀(v + e)` with `T`
  sc-Fredholm and `e` smooth.
* `fillerIndex_of_shift`: in the same chart, a filling with `Dg(0) = T₀`, of index `ind T`.
* `cpSec`, `cp_prop_4_7_section`, `cp_chartProps`, `cp_fillerIndex`: the section
  `q ↦ (q, (0, k(q)))` of the pulled-back bundle `f*(E₀ ◁ F) → O` of `TorusBundle.lean`, through
  the pulled-back charts (2021 Proposition 2.6.8).
* `fillerIndex_sigmaSection`, `index_4_6_of_pieces`: filling indices on `⊔ K_λ → ⊔ O_λ` and
  `Index_4_6` from those of the pieces.
* `tChart`: the descended chart `[b] ↦ b − e` of `E₀ / Λ'` on a ball of radius `r/2`;
  `torusCR`: `[ξ] ↦ Dξ`, `D = ∂̄_{J₀}` (constant on `Λ'`-classes).
* `torusCR_prop_4_7`, `torusCR_chartProps`, `torusCR_fillerIndex`: Propositions 4.7, 4.23, 4.25
  and the filling index `dim E` for `[ξ] ↦ ([ξ], (0, Dξ))`.
* `torus_dbarPiece_eq`: the piece of the model functor `F = ∂̄_J` of `Z_{0,3}(T^{2n})` is that
  section; `torus_crProps`: **`CRProps`** on `Z_{0,3}(T^{2n})`.
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold

universe u

/-! ### 1. Chart data for a shifted linear principal part -/

section Shift

open Polyfold.StrongRetr Polyfold.StrongBundle

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **Propositions 4.7, 4.23, 4.25 in a chart where the section reads `v ↦ T₀(v + e)`**
(memoir pp. 102–121): `A = 0`, `H = E₀`, `B' = ker T`, the filling the principal part itself. -/
theorem chartProps_of_shift {c : StrongBundleChart PX P} (hc : B.IsChart c) {x₀ : X}
    (hx : x₀ ∈ c.φ.source) (hx0 : c.φ x₀ = 0) (h0 : (0 : c.φ.model.E 0) ∈ c.U)
    (hUo : IsOpen c.U) (hR : ∀ p, c.R p = p) (hC : c.φ.model.C = univ)
    (T : ScOperator c.φ.model.E c.F) (hT : IsScFredholm T) {e : c.φ.model.E 0}
    (he : e ∈ c.φ.model.E.smooth) (hprinc : ∀ v ∈ c.U, c.principal f v = T 0 (v + e)) :
    ChartProps (B := B) f x₀ := by
  classical
  have hdom : IsScDomain c.φ.model.E c.U := c.relOpen.isScDomain
  have hmem := scOperator_mem T
  have hcd := scOperator_contDiff T
  have hf := ncMap_isScSmooth_of hmem hcd
  have hg := ncMap_isScSmooth_shift he hmem hcd
  have hgU : IsScSmooth c.U (ncMap_shift (T 0) e) := hg.of_subset hdom (subset_univ _)
  have hfill : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f)
      (ncMap_shift (T 0) e) := by
    have h := isFilling2021_of_R_eq_self c.relOpen c.isRetraction hR h0 hgU
    obtain ⟨hr, hgerm⟩ := isFilling2021_iff.1 h
    exact isFilling2021_iff.2 ⟨hr, hgerm.congr c.relOpen c.isRetraction h0
      (fun v hv => (hprinc v (mem_U_of_mem_O c.isRetraction hv)).symm) fun _ _ => rfl⟩
  have h47u : Prop_4_7 univ (ncMap_shift (T 0) e) :=
    ncMap_prop_4_7_shift he hmem hcd (prop_4_7_scOperator T isOpen_univ hT.isRegularizing)
  have h47 : Prop_4_7 c.U (ncMap_shift (T 0) e) := h47u.of_subset hdom (subset_univ _)
  have h423 : Prop_4_23 c.U (ncMap_shift (T 0) e) ⊥ ⊤ h47.1 :=
    (ncMap_prop_4_23_shift he hmem hcd hf (prop_4_23_scOperator T isOpen_univ hT) hg).of_subset
      hdom (subset_univ _) hg
  have h425 : Prop_4_25 c.U (ncMap_shift (T 0) e) ⊥ ⊤ :=
    (ncMap_prop_4_25_shift he hmem hcd).of_subset hdom (subset_univ _) hg.isSc1
  obtain ⟨s⟩ := id hT
  have := s.finite_K
  have hbot : FiniteDimensional ℝ (⊥ : Submodule ℝ (c.φ.model.E 0)) := inferInstance
  refine ⟨c, hc, hx, hx0, h0, hUo, ncMap_shift (T 0) e, hfill, ⊥, ⊤, h47, h423, h425,
    c.φ.model.E.isScSplitting_bot_top, hbot, s.K, s.X, s.splitE, this, bot_le, le_top, ?_, ?_⟩
  · have h0l : (0 : c.φ.model.E 1) ∈ c.φ.model.E.lvlSet c.U 1 := by
      change c.φ.model.E.toBase 1 0 ∈ c.U; rw [map_zero]; exact h0
    have key : scDeriv c.U (ncMap_shift (T 0) e) (0 : c.φ.model.E 1) = T 0 :=
      (scDeriv_eqOn_of_subset hdom (subset_univ _) hg.isSc1 h0l).trans
        ((ncMap_scDeriv_shift he hmem hcd 0).trans (scDeriv_scOperator T isOpen_univ (mem_univ _)))
    change LinearMap.ker ((scDeriv c.U (ncMap_shift (T 0) e) (0 : c.φ.model.E 1) :
      c.φ.model.E 0 →L[ℝ] c.F 0) : c.φ.model.E 0 →ₗ[ℝ] c.F 0) ≤ s.K
    rw [key, s.ker_eq]
  · rw [hC, interior_univ]; exact mem_univ _

/-- **The filling index in a chart where the section reads `v ↦ T₀(v + e)`** (2021 Definition
6.2.1 through a filling): the filling is the principal part, `Dg(0) = T₀`, of index `ind T`. -/
theorem fillerIndex_of_shift {c : StrongBundleChart PX P} (hc : B.IsChart c) {x₀ : X}
    (hx : x₀ ∈ c.φ.source) (hx0 : c.φ x₀ = 0) (h0 : (0 : c.φ.model.E 0) ∈ c.U)
    (hR : ∀ p, c.R p = p) (T : ScOperator c.φ.model.E c.F) (hT : IsScFredholm T)
    {e : c.φ.model.E 0} (he : e ∈ c.φ.model.E.smooth)
    (hprinc : ∀ v ∈ c.U, c.principal f v = T 0 (v + e)) :
    Index46FFillerIndex B f x₀ (scIndex T) := by
  have hdom : IsScDomain c.φ.model.E c.U := c.relOpen.isScDomain
  have hmem := scOperator_mem T
  have hcd := scOperator_contDiff T
  have hg := ncMap_isScSmooth_shift he hmem hcd
  have hgU : IsScSmooth c.U (ncMap_shift (T 0) e) := hg.of_subset hdom (subset_univ _)
  have hfill : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f)
      (ncMap_shift (T 0) e) := by
    have h := isFilling2021_of_R_eq_self c.relOpen c.isRetraction hR h0 hgU
    obtain ⟨hr, hgerm⟩ := isFilling2021_iff.1 h
    exact isFilling2021_iff.2 ⟨hr, hgerm.congr c.relOpen c.isRetraction h0
      (fun v hv => (hprinc v (mem_U_of_mem_O c.isRetraction hv)).symm) fun _ _ => rfl⟩
  have h0l : (0 : c.φ.model.E 1) ∈ c.φ.model.E.lvlSet c.U 1 := by
    change c.φ.model.E.toBase 1 0 ∈ c.U; rw [map_zero]; exact h0
  have key : scDeriv c.U (ncMap_shift (T 0) e) (0 : c.φ.model.E 1) = T 0 :=
    (scDeriv_eqOn_of_subset hdom (subset_univ _) hg.isSc1 h0l).trans
      ((ncMap_scDeriv_shift he hmem hcd 0).trans (scDeriv_scOperator T isOpen_univ (mem_univ _)))
  refine ⟨c, hc, hx, hx0, h0, ncMap_shift (T 0) e, hfill, hgU, ?_⟩
  rw [key, scIndex_eq_fredholmIndex]
  exact ⟨(isScFredholm_iff.1 hT).1, rfl⟩

end Shift

/-! ### 2. Sections `q ↦ (q, (0, k(q)))` of the pulled-back bundle -/

section ConstPullSec

open Polyfold.StrongRetr Polyfold.StrongBundle

variable {C : GroupoidalCategory.{1}} (Ψ : C.Uniformizer) (E F : ScBanach)

/-- The section `q ↦ (q, (0, k(q)))` of `f*(E₀ ◁ F) → O`. -/
def cpSec (k : Ψ.O → F 0) : Ψ.O → cpK Ψ E F := fun z => ⟨(z, (lmPt, k z)), rfl⟩

variable {Ψ E F}

/-- The pulled-back chart data through a chart `ψ` of `O` whose model is open in `C`
(2021 Proposition 2.6.8): the chart of `E₀ ◁ F` is the identity, `r_Z = id`. -/
def cpChartData (ψ : MChart Ψ.O) (hψ : Ψ.P.IsChart ψ)
    (hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O) :
    PullbackChartData (LocalBundle.basePolyfold (relOpen_of_isOpen (E := E) isOpen_univ)
      (lmPt (E := E))) (LocalBundle.proj (U := (univ : Set (E 0))) (F := F)) Ψ.P (cpF Ψ E) where
  c := LocalBundle.chart (relOpen_of_isOpen isOpen_univ) lmPt
  ψ := ψ
  isChart := hψ
  mapsTo _ _ := mem_univ _
  RZ := ScRetraction.id hO
  RZ_retract := image_id _
  smooth := by
    have hsm := (cp_isScSmoothMap_f Ψ E).smooth ψ
      (LocalBundle.chart (F := F) (relOpen_of_isOpen (E := E) isOpen_univ) lmPt).φ hψ
      (LocalBundle.chart (F := F) (relOpen_of_isOpen (E := E) isOpen_univ) lmPt).isChart
      ψ.source ψ.isOpen_source (fun z hz => ⟨mem_univ _, hz⟩) (fun _ _ => mem_univ _)
    rwa [ψ.image_source] at hsm

variable {ψ : MChart Ψ.O} (hψ : Ψ.P.IsChart ψ)
  (hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O)

theorem cpChartData_mem (q₀ : cpK Ψ E F) :
    (cpChartData (E := E) (F := F) ψ hψ hO).toChart q₀ ∈ (cpB Ψ E F).atlas.charts :=
  ⟨cpChartData ψ hψ hO, q₀, mem_singleton _, rfl⟩

theorem cpChartData_isChart (q₀ : cpK Ψ E F) :
    (cpB Ψ E F).IsChart ((cpChartData (E := E) (F := F) ψ hψ hO).toChart q₀) :=
  (cpB Ψ E F).isChart_of_mem (cpChartData_mem hψ hO q₀)

theorem cpChartData_principal (q₀ : cpK Ψ E F) (k : Ψ.O → F 0) (v : ψ.model.E 0) :
    ((cpChartData (E := E) (F := F) ψ hψ hO).toChart q₀).principal (cpSec Ψ E F k) v =
      k (ψ.symm v) := rfl

include hψ in
/-- **Propositions 4.7, 4.23, 4.25 for `q ↦ (q, (0, k(q)))`** at `x₀`, from a chart `ψ` of `O`
centred at `x₀`, with `C = E₀` and open model, in which `k` reads `v ↦ T₀(v + e)`. -/
theorem cp_chartProps (k : Ψ.O → F 0) (hC : ψ.model.C = univ) (hOo : IsOpen ψ.model.O)
    {x₀ : Ψ.O} (hx : x₀ ∈ ψ.source) (hx0 : ψ x₀ = 0) (T : ScOperator ψ.model.E F)
    (hT : IsScFredholm T) {e : ψ.model.E 0} (he : e ∈ ψ.model.E.smooth)
    (hk : ∀ v ∈ ψ.model.O, k (ψ.symm v) = T 0 (v + e)) :
    ChartProps (B := cpB Ψ E F) (cpSec Ψ E F k) x₀ := by
  have hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O := by
    rw [hC]; exact relOpen_of_isOpen hOo
  have h0 : (0 : ψ.model.E 0) ∈ ψ.model.O := by
    rw [← ψ.image_source]; exact ⟨x₀, hx, hx0⟩
  exact chartProps_of_shift (c := (cpChartData ψ hψ hO).toChart (cpSec Ψ E F k x₀))
    (cpChartData_isChart hψ hO _) hx hx0 h0 hOo (fun _ => rfl) hC T hT he fun v hv => hk v hv

include hψ in
/-- The filling index of `q ↦ (q, (0, k(q)))` at `x₀`, in a chart as in `cp_chartProps`. -/
theorem cp_fillerIndex (k : Ψ.O → F 0) (hC : ψ.model.C = univ) (hOo : IsOpen ψ.model.O)
    {x₀ : Ψ.O} (hx : x₀ ∈ ψ.source) (hx0 : ψ x₀ = 0) (T : ScOperator ψ.model.E F)
    (hT : IsScFredholm T) {e : ψ.model.E 0} (he : e ∈ ψ.model.E.smooth)
    (hk : ∀ v ∈ ψ.model.O, k (ψ.symm v) = T 0 (v + e)) :
    Index46FFillerIndex (cpB Ψ E F) (cpSec Ψ E F k) x₀ (scIndex T) := by
  have hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O := by
    rw [hC]; exact relOpen_of_isOpen hOo
  have h0 : (0 : ψ.model.E 0) ∈ ψ.model.O := by
    rw [← ψ.image_source]; exact ⟨x₀, hx, hx0⟩
  exact fillerIndex_of_shift (c := (cpChartData ψ hψ hO).toChart (cpSec Ψ E F k x₀))
    (cpChartData_isChart hψ hO _) hx hx0 h0 (fun _ => rfl) T hT he fun v hv => hk v hv

omit hψ in
/-- **Memoir Proposition 4.7 for `q ↦ (q, (0, k(q)))`** (p. 102): sc-smooth and regularizing,
when around every point there is a chart of `O` with `C = E₀` and open model in which `k` reads
`v ↦ T₀(v + e)`, `T` sc-Fredholm and `e` smooth. -/
theorem cp_prop_4_7_section (k : Ψ.O → F 0)
    (hch : ∀ z, ∃ (ψ : MChart Ψ.O) (_ : Ψ.P.IsChart ψ) (_ : ψ.model.C = univ)
      (_ : IsOpen ψ.model.O) (T : ScOperator ψ.model.E F) (e : ψ.model.E 0),
      IsScFredholm T ∧ e ∈ ψ.model.E.smooth ∧ z ∈ ψ.source ∧
        ∀ v ∈ ψ.model.O, k (ψ.symm v) = T 0 (v + e)) :
    Prop_4_7_section (cpB Ψ E F) (cpSec Ψ E F k) := by
  classical
  have hkc : Continuous k := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨ψ, hψ, -, -, T, e, -, -, hz, hk⟩ := hch z
    have h1 : ContinuousAt (fun y => T 0 (ψ y + e)) z :=
      ((T 0).continuous.comp (continuous_add_const e)).continuousAt.comp
        (ψ.continuousOn_toFun.continuousAt (ψ.isOpen_source.mem_nhds hz))
    refine h1.congr ?_
    filter_upwards [ψ.isOpen_source.mem_nhds hz] with y hy
    have hyO : ψ y ∈ ψ.model.O := by rw [← ψ.image_source]; exact mem_image_of_mem ψ hy
    rw [← hk _ hyO, ψ.symm_apply_apply hy]
  refine ⟨⟨fun _ => rfl, MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ
    ((continuous_id.prodMk (continuous_const.prodMk hkc)).subtype_mk _).continuousOn
    fun z _ => ?_⟩, fun m x _ hfx => ?_⟩
  · obtain ⟨ψ, hψ, hC, hOo, T, e, hT, he, hz, hk⟩ := hch z
    have hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O := by
      rw [hC]; exact relOpen_of_isOpen hOo
    set d := cpChartData (E := E) (F := F) ψ hψ hO
    set q₀ := cpSec Ψ E F k z
    refine ⟨ψ, (d.toChart q₀).toMChart (cpB Ψ E F).continuous, ψ.source, hψ,
      (cpB Ψ E F).isChart_toMChart (cpChartData_mem hψ hO q₀), ψ.isOpen_source, hz,
      fun y hy => ⟨mem_univ _, hy⟩, fun y hy => hy, ?_⟩
    rw [ψ.image_source]
    have hmem := scOperator_mem T
    have hcd := scOperator_contDiff T
    have hg := ncMap_isScSmooth_shift he hmem hcd
    have h2 : IsScSmoothRetractMap ψ.model.E ψ.model.C ψ.model.O F univ univ
        (ncMap_shift (T 0) e) :=
      (isScSmoothRetractMap_iff_exists ψ.model.isScRetract).2
        ⟨mapsTo_univ _ _, ScRetraction.id hO, image_id _,
          hg.of_subset hO.isScDomain (subset_univ _)⟩
    have h3 := IsScSmoothRetractMap.scPair (isScSmoothRetractMap_id (C := ψ.model.C)
      ψ.model.O) h2 (O' := (d.toChart q₀).K) (C' := ψ.model.C ×ˢ univ) fun w hw =>
        ⟨(w, T 0 (w + e)), ⟨hw, mem_univ _⟩, rfl⟩
    refine h3.congr fun w hw => ?_
    refine Prod.ext ?_ ?_
    · exact (ψ.apply_symm_apply hw).symm
    · exact (hk w hw).symm
  · obtain ⟨ψ, hψ, hC, hOo, T, e, hT, he, hz, hk⟩ := hch x
    have hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O := by
      rw [hC]; exact relOpen_of_isOpen hOo
    have h := hfx _ (cpChartData_mem (E := E) (F := F) hψ hO (cpSec Ψ E F k x))
      (show (cpSec Ψ E F k x).1.1 ∈ ψ.source from hz)
    have hxO : ψ x ∈ ψ.model.O := by rw [← ψ.image_source]; exact mem_image_of_mem ψ hz
    have hkx : k x = T 0 (ψ x + e) := by rw [← hk _ hxO, ψ.symm_apply_apply hz]
    have h2 : T 0 (ψ x + e) ∈ range (F.toBase (m + 1)) := by rw [← hkx]; exact h.2
    obtain ⟨y, hy⟩ := hT.isRegularizing (m + 1) _ h2
    obtain ⟨y', hy'⟩ := (ScScale.mem_smooth_iff _).1 he (m + 1)
    rw [Ψ.P.mem_levelSet_iff hψ hz]
    exact ⟨y - y', by rw [map_sub, hy, hy', add_sub_cancel_right]⟩

end ConstPullSec

/-! ### 2a. Filling indices on a disjoint union and on the model -/

section SigmaIndex

open Polyfold.StrongBundle

variable {ι : Type*} {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, ParacompactSpace (X i)] {PX : ∀ i, MPolyfold (X i)}
  {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
  [∀ i, ParacompactSpace (Y i)] {p : ∀ i, Y i → X i}
  [∀ i x, AddCommGroup (p i ⁻¹' {x})] [∀ i x, Module ℝ (p i ⁻¹' {x})]
  {B : ∀ i, StrongBundle (PX i) (p i)}

/-- A filling index of a piece `g_i` at `x` is a filling index of `sigmaSection g` at `(i, x)`,
in the pushed chart. -/
theorem fillerIndex_sigmaSection (g : ∀ i, X i → Y i) {i : ι} {x : X i} {d : ℤ}
    (h : Index46FFillerIndex (B i) (g i) x d) :
    Index46FFillerIndex (StrongBundle.sigma B) (sigmaSection g) (⟨i, x⟩ : Σ i, X i) d := by
  obtain ⟨c, hc, hxV, hφ0, h0, g', hfill, hgs, hF⟩ := h
  refine ⟨c.sigmaPush (B i).continuous, isChart_sigmaPush hc, ⟨x, hxV, rfl⟩, ?_, h0, g', ?_,
    hgs, hF⟩
  · change MPolyfold.sigmaChart i c.φ ⟨i, x⟩ = 0
    rw [MPolyfold.sigmaChart_apply]; exact hφ0
  · change IsFilling2021 c.relOpen c.isRetraction h0
      ((c.sigmaPush (B i).continuous).principal (sigmaSection g)) g'
    rw [principal_sigmaPush]; exact hfill

end SigmaIndex

section ModelIndex

open Polyfold.StrongPolyfoldBundle GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q} {k' : ℕ} {δ' : ℝ}

variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel om m k δ C}
  {ιV : FibreRepresentation om m k δ L V.toBanachFunctor J k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

/-- **Memoir Theorem 4.6 from the filling indices of the pieces** (p. 101): if every piece
`F_λ` has a filling of index `d` at every smooth point of `O_λ`, then `Index_4_6 o d` for the
orientation on the model functor. -/
theorem index_4_6_of_pieces {h : CRProps Fb h339 ιV hd c} {d : ℕ}
    (hch : ∀ i, ∀ x ∈ (c.Ψ i).1.base.P.smoothSet,
      Index46FFillerIndex (c.Ψ i).1.B (dbarPiece Fb h339 ιV hd c i) x d)
    (a : SectionRep (gwBundle hTF hLF Fb h339 c))
    (ha : a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1) :
    ∀ x ∈ a.S.A.X.PObj.smoothSet, Index46FFillerIndex a.S.A.B a.F x d := by
  subst ha
  change ∀ x₀ ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet,
    Index46FFillerIndex ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).B
      (dbarFunctor Fb h339 ιV hd c) x₀ d
  rw [eq_sigmaSection_pieces (p := fun i => (c.Ψ i).1.p) (dbarFunctor Fb h339 ιV hd c)
    (isSection_modelSection (ofProposition_3_39 Fb h339) c.Ψ (ιV.dbar hd))]
  rintro ⟨i, x⟩ hx
  exact fillerIndex_sigmaSection (B := fun i => (c.Ψ i).1.B) _
    (hch i x ((MPolyfold.mem_smoothSet_sigma_iff (fun i => (c.Ψ i).1.base.P) x).1 hx))

end ModelIndex

/-! ### 3. Charts of `E₀ / Λ'` and the section `[ξ] ↦ Dξ` -/

section TorusCharts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
  [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q} (J : AlmostComplexStructure E Q)
  (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

local notation "E₀" => secSc A δ h0 hmono

/-- The chart `x ↦ x − e` of `E₀` (`MChart.recentre`). -/
abbrev tEChart (e : (E₀) 0) (he : e ∈ (E₀).smooth) : MChart (TorusE A δ h0 hmono) :=
  (saURetractChart (isScRetract_univ (E₀)) ⟨0, trivial⟩).recentre
    (TrivialBundle.univPres _) (TrivialBundle.univ_eq_univPres _) e he

variable {A δ h0 hmono}

lemma tEChart_isChart (e : (E₀) 0) (he : e ∈ (E₀).smooth) :
    (torusEPoly A δ h0 hmono).IsChart (tEChart A δ h0 hmono e he) :=
  MChart.recentre_isChart _ _ _ _ _
    ((torusEPoly A δ h0 hmono).isChart_of_mem (mem_singleton _))

lemma mem_tEChart_source (e : (E₀) 0) (he : e ∈ (E₀).smooth) (b : TorusE A δ h0 hmono) :
    b ∈ (tEChart A δ h0 hmono e he).source :=
  ⟨mem_univ _, fun i => i.elim0⟩

variable (A δ h0 hmono) in
/-- The separation radius of `Λ'` (`torusLat_sep`). -/
def tR : ℝ := (torusLat_sep L A δ h0 hmono).choose

lemma tR_pos : 0 < tR L A δ h0 hmono := (torusLat_sep L A δ h0 hmono).choose_spec.1

variable (A δ h0 hmono) in
/-- The ball of radius `r/2` around `a`, on which `E₀ → E₀ / Λ'` is injective. -/
def tV (a : TorusE A δ h0 hmono) : Set (TorusE A δ h0 hmono) :=
  {b | dist b.down.1 a.down.1 < tR L A δ h0 hmono / 2}

lemma tV_isOpen (a : TorusE A δ h0 hmono) : IsOpen (tV L A δ h0 hmono a) := by
  have hval : Continuous fun a : TorusE A δ h0 hmono => a.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  exact isOpen_lt (continuous_dist.comp (hval.prodMk continuous_const)) continuous_const

lemma mem_tV_self (a : TorusE A δ h0 hmono) : a ∈ tV L A δ h0 hmono a := by
  change dist a.down.1 a.down.1 < _
  rw [dist_self]; exact half_pos (tR_pos L)

lemma tV_injOn (a : TorusE A δ h0 hmono) : InjOn (torusP L A δ h0 hmono) (tV L A δ h0 hmono a) := by
  intro b hb b' hb' h
  have hsep := (torusLat_sep L A δ h0 hmono).choose_spec.2
  have hm := (torusP_eq_iff L A δ h0 hmono b b').1 h
  have hlt : ‖-b.down.1 + b'.down.1‖ < tR L A δ h0 hmono := by
    rw [neg_add_eq_sub, ← dist_eq_norm]
    have h1 : dist b'.down.1 a.down.1 < tR L A δ h0 hmono / 2 := hb'
    have h2 : dist b.down.1 a.down.1 < tR L A δ h0 hmono / 2 := hb
    calc dist b'.down.1 b.down.1 ≤ dist b'.down.1 a.down.1 + dist a.down.1 b.down.1 :=
          dist_triangle _ _ _
      _ < tR L A δ h0 hmono / 2 + tR L A δ h0 hmono / 2 := by
          rw [dist_comm a.down.1]; exact add_lt_add h1 h2
      _ = tR L A δ h0 hmono := add_halves _
  have h0' : -b.down.1 + b'.down.1 = 0 := by
    by_contra hne
    exact absurd (hsep _ hm hne) (not_le.2 hlt)
  have : b.down.1 = b'.down.1 := by
    rw [neg_add_eq_sub, sub_eq_zero] at h0'; exact h0'.symm
  exact ULift.ext _ _ (Subtype.ext this)

variable (A δ h0 hmono) in
/-- **The descended chart of `E₀ / Λ'` at `[a]`**: `[b] ↦ b − e` for `b` in the ball of radius
`r/2` around `a` (2021 Chapter 9, `descChart`). -/
abbrev tChart (a : TorusE A δ h0 hmono) (e : (E₀) 0) (he : e ∈ (E₀).smooth) :
    MChart (ULift.{1} (TorusX L A δ h0 hmono)) :=
  MPolyfold.descChart (torusP L A δ h0 hmono) (torusP_isDescentMap L A δ h0 hmono).isOpenMap
    (torusP_isDescentMap L A δ h0 hmono).continuous (tEChart A δ h0 hmono e he)
    (fun b _ => mem_tEChart_source e he b) (tV_isOpen L a) (tV_injOn L a)

lemma tChart_isChart (a : TorusE A δ h0 hmono) (e : (E₀) 0) (he : e ∈ (E₀).smooth) :
    (torusPoly L A δ h0 hmono).IsChart (tChart L A δ h0 hmono a e he) := by
  have : Nonempty (TorusE A δ h0 hmono) := ⟨a⟩
  exact MPolyfold.isChart_descChart (torusP_isDescentMap L A δ h0 hmono) (tEChart_isChart e he) _
    (tV_isOpen L a) (tV_injOn L a)

lemma tChart_model_C (a : TorusE A δ h0 hmono) (e : (E₀) 0) (he : e ∈ (E₀).smooth) :
    (tChart L A δ h0 hmono a e he).model.C = univ :=
  ia_partialQuadrantAtWith_eq (TrivialBundle.univ_eq_univPres _) e

lemma tChart_model_O (a : TorusE A δ h0 hmono) (e : (E₀) 0) (he : e ∈ (E₀).smooth) :
    (tChart L A δ h0 hmono a e he).model.O =
      ((fun w : (E₀) 0 => w + e) ⁻¹' Metric.ball a.down.1 (tR L A δ h0 hmono / 2) :
        Set ((E₀) 0)) := by
  ext (w : (E₀) 0)
  constructor
  · rintro ⟨b, hb, rfl⟩
    change (b.down.1 - e) + e ∈ Metric.ball a.down.1 (tR L A δ h0 hmono / 2)
    rw [sub_add_cancel]; exact hb
  · intro hw
    refine ⟨ULift.up ⟨w + e, trivial⟩, hw, ?_⟩
    change (w + e) - e = w
    rw [add_sub_cancel_right]

lemma tChart_isOpen_O (a : TorusE A δ h0 hmono) (e : (E₀) 0) (he : e ∈ (E₀).smooth) :
    IsOpen (tChart L A δ h0 hmono a e he).model.O := by
  rw [tChart_model_O]
  exact Metric.isOpen_ball.preimage (continuous_id.add continuous_const :
    Continuous fun w : (E₀) 0 => w + e)

lemma tChart_symm (a : TorusE A δ h0 hmono) (e : (E₀) 0) (he : e ∈ (E₀).smooth)
    (w : (E₀) 0) :
    (tChart L A δ h0 hmono a e he).symm w = ULift.up (QuotientAddGroup.mk (w + e)) := by
  have h : (saURetractChart (isScRetract_univ (E₀)) ⟨0, trivial⟩).symm (w + e) =
      ULift.up ⟨w + e, trivial⟩ := dif_pos trivial
  change torusP L A δ h0 hmono ((saURetractChart (isScRetract_univ (E₀)) ⟨0, trivial⟩).symm
    (w + e)) = _
  rw [h]; rfl

lemma mem_tChart_source (a : TorusE A δ h0 hmono) (e : (E₀) 0) (he : e ∈ (E₀).smooth) :
    torusP L A δ h0 hmono a ∈ (tChart L A δ h0 hmono a e he).source :=
  ⟨a, mem_tV_self L a, rfl⟩

lemma tChart_apply_self (a : TorusE A δ h0 hmono) (e : (E₀) 0) (he : e ∈ (E₀).smooth) :
    tChart L A δ h0 hmono a e he (torusP L A δ h0 hmono a) = a.down.1 - e :=
  MPolyfold.descChart_apply_p _ _ _ _ _ (mem_tV_self L a)

variable (δ h0 hmono) in
/-- **`[ξ] ↦ Dξ` on `E₀ / Λ'`**: `D = ∂̄_{J₀}` vanishes on the constant sections. -/
def torusCR (z : ULift.{1} (TorusX L A δ h0 hmono)) : (fibSc J A δ h0 hmono) 0 :=
  QuotientAddGroup.lift (torusLat L A δ h0 hmono) (crSc J G δ h0 hmono 0).toLinearMap.toAddMonoidHom
    (by
      rintro _ ⟨l, -, rfl⟩
      exact crSc_cstSc0 J G δ h0 hmono l) z.down

lemma torusCR_mk (x : (E₀) 0) :
    torusCR L J G δ h0 hmono (ULift.up (QuotientAddGroup.mk x)) = crSc J G δ h0 hmono 0 x := rfl

lemma torusCR_tChart_symm (a : TorusE A δ h0 hmono) (e : (E₀) 0) (he : e ∈ (E₀).smooth)
    (w : (E₀) 0) :
    torusCR L J G δ h0 hmono ((tChart L A δ h0 hmono a e he).symm w) =
      crSc J G δ h0 hmono 0 (w + e) := by
  rw [tChart_symm]; rfl

end TorusCharts

/-! ### 4. Propositions 4.7, 4.23, 4.25 on `Z_{0,3}(T^{2n})` -/

section TorusCRProps

open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (J : AlmostComplexStructure E Q) (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ)

/-- `Ψ` as a uniformizer. -/
abbrev torusΨu := (torusΨ L hsq hskew A δ h0 hmono d).toUniformizer

local notation "ΨT" => torusΨu L hsq hskew A δ h0 hmono d
local notation "E₀" => secSc A δ h0 hmono
local notation "F₀" => fibSc J A δ h0 hmono

lemma zero_mem_secSc_smooth : (0 : (E₀) 0) ∈ (E₀).smooth :=
  (ScScale.mem_smooth_iff _).2 fun _ => ⟨0, map_zero _⟩

/-- **Memoir Proposition 4.7 on `Z_{0,3}(T^{2n})`** (p. 102): the section `[ξ] ↦ ([ξ], Dξ)` of
`O × F₀ → O`, `O = E₀ / Λ'`, is sc-smooth and regularizing, for `0 < δ₀`. -/
theorem torusCR_prop_4_7 (hδ : 0 < δ 0) :
    Prop_4_7_section (cpB (ΨT) (E₀) (F₀)) (cpSec (ΨT) (E₀) (F₀) (torusCR L J G δ h0 hmono)) := by
  refine cp_prop_4_7_section _ fun z => ?_
  obtain ⟨a, rfl⟩ := (torusP_isDescentMap L A δ h0 hmono).surjective z
  exact ⟨tChart L A δ h0 hmono a 0 (zero_mem_secSc_smooth A δ h0 hmono),
    tChart_isChart L a 0 _, tChart_model_C L a 0 _, tChart_isOpen_O L a 0 _,
    crSc J G δ h0 hmono, 0, crSc_isScFredholm_uncond J G δ h0 hmono hδ,
    zero_mem_secSc_smooth A δ h0 hmono, mem_tChart_source L a 0 _,
    fun v _ => torusCR_tChart_symm L J G a 0 _ v⟩

/-- **Memoir Propositions 4.7, 4.23, 4.25 on `Z_{0,3}(T^{2n})`** (pp. 102–121): `ChartProps` at
every smooth point of `O = E₀ / Λ'`, in the descended chart `[b] ↦ b − a` centred at `[a]`, where
the section reads `v ↦ D(v + a)`; for `0 < δ₀`. -/
theorem torusCR_chartProps (hδ : 0 < δ 0) (x₀ : (ΨT).O) (hx : x₀ ∈ (ΨT).P.smoothSet) :
    ChartProps (B := cpB (ΨT) (E₀) (F₀)) (cpSec (ΨT) (E₀) (F₀) (torusCR L J G δ h0 hmono)) x₀ := by
  obtain ⟨a, rfl⟩ := (torusP_isDescentMap L A δ h0 hmono).surjective x₀
  have hz := zero_mem_secSc_smooth A δ h0 hmono
  have ha : a.down.1 ∈ (E₀).smooth := by
    have h := (MPolyfold.mem_smoothSet_iff (tChart_isChart L a 0 hz)
      (mem_tChart_source L a 0 hz)).1 hx
    rw [tChart_apply_self, sub_zero] at h
    exact h
  exact cp_chartProps (tChart_isChart L a _ ha) _ (tChart_model_C L a _ ha)
    (tChart_isOpen_O L a _ ha) (mem_tChart_source L a _ ha)
    ((tChart_apply_self L a _ ha).trans (sub_self _)) (crSc J G δ h0 hmono)
    (crSc_isScFredholm_uncond J G δ h0 hmono hδ) ha
    fun v _ => torusCR_tChart_symm L J G a _ ha v

/-- **The filling index on `Z_{0,3}(T^{2n})` is `dim E`** at every smooth point of `O = E₀ / Λ'`
(memoir Theorem 4.6, p. 101, with `g = 0`, `A = 0`, `k = 3`), for `0 < δ₀`. -/
theorem torusCR_fillerIndex (hδ : 0 < δ 0) (x₀ : (ΨT).O) (hx : x₀ ∈ (ΨT).P.smoothSet) :
    Index46FFillerIndex (cpB (ΨT) (E₀) (F₀)) (cpSec (ΨT) (E₀) (F₀) (torusCR L J G δ h0 hmono)) x₀
      (Module.finrank ℝ E) := by
  obtain ⟨a, rfl⟩ := (torusP_isDescentMap L A δ h0 hmono).surjective x₀
  have hz := zero_mem_secSc_smooth A δ h0 hmono
  have ha : a.down.1 ∈ (E₀).smooth := by
    have h := (MPolyfold.mem_smoothSet_iff (tChart_isChart L a 0 hz)
      (mem_tChart_source L a 0 hz)).1 hx
    rw [tChart_apply_self, sub_zero] at h
    exact h
  have h : Index46FFillerIndex (cpB (ΨT) (E₀) (F₀))
      (cpSec (ΨT) (E₀) (F₀) (torusCR L J G δ h0 hmono)) (torusP L A δ h0 hmono a)
      _ :=
    cp_fillerIndex (tChart_isChart L a _ ha) _ (tChart_model_C L a _ ha)
    (tChart_isOpen_O L a _ ha) (mem_tChart_source L a _ ha)
    ((tChart_apply_self L a _ ha).trans (sub_self _)) (crSc J G δ h0 hmono)
    (crSc_isScFredholm_uncond J G δ h0 hmono hδ) ha
    fun v _ => torusCR_tChart_symm L J G a _ ha v
  have hi : scIndex (crSc J G δ h0 hmono) = (Module.finrank ℝ E : ℤ) :=
    scIndex_crSc J G δ h0 hmono hδ
  convert h using 1
  exact hi.symm

end TorusCRProps

/-! ### 5. The model functor `F = ∂̄_J` of `Z_{0,3}(T^{2n})` and `CRProps` -/

section TorusPiece

open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)

local notation "J'" => torusJ L J₀ hsq

/-- **The pieces of the model functor `F = ∂̄_J`** (memoir p. 101): on `O = E₀ / Λ'` the piece
is `[ξ] ↦ ([ξ], (0, Dξ))`, `D = ∂̄_{J₀}` read on `S²`. -/
theorem torus_dbarPiece_eq (i) :
    dbarPiece (torusFb L hsq hskew J' A δ h0 hmono d)
      (torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d)
      (torusFibRep L hsq hskew A δ h0 hmono d k' δ') (torusFibRep_dbarInDom G k' δ')
      (torusCover L hsq hskew J' A δ h0 hmono d) i =
    cpSec (torusΨu L hsq hskew A δ h0 hmono d) (secSc A δ h0 hmono) (fibSc J' A δ h0 hmono)
      (torusCR L J' G δ h0 hmono) := by
  refine funext fun z => ?_
  have hP := modelP_modelSection (ofProposition_3_39 (torusFb L hsq hskew J' A δ h0 hmono d)
      (torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d))
      (torusCover L hsq hskew J' A δ h0 hmono d).Ψ
      ((torusFibRep L hsq hskew A δ h0 hmono d k' δ').dbar (torusFibRep_dbarInDom G k' δ')) ⟨i, z⟩
  have hfst := congrArg Sigma.fst hP
  have hmk := mk_sigmaLift (Y := fun j => ((torusCover L hsq hskew J' A δ h0 hmono d).Ψ j).1.K) i
    (modelSection (ofProposition_3_39 (torusFb L hsq hskew J' A δ h0 hmono d)
      (torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d))
      (torusCover L hsq hskew J' A δ h0 hmono d).Ψ
      ((torusFibRep L hsq hskew A δ h0 hmono d k' δ').dbar (torusFibRep_dbarInDom G k' δ')) ⟨i, z⟩)
    hfst
  set D := torusD L hsq hskew J' A δ h0 hmono d
  set σ := (torusFibRep L hsq hskew A δ h0 hmono d k' δ').dbar (torusFibRep_dbarInDom G k' δ')
  set k := dbarPiece (torusFb L hsq hskew J' A δ h0 hmono d)
      (torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d)
      (torusFibRep L hsq hskew A δ h0 hmono d k' δ') (torusFibRep_dbarInDom G k' δ')
      (torusCover L hsq hskew J' A δ h0 hmono d) i z with hk
  have hp : D.p k = z := by
    have h := hP
    rw [← hmk] at h
    exact eq_of_heq (Sigma.mk.inj h).2
  have hobj := bundleModelObj_modelSection (ofProposition_3_39
      (torusFb L hsq hskew J' A δ h0 hmono d)
      (torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d))
      (torusCover L hsq hskew J' A δ h0 hmono d).Ψ σ ⟨i, z⟩
  rw [← hmk] at hobj
  have hι : D.ι k = ((show ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))) from
      σ ((torusΨu L hsq hskew A δ h0 hmono d).obj z)) : cpFF (fibSc J' A δ h0 hmono)) :=
    congrArg (gwIsoBun_ev (torusΨ_surj L hsq hskew A δ h0 hmono d) D.rep) hobj
  have hσ : ∀ z : (torusΨu L hsq hskew A δ h0 hmono d).O,
      ((show ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))) from
        σ ((torusΨu L hsq hskew A δ h0 hmono d).obj z)) : cpFF (fibSc J' A δ h0 hmono)).down =
        torusCR L J' G δ h0 hmono z := by
    rintro ⟨z⟩
    induction z using QuotientAddGroup.induction_on with | H x => ?_
    exact torusFibRep_dbar G k' δ' x
  have key : k = cpSec (torusΨu L hsq hskew A δ h0 hmono d) (secSc A δ h0 hmono)
      (fibSc J' A δ h0 hmono) (torusCR L J' G δ h0 hmono) z :=
    D.ext (hp.trans rfl) (hι.trans (ULift.ext _ _ (hσ z)))
  exact key

/-- **`CRProps` on `Z_{0,3}(T^{2n})`** (memoir Propositions 4.7, 4.23, 4.25, pp. 102–121, for
`T^{2n}`, `A = 0`, `k = 3`): the model functor `F = ∂̄_J` is sc-smooth and regularizing, and at
every smooth point of the model it has the chart data of `ChartProps`; for `0 < δ₀`. -/
theorem torus_crProps (hδ : 0 < δ 0) :
    CRProps (torusFb L hsq hskew J' A δ h0 hmono d)
      (torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d)
      (torusFibRep L hsq hskew A δ h0 hmono d k' δ') (torusFibRep_dbarInDom G k' δ')
      (torusCover L hsq hskew J' A δ h0 hmono d) :=
  crProps_of_pieces
    (fun i => by
      rw [torus_dbarPiece_eq]
      exact torusCR_prop_4_7 L hsq hskew J' A G δ h0 hmono d hδ)
    (fun i x hx => by
      rw [torus_dbarPiece_eq]
      exact torusCR_chartProps L hsq hskew J' A G δ h0 hmono d hδ x hx)

end TorusPiece

end GWMemoir
