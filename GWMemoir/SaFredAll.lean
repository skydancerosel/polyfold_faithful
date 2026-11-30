import GWMemoir.SaFredGerm

/-!
# The sc-Fredholm germ of the Cauchy–Riemann section on the slice `a = 0`

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.4, 3.1.11 and 3.1.16
(pp. 91–97), and HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
Proposition 4.8 (p. 104), on the strong bundle `K → O` of `GWMemoir.SaFredBundle`, at the smooth
points `x₀ = (0, η₀)` of `O` (every `(0, η)` lies in `O`, since `π_0 = 1`).

* **`isScFredholmGerm2021_of_conj`**: the germ of Definition 3.1.11 from a filling `g` in a chart
  centred at `x₀`, an sc⁺-section `s` on the chart with `s(0) = g(0)`, and a conjugation of
  `g − s` to a basic germ on `U ∩ V` for an open `V ∋ 0` (the chart is shrunk to a
  neighbourhood of `0` on which the conjugation is defined, as in
  `isScFredholmGerm2021_of_prop_4_8`, where `s` is the constant `g(0)`).
* The chart of `K → O` re-centred at `e = (0, η₀)` (`saCentred`, `StrongBundleChart.recentre`):
  its domain `U_e` (`saUe`) is `U` again (`saUe_eq`), its strong bundle retraction (`saRe`) is
  `R_e(u, h) = (r(u + e) − e, ρ_{u₁}h)`, and the principal part of the section (`saPe`) is
  `v ↦ fGlue(v + e)` on `O − e` (`saPe_apply`).
* **`saCentred_isFilledVersion`**: `v ↦ fGlue(v + e)` is a filled version of the section in the
  re-centred chart.  Conditions (1) and (2) are the conditions at `e` of
  `memoir_proposition_4_8_filled_std` (`saFLvl_fGlue_of_mem_saO`, `mem_saO_of_rho`), translated;
  for condition (3), `ρ` at the base point is `ρ_0 = 1` and `Dr_e(0)` is injective
  (**`saRe_scDeriv_r_injective`**): `r_e` keeps the first coordinate and is the identity on
  the line `0 ⊕ H^{3,δ₀}_c`, since `π_0 = 1`.
* The sc⁺-section `s(v) = fGlue(v₁, η₀) = T_{v₁}η₀` (**`saPlusSec`**, sc-smooth into `fibScN¹`
  by Proposition 1.2.2 of the book, since `η₀` is smooth): `fGlue(v + e) − s(v) = T_{v₁}v₂ =
  fGlue(v)`, so `g − s` is conjugated near `0` to a basic germ by
  `memoir_proposition_4_8_glue_std`.
* **`saSec_isScFredholmGerm2021_of_fst_eq_zero`**: the Cauchy–Riemann section is an sc-Fredholm
  germ at every smooth point `(0, η₀)` of `O`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

/-! ## 1. The germ from a conjugation of `g − s` -/

section Bundle

open Polyfold.StrongBundle

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **The sc-Fredholm germ from an sc⁺-section** (book Definition 3.1.11 = 3.6.3, 2021 pp. 96,
135, with the 2021 filling): in a strong bundle chart `c` centred at a smooth point `x₀`, a
filling `g` of the principal part of `f`, a map `s : E₀ → F₁` which is sc-smooth into `F¹` on
`U` with `s(0) = g(0)`, and a conjugation of `g − s` to a basic germ on `U ∩ V` for an open
`V ∋ 0` give `IsScFredholmGerm2021 f x₀`, in the chart shrunk to a neighbourhood of `0` on which
the conjugation is defined. -/
theorem isScFredholmGerm2021_of_conj {c : StrongBundleChart PX P} (hc : B.IsChart c)
    {x₀ : X} (hxs : x₀ ∈ PX.smoothSet) (hxV : x₀ ∈ c.φ.source) (hφ0 : c.φ x₀ = 0)
    (h0 : (0 : c.φ.model.E 0) ∈ c.U) {g : c.φ.model.E 0 → c.F 0}
    (hfill : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f) g)
    {s : c.φ.model.E 0 → c.F 1} (hs : IsScSmooth (E := c.φ.model.E) (F := c.F.shift) c.U s)
    (hs0 : c.F.toBase 1 (s 0) = g 0) {V : Set (c.φ.model.E 0)} (hVo : IsOpen V)
    (h0V : (0 : c.φ.model.E 0) ∈ V)
    (hconj : IsConjugateToBasicGerm (c.U ∩ V) fun u => g u - c.F.toBase 1 (s u)) :
    B.IsScFredholmGerm2021 f x₀ := by
  -- the open set `W = V ∩ O'` with `U ∩ r⁻¹(V) = U ∩ O'`
  have hrcont : ContinuousOn (r c.R) c.U :=
    (c.isRetraction.baseRetraction c.relOpen).isSc1.isSc0.continuousOn_base
  obtain ⟨O', hO'o, hO'⟩ := (continuousOn_iff'.1 hrcont) V hVo
  have h0O : (0 : c.φ.model.E 0) ∈ r c.R '' c.U := zero_mem_O_of_chart hxV hφ0
  have hr0 : r c.R 0 = 0 := r_eq_self c.isRetraction h0O
  set W : Set (c.φ.model.E 0) := V ∩ O' with hWdef
  have hW : IsOpen W := hVo.inter hO'o
  have hmaps : MapsTo (r c.R) (c.U ∩ W) W := by
    rintro y ⟨hyU, hyV, hyO'⟩
    have hry : r c.R y ∈ V := by
      have : y ∈ r c.R ⁻¹' V ∩ c.U := by rw [hO']; exact ⟨hyO', hyU⟩
      exact this.1
    have hrU : r c.R y ∈ c.U := r_mem c.isRetraction hyU
    refine ⟨hry, ?_⟩
    have : r c.R y ∈ r c.R ⁻¹' V ∩ c.U := ⟨by
      change r c.R (r c.R y) ∈ V
      rw [r_r c.isRetraction hyU]; exact hry, hrU⟩
    rw [hO'] at this
    exact this.1
  have h0W : (0 : c.φ.model.E 0) ∈ W := by
    refine ⟨h0V, ?_⟩
    have : (0 : c.φ.model.E 0) ∈ r c.R ⁻¹' V ∩ c.U := ⟨by
      change r c.R 0 ∈ V
      rw [hr0]; exact h0V, h0⟩
    rw [hO'] at this
    exact this.1
  -- the shrunk chart
  set c' := c.shrink hW hmaps
  have h0' : (0 : c'.φ.model.E 0) ∈ c'.U := ⟨h0, h0W⟩
  have hsub : c'.U ⊆ c.U := inter_subset_left
  have hxV' : x₀ ∈ c'.φ.source := ⟨hxV, by
    change c.φ x₀ ∈ W
    rw [hφ0]; exact h0W⟩
  -- the sc⁺-section on the shrunk chart
  have hsm1 : IsScSmooth (E := c'.φ.model.E) (F := c.F.shift) c'.U s :=
    hs.of_subset c'.relOpen.isScDomain hsub
  have hplus : IsScPlusGerm (F := c.F) c'.φ.model.C c'.U s :=
    ⟨ScNbhdGerm.ofSet c'.relOpen.relOpen h0', fun _ hu => hu,
      hsm1.isScSmoothGerm c'.isQuadrantLike c'.relOpen.relOpen h0'⟩
  -- the conjugation on `U ∩ W ⊆ U ∩ V`
  have hUV : IsRelOpenInQuadrant c.φ.model.E c.φ.model.C (c.U ∩ V) := c.relOpen.inter_isOpen hVo
  have hconj' : IsConjugateToBasicGerm c'.U (fun u => g u - c.F.toBase 1 (s u)) :=
    hconj.of_subset hUV ⟨h0, h0V⟩ c'.relOpen (fun _ hu => ⟨hu.1, hu.2.1⟩) h0'
  refine ⟨hxs, c', hc.shrink hW hmaps, hxV', hφ0, h0', g, s, ?_, hplus, hs0, hconj'⟩
  exact (hfill.isFillingGerm.of_subset c.relOpen c.isRetraction c'.relOpen c'.isRetraction hsub
    h0 h0').isFilling2021 (zero_mem_O_of_chart hxV' hφ0)

end Bundle

/-- When the partial quadrant `C` is the whole space, the neighbourhood `G(e)` of
`StrongBundleChart.recentre` is the whole space: every coordinate of the presentation is `0`. -/
lemma recentreNbhd_eq_univ_of {Z W : ScBanach} {n : ℕ}
    {T : ScIso Z ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (univ : Set (Z 0)) = T 0 ⁻¹' quadrant n W 0) (e : Z 0) : recentreNbhd T e = univ := by
  refine eq_univ_of_forall fun v i hi => absurd ?_ hi
  have h1 := coord_nonneg hT (mem_univ e) i
  have h2 := coord_nonneg hT (mem_univ (-e)) i
  rw [map_neg, Prod.fst_neg, Pi.neg_apply] at h2
  linarith

/-! ## 2. The re-centred chart at `(0, η₀)` -/

section Cauchy

open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FG" => fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "RHO" => saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PI" => saProj J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "OO" => saO J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => saBU J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "RR" => saR J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "BB" => saBundle J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "CC" => saChart J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SS" => saSec J hsm G δ h0 hmono hA hδ hδ0 hG

/-- `(b, w) ↦ (b, 0)` from `ℂ ⊕ H^{3,δ₀}_c` to its shift. -/
def saLinA1 : ScOperator (linFamDom SE) (linFamDom SE).shift where
  lvl m := (ContinuousLinearMap.inl ℝ ℂ (SE (m + 1))).comp (ContinuousLinearMap.fst ℝ ℂ (SE m))
  incl_comm m _ := Prod.ext rfl (map_zero ((SE).incl (m + 1)))

lemma toBase_saLinA1 (v : (linFamDom SE) 0) :
    (linFamDom SE).toBase 1 (saLinA1 J hsm G δ h0 hmono hA hδ hδ0 hG 0 v) = (v.1, 0) := by
  rw [linFamDom_toBase]
  exact Prod.ext rfl (map_zero _)

/-- The chart of `K → O` re-centred at a smooth `e` (for `e = (0, η₀)` below). -/
abbrev saCentred {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) :
    StrongBundleChart (saBase J hsm G δ h0 hmono hA hδ hδ0 hG)
      (saP J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  StrongBundleChart.recentre (CC) T hT e (he : e ∈ (CC).φ.model.E.smooth)

/-- The domain `U_e` of the re-centred chart, as a subset of `ℂ ⊕ H^{3,δ₀}_c`. -/
def saUe {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) : Set ((linFamDom SE) 0) :=
  (saCentred J hsm G δ h0 hmono hA hδ hδ0 hG hT he).U

/-- The strong bundle retraction `R_e(u, h) = (r(u + e) − e, ρ_{(u + e)₁}h)` of the re-centred
chart. -/
def saRe {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) : (linFamDom SE) 0 × SF 0 → (linFamDom SE) 0 × SF 0 :=
  (saCentred J hsm G δ h0 hmono hA hδ hδ0 hG hT he).R

set_option hygiene false in
/-- `U_e`, in the binders `hT`, `he` of the lemmas below. -/
local notation "UE" => saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he
set_option hygiene false in
/-- `R_e`, in the binders `hT`, `he` of the lemmas below. -/
local notation "RE" => saRe J hsm G δ h0 hmono hA hδ hδ0 hG hT he

/-- The partial quadrant `C_e` of the re-centred chart. -/
def saCe {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) : Set ((linFamDom SE) 0) :=
  (saCentred J hsm G δ h0 hmono hA hδ hδ0 hG hT he).φ.model.C

/-- The principal part of the section in the re-centred chart. -/
def saPe {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) : (linFamDom SE) 0 → SF 0 :=
  (saCentred J hsm G δ h0 hmono hA hδ hδ0 hG hT he).principal (SS)

lemma saUe_relOpen {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) :
    IsRelOpenInQuadrant (linFamDom SE) (saCe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) UE :=
  (saCentred J hsm G δ h0 hmono hA hδ hδ0 hG hT he).relOpen

lemma saRe_isStrongBundleRetraction {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) :
    IsStrongBundleRetraction (E := linFamDom SE) (F := SF) UE RE :=
  (saCentred J hsm G δ h0 hmono hA hδ hδ0 hG hT he).isRetraction

lemma mem_saUe_iff {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (he1 : e.1 = 0) (v : (linFamDom SE) 0) : v ∈ UE ↔ v ∈ UU := by
  have hGm : ∀ w, w ∈ recentreNbhd T e := fun w => by
    rw [recentreNbhd_eq_univ_of hT e]; exact mem_univ w
  have key : v + e ∈ UU ↔ v ∈ UU := by
    change ‖(v + e).1‖ < saA2 hG ↔ ‖v.1‖ < saA2 hG
    rw [Prod.fst_add, he1, add_zero]
  constructor
  · intro hv; exact key.1 hv.1.1
  · intro hv; exact ⟨⟨key.2 hv, hGm _⟩, hGm _⟩

lemma add_mem_of_mem_saUe {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) {v : (linFamDom SE) 0}
    (hv : v ∈ saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) : v + e ∈ UU :=
  hv.1.1

lemma saUe_eq {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (he1 : e.1 = 0) : UE = UU :=
  Set.ext fun v => mem_saUe_iff J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1 v

lemma zero_mem_saUe {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (he1 : e.1 = 0) : (0 : (linFamDom SE) 0) ∈ UE :=
  (mem_saUe_iff J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1 0).2
    (zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- The fibre part of the re-centred retraction: `ρ_e(u)k = ρ_{(u + e)₁}k`. -/
lemma saRe_ρ {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (u : (linFamDom SE) 0) (k : SF 0) :
    ρ (saRe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) u k = RHO 0 (u + e).1 k :=
  rfl

/-- The base part of the re-centred retraction: `r_e(u) + e = r(u + e)`. -/
lemma saRe_r_add {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (u : (linFamDom SE) 0) :
    r (saRe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) u + e = r RR (u + e) :=
  sub_add_cancel (r RR (u + e)) e

lemma saRe_ρ_r {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (u : (linFamDom SE) 0) (k : SF 0) :
    ρ RE (r RE u) k = RHO 0 (u + e).1 k := by
  rw [saRe_ρ, saRe_r_add]
  rfl

/-- The principal part of the section in the re-centred chart is `v ↦ fGlue(v + e)` on `O − e`. -/
lemma saPe_apply {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) {v : (linFamDom SE) 0} (hv : v + e ∈ OO) :
    saPe J hsm G δ h0 hmono hA hδ hδ0 hG hT he v = FG (v + e) :=
  saChart_principal J hsm G δ h0 hmono hA hδ hδ0 hG hv

/-- `r_e` is the identity on the line `0 ⊕ H^{3,δ₀}_c`: `π_0 = 1`. -/
lemma saRe_r_comp_saLinV {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (he1 : e.1 = 0) :
    r RE ∘ saLinV J hsm G δ h0 hmono hA hδ hδ0 hG 0 = saLinV J hsm G δ h0 hmono hA hδ hδ0 hG 0 := by
  funext p
  refine Prod.ext ?_ ?_
  · change (0 : ℂ) + e.1 - e.1 = 0
    exact add_sub_cancel_right _ _
  · change PI ((0 : ℂ) + e.1) (p.2 + e.2) - e.2 = p.2
    rw [he1, add_zero, saProj_zero, add_sub_cancel_right]

/-- `r_e` keeps the first coordinate. -/
lemma saLinA_comp_saRe_r {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) :
    saLinA J hsm G δ h0 hmono hA hδ hδ0 hG 0 ∘ r RE = saLinA J hsm G δ h0 hmono hA hδ hδ0 hG 0 := by
  funext p
  refine Prod.ext ?_ rfl
  change p.1 + e.1 - e.1 = p.1
  exact add_sub_cancel_right _ _

/-- **`Dr_e(0)` is injective**: its first coordinate is the identity (`r_e` keeps `a`), and it
is the identity on `0 ⊕ H^{3,δ₀}_c` (`r_e` is the identity there). -/
theorem saRe_scDeriv_r_injective {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (he1 : e.1 = 0) (v : (linFamDom SE) 0)
    (hv : scDeriv UE (r RE) 0 v = 0) : v = 0 := by
  have hU := saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hR := saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hD : IsScDomain (linFamDom SE) UE := hU.isScDomain
  have hx : (0 : (linFamDom SE) 1) ∈ (linFamDom SE).lvlSet UE 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]
    exact zero_mem_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1
  have hr1 : IsSc1 UE (r RE) := (r_isScSmooth hU hR).isSc1
  -- the line `0 ⊕ H`
  have hVmaps : MapsTo (saLinV J hsm G δ h0 hmono hA hδ hδ0 hG 0) UE UE := fun p _ =>
    (mem_saUe_iff J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1 _).2
      (zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG)
  have hVid : ∀ h, scDeriv UE (r RE) 0 (saLinV J hsm G δ h0 hmono hA hδ hδ0 hG 0 h) =
      saLinV J hsm G δ h0 hmono hA hδ hδ0 hG 0 h := fun h => by
    have key := scDeriv_comp_apply' hU hU
      ((saLinV J hsm G δ h0 hmono hA hδ hδ0 hG).isScSmooth hD).isSc1 hr1 hVmaps hx h
    rw [ScOperator.levelMap_eq, map_zero,
      (saLinV J hsm G δ h0 hmono hA hδ hδ0 hG).scDeriv_eq hD hx,
      saRe_r_comp_saLinV J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1,
      (saLinV J hsm G δ h0 hmono hA hδ hδ0 hG).scDeriv_eq hD hx] at key
    exact key
  -- the first coordinate
  have hfst : ∀ h, (scDeriv UE (r RE) 0 h).1 = h.1 := fun h => by
    have key := scDeriv_comp_apply' hU (relOpen_of_isOpen (E := linFamDom SE) isOpen_univ) hr1
      ((saLinA J hsm G δ h0 hmono hA hδ hδ0 hG).isScSmooth (isScDomain_univ _)).isSc1
      (mapsTo_univ _ _) hx h
    rw [(saLinA J hsm G δ h0 hmono hA hδ hδ0 hG).scDeriv_eq (isScDomain_univ _) (mem_univ _),
      saLinA_comp_saRe_r J hsm G δ h0 hmono hA hδ hδ0 hG hT he,
      (saLinA J hsm G δ h0 hmono hA hδ hδ0 hG).scDeriv_eq hD hx] at key
    have k1 := congrArg Prod.fst key
    exact k1
  have h1 := hfst v
  rw [hv] at h1
  have ev : v = saLinV J hsm G δ h0 hmono hA hδ hδ0 hG 0 v := Prod.ext h1.symm rfl
  rw [ev, hVid] at hv
  rw [ev]
  exact hv

/-- **The filled version in the re-centred chart**: `v ↦ fGlue(v + e)` is sc-smooth on `U_e` and
fills the principal part of the Cauchy–Riemann section (Definition 3.1.4 of the book): (1) and
(2) are the conditions at `e` of `memoir_proposition_4_8_filled_std`, translated by `e`; for (3),
`ρ_e(0) = ρ_0 = 1` and `Dr_e(0)` is injective (`saRe_scDeriv_r_injective`), so both kernels
are `0`. -/
theorem saCentred_isFilledVersion {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (he1 : e.1 = 0) :
    IsFilledVersion (saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
      (saRe_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
      (zero_mem_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1)
      (saPe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) (fun v => FG (v + e)) := by
  have hU := saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hD : IsScDomain (linFamDom SE) UE := hU.isScDomain
  have hRR := saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG
  have hmaps : MapsTo (fun v : (linFamDom SE) 0 => v + e) UE UU := fun v hv =>
    add_mem_of_mem_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he hv
  have hFG : IsScSmooth UU (FG) :=
    (memoir_proposition_4_8_saBU_std J hsm G δ h0 hmono hA hδ hδ0 hG).1
  have hadd : IsScSmooth (E := linFamDom SE) (F := linFamDom SE) UE fun v => v + e :=
    isScSmooth_add_const he hD
  refine ⟨IsScSmooth.comp hD isScDomain_linFamU hFG hadd hmaps, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- (1)
    refine Eventually.of_forall fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := hx
    have hO : r RE u + e ∈ OO := by
      rw [saRe_r_add]
      exact ⟨u + e, hmaps hu, rfl⟩
    exact saPe_apply J hsm G δ h0 hmono hA hδ hδ0 hG hT he hO
  · -- (2)
    refine Eventually.of_forall fun y hy hρ => ?_
    rw [saRe_ρ_r] at hρ
    have hO := mem_saO_of_rho J hsm G δ h0 hmono hA hδ hδ0 hG (y + e) (hmaps hy) hρ.symm
    refine ⟨y, hy, ?_⟩
    have h2 := saRe_r_add J hsm G δ h0 hmono hA hδ hδ0 hG hT he y
    rw [r_eq_self hRR hO] at h2
    exact add_right_cancel h2
  · -- (3), sc¹
    refine (IsScSmooth.comp hD isScDomain_linFamU
      (isScSmooth_fGlue_sub_saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG) hadd hmaps).isSc1.congr
      fun y _ => ?_
    change FG (y + e) - RHO 0 (y + e).1 (FG (y + e)) = _
    rw [saRe_ρ_r]
  · -- (3), the kernels
    refine TrivialBundle.exists_kerEquiv_of_injective _ _ _
      (saRe_scDeriv_r_injective J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1) fun v hv => ?_
    change RHO 0 ((0 : (linFamDom SE) 0) + e).1 v = 0 at hv
    rwa [zero_add, he1, saFLvl_zero] at hv

lemma zero_mem_saUe_O {n : ℕ} {W : ScBanach}
    {T : ScIso (CC).φ.model.E ((ScBanach.const (Fin n → ℝ)).prod W)}
    (hT : (CC).φ.model.C = T 0 ⁻¹' quadrant n W 0) {e : (linFamDom SE) 0}
    (he : e ∈ (linFamDom SE).smooth) (he1 : e.1 = 0) : (0 : (linFamDom SE) 0) ∈ r RE '' UE := by
  have hRR := saR_isStrongBundleRetraction J hsm G δ h0 hmono hA hδ hδ0 hG
  have heO : e ∈ OO := by
    refine (mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG e).2 ⟨?_, ?_⟩
    · rw [he1, norm_zero]; exact saA2_pos hG
    · rw [he1]; exact saProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff _
  refine ⟨0, zero_mem_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he he1, ?_⟩
  have h2 := saRe_r_add J hsm G δ h0 hmono hA hδ hδ0 hG hT he 0
  rw [zero_add, r_eq_self hRR heO] at h2
  exact add_eq_right.1 h2

/-! ## 3. The sc⁺-section `s(v) = fGlue(v₁, η₀)` -/

/-- `s(v) = T_{v₁}η₀ ∈ fibScN₁`, the level-`1` map of `fGlue` at `(v₁, η₀)`, for a lift
`e₁ ∈ (ℂ ⊕ H^{3,δ₀}_c)₁` of `e = (0, η₀)`. -/
def saPlusSec (e₁ : (linFamDom SE) 1) (v : (linFamDom SE) 0) : SF 1 :=
  levelMap (FG) 1 (saLinA1 J hsm G δ h0 hmono hA hδ hδ0 hG 0 v + e₁)

lemma saPlusSec_mem {e : (linFamDom SE) 0} (he1 : e.1 = 0) {e₁ : (linFamDom SE) 1}
    (he₁ : (linFamDom SE).toBase 1 e₁ = e) (v : (linFamDom SE) 0) (hv : v ∈ UU) :
    saLinA1 J hsm G δ h0 hmono hA hδ hδ0 hG 0 v + e₁ ∈ (linFamDom SE).lvlSet UU 1 := by
  rw [ScBanach.mem_lvlSet, map_add, toBase_saLinA1, he₁]
  change ‖v.1 + e.1‖ < saA2 hG
  rw [he1, add_zero]
  exact hv

lemma toBase_saPlusSec {e : (linFamDom SE) 0} (he1 : e.1 = 0) {e₁ : (linFamDom SE) 1}
    (he₁ : (linFamDom SE).toBase 1 e₁ = e) (v : (linFamDom SE) 0) (hv : v ∈ UU) :
    (SF).toBase 1 (saPlusSec J hsm G δ h0 hmono hA hδ hδ0 hG e₁ v) = FG ((v.1, 0) + e) := by
  have hFG : IsScSmooth UU (FG) :=
    (memoir_proposition_4_8_saBU_std J hsm G δ h0 hmono hA hδ hδ0 hG).1
  rw [saPlusSec, hFG.isSc1.isSc0.toBase_levelMap
    (saPlusSec_mem J hsm G δ h0 hmono hA hδ hδ0 hG he1 he₁ v hv), map_add, toBase_saLinA1, he₁]

/-- **`s` is an sc⁺-section**: sc-smooth into `fibScN¹` on `U` (Proposition 1.2.2 of the book for
`fGlue`, composed with the sc-smooth `v ↦ (v₁, 0) + e₁` into `(ℂ ⊕ H^{3,δ₀}_c)¹`). -/
theorem isScSmooth_saPlusSec {e : (linFamDom SE) 0} (he : e ∈ (linFamDom SE).smooth)
    (he1 : e.1 = 0) {e₁ : (linFamDom SE) 1} (he₁ : (linFamDom SE).toBase 1 e₁ = e)
    {U : Set ((linFamDom SE) 0)} (hU : IsScDomain (linFamDom SE) U) (hUU : U ⊆ UU) :
    IsScSmooth (E := linFamDom SE) (F := (SF).shift) U
      (saPlusSec J hsm G δ h0 hmono hA hδ hδ0 hG e₁) := by
  have hFG : IsScSmooth UU (FG) :=
    (memoir_proposition_4_8_saBU_std J hsm G δ h0 hmono hA hδ hδ0 hG).1
  have hFG1 := hFG.shift isScDomain_linFamU
  have he₁s : e₁ ∈ (linFamDom SE).shift.smooth := mem_shift_smooth (by rw [he₁]; exact he)
  have hh : IsScSmooth (E := linFamDom SE) (F := (linFamDom SE).shift) U
      fun v => saLinA1 J hsm G δ h0 hmono hA hδ hδ0 hG 0 v + e₁ :=
    IsScSmooth.add hU ((saLinA1 J hsm G δ h0 hmono hA hδ hδ0 hG).isScSmooth hU)
      (isScSmooth_const_of_mem_smooth hU he₁s)
  exact IsScSmooth.comp hU isScDomain_linFamU.shift hFG1 hh fun v hv =>
    saPlusSec_mem J hsm G δ h0 hmono hA hδ hδ0 hG he1 he₁ v (hUU hv)

/-- `fGlue(v + e) − fGlue((v₁, 0) + e) = T_{v₁}v₂ = fGlue(v)`: `fGlue` is linear in `η` and
the first coordinate of `e` is `0`. -/
lemma fGlue_add_sub {e : (linFamDom SE) 0} (he1 : e.1 = 0) (v : (linFamDom SE) 0) :
    FG (v + e) - FG ((v.1, 0) + e) = FG v := by
  simp only [fGlue, linFamMap, Prod.fst_add, Prod.snd_add, he1, add_zero, zero_add]
  rw [← map_sub, add_sub_cancel_right]

/-! ## 4. The sc-Fredholm germ at `(0, η₀)` -/

/-- **The Cauchy–Riemann section is an sc-Fredholm germ at every smooth point `(0, η₀)` of `O`**
(Definition 3.1.11 of the book, with the 2021 filling): in the chart of `K → O` re-centred at
`e = (0, η₀)`, `v ↦ fGlue(v + e)` fills the section (`saCentred_isFilledVersion`), the
sc⁺-section is `s(v) = T_{v₁}η₀` (`saPlusSec`), and `fGlue(v + e) − s(v) = fGlue(v)` is
conjugated near `0` to a basic germ (`memoir_proposition_4_8_glue_std`). -/
theorem saSec_isScFredholmGerm2021_of_fst_eq_zero (x : OO)
    (hxs : x ∈ (saBase J hsm G δ h0 hmono hA hδ hδ0 hG).smoothSet)
    (hx1 : (x : (linFamDom SE) 0).1 = 0) : (BB).IsScFredholmGerm2021 (SS) x := by
  set e : (linFamDom SE) 0 := (x : (linFamDom SE) 0) with hedef
  have he : e ∈ (linFamDom SE).smooth :=
    (MPolyfold.mem_smoothSet_iff (isChart_retractChart _ _) (mem_univ _)).1 hxs
  obtain ⟨n, W, T, hT⟩ := (CC).relOpen.isPartialQuadrant
  have h0c := zero_mem_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he hx1
  have hcU := saUe_eq J hsm G δ h0 hmono hA hδ hδ0 hG hT he hx1
  have hcUo : IsOpen (saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he) := by
    rw [hcU]; exact isOpen_linFamU
  have hfill := (saCentred_isFilledVersion J hsm G δ h0 hmono hA hδ hδ0 hG hT he hx1).isFilling2021
    (zero_mem_saUe_O J hsm G δ h0 hmono hA hδ hδ0 hG hT he hx1)
  obtain ⟨e₁, he₁⟩ := (linFamDom SE).mem_smooth_iff.1 he 1
  have hs := isScSmooth_saPlusSec J hsm G δ h0 hmono hA hδ hδ0 hG he hx1 he₁
    (saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he).isScDomain hcU.subset
  have hιs : ∀ v ∈ saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he,
      (SF).toBase 1 (saPlusSec J hsm G δ h0 hmono hA hδ hδ0 hG e₁ v) = FG ((v.1, 0) + e) :=
    fun v hv => toBase_saPlusSec J hsm G δ h0 hmono hA hδ hδ0 hG hx1 he₁ v (hcU.subset hv)
  have hs0 : (SF).toBase 1 (saPlusSec J hsm G δ h0 hmono hA hδ hδ0 hG e₁ 0) = FG (0 + e) := by
    rw [hιs 0 h0c]
    rfl
  obtain ⟨-, V, hVo, h0V, hconjG⟩ := memoir_proposition_4_8_glue_std J hsm G δ h0 hmono hA hδ hδ0 hG
  have hsub := saBU_subset_glueU J hsm G δ h0 hmono hA hδ hδ0 hG
  have hFG0 : FG 0 = 0 := by
    change FG (0, 0) = 0
    rw [fGlue_zero, map_zero]
  have hconj : IsConjugateToBasicGerm (saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he ∩ V) fun u =>
      FG (u + e) - (SF).toBase 1 (saPlusSec J hsm G δ h0 hmono hA hδ hδ0 hG e₁ u) := by
    refine (hconjG.of_subset (relOpen_of_isOpen (isOpen_linFamU.inter hVo))
      ⟨hsub (zero_mem_saBU J hsm G δ h0 hmono hA hδ hδ0 hG), h0V⟩
      (relOpen_of_isOpen (hcUo.inter hVo)) (fun u hu => ⟨hsub (hcU.subset hu.1), hu.2⟩)
      ⟨h0c, h0V⟩).congr fun u hu => ?_
    rw [hιs u hu.1, fGlue_add_sub J hsm G δ h0 hmono hA hδ hδ0 hG hx1, hFG0, sub_zero]
  exact isScFredholmGerm2021_of_conj (c := saCentred J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
    ((isChart_saChart J hsm G δ h0 hmono hA hδ hδ0 hG).recentre T hT e he) hxs
    ((CC).φ.mem_recentre_source T hT e he (mem_univ x) rfl)
    ((CC).φ.recentre_apply_self T hT e he rfl) h0c hfill hs hs0 hVo h0V hconj

end Cauchy

end GWMemoir
