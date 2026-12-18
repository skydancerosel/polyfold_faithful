import GWMemoir.P1NSmInv20

/-!
# The inverse chart map `Ψ_sm → N_s`: from an ambient sc-smooth map to `P1nstInvLoc`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

The inverse is built in the chart coordinates `x = (ψ_{p₀}(p), ξ)` of `Ψ_sm` at `p₀`
(`p1nstX`), as a map `F` from an open set `O'` of `(ℝ²)³ ⊕ H₀` into `ℂ ⊕ E_{u₀}`, sc-smooth on
`O'` with values in `O = p1NO r`.  If `F` inverts `τ` on the points of `Ψ_sm` with `x ∈ O'`
(`P1nfiAmb`), then `z ↦ F(x(z))` is sc-smooth from `Ψ_sm` to `N_s` on the open set
`{z | p ∈ dom ψ_{p₀}, x(z) ∈ O'}` (`p1nfi_isScSmoothOn`), and **`p1nst_invLoc_of_amb`** gives
`P1nstInvLoc ΦN Φs` from such data at every point of the overlap.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Amb

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)
set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)
set_option quotPrecheck false in
local notation "EN" => (ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)

/-- The domain `{z | p ∈ dom ψ_{p₀}, x(z) ∈ O'}` of the inverse. -/
def p1nfiDom (p₀ : p1Conf3) (O' : Set (EX 0)) : Set (Φs).O :=
  {z | z.1 ∈ (chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).source ∧ p1nstX hr' hrR' h₂ p₀ z ∈ O'}

lemma isOpen_p1nfiDom (p₀ : p1Conf3) {O' : Set (EX 0)} (hO' : IsOpen O') :
    IsOpen (p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O') := by
  have hc : ContinuousOn (fun z : (Φs).O => p1nstX hr' hrR' h₂ p₀ z)
      {z : (Φs).O | z.1 ∈ (chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).source} := by
    refine ContinuousOn.prodMk ?_ ?_
    · refine (continuousOn_extChartAt (I := p1I3) p₀).comp continuous_fst.continuousOn ?_
      intro z hz
      rw [extChartAt_source]
      exact hz
    · exact (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)).continuousOn
  exact hc.isOpen_inter_preimage
    ((chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).open_source.preimage continuous_fst) hO'

open Classical in
/-- **The inverse** `z ↦ F(x(z))`, a point of `N_s` where `F(x(z)) ∈ O`. -/
def p1nfiG (q₀ : (ΦN).O) (p₀ : p1Conf3) (F : EX 0 → EN 0) (z : (Φs).O) : (ΦN).O :=
  if hz : F (p1nstX hr' hrR' h₂ p₀ z) ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r then
    ULift.up ⟨_, hz⟩ else q₀

lemma p1nfiG_val {q₀ : (ΦN).O} {p₀ : p1Conf3} {F : EX 0 → EN 0} {z : (Φs).O}
    (hz : F (p1nstX hr' hrR' h₂ p₀ z) ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) :
    (p1nfiG s h hS h1 hN hr' hrR' h₂ q₀ p₀ F z).down.1 = F (p1nstX hr' hrR' h₂ p₀ z) := by
  have e : p1nfiG s h hS h1 hN hr' hrR' h₂ q₀ p₀ F z =
      (ULift.up ⟨_, hz⟩ : ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)) := dif_pos hz
  rw [e]

/-- **The inverse is sc-smooth on its domain.** -/
theorem p1nfi_isScSmoothOn (q₀ : (ΦN).O) (p₀ : p1Conf3) {O' : Set (EX 0)} (hO' : IsOpen O')
    {F : EX 0 → EN 0} (hF : IsScSmooth (E := EX) (F := EN) O' F)
    (hFO : ∀ x ∈ O', F x ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) :
    (Φs).P.IsScSmoothOn (ΦN).P (p1nfiG s h hS h1 hN hr' hrR' h₂ q₀ p₀ F)
      (p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O') := by
  have hUo := isOpen_p1nfiDom hr' hrR' h₂ (haut := haut) p₀ hO'
  have hX : ContinuousOn (fun z : (Φs).O => p1nstX hr' hrR' h₂ p₀ z)
      (p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O') := by
    refine ContinuousOn.prodMk ?_ ?_
    · refine (continuousOn_extChartAt (I := p1I3) p₀).comp continuous_fst.continuousOn ?_
      intro z hz
      rw [extChartAt_source]
      exact hz.1
    · exact (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)).continuousOn
  have hcont : ContinuousOn (p1nfiG s h hS h1 hN hr' hrR' h₂ q₀ p₀ F)
      (p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O') := by
    have hind : Topology.IsInducing
        (fun z : ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) => z.down.1) :=
      Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine hind.continuousOn_iff.2 ?_
    exact ((hF 0).continuousOn_base.comp hX fun z hz => hz.2).congr fun z hz =>
      p1nfiG_val s h hS h1 hN hr' hrR' h₂ (hFO _ hz.2)
  refine MPolyfold.IsScSmoothOn.of_exists_charts hUo hcont fun x hx => ?_
  set φ₁ := manifoldChart p1I3 (Homeomorph.refl p1Conf3)
    (chartAt (ModelProd E2 (ModelProd E2 E2)) p₀)
  set φ₂ := saURetractChart (p1sm_isScRetract_ball hAs δs h0s hmonos r')
    ⟨0, Metric.mem_ball_self hr'⟩
  set φ := φ₁.prod φ₂
  set ψ := saURetractChart (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos)
  set V : Set (Φs).O := p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O' ∩ φ.source
  have hVo : IsOpen V := hUo.inter φ.isOpen_source
  have hVφ : V ⊆ φ.source := inter_subset_right
  have hφ : (Φs).P.IsChart φ :=
    (isChart_manifoldChart_chartAt _ p₀).prod
      ((saUPolyR (p1sm_isScRetract_ball hAs δs h0s hmonos r')
        ⟨0, Metric.mem_ball_self hr'⟩).isChart_of_mem (mem_singleton _))
  have hψ : (ΦN).P.IsChart ψ := (ΦN).P.isChart_of_mem (mem_singleton _)
  refine ⟨φ, ψ, V, hφ, hψ, hVo, ⟨hx, hx.1, trivial⟩, fun p hp => ⟨hp.1, hp.2⟩,
    fun _ _ => mem_univ _, ?_⟩
  obtain ⟨W, hW, hWeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hO : IsOpen φ.model.O := by
    change IsOpen (φ₁.model.O ×ˢ φ₂.model.O)
    exact ((chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).isOpen_extend_target (I := p1I3)).prod
      Metric.isOpen_ball
  have hSo : IsOpen (φ '' V) := by rw [hWeq]; exact hO.inter hW
  have hC : φ.model.C = univ := by
    change φ₁.model.C ×ˢ φ₂.model.C = univ
    exact univ_prod_univ
  have hR : IsRelOpenInQuadrant φ.model.E univ (φ '' V) :=
    ⟨isPartialQuadrant_univ _, φ '' V, hSo, (inter_univ _).symm⟩
  have hφa : ∀ p : (Φs).O, φ p = p1nstX hr' hrR' h₂ p₀ p := fun _ => rfl
  have himg : φ '' V ⊆ O' := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1.2
  rw [hC]
  refine (isScSmoothRetractMap_iff_exists hR.isScRetract).2
    ⟨fun _ _ => (p1nfiG s h hS h1 hN hr' hrR' h₂ q₀ p₀ F _).down.2, ScRetraction.id hR,
      image_id _, ?_⟩
  refine IsScSmooth.congr hR.isScDomain ?_ (hF.of_subset hR.isScDomain himg)
  rintro _ ⟨p, hp, rfl⟩
  change F (φ p) = ψ (p1nfiG s h hS h1 hN hr' hrR' h₂ q₀ p₀ F (φ.symm (φ p)))
  rw [φ.symm_apply_apply (hVφ hp)]
  change F (φ p) = (p1nfiG s h hS h1 hN hr' hrR' h₂ q₀ p₀ F p).down.1
  exact (p1nfiG_val s h hS h1 hN hr' hrR' h₂ (hFO _ hp.1.2)).symm

/-- **Ambient data of the inverse at `q₀`**: an open set `O'` of chart coordinates at
`p₀ = p(τ(q₀))` containing `x(τ(q₀))` and an sc-smooth `F : O' → O` with `F(x(z)) ↦ z` under
`τ` for the points `z` with `x(z) ∈ O'`. -/
def P1nfiAmb (q₀ : (ΦN).O) : Prop :=
  ∃ (O' : Set (EX 0)) (F : EX 0 → EN 0), IsOpen O' ∧
    p1nstX hr' hrR' h₂ (p1nstTau (ΦN) (Φs) q₀).1 (p1nstTau (ΦN) (Φs) q₀) ∈ O' ∧
    IsScSmooth (E := EX) (F := EN) O' F ∧
    ∃ hFO : ∀ x ∈ O', F x ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r,
      ∀ z : (Φs).O, z.1 ∈ (chartAt (ModelProd E2 (ModelProd E2 E2))
          (p1nstTau (ΦN) (Φs) q₀).1).source →
        ∀ hz : p1nstX hr' hrR' h₂ (p1nstTau (ΦN) (Φs) q₀).1 z ∈ O',
        (ULift.up ⟨_, hFO _ hz⟩ : (ΦN).O) ∈ p1nstV (ΦN) (Φs) ∧
          p1nstTau (ΦN) (Φs) (ULift.up ⟨_, hFO _ hz⟩ : (ΦN).O) = z

/-- **`P1nstInvLoc` from ambient data at every point of the overlap.** -/
theorem p1nst_invLoc_of_amb
    (H : ∀ q₀ ∈ p1nstV (ΦN) (Φs), P1nfiAmb s h hS h1 hN hr' hrR' h₂ q₀) :
    P1nstInvLoc (ΦN) (Φs) := by
  intro q₀ hq₀
  obtain ⟨O', F, hO', hx₀, hF, hFO, hinv⟩ := H q₀ hq₀
  set p₀ := (p1nstTau (ΦN) (Φs) q₀).1
  refine ⟨p1nfiDom hr' hrR' h₂ (haut := haut) p₀ O',
    isOpen_p1nfiDom hr' hrR' h₂ (haut := haut) p₀ hO',
    ⟨mem_chart_source _ p₀, hx₀⟩, p1nfiG s h hS h1 hN hr' hrR' h₂ q₀ p₀ F,
    p1nfi_isScSmoothOn s h hS h1 hN hr' hrR' h₂ q₀ p₀ hO' hF hFO, fun z hz => ?_⟩
  have e : p1nfiG s h hS h1 hN hr' hrR' h₂ q₀ p₀ F z = ULift.up ⟨_, hFO _ hz.2⟩ :=
    ULift.ext _ _ (Subtype.ext (p1nfiG_val s h hS h1 hN hr' hrR' h₂ (hFO _ hz.2)))
  rw [e]
  exact hinv z hz.1 hz.2

end Amb

end GWMemoir
