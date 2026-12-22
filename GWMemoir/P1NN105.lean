import GWMemoir.P1NN104

/-!
# The lift between two ghost-bubble charts near a point over `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 and
Lemmas 3.14–3.17 (transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

The parts of `GWMemoir.P1NN92`–`P1NN104` are put together.  The data are a target change `g`, the
moved stabilization point `χ⁻¹(Z(v x))`, and a base point `(0, x₀)` with its image `x′₀`, for which
`exp(η(x′₀)) = g ∘ exp(η(x₀)) ∘ (D₀ ⊔ id)`.

* **`p1ng1_lift_core`**: an sc-smooth map `F(a, x) = (a′, π_{a′} T̃(a, x))` near `(0, x₀)`, with
  `F(0, x₀) = (0, x′₀)`, values in the splicing core, and
  `⊕_{a′} exp(η(F)) = g ∘ ⊕_a exp(η) ∘ D` for `a ≠ 0`, `exp(η(F)) = g ∘ exp(η) ∘ (D ⊔ id)` over
  `a = 0`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Core

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGC : GlueCharts A) (hσD : P1NSigDisc A) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) (hs1 : ∀ j, A.s0 j = 1)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The inverse neck map on `V`**: for one height `h₁` and one set of hypotheses of the data of
Theorem 2.57 the parameter `P(q)` lies in the domain of the data for all `q ∈ V`; then the domain
map is `y(s + h₁, t) ↦ y(N₊(P(q), s + it + h₁))` on the neck, by `GWMemoir.p1ng1_dom_neck`. -/
def P1ng1NeckForm {X W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : ℂ × ℂ → ℂ)
    (Z : W → ℂ) (z₀ : ℂ) (ρ : ℝ) (κ₀ : W) (P : X → ℂ × W) (V : Set X) : Prop :=
  ∃ ρv ε h₁ M : ℝ, ∃ _ : p1ncLfHyp ε (Metric.ball κ₀ ρv) h₁ (p1nexB h Z)
      (p1ncLfKc z₀ ρ (p1nexK1 h) Z) (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
      (p1ncLfKc z₀ ρ (p1nexSm h) Z) M,
    ∀ q ∈ V, P q ∈ tr257_dom ε (Metric.ball κ₀ ρv) ∧ ‖sdnl_cZ (P q).1‖ < ρ / 4 ∧
      ‖Z (P q).2 - z₀‖ ≤ ρ / 4

lemma p1ng1Phi_supp {H : ℝ} (hH : H < 1) {y : S2} (hy : p1ng1Phi H y ≠ 0) :
    p1nsHt y ≤ (1 + H) / 2 := by
  by_contra h
  refine hy ?_
  change 1 - p1nsCut H ((1 + H) / 2) y = 0
  rw [p1nsCut_eq_one (by linarith) (not_le.1 h).le, sub_self]

include hδ0 in
/-- `s ↦ π_{a(s)} P(s)` is sc-smooth for sc-smooth `a`, `P` with `|a| < a₁`. -/
lemma p1ng1_proj_comp {S : ScBanach} {V : Set (S 0)} (hV : IsScDomain S V) {a : S 0 → ℂ}
    {P : S 0 → EU 0} (ha : IsScSmooth (F := ScBanach.const ℂ) V a) (hP : IsScSmooth V P)
    (hlt : ∀ s ∈ V, ‖a s‖ < saA1 hGC) :
    IsScSmooth V fun s => p1NProj hA δ h0 hmono hD hGC hσD hβ (a s) (P s) := by
  have h1 := p1NProj_isScSmooth hA δ h0 hmono hD hGC hσD hδ0 hβ
  have h2 : IsScSmooth (F := linFamDom EU) V (fun s => (a s, P s)) := ha.scPair hV hP
  have h4 : MapsTo (fun s => ((a s, P s) : (linFamDom EU) 0)) V (linFamU EU (saA1 hGC)) := by
    intro s hs
    exact hlt s hs
  have hU : IsScDomain (linFamDom EU) (linFamU EU (saA1 hGC)) := isScDomain_linFamU
  have h3 := IsScSmooth.comp hV hU h1 h2 h4
  exact IsScSmooth.congr hV (fun _ _ => rfl) h3

set_option maxHeartbeats 2000000 in
include hδ0 hδ hW hs1 in
/-- **The lift between two ghost-bubble charts near `(0, x₀)`.** -/
theorem p1ng1_lift_core {g : S2 → S2} (hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
    {O : Set E2} {Ge : E2 → E2} (hOo : IsOpen O) (hGes : ContDiff ℝ ∞ Ge)
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source)
    (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hD' : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    {h : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    (hh : ∀ x ∈ Metric.ball ((0 : ℂ), z₀) ρ, ContDiffAt ℝ ∞ h x)
    {Z : E2 → ℂ} (hZ : ContDiff ℝ ∞ Z) {Ux : Set (EU 0)} (hUx : IsOpen Ux) {v : EU 0 → E2}
    (hvc : ContinuousOn v Ux) (hvs : IsScSmooth (F := ScBanach.const E2) Ux v)
    {x₀ x₀' : EU 0} (hx₀ : x₀ ∈ Ux) (hZκ : Z (v x₀) = z₀)
    (hκ : ((0 : ℂ), v x₀) ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ))
    (hpt : ∀ x ∈ Ux, g (p1NPre p1NLoc (ηe x) (Sum.inl (nodeU_chart.symm (Z (v x))))) = pt 1)
    {N₁ N₂ : Set (EU 0)} (hN₁o : IsOpen N₁) (hN₂o : IsOpen N₂)
    (hadm₁ : ∀ x ∈ N₁, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    (hr₀ : x₀ ∈ N₁) (hr₀' : x₀' ∈ N₂)
    (hOg : ∀ y, φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) ∈ O)
    (hrel : ∀ y, p1NPre p1NLoc (ηe x₀') (Sum.inl y) =
      g (p1NPre p1NLoc (ηe x₀) (Sum.inl (p1Mob (p1nf4Cf h Z ((0 : ℂ), v x₀)) y))))
    (hrelg : ∀ y, p1NPre p1NLoc (ηe x₀') (Sum.inr y) = g (p1NPre p1NLoc (ηe x₀) (Sum.inr y)))
    (hmar : ∃ m : ℝ, 0 < m ∧ ∃ Hm : ℝ, Hm < 1 ∧ ∀ H : ℝ, Hm ≤ H → H < 1 → ∀ y : S2,
      4 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
        ((g (retr (p1ng1Kq hA δ h0 hmono hD (p1nf4Cf h Z) H
          ((((0 : ℂ), v x₀), x₀) : ((ScBanach.const (ℂ × E2)).prod EU) 0) y)) : S2) : E3)) :
    ∃ V : Set (((ScBanach.const ℂ).prod EU) 0), IsOpen V ∧ ((0 : ℂ), x₀) ∈ V ∧
      ∃ F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0,
        IsScSmooth V F ∧ F ((0 : ℂ), x₀) = ((0 : ℂ), x₀') ∧
        IsScSmooth (F := ScBanach.const (ℂ × E2)) V (p1nexPar Z v) ∧
        P1ng1NeckForm h Z z₀ ρ (v x₀) (p1nexPar Z v) V ∧
        ∀ q ∈ V, q.2 ∈ Ux ∧ ‖(F q).1‖ < saA1 hGC ∧ (F q).2 ∈ N₂ ∧
          (F q).1 = (p1nexPar Z v q).1 ∧
          p1nexPar Z v q ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ) ∧
          p1nexPar Z v q ∈ p1ng1LamG h Z z₀ ρ ∧
          p1NProj hA δ h0 hmono hD hGC hσD hβ (F q).1 (F q).2 = (F q).2 ∧
          sdnl_cZ q.1 = h (sdnl_cZ (F q).1, Z (v q.2)) ∧
          (q.1 = 0 ↔ (F q).1 = 0) ∧
          (q.1 = 0 → ∀ y,
            p1NPre p1NLoc (ηe (F q).2) (Sum.inl y) =
              g (p1NPre p1NLoc (ηe q.2) (Sum.inl (p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) y))) ∧
            p1NPre p1NLoc (ηe (F q).2) (Sum.inr y) = g (p1NPre p1NLoc (ηe q.2) (Sum.inr y))) ∧
          (q.1 ≠ 0 → ∀ y, p1NGl β (F q).1 (p1NPre p1NLoc (ηe (F q).2)) y =
            g (p1NGl β q.1 (p1NPre p1NLoc (ηe q.2))
              (p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) y))) := by
  have hGm : ContDiff ℝ ∞ (p1nexG Ge) := contDiff_p1nexG hGes
  have hs0X := hs1 (glNodeX A)
  have hs0Y := hs1 (glNodeY A)
  obtain ⟨b, hb, hB, hb₀⟩ := p1ng1_exists_bg hA δ h0 hmono hs0X hs0Y hδ
  have hb₀' : ∀ j : Fin 2, (p1nexQk δ h0 hmono j 0 b).1 = 0 ∧
      (p1nexQk δ h0 hmono j 0 b).2.2 = 0 ∧ ∃ wb : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0),
        qP δ h0 hmono 0 wb = (p1nexQk δ h0 hmono j 0 b).2.1 ∧
          ∀ᵐ y ∂cyl, 1 < y.1 → (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) wb : ℝ × ℝ → ℝ) y =
            p1nf2Bg (p1nexCast j) y := fun j => (hb₀ j).2
  obtain ⟨ρv, hρv, M, hM, h₁, hh₁, hall⟩ := p1ng1_neck_lift_sol hA hGm hβ hβ δ h0 hmono hD hW b
    hδ0 hb hz0 hD' hl hρ hIB hZ hZκ hUx hvc hvs
  -- the readings of the source sections
  obtain ⟨Sn, hSn1, hSn⟩ := p1ng1_exists_nbhd hA δ h0 hmono hD (fun j => (hs1 j).ge) hOo x₀ hOg
  obtain ⟨N₃, hN₃, hN₃o, h0N₃⟩ := eventually_nhds_iff.1 hSn
  -- heights and the cut-off
  set σ : ℝ := max (h₁ + Sn) (saSig hGC) with hσdef
  have hσs : saSig hGC ≤ σ := le_max_right _ _
  have hσh : h₁ + Sn ≤ σ := le_max_left _ _
  set Hs : ℝ := p1nsHt (p1ng1Pt (σ + 1) 0) with hHs
  have hHs1 : Hs < 1 := p1ng1_ht_pt_lt_one _
  set Ha : ℝ := max (19 / 20) Hs with hHa
  have hHa1 : Ha < 1 := max_lt (by norm_num) hHs1
  set H' : ℝ := (1 + Ha) / 2 with hH'
  have hH'1 : H' < 1 := by rw [hH']; linarith
  obtain ⟨hΛo, hcf⟩ := p1nf4_cf_hcf (h := h) (Z := Z) Metric.isOpen_ball hh hZ
  obtain ⟨hΛgo, hcg⟩ := p1ng1_cg_hcg (h := h) (Z := Z) hIB hZ
  obtain ⟨hκg, hcg0⟩ := p1ng1_cg_zero (h := h) (Z := Z) hIB (v := v x₀)
    (by rw [hZκ, dist_self]; exact hρ)
  obtain ⟨H₁, hH₁1, hH₁⟩ := p1ng1_exists_height (f := p1Mob (p1nf4Cf h Z ((0 : ℂ), v x₀)))
    (p1nf4Mu (p1nf4Cf h Z) ((0 : ℂ), v x₀)).continuous
    (fun y hy => p1ng1_dom_zero_pt2 hIB hκ hy) hH'1
  obtain ⟨m, hm, Hm, hHm1, hmar'⟩ := hmar
  set Hh : ℝ := max (max H₁ ((1 + H') / 2)) (max (4 / 5) Hm) with hHh
  have hHh1 : Hh < 1 := max_lt (max_lt hH₁1 (by linarith)) (max_lt (by norm_num) hHm1)
  have hHh4 : 4 / 5 ≤ Hh := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨b₂, hb₂⟩ := p1ng1_exists_ht_gt hHh1
  -- the neighbourhood of the parameters
  set η₁ : ℝ := min (saA1 hGC) (glSmall (2 * σ + 5)) with hη₁
  have hη₁0 : 0 < η₁ := lt_min (saA1_pos hGC) (glSmall_pos _)
  set L₀ : Set (ℂ × E2) := p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ) ∩ (p1ng1LamG h Z z₀ ρ ∩
    ({κ | ‖κ.1‖ < η₁} ∩ ({κ | ‖sdnl_cZ κ.1‖ < ρ / 4} ∩ {κ | ‖Z κ.2 - z₀‖ < ρ / 4}))) with hL₀
  have hL₀o : IsOpen L₀ := by
    refine hΛo.inter (hΛgo.inter ((isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt ?_ continuous_const).inter (isOpen_lt ?_ continuous_const))))
    · exact continuous_norm.comp (sdnl_contDiff_cZ.continuous.comp continuous_fst)
    · exact continuous_norm.comp ((hZ.continuous.comp continuous_snd).sub continuous_const)
  have hL₀0 : ((0 : ℂ), v x₀) ∈ L₀ := by
    refine ⟨hκ, hκg, ?_, ?_, ?_⟩
    · change ‖(0 : ℂ)‖ < η₁; rw [norm_zero]; exact hη₁0
    · change ‖sdnl_cZ 0‖ < ρ / 4; rw [sdnl_cZ_zero, norm_zero]; positivity
    · change ‖Z (v x₀) - z₀‖ < ρ / 4; rw [hZκ, sub_self, norm_zero]; positivity
  obtain ⟨ρ₁, hρ₁, ε, hε, Hy, U, hUo, hUd, hU0, hUp, hPc, hPs, hNs, hSol⟩ :=
    hall h₁ le_rfl L₀ hL₀o hL₀0
  have hs₀U : ((0 : ℂ), x₀) ∈ U := hU0 x₀ hx₀ (by rw [sub_self, norm_zero]; exact hρ₁)
  have hpar0 : p1nexPar Z v (((0 : ℂ), x₀) : ((ScBanach.const ℂ).prod EU) 0) =
    ((0 : ℂ), v x₀) := p1nexPar_zero Z v x₀
  have hUdom : IsScDomain ((ScBanach.const ℂ).prod EU) U := p1nsi_isScDomain hUo
  -- the far part
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨GB⟩ := exists_glueData (E := E3) sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨hσc, hσsm⟩ := p1nf4_snd_witness (E := EU) hUo
  obtain ⟨V₁, hV₁o, hs₀V, hV₁U, T, hTs, hT⟩ := p1ng1_far (cf := p1nf4Cf h Z) (cg := p1ng1Cg h Z)
    (gf := g) (Gf := Ge) hA δ h0 hmono hD hGC hs1 As δ h0 hmono
    hΛo hΛgo hcf hcg hHh1 hHh4 GB hgs hGes hm hUo hPc hPs hσc hσsm hs₀U
    (by rw [hpar0]; exact hκ) (by rw [hpar0]; exact hκg)
    (by rw [hpar0]; exact hmar' Hh ((le_max_right _ _).trans (le_max_right _ _)) hHh1) (H' := H') (p1ng1Phi Ha) (p1ng1Phi_near hHa1)
    (fun y hy => p1ng1Phi_eq_one hHa1 (hy.le.trans (le_max_left _ _)))
    (fun y hy => p1ng1Phi_supp hHa1 hy)
    (fun y hy => by
      rw [hpar0]; exact lt_of_lt_of_le (hH₁ y hy) ((le_max_left _ _).trans (le_max_left _ _)))
    (fun y hy => by
      rw [hpar0, p1nf4Mu_apply, hcg0]
      refine lt_of_le_of_lt hy (lt_of_lt_of_le ?_ ((le_max_right _ _).trans (le_max_left _ _)))
      linarith)
    (fun s _ => p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD s.2).1)
    (fun s hs => by
      rw [p1ng1T, p1nf4Mu_apply, p1ng1_dom_pt1 (hUp s hs).2.2.1.1]
      exact hpt s.2 (hUp s hs).1)
  -- the section with replaced necks
  set n : Fin p1mcN → ((ScBanach.const ℂ).prod EU) 0 → (scPair δ h0 hmono) 0 := fun k =>
    p1nexNkE hA hGm hβ δ h0 hmono hD hW b (h257_Φ δ h0 hmono hβ hβ (p1ncLfData Hy))
      (p1nexPar Z v) (p1nexCast.symm k) with hn
  have hh₁0 : 0 ≤ h₁ := Hy.h_pos.le
  set P : ((ScBanach.const ℂ).prod EU) 0 → EU 0 := fun s =>
    p1ng1Pre hA δ h0 hmono hD hGC hσD hσs hh₁0 (p1ng1Bg δ h0 hmono b) (T s) (fun k => n k s)
    with hP
  have hV₁d : IsScDomain ((ScBanach.const ℂ).prod EU) V₁ := p1nsi_isScDomain hV₁o
  have hPsm : IsScSmooth V₁ P :=
    p1ng1_pre_smooth hA δ h0 hmono hD hGC hσD hσs hh₁0 (fun k => (hb₀ _).1) hV₁d hTs
      (fun k => (hNs _).of_subset hV₁d hV₁U)
  have hPc' : ContinuousOn P V₁ := hPsm.isSc1.isSc0.continuousOn_base
  -- facts on `U`
  have hfac : ∀ q ∈ U, q.2 ∈ Ux ∧ p1nexPar Z v q ∈ tr257_dom ε (Metric.ball (v x₀) ρv) ∧
      p1nexPar Z v q ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ) ∧
      p1nexPar Z v q ∈ p1ng1LamG h Z z₀ ρ ∧ ‖(p1nexPar Z v q).1‖ < η₁ ∧
      ‖sdnl_cZ (p1nexPar Z v q).1‖ < ρ / 4 ∧ ‖Z (p1nexPar Z v q).2 - z₀‖ < ρ / 4 ∧
      p1nexB h Z (p1nexPar Z v q) = q.1 ∧ (q.1 ≠ 0 → (p1nexPar Z v q).1 ≠ 0) ∧
      (q.1 = 0 → (p1nexPar Z v q).1 = 0) := fun q hq => by
    obtain ⟨a1, a2, ⟨a3, a4, a5, a6, a7⟩, a8, a9⟩ := hUp q hq
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun hq0 => ?_⟩
    change p1ncLfA q.1 (Z (v q.2)) = 0
    rw [hq0, p1ncLfA_zero]
  -- the far part below the height of `y(σ + 1, 0)`
  have hlow : ∀ q ∈ V₁, q.2 ∈ N₃ → ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NPre p1NLoc (ηe (T q)) (Sum.inl y) = g (p1NPre p1NLoc (ηe q.2)
        (Sum.inl (p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) y))) ∧
      p1NPre p1NLoc (ηe (T q)) (Sum.inr y) = g (p1NPre p1NLoc (ηe q.2)
        (Sum.inr (p1Mob (p1ng1Cg h Z (p1nexPar Z v q)) y))) ∧
      p1nsHt (p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) y) < p1nsHt (p1ng1Pt b₂ 0) ∧
      p1nsHt (p1Mob (p1ng1Cg h Z (p1nexPar Z v q)) y) < p1nsHt (p1ng1Pt b₂ 0) := by
    intro q hq hq3 y hy
    have hya : p1nsHt y ≤ Ha := hy.le.trans (le_max_right _ _)
    obtain ⟨-, hb1, hb2⟩ := hT q hq
    obtain ⟨c1, c2, c3⟩ := hb1 y (by rw [hH']; linarith)
    have hχ := p1ng1Phi_eq_one hHa1 hya
    exact ⟨p1ng1_sec_main hA δ h0 hmono hD hb2 hχ c3,
      p1ng1_sec_ghost hA δ h0 hmono hD hO hOs hb2 hχ ((hN₃ _ hq3).1 _), c1.trans hb₂, c2.trans hb₂⟩
  -- the equations of the neck part
  have hSol' : ∀ q ∈ U, ∀ k : Fin 2, tr257_Solves δ h0 hmono hβ hβ
      (h257_α h₁ (p1nexPar Z v q).1) (p1nexB h Z (p1nexPar Z v q))
      (tr257_cylMap fun z => p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
        (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z) (p1nexPar Z v q) (z + h₁))
      (tr257_cylMap fun z => p1ncLfNm (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
        (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSm h) Z) (p1nexPar Z v q) (z - h₁))
      (p1nexQk δ h0 hmono k 0 (p1ndtXi hGm hβ δ h0 hmono hW
        (p1nexB h Z (p1nexPar Z v q), p1nexNB δ h0 hmono 0 q.2.1 + b))) (n (p1nexCast k) q) := by
    intro q hq k
    have := hSol q hq k
    rw [(hfac q hq).2.2.2.2.2.2.2.1]
    rw [hn]
    simp only [Equiv.symm_apply_apply]
    exact this
  -- the value at the base point
  have hbase : P ((0 : ℂ), x₀) = x₀' := by
    obtain ⟨ζ, hN, hζ⟩ := hadm₁ x₀ hr₀
    obtain ⟨ζ', hN', hζ'⟩ := hadm₂ x₀' hr₀'
    obtain ⟨-, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hfac _ hs₀U
    have hS0 := hSol' _ hs₀U
    refine p1ng1_pre_zero hA hD hGm hβ hW hGC hσD (p := p1nexPar Z v ((0 : ℂ), x₀)) (x := x₀)
      (x' := x₀') (T := T ((0 : ℂ), x₀)) (n := fun k => n k ((0 : ℂ), x₀)) Hy f2 (f10 rfl)
      hs0X hs0Y hB hb₀' hS0 hO hSn1 (hN₃ _ h0N₃).2.1 (fun s _ t => (hN₃ _ h0N₃).1 _) hσs hσh hN hζ hN' hζ' (D := p1Mob (p1nf4Cf h Z ((0 : ℂ), v x₀)))
      (fun s hs t => ?_) (fun y hy => ?_) hrel hrelg
    · have := p1ng1_dom_neck hρ hIB hh hZ Hy f2 f6 f7.le f3 (s := s) (by linarith)
        (Or.inl (f10 rfl)) t
      rw [hpar0] at this ⊢
      exact this
    · obtain ⟨c1, c2, -⟩ := hlow _ hs₀V h0N₃ y hy
      rw [hpar0] at c1 c2
      rw [hcg0] at c2
      exact ⟨p1ng1_ex_inj _ (c1.trans (hrel y).symm), p1ng1_ex_inj _ (c2.trans (hrelg y).symm)⟩
  -- the new gluing parameter and the new point
  have hη₁a : η₁ ≤ saA1 hGC := min_le_left _ _
  have ha's : IsScSmooth (F := ScBanach.const ℂ) V₁
      (fun q : ((ScBanach.const ℂ).prod EU) 0 => (p1nexPar Z v q).1) := by
    have h1 : IsScSmooth (E := ScBanach.const (ℂ × E2)) (F := ScBanach.const ℂ) univ
        (fun κ : ℂ × E2 => κ.1) :=
      IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_fst.contDiffOn
    exact h1.comp hV₁d (isScDomain_univ _) (hPs.of_subset hV₁d hV₁U) (mapsTo_univ _ _)
  set F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0 := fun q =>
    ((p1nexPar Z v q).1, p1NProj hA δ h0 hmono hD hGC hσD hβ (p1nexPar Z v q).1 (P q)) with hF
  have hπ : IsScSmooth V₁ (fun q : ((ScBanach.const ℂ).prod EU) 0 =>
      p1NProj hA δ h0 hmono hD hGC hσD hβ (p1nexPar Z v q).1 (P q)) :=
    p1ng1_proj_comp hA hD hGC hσD hδ0 hβ hV₁d ha's hPsm
      fun q hq => (hfac q (hV₁U hq)).2.2.2.2.1.trans_le hη₁a
  have hFs : IsScSmooth V₁ F := ha's.scPair hV₁d hπ
  have hπc : ContinuousOn (fun q : ((ScBanach.const ℂ).prod EU) 0 =>
      p1NProj hA δ h0 hmono hD hGC hσD hβ (p1nexPar Z v q).1 (P q)) V₁ :=
    hπ.isSc1.isSc0.continuousOn_base
  have hF0 : F ((0 : ℂ), x₀) = ((0 : ℂ), x₀') := by
    change ((p1nexPar Z v ((0 : ℂ), x₀)).1, p1NProj hA δ h0 hmono hD hGC hσD hβ
      (p1nexPar Z v ((0 : ℂ), x₀)).1 (P ((0 : ℂ), x₀))) = _
    rw [hbase, hpar0]
    exact Prod.ext rfl (p1NProj_zero hA δ h0 hmono hD hGC hσD hβ x₀')
  have hF02 : p1NProj hA δ h0 hmono hD hGC hσD hβ
      (p1nexPar Z v (((0 : ℂ), x₀) : ((ScBanach.const ℂ).prod EU) 0)).1
      (P ((0 : ℂ), x₀)) = x₀' := congrArg Prod.snd hF0
  -- the neighbourhood
  have hNo : ∀ {f : ((ScBanach.const ℂ).prod EU) 0 → EU 0}, ContinuousOn f V₁ →
      ∀ {N : Set (EU 0)}, IsOpen N → IsOpen (V₁ ∩ {q | f q ∈ N}) := fun {f} hf N hN =>
    hf.isOpen_inter_preimage hV₁o hN
  set V : Set (((ScBanach.const ℂ).prod EU) 0) :=
    ((V₁ ∩ {q | P q ∈ N₂}) ∩ (V₁ ∩ {q | p1NProj hA δ h0 hmono hD hGC hσD hβ
      (p1nexPar Z v q).1 (P q) ∈ N₂})) ∩ ((V₁ ∩ {q | q.2 ∈ N₁ ∩ N₃}) ∩
      {q | ‖q.1‖ < glSmall (2 * b₂ + 2)}) with hV
  have hVo : IsOpen V := ((hNo hPc' hN₂o).inter (hNo hπc hN₂o)).inter
    ((hNo continuous_snd.continuousOn (hN₁o.inter hN₃o)).inter
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const))
  have h0V : (((0 : ℂ), x₀) : ((ScBanach.const ℂ).prod EU) 0) ∈ V := by
    refine ⟨⟨⟨hs₀V, ?_⟩, hs₀V, ?_⟩, ⟨hs₀V, hr₀, h0N₃⟩, ?_⟩
    · change P ((0 : ℂ), x₀) ∈ N₂; rw [hbase]; exact hr₀'
    · change p1NProj hA δ h0 hmono hD hGC hσD hβ
        (p1nexPar Z v (((0 : ℂ), x₀) : ((ScBanach.const ℂ).prod EU) 0)).1 (P ((0 : ℂ), x₀)) ∈ N₂
      rw [hF02]; exact hr₀'
    · change ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact glSmall_pos _
  have hVV : V ⊆ V₁ := fun q hq => hq.1.1.1
  have hVd : IsScDomain ((ScBanach.const ℂ).prod EU) V := p1nsi_isScDomain hVo
  -- the relation for `a ≠ 0`
  have hne : ∀ q ∈ V, q.1 ≠ 0 → ∀ y, p1NGl β (F q).1 (p1NPre p1NLoc (ηe (F q).2)) y =
      g (p1NGl β q.1 (p1NPre p1NLoc (ηe q.2))
        (p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) y)) := by
    intro q hq hq1 y
    obtain ⟨⟨⟨hq1V, hqP⟩, -, hqF⟩, ⟨-, hq2, hq3⟩, hqa⟩ := hq
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hfac q (hV₁U hq1V)
    have ha' := f9 hq1
    obtain ⟨ζ, hN, hζ⟩ := hadm₁ q.2 hq2
    obtain ⟨ζ', hN', -⟩ := hadm₂ (P q) hqP
    obtain ⟨ζ'', hN'', -⟩ := hadm₂ _ hqF
    have hp12 : ‖(p1nexPar Z v q).1‖ < 1 / 2 :=
      (f5.trans_le hη₁a).trans_le (saA1_le_half hGC)
    have hq12 : ‖q.1‖ < 1 / 2 := hqa.trans_le (min_le_left _ _)
    have hR1 := lt_glLength hq1 hqa
    have hR2 := lt_glLength ha' (f5.trans_le (min_le_right _ _))
    have hb0 : p1nexB h Z (p1nexPar Z v q) ≠ 0 := by rw [f8]; exact hq1
    have hS := hSol' q (hV₁U hq1V)
    have key := p1ng1_pre_rel_ne hGm hβ hW hA hD hGC hσD (p := p1nexPar Z v q) (x := q.2)
      (T := T q) (n := fun k => n k q) (g := g) Hy f2 ha' hp12 hs0X hs0Y hgs.continuous hO hOs
      (hB β) hb₀' hS hSn1 hσs hσh hN
      (fun s hs hsR t => (hN₃ _ hq3).2.2 β hβ _ _ ζ hN s hs hsR t) hN'
      (D := p1Mob (p1nf4Cf h Z (p1nexPar Z v q))) (C := p1Mob (p1ng1Cg h Z (p1nexPar Z v q)))
      (p1nf4Mu (p1nf4Cf h Z) (p1nexPar Z v q)).continuous
      (fun s hs t => p1ng1_dom_neck hρ hIB hh hZ Hy f2 f6 f7.le f3 hs.1 (Or.inr hs.2) t)
      (p1ng1_conj hρ hIB Hy f2 f6 f7.le f3 ha' hb0) (b₂ := b₂) (by rw [f8]; linarith)
      (by linarith) (fun y hy => (hlow q hq1V hq3 y hy).2.2.1)
      (fun y hy => (hlow q hq1V hq3 y hy).2.2.2) (fun y hy => (hlow q hq1V hq3 y hy).1)
      (fun y hy => (hlow q hq1V hq3 y hy).2.1)
      (by rw [f8]
          exact p1ng1_continuous_gl (p1NEta_spec hA δ h0 hmono hD q.2).1 hN hβ hq1 hq12)
      (p1ng1_continuous_gl (p1NEta_spec hA δ h0 hmono hD (P q)).1 hN' hβ ha' hp12) y
    rw [f8] at key
    exact (p1inw_gl_proj hA δ h0 hmono hD hGC hσD hβ hs1 ha' (f5.trans_le hη₁a) (P q) hN' hN''
      y).trans key
  refine ⟨V, hVo, h0V, F, hFs.of_subset hVd hVV, hF0,
    hPs.of_subset hVd (hVV.trans hV₁U), ⟨ρv, ε, h₁, M, Hy, fun q hq => ?_⟩, fun q hq => ?_⟩
  · obtain ⟨-, f2, -, -, -, f6, f7, -⟩ := hfac q (hV₁U (hVV hq))
    exact ⟨f2, f6, f7.le⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hfac q (hV₁U (hVV hq))
  have hcq : sdnl_cZ q.1 = h (sdnl_cZ (F q).1, Z (v q.2)) := by
    have := p1ney_cZ_B hρ hIB Hy f2 f6.le f7.le
    rw [f8] at this
    exact this
  refine ⟨f1, f5.trans_le hη₁a, hq.1.2.2, rfl, f3, f4, ?_, hcq,
    ⟨f10, fun e => by_contra fun h' => f9 h' e⟩, fun hq0 y => ?_, hne q hq⟩
  · have := congrArg (fun L => L (P q)) (p1NProj_idem hA δ h0 hmono hD hGC hσD hβ
      (f5.trans_le hη₁a))
    exact this
  · -- the limit `a → 0`
    obtain ⟨a, x⟩ := q
    obtain rfl : a = 0 := hq0
    obtain ⟨a, ha0, haV, hat⟩ := p1ng1_seq_zero (E := EU 0) hVo hq
    have hpx : p1nexPar Z v (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0) = ((0 : ℂ), v x) :=
      p1nexPar_zero Z v x
    have ht : Tendsto (fun i => ((a i, x) : ((ScBanach.const ℂ).prod EU) 0)) atTop
        (𝓝 ((0 : ℂ), x)) := hat.prodMk_nhds tendsto_const_nhds
    have htp : Tendsto (fun i => p1nexPar Z v ((a i, x) : ((ScBanach.const ℂ).prod EU) 0)) atTop
        (𝓝 (p1nexPar Z v ((0 : ℂ), x))) :=
      (hPc.continuousAt (hUo.mem_nhds (hV₁U (hVV hq)))).tendsto.comp ht
    have htF : Tendsto (fun i => (F (a i, x)).2) atTop (𝓝 (F ((0 : ℂ), x)).2) :=
      (hπc.continuousAt (hV₁o.mem_nhds (hVV hq))).tendsto.comp ht
    have hta : Tendsto (fun i => (F (a i, x)).1) atTop (𝓝 0) := by
      have := (continuous_fst.tendsto _).comp htp
      rw [hpx] at this
      exact this
    obtain ⟨ζ, hN, -⟩ := hadm₁ x hq.2.1.2.1
    choose ζ' hN' _ using fun i => hadm₂ _ (haV i).1.2.2
    have hf := fun i => hfac _ (hV₁U (hVV (haV i)))
    have hκx := f3
    obtain ⟨-, hc0⟩ := p1ng1_cg_zero (h := h) (Z := Z) hIB (v := v x) (by
      have := f4.1
      rw [hpx] at this
      change dist ((sdnl_cZ 0, Z (v x)) : ℂ × ℂ) _ < ρ at this
      rwa [sdnl_cZ_zero] at this)
    have key := p1ng1_rel_zero hA δ h0 hmono hD hβ (g := g)
      (D := fun i => p1Mob (p1nf4Cf h Z (p1nexPar Z v ((a i, x) : ((ScBanach.const ℂ).prod EU) 0))))
      (C := fun i => p1Mob (p1ng1Cg h Z (p1nexPar Z v ((a i, x) : ((ScBanach.const ℂ).prod EU) 0))))
      (D₀ := p1Mob (p1nf4Cf h Z (p1nexPar Z v ((0 : ℂ), x)))) (C₀ := fun y => y)
      htF ha0 (fun i => (hf i).2.2.2.2.2.2.2.2.1 (ha0 i)) hat hta hN hN' hgs.continuous
      (p1nf4Mu (p1nf4Cf h Z) (p1nexPar Z v ((0 : ℂ), x))).continuous
      (fun y => (p1ng1_continuousAt_mob hcf f3 y).tendsto.comp htp)
      (fun y => by
        have := (p1ng1_continuousAt_mob hcg f4 y).tendsto.comp htp
        rw [hpx, hc0] at this
        exact this)
      continuous_id (fun y hy => by
        rw [hpx] at hy f3
        exact p1ng1_dom_zero_pt2 hIB f3 hy) (fun y hy => hy)
      (fun i z => by
        have e8 := (hf i).2.2.2.2.2.2.2.1
        have := p1ng1_conj hρ hIB Hy (hf i).2.1 (hf i).2.2.2.2.2.1 (hf i).2.2.2.2.2.2.1.le
          (hf i).2.2.1 ((hf i).2.2.2.2.2.2.2.2.1 (ha0 i)) (by rw [e8]; exact ha0 i) z
        rw [e8] at this
        exact this)
      (fun i y => hne _ (haV i) (ha0 i) y) y
    exact key

end Core

end GWMemoir
