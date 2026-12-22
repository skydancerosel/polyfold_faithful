import GWMemoir.P1BunU10
import GWMemoir.P1BunWa3
import GWMemoir.P1BunX22

/-!
# The part of the pulled-back form at one node, with parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (p. 57) and (4.18) (p. 116).

* `p1buc11_nbhd`, **`p1buc11_reg`**: the readings of the glued maps on the necks lie in a given
  neighbourhood of the reading at the node;
* `p1buc11_data`: the neck data `P1bxNeck` of a family of domain maps given by the coefficients
  `P1mxCoef`;
* **`p1buc11_neck`**: the fibre maps of the part at one node, along sc-smooth parameters.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The readings near the node -/

section Reg

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

set_option hygiene false in
local notation "EU" => p1NEuSc hA δ h0 hmono hD
set_option hygiene false in
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **Readings near the reading at the node.** -/
theorem p1buc11_nbhd (hs0 : ∀ j, 1 ≤ A.s0 j) {O : Set E2} (hOo : IsOpen O) (x₀ : (EU) 0)
    (hOg : φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (pt 2))) ∈ O) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ᶠ x in 𝓝 x₀,
      (∀ s, S ≤ s → ∀ t, φp (p1NPre p1NLoc (ηe x) (Sum.inr (p1ng1Pt s t))) ∈ O) ∧
      (∀ s, S ≤ s → ∀ t, φp (p1NPre p1NLoc (ηe x) (Sum.inl (p1ng1Pt s t))) ∈ O) ∧
      ∀ (β : ℝ → ℝ), IsCutoff β → ∀ (a : ℂ) (d : ℝ) (ζ : twoSpheres.S → E2),
        P1NGluNeck 1 d (ηe x) ζ → ∀ s, S ≤ s → s ≤ glLength a - S → ∀ t,
          φp (p1NGl β a (p1NPre p1NLoc (ηe x)) (p1ng1Pt s t)) ∈ O := by
  obtain ⟨hc₀, hm₀, -, -⟩ := p1NEta_spec hA δ h0 hmono hD x₀
  have hpc := p1ng1_continuous_pre hc₀
  have hfr : Continuous fun y : S2 => φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp_continuous
      (hpc.comp continuous_inr) fun y => p1ng1_inr_source _ y
  set v₀ : E2 := φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (pt 2))) with hv₀
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hOo v₀ hOg
  have hbO : ∀ v : E2, ‖v - v₀‖ < ρ → v ∈ O := fun v hv => hρO (mem_ball_iff_norm.2 hv)
  -- the main sphere near `e₂`
  have h2 : (pt 2 : S2) ≠ -pt 2 := pt_ne_neg 2
  have h21 : ‖φp (pt 2 : S2)‖ < 1 := by rw [p1ng_phi_pt2, norm_zero]; exact one_pos
  have hsrc : p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2)) ∈ (φp).source := by
    have := p1NLoc_chart (p1ng_mem_source h2) (p1lCen_of_chart_lt (p1ng_mem_source h2) h21)
      (ηe x₀ (Sum.inl (pt 2)))
    change p1NLoc.ex ⟨pt 2, _⟩ ∈ _
    rw [this]
    exact (φp).map_target (by rw [S2_target]; exact mem_univ _)
  have hval : φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2))) = v₀ := by
    have e1 : φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2))) - φp (pt 2 : S2) = _ :=
      p1nf_chart_sub h2 h21 (ηe x₀ (Sum.inl (pt 2)))
    rw [p1ng_phi_pt2, sub_zero, tangentCoordChange_self (mem_extChartAt_source _)] at e1
    rw [e1, hv₀, p1ng1_loc_inr]
    exact hm₀ _ _ rfl
  have hU1 : ∀ᶠ y in 𝓝 (pt 2 : S2),
      ‖φp (p1NPre p1NLoc (ηe x₀) (Sum.inl y)) - v₀‖ < ρ / 2 := by
    have hcA : ContinuousAt (fun y : S2 => φp (p1NPre p1NLoc (ηe x₀) (Sum.inl y))) (pt 2) :=
      ContinuousAt.comp (f := fun y : S2 => p1NPre p1NLoc (ηe x₀) (Sum.inl y))
        (continuousAt_extChartAt' hsrc) (hpc.comp continuous_inl).continuousAt
    have h3 := (hcA.sub_const v₀).norm
    have h4 : ‖φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2))) - v₀‖ < ρ / 2 := by
      rw [hval, sub_self, norm_zero]; positivity
    exact h3.eventually (gt_mem_nhds h4)
  have hU2 : ∀ᶠ y in 𝓝 (pt 2 : S2),
      ‖φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) - v₀‖ < ρ / 2 := by
    have h3 := (hfr.continuousAt (x := pt 2)).sub_const v₀ |>.norm
    have h4 : ‖φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (pt 2))) - v₀‖ < ρ / 2 := by
      rw [← hv₀, sub_self, norm_zero]; positivity
    exact h3.eventually (gt_mem_nhds h4)
  obtain ⟨S, hS1, hS⟩ := p1ng1_pt_nhds (hU1.and hU2)
  refine ⟨S, hS1, ?_⟩
  filter_upwards [p1ng1_near_sub hA δ h0 hmono hD hs0 (half_pos hρ) x₀] with x hx
  have hL : ∀ s, S ≤ s → ∀ t,
      ‖φp (p1NPre p1NLoc (ηe x) (Sum.inl (p1ng1Pt s t))) - v₀‖ < ρ := fun s hs t => by
    have e1 := hx.1 (p1ng1Pt s t) (p1ng1_pt_ne s t)
      (by linarith [p1ng1_norm_phi_pt (hS1.trans hs) t])
    have e2 := (hS s hs t).1
    have e3 := norm_add_le (φp (p1NPre p1NLoc (ηe x) (Sum.inl (p1ng1Pt s t))) -
      φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (p1ng1Pt s t))))
      (φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (p1ng1Pt s t))) - v₀)
    rw [sub_add_sub_cancel] at e3
    linarith
  have hR : ∀ s, S ≤ s → ∀ t,
      ‖φp (p1NPre p1NLoc (ηe x) (Sum.inr (p1ng1Pt s t))) - v₀‖ < ρ := fun s hs t => by
    have e1 := hx.2 (p1ng1Pt s t)
    have e2 := (hS s hs t).2
    have e3 := norm_add_le (φp (p1NPre p1NLoc (ηe x) (Sum.inr (p1ng1Pt s t))) -
      φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (p1ng1Pt s t))))
      (φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (p1ng1Pt s t))) - v₀)
    rw [sub_add_sub_cancel] at e3
    linarith
  refine ⟨fun s hs t => hbO _ (hR s hs t), fun s hs t => hbO _ (hL s hs t),
    fun β hβ a d ζ hN s hs hsR t => hbO _ ?_⟩
  -- the convex combination of the two readings
  have hy := p1ng1_pt_ne s t
  have hy1 : ‖φp (p1ng1Pt s t)‖ < 1 := by linarith [p1ng1_norm_phi_pt (hS1.trans hs) t]
  have hχ : nodeU_chart (p1ng1Pt s t) = expPolar (s + 1, t) := by
    rw [p1ng1Pt, nodeSa_chi_chi_symm]
  have hne : nodeU_chart (p1ng1Pt s t) ≠ 0 := by rw [hχ]; exact expPolar_ne_zero _
  have hy' : nodeU_chart.symm (nodeSa_c a / nodeU_chart (p1ng1Pt s t)) =
      p1ng1Pt (glLength a - s) (glTwist a - t) := by
    rw [hχ, p1nez_c_div]; rfl
  rw [p1NGl_eq_neck p1NLoc_affine hN β a hy hy1, (φp).right_inv (by rw [S2_target]; exact mem_univ _),
    nodeSec_G, if_neg hy, if_neg hne, hy']
  set c := nodeSec_b β (glLength a) (nodeU_chart (p1ng1Pt s t)) with hc
  have hc01 : 0 ≤ c ∧ c ≤ 1 := by
    rw [hc, nodeSec_b, if_neg hne]; exact ⟨(hβ.mem _).1, (hβ.mem _).2⟩
  have e1 := hL s hs t
  have e2 := hR (glLength a - s) (by linarith) (glTwist a - t)
  rw [(p1ng_pre_inl p1NLoc_affine hN hy hy1).2] at e1
  rw [(p1ng_pre_inr p1NLoc_affine hN _).2] at e2
  have hcv := (convex_ball v₀ ρ) (mem_ball_iff_norm.2 e1) (mem_ball_iff_norm.2 e2) hc01.1
    (sub_nonneg.2 hc01.2) (add_sub_cancel c 1)
  have e3 := mem_ball_iff_norm.1 hcv
  rw [smul_add, add_assoc] at e3
  exact e3

/-- **The readings of the glued maps on the necks lie in a set where `g` is given in the chart at
`e₂`.** -/
theorem p1buc11_reg (hs0 : ∀ j, 1 ≤ A.s0 j) (g : HolAutS2) (x₀ : (EU) 0)
    (hg : g.φ (p1bxPre (ηe x₀) (Sum.inr (pt 2))) ∈ (φp).source) :
    ∃ (O : Set E2) (Ge : E2 → E2) (S₀ : ℝ), P1bxTg g.φ O Ge ∧ 1 ≤ S₀ ∧ ∀ᶠ x in 𝓝 x₀,
      P1bxSmN δ h0 hmono hA hD x → ∀ a : ℂ, ‖a‖ < 1 / 2 → P1bxReg O S₀ a (ηe x) := by
  obtain ⟨O, Ge, hO, hKO, hGe, hsrc, heq⟩ := p1ng1_exists_ext g.smooth_φ
    (K := {φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (pt 2)))}) isCompact_singleton (by
      intro v hv
      have h1 : (φp).symm (φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (pt 2)))) = _ :=
        (φp).left_inv (p1ng1_inr_source _ _)
      rw [mem_singleton_iff.1 hv, h1]; exact hg)
  obtain ⟨S₀, hS₀, hev⟩ := p1buc11_nbhd hA δ h0 hmono hD hs0 hO x₀ (hKO rfl)
  refine ⟨O, Ge, S₀, ⟨hO, hGe, hsrc, heq⟩, hS₀, ?_⟩
  filter_upwards [hev] with x hx hsm a ha
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨ζ, d, hζ, -⟩ := hsm
  have hh : ∀ s t : ℝ, S₀ ≤ s → 1 / 2 ≤ p1nsHt (zyPS (s + 1, t)) := fun s t hs => by
    linarith [p1bx11_ht' (s := s) (by linarith) t]
  have key : ∀ s t : ℝ, S₀ ≤ s → (a ≠ 0 ∧ s ≤ glLength a - S₀) →
      p1bu1G a (ηe x) (zyPS (s + 1, t)) ∈ (φp).source ∧
        φp (p1bu1G a (ηe x) (zyPS (s + 1, t))) ∈ O := fun s t hs h =>
    ⟨p1bu1G_source _ (hh s t hs), x3 stdCutoff isCutoff_stdCutoff a d ζ hζ s hs h.2 t⟩
  constructor
  · intro s t hs h
    by_cases ha0 : a = 0
    · rw [p1bxMP, if_pos ha0]
      exact ⟨p1bxPre_inl_source _ (hh s t hs), x2 s hs t⟩
    · rw [p1bxMP, if_neg ha0]
      exact key s t hs ⟨ha0, h.resolve_left ha0⟩
  · intro s t hs h
    by_cases ha0 : a = 0
    · rw [p1bxMM, if_pos ha0]
      refine ⟨p1bxPre_inr_source _ _, ?_⟩
      have e : ((1 - s, -t) : ℝ × ℝ) = (-s + 1, -t) := Prod.ext (by change 1 - s = -s + 1; ring) rfl
      rw [e]
      exact x1 (-s) (by linarith) (-t)
    · rw [p1bxMM, if_neg ha0, zyI_PS (p1bx11_mem ha ha0)]
      have e : ((glLength a + 2 - (1 - s, -t).1, glTwist a - (1 - s, -t).2) : ℝ × ℝ) =
          ((glLength a + s) + 1, glTwist a - -t) := Prod.ext (by
        change glLength a + 2 - (1 - s) = glLength a + s + 1; ring) rfl
      rw [e]
      exact key _ _ (by linarith [h.resolve_left ha0]) ⟨ha0, by linarith⟩

end Reg

/-! ## 2. The neck data -/

section Data

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The neck data of a family of domain maps** along `P`, with `P(q₀) = (0, w₀)`. -/
theorem p1buc11_data {Q : ScBanach} {w₀ : W} {bf k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}
    {Vw : Set W} (HC : P1mxCoef w₀ bf k1 k2 dp dm M Vw) {V : Set (Q 0)}
    (hV : IsOpen V) {P : Q 0 → ℂ × W} (hP : IsScSmooth (F := ScBanach.const (ℂ × W)) V P)
    {q₀ : Q 0} (hq₀ : q₀ ∈ V) (hP₀ : P q₀ = ((0 : ℂ), w₀)) {aS : Q 0 → ℂ}
    (hTh : ∀ q ∈ V, ‖(P q).1‖ < 1 / 2) (hz : ∀ q ∈ V, (P q).1 = 0 ↔ aS q = 0)
    (hcb : ∀ q ∈ V, sdnl_cZ (aS q) =
      Complex.exp (2 * Real.pi * (dm (P q) - dp (P q))) * sdnl_cZ (P q).1) :
    ∃ (h₁ : ℝ) (G : Set (Q 0)) (B : Set (ℂ × W)) (N : ℕ)
      (Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ), IsOpen G ∧ q₀ ∈ G ∧ G ⊆ V ∧
      IsScSmooth (F := ScBanach.const (ℂ × W)) G (fun q => p1bwtKn h₁ (P q)) ∧
      P1bxNeck G (fun q => p1bwtKn h₁ (P q)) aS (fun q => (P q).1)
        (fun q => p1bxMd (p1ttCf k1 k2 dp (P q)))
        (fun q => p1bxMd (p1ttCg k1 k2 dm (P q))) B N h₁ Ψp Ψm := by
  obtain ⟨h₁, O, B, N, Ψp, Ψm, h1, hO, hO0, hKs, hKm, hmp, hmm, hdp, hdm, HO⟩ :=
    p1bwt_neckL (P1tc1Coef.of_mx HC)
  have hPc : ContinuousOn P V := hP.isSc1.isSc0.continuousOn_base
  have hGo : IsOpen (V ∩ P ⁻¹' O) := hPc.isOpen_inter_preimage hV hO
  have hGd : IsScDomain Q (V ∩ P ⁻¹' O) := (relOpen_of_isOpen hGo).isScDomain
  have hOd : IsScDomain (ScBanach.const (ℂ × W)) O := (relOpen_of_isOpen hO).isScDomain
  have hab : ∀ s ∈ V ∩ P ⁻¹' O, aS s = bf (P s) := fun s hs =>
    (HO (P s) hs.2).2.1 (aS s) (hcb s hs.1)
  refine ⟨h₁, V ∩ P ⁻¹' O, B, N, Ψp, Ψm, hGo, ⟨hq₀, by rw [mem_preimage, hP₀]; exact hO0⟩,
    inter_subset_left, ?_,
    { one_le := h1
      maps := fun s hs => hKm hs.2
      mapP := hmp
      mapM := hmm
      dispP := hdp
      dispM := hdm
      lt_half := fun s hs => by rw [hab s hs]; exact (HO (P s) hs.2).1
      lt_half' := fun s hs => hTh s hs.1
      zero_iff := fun s hs => hz s hs.1
      len := fun s hs h => by
        rw [hab s hs]; exact (HO (P s) hs.2).2.2.1 fun h0 => h ((hz s hs.1).1 h0)
      main := fun s hs r t hr hc =>
        (HO (P s) hs.2).2.2.2.1 r t hr (hc.imp (hz s hs.1).2 id)
      ghost := fun s hs r t hr hc =>
        (HO (P s) hs.2).2.2.2.2 r t hr (hc.imp (hz s hs.1).2 id) }⟩
  have h2 : IsScSmooth (E := ScBanach.const (ℂ × W)) (F := ScBanach.const (ℂ × W)) O
      (p1bwtKn h₁) := isScSmooth_of_contDiffOn_const_finiteDim hOd hKs
  exact IsScSmooth.comp hGd hOd h2 (hP.of_subset hGd inter_subset_left) fun s hs => hs.2

end Data

/-! ## 3. The part at one node -/

section Neck

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hs1 : ∀ j, A.s0 j = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

set_option hygiene false in
local notation "EU" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηe" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "QQ" => (parDom V W) 0
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

include hC1 hs1 in
/-- **The part at one node**, for every large height `S` of the cut-off. -/
theorem p1buc11_neck {w₀ : Y} {bf k1 k2 dp dm : ℂ × Y → ℂ} {M : ℝ} {Vw : Set Y}
    (HC : P1mxCoef w₀ bf k1 k2 dp dm M Vw) {G₀ : Set QQ} (hG₀ : IsOpen G₀) {P : QQ → ℂ × Y}
    (hP : IsScSmooth (E := parDom V W) (F := ScBanach.const (ℂ × Y)) G₀ P)
    {u₀ : QQ} (hu₀ : u₀ ∈ G₀) (hP₀ : P u₀ = ((0 : ℂ), w₀)) {aS : QQ → ℂ}
    (haS : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G₀ aS) (ha₀ : aS u₀ = 0)
    (hTh : ∀ q ∈ G₀, ‖(P q).1‖ < 1 / 2) (hz : ∀ q ∈ G₀, (P q).1 = 0 ↔ aS q = 0)
    (hcb : ∀ q ∈ G₀, sdnl_cZ (aS q) =
      Complex.exp (2 * Real.pi * (dm (P q) - dp (P q))) * sdnl_cZ (P q).1)
    {x : QQ → (EU) 0} (hx : IsScSmooth (E := parDom V W) (F := EU) G₀ x)
    (hsm : ∀ᶠ q in 𝓝 u₀, P1bxSmN C.δ C.h0 C.hmono hA hD (x q)) (g : HolAutS2)
    (hg : g.φ (p1bxPre (ηe (x u₀)) (Sum.inr (pt 2))) ∈ (φp).source) :
    ∃ S₁ : ℝ, 1 ≤ S₁ ∧ ∀ S, S₁ ≤ S → P1bx9Disc (p1bvA0 C) S →
      ∃ G : Set QQ, IsOpen G ∧ u₀ ∈ G ∧ G ⊆ G₀ ∧
        ∃ T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0,
          P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G T ∧
          ∀ q ∈ G, ‖aS q‖ < 1 / 2 ∧ ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 → ∃ ν : Form E2 twoSpheres,
              repC (p1bvUf ν : Form E2 sphTree2.X) (T q w).1 ∧
              (∀ z ∈ p1bxWp (P q).1, ν (Sum.inl z) = p1bxTh S z •
                p1bxGaP g (p1bxMd (p1ttCf k1 k2 dp (P q))) (aS q) (ηe (x q)) F z) ∧
              ∀ z ∈ p1bxWm (P q).1, ν (Sum.inr z) = p1bxTh S z •
                p1bxGaM g (p1bxMd (p1ttCg k1 k2 dm (P q))) (aS q) (ηe (x q)) F z := by
  obtain ⟨h₁, G, B, N, Ψp, Ψm, hG, hu, hGG, hκ, H⟩ := p1buc11_data (Q := parDom V W) HC hG₀ hP hu₀
    hP₀ hTh hz hcb
  obtain ⟨b₀, hbs, hb₀, -⟩ := p1ng1_exists_bg hA C.δ C.h0 C.hmono (hs1 _) (hs1 _) C.hδ
  obtain ⟨O, Ge, S₀, Tg, hS₀, hreg⟩ := p1buc11_reg hA C.δ C.h0 C.hmono hD (fun j => (hs1 j).ge) g
    (x u₀) hg
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hh1 := H.one_le
  have hxc : ContinuousAt x u₀ :=
    (hx.isSc1.isSc0.continuousOn_base).continuousAt (hG₀.mem_nhds hu₀)
  have hac : ContinuousAt aS u₀ :=
    (haS.isSc1.isSc0.continuousOn_base).continuousAt (hG₀.mem_nhds hu₀)
  have e4 : ∀ᶠ q in 𝓝 u₀, aS q ≠ 0 → 4 * (N : ℝ) + 2 + 2 * S₀ ≤ glLength (aS q) := by
    have h5 : Tendsto aS (𝓝 u₀) (𝓝 (0 : ℂ)) := ha₀ ▸ hac
    exact h5.eventually (eventually_le_glLength (4 * (N : ℝ) + 2 + 2 * S₀))
  have e0 : ∀ᶠ q in 𝓝 u₀, q ∈ G := hG.mem_nhds hu
  obtain ⟨G₁, hG₁, hG₁o, hu₁⟩ := _root_.mem_nhds_iff.1
    (e0.and (hsm.and ((hxc.eventually hreg).and e4)))
  have hs : G₁ ⊆ G := fun q hq => (hG₁ hq).1
  have hd₁ : IsScDomain (parDom V W) G₁ := (relOpen_of_isOpen hG₁o).isScDomain
  refine ⟨S₀ + 1 + h₁ + N, by linarith, fun S hS hdisc => ?_⟩
  obtain ⟨T, hT, HT⟩ := p1buc1_exists_neck C hC1 hA hD hs1 (H.mono hs) hb₀ Tg hS₀ hS hG₁o
    (haS.of_subset hd₁ (hs.trans hGG)) (hx.of_subset hd₁ (hs.trans hGG)) hbs
    (hκ.of_subset hd₁ hs) hdisc (fun q hq => (hG₁ hq).2.1)
    (fun q hq => (hG₁ hq).2.2.1 (hG₁ hq).2.1 _ (H.lt_half q (hs hq)))
    (fun q hq => (hG₁ hq).2.2.2) (fun q _ => p1bxMd_holo _) (fun q _ => p1bxMd_holo _)
  exact ⟨G₁, hG₁o, hu₁, hs.trans hGG, T, hT, fun q hq => ⟨H.lt_half q (hs hq), fun F w hF hw => by
    obtain ⟨ν, -, n1, n2, n3⟩ := HT q hq F w hF hw
    exact ⟨ν, n1, n2, n3⟩⟩⟩

end Neck

end GWMemoir
