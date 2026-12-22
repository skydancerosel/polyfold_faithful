import GWMemoir.P1BunR15
import GWMemoir.P1BunU17

/-!
# The bundle transitions at the points with one node, on the covering families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8, Theorem 1.10
(pp. 14–16) and Lemma 3.17 (pp. 72–74), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* **`p1brc16_exists_rad`**, `p1brc16_small_rad`: the conditions `P1brcRadD` hold for all families with
  small sizes;
* **`p1brc_small_NC`**, **`p1brc_small_CN`**, **`p1brc_small_CC10`**: on families with small sizes the
  fields `NC`, `CN` of `GWMemoir.P1bx27HalvesC` and the part of the field `CC` at the points with
  `a₁ ≠ 0`, `a₂ = 0`;
* **`p1brc_small_halvesC`**: `GWMemoir.P1bx27HalvesC` for all families with small sizes;
* **`p1brc_small_locW`**: `GWMemoir.P1Bz8LocW` for these families;
* witnesses: `p1brc_exists_fam` for the families, `GWMemoir.p1nc1_transition_CC_witness` for a point
  of `C_{s,j}` with `a₁ ≠ 0`, `a₂ = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The radii -/

/-- The base data for a smaller bound of the gluing parameter. -/
lemma p1brc16_rad_mono {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    {hA : IsStdNeck A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {hD : P1NDense hA δ h0 hmono} {As : SectionAtlas (E := E2) sphere3 ncMU}
    {x : (p1NEuSc hA δ h0 hmono hD) 0} {r r' : ℝ} (h : r ≤ r')
    (H : P1bwtRad hA δ h0 hmono hD As x r') : P1bwtRad hA δ h0 hmono hD As x r :=
  fun a ha0 ha => H a ha0 (ha.trans_le h)

/-- **The radii of the charts with one node.** -/
theorem p1brc16_rad_N {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
    {As : SectionAtlas (E := E2) sphere3 ncMU}
    (hd : ∀ i, ∀ q ∈ KP, ∀ W : S2, dist W ((extChartAt 𝓘(ℝ, E2)
      (As.center i)).symm (sphere3.place (As.center i) (As.ε i) q)) < 1 →
        W ∈ (extChartAt 𝓘(ℝ, E2) (As.center i)).source) :
    ∃ ρ > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < ρ →
      P1bwtRad hA δ h0 hmono hD As x (glSmall 8) ∧
        ∀ᶠ y in 𝓝 x, P1bxSmN δ h0 hmono hA hD y := by
  obtain ⟨ρ₁, hρ₁, h₁⟩ := p1brc14_nr_N hA δ h0 hmono hD
  obtain ⟨ρ₂, hρ₂, h₂⟩ := p1bwt_exists_neck hA δ h0 hmono hD (fun j => (hs1 j).ge) (ε := 1 / 8)
    (by norm_num) (by norm_num)
  exact ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun x hx =>
    ⟨p1brc14_rad hA δ h0 hmono hD hG hs1 hd (h₁ x (hx.trans_le (min_le_left _ _))) le_rfl,
      p1bwt_smN_near hA δ h0 hmono hD (fun j => (hs1 j).ge) (h₂ x (hx.trans_le (min_le_right _ _)))⟩⟩

/-- **The radii of the corner charts.** -/
theorem p1brc16_rad_C (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)
    (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) {As : SectionAtlas (E := E2) sphere3 ncMU}
    (hd : ∀ i, ∀ q ∈ KP, ∀ W : S2, dist W ((extChartAt 𝓘(ℝ, E2)
      (As.center i)).symm (sphere3.place (As.center i) (As.ε i) q)) < 1 →
        W ∈ (extChartAt 𝓘(ℝ, E2) (As.center i)).source) :
    ∃ r > 0, r ≤ glSmall 8 ∧ ∃ ρ > 0, ∀ ξ : (ntEuSc C) 0, ‖ξ‖ < ρ →
      (P1bwtRad (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C) As (p1ccPB h1 ξ) r ∧
        ∀ᶠ y in 𝓝 (p1ccPB h1 ξ),
          P1bxSmN C.δ C.h0 C.hmono (p1csA2_isStdNeck C) (p1ccD2 C) y) ∧
        ∀ a₁ ∈ t4kΛ, ‖a₁‖ < ntSpA1 C → P1brcRadC C As a₁ ξ r := by
  obtain ⟨ε, hε, r, hr, H⟩ := p1brc14_radC C hd
  obtain ⟨ρ₁, hρ₁, h₁⟩ := p1brc14_C0 C hσ hε
  obtain ⟨ρ₂, hρ₂, h₂⟩ := p1brc14_PB C h1
  obtain ⟨ρ₃, hρ₃, N₁, N₂, -, hN₂o, -, hN₂, h₃⟩ := p1cc_exists_adm hσ h1
  refine ⟨min r (glSmall 8), lt_min hr (glSmall_pos _), min_le_right _ _, min ρ₁ (min ρ₂ ρ₃),
    lt_min hρ₁ (lt_min hρ₂ hρ₃), fun ξ hξ => ⟨⟨?_, ?_⟩, fun a₁ ha₁ ha c hc hcr => ?_⟩⟩
  · exact p1brc14_rad (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C) (p1csA2_glueCharts C)
      (p1cc_s0A2 h1) hd (h₂ ξ (hξ.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      (min_le_right _ _)
  · have hm := (h₃ ξ (hξ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2.1
    filter_upwards [hN₂o.mem_nhds hm] with y hy
    obtain ⟨ζ, z1, z2⟩ := hN₂ y hy
    exact ⟨ζ, _, z1, z2⟩
  · exact H a₁ ha₁ ha ξ (h₁ ξ (hξ.trans_le (min_le_left _ _))) c hc (hcr.trans_le (min_le_left _ _))

/-- **One pair of radii for all families on the chosen charts.** -/
theorem p1brc16_exists_rad : ∃ ρ > 0, ∃ ρ' > 0, ∀ {nN nT nC : ℕ} (D : P1GData2 nN nT nC)
    (NF : P1GBNFit D), D.CT = p1mob8CT → D.CC₀ = p1mob8CC → NF.C = p1mob8CN →
      P1brcRadD D ρ ρ' := by
  obtain ⟨hs1, hL, -, -, -, hσ, -⟩ := p1corner_exists_chart.choose_spec
  have hN1 : ∀ j, (ntA2 p1mob8CN).s0 j = 1 := p1gb10_chart.choose_spec.2.1
  have hσ' : ∃ e : (p1gCC p1mob8CC p1mob8CT).s = 2,
      (p1gCC p1mob8CC p1mob8CT).σ = ntSig3 ∘ Fin.cast e := hσ
  obtain ⟨As, hAs, hd⟩ := p1brc14_exists_atlas
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨r, hr, hr8, ρ', hρ', HC⟩ := p1brc16_rad_C (p1gCC p1mob8CC p1mob8CT) hs1 hσ' hd
  by_cases hGN : GlueCharts (ntA2 p1mob8CN)
  · obtain ⟨ρ, hρ, HN⟩ := p1brc16_rad_N p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono p1mob9_hDN
      hGN hN1 hd
    refine ⟨ρ, hρ, ρ', hρ', fun {nN nT nC} D NF hD hD' hNC => ?_⟩
    have kN : ∀ {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
        {CT : NTChart sphTree2 ntCentre2} (hA : IsStdNeck A)
        (hD : P1NDense hA CT.δ CT.h0 CT.hmono), A = ntA2 p1mob8CN → CT = p1mob8CT →
        ∀ x : (p1NEuSc hA CT.δ CT.h0 CT.hmono hD) 0, ‖x‖ < ρ →
          P1bwtRad hA CT.δ CT.h0 CT.hmono hD As x (glSmall 8) ∧
            ∀ᶠ y in 𝓝 x, P1bxSmN CT.δ CT.h0 CT.hmono hA hD y := by
      rintro _ _ hA hD rfl rfl
      exact HN
    have kC : ∀ (CC : NTChart chain3 ntCentre3) (h1 : ∀ j, CC.A.s0 j = 1),
        CC = p1gCC p1mob8CC p1mob8CT → ∀ ξ : (ntEuSc CC) 0, ‖ξ‖ < ρ' →
        (P1bwtRad (p1csA2_isStdNeck CC) CC.δ CC.h0 CC.hmono (p1ccD2 CC) As (p1ccPB h1 ξ) r ∧
          ∀ᶠ y in 𝓝 (p1ccPB h1 ξ),
            P1bxSmN CC.δ CC.h0 CC.hmono (p1csA2_isStdNeck CC) (p1ccD2 CC) y) ∧
          ∀ a₁ ∈ t4kΛ, ‖a₁‖ < ntSpA1 CC → P1brcRadC CC As a₁ ξ r := by
      rintro _ _ rfl
      exact HC
    have hN := kN D.hA D.hDN (p1mob9_A_eq NF hNC) hD
    exact ⟨As, hAs, GS, r, hr, fun x hx => ⟨p1brc16_rad_mono hr8 (hN x hx).1, (hN x hx).2⟩,
      kC D.CC D.hC1 (by change p1gCC D.CC₀ D.CT = _; rw [hD, hD'])⟩
  · exact ⟨1, one_pos, ρ', hρ', fun D NF _ _ hNC =>
      absurd (p1mob9_A_eq NF hNC ▸ D.hG) hGN⟩

/-- **The conditions of the three statements are small.** -/
theorem p1brc16_small_rad : P1faSmall fun F =>
    (∃ R R' : p1Conf3 → ℝ, P1nc1RadD F.D R R' ∧ (∀ s j, F.D.rN s j ≤ R (F.D.cN s j)) ∧
      ∀ s j, F.D.rC s j ≤ R' (F.D.κC s j)) ∧
    ∃ ρ ρ' : ℝ, P1brcRadD F.D ρ ρ' ∧ (∀ s j, F.D.rN s j ≤ ρ) ∧ ∀ s j, F.D.rC s j ≤ ρ' := by
  obtain ⟨ρ, hρ, ρ', hρ', H⟩ := p1brc16_exists_rad
  have h : P1faSmall fun F => ∃ ρ ρ' : ℝ, P1brcRadD F.D ρ ρ' ∧ (∀ s j, F.D.rN s j ≤ ρ) ∧
      ∀ s j, F.D.rC s j ≤ ρ' :=
    ⟨{ p1faOne with
        N := fun _ _ => ρ, hN := fun _ _ => hρ, C := fun _ _ => ρ', hC := fun _ _ => hρ' },
      fun F hF => ⟨ρ, ρ', H F.D F.NF hF.CT hF.CC₀ hF.CN, hF.rN, hF.rC⟩⟩
  exact p1nc1_small_rad.and h

/-! ## 2. The three pairs -/

/-- **The pull-back of forms from `N_{s,j}` to `C_{s',j'}`** at the points over `a = 0`, on families
with small sizes (the field `NC` of `GWMemoir.P1bx27HalvesC`). -/
theorem p1brc_small_NC : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)) (s : Fin 3) (j : Fin F.nN) (s' : Fin 3)
    (j' : Fin F.nC) (x : (p1gbΨ F.D In h322 (.N s j)).O), x.down.1.1 = 0 →
    x ∈ p1bz8V F.D (.N s j) (.C s' j') →
    P1byHalf (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.NF.C))
      (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC))
      (p1bz8Tau F.D (.N s j) (.C s' j')) (p1bz8V F.D (.N s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (p1byReal F.CF In h322 F.hrN F.hrT F.hrC)
        (i := .N s j) (j := .C s' j') y y' t) x :=
  p1brc16_small_rad.mono fun F ⟨⟨_, _, HR, hN, hC⟩, _, _, Hb, hρ, hρ'⟩ In h322 s j s' j' x ha hx =>
    p1brc_half_NC F.CF In h322 F.hrN F.hrT F.hrC HR hN hC Hb hρ hρ' s j s' j' x ha hx

/-- **A point of `C_{s',j'}` in the overlap with `N_{s,j}`** over a gluing parameter `= 0` has
`a₁ ≠ 0`, `a₂ = 0`. -/
theorem p1brc_CN_type {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (s : Fin 3) (j : Fin nN) (s' : Fin 3)
    (j' : Fin nC) {x : (p1g2Psi D (.C s' j')).O} (ha : x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0)
    (hx : x ∈ p1nstV (p1g2Psi D (.C s' j')) (p1g2Psi D (.N s j))) :
    x.down.1.1.1 ≠ 0 ∧ x.down.1.1.2 = 0 := by
  obtain ⟨y, ⟨g⟩⟩ := hx
  have hn : ((p1g2Psi D (.C s' j')).obj x).1.dom.nodes.ncard = 1 ∨
      ((p1g2Psi D (.C s' j')).obj x).1.dom.nodes.ncard = 2 := by
    by_cases h₁ : x.down.1.1.1 = 0
    · by_cases h₂ : x.down.1.1.2 = 0
      · exact Or.inr (p1cc_nodes_00 (D.hRC s' j') isCutoff_stdCutoff (p1cuPt x.down) (p1cdTau s')
          h₁ h₂)
      · refine Or.inl ?_
        have e := p1CObjF_dom_01 (D.hRC s' j') isCutoff_stdCutoff (p1cuPt x.down) (p1cdTau s') h₁ h₂
        exact (congrArg (fun X : NodalSurface 3 => X.nodes.ncard) e).trans
          (p1cd01c_nodes_ncard (p1cdPar_c h₂ (p1co_half₂ (p1cuPt x.down))))
    · exact Or.inl ((p1nc1_nf_psiC s' j' x h₁).nodes_one (ha.resolve_left h₁))
  have hy : y.down.1.1 = 0 := by
    by_contra h0
    obtain ⟨hQ, f, -⟩ := (p1nc1_nf_psiN s j y).2 h0
    have h1 := (p1cd_nodes_ncard f).trans (p1cd_nodes_ncard g.symm.φ)
    have h2 : (p1nmSph (fun i => p1ncQ y.down.1.1 (p1ncLN s i)) hQ).nodes.ncard = 0 :=
      Set.ncard_empty _
    rw [h2] at h1
    omega
  have key : ∀ α : StableMap omS2 3 3 (D.CT.δ 0), α.dom = p1NDom0 s →
      StableMap.Iso α ((p1g2Psi D (.C s' j')).obj x).1 →
        x.down.1.1.1 ≠ 0 ∧ x.down.1.1.2 = 0 := by
    intro α hα f
    have f' := f.φ
    rw [hα] at f'
    exact (p1mx_type_N (D.hRC s' j') isCutoff_stdCutoff (p1cuPt x.down) f').2
  refine key _ ?_ g.symm
  change (p1nfObj s (D.hRN s j) y.down).dom = _
  rw [p1nfObj_of_zero s (D.hRN s j) y.down hy]; rfl

/-- **The pull-back of forms from `C_{s',j'}` to `N_{s,j}`** at the points with a gluing parameter
`= 0`, on families with small sizes (the field `CN` of `GWMemoir.P1bx27HalvesC`). -/
theorem p1brc_small_CN : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)) (s : Fin 3) (j : Fin F.nN) (s' : Fin 3)
    (j' : Fin F.nC) (x : (p1gbΨ F.D In h322 (.C s' j')).O),
    (x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0) → x ∈ p1bz8V F.D (.C s' j') (.N s j) →
    P1byHalf (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC))
      (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.NF.C))
      (p1bz8Tau F.D (.C s' j') (.N s j)) (p1bz8V F.D (.C s' j') (.N s j))
      (fun y y' t => P1Bz7Real.Geo (p1byReal F.CF In h322 F.hrN F.hrT F.hrC)
        (i := .C s' j') (j := .N s j) y y' t) x :=
  p1brc16_small_rad.mono fun F ⟨⟨_, _, HR, hN, hC⟩, _, _, Hb, hρ, hρ'⟩ In h322 s j s' j' x ha hx =>
    have h := p1brc_CN_type F.D s j s' j' ha hx
    p1brc_half_CN F.CF In h322 F.hrN F.hrT F.hrC HR hN hC Hb hρ hρ' s j s' j' x h.1 h.2 hx

/-- **The pull-back of forms between two corner charts** at the points with `a₁ ≠ 0`, `a₂ = 0`, on
families with small sizes (the field `CC` of `GWMemoir.P1bx27HalvesC` at these points). -/
theorem p1brc_small_CC10 : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)) (s : Fin 3) (j : Fin F.nC) (s' : Fin 3)
    (j' : Fin F.nC) (x : (p1gbΨ F.D In h322 (.C s j)).O), x.down.1.1.1 ≠ 0 → x.down.1.1.2 = 0 →
    x ∈ p1bz8V F.D (.C s j) (.C s' j') →
    P1byHalf (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC)) (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam F.D.CC))
      (p1bz8Tau F.D (.C s j) (.C s' j')) (p1bz8V F.D (.C s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (p1byReal F.CF In h322 F.hrN F.hrT F.hrC)
        (i := .C s j) (j := .C s' j') y y' t) x :=
  p1brc16_small_rad.mono fun F ⟨⟨_, _, HR, _, hC⟩, _, _, Hb, _, hρ'⟩ In h322 s j s' j' x h₁ h₂ hx =>
    p1brc_half_CC F.CF In h322 F.hrN F.hrT F.hrC HR hC Hb hρ' s j s' j' x h₁ h₂ hx

/-! ## 3. All pairs with a corner chart -/

/-- **`GWMemoir.P1bwtHalvesC` on families with small sizes.** -/
theorem p1brc_small_bwt : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
    P1bwtHalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC :=
  ((p1brc_small_NC.and p1brc_small_CN).and (p1brc_small_CC10.and p1buc_small_CC)).mono
    fun _ ⟨⟨h1, h2⟩, h3, h4⟩ In h322 =>
    { NC := fun s j s' j' x _ ha hx => h1 In h322 s j s' j' x ha hx
      CN := fun s j s' j' x _ ha hx => h2 In h322 s j s' j' x ha hx
      CC := fun s j s' j' _ x _ h₂ hx =>
        h4 In h322 s j s' j' x (fun h₁ => h3 In h322 s j s' j' x h₁ h₂ hx) h₂ hx }

/-- **`GWMemoir.P1bx27HalvesC` on families with small sizes**: at the points over a vanishing gluing
parameter the pull-back of forms is an sc-smooth local fibre map for all pairs with a corner
chart. -/
theorem p1brc_small_halvesC : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
    P1bx27HalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC :=
  (p1bwt_small_halvesC.and p1brc_small_bwt).mono fun _ H In h322 => H.1 In h322 (H.2 In h322)

/-- **The local pull-backs of forms for all pairs of nodal charts**, on families with small
sizes. -/
theorem p1brc_small_locW : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
    P1Bz8LocW F.CF In h322 F.hrN F.hrT F.hrC (p1byReal F.CF In h322 F.hrN F.hrT F.hrC) :=
  (p1bwt_small_loc.and p1brc_small_bwt).mono fun _ H In h322 => H.1 In h322 (H.2 In h322)

/-- **Families with these properties exist below all sizes.** -/
theorem p1brc_exists_fam (ρ : P1faSize) : ∃ F : P1FinFam, P1faFit ρ F ∧
    ((∃ R R' : p1Conf3 → ℝ, P1nc1RadD F.D R R' ∧ (∀ s j, F.D.rN s j ≤ R (F.D.cN s j)) ∧
      ∀ s j, F.D.rC s j ≤ R' (F.D.κC s j)) ∧
    ∃ ρ ρ' : ℝ, P1brcRadD F.D ρ ρ' ∧ (∀ s j, F.D.rN s j ≤ ρ) ∧ ∀ s j, F.D.rC s j ≤ ρ') ∧
    ∀ (In : P1G2TransIn F.D) (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
      P1bx27HalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC :=
  (p1brc16_small_rad.and p1brc_small_halvesC).exists_fit ρ

end GWMemoir
