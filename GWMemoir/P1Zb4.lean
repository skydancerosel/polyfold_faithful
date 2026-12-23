import GWMemoir.P1Zb3

/-!
# The local pull-backs of forms on families which need not cover

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58) and
Proposition 3.39 (p. 98), for families of charts on the chosen tree charts (`GWMemoir.P1zbFam`).

* `p1zb_small_hemi`, `p1zb_small_halves`: the conditions at the glued and at the nodal points;
* **`p1zb_small_locW`**: `GWMemoir.P1Bz8LocW` for all families of small size, covering or not;
* `p1zbB X In h i`: the bundle chart with forms of the chart `i`;
  **`p1zb_small_one`**: all charts of one family of small size are comparable.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

theorem p1zb_small_hemi : P1zbSmall fun X => P1bvgHemi X.F := by
  obtain ⟨r₁, hr₁, h1⟩ := p1bvg_exists_rad p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    p1mob9_hDN fun j => (p1mob9_h1N j).ge
  obtain ⟨r₂, hr₂, h2⟩ := p1bvg_exists_rad (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono (p1nb_dense p1mob8CT) fun j => (p1mob9_hT1 j).ge
  obtain ⟨r₃, hr₃, h3⟩ := p1bvg_exists_radC (p1gCC p1mob8CC p1mob8CT)
  have hle : P1NBLe p1mob8CT := by
    obtain ⟨F₀, hF₀⟩ := p1fa_exists_fit p1faOne
    exact hF₀.CT ▸ F₀.D.hle
  have h2' : ∀ u : (ntEuSc p1mob8CT) 0, ‖u‖ < r₂ →
      P1bvgClose (p1NPre p1NLoc (ntKEta p1mob8CT u)) := fun u hu => by
    rw [← p1bw_kEta p1mob8CT hle u]
    exact h2 _ (by rw [p1nb_norm_incl]; exact hu)
  refine ⟨⟨fun _ => r₁, fun _ => r₂, fun _ => r₃, fun _ => hr₁, fun _ => hr₂, fun _ => hr₃⟩,
    fun X hF => ⟨fun s j u hu => h1 u (hu.trans_le (hF.rN s j)), fun j u hu =>
      h2' u (hu.trans_le (hF.rT j)), fun s j u hu => h3 u (hu.trans_le (hF.rC s j))⟩⟩

/-- **The pull-backs of forms at the points with a vanishing gluing parameter.** -/
theorem p1zb_small_halves : P1zbSmall fun X => ∀ (In : P1G2TransIn X.F)
    (h322 : Theorem_3_22 (p1g2UC X.F) (p1g2TD X.F In)),
    P1bvgHalvesZ (NF := X.NF) (TF := X.TF) X.CF In h322 X.hrN X.hrT X.hrC := by
  obtain ⟨rb, hrb, HNN⟩ := p1bx20_exists_rb
  obtain ⟨R, hR0, hR⟩ := p1by_exists_rhoN hrb
  obtain ⟨rt, hrt, HTT⟩ := p1bx26_exists_rb
  obtain ⟨S, hS0, hS⟩ := p1tt_exists_rhoT
  obtain ⟨N₁, C₁, hN₁, hC₁, HNC⟩ := p1nc1_exists_rho
  obtain ⟨ρ₁, hρ₁, ρ₁', hρ₁', HNC'⟩ := p1brc16_exists_rad
  obtain ⟨T₂, C₂, hT₂, hC₂, HTC⟩ := p1tc1_exists_rho
  obtain ⟨ρ₂, hρ₂, ρ₂', hρ₂', HTC'⟩ := p1bwt_exists_radD
  obtain ⟨C₃, hC₃, HCC⟩ := p1cc_exists_rhoC
  obtain ⟨ρ₃, hρ₃, HCC'⟩ := p1buc17_exists_rad
  refine ⟨⟨fun c => min (R c) (min (N₁ c) ρ₁), fun c => min (min (S c) rt) (min (T₂ c) ρ₂),
    fun c => min (min (C₁ c) ρ₁') (min (min (C₂ c) ρ₂') (min (C₃ c) ρ₃)),
    fun c => lt_min (hR0 c) (lt_min (hN₁ c) hρ₁),
    fun c => lt_min (lt_min (hS0 c) hrt) (lt_min (hT₂ c) hρ₂),
    fun c => lt_min (lt_min (hC₁ c) hρ₁') (lt_min (lt_min (hC₂ c) hρ₂') (lt_min (hC₃ c) hρ₃))⟩,
    fun X hF In h322 => ?_⟩
  have n1 : ∀ s j, X.F.rN s j ≤ R (X.F.cN s j) := fun s j => (hF.rN s j).trans (min_le_left _ _)
  have n2 : ∀ s j, X.F.rN s j ≤ N₁ (X.F.cN s j) := fun s j =>
    (hF.rN s j).trans ((min_le_right _ _).trans (min_le_left _ _))
  have n3 : ∀ s j, X.F.rN s j ≤ ρ₁ := fun s j =>
    (hF.rN s j).trans ((min_le_right _ _).trans (min_le_right _ _))
  have t1 : ∀ j, X.F.rT j ≤ S (X.F.cT j) := fun j =>
    (hF.rT j).trans ((min_le_left _ _).trans (min_le_left _ _))
  have t2 : ∀ j, X.F.rT j ≤ rt := fun j =>
    (hF.rT j).trans ((min_le_left _ _).trans (min_le_right _ _))
  have t3 : ∀ j, X.F.rT j ≤ T₂ (X.F.cT j) := fun j =>
    (hF.rT j).trans ((min_le_right _ _).trans (min_le_left _ _))
  have t4 : ∀ j, X.F.rT j ≤ ρ₂ := fun j =>
    (hF.rT j).trans ((min_le_right _ _).trans (min_le_right _ _))
  have c1 : ∀ s j, X.F.rC s j ≤ C₁ (X.F.κC s j) := fun s j =>
    (hF.rC s j).trans ((min_le_left _ _).trans (min_le_left _ _))
  have c2 : ∀ s j, X.F.rC s j ≤ ρ₁' := fun s j =>
    (hF.rC s j).trans ((min_le_left _ _).trans (min_le_right _ _))
  have c3 : ∀ s j, X.F.rC s j ≤ C₂ (X.F.κC s j) := fun s j =>
    (hF.rC s j).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have c4 : ∀ s j, X.F.rC s j ≤ ρ₂' := fun s j =>
    (hF.rC s j).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have c5 : ∀ s j, X.F.rC s j ≤ C₃ (X.F.κC s j) := fun s j =>
    (hF.rC s j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have c6 : ∀ s j, X.F.rC s j ≤ ρ₃ := fun s j =>
    (hF.rC s j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have K1 := HNC X.F X.NF rfl rfl rfl
  have K2 := HNC' X.F X.NF rfl rfl rfl
  have K3 := HTC X.F rfl rfl
  obtain ⟨K4, K5⟩ := HTC' X.F rfl rfl
  have K6 := HCC X.F rfl rfl
  obtain ⟨hσ, K7⟩ := HCC' X.F rfl rfl
  exact
    { NN := fun s j j' _ x _ ha hx => p1by_half_NN_zero (HNN X.F X.NF rfl rfl).2
        (hR X.F X.NF rfl rfl) n1 X.hrN s j j' x hx ha
      NC := fun s j s' j' x _ ha hx => p1brc_half_NC X.CF In h322 X.hrN X.hrT X.hrC K1 n2 c1 K2
        n3 c2 s j s' j' x ha hx
      CN := fun s j s' j' x _ ha hx =>
        have h := p1brc_CN_type X.F s j s' j' ha hx
        p1brc_half_CN X.CF In h322 X.hrN X.hrT X.hrC K1 n2 c1 K2 n3 c2 s j s' j' x h.1 h.2 hx
      TT := fun j j' _ x _ ha hx => p1bx26_half_TT X.CF In h322 X.hrN X.hrT X.hrC (HTT _ rfl) t2
        (hS X.F rfl) t1 j j' x ha hx
      TC := fun j s j' x _ ha hx => p1bwt_half_TC X.CF In h322 X.hrN X.hrT X.hrC K4 K3 t3 c3 K5
        t4 c4 j s j' x ha hx
      CT := fun j s j' x _ ha hx =>
        have h₂ := p1bwt_CT_type X.F j s j' hx
        p1bwt_half_CT X.CF In h322 X.hrN X.hrT X.hrC K4 K3 t3 c3 K5 t4 c4 j s j' x
          (ha.resolve_right h₂) h₂ hx
      CC := fun s j s' j' _ x _ ha hx => by
        by_cases h₂ : x.down.1.1.2 = 0
        · by_cases h₁ : x.down.1.1.1 = 0
          · exact p1buc17_half_CC X.CF In h322 X.hrN X.hrT X.hrC K6 c5 hσ K7 c6 s j s' j' x
              (Prod.ext h₁ h₂) hx
          · exact p1brc_half_CC X.CF In h322 X.hrN X.hrT X.hrC K1 c1 K2 c2 s j s' j' x h₁ h₂ hx
        · exact p1bwt_half_CC X.CF In h322 X.hrN X.hrT X.hrC K4 K3 c3 K5 c4 s j s' j' x
            (ha.resolve_right h₂) h₂ hx }

/-- **The local pull-backs of forms for all pairs of nodal charts**, on families of small size. -/
theorem p1zb_small_locW : P1zbSmall fun X => ∀ (In : P1G2TransIn X.F)
    (h322 : Theorem_3_22 (p1g2UC X.F) (p1g2TD X.F In)),
    P1Bz8LocW X.CF In h322 X.hrN X.hrT X.hrC (p1byReal X.CF In h322 X.hrN X.hrT X.hrC) :=
  (p1zb_small_hemi.and p1zb_small_halves).mono fun X H In h322 =>
    p1by_loc_of_halves (p1bvg_halves_of_zero X.CF In h322 X.hrN X.hrT X.hrC (H.2 In h322)
      (p1bvg_halvesNe X.CF In h322 X.hrN X.hrT X.hrC H.1))

/-- **The bundle chart with forms of the chart `i`** of the family `X`. -/
abbrev p1zbB (X : P1zbFam) (In : P1G2TransIn X.F)
    (h : Theorem_3_22 (p1g2UC X.F) (p1g2TD X.F In)) (i : P1GIdx X.nN X.nT X.nC) : P1zbB p1zfd :=
  p1zbCh X.CF In h X.hrN X.hrT X.hrC i

/-- **All charts of one family of small size are comparable**, with the bundles, the forms and
`∂̄_J`. -/
theorem p1zb_small_one : P1zbSmall fun X => ∀ (In : P1G2TransIn X.F)
    (h : Theorem_3_22 (p1g2UC X.F) (p1g2TD X.F In)) (i j : P1GIdx X.nN X.nT X.nC),
    P1zbLoc (p1zbB X In h i) (p1zbB X In h j) :=
  p1zb_small_locW.mono fun X H In h i j => p1zb_loc_fam X.CF In h X.hrN X.hrT X.hrC (H In h) i j

end GWMemoir
