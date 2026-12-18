import GWMemoir.P1CornerObjMap
import GWMemoir.P1CornerRegCmp
import GWMemoir.NTP312CoordAll
import GWMemoir.P1NP312Inj
import GWMemoir.P1CornerCR

/-!
# The corner charts: readings at the nodes and the splicing inverse

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69),
Theorem 2.49 (p. 50) and Definition 3.9 (p. 70), for the corner charts of `M̄₀,₃(ℙ¹, 1)` on the
chain `chain3` (`GWMemoir.P1CornerObjMap`), with a chart `C : NTChart chain3 ntCentre3` whose
necks start at `s₀ = 1`.

## The points over `a = 0`

* `p1ci_eta_inj`: the section `η_x` determines `x` (`secRep_unique`);
* **`p1ci_map00_inj`**: for `C.L = p1NLoc`, `p1CMapE00 C κ x = p1CMapE00 C κ x'` implies
  `x = x'` (`M_κ` and the local addition are injective).

## The readings on the necks

With `s₀ = 1` and the standard neck charts, the pair of `η` at the node `j` of the tree layer
(`ntpcPair`, `GWMemoir.NTP312Coord`) is the pair of the standard disks of the reading of `η` at
that node (`GWMemoir.P1CornerGlueNeck`):

* **`p1ci_pair0`**: at the main–ghost node, `ntpcPair C η p1ccrMG = (ζ₁ ∘ σ_x, ζ₁ ∘ σ_y)`,
  `ζ₁ = p1cgZeta1 η`;
* **`p1ci_pair1`**: at the ghost–ghost node, `ntpcPair C η p1ccrGG = (ζ₂ ∘ σ_x, ζ₂ ∘ σ_y)`,
  `ζ₂ = p1cgZeta2 η`;
* `p1ci_glue_eq`: equal glued sections `nodeSec_G β b ζ`, `nodeSec_G β b ζ'` on the image of
  `Z_b` give equal glued functions `⊕_b`;
* `p1ci_caps0`, `p1ci_caps1`: the discs `|χ| ≤ e^{-2π}` at the ends of the nodes lie in the caps
  `ntpcCaps C j`;
* **`p1ci_eqOn_caps0`**, **`p1ci_eqOn_caps1`**: in the splicing core, equal glued sections at a
  node with `a_j ≠ 0` give `η = η'` on the caps of that node (`ntpc_coord`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The points over `a = 0` -/

section Zero

variable (C : NTChart chain3 ntCentre3)

/-- **The section `η_x` determines `x`.** -/
theorem p1ci_eta_inj {x x' : (ntEuSc C) 0} (h : ntocEta C x = ntocEta C x') : x = x' := by
  have hr := (ntocEta_spec C x).2.2.1
  have hr' := (ntocEta_spec C x').2.2.1
  rw [← h] at hr'
  exact Subtype.ext (secRep_unique (A := C.ntAtlas) hr hr')

/-- `M_κ ∘ exp_{c.fold}(η)` at a point determines `η` there, for the local addition `p1NLoc`. -/
theorem p1ci_eta_of_map00 (κ : p1Conf3) {η η' : Section E2 chain3.X} {y : chain3.X.S}
    (h : p1CMap00 p1NLoc κ η y = p1CMap00 p1NLoc κ η' y) : η y = η' y :=
  p1np_ex_inj (p1Mob_injective κ h)

/-- **Type `00`: the map determines the point**: for `C.L = p1NLoc`,
`M_κ ∘ exp_{c.fold}(η_x) = M_κ ∘ exp_{c.fold}(η_{x'})` implies `x = x'`. -/
theorem p1ci_map00_inj (hL : C.L = p1NLoc) (κ : p1Conf3) {x x' : (ntEuSc C) 0}
    (h : p1CMapE00 C κ x = p1CMapE00 C κ x') : x = x' := by
  unfold p1CMapE00 at h
  rw [hL] at h
  exact p1ci_eta_inj C (funext fun y => p1ci_eta_of_map00 κ (congrFun h y))

end Zero

/-! ## 2. The readings on the necks -/

section Read

lemma p1ci_fold_main (z : S2) : ntCentre3.fold (NTSph.comp chain3.k 0 z) = z := by
  rw [ntCentre3.fold_comp_apply, p1cg_u_main]

lemma p1ci_fold_ghost {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    ntCentre3.fold (NTSph.comp chain3.k v z) = pt 2 := by
  rw [ntCentre3.fold_comp_apply, p1cg_u_ghost hv]

/-- The reading `Γ⁻¹η` on the main sphere is `p1cgZetaA η`. -/
lemma p1ci_down_main (η : Section E2 chain3.X) (z : S2) :
    ntDown ntCentre3 1 η (NTSph.comp chain3.k 0 z) = p1cgZetaA η z := by
  change (1 : ℝ) • tangentCoordChange 𝓘(ℝ, E2) (ntCentre3.fold (NTSph.comp chain3.k 0 z))
    (pt 2 : S2) (ntCentre3.fold (NTSph.comp chain3.k 0 z)) (η (NTSph.comp chain3.k 0 z)) = _
  rw [one_smul, p1ci_fold_main]
  rfl

/-- The reading `Γ⁻¹η` on a ghost is `η`. -/
lemma p1ci_down_ghost (η : Section E2 chain3.X) {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    ntDown ntCentre3 1 η (NTSph.comp chain3.k v z) = η (NTSph.comp chain3.k v z) := by
  change (1 : ℝ) • tangentCoordChange 𝓘(ℝ, E2) (ntCentre3.fold (NTSph.comp chain3.k v z))
    (pt 2 : S2) (ntCentre3.fold (NTSph.comp chain3.k v z)) (η (NTSph.comp chain3.k v z)) = _
  rw [one_smul, p1ci_fold_ghost hv]
  exact tangentCoordChange_self (mem_extChartAt_source _)

lemma p1ci_flip_pt2 : rotS ntFlip (pt 2) = -pt 2 := by
  conv_lhs => rw [← ntFlip_rotS_neg_pt2]
  exact p1cg_flip_flip _

variable (C : NTChart chain3 ntCentre3)

lemma p1ci_polarX0 (p : ℝ × ℝ) :
    chain3.X.polar (C.A.hol (ntNodeX C.A p1ccrMG)) p =
      NTSph.comp chain3.k 0 (nodeU_chart.symm (expPolar p)) :=
  ntoc_polar_eq C.hA _ (ntNodeX_spec C.A p1ccrMG) p

lemma p1ci_polarY0 (p : ℝ × ℝ) :
    chain3.X.polar (C.A.hol (ntNodeY C.A p1ccrMG)) p =
      NTSph.comp chain3.k 1 (nodeU_chart.symm (expPolar p)) :=
  ntoc_polar_eq C.hA _ (ntNodeY_spec C.A p1ccrMG) p

lemma p1ci_polarX1 (p : ℝ × ℝ) :
    chain3.X.polar (C.A.hol (ntNodeX C.A p1ccrGG)) p =
      NTSph.comp chain3.k 1 (rotS ntFlip (nodeU_chart.symm (expPolar p))) := by
  rw [ntoc_polar_eq C.hA _ (ntNodeX_spec C.A p1ccrGG) p]
  exact congrArg (NTSph.comp chain3.k 1) (p1cr_sgnHol_false_symm _)

lemma p1ci_polarY1 (p : ℝ × ℝ) :
    chain3.X.polar (C.A.hol (ntNodeY C.A p1ccrGG)) p =
      NTSph.comp chain3.k 2 (nodeU_chart.symm (expPolar p)) :=
  ntoc_polar_eq C.hA _ (ntNodeY_spec C.A p1ccrGG) p

lemma p1ci_nodeX0 : C.A.node (ntNodeX C.A p1ccrMG) = NTSph.comp chain3.k 0 (pt 2) :=
  ntNodeX_spec C.A p1ccrMG

lemma p1ci_nodeY0 : C.A.node (ntNodeY C.A p1ccrMG) = NTSph.comp chain3.k 1 (pt 2) :=
  ntNodeY_spec C.A p1ccrMG

lemma p1ci_nodeX1 :
    C.A.node (ntNodeX C.A p1ccrGG) = NTSph.comp chain3.k 1 (rotS ntFlip (pt 2)) := by
  rw [ntNodeX_spec C.A p1ccrGG, p1ci_flip_pt2]
  rfl

lemma p1ci_nodeY1 : C.A.node (ntNodeY C.A p1ccrGG) = NTSph.comp chain3.k 2 (pt 2) :=
  ntNodeY_spec C.A p1ccrGG

variable (h1 : ∀ j, C.A.s0 j = 1)

include h1

/-- **The pair at the main–ghost node is the pair of the reading `ζ₁`.** -/
theorem p1ci_pair0 (η : Section E2 chain3.X) :
    ntpcPair C η p1ccrMG = nodeU_pair nodeU_stdDisks (p1cgZeta1 η) := by
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · obtain ⟨⟨s, hs⟩, τ⟩ := z
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    change ntpcRd C η (ntNodeX C.A p1ccrMG) (s + C.A.s0 (ntNodeX C.A p1ccrMG), t) =
      p1cgZeta1 η (nodeU_stdDisks.σx (⟨s, hs⟩, (t : S1)))
    rw [saU_σx s hs t, polar_nodeChart_inl, h1, ntpcRd, p1ci_polarX0, p1ci_down_main]
    rfl
  · obtain ⟨⟨s, hs⟩, τ⟩ := z
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    change ntpcRd C η (ntNodeY C.A p1ccrMG) (-s + C.A.s0 (ntNodeY C.A p1ccrMG), -t) =
      p1cgZeta1 η (nodeU_stdDisks.σy (⟨s, hs⟩, (t : S1)))
    rw [saU_σy s hs t, polar_nodeChart_inr, h1, ntpcRd, p1ci_polarY0,
      p1ci_down_ghost η (by decide)]
    rfl

/-- **The pair at the ghost–ghost node is the pair of the reading `ζ₂`.** -/
theorem p1ci_pair1 (η : Section E2 chain3.X) :
    ntpcPair C η p1ccrGG = nodeU_pair nodeU_stdDisks (p1cgZeta2 η) := by
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · obtain ⟨⟨s, hs⟩, τ⟩ := z
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    change ntpcRd C η (ntNodeX C.A p1ccrGG) (s + C.A.s0 (ntNodeX C.A p1ccrGG), t) =
      p1cgZeta2 η (nodeU_stdDisks.σx (⟨s, hs⟩, (t : S1)))
    rw [saU_σx s hs t, polar_nodeChart_inl, h1, ntpcRd, p1ci_polarX1,
      p1ci_down_ghost η (by decide)]
    rfl
  · obtain ⟨⟨s, hs⟩, τ⟩ := z
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    change ntpcRd C η (ntNodeY C.A p1ccrGG) (-s + C.A.s0 (ntNodeY C.A p1ccrGG), -t) =
      p1cgZeta2 η (nodeU_stdDisks.σy (⟨s, hs⟩, (t : S1)))
    rw [saU_σy s hs t, polar_nodeChart_inr, h1, ntpcRd, p1ci_polarY1,
      p1ci_down_ghost η (by decide)]
    rfl

/-! ## 3. The caps of the nodes -/

omit h1 in
/-- A point of the disc `|χ| ≤ e^{-2π}` is `e₂` or `χ⁻¹(e^{-2π(s + it)})` with `s ≥ 1`. -/
lemma p1ci_disc_cases {z : S2} (hz : nodeSa_disc z) :
    z = pt 2 ∨ ∃ p : ℝ × ℝ, 1 ≤ p.1 ∧ z = nodeU_chart.symm (expPolar p) := by
  by_cases h2 : z = pt 2
  · exact Or.inl h2
  · obtain ⟨⟨s, τ⟩, hs, hq⟩ := (nodeSa_mem_range_ep_iff z).2 ⟨hz, h2⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    refine Or.inr ⟨(s + 1, t), by simp only; linarith, ?_⟩
    rw [← hq, saU_ep]

/-- **The discs at the ends of the main–ghost node lie in its caps.** -/
theorem p1ci_caps0 {z : S2} (hz : nodeSa_disc z) :
    NTSph.comp chain3.k 0 z ∈ ntpcCaps C p1ccrMG ∧
      NTSph.comp chain3.k 1 z ∈ ntpcCaps C p1ccrMG := by
  rcases p1ci_disc_cases hz with rfl | ⟨p, hp, rfl⟩
  · exact ⟨Or.inl (Or.inl (Or.inl (p1ci_nodeX0 C).symm)),
      Or.inl (Or.inl (Or.inr (p1ci_nodeY0 C).symm))⟩
  · refine ⟨Or.inl (Or.inr ⟨p, by rw [h1]; exact hp, p1ci_polarX0 C p⟩),
      Or.inr ⟨p, by rw [h1]; exact hp, p1ci_polarY0 C p⟩⟩

/-- **The discs at the ends of the ghost–ghost node lie in its caps**: on the first ghost the
disc around `-e₂ = r(e₂)`. -/
theorem p1ci_caps1 {z : S2} (hz : nodeSa_disc z) :
    NTSph.comp chain3.k 1 (rotS ntFlip z) ∈ ntpcCaps C p1ccrGG ∧
      NTSph.comp chain3.k 2 z ∈ ntpcCaps C p1ccrGG := by
  rcases p1ci_disc_cases hz with rfl | ⟨p, hp, rfl⟩
  · exact ⟨Or.inl (Or.inl (Or.inl (p1ci_nodeX1 C).symm)),
      Or.inl (Or.inl (Or.inr (p1ci_nodeY1 C).symm))⟩
  · refine ⟨Or.inl (Or.inr ⟨p, by rw [h1]; exact hp, p1ci_polarX1 C p⟩),
      Or.inr ⟨p, by rw [h1]; exact hp, p1ci_polarY1 C p⟩⟩

omit h1 in
/-- **Equal glued sections on the image of `Z_b` give equal glued functions `⊕_b`.** -/
theorem p1ci_glue_eq {β : ℝ → ℝ} (hβ : IsCutoff β) {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < 1 / 2)
    {ζ ζ' : twoSpheres.S → E2}
    (h : ∀ p : ℝ × S1, p.1 ∈ Icc 0 (glLength b) →
      nodeSec_G β b ζ (nodeU_chart.symm (nodeU_ep p)) =
        nodeSec_G β b ζ' (nodeU_chart.symm (nodeU_ep p))) :
    glue β (glLength b) (glTwist b) (nodeU_pair nodeU_stdDisks ζ) =
      glue β (glLength b) (glTwist b) (nodeU_pair nodeU_stdDisks ζ') := by
  funext z
  rw [p1np_glue_eq hβ hb0 hb, p1np_glue_eq hβ hb0 hb]
  exact h _ z.1.2

/-! ## 4. The splicing inverse at the two nodes -/

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

omit h1 in
lemma p1ci_norm_par {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) : ‖p1ccrPar a‖ < ntSpA1 C := by
  rwa [LinearIsometryEquiv.norm_map]

omit h1 in
lemma p1ci_half₁ {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) : ‖a.1‖ < 1 / 2 :=
  ntSpA1_half C (ntSp_coord C (p1ci_norm_par C ha) p1ccrMG)

omit h1 in
lemma p1ci_half₂ {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) : ‖a.2‖ < 1 / 2 :=
  ntSpA1_half C (ntSp_coord C (p1ci_norm_par C ha) p1ccrGG)

include hβ

/-- **The splicing inverse at the main–ghost node**: for `x`, `x'` in the splicing core over
`(a₁, a₂)`, `‖(a₁, a₂)‖ < a₁(C)`, `a₁ ≠ 0`, equal glued sections `nodeSec_G β a₁ ζ₁` of the
readings `ζ₁` of `η_x`, `η_{x'}` on the image of `Z_{a₁}` give `η_x = η_{x'}` on the caps of the
node. -/
theorem p1ci_eqOn_caps0 {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) (ha0 : a.1 ≠ 0)
    {x x' : (ntEuSc C) 0} (hx : ntProj C hβ (p1ccrPar a) x = x)
    (hx' : ntProj C hβ (p1ccrPar a) x' = x')
    (h : ∀ p : ℝ × S1, p.1 ∈ Icc 0 (glLength a.1) →
      nodeSec_G β a.1 (p1cgZeta1 (ntocEta C x)) (nodeU_chart.symm (nodeU_ep p)) =
        nodeSec_G β a.1 (p1cgZeta1 (ntocEta C x')) (nodeU_chart.symm (nodeU_ep p))) :
    EqOn (ntocEta C x) (ntocEta C x') (ntpcCaps C p1ccrMG) := by
  obtain ⟨hc, hm, hr, -⟩ := ntocEta_spec C x
  obtain ⟨hc', hm', hr', -⟩ := ntocEta_spec C x'
  have hg : glue β (glLength a.1) (glTwist a.1) (ntpcPair C (ntocEta C x) p1ccrMG) =
      glue β (glLength a.1) (glTwist a.1) (ntpcPair C (ntocEta C x') p1ccrMG) := by
    rw [p1ci_pair0 C h1, p1ci_pair0 C h1]
    exact p1ci_glue_eq hβ ha0 (p1ci_half₁ C ha) h
  exact ntpc_coord C hβ (p1ci_norm_par C ha) (j := p1ccrMG) ha0 hx hx' hc hc' hm hm' hr hr' hg

/-- **The splicing inverse at the ghost–ghost node**: as `p1ci_eqOn_caps0`, for `a₂ ≠ 0` and the
readings `ζ₂`. -/
theorem p1ci_eqOn_caps1 {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) (ha0 : a.2 ≠ 0)
    {x x' : (ntEuSc C) 0} (hx : ntProj C hβ (p1ccrPar a) x = x)
    (hx' : ntProj C hβ (p1ccrPar a) x' = x')
    (h : ∀ p : ℝ × S1, p.1 ∈ Icc 0 (glLength a.2) →
      nodeSec_G β a.2 (p1cgZeta2 (ntocEta C x)) (nodeU_chart.symm (nodeU_ep p)) =
        nodeSec_G β a.2 (p1cgZeta2 (ntocEta C x')) (nodeU_chart.symm (nodeU_ep p))) :
    EqOn (ntocEta C x) (ntocEta C x') (ntpcCaps C p1ccrGG) := by
  obtain ⟨hc, hm, hr, -⟩ := ntocEta_spec C x
  obtain ⟨hc', hm', hr', -⟩ := ntocEta_spec C x'
  have hg : glue β (glLength a.2) (glTwist a.2) (ntpcPair C (ntocEta C x) p1ccrGG) =
      glue β (glLength a.2) (glTwist a.2) (ntpcPair C (ntocEta C x') p1ccrGG) := by
    rw [p1ci_pair1 C h1, p1ci_pair1 C h1]
    exact p1ci_glue_eq hβ ha0 (p1ci_half₂ C ha) h
  exact ntpc_coord C hβ (p1ci_norm_par C ha) (j := p1ccrGG) ha0 hx hx' hc hc' hm hm' hr hr' hg

end Read

end GWMemoir
