import GWMemoir.P1BunG5

/-!
# The base retraction of the bundle `p1bgBundle` restricted to a smaller ball of gluing
parameters, and the pointwise hypotheses `P1BgPoint` there

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 (the filled
version of the Cauchy–Riemann section in the local coordinates of a chart, Propositions 4.7,
4.23, 4.25, pp. 102–121), read through the 2021 book, Definition 3.1.4 and Proposition 2.3.1.

For a base retraction `DB : P1BgBase O Φ` (`GWMemoir.P1BunN2Gen`: an sc-smooth retraction `r`
of an open `U` onto `O`, keeping the parameter) and `α > 0`, the restriction of `r` to
`U ∩ r⁻¹(W) ∩ W`, `W = {‖a‖ < α}` (`ScRetraction.restrictIn`), is a base retraction onto
`O ∩ W` (`p1gb6Res`), and:

* **`p1gb6_point_res`**: the pointwise hypotheses `P1BgPoint DB g e` at a point `e` with
  `‖e₁‖ < α` give `P1BgPoint (p1gb6Res DB α) g e`: the conditions are local at `e`, and the
  linearizations on the smaller domain are those on `U` (`scDeriv_eqOn_of_subset`,
  `Prop_4_7.of_subset`, `Prop_4_23.of_subset`, `Prop_4_25.of_subset`);
* **`p1gb6_prop_4_7_res`**: Proposition 4.7 for `g` on `U` gives it on the smaller domain;
* **`p1gb6_res_fredholm`**: with Proposition 4.7 for `g` on `U` and `P1BgPoint` at every smooth
  point of `O ∩ W`, the section of `p1bgBundle` over `O ∩ W` is sc-Fredholm with tame germs.

This is the form in which a chart on a smaller ball of gluing parameters is compared with a
chart on a larger one (`GWMemoir.P1BunG7`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

section Res

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V}

/-- The ball `{‖a‖ < α}` of gluing parameters, as a set of `V ⊕ W`. -/
def p1gb6Ball (α : ℝ) : Set ((parDom V W) 0) := {x | ‖x.1‖ < α}

lemma p1gb6_isOpen_ball (α : ℝ) : IsOpen (p1gb6Ball (V := V) (W := W) α) :=
  isOpen_lt (continuous_norm.comp continuous_fst) continuous_const

variable (DB : P1BgBase O Φ) (α : ℝ)

/-- **The base retraction on the smaller ball**: `r` on `U ∩ r⁻¹(W) ∩ W`, `W = {‖a‖ < α}`, a
retraction onto `O ∩ W` keeping the parameter. -/
def p1gb6Res : P1BgBase (O ∩ p1gb6Ball α) Φ where
  r := DB.r.restrictIn (p1gb6_isOpen_ball α)
  retract_eq := by rw [ScRetraction.restrictIn_retract, DB.retract_eq]
  isOpen := by
    have e : (DB.r.restrictIn (p1gb6_isOpen_ball α)).U = DB.r.U ∩ p1gb6Ball α := by
      ext u
      refine ⟨fun hu => ⟨hu.1.1, hu.2⟩, fun hu => ⟨⟨hu.1, ?_⟩, hu.2⟩⟩
      change ‖(DB.r u).1‖ < α
      rw [DB.fst u hu.1]; exact hu.2
    rw [e]; exact DB.isOpen.inter (p1gb6_isOpen_ball α)
  fst u hu := DB.fst u hu.1.1
  rad u hu := DB.rad u hu.1.1

lemma p1gb6_res_U_sub : (p1gb6Res DB α).r.U ⊆ DB.r.U := fun _ hy => hy.1.1

lemma p1gb6_mem_res_U {y : (parDom V W) 0} (hy : y ∈ DB.r.U) (hyα : ‖y.1‖ < α) :
    y ∈ (p1gb6Res DB α).r.U := by
  refine ⟨⟨hy, ?_⟩, hyα⟩
  change ‖(DB.r y).1‖ < α
  rw [DB.fst y hy]; exact hyα

variable {DB α}

/-- **Proposition 4.7 on the smaller domain.** -/
theorem p1gb6_prop_4_7_res {g : (parDom V W) 0 → Φ.X 0} (h47 : Prop_4_7 DB.r.U g) :
    Prop_4_7 (p1gb6Res DB α).r.U g :=
  h47.of_subset (p1gb6Res DB α).r.isScDomain (p1gb6_res_U_sub DB α)

/-- **`P1BgPoint` on the smaller domain**: the pointwise hypotheses at a smooth point `e` of the
domain of the restricted retraction pass from `DB` to `p1gb6Res DB α`. -/
theorem p1gb6_point_res {g : (parDom V W) 0 → Φ.X 0} (hg : IsScSmooth DB.r.U g)
    {e : (parDom V W) 0} (hes : e ∈ (parDom V W).smooth) (heU : e ∈ (p1gb6Res DB α).r.U)
    (h : P1BgPoint DB g e) : P1BgPoint (p1gb6Res DB α) g e := by
  have hsubU := p1gb6_res_U_sub DB α
  have hsub : (fun v => v + e) ⁻¹' (p1gb6Res DB α).r.U ⊆ (fun v => v + e) ⁻¹' DB.r.U :=
    fun v hv => hsubU hv
  have hU'o : IsOpen ((fun v => v + e) ⁻¹' (p1gb6Res DB α).r.U) :=
    (p1gb6Res DB α).isOpen.preimage (continuous_id.add continuous_const)
  have hU'D := (relOpen_of_isOpen hU'o).isScDomain
  have h0 : (0 : (parDom V W) 1) ∈
      (parDom V W).lvlSet ((fun v => v + e) ⁻¹' (p1gb6Res DB α).r.U) 1 := by
    change (parDom V W).toBase 1 0 + e ∈ (p1gb6Res DB α).r.U
    rw [map_zero, zero_add]; exact heU
  have hD := DB.r.isScDomain
  have hρ : IsScSmooth ((fun v => v + e) ⁻¹' DB.r.U) (fun v => DB.r (v + e) - e) :=
    p1b4_isScSmooth_transl DB.isOpen hes (f := fun x => DB.r x - e)
      (IsScSmooth.comp hD hD (isScSmooth_sub_const hes hD) DB.r.isScSmooth DB.r.mapsTo)
  have hσ : IsScSmooth ((fun v => v + e) ⁻¹' DB.r.U)
      (fun v => g (v + e) - Φ.P (v + e).1 0 (g (v + e))) :=
    p1b4_isScSmooth_transl DB.isOpen hes (p1bg_fill_smooth (D := DB) hg)
  obtain ⟨hfix, hker, hcoord⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hfix] with y hy hyU hP
    exact hy (hsubU hyU) hP
  · exact p1bg_kerEquiv_congr (scDeriv_eqOn_of_subset hU'D hsub hρ.isSc1 h0) rfl
      (scDeriv_eqOn_of_subset hU'D hsub hσ.isSc1 h0) hker
  · obtain ⟨A, H, h47, h423, h425, hAH, hA, B', X', hBX, hB, hAB, hXH, hkerB⟩ := hcoord
    refine ⟨A, H, h47.of_subset hU'D hsub, h423.of_subset hU'D hsub h47.1,
      h425.of_subset hU'D hsub h47.1.isSc1, hAH, hA, B', X', hBX, hB, hAB, hXH, ?_⟩
    intro v hv
    apply hkerB
    have e1 := scDeriv_eqOn_of_subset hU'D hsub h47.1.isSc1 h0
    change scDeriv _ _ 0 v = 0
    rw [← e1]
    exact hv

/-- The retract `O ∩ {‖a‖ < α}` of the restricted base is an sc-retract. -/
theorem p1gb6_isScRetract (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (α : ℝ) :
    IsScRetract (parDom V W) (univ ×ˢ univ) (O ∩ p1gb6Ball α) :=
  proposition_2_3_1_one hO (p1gb6_isOpen_ball α)

/-- **The section over `O ∩ {‖a‖ < α}` is sc-Fredholm with tame germs**, from Proposition 4.7
for `g` on the domain of `DB` and `P1BgPoint` for `DB` at the smooth points of `O ∩ {‖a‖ < α}`. -/
theorem p1gb6_res_fredholm (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
    (o₀ : ↥(O ∩ p1gb6Ball α)) {g : (parDom V W) 0 → Φ.X 0}
    (hgK : ∀ x ∈ O ∩ p1gb6Ball α, Φ.P x.1 0 (g x) = g x) (h47 : Prop_4_7 DB.r.U g)
    (hpt : ∀ e ∈ O ∩ p1gb6Ball α, e ∈ (parDom V W).smooth → P1BgPoint DB g e) :
    (p1bgBundle (p1gb6_isScRetract hO α) o₀ (p1gb6Res DB α)).IsScFredholmSection
        (p1bgSec hgK) ∧
      (p1bgBundle (p1gb6_isScRetract hO α) o₀ (p1gb6Res DB α)).IsScFredholmSectionTame
        (p1bgSec hgK) := by
  refine p1bg_isScFredholmSectionTame _ o₀ _ hgK (p1gb6_prop_4_7_res h47) fun e he hes => ?_
  have heU : e ∈ (p1gb6Res DB α).r.U := by
    have : e ∈ (p1gb6Res DB α).r.retract := by rw [(p1gb6Res DB α).retract_eq]; exact he
    exact (p1gb6Res DB α).r.retract_subset this
  exact p1gb6_point_res h47.1 hes heU (hpt e he hes)

end Res

end GWMemoir
