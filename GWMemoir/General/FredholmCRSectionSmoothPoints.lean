import GWMemoir.General.FredholmCRSectionPoint
import GWMemoir.General.CRSectionLifted

/-!
# The Cauchy–Riemann section on the parameter set of a good uniformizing family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §§4.2–4.5, pp. 101–122: Propositions 4.7, 4.8,
4.12, 4.23 and 4.25.

Let `O` be the parameter set of a good uniformizing family, `K̂ → O` the strong bundle of the lifted family and
`f̂` the filled section.  The Cauchy–Riemann section is `q ↦ (q, f̂(q))`, since `ρ_a f̂(q) = f̂(q)` for `q ∈ O` and
`Ξ(q, f̂(q)) = ∂̄_J(α_q)`.

* `UniformizingDomain.crVal`: the value `f̂(q)` as an element of the fibre `L(q)`;
  `UniformizingDomain.lift_crVal`: the section `q ↦ (q, f̂(q))`.
* **`UniformizingDomain.CRSectionEstimates`**: the statements of Propositions 4.7, 4.23 and 4.25 for `f̂` on `O`, the
  last two at every smooth point.
* **`UniformizingDomain.prop_4_7_section`**, **`UniformizingDomain.chartProps`**: with them, the section of `K̂ → O` is
  regularizing, and has the chart data of Proposition 4.8 at every smooth point of `O`.
* `UniformizingDomain.exists_subset`, `UniformizingDomain.crSectionEstimates_of_nhds`: it suffices to have the
  statements near the centre, since `O` may be taken small.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongBundle
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}
  {J : AlmostComplexStructure E Q}

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom}

namespace UniformizingDomain

variable (V : D.UniformizingDomain o hβ hT) (hU : D.IsShort J)

lemma isScRetract_params : IsScRetract D.ParSp (univ ×ˢ univ) (D.params o hβ) :=
  isScRetract_core_inter_prod _ D.isOpen_parOpen

/-- `ρ_a f̂(a, v, η) = f̂(a, v, η)` on the set (3.1). -/
lemma hatFam_fill {q : D.ParSp 0} (hq : q ∈ D.params o hβ) :
    (D.hatFam J o hβ).P q.1 0 (fill hβ hU q) = fill hβ hU q :=
  (fill_mem_hatTotal hU hq).2

/-- **The value of the Cauchy–Riemann section** in the fibre `L(q)`. -/
def crVal (q : (uniformizer V).O) : (V.bundleData J).rep.L q :=
  ⟨ULift.up (fill hβ hU (show V.Space from q).down.1), (mem_bundleData_L q _).2
    (mem_hatFibre_zero.2 (fill_mem_hatTotal hU (show V.Space from q).down.2.1))⟩

lemma crVal_down (q : (uniformizer V).O) :
    (V.crVal hU q).1.down = fill hβ hU (show V.Space from q).down.1 := rfl

/-- **The section `q ↦ (q, f̂(q))`** of `K̂ → O`. -/
theorem lift_crVal : (fun q : (uniformizer V).O => (V.bundleData J).lift q (V.crVal hU q)) =
    p1bgSec (O := V.dom) (Φ := V.formFam J) (g := fill hβ hU)
      fun _ hx => hatFam_fill hU hx.1 := by
  funext q
  refine (V.bundleData J).ext ((V.bundleData J).p_lift q _) ?_
  exact ((V.bundleData J).ι_lift q _).trans rfl

/-- **Propositions 4.7, 4.23 and 4.25 for the filled section** on the parameter set `O` of a good uniformizing family:
`f̂` is regularizing on a neighbourhood of `O`, and at every smooth point `e` of `O` it has, near `e`, the
linearizations and the estimates of the two propositions for the splitting `{(a, v, 0)} ⊕ {(0, 0, η)}`.  At the centre
`e = 0` the second statement is that of the two propositions (`filledEstimates_zero_iff`). -/
structure CRSectionEstimates : Prop where
  regularizing : Prop_4_7 (D.fillOpen J o hβ ∩ V.W) (fill hβ hU)
  estimates : ∀ (e : D.ParSp 0) (he : e ∈ D.ParSp.smooth), e ∈ V.dom →
    ∃ N : Set (D.ParSp 0), IsOpen N ∧ e ∈ N ∧ N ⊆ D.fillOpen J o hβ ∩ V.W ∧
      ∃ hf : IsScSmooth N (fill hβ hU), FilledEstimates N (fill hβ hU)
        (parFst (α.dom.nodes → ℂ) D.family.𝔡.E D.Eu) (parSnd (α.dom.nodes → ℂ) D.family.𝔡.E D.Eu) he hf

variable {V hU} (hE : V.CRSectionEstimates hU)

include hE in
/-- **Proposition 4.7** for the section `q ↦ (q, f̂(q))` of `K̂ → O`: it is sc-smooth and regularizing. -/
theorem prop_4_7_section :
    Prop_4_7_section (V.bundleData J).B fun q => (V.bundleData J).lift q (V.crVal hU q) := by
  rw [lift_crVal]
  have h47 : Prop_4_7 ((D.fillBase J o hβ).interOpen V.isOpen).r.U (fill hβ hU) :=
    Prop_4_7.of_subset ((D.fillBase J o hβ).interOpen V.isOpen).r.isScDomain
      (show ((D.fillBase J o hβ).interOpen V.isOpen).r.U ⊆ D.fillOpen J o hβ ∩ V.W from
        fun _ hy => ⟨hy.1.1, hy.2⟩) hE.regularizing
  exact prop_4_7_section_of_subset V.isScRetract ⟨0, V.zero_mem_dom⟩
    ((D.fillBase J o hβ).interOpen V.isOpen) V.isScRetract ⟨0, V.zero_mem_dom⟩ (V.bundleBase J) isOpen_univ
    (inter_univ _).symm _ _
    (p1bg_prop_4_7_section V.isScRetract ⟨0, V.zero_mem_dom⟩ _ (fun _ hx => hatFam_fill hU hx.1) h47)

include hE in
/-- **Proposition 4.8** at every smooth point of `O`: the chart data for the section `q ↦ (q, f̂(q))` of `K̂ → O`, with the
filled version `f̂` in the coordinates centred at the point. -/
theorem chartProps {x : V.Space} (hx : x ∈ V.polyfold.smoothSet) :
    ChartProps (B := (V.bundleData J).B) (fun q => (V.bundleData J).lift q (V.crVal hU q)) x := by
  rw [lift_crVal]
  obtain ⟨⟨e, heV⟩⟩ := x
  have he : e ∈ D.ParSp.smooth := (MPolyfold.mem_smoothSet_iff
    ((saUPolyR V.isScRetract ⟨0, V.zero_mem_dom⟩).isChart_of_mem (mem_singleton _)) (mem_univ _)).1 hx
  obtain ⟨N, hN, heN, hNs, hf, hest⟩ := hE.estimates e he heV
  have hNU : N ⊆ (D.fillBase J o hβ).r.U := hNs.trans inter_subset_left
  have hb : D.ParSp.toBase 1 (ncMap_lift he 1) = e := ncMap_toBase_lift he 1
  have hker := exists_fillComplement_equiv (J := J) o hβ hU (q := ncMap_lift he 1)
    (by rw [hb]; exact hNU heN)
  rw [hb] at hker
  exact chartProps_of_filledEstimates isScRetract_params (D.fillBase J o hβ)
    ((isScSmooth_fill hβ hU).of_subset (D.fillBase J o hβ).r.isScDomain (fillOpen_subset o hβ))
    heV.1 he
    (fun y hy hP => p1bg_r_eq_self _ (mem_params_of_fixed hU (fillOpen_subset o hβ hy) hP))
    hker hN heN hNU
    (hE.regularizing.of_subset (relOpen_of_isOpen hN).isScDomain hNs)
    (isScSplitting_par₂ _ _ _) hest (fun K _ hK => exists_splitting_of_le_smooth K hK)
    V.isScRetract ⟨0, V.zero_mem_dom⟩ (V.bundleBase J) V.isOpen rfl _ heV

/-! ## Smaller parameter sets -/

variable (V hU) in
/-- **The set `O` may be taken as small as we like**: every neighbourhood `U₀` of the centre contains a parameter set
of a good uniformizing family for the same good data. -/
theorem exists_subset {U₀ : Set (D.ParSp 0)} (h₀ : IsOpen U₀) (h0 : (0 : D.ParSp 0) ∈ U₀) :
    ∃ V' : D.UniformizingDomain o hβ hT, V'.W ⊆ V.W ∩ U₀ := by
  have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
  refine ⟨⟨V.W ∩ ⋂ g : StableMap.Iso α α, D.act g ⁻¹' U₀,
    V.isOpen.inter (isOpen_iInter_of_finite fun g => h₀.preimage (D.continuous_act g)),
    ⟨V.zero_mem, mem_iInter.2 fun g => ?_⟩, fun g p hp hpW => ⟨V.invariant g p hp hpW.1,
      mem_iInter.2 fun g' => ?_⟩, fun q q' hq hq' => V.canonical q q' hq.1 hq'.1⟩, fun p hp => ⟨hp.1, ?_⟩⟩
  · change D.act g 0 ∈ U₀
    have e : D.act g 0 = 0 := by
      refine D.ext_par ?_ ?_
      · rw [surfPar_act]; exact D.family.act_zero (D.incl g)
      · have hz : D.secOf 0 = 0 := by
          change D.centre.sec (D.incE 0) = 0
          rw [map_zero, map_zero]
        rw [secOf_act, hz]; rfl
    rw [e]; exact h0
  · change D.act g' (D.act g p) ∈ U₀
    rw [← D.act_mul]; exact mem_iInter.1 hpW.2 (g' * g)
  · have := mem_iInter.1 hp.2 1
    change D.act 1 p ∈ U₀ at this
    rwa [D.act_one] at this

/-- **It suffices to have the estimates near the centre**: if `f̂` is regularizing on an open neighbourhood `U₀` of `0`
and the statements of Propositions 4.23 and 4.25 hold at the smooth points of `U₀`, then they hold on every parameter
set `O ⊆ U₀`. -/
theorem crSectionEstimates_of_nhds {U₀ : Set (D.ParSp 0)} (h₀ : IsOpen U₀)
    (h47 : Prop_4_7 (D.fillOpen J o hβ ∩ U₀) (fill hβ hU))
    (hest : ∀ (e : D.ParSp 0) (he : e ∈ D.ParSp.smooth), e ∈ D.params o hβ → e ∈ U₀ →
      ∃ N : Set (D.ParSp 0), IsOpen N ∧ e ∈ N ∧ N ⊆ D.fillOpen J o hβ ∧
        ∃ hf : IsScSmooth N (fill hβ hU), FilledEstimates N (fill hβ hU)
          (parFst (α.dom.nodes → ℂ) D.family.𝔡.E D.Eu) (parSnd (α.dom.nodes → ℂ) D.family.𝔡.E D.Eu) he hf)
    (hV : V.W ⊆ U₀) : V.CRSectionEstimates hU where
  regularizing := Prop_4_7.of_subset
    (relOpen_of_isOpen ((D.fillBase J o hβ).isOpen.inter V.isOpen)).isScDomain
    (inter_subset_inter_right _ hV) h47
  estimates e he heV := by
    obtain ⟨N, hN, heN, hNs, hf, h⟩ := hest e he heV.1 (hV heV.2)
    exact ⟨N ∩ V.W, hN.inter V.isOpen, ⟨heN, heV.2⟩, inter_subset_inter_left _ hNs, _,
      h.mono (hN.inter V.isOpen) inter_subset_left⟩

end UniformizingDomain

end GoodData

end GWMemoir.General
