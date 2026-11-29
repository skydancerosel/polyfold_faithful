import GWMemoir.AreaExact

/-!
# The good uniformizing family at the nodal constant map, on a slice of vector-valued sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definitions 3.6, 3.9,
Proposition 3.12, pp. 65–70), at the constant map `u ≡ q` from two spheres joined at a node
(`twoSpheres`), the target the model space `E` with a symplectic form of constant coefficients
(`ConstSymp E`; `Q = E`, `ψ = id`, `exp_q(v) = q + v`).

The slice: smooth sections `g₁, …, g_N : S = S² ⊔ S² → E`, vanishing on the discs
`D_x ∪ D_y`, linearly independent (`AreaSecData`).  The sections are
`η_{(c,θ)} = c + ∑ θ_i g_i`, `c ∈ E`, `θ ∈ ℝ^N` (`AreaSecData.eta`); `(a, η_{(c,θ)})` lies in the
splicing core `K` for every `a ∈ B_{1/2}`.  Unlike the slice of `GWMemoir.NodeSecFamily`, the
values of `η` need not lie on a line: the condition `area_nonneg` of the glued maps is
`NodalSurface.area_eq_zero_of_isConstant` (Stokes for `∫ u*ω₀`, `GWMemoir.AreaStokes`).

* `areaSecObj a (c, θ)`: the glued map `⊕_a exp_u(η_{(c,θ)})` as a stable map
  (`areaGlued0`, `areaGluedSa`); `areaSecObj_area`: its area vanishes on every component.
* **`areaSecObj_isFam`** (Definition 3.9): it represents `α_{(a,η_{(c,θ)})}`.
* **`areaSec_proposition_3_12`** (Proposition 3.12 on this family): an isomorphism
  `areaSecObj a x → areaSecObj a' x'` forces `(a', x') = (a, x)`, and every automorphism is the
  identity (`memoir_proposition_3_12_node`, and `(c, θ) ↦ η_{(c,θ)}` is injective).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- The symplectic forms on `E` with constant coefficients. -/
abbrev ConstSymp : Type := {om : SymplecticForm E E // om.IsConstant}

/-! ## 1. The slice of sections -/

/-- **The data of the slice**: a cut-off `β`, the centre `q`, smooth sections
`g₁, …, g_N : S → E` vanishing on `D_x ∪ D_y` (off the core `nodeGoodCore`), linearly
independent. -/
structure AreaSecData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  β : ℝ → ℝ
  hβ : IsCutoff β
  q : E
  N : ℕ
  g : Fin N → twoSpheres.S → E
  smooth : ∀ i, NodeSecSmooth (g i)
  core : ∀ i z, z ∉ nodeGoodCore → g i z = 0
  indep : LinearIndependent ℝ g

namespace AreaSecData

variable (d : AreaSecData E)

/-- The parameters `(c, θ) ∈ E × ℝ^N` of the sections. -/
abbrev Par : Type := E × EuclideanSpace ℝ (Fin d.N)

/-- The variable part `∑ θ_i g_i`. -/
def h (θ : EuclideanSpace ℝ (Fin d.N)) (z : twoSpheres.S) : E := ∑ i, θ i • d.g i z

/-- **The section** `η_{(c,θ)} = c + ∑ θ_i g_i`. -/
def eta (x : d.Par) (z : twoSpheres.S) : E := x.1 + d.h x.2 z

variable {d}

lemma h_smooth (θ : EuclideanSpace ℝ (Fin d.N)) : NodeSecSmooth (d.h θ) := by
  constructor
  · exact contMDiff_finsetSum fun i _ => ContMDiff.smul
      (contMDiff_const : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun _ : S2 => θ i) (d.smooth i).1
  · exact contMDiff_finsetSum fun i _ => ContMDiff.smul
      (contMDiff_const : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun _ : S2 => θ i) (d.smooth i).2

lemma h_core (θ : EuclideanSpace ℝ (Fin d.N)) {z : twoSpheres.S} (hz : z ∉ nodeGoodCore) :
    d.h θ z = 0 := by
  simp [h, d.core _ z hz]

lemma h_continuous (θ : EuclideanSpace ℝ (Fin d.N)) : Continuous (d.h θ) := by
  have h1 := (h_smooth θ).1.continuous
  have h2 := (h_smooth θ).2.continuous
  exact continuous_sum_dom.2 ⟨h1, h2⟩

lemma eta_of_not_mem (x : d.Par) {z : twoSpheres.S} (hz : z ∉ nodeGoodCore) :
    d.eta x z = x.1 := by
  simp [eta, h_core x.2 hz]

lemma eta_match (x : d.Par) : d.eta x nodeU_x = d.eta x nodeU_y := by
  rw [eta_of_not_mem x NodeSecData.not_mem_core_x, eta_of_not_mem x NodeSecData.not_mem_core_y]

/-- **The sections of the slice are distinct**: `(c, θ) ↦ η_{(c,θ)}` is injective. -/
theorem eta_injective : Injective d.eta := by
  intro x x' he
  have hc : x.1 = x'.1 := by
    have := congrFun he nodeU_x
    rwa [eta_of_not_mem x NodeSecData.not_mem_core_x,
      eta_of_not_mem x' NodeSecData.not_mem_core_x] at this
  have hh : ∀ z, d.h x.2 z = d.h x'.2 z := fun z => by
    have := congrFun he z
    simpa only [eta, hc, add_right_inj] using this
  have hθ : ∀ i, x.2 i - x'.2 i = 0 := by
    refine Fintype.linearIndependent_iff.1 d.indep (fun i => x.2 i - x'.2 i) ?_
    funext z
    have := hh z
    simp only [h] at this
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib,
      this, sub_self, Pi.zero_apply]
  refine Prod.ext hc ?_
  ext i
  exact sub_eq_zero.1 (hθ i)

/-- **The sections of the slice lie in the splicing core** `K` for every `a ∈ B_{1/2}`. -/
theorem eta_mem_K {a : ℂ} (ha : ‖a‖ < 1 / 2) (x : d.Par) :
    (a, d.eta x) ∈ nodeU_K nodeU_stdDisks d.β := by
  have hK := nodeGood_const_mem_K (β := d.β) ha x.1
  have hpair : nodeU_pair nodeU_stdDisks (d.eta x) =
      nodeU_pair nodeU_stdDisks (fun _ => x.1 : twoSpheres.S → E) := by
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · exact eta_of_not_mem x (NodeSecData.not_mem_core_σx p)
    · exact eta_of_not_mem x (NodeSecData.not_mem_core_σy p)
  refine ⟨ha, nodeU_mem_sec_of_continuous _
    (continuous_const.add (h_continuous x.2)) (eta_match x), fun h0 => ?_⟩
  rw [hpair]; exact hK.2.2 h0

/-- The sections of the slice are smooth. -/
lemma eta_smooth (x : d.Par) : NodeSecSmooth (d.eta x) :=
  ⟨contMDiff_const.add (h_smooth x.2).1, contMDiff_const.add (h_smooth x.2).2⟩

/-- For `θ ≠ 0` the section is not constant. -/
theorem eta_nonconst (x : d.Par) (hθ : x.2 ≠ 0) : ∃ z z', d.eta x z ≠ d.eta x z' := by
  by_contra hne
  push Not at hne
  apply hθ
  have hh : ∀ z, d.h x.2 z = 0 := fun z => by
    have := hne z nodeU_x
    rw [eta_of_not_mem x NodeSecData.not_mem_core_x] at this
    simpa only [eta, add_eq_left] using this
  have := Fintype.linearIndependent_iff.1 d.indep (fun i => x.2 i) (by
    funext z
    have := hh z
    simpa [h] using this)
  ext i
  exact this i

end AreaSecData

/-! ## 2. The stable maps of the slice -/

section Obj

variable (om : ConstSymp E) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) (d : AreaSecData E)

/-- **The stable maps of the slice**: `areaSecObj a (c, θ)` is the glued map
`⊕_a exp_u(η_{(c,θ)})` on `S_a`, `a ∈ B_{1/2}`: `twoSpheres` for `a = 0`, `nodeSa_surf a` for
`a ≠ 0`. -/
def areaSecObj (a : nodeGoodBall) (x : d.Par) : StableMap om.1 4 k δ :=
  if h : (a : ℂ) = 0 then
    areaGlued0 om.1 om.2 k hδ d.q (AreaSecData.eta_smooth x) (AreaSecData.eta_match x)
  else areaGluedSa om.1 om.2 k hδ d.hβ a h (nodeGood_norm_lt a) d.q (AreaSecData.eta_smooth x)

variable {om k hδ d}

lemma areaSecObj_dom (a : nodeGoodBall) (x : d.Par) :
    (areaSecObj om k hδ d a x).dom = nodeGoodDom a := by
  unfold areaSecObj
  split_ifs with h
  · exact (nodeGoodDom_zero h).symm
  · exact (nodeGoodDom_ne h).symm

/-- The area of the glued maps of the slice vanishes on every component. -/
theorem areaSecObj_area (a : nodeGoodBall) (x : d.Par) (z : (areaSecObj om k hδ d a x).dom.S) :
    (areaSecObj om k hδ d a x).dom.area om.1 (areaSecObj om k hδ d a x).u z = 0 := by
  by_cases h0 : (a : ℂ) = 0
  · have e : areaSecObj om k hδ d a x =
        areaGlued0 om.1 om.2 k hδ d.q (AreaSecData.eta_smooth x) (AreaSecData.eta_match x) := by
      rw [areaSecObj, dif_pos h0]
    revert z; rw [e]; intro z
    exact twoSpheres.area_eq_zero_of_isConstant om.2
      ((nodeSec_contMDiff_zero (AreaSecData.eta_smooth x) d.q).of_le area_two_le_top) z
  · have e : areaSecObj om k hδ d a x = areaGluedSa om.1 om.2 k hδ d.hβ a h0 (nodeGood_norm_lt a)
        d.q (AreaSecData.eta_smooth x) := by
      rw [areaSecObj, dif_neg h0]
    revert z; rw [e]; intro z
    exact (nodeSa_surf a h0 (nodeGood_norm_lt a)).area_eq_zero_of_isConstant om.2
      ((nodeSec_contMDiff_u d.hβ h0 (nodeGood_norm_lt a) d.q
        (AreaSecData.eta_smooth x)).of_le area_two_le_top) z

/-- **`areaSecObj a (c, θ)` represents `α_{(a,η_{(c,θ)})}`** (Definition 3.9, `nodeSa_IsFam`). -/
theorem areaSecObj_isFam (a : nodeGoodBall) (x : d.Par) :
    nodeSa_IsFam (Equiv.refl E) d.q d.β (areaSecObj om k hδ d a x) a (nodeGood_norm_lt a)
      (d.eta x) := by
  unfold nodeSa_IsFam
  split_ifs with h0
  · rw [areaSecObj, dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · rw [areaSecObj, dif_neg h0]
    exact ⟨rfl, fun z => nodeSec_u_Psi d.hβ h0 (nodeGood_norm_lt a) d.q (d.eta x) z⟩

/-- **Proposition 3.12 on the slice**: an isomorphism `areaSecObj a x → areaSecObj a' x'` forces
`a = a'`, `x = x'`; every automorphism of `areaSecObj a x` is the identity. -/
theorem areaSec_proposition_3_12 {a a' : nodeGoodBall} {x x' : d.Par} :
    (Nonempty ((areaSecObj om k hδ d a x).Iso (areaSecObj om k hδ d a' x')) →
        a = a' ∧ x = x') ∧
      ∀ g : (areaSecObj om k hδ d a x).Iso (areaSecObj om k hδ d a x),
        g = StableMap.Iso.refl _ := by
  have H := memoir_proposition_3_12_node d.hβ (nodeGood_norm_lt a) (nodeGood_norm_lt a')
    (AreaSecData.eta_mem_K (nodeGood_norm_lt a) x) (AreaSecData.eta_mem_K (nodeGood_norm_lt a') x')
    (areaSecObj_isFam (om := om) (k := k) (hδ := hδ) a x)
    (areaSecObj_isFam (om := om) (k := k) (hδ := hδ) a' x')
  refine ⟨fun hf => ?_, H.2⟩
  obtain ⟨h1, h2, -⟩ := H.1 hf
  exact ⟨Subtype.ext h1, AreaSecData.eta_injective h2⟩

theorem areaSec_iso {a a' : nodeGoodBall} {x x' : d.Par}
    (f : (areaSecObj om k hδ d a x).Iso (areaSecObj om k hδ d a' x')) : a = a' ∧ x = x' :=
  areaSec_proposition_3_12.1 ⟨f⟩

theorem areaSec_aut_eq_refl {a : nodeGoodBall} {x : d.Par}
    (f : (areaSecObj om k hδ d a x).Iso (areaSecObj om k hδ d a x)) :
    f = StableMap.Iso.refl _ :=
  (areaSec_proposition_3_12 (a' := a) (x' := x)).2 f

theorem areaSecObj_injective {a a' : nodeGoodBall} {x x' : d.Par}
    (h : areaSecObj om k hδ d a x = areaSecObj om k hδ d a' x') : a = a' ∧ x = x' := by
  have f : (areaSecObj om k hδ d a x).Iso (areaSecObj om k hδ d a' x') := by
    rw [← h]; exact StableMap.Iso.refl _
  exact areaSec_iso f

end Obj

end GWMemoir
