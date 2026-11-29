import GWMemoir.AreaHReg
import GWMemoir.AreaSecFamily

/-!
# The slice of vector-valued sections of class `H^{k,δ}`, for every symplectic form on `E`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definitions 3.6, 3.9,
Proposition 3.12, pp. 65–70), at the constant map `u ≡ q` from two spheres joined at a node
(`twoSpheres`), the target the model space `E` with **any** symplectic form `ω` (`Q = E`,
`ψ = id`, `exp_q(v) = q + v`).

The slice: sections `g₁, …, g_N : S = S² ⊔ S² → E`, vanishing on the discs `D_x ∪ D_y`,
linearly independent, whose linear combinations `∑ θ_i g_i` are of class `H^{k,δ}`
(`SobInvSec k δ`, `k ≥ 3`) and which are `C¹` at the nodal points (`AreaHSecData`).  The
sections are `η_{(c,θ)} = c + ∑ θ_i g_i`.  The condition `area_nonneg` of the glued maps is
`NodalSurface.area_eq_zero_of_C1` (`H³_loc ⊂ C¹`, the Poincaré lemma on `E` and Stokes for `C¹`
maps); this extends `GWMemoir.AreaSecFamily` (smooth sections, `ω` with constant coefficients).

* `areaHSecObj a (c, θ)`: the glued map `⊕_a exp_u(η_{(c,θ)})` as a stable map
  (`areaHGlued0`, `areaHGluedSa`); `areaHSecObj_area`: its area vanishes on every component.
* **`areaHSecObj_isFam`** (Definition 3.9): it represents `α_{(a,η_{(c,θ)})}`.
* **`areaHSec_proposition_3_12`** (Proposition 3.12 on this family).
* `AreaSecData.toH`: every smooth slice (`AreaSecData`) is such a slice, for `δ < 2π`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The slice of sections -/

/-- **The data of the slice**: a cut-off `β`, the centre `q`, sections `g₁, …, g_N : S → E`
vanishing on `D_x ∪ D_y` (off the core `nodeGoodCore`), linearly independent, `C¹` at the
nodal points, whose linear combinations are of class `H^{k,δ}`. -/
structure AreaHSecData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) (δ : ℝ) where
  β : ℝ → ℝ
  hβ : IsCutoff β
  q : E
  N : ℕ
  g : Fin N → twoSpheres.S → E
  sob : ∀ θ : EuclideanSpace ℝ (Fin N), SobInvSec k δ fun z => ∑ i, θ i • g i z
  nodeC1 : ∀ i, ∀ p ∈ twoSpheres.nodes, ∀ z ∈ p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (g i) z
  core : ∀ i z, z ∉ nodeGoodCore → g i z = 0
  indep : LinearIndependent ℝ g

namespace AreaHSecData

variable {k : ℕ} {δ : ℝ} (d : AreaHSecData E k δ)

/-- The parameters `(c, θ) ∈ E × ℝ^N` of the sections. -/
abbrev Par : Type := E × EuclideanSpace ℝ (Fin d.N)

/-- The variable part `∑ θ_i g_i`. -/
def h (θ : EuclideanSpace ℝ (Fin d.N)) (z : twoSpheres.S) : E := ∑ i, θ i • d.g i z

/-- **The section** `η_{(c,θ)} = c + ∑ θ_i g_i`. -/
def eta (x : d.Par) (z : twoSpheres.S) : E := x.1 + d.h x.2 z

variable {d}

lemma h_core (θ : EuclideanSpace ℝ (Fin d.N)) {z : twoSpheres.S} (hz : z ∉ nodeGoodCore) :
    d.h θ z = 0 := by
  simp [h, d.core _ z hz]

lemma h_continuous (θ : EuclideanSpace ℝ (Fin d.N)) : Continuous (d.h θ) := (d.sob θ).1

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

/-- The sections of the slice are of class `H^{k,δ}`. -/
lemma eta_sob (x : d.Par) : SobInvSec k δ (d.eta x) :=
  sobInv_regular_zero (d.sob x.2) x.1

/-- The sections of the slice are `C¹` at the nodal points. -/
lemma eta_nodeC1 (x : d.Par) :
    ∀ p ∈ twoSpheres.nodes, ∀ z ∈ p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (d.eta x) z :=
  fun p hp z hz => contMDiffAt_const.add (contMDiffAt_finsetSum fun i _ =>
    (contMDiffAt_const : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 (fun _ : twoSpheres.S => x.2 i) z).smul
      (d.nodeC1 i p hp z hz))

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

end AreaHSecData

/-- **Every smooth slice is a slice of class `H^{k,δ}`** for `δ < 2π`. -/
def AreaSecData.toH (d : AreaSecData E) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) :
    AreaHSecData E k δ where
  β := d.β
  hβ := d.hβ
  q := d.q
  N := d.N
  g := d.g
  sob θ := sobInvSec_of_smooth (AreaSecData.h_smooth θ) hδ
  nodeC1 i p _ z _ := by
    have e : nodeU_glued0 (Equiv.refl E) 0 (d.g i) = d.g i := by
      funext z; simp [nodeU_glued0, nodeSec_exp]
    have : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (nodeU_glued0 (Equiv.refl E) 0 (d.g i)) :=
      (nodeSec_contMDiff_zero (d.smooth i) 0).of_le (WithTop.coe_le_coe.2 le_top)
    rw [e] at this
    exact this z
  core := d.core
  indep := d.indep

/-! ## 2. The stable maps of the slice -/

section Obj

variable (om : SymplecticForm E E) (k : ℕ) {δ : ℝ} (hk : 3 ≤ k) (d : AreaHSecData E k δ)

/-- **The stable maps of the slice**: `areaHSecObj a (c, θ)` is the glued map
`⊕_a exp_u(η_{(c,θ)})` on `S_a`, `a ∈ B_{1/2}`: `twoSpheres` for `a = 0`, `nodeSa_surf a` for
`a ≠ 0`. -/
def areaHSecObj (a : nodeGoodBall) (x : d.Par) : StableMap om 4 k δ :=
  if h : (a : ℂ) = 0 then
    areaHGlued0 k om hk d.q (AreaHSecData.eta_sob x) (AreaHSecData.eta_nodeC1 x)
      (AreaHSecData.eta_match x)
  else areaHGluedSa k om d.hβ hk a h (nodeGood_norm_lt a) d.q (AreaHSecData.eta_sob x)

variable {om k hk d}

lemma areaHSecObj_dom (a : nodeGoodBall) (x : d.Par) :
    (areaHSecObj om k hk d a x).dom = nodeGoodDom a := by
  unfold areaHSecObj
  split_ifs with h
  · exact (nodeGoodDom_zero h).symm
  · exact (nodeGoodDom_ne h).symm

/-- The area of the glued maps of the slice vanishes on every component. -/
theorem areaHSecObj_area (a : nodeGoodBall) (x : d.Par) (z : (areaHSecObj om k hk d a x).dom.S) :
    (areaHSecObj om k hk d a x).dom.area om (areaHSecObj om k hk d a x).u z = 0 :=
  (areaHSecObj om k hk d a x).dom.area_eq_zero_of_C1 om (by
    by_cases h0 : (a : ℂ) = 0
    · have e : areaHSecObj om k hk d a x = areaHGlued0 k om hk d.q (AreaHSecData.eta_sob x)
          (AreaHSecData.eta_nodeC1 x) (AreaHSecData.eta_match x) := by
        rw [areaHSecObj, dif_pos h0]
      rw [e]
      exact areaH_contMDiff_glued0 hk d.q (AreaHSecData.eta_sob x) (AreaHSecData.eta_nodeC1 x)
    · have e : areaHSecObj om k hk d a x = areaHGluedSa k om d.hβ hk a h0 (nodeGood_norm_lt a)
          d.q (AreaHSecData.eta_sob x) := by
        rw [areaHSecObj, dif_neg h0]
      rw [e]
      exact areaH_contMDiff_u d.hβ hk h0 (nodeGood_norm_lt a) d.q (AreaHSecData.eta_sob x)) z

/-- **`areaHSecObj a (c, θ)` represents `α_{(a,η_{(c,θ)})}`** (Definition 3.9, `nodeSa_IsFam`). -/
theorem areaHSecObj_isFam (a : nodeGoodBall) (x : d.Par) :
    nodeSa_IsFam (Equiv.refl E) d.q d.β (areaHSecObj om k hk d a x) a (nodeGood_norm_lt a)
      (d.eta x) := by
  unfold nodeSa_IsFam
  split_ifs with h0
  · rw [areaHSecObj, dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · rw [areaHSecObj, dif_neg h0]
    exact ⟨rfl, fun z => nodeSec_u_Psi d.hβ h0 (nodeGood_norm_lt a) d.q (d.eta x) z⟩

/-- **Proposition 3.12 on the slice**: an isomorphism `areaHSecObj a x → areaHSecObj a' x'` forces
`a = a'`, `x = x'`; every automorphism of `areaHSecObj a x` is the identity. -/
theorem areaHSec_proposition_3_12 {a a' : nodeGoodBall} {x x' : d.Par} :
    (Nonempty ((areaHSecObj om k hk d a x).Iso (areaHSecObj om k hk d a' x')) →
        a = a' ∧ x = x') ∧
      ∀ g : (areaHSecObj om k hk d a x).Iso (areaHSecObj om k hk d a x),
        g = StableMap.Iso.refl _ := by
  have H := memoir_proposition_3_12_node d.hβ (nodeGood_norm_lt a) (nodeGood_norm_lt a')
    (AreaHSecData.eta_mem_K (nodeGood_norm_lt a) x)
    (AreaHSecData.eta_mem_K (nodeGood_norm_lt a') x')
    (areaHSecObj_isFam (om := om) (k := k) (hk := hk) a x)
    (areaHSecObj_isFam (om := om) (k := k) (hk := hk) a' x')
  refine ⟨fun hf => ?_, H.2⟩
  obtain ⟨h1, h2, -⟩ := H.1 hf
  exact ⟨Subtype.ext h1, AreaHSecData.eta_injective h2⟩

theorem areaHSec_iso {a a' : nodeGoodBall} {x x' : d.Par}
    (f : (areaHSecObj om k hk d a x).Iso (areaHSecObj om k hk d a' x')) : a = a' ∧ x = x' :=
  areaHSec_proposition_3_12.1 ⟨f⟩

theorem areaHSec_aut_eq_refl {a : nodeGoodBall} {x : d.Par}
    (f : (areaHSecObj om k hk d a x).Iso (areaHSecObj om k hk d a x)) :
    f = StableMap.Iso.refl _ :=
  (areaHSec_proposition_3_12 (a' := a) (x' := x)).2 f

theorem areaHSecObj_injective {a a' : nodeGoodBall} {x x' : d.Par}
    (h : areaHSecObj om k hk d a x = areaHSecObj om k hk d a' x') : a = a' ∧ x = x' := by
  have f : (areaHSecObj om k hk d a x).Iso (areaHSecObj om k hk d a' x') := by
    rw [← h]; exact StableMap.Iso.refl _
  exact areaHSec_iso f

end Obj

end GWMemoir
