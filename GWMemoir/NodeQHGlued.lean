import GWMemoir.NodeQHStokes
import GWMemoir.NodeQReg
import GWMemoir.AreaQGlued

/-!
# The glued maps into `Q` of sections of class `H^{k,δ₀}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.4, 3.9 and
Proposition 3.12 (pp. 4, 66–69), at the constant map `u ≡ q` from two spheres joined at a node
into a finite-dimensional manifold `Q`, read in the chart `φ_q` at `q`.  The sections `η` are of
class `H^{k,δ₀}` (`SobInvSec k δ₀`: continuous, of class `(k, δ₀)` at the nodal points in the
sense of the library's `IsClassNear`, `H^k_loc` elsewhere), `k ≥ 3`, `0 < δ₀ ≤ 2π`, with values
in the ball `‖v‖ < r_q` (`NodeQSmall`); they are not assumed smooth, nor `C¹` at the nodal
points.

* `nodeQH_regular_zero`, `nodeQH_regular_sa`: the glued maps `exp_u(η) = φ_q⁻¹ ∘ (φ_q(q) + η)`
  over `a = 0` and `nodeQ_u a = φ_q⁻¹ ∘ nodeSec_u a` over `a ≠ 0` are continuous, of class
  `(k, δ₀)` at the nodal points and `H^k_loc` elsewhere: the readings of the case `Q = E`
  (`sobInv_regular_zero`, `memoir_glued_regular_node_sob`) composed with `φ_q⁻¹`
  (`nodeQH_isClassNear`, `nodeQH_isHlocNear`).
* `nodeQH_area0`, `nodeQH_areaSa`: their area vanishes on every component, for every symplectic
  form `ω` on `Q`, by Stokes with punctures read in the chart (`nodeQH_area_eq_zero`).
* `nodeQHGlued0`, `nodeQHGluedSa`: the glued maps as stable maps of class `(k, δ₀)`.
* **`nodeQH_glued_stableMap`**: for every `(a, η)` in the splicing core `K` with `η` small and of
  class `H^{k,δ₀}`, a stable map into `(Q, ω)` represents `α_{(a,η)}` (`nodeQ_IsFam`), with
  vanishing area; **`nodeQH_glued_proposition_3_12`**: Proposition 3.12 for these maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {k : ℕ} {δ : ℝ} {η : twoSpheres.S → E}

/-! ## 1. Regularity -/

lemma nodeQH_glued0_mem {q : Q} (hs : NodeQSmall q η) (z : twoSpheres.S) :
    nodeU_glued0 (Equiv.refl E) (nodeQ_c q) η z ∈ ball (nodeQ_c q) (nodeQ_r E q) :=
  nodeQ_mem_ball_of_small hs z

/-- **The regularity over `a = 0`**: `exp_u(η)` is continuous, of class `(k, δ₀)` at the nodal
points and `H^k_loc` at the other points, for `η` small and of class `H^{k,δ₀}`. -/
theorem nodeQH_regular_zero (hk : 3 ≤ k) (hδ : 0 ≤ δ) (q : Q) (hη : SobInvSec k δ η)
    (hs : NodeQSmall q η) :
    Continuous (nodeQ_glued0 q η) ∧
      (∀ p ∈ twoSpheres.nodes, ∀ x ∈ p,
        twoSpheres.IsClassNear (E := E) k δ (nodeQ_glued0 q η) x) ∧
      ∀ x, (∀ p ∈ twoSpheres.nodes, x ∉ p) →
        twoSpheres.IsHlocNear (E := E) k (nodeQ_glued0 q η) x := by
  obtain ⟨hc, hn, hH⟩ := sobInv_regular_zero hη (nodeQ_c q)
  have ht : ∀ z, nodeU_glued0 (Equiv.refl E) (nodeQ_c q) η z ∈ (extChartAt 𝓘(ℝ, E) q).target :=
    fun z => nodeQ_ball_subset q (nodeQH_glued0_mem hs z)
  rw [nodeQ_glued0_eq]
  exact ⟨(continuousOn_extChartAt_symm q).comp_continuous hc ht,
    fun p hp x hx => nodeQH_isClassNear twoSpheres hk hδ q hc ht (hn p hp x hx),
    fun x hx => nodeQH_isHlocNear twoSpheres twoSpheres_target hk q hc ht (hH x hx)⟩

/-- **The regularity over `0 < |a| < 1/2`**: `nodeQ_u a` with `nodeQ_u a ∘ Ψ_a = ⊕_a exp_u(η)` is
continuous and `H^k_loc` at every point of `S_a`, for `η` small and of class `H^{k,δ₀}`. -/
theorem nodeQH_regular_sa {β : ℝ → ℝ} (hβ : IsCutoff β) (hk : 3 ≤ k) (q : Q)
    (hη : SobInvSec k δ η) (hs : NodeQSmall q η) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (∀ z, nodeQ_u q β a η (nodeSa_Psi a z) = nodeQ_glued q nodeU_stdDisks β a η z) ∧
      Continuous (nodeQ_u q β a η) ∧
      ∀ x, (nodeSa_surf a ha0 ha).IsHlocNear (E := E) k (nodeQ_u q β a η) x := by
  obtain ⟨-, -, hc, hH⟩ := (memoir_glued_regular_node_sob hβ (nodeQ_c q) hη).2 a ha0 ha
  have ht : ∀ y, nodeSec_u β a (nodeQ_c q) η y ∈ (extChartAt 𝓘(ℝ, E) q).target :=
    fun y => nodeQ_ball_subset q (nodeQ_u_mem hβ hs y)
  exact ⟨nodeQ_u_Psi hβ ha0 ha η, (continuousOn_extChartAt_symm q).comp_continuous hc ht,
    fun x => nodeQH_isHlocNear (nodeSa_surf a ha0 ha) S2_target hk q hc ht (hH x)⟩

/-! ## 2. The area -/

variable (om : SymplecticForm E Q)

/-- **The area over `a = 0` vanishes on every component**, for every symplectic form on `Q`. -/
theorem nodeQH_area0 (hk : 3 ≤ k) (q : Q) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (hs : NodeQSmall q η) (x : twoSpheres.S) :
    twoSpheres.area om (nodeQ_glued0 q η) x = 0 := by
  rw [nodeQ_glued0_eq]
  exact nodeQH_area_eq_zero twoSpheres om q (nodeQ_ball_subset q)
    (areaQ_adm_glued0 hk (nodeQ_c q) hη hδ hδ') (nodeQH_glued0_mem hs) x

/-- **The area over `0 < |a| < 1/2` vanishes**, for every symplectic form on `Q`. -/
theorem nodeQH_areaSa {β : ℝ → ℝ} (hβ : IsCutoff β) (hk : 3 ≤ k) (q : Q)
    (hη : SobInvSec k δ η) (hs : NodeQSmall q η) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (x : S2) : (nodeSa_surf a ha0 ha).area om (nodeQ_u q β a η) x = 0 := by
  have h1 := areaH_contMDiff_u hβ hk ha0 ha (nodeQ_c q) hη
  exact nodeQH_area_eq_zero (nodeSa_surf a ha0 ha) om q (nodeQ_ball_subset q) (P := ∅)
    ⟨h1.continuous, fun y _ => h1 y, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    (nodeQ_u_mem hβ hs) x

/-! ## 3. The stable maps -/

variable (k)

/-- **The glued map over `a = 0`** as a stable map on `twoSpheres` into `(Q, ω)`. -/
def nodeQHGlued0 (hk : 3 ≤ k) (q : Q) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (hs : NodeQSmall q η) (hm : η nodeU_x = η nodeU_y) :
    StableMap om 4 k δ where
  dom := twoSpheres
  u := nodeQ_glued0 q η
  continuous := (nodeQH_regular_zero hk hδ.le q hη hs).1
  nodal := (nodeQH_regular_zero hk hδ.le q hη hs).2.1
  regular := (nodeQH_regular_zero hk hδ.le q hη hs).2.2
  matching z z' hz := by
    have hz : s(z, z') = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hz
    have hm' : η (Sum.inl (pt 2)) = η (Sum.inr (pt 2)) := hm
    simp only [nodeQ_glued0]
    rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hm']
  area_nonneg z := (nodeQH_area0 om hk q hη hδ hδ' hs z).ge
  stable z h := absurd h (twoSpheres_not_unstable z)

/-- **The glued map over `0 < |a| < 1/2`** as a stable map on `S_a` into `(Q, ω)`. -/
def nodeQHGluedSa {β : ℝ → ℝ} (hβ : IsCutoff β) (hk : 3 ≤ k) (q : Q) (hη : SobInvSec k δ η)
    (hs : NodeQSmall q η) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : StableMap om 4 k δ where
  dom := nodeSa_surf a ha0 ha
  u := nodeQ_u q β a η
  continuous := (nodeQH_regular_sa hβ hk q hη hs ha0 ha).2.1
  nodal p hp := absurd hp (Set.notMem_empty p)
  regular z _ := (nodeQH_regular_sa hβ hk q hη hs ha0 ha).2.2 z
  matching _ _ hz := absurd hz (Set.notMem_empty _)
  area_nonneg z := (nodeQH_areaSa om hβ hk q hη hs ha0 ha z).ge
  stable z h := absurd h (nodeSa_not_unstable z)

variable {k}

/-- **The glued maps into `Q` of the small sections of class `H^{k,δ₀}` are stable maps**
(Memoir Definitions 1.4, 3.9, at the nodal constant map `u ≡ q`, any symplectic form `ω` on
`Q`): for a cut-off `β`, `k ≥ 3`, `0 < δ₀ ≤ 2π` and every `(a, η)` in the splicing core `K` with
`η` of class `H^{k,δ₀}` and values in `‖v‖ < r_q`, there is a stable map of class `(k, δ₀)`
representing `α_{(a,η)}`; its area vanishes on every component. -/
theorem nodeQH_glued_stableMap {β : ℝ → ℝ} (hβ : IsCutoff β) (hk : 3 ≤ k) (q : Q) {a : ℂ}
    (hK : (a, η) ∈ nodeU_K nodeU_stdDisks β) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (hs : NodeQSmall q η) :
    ∃ α : StableMap om 4 k δ, nodeQ_IsFam q β α a hK.1 η ∧ ∀ x, α.dom.area om α.u x = 0 := by
  have hm : η nodeU_x = η nodeU_y := hK.2.1.2.2.2.2
  by_cases h0 : a = 0
  · refine ⟨nodeQHGlued0 k om hk q hη hδ hδ' hs hm, ?_, nodeQH_area0 om hk q hη hδ hδ' hs⟩
    unfold nodeQ_IsFam
    rw [dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · refine ⟨nodeQHGluedSa k om hβ hk q hη hs a h0 hK.1, ?_,
      nodeQH_areaSa om hβ hk q hη hs h0 hK.1⟩
    unfold nodeQ_IsFam
    rw [dif_neg h0]
    exact ⟨rfl, fun z => nodeQ_u_Psi hβ h0 hK.1 η z⟩

/-- **Proposition 3.12 for the glued maps into `Q` of sections of class `H^{k,δ₀}`**: the stable
maps of `nodeQH_glued_stableMap` for `(a, η), (a', η')` are isomorphic only if
`(a, η) = (a', η')`, and then equal; every automorphism is the identity. -/
theorem nodeQH_glued_proposition_3_12 {β : ℝ → ℝ} (hβ : IsCutoff β) (hk : 3 ≤ k) (q : Q)
    {a a' : ℂ} {η' : twoSpheres.S → E} (hK : (a, η) ∈ nodeU_K nodeU_stdDisks β)
    (hK' : (a', η') ∈ nodeU_K nodeU_stdDisks β) (hη : SobInvSec k δ η)
    (hη' : SobInvSec k δ η') (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (hs : NodeQSmall q η)
    (hs' : NodeQSmall q η') :
    ∃ α α' : StableMap om 4 k δ, nodeQ_IsFam q β α a hK.1 η ∧ nodeQ_IsFam q β α' a' hK'.1 η' ∧
      (Nonempty (StableMap.Iso α α') → a = a' ∧ η = η' ∧ α = α') ∧
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  obtain ⟨α, hα, -⟩ := nodeQH_glued_stableMap om hβ hk q hK hη hδ hδ' hs
  obtain ⟨α', hα', -⟩ := nodeQH_glued_stableMap om hβ hk q hK' hη' hδ hδ' hs'
  exact ⟨α, α', hα, hα', memoir_proposition_3_12_nodeQ hβ hK.1 hK'.1 hK hK' hs hs' hα hα'⟩

end GWMemoir
