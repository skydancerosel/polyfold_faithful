import GWMemoir.NodeQHGlued
import GWMemoir.NodeQFamily
import GWMemoir.AreaQSec

/-!
# The slice of sections of class `H^{k,δ₀}` at the nodal constant map into `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definitions 3.6, 3.9,
Proposition 3.12, pp. 65–70), at the constant map `u ≡ q` from two spheres joined at a node into
a finite-dimensional manifold `Q`, read in the chart `φ_q` at `q`.

The data (`NodeQHData E Q k δ`): a cut-off `β`, the centre `q ∈ Q`, sections
`g₁, …, g_N : S → E` vanishing on `D_x ∪ D_y` (off the core), linearly independent, with
`‖g_i‖ ≤ 1`, whose linear combinations are of class `H^{k,δ}` (`SobInvSec k δ`); the `g_i` are
not assumed smooth.  The parameters are the `(c, θ)` with `‖c‖ + ∑ |θ_i| < r_q`
(`NodeQHData.small`, an open set), and the sections are `η_{(c,θ)} = c + ∑ θ_i g_i`, with values
in the ball `‖v‖ < r_q`.  The conditions on `(k, δ)` are `NodeQHAdm k δ`: `k ≥ 3`,
`0 < δ ≤ 2π`.

* `nodeQHObj a x`: the glued map `⊕_a exp_u(η_x)` into `Q` as a stable map
  (`nodeQHGlued0`, `nodeQHGluedSa` of `GWMemoir.NodeQHGlued`); its area vanishes by Stokes with
  punctures read in the chart.
* **`nodeQHObj_isFam`** (Definition 3.9) and **`nodeQH_proposition_3_12`** (Proposition 3.12 on
  the slice); `nodeQHObj0_nonconst`: for `θ ≠ 0` the glued map over `a = 0` is not constant.
* `NodeQData.toQH`: every smooth slice of `GWMemoir.NodeQFamily` with `‖v‖ ≤ 1` gives such a
  slice (`g_i v`), for `δ < 2π`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The data and the parameters -/

/-- The conditions on the class `(k, δ)`: `k ≥ 3` and `0 < δ ≤ 2π`. -/
def NodeQHAdm (k : ℕ) (δ : ℝ) : Prop := 3 ≤ k ∧ 0 < δ ∧ δ ≤ 2 * Real.pi

/-- **The data of the slice of class `H^{k,δ}` into `Q`**: a cut-off `β`, the centre `q ∈ Q`,
sections `g₁, …, g_N : S → E` with `‖g_i‖ ≤ 1`, vanishing on `D_x ∪ D_y`, linearly independent,
whose linear combinations are of class `H^{k,δ}`. -/
structure NodeQHData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Type) [TopologicalSpace Q] [ChartedSpace E Q] (k : ℕ)
    (δ : ℝ) where
  β : ℝ → ℝ
  hβ : IsCutoff β
  q : Q
  N : ℕ
  g : Fin N → twoSpheres.S → E
  sob : ∀ θ : EuclideanSpace ℝ (Fin N), SobInvSec k δ fun z => ∑ i, θ i • g i z
  core : ∀ i z, z ∉ nodeGoodCore → g i z = 0
  indep : LinearIndependent ℝ g
  bdd : ∀ i z, ‖g i z‖ ≤ 1

namespace NodeQHData

variable {k : ℕ} {δ : ℝ} (d : NodeQHData E Q k δ)

/-- The slice of `GWMemoir.AreaHSecFamily` at the centre `φ_q(q) ∈ E`. -/
def toH : AreaHSecData E k δ :=
  AreaHSecData.ofCore d.β d.hβ (nodeQ_c d.q) d.N d.g d.sob d.core d.indep

/-- The size `‖c‖ + ∑ |θ_i|` of a parameter. -/
def size (x : E × EuclideanSpace ℝ (Fin d.N)) : ℝ := ‖x.1‖ + ∑ i, |x.2 i|

lemma continuous_size : Continuous d.size := by
  unfold size
  refine (continuous_norm.comp continuous_fst).add (continuous_finsetSum _ fun i _ => ?_)
  exact continuous_abs.comp ((EuclideanSpace.proj i).continuous.comp continuous_snd)

/-- **The parameters**: `(c, θ)` with `‖c‖ + ∑ |θ_i| < r_q`, an open set of `E × ℝ^N`. -/
def small : TopologicalSpace.Opens (E × EuclideanSpace ℝ (Fin d.N)) :=
  ⟨{x | d.size x < nodeQ_r E d.q}, isOpen_lt d.continuous_size continuous_const⟩

/-- The parameter space of the slice. -/
abbrev Par : Type := d.small

/-- The parameter `(0, 0)`. -/
def par0 : d.Par := ⟨0, by
  change d.size 0 < nodeQ_r E d.q
  simp only [size, Prod.fst_zero, norm_zero, Prod.snd_zero, PiLp.zero_apply, abs_zero,
    Finset.sum_const_zero, add_zero]
  exact nodeQ_r_pos d.q⟩

/-- **The section** `η_{(c,θ)} = c + ∑ θ_i g_i`. -/
def eta (x : d.Par) : twoSpheres.S → E := d.toH.eta x.1

variable {d}

lemma norm_h_le (θ : EuclideanSpace ℝ (Fin d.N)) (z : twoSpheres.S) :
    ‖d.toH.h θ z‖ ≤ ∑ i, |θ i| := by
  change ‖∑ i, θ i • d.g i z‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |θ i| * ‖d.g i z‖ ≤ |θ i| * 1 := mul_le_mul_of_nonneg_left (d.bdd i z) (abs_nonneg _)
    _ = |θ i| := mul_one _

/-- **The sections of the slice are small**: their values lie in the ball `‖v‖ < r_q`. -/
theorem small_eta (x : d.Par) : NodeQSmall d.q (d.eta x) := fun z => by
  have hx : d.size x.1 < nodeQ_r E d.q := x.2
  refine lt_of_le_of_lt ?_ hx
  change ‖x.1.1 + d.toH.h x.1.2 z‖ ≤ ‖x.1.1‖ + ∑ i, |x.1.2 i|
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_h_le _ z))

theorem eta_injective : Injective d.eta := fun _ _ h =>
  Subtype.ext (AreaHSecData.eta_injective h)

theorem eta_mem_K {a : ℂ} (ha : ‖a‖ < 1 / 2) (x : d.Par) :
    (a, d.eta x) ∈ nodeU_K nodeU_stdDisks d.β :=
  AreaHSecData.eta_mem_K (d := d.toH) ha x.1

/-- The sections of the slice are of class `H^{k,δ}`. -/
lemma eta_sob (x : d.Par) : SobInvSec k δ (d.eta x) := AreaHSecData.eta_sob (d := d.toH) x.1

lemma eta_match (x : d.Par) : d.eta x nodeU_x = d.eta x nodeU_y :=
  AreaHSecData.eta_match (d := d.toH) x.1

end NodeQHData

/-! ## 2. The stable maps of the slice -/

section Obj

variable (om : SymplecticForm E Q) (k : ℕ) {δ : ℝ} (hδ : NodeQHAdm k δ) (d : NodeQHData E Q k δ)

/-- **The glued map over `a = 0`** as a stable map on `twoSpheres`: `exp_u(η) = exp_q ∘ η`. -/
def nodeQHObj0 (x : d.Par) : StableMap om 4 k δ :=
  nodeQHGlued0 k om hδ.1 d.q (d.eta_sob x) hδ.2.1 hδ.2.2 (d.small_eta x) (d.eta_match x)

/-- **The glued map over `a ≠ 0`** as a stable map on `S_a = nodeSa_surf a`. -/
def nodeQHObjSa (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (x : d.Par) : StableMap om 4 k δ :=
  nodeQHGluedSa k om d.hβ hδ.1 d.q (d.eta_sob x) (d.small_eta x) a ha0 ha

/-- **The stable maps of the slice into `Q`**: `nodeQHObj a x` is the glued map
`⊕_a exp_u(η_x)` on `S_a`, `a ∈ B_{1/2}`. -/
def nodeQHObj (a : nodeGoodBall) (x : d.Par) : StableMap om 4 k δ :=
  if h : (a : ℂ) = 0 then nodeQHObj0 om k hδ d x
  else nodeQHObjSa om k hδ d a h (nodeGood_norm_lt a) x

variable {om k hδ d}

/-- The area of the maps of the slice vanishes on every component. -/
theorem nodeQHObj_area (a : nodeGoodBall) (x : d.Par) :
    ∀ z : (nodeQHObj om k hδ d a x).dom.S,
      (nodeQHObj om k hδ d a x).dom.area om (nodeQHObj om k hδ d a x).u z = 0 := by
  by_cases h : (a : ℂ) = 0
  · have e : nodeQHObj om k hδ d a x = nodeQHObj0 om k hδ d x := by rw [nodeQHObj, dif_pos h]
    rw [e]
    exact nodeQH_area0 om hδ.1 d.q (d.eta_sob x) hδ.2.1 hδ.2.2 (d.small_eta x)
  · have e : nodeQHObj om k hδ d a x = nodeQHObjSa om k hδ d a h (nodeGood_norm_lt a) x := by
      rw [nodeQHObj, dif_neg h]
    rw [e]
    exact nodeQH_areaSa om d.hβ hδ.1 d.q (d.eta_sob x) (d.small_eta x) h (nodeGood_norm_lt a)

/-- Over `a = 0`, `φ_q` of the map of `nodeQHObj0 x` is `φ_q(q) + η_x`. -/
theorem nodeQHObj0_chart (x : d.Par) (z : twoSpheres.S) :
    extChartAt 𝓘(ℝ, E) d.q ((nodeQHObj0 om k hδ d x).u z) = nodeQ_c d.q + d.eta x z :=
  nodeQ_chart_exp (d.small_eta x z)

lemma nodeQHObj_dom (a : nodeGoodBall) (x : d.Par) :
    (nodeQHObj om k hδ d a x).dom = nodeGoodDom a := by
  unfold nodeQHObj
  split_ifs with h
  · exact (nodeGoodDom_zero h).symm
  · exact (nodeGoodDom_ne h).symm

/-- **`nodeQHObj a x` represents `α_{(a,η_x)}`** (Definition 3.9, `nodeQ_IsFam`). -/
theorem nodeQHObj_isFam (a : nodeGoodBall) (x : d.Par) :
    nodeQ_IsFam d.q d.β (nodeQHObj om k hδ d a x) a (nodeGood_norm_lt a) (d.eta x) := by
  unfold nodeQ_IsFam
  split_ifs with h0
  · rw [nodeQHObj, dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · rw [nodeQHObj, dif_neg h0]
    exact ⟨rfl, fun z => nodeQ_u_Psi d.hβ h0 (nodeGood_norm_lt a) (d.eta x) z⟩

/-- **Proposition 3.12 on the slice of class `H^{k,δ}` into `Q`**: an isomorphism
`nodeQHObj a x → nodeQHObj a' x'` forces `a = a'`, `x = x'`; every automorphism of
`nodeQHObj a x` is the identity. -/
theorem nodeQH_proposition_3_12 {a a' : nodeGoodBall} {x x' : d.Par} :
    (Nonempty ((nodeQHObj om k hδ d a x).Iso (nodeQHObj om k hδ d a' x')) → a = a' ∧ x = x') ∧
      ∀ g : (nodeQHObj om k hδ d a x).Iso (nodeQHObj om k hδ d a x),
        g = StableMap.Iso.refl _ := by
  have H := memoir_proposition_3_12_nodeQ d.hβ (nodeGood_norm_lt a) (nodeGood_norm_lt a')
    (d.eta_mem_K (nodeGood_norm_lt a) x) (d.eta_mem_K (nodeGood_norm_lt a') x')
    (d.small_eta x) (d.small_eta x')
    (nodeQHObj_isFam (om := om) (k := k) (hδ := hδ) a x)
    (nodeQHObj_isFam (om := om) (k := k) (hδ := hδ) a' x')
  refine ⟨fun hf => ?_, H.2⟩
  obtain ⟨h1, h2, -⟩ := H.1 hf
  exact ⟨Subtype.ext h1, NodeQHData.eta_injective h2⟩

theorem nodeQH_iso {a a' : nodeGoodBall} {x x' : d.Par}
    (f : (nodeQHObj om k hδ d a x).Iso (nodeQHObj om k hδ d a' x')) : a = a' ∧ x = x' :=
  nodeQH_proposition_3_12.1 ⟨f⟩

theorem nodeQH_aut_eq_refl {a : nodeGoodBall} {x : d.Par}
    (f : (nodeQHObj om k hδ d a x).Iso (nodeQHObj om k hδ d a x)) : f = StableMap.Iso.refl _ :=
  (nodeQH_proposition_3_12 (a' := a) (x' := x)).2 f

theorem nodeQHObj_injective {a a' : nodeGoodBall} {x x' : d.Par}
    (h : nodeQHObj om k hδ d a x = nodeQHObj om k hδ d a' x') : a = a' ∧ x = x' := by
  have f : (nodeQHObj om k hδ d a x).Iso (nodeQHObj om k hδ d a' x') := by
    rw [← h]; exact StableMap.Iso.refl _
  exact nodeQH_iso f

/-- **For `θ ≠ 0` the glued map into `Q` over `a = 0` is not constant.** -/
theorem nodeQHObj0_nonconst (x : d.Par) (hθ : x.1.2 ≠ 0) :
    ∃ z z', (nodeQHObj0 om k hδ d x).u z ≠ (nodeQHObj0 om k hδ d x).u z' := by
  obtain ⟨z, z', hne⟩ := AreaHSecData.eta_nonconst (d := d.toH) x.1 hθ
  exact ⟨z, z', fun h => hne (nodeQ_exp_inj (d.small_eta x z) (d.small_eta x z') h)⟩

end Obj

/-! ## 3. The smooth slices -/

/-- **Every smooth slice of `GWMemoir.NodeQFamily` with `‖v‖ ≤ 1` is a slice of class
`H^{k,δ}`**, `δ < 2π`, with the sections `g_i v`. -/
def NodeQData.toQH (d : NodeQData E Q) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi)
    (hv : ‖d.v‖ ≤ 1) : NodeQHData E Q k δ where
  β := d.β
  hβ := d.hβ
  q := d.q
  N := d.N
  g i z := d.g i z • d.v
  sob θ := by
    have e : (fun z => ∑ i, θ i • (d.g i z • d.v)) = fun z => d.toSec.h θ z • d.v := by
      funext z
      simp only [NodeSecData.h, Finset.sum_smul, smul_smul]
      rfl
    rw [e]
    have h := NodeSecData.h_smooth (d := d.toSec) θ
    exact sobInvSec_of_smooth ⟨h.1.smul contMDiff_const, h.2.smul contMDiff_const⟩ hδ
  core i z hz := by simp [d.core i z hz]
  indep := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.1 d.indep c (funext fun z => ?_)
    have h := congrFun hc z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_smul, Pi.zero_apply,
      ← Finset.sum_smul] at h
    simpa using (smul_eq_zero.1 h).resolve_right d.hv
  bdd i z := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |d.g i z| * ‖d.v‖ ≤ 1 * 1 :=
          mul_le_mul (d.bdd i z) hv (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

end GWMemoir
