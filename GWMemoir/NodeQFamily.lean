import GWMemoir.NodeQReg

/-!
# The slice of non-constant sections at the nodal constant map into a general target `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definitions 3.6, 3.9,
Proposition 3.12, pp. 65–70), at the constant map `u ≡ q` from two spheres joined at a node into
a finite-dimensional manifold `Q`, read in the chart `φ_q` at `q`.

The data (`NodeQData`) are those of `GWMemoir.NodeSecFamily` with the centre `q ∈ Q` and
`|g_i| ≤ 1`; `d.toSec` is the data of `GWMemoir.NodeSecFamily` at the centre `φ_q(q) ∈ E`.  The
parameters are the `(c, θ) ∈ E × ℝ^N` with `‖c‖ + (∑ |θ_i|) ‖v‖ < r_q` (`NodeQData.small`, an
open set), so that the sections `η_{(c,θ)} = c + (∑ θ_i g_i) v` and all their glued sections take
values in the ball `‖v‖ < r_q` (`NodeQData.small_eta`).

* `nodeQObj a x`: the glued map `⊕_a exp_u(η_x)` into `Q` as a stable map with four marked points
  on `S_a`, `a ∈ B_{1/2}`; the regularity fields are `memoir_glued_regular_nodeQ`, the area
  vanishes on every component (`nodeQ_area_curve`: the maps run along the curve
  `r ↦ φ_q⁻¹(φ_q(q) + c + r v)`).
* `nodeQObj0_chart`, `nodeQObjSa_chart`: `φ_q` of the map of `nodeQObj a x` is the glued map
  into `E` of `GWMemoir.NodeSecFamily` for `d.toSec`.
* **`nodeQObj_isFam`** (Definition 3.9) and **`nodeQ_proposition_3_12`** (Proposition 3.12 on
  the slice); `nodeQObj0_nonconst`: for `θ ≠ 0` the glued map over `a = 0` is not constant.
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

/-- **The data of the slice into `Q`**: a cut-off `β`, the centre `q ∈ Q`, smooth scalar
functions `g₁, …, g_N` on `S` with `|g_i| ≤ 1`, vanishing on `D_x ∪ D_y`, linearly independent,
and a direction `v ≠ 0`. -/
structure NodeQData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Type) [TopologicalSpace Q] [ChartedSpace E Q] where
  β : ℝ → ℝ
  hβ : IsCutoff β
  q : Q
  N : ℕ
  g : Fin N → twoSpheres.S → ℝ
  smooth : ∀ i, NodeSecSmooth (E := ℝ) (g i)
  core : ∀ i z, z ∉ nodeGoodCore → g i z = 0
  indep : LinearIndependent ℝ g
  bdd : ∀ i z, |g i z| ≤ 1
  v : E
  hv : v ≠ 0

namespace NodeQData

variable (d : NodeQData E Q)

/-- The data of `GWMemoir.NodeSecFamily` at the centre `φ_q(q) ∈ E`. -/
def toSec : NodeSecData E :=
  ⟨d.β, d.hβ, nodeQ_c d.q, d.N, d.g, d.smooth, d.core, d.indep, d.v, d.hv⟩

/-- The size `‖c‖ + (∑ |θ_i|) ‖v‖` of a parameter. -/
def size (x : E × EuclideanSpace ℝ (Fin d.N)) : ℝ := ‖x.1‖ + (∑ i, |x.2 i|) * ‖d.v‖

lemma continuous_size : Continuous d.size := by
  unfold size
  refine (continuous_norm.comp continuous_fst).add ((continuous_finsetSum _ fun i _ => ?_).mul
    continuous_const)
  exact continuous_abs.comp ((EuclideanSpace.proj i).continuous.comp continuous_snd)

/-- **The parameters**: `(c, θ)` with `‖c‖ + (∑ |θ_i|) ‖v‖ < r_q`, an open set of `E × ℝ^N`. -/
def small : TopologicalSpace.Opens (E × EuclideanSpace ℝ (Fin d.N)) :=
  ⟨{x | d.size x < nodeQ_r E d.q}, isOpen_lt d.continuous_size continuous_const⟩

/-- The parameter space of the slice. -/
abbrev Par : Type := d.small

/-- The parameter `(0, 0)`. -/
def par0 : d.Par := ⟨0, by
  change d.size 0 < nodeQ_r E d.q
  simp only [size, Prod.fst_zero, norm_zero, Prod.snd_zero, PiLp.zero_apply, abs_zero,
    Finset.sum_const_zero, zero_mul, add_zero]
  exact nodeQ_r_pos d.q⟩

/-- **The section** `η_{(c,θ)} = c + (∑ θ_i g_i) v`. -/
def eta (x : d.Par) : twoSpheres.S → E := d.toSec.eta x.1

variable {d}

lemma abs_h_le (θ : EuclideanSpace ℝ (Fin d.N)) (z : twoSpheres.S) :
    |d.toSec.h θ z| ≤ ∑ i, |θ i| := by
  unfold NodeSecData.h
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  calc |θ i| * |d.g i z| ≤ |θ i| * 1 := mul_le_mul_of_nonneg_left (d.bdd i z) (abs_nonneg _)
    _ = |θ i| := mul_one _

/-- **The sections of the slice are small**: their values lie in the ball `‖v‖ < r_q`. -/
theorem small_eta (x : d.Par) : NodeQSmall d.q (d.eta x) := fun z => by
  have hx : d.size x.1 < nodeQ_r E d.q := x.2
  refine lt_of_le_of_lt ?_ hx
  change ‖x.1.1 + d.toSec.h x.1.2 z • d.v‖ ≤ ‖x.1.1‖ + (∑ i, |x.1.2 i|) * ‖d.v‖
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_h_le _ z) (norm_nonneg _)

theorem eta_injective : Injective d.eta := fun _ _ h =>
  Subtype.ext (NodeSecData.eta_injective h)

theorem eta_mem_K {a : ℂ} (ha : ‖a‖ < 1 / 2) (x : d.Par) :
    (a, d.eta x) ∈ nodeU_K nodeU_stdDisks d.β :=
  NodeSecData.eta_mem_K (d := d.toSec) ha x.1

lemma eta_smooth (x : d.Par) : NodeSecSmooth (d.eta x) := NodeSecData.eta_smooth (d := d.toSec) x.1

end NodeQData

/-! ## 2. The glued maps run along a curve -/

section Curve

variable {q : Q}

/-- The curve `r ↦ φ_q⁻¹(p + r v)` is differentiable where `p + r v` lies in the chart target. -/
lemma nodeQ_mdiff_line {p w : E} {r : ℝ} (h : p + r • w ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => (extChartAt 𝓘(ℝ, E) q).symm (p + r • w)) r := by
  have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) q).symm (p + r • w) :=
    ((contMDiffOn_extChartAt_symm q) _ h).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds h)
  have ha : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r : ℝ => p + r • w) r :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt
  exact (hs.comp r ha).mdifferentiableAt (by simp)

variable {d : NodeQData E Q}

lemma nodeQ_glued0_line (x : d.Par) :
    nodeQ_glued0 d.q (d.eta x) = fun z => (extChartAt 𝓘(ℝ, E) d.q).symm
      ((nodeQ_c d.q + x.1.1) + d.toSec.h x.1.2 z • d.v) := by
  funext z
  simp only [nodeQ_glued0, nodeQ_exp, NodeQData.eta, NodeSecData.eta, add_assoc]
  rfl

lemma nodeQ_u_line (a : ℂ) (x : d.Par) :
    nodeQ_u d.q d.β a (d.eta x) = fun y => (extChartAt 𝓘(ℝ, E) d.q).symm
      ((nodeQ_c d.q + x.1.1) + nodeSec_f d.toSec a x.1.2 y • d.v) := by
  funext y
  have h := congrFun (nodeSec_u_line (d := d.toSec) a x.1) y
  change (extChartAt 𝓘(ℝ, E) d.q).symm (nodeSec_u d.toSec.β a d.toSec.q (d.toSec.eta x.1) y) = _
  rw [h]
  rfl

/-- **The area of the glued maps over `a = 0` vanishes** on every component. -/
theorem nodeQ_area0 (om : SymplecticForm E Q) (x : d.Par) (z : twoSpheres.S) :
    twoSpheres.area om (nodeQ_glued0 d.q (d.eta x)) z = 0 := by
  rw [nodeQ_glued0_line]
  refine nodeQ_area_curve twoSpheres om (f := d.toSec.h x.1.2)
    (G := fun r => (extChartAt 𝓘(ℝ, E) d.q).symm ((nodeQ_c d.q + x.1.1) + r • d.v))
    ((nodeSec_contMDiff_h (d := d.toSec) x.1.2).mdifferentiable (by simp)) (fun y => ?_) z
  refine nodeQ_mdiff_line (nodeQ_ball_subset d.q ?_)
  have h := nodeQ_mem_ball_of_small (d.small_eta x) y
  simp only [NodeQData.eta, NodeSecData.eta, add_assoc] at h ⊢
  exact h

/-- **The area of the glued maps over `0 < |a| < 1/2` vanishes.** -/
theorem nodeQ_areaSa (om : SymplecticForm E Q) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (x : d.Par) (z : S2) : (nodeSa_surf a ha0 ha).area om (nodeQ_u d.q d.β a (d.eta x)) z = 0 := by
  rw [nodeQ_u_line]
  refine nodeQ_area_curve (nodeSa_surf a ha0 ha) om (f := nodeSec_f d.toSec a x.1.2)
    (G := fun r => (extChartAt 𝓘(ℝ, E) d.q).symm ((nodeQ_c d.q + x.1.1) + r • d.v))
    ((nodeSec_contMDiff_f (d := d.toSec) a ha0 ha x.1.2).mdifferentiable (by simp))
    (fun y => ?_) z
  refine nodeQ_mdiff_line (nodeQ_ball_subset d.q ?_)
  have h := nodeQ_u_mem d.hβ (a := a) (d.small_eta x) y
  have e := congrFun (nodeSec_u_line (d := d.toSec) a x.1) y
  change nodeSec_u d.toSec.β a d.toSec.q (d.toSec.eta x.1) y ∈ _ at h
  rw [e] at h
  exact h

end Curve

/-! ## 3. The stable maps of the slice -/

section Obj

variable (om : SymplecticForm E Q) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) (d : NodeQData E Q)

/-- **The glued map over `a = 0`** as a stable map on `twoSpheres`: `exp_u(η) = exp_q ∘ η`. -/
def nodeQObj0 (x : d.Par) : StableMap om 4 k δ where
  dom := twoSpheres
  u := nodeQ_glued0 d.q (d.eta x)
  continuous :=
    (memoir_glued_regular_nodeQ d.hβ d.q (d.eta_smooth x) (d.small_eta x) k hδ).1.1
  nodal := (memoir_glued_regular_nodeQ d.hβ d.q (d.eta_smooth x) (d.small_eta x) k hδ).1.2.1
  regular z _ :=
    (memoir_glued_regular_nodeQ d.hβ d.q (d.eta_smooth x) (d.small_eta x) k hδ).1.2.2 z
  matching z z' hz := by
    have hz : s(z, z') = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hz
    have hx : d.eta x (Sum.inl (pt 2)) = x.1.1 :=
      NodeSecData.eta_of_not_mem (d := d.toSec) x.1 NodeSecData.not_mem_core_x
    have hy : d.eta x (Sum.inr (pt 2)) = x.1.1 :=
      NodeSecData.eta_of_not_mem (d := d.toSec) x.1 NodeSecData.not_mem_core_y
    simp only [nodeQ_glued0]
    rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hx, hy]
  area_nonneg z := (nodeQ_area0 om x z).ge
  stable z h := absurd h (twoSpheres_not_unstable z)

/-- **The glued map over `a ≠ 0`** as a stable map on `S_a = nodeSa_surf a`: `nodeQ_u a`, with
`nodeQ_u a ∘ Ψ_a = ⊕_a exp_u(η)`. -/
def nodeQObjSa (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (x : d.Par) : StableMap om 4 k δ where
  dom := nodeSa_surf a ha0 ha
  u := nodeQ_u d.q d.β a (d.eta x)
  continuous := ((memoir_glued_regular_nodeQ d.hβ d.q (d.eta_smooth x) (d.small_eta x) k
    hδ).2 a ha0 ha).2.1.continuous
  nodal p hp := absurd hp (Set.notMem_empty p)
  regular z _ := ((memoir_glued_regular_nodeQ d.hβ d.q (d.eta_smooth x) (d.small_eta x) k
    hδ).2 a ha0 ha).2.2 z
  matching _ _ hz := absurd hz (Set.notMem_empty _)
  area_nonneg z := (nodeQ_areaSa om ha0 ha x z).ge
  stable z h := absurd h (nodeSa_not_unstable z)

/-- **The stable maps of the slice into `Q`**: `nodeQObj a x` is the glued map `⊕_a exp_u(η_x)`
on `S_a`, `a ∈ B_{1/2}`. -/
def nodeQObj (a : nodeGoodBall) (x : d.Par) : StableMap om 4 k δ :=
  if h : (a : ℂ) = 0 then nodeQObj0 om k hδ d x
  else nodeQObjSa om k hδ d a h (nodeGood_norm_lt a) x

variable {om k hδ d}

/-- **The identification with the case `Q = E`**: over `a = 0`, `φ_q` of the map of
`nodeQObj0 x` is the glued map into `E` of `GWMemoir.NodeSecFamily` for `d.toSec`. -/
theorem nodeQObj0_chart (x : d.Par) (z : twoSpheres.S) :
    extChartAt 𝓘(ℝ, E) d.q ((nodeQObj0 om k hδ d x).u z) =
      nodeU_glued0 (Equiv.refl E) d.toSec.q (d.toSec.eta x.1) z :=
  nodeQ_chart_exp (d.small_eta x z)

/-- Over `a ≠ 0`, `φ_q` of the map of `nodeQObjSa a x` is `nodeSec_u` for `d.toSec`. -/
theorem nodeQObjSa_chart (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (x : d.Par) (y : S2) :
    extChartAt 𝓘(ℝ, E) d.q ((nodeQObjSa om k hδ d a ha0 ha x).u y) =
      nodeSec_u d.toSec.β a d.toSec.q (d.toSec.eta x.1) y :=
  (extChartAt 𝓘(ℝ, E) d.q).right_inv (nodeQ_ball_subset d.q (nodeQ_u_mem d.hβ (d.small_eta x) y))

lemma nodeQObj_dom (a : nodeGoodBall) (x : d.Par) :
    (nodeQObj om k hδ d a x).dom = nodeGoodDom a := by
  unfold nodeQObj
  split_ifs with h
  · exact (nodeGoodDom_zero h).symm
  · exact (nodeGoodDom_ne h).symm

/-- **`nodeQObj a x` represents `α_{(a,η_x)}`** (Definition 3.9, `nodeQ_IsFam`). -/
theorem nodeQObj_isFam (a : nodeGoodBall) (x : d.Par) :
    nodeQ_IsFam d.q d.β (nodeQObj om k hδ d a x) a (nodeGood_norm_lt a) (d.eta x) := by
  unfold nodeQ_IsFam
  split_ifs with h0
  · rw [nodeQObj, dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · rw [nodeQObj, dif_neg h0]
    exact ⟨rfl, fun z => nodeQ_u_Psi d.hβ h0 (nodeGood_norm_lt a) (d.eta x) z⟩

/-- **Proposition 3.12 on the slice into `Q`**: an isomorphism `nodeQObj a x → nodeQObj a' x'`
forces `a = a'`, `x = x'`; every automorphism of `nodeQObj a x` is the identity. -/
theorem nodeQ_proposition_3_12 {a a' : nodeGoodBall} {x x' : d.Par} :
    (Nonempty ((nodeQObj om k hδ d a x).Iso (nodeQObj om k hδ d a' x')) → a = a' ∧ x = x') ∧
      ∀ g : (nodeQObj om k hδ d a x).Iso (nodeQObj om k hδ d a x),
        g = StableMap.Iso.refl _ := by
  have H := memoir_proposition_3_12_nodeQ d.hβ (nodeGood_norm_lt a) (nodeGood_norm_lt a')
    (d.eta_mem_K (nodeGood_norm_lt a) x) (d.eta_mem_K (nodeGood_norm_lt a') x')
    (d.small_eta x) (d.small_eta x')
    (nodeQObj_isFam (om := om) (k := k) (hδ := hδ) a x)
    (nodeQObj_isFam (om := om) (k := k) (hδ := hδ) a' x')
  refine ⟨fun hf => ?_, H.2⟩
  obtain ⟨h1, h2, -⟩ := H.1 hf
  exact ⟨Subtype.ext h1, NodeQData.eta_injective h2⟩

theorem nodeQ_iso {a a' : nodeGoodBall} {x x' : d.Par}
    (f : (nodeQObj om k hδ d a x).Iso (nodeQObj om k hδ d a' x')) : a = a' ∧ x = x' :=
  nodeQ_proposition_3_12.1 ⟨f⟩

theorem nodeQ_aut_eq_refl {a : nodeGoodBall} {x : d.Par}
    (f : (nodeQObj om k hδ d a x).Iso (nodeQObj om k hδ d a x)) : f = StableMap.Iso.refl _ :=
  (nodeQ_proposition_3_12 (a' := a) (x' := x)).2 f

theorem nodeQObj_injective {a a' : nodeGoodBall} {x x' : d.Par}
    (h : nodeQObj om k hδ d a x = nodeQObj om k hδ d a' x') : a = a' ∧ x = x' := by
  have f : (nodeQObj om k hδ d a x).Iso (nodeQObj om k hδ d a' x') := by
    rw [← h]; exact StableMap.Iso.refl _
  exact nodeQ_iso f

/-- **For `θ ≠ 0` the glued map into `Q` over `a = 0` is not constant.** -/
theorem nodeQObj0_nonconst (x : d.Par) (hθ : x.1.2 ≠ 0) :
    ∃ z z', (nodeQObj0 om k hδ d x).u z ≠ (nodeQObj0 om k hδ d x).u z' := by
  obtain ⟨z, z', hne⟩ := NodeSecData.eta_nonconst (d := d.toSec) x.1 hθ
  exact ⟨z, z', fun h => hne (nodeQ_exp_inj (d.small_eta x z) (d.small_eta x z') h)⟩

end Obj

end GWMemoir
