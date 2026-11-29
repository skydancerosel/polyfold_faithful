import GWMemoir.NodeSecReg
import GWMemoir.NodeGoodInstance

/-!
# The good uniformizing family at the nodal constant map, on a slice of non-constant sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definitions 3.6, 3.9,
Proposition 3.12, pp. 65–70), at the constant map `u ≡ q` from two spheres joined at a node
(`twoSpheres`), the target the model space `E` (`Q = E`, `ψ = id`, `exp_q(v) = q + v`).

The slice: smooth scalar functions `g₁, …, g_N` on `S = S² ⊔ S²`, vanishing on the discs
`D_x ∪ D_y`, linearly independent, and a vector `v ≠ 0` (`NodeSecData`).  The sections are
`η_{(c,θ)} = c + (∑ θ_i g_i) v`, `c ∈ E`, `θ ∈ ℝ^N` (`nodeSec_eta`): smooth, constant `c` on the
discs, so `(a, η_{(c,θ)})` lies in the splicing core `K` for every `a ∈ B_{1/2}`
(`nodeSec_eta_mem_K`); for `θ ≠ 0` they are not constant.

## What is formalized

* `nodeSec_area_line`: the area of a map with values on an affine line vanishes (`ω(v, v) = 0`).
* `nodeSecObj a (c, θ)`: the glued map `⊕_a exp_u(η_{(c,θ)})` as a stable map with four marked
  points on `S_a` (`a ∈ B_{1/2}`): `twoSpheres` for `a = 0`, `nodeSa_surf a` for `a ≠ 0`; the
  fields `nodal` and `regular` are `memoir_glued_regular_node`; the area vanishes on every
  component, and the domains have no unstable component.
* **`nodeSecObj_isFam`** (Definition 3.9): `nodeSecObj a (c, θ)` represents `α_{(a,η_{(c,θ)})}`
  (`nodeSa_IsFam`).
* **`nodeSec_proposition_3_12`** (Proposition 3.12 on this family): an isomorphism
  `nodeSecObj a x → nodeSecObj a' x'` forces `(a', x') = (a, x)`, and every automorphism is the
  identity: `memoir_proposition_3_12_node` (which rests on `nodeSa_iso_eq` and
  `memoir_uniformizer_injective_node`), and `(c, θ) ↦ η_{(c,θ)}` is injective.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Maps with values on a line have zero area -/

lemma nodeSec_bilin_line (B : E →L[ℝ] E →L[ℝ] ℝ) {w₀ : E} (hB : B w₀ w₀ = 0) (L : ℝ →L[ℝ] E)
    (hL : L 1 = w₀) (D : E2 →L[ℝ] ℝ) (a b : E2) :
    (B.bilinearComp (L.comp D) (L.comp D)) a b = 0 := by
  have hl : ∀ r : ℝ, L r = r • w₀ := fun r => by
    rw [← hL, ← L.map_smul, smul_eq_mul, mul_one]
  simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply, hl,
    map_smul, FunLike.coe_smul, Pi.smul_apply, hB, smul_zero]

/-- **The area of a map with values on an affine line vanishes**: `u = p + f v` with `f`
differentiable has `du = df ⊗ v` and `ω(v, v) = 0`. -/
theorem nodeSec_area_line {m : ℕ} (X : NodalSurface m) (om : SymplecticForm E E) {f : X.S → ℝ}
    (hf : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f) (p v : E) (x : X.S) :
    X.area om (fun y => p + f y • v) x = 0 := by
  have hz : X.surfaceIntegral (fun _ => 0) = 0 := by
    simp [NodalSurface.surfaceIntegral, NodalSurface.chartIntegral]
  unfold NodalSurface.area
  convert hz using 2
  ext y a b
  by_cases hy : y ∈ connectedComponent x
  · simp only [Set.indicator_of_mem hy]
    have hL : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => p + r • v) (f y) :=
      ((contDiff_const.add (contDiff_id.smul contDiff_const) :
        ContDiff ℝ ∞ (fun r : ℝ => p + r • v)).contMDiff.mdifferentiableAt (by simp))
    have h0 : ∀ q w : E, om.form q w w = 0 := fun q w => by
      have := om.antisymm q w w; linarith
    have hcomp : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => p + f y • v) y =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => p + r • v) (f y)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f y) :=
      mfderiv_comp (f := f) (g := fun r : ℝ => p + r • v) y hL (hf y)
    rw [hcomp]
    exact nodeSec_bilin_line _ (h0 _ _) _ rfl _ a b
  · simp [hy]

/-! ## 2. The slice of sections -/

/-- **The data of the slice**: a cut-off `β`, the centre `q`, smooth scalar functions
`g₁, …, g_N` on `S` vanishing on `D_x ∪ D_y` (off the core `nodeGoodCore`), linearly
independent, and a direction `v ≠ 0`. -/
structure NodeSecData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  β : ℝ → ℝ
  hβ : IsCutoff β
  q : E
  N : ℕ
  g : Fin N → twoSpheres.S → ℝ
  smooth : ∀ i, NodeSecSmooth (E := ℝ) (g i)
  core : ∀ i z, z ∉ nodeGoodCore → g i z = 0
  indep : LinearIndependent ℝ g
  v : E
  hv : v ≠ 0

namespace NodeSecData

variable (d : NodeSecData E)

/-- The parameters `(c, θ) ∈ E × ℝ^N` of the sections. -/
abbrev Par : Type := E × EuclideanSpace ℝ (Fin d.N)

/-- The scalar part `∑ θ_i g_i`. -/
def h (θ : EuclideanSpace ℝ (Fin d.N)) (z : twoSpheres.S) : ℝ := ∑ i, θ i * d.g i z

/-- **The section** `η_{(c,θ)} = c + (∑ θ_i g_i) v`. -/
def eta (x : d.Par) (z : twoSpheres.S) : E := x.1 + d.h x.2 z • d.v

variable {d}

lemma h_smooth (θ : EuclideanSpace ℝ (Fin d.N)) : NodeSecSmooth (E := ℝ) (d.h θ) := by
  constructor
  · exact contMDiff_finsetSum fun i _ => contMDiff_const.mul (d.smooth i).1
  · exact contMDiff_finsetSum fun i _ => contMDiff_const.mul (d.smooth i).2

lemma h_core (θ : EuclideanSpace ℝ (Fin d.N)) {z : twoSpheres.S} (hz : z ∉ nodeGoodCore) :
    d.h θ z = 0 := by
  simp [h, d.core _ z hz]

lemma h_continuous (θ : EuclideanSpace ℝ (Fin d.N)) : Continuous (d.h θ) := by
  have h1 := (h_smooth θ).1.continuous
  have h2 := (h_smooth θ).2.continuous
  exact continuous_sum_dom.2 ⟨h1, h2⟩

lemma not_mem_core_x : nodeU_x ∉ nodeGoodCore := fun h => h.1 (mem_insert _ _)

lemma not_mem_core_y : nodeU_y ∉ nodeGoodCore := fun h => h.2 (mem_insert _ _)

lemma not_mem_core_σx (p : HalfP) : nodeU_stdDisks.σx p ∉ nodeGoodCore := fun h =>
  h.1 (mem_insert_of_mem _ (mem_range_self p))

lemma not_mem_core_σy (p : HalfN) : nodeU_stdDisks.σy p ∉ nodeGoodCore := fun h =>
  h.2 (mem_insert_of_mem _ (mem_range_self p))

lemma eta_of_not_mem (x : d.Par) {z : twoSpheres.S} (hz : z ∉ nodeGoodCore) :
    d.eta x z = x.1 := by
  simp [eta, h_core x.2 hz]

/-- **The sections of the slice are distinct**: `(c, θ) ↦ η_{(c,θ)}` is injective. -/
theorem eta_injective : Injective d.eta := by
  intro x x' he
  have hc : x.1 = x'.1 := by
    have := congrFun he nodeU_x
    rwa [eta_of_not_mem x not_mem_core_x, eta_of_not_mem x' not_mem_core_x] at this
  have hh : ∀ z, d.h x.2 z = d.h x'.2 z := fun z => by
    have := congrFun he z
    simp only [eta, hc, add_right_inj] at this
    exact smul_left_injective ℝ d.hv this
  have hθ : ∀ i, x.2 i - x'.2 i = 0 := by
    refine Fintype.linearIndependent_iff.1 d.indep (fun i => x.2 i - x'.2 i) ?_
    funext z
    have := hh z
    simp only [h] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, this, sub_self]
  refine Prod.ext hc ?_
  ext i
  exact sub_eq_zero.1 (hθ i)

/-- **The sections of the slice lie in the splicing core** `K` for every `a ∈ B_{1/2}`: they
are constant on the discs, so the anti-gluing vanishes as for the constant sections. -/
theorem eta_mem_K {a : ℂ} (ha : ‖a‖ < 1 / 2) (x : d.Par) :
    (a, d.eta x) ∈ nodeU_K nodeU_stdDisks d.β := by
  have hK := nodeGood_const_mem_K (β := d.β) ha x.1
  have hpair : nodeU_pair nodeU_stdDisks (d.eta x) =
      nodeU_pair nodeU_stdDisks (fun _ => x.1 : twoSpheres.S → E) := by
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · exact eta_of_not_mem x (not_mem_core_σx p)
    · exact eta_of_not_mem x (not_mem_core_σy p)
  refine ⟨ha, nodeU_mem_sec_of_continuous _
    (continuous_const.add ((h_continuous x.2).smul continuous_const)) ?_, fun h0 => ?_⟩
  · change d.eta x nodeU_x = d.eta x nodeU_y
    rw [eta_of_not_mem x not_mem_core_x, eta_of_not_mem x not_mem_core_y]
  · rw [hpair]; exact hK.2.2 h0

/-- The sections of the slice are smooth. -/
lemma eta_smooth (x : d.Par) : NodeSecSmooth (d.eta x) :=
  ⟨contMDiff_const.add ((h_smooth x.2).1.smul contMDiff_const),
    contMDiff_const.add ((h_smooth x.2).2.smul contMDiff_const)⟩

/-- For `θ ≠ 0` the section is not constant. -/
theorem eta_nonconst (x : d.Par) (hθ : x.2 ≠ 0) : ∃ z z', d.eta x z ≠ d.eta x z' := by
  by_contra hne
  push Not at hne
  apply hθ
  have hh : d.h x.2 = 0 := funext fun z => by
    have := hne z nodeU_x
    rw [eta_of_not_mem x not_mem_core_x] at this
    simp only [eta, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_right d.hv
  have := Fintype.linearIndependent_iff.1 d.indep (fun i => x.2 i) (by
    funext z
    have := congrFun hh z
    simpa [h] using this)
  ext i
  exact this i

end NodeSecData

/-! ## 3. The glued maps of the slice -/

section Glued

variable {d : NodeSecData E}

/-- The scalar glued function on `S²` for `a ≠ 0`: `nodeSec_G` of `∑ θ_i g_i`, read through
`M_{c(a)}⁻¹`. -/
def nodeSec_f (d : NodeSecData E) (a : ℂ) (θ : EuclideanSpace ℝ (Fin d.N)) (y : S2) : ℝ :=
  nodeSec_G d.β a (d.h θ) (nodeSa_mobInv (nodeSa_c a) y)

lemma nodeSec_G_line (β : ℝ → ℝ) (a : ℂ) (c v : E) (h : twoSpheres.S → ℝ) (y : S2) :
    nodeSec_G β a (fun z => c + h z • v) y = c + nodeSec_G (E := ℝ) β a h y • v := by
  unfold nodeSec_G
  split_ifs
  · rfl
  · rfl
  · simp only [smul_eq_mul, smul_add, smul_smul, add_smul]
    module

lemma nodeSec_u_line (a : ℂ) (x : d.Par) :
    nodeSec_u d.β a d.q (d.eta x) = fun y => (d.q + x.1) + nodeSec_f d a x.2 y • d.v := by
  funext y
  change d.q + nodeSec_G d.β a (fun z => x.1 + d.h x.2 z • d.v) _ = _
  rw [nodeSec_G_line, add_assoc]
  rfl

lemma nodeSec_contMDiff_f (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (θ : EuclideanSpace ℝ (Fin d.N)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (nodeSec_f d a θ) := by
  have := nodeSec_contMDiff_u d.hβ ha0 ha (0 : ℝ) (NodeSecData.h_smooth θ)
  have e : nodeSec_f d a θ = nodeSec_u d.β a 0 (d.h θ) :=
    funext fun y => by simp [nodeSec_u, nodeSec_f]
  rw [e]; exact this

lemma nodeSec_glued0_line (x : d.Par) :
    nodeU_glued0 (Equiv.refl E) d.q (d.eta x) = fun z => (d.q + x.1) + d.h x.2 z • d.v := by
  funext z
  rw [nodeSec_glued0_eq]
  rcases z with y | y <;> simp [NodeSecData.eta, add_assoc]

lemma nodeSec_contMDiff_h (θ : EuclideanSpace ℝ (Fin d.N)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (d.h θ) := by
  have h := NodeSecData.h_smooth θ
  have : d.h θ = Sum.elim (fun y => d.h θ (Sum.inl y : S22)) (fun y => d.h θ (Sum.inr y : S22)) :=
    funext fun z => by rcases z with y | y <;> rfl
  rw [this]
  exact h.1.sumElim h.2

end Glued

/-! ## 4. The stable maps of the slice -/

section Obj

variable (om : SymplecticForm E E) (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) (d : NodeSecData E)

/-- **The glued map over `a = 0`** as a stable map on `twoSpheres`: `exp_u(η) = q + η`. -/
def nodeSecObj0 (x : d.Par) : StableMap om 4 k δ where
  dom := twoSpheres
  u := nodeU_glued0 (Equiv.refl E) d.q (d.eta x)
  continuous := (nodeSec_regular_zero (d.eta_smooth x) d.q k hδ).1
  nodal := (nodeSec_regular_zero (d.eta_smooth x) d.q k hδ).2.1
  regular z _ := (nodeSec_regular_zero (d.eta_smooth x) d.q k hδ).2.2 z
  matching z z' hz := by
    have hz : s(z, z') = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hz
    rw [nodeSec_glued0_line]
    have hx : d.h x.2 (Sum.inl (pt 2)) = 0 := NodeSecData.h_core x.2 NodeSecData.not_mem_core_x
    have hy : d.h x.2 (Sum.inr (pt 2)) = 0 := NodeSecData.h_core x.2 NodeSecData.not_mem_core_y
    rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hx, hy]
  area_nonneg z := by
    rw [nodeSec_glued0_line]
    exact (nodeSec_area_line twoSpheres om
      ((nodeSec_contMDiff_h x.2).mdifferentiable (by simp)) _ _ z).symm.le
  stable z h := absurd h (twoSpheres_not_unstable z)

/-- **The glued map over `a ≠ 0`** as a stable map on `S_a = nodeSa_surf a`:
`nodeSec_u a`, with `nodeSec_u a ∘ Ψ_a = ⊕_a exp_u(η)`. -/
def nodeSecObjSa (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (x : d.Par) : StableMap om 4 k δ where
  dom := nodeSa_surf a ha0 ha
  u := nodeSec_u d.β a d.q (d.eta x)
  continuous := (nodeSec_contMDiff_u d.hβ ha0 ha d.q (d.eta_smooth x)).continuous
  nodal p hp := absurd hp (Set.notMem_empty p)
  regular z _ := ((memoir_glued_regular_node d.hβ d.q (d.eta_smooth x) k hδ).2 a ha0 ha).2.2.2 z
  matching _ _ hz := absurd hz (Set.notMem_empty _)
  area_nonneg z := by
    rw [nodeSec_u_line]
    exact (nodeSec_area_line (nodeSa_surf a ha0 ha) om
      ((nodeSec_contMDiff_f a ha0 ha x.2).mdifferentiable (by simp)) _ _ z).symm.le
  stable z h := absurd h (nodeSa_not_unstable z)

/-- **The stable maps of the slice**: `nodeSecObj a (c, θ)` is the glued map
`⊕_a exp_u(η_{(c,θ)})` on `S_a`, `a ∈ B_{1/2}`. -/
def nodeSecObj (a : nodeGoodBall) (x : d.Par) : StableMap om 4 k δ :=
  if h : (a : ℂ) = 0 then nodeSecObj0 om k hδ d x
  else nodeSecObjSa om k hδ d a h (nodeGood_norm_lt a) x

variable {om k hδ d}

lemma nodeSecObj_dom (a : nodeGoodBall) (x : d.Par) :
    (nodeSecObj om k hδ d a x).dom = nodeGoodDom a := by
  unfold nodeSecObj
  split_ifs with h
  · exact (nodeGoodDom_zero h).symm
  · exact (nodeGoodDom_ne h).symm

/-- **`nodeSecObj a (c, θ)` represents `α_{(a,η_{(c,θ)})}`** (Definition 3.9, `nodeSa_IsFam`). -/
theorem nodeSecObj_isFam (a : nodeGoodBall) (x : d.Par) :
    nodeSa_IsFam (Equiv.refl E) d.q d.β (nodeSecObj om k hδ d a x) a (nodeGood_norm_lt a)
      (d.eta x) := by
  unfold nodeSa_IsFam
  split_ifs with h0
  · rw [nodeSecObj, dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · rw [nodeSecObj, dif_neg h0]
    exact ⟨rfl, fun z => nodeSec_u_Psi d.hβ h0 (nodeGood_norm_lt a) d.q (d.eta x) z⟩

/-- **Proposition 3.12 on the slice**: an isomorphism `nodeSecObj a x → nodeSecObj a' x'` forces
`a = a'`, `x = x'`; every automorphism of `nodeSecObj a x` is the identity. -/
theorem nodeSec_proposition_3_12 {a a' : nodeGoodBall} {x x' : d.Par} :
    (Nonempty ((nodeSecObj om k hδ d a x).Iso (nodeSecObj om k hδ d a' x')) → a = a' ∧ x = x') ∧
      ∀ g : (nodeSecObj om k hδ d a x).Iso (nodeSecObj om k hδ d a x),
        g = StableMap.Iso.refl _ := by
  have H := memoir_proposition_3_12_node d.hβ (nodeGood_norm_lt a) (nodeGood_norm_lt a')
    (d.eta_mem_K (nodeGood_norm_lt a) x) (d.eta_mem_K (nodeGood_norm_lt a') x')
    (nodeSecObj_isFam (om := om) (k := k) (hδ := hδ) a x)
    (nodeSecObj_isFam (om := om) (k := k) (hδ := hδ) a' x')
  refine ⟨fun hf => ?_, H.2⟩
  obtain ⟨h1, h2, -⟩ := H.1 hf
  exact ⟨Subtype.ext h1, NodeSecData.eta_injective h2⟩

theorem nodeSec_iso {a a' : nodeGoodBall} {x x' : d.Par}
    (f : (nodeSecObj om k hδ d a x).Iso (nodeSecObj om k hδ d a' x')) : a = a' ∧ x = x' :=
  nodeSec_proposition_3_12.1 ⟨f⟩

theorem nodeSec_aut_eq_refl {a : nodeGoodBall} {x : d.Par}
    (f : (nodeSecObj om k hδ d a x).Iso (nodeSecObj om k hδ d a x)) : f = StableMap.Iso.refl _ :=
  (nodeSec_proposition_3_12 (a' := a) (x' := x)).2 f

theorem nodeSecObj_injective {a a' : nodeGoodBall} {x x' : d.Par}
    (h : nodeSecObj om k hδ d a x = nodeSecObj om k hδ d a' x') : a = a' ∧ x = x' := by
  have f : (nodeSecObj om k hδ d a x).Iso (nodeSecObj om k hδ d a' x') := by
    rw [← h]; exact StableMap.Iso.refl _
  exact nodeSec_iso f

end Obj

end GWMemoir
