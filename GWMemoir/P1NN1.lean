import GWMemoir.P1NSmTo2
import GWMemoir.NodeProp24Mob

/-!
# Two ghost-bubble charts of one stratum: the isomorphisms between their objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75), for Theorem 1.12 with genus `0`, three marked
points and `Q = ℙ¹ = S²`: the transitions between the ghost-bubble charts `N_s(c)` and `N_s(c')`
(`p1npUnif`, `GWMemoir.P1NP312Unif`) of one stratum `s` at two centres `c`, `c'`.

The objects of `N_s(c)` are `(p1NDom0 s, M_c ∘ exp_{u₀}(η))` over `a = 0` and
`(S_a, M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹)` over `a ≠ 0` (`p1nfObj`).  On the main sphere the marked
point is `e₀` and the nodal point is `e₂`; the stabilization point `σ = e₁` is forgotten.  On the
sphere model of `S_a` the marked points are `e₀`, `e₂` and `χ⁻¹(κ(c(a)))`, and `Ψ_a(σ) = -e₂`.
Here the isomorphisms between an object of `N_s(c)` and one of `N_s(c')` are determined.

## The Möbius maps fixing `e₀` and `e₂`

For `q ≠ e₀, e₂`, `μ_q = M_{(e₀, q, e₂)}` is the holomorphic automorphism of `S²` with `e₀ ↦ e₀`,
`e₁ ↦ q`, `e₂ ↦ e₂` (`p1nnMu`); every holomorphic automorphism of `S²` fixing `e₀` and `e₂` is
one of them (**`p1nn_holAut_eq_mu`**).  `p1nnDom s q`: the automorphism of the nodal domain
`p1nnMu q ⊔ id` (`Diffeomorph.sumCongr`).

## Over `a = 0`

* **`p1nn_dom0_iso`**: every automorphism `f` of the nodal domain `p1NDom0 s` is
  `(p1nnDom s q)⁻¹` for `q` the point of the main sphere with `f(q) = σ`: the identity on the
  ghost (three special points), a Möbius map fixing `e₀` and `e₂` on the main sphere.
* **`p1nn_iso_zero_iff`**: for `x ∈ O_c`, `x' ∈ O_{c'}` over `a = a' = 0`,
  `Ψ_c(x) ≅ Ψ_{c'}(x')` iff there is `q ≠ e₀, e₂` with `u_{x'} = u_x ∘ p1nnDom s q`, i.e.
  `M_{c'} ∘ exp(η')(z) = M_c ∘ exp(η)(μ_q z)` on the main sphere and
  `M_{c'} ∘ exp(η') = M_c ∘ exp(η)` on the ghost.
* **`p1nn_iso_zero_sig`** (the moved stabilization point): then `M_c(exp(η)(q)) = c'₁`, the
  equation that determines `q` (Lemma 3.15).
* **`p1nn_iso_zero_eta`**: then `η'(y) = ex_{u₀(y)}⁻¹(M_{c'}⁻¹ M_c(exp(η)(D_q y)))`, the target
  composition by `g = M_{c'}⁻¹ M_c` (`GWMemoir.P1MobCompMRd`, `mmTh`) after the domain map `D_q`.
* `p1nn_not_iso_zero_ne`, `p1nn_not_iso_ne_zero`: no object over `a = 0` is isomorphic to one
  over `a ≠ 0`.

## Over `a ≠ 0`

* **`p1nn_domSa_iso`**: an isomorphism `S_a → S_{a'}` of the glued domains (three marked points)
  is `μ_p` for `p = f(e₁)`: it fixes `e₀` and `e₂`.
* **`p1nn_iso_ne_iff`**: for `a, a' ≠ 0`, `Ψ_c(x) ≅ Ψ_{c'}(x')` iff there is `p ≠ e₀, e₂` with
  `μ_p(χ⁻¹κ(c(a))) = χ⁻¹κ(c(a'))` and `u_{x'} ∘ μ_p = u_x`.
* **`p1nn_iso_ne_sig`**: then `u_x(μ_p⁻¹(-e₂)) = c'₁`.

## Witness

`p1nn_iso_zero_iff_self`: for `c' = c`, `x' = x` the condition holds with `q = e₁`
(`p1nnDom s e₁` is the identity); `p1nnMu_one`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The Möbius maps fixing `e₀` and `e₂` -/

section Mu

lemma p1nn_pt01 : (pt 0 : S2) ≠ pt 1 := fun h => absurd (pt_injective h) (by decide)
lemma p1nn_pt02 : (pt 0 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
lemma p1nn_pt12 : (pt 1 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)

/-- **The triple `(e₀, q, e₂)`**, for `q ≠ e₀, e₂`. -/
def p1nnConf (q : S2) (h0 : q ≠ pt 0) (h2 : q ≠ pt 2) : p1Conf3 :=
  ⟨(pt 0, q, pt 2), h0.symm, p1nn_pt02, h2⟩

/-- **`μ_q = M_{(e₀, q, e₂)}`**: `e₀ ↦ e₀`, `e₁ ↦ q`, `e₂ ↦ e₂`. -/
def p1nnMu (q : S2) (h0 : q ≠ pt 0) (h2 : q ≠ pt 2) : S2 → S2 := p1Mob (p1nnConf q h0 h2)

variable {q : S2} {h0 : q ≠ pt 0} {h2 : q ≠ pt 2}

@[simp] lemma p1nnMu_e0 : p1nnMu q h0 h2 (pt 0) = pt 0 := p1Mob_eval _ 0
@[simp] lemma p1nnMu_e1 : p1nnMu q h0 h2 (pt 1) = q := p1Mob_eval _ 1
@[simp] lemma p1nnMu_e2 : p1nnMu q h0 h2 (pt 2) = pt 2 := p1Mob_eval _ 2

lemma p1nnMu_injective : Injective (p1nnMu q h0 h2) := p1Mob_injective _

/-- `μ_{e₁}` is the identity. -/
theorem p1nnMu_one (y : S2) : p1nnMu (pt 1) p1nn_pt01.symm p1nn_pt12 y = y := by
  have e : p1nnConf (pt 1) p1nn_pt01.symm p1nn_pt12 = p1Std := by
    apply Subtype.ext
    rfl
  unfold p1nnMu
  rw [e]
  exact p1Mob_std y

/-- `μ_q` as a diffeomorphism of `S²`. -/
def p1nnMuD (q : S2) (h0 : q ≠ pt 0) (h2 : q ≠ pt 2) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  p1MAutDiffeo (p1MobAut (p1nnConf q h0 h2))

lemma p1nnMuD_apply (y : S2) : p1nnMuD q h0 h2 y = p1nnMu q h0 h2 y := rfl

lemma p1nnMuD_holo (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nnMuD q h0 h2) x).comp (jStdMap x) =
      (jStdMap (p1nnMuD q h0 h2 x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nnMuD q h0 h2) x) :=
  ContinuousLinearMap.ext fun v => (p1Mob_holo (p1nnConf q h0 h2) x v).symm

/-- **Every holomorphic automorphism of `S²` fixing `e₀` and `e₂` is `μ_p`, `p = φ(e₁)`.** -/
theorem p1nn_holAut_eq_mu (Φ : HolAutS2) (h0' : Φ.φ (pt 0) = pt 0) (h2' : Φ.φ (pt 2) = pt 2) :
    ∃ (hp0 : Φ.φ (pt 1) ≠ pt 0) (hp2 : Φ.φ (pt 1) ≠ pt 2),
      Φ.φ = p1nnMu (Φ.φ (pt 1)) hp0 hp2 := by
  have hinj : Injective Φ.φ := Function.LeftInverse.injective Φ.left
  have hp0 : Φ.φ (pt 1) ≠ pt 0 := fun e => p1nn_pt01.symm (hinj (e.trans h0'.symm))
  have hp2 : Φ.φ (pt 1) ≠ pt 2 := fun e => p1nn_pt12 (hinj (e.trans h2'.symm))
  refine ⟨hp0, hp2, p1Mob_unique _ Φ fun i => ?_⟩
  fin_cases i
  · exact h0'
  · rfl
  · exact h2'

end Mu

/-! ## 2. The automorphisms of the nodal domain -/

section Dom0

variable (s : Fin 3)

lemma p1nn_mfderiv_refl (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) x : E2 →L[ℝ] E2) =
      ContinuousLinearMap.id ℝ E2 := by
  have e : ((Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) : S2 → S2) = id := rfl
  rw [e, mfderiv_id]
  rfl

/-- **The automorphism `μ_q ⊔ id` of the nodal domain `p1NDom0 s`**: `μ_q` on the main sphere, the
identity on the ghost. -/
def p1nnDom (q : S2) (h0 : q ≠ pt 0) (h2 : q ≠ pt 2) : (p1NDom0 s).Iso (p1NDom0 s) where
  φ := Diffeomorph.sumCongr (p1nnMuD q h0 h2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)
  holo := by
    rintro (x | x)
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1nnMuD q h0 h2)
          (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)) (Sum.inl x)).comp (jStdMap x) =
        (jStdMap (p1nnMuD q h0 h2 x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (Diffeomorph.sumCongr (p1nnMuD q h0 h2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)) (Sum.inl x))
      rw [nodeProp24_mfderiv_sum_inl]
      exact p1nnMuD_holo x
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1nnMuD q h0 h2)
          (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)) (Sum.inr x)).comp (jStdMap x) =
        (jStdMap x).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (Diffeomorph.sumCongr (p1nnMuD q h0 h2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)) (Sum.inr x))
      rw [nodeProp24_mfderiv_sum_inr, p1nn_mfderiv_refl]
      rfl
  marked i := by
    change Diffeomorph.sumCongr (p1nnMuD q h0 h2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)
      (markedTwo (p1NLab s i)) = markedTwo (p1NLab s i)
    have h1 := p1NLab_ne_one s i
    generalize p1NLab s i = k at h1 ⊢
    fin_cases k
    · change Sum.inl (p1nnMu q h0 h2 (pt 0)) = Sum.inl (pt 0)
      rw [p1nnMu_e0]
    · exact absurd rfl h1
    · rfl
    · rfl
  nodes := by
    change Sym2.map (Diffeomorph.sumCongr (p1nnMuD q h0 h2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)) ''
      {s(Sum.inl (pt 2), Sum.inr (pt 2))} = {s(Sum.inl (pt 2), Sum.inr (pt 2))}
    rw [image_singleton, Sym2.map_mk]
    change {s(Sum.inl (p1nnMu q h0 h2 (pt 2)), Sum.inr (pt 2))} = _
    rw [p1nnMu_e2]

variable {s}

@[simp] lemma p1nnDom_inl {q : S2} {h0 : q ≠ pt 0} {h2 : q ≠ pt 2} (z : S2) :
    (p1nnDom s q h0 h2).φ (Sum.inl z) = Sum.inl (p1nnMu q h0 h2 z) := rfl

@[simp] lemma p1nnDom_inr {q : S2} {h0 : q ≠ pt 0} {h2 : q ≠ pt 2} (z : S2) :
    (p1nnDom s q h0 h2).φ (Sum.inr z) = Sum.inr z := rfl

/-- `p1nnDom s e₁` is the identity. -/
lemma p1nnDom_one (y : S22) : (p1nnDom s (pt 1) p1nn_pt01.symm p1nn_pt12).φ y = y := by
  rcases y with z | z
  · rw [p1nnDom_inl, p1nnMu_one]
  · rfl

/-- An automorphism of `p1NDom0 s` keeps the main sphere. -/
lemma p1nn_dom0_inl (f : (p1NDom0 s).Iso (p1NDom0 s)) (x : S2) :
    ∃ y, f.φ (Sum.inl x) = Sum.inl y := by
  have h0 : f.φ (Sum.inl (pt 0) : S22) = (Sum.inl (pt 0) : S22) := by
    have := f.marked (p1NMain s)
    rwa [p1NDom0_marked_main] at this
  exact nodeU_mapsTo_inl (g := f.φ) f.φ.continuous h0 x

/-- **An automorphism of `p1NDom0 s` fixes the nodal points.** -/
lemma p1nn_dom0_node (f : (p1NDom0 s).Iso (p1NDom0 s)) :
    f.φ (Sum.inl (pt 2)) = Sum.inl (pt 2) ∧ f.φ (Sum.inr (pt 2)) = Sum.inr (pt 2) := by
  have hmem : s(f.φ (Sum.inl (pt 2)), f.φ (Sum.inr (pt 2))) ∈ (p1NDom0 s).nodes := by
    rw [← f.nodes]
    exact ⟨_, rfl, rfl⟩
  have hmem' : s(f.φ (Sum.inl (pt 2)), f.φ (Sum.inr (pt 2))) =
      s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hmem
  rcases Sym2.eq_iff.1 hmem' with h | h
  · exact h
  · exfalso
    obtain ⟨y, hy⟩ := p1nn_dom0_inl f (pt 2)
    rw [h.1] at hy
    exact Sum.inr_ne_inl hy

/-- **Every automorphism of the nodal domain is `(p1nnDom s q)⁻¹`**, `q` the point of the main
sphere sent to `σ = e₁`: `f(μ_q z) = z` on the main sphere, `f = id` on the ghost. -/
theorem p1nn_dom0_iso (f : (p1NDom0 s).Iso (p1NDom0 s)) :
    ∃ (q : S2) (h0 : q ≠ pt 0) (h2 : q ≠ pt 2), ∀ y, f.φ ((p1nnDom s q h0 h2).φ y) = y := by
  obtain ⟨q, hq⟩ := p1nn_dom0_inl f.symm (pt 1)
  have hs0 : f.symm.φ (Sum.inl (pt 0) : S22) = (Sum.inl (pt 0) : S22) := by
    have := f.symm.marked (p1NMain s)
    rwa [p1NDom0_marked_main] at this
  have hs2 := (p1nn_dom0_node f.symm).1
  have hinj : Injective f.symm.φ := f.symm.φ.injective
  have h0 : q ≠ pt 0 := fun e => by
    rw [e, ← hs0] at hq
    exact p1nn_pt01.symm (Sum.inl_injective (hinj hq))
  have h2 : q ≠ pt 2 := fun e => by
    rw [e, ← hs2] at hq
    exact p1nn_pt12 (Sum.inl_injective (hinj hq))
  refine ⟨q, h0, h2, ?_⟩
  set D := p1nnDom s q h0 h2
  set g := D.trans f
  have hg1 : g.φ (Sum.inl (pt 1)) = Sum.inl (pt 1) := by
    change f.φ (D.φ (Sum.inl (pt 1))) = _
    rw [p1nnDom_inl, p1nnMu_e1, ← hq]
    exact f.apply_symm_apply _
  have hm0 : g.φ (Sum.inl (pt 0) : S22) = (Sum.inl (pt 0) : S22) := by
    have := g.marked (p1NMain s)
    rwa [p1NDom0_marked_main] at this
  have hg0 : g.φ (Sum.inr (pt 0) : S22) = (Sum.inr (pt 0) : S22) := by
    have := g.marked (p1NGhost s 0)
    rwa [p1NDom0_marked_ghost0] at this
  have hg1' : g.φ (Sum.inr (pt 1) : S22) = (Sum.inr (pt 1) : S22) := by
    have := g.marked (p1NGhost s 1)
    rwa [p1NDom0_marked_ghost1] at this
  let g' : twoSpheres.Iso twoSpheres :=
    { φ := g.φ
      holo := g.holo
      marked := fun i => by
        fin_cases i
        · exact hm0
        · exact hg1
        · exact hg0
        · exact hg1'
      nodes := g.nodes }
  intro y
  exact nodeU_iso_apply g' y

end Dom0

/-! ## 3. The glued domains -/

section DomSa

variable (s : Fin 3) {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0}
  {ha' : ‖a'‖ < 1 / 2}

/-- A holomorphic automorphism of the sphere from an isomorphism of glued domains. -/
def p1nnHolOfSa (f : (p1NDomSa s a ha0 ha).Iso (p1NDomSa s a' ha0' ha')) : HolAutS2 where
  φ := f.φ
  ψ := f.φ.symm
  smooth_φ := f.φ.contMDiff
  smooth_ψ := f.φ.symm.contMDiff
  left := f.φ.symm_apply_apply
  right := f.φ.apply_symm_apply
  holo y v := (congrArg (fun L => L v) (f.holo y)).symm

/-- **An isomorphism `S_a → S_{a'}` of the glued domains is `μ_p`, `p = f(e₁)`**: it fixes the
marked points `e₀` and `e₂`. -/
theorem p1nn_domSa_iso (f : (p1NDomSa s a ha0 ha).Iso (p1NDomSa s a' ha0' ha')) :
    ∃ (h0 : f.φ (pt 1) ≠ pt 0) (h2 : f.φ (pt 1) ≠ pt 2),
      ∀ y, f.φ y = p1nnMu (f.φ (pt 1)) h0 h2 y := by
  have e0 : f.φ (pt 0) = pt 0 := by
    have := f.marked (p1NMain s)
    rwa [p1NDomSa_marked_main, p1NDomSa_marked_main] at this
  have e2 : f.φ (pt 2) = pt 2 := by
    have := f.marked (p1NGhost s 0)
    rwa [p1NDomSa_marked_ghost0, p1NDomSa_marked_ghost0] at this
  obtain ⟨hp0, hp2, e⟩ := p1nn_holAut_eq_mu (p1nnHolOfSa s f) e0 e2
  exact ⟨hp0, hp2, fun y => congrFun e y⟩

/-- **The isomorphism `μ_p : S_a → S_{a'}`** when `μ_p(χ⁻¹κ(c(a))) = χ⁻¹κ(c(a'))`. -/
def p1nnDomSa {p : S2} (h0 : p ≠ pt 0) (h2 : p ≠ pt 2)
    (hk : p1nnMu p h0 h2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c a'))) :
    (p1NDomSa s a ha0 ha).Iso (p1NDomSa s a' ha0' ha') where
  φ := p1nnMuD p h0 h2
  holo x := p1nnMuD_holo x
  marked i := by
    change p1nnMu p h0 h2 (nodeSa_marked a (p1NLab s i)) = nodeSa_marked a' (p1NLab s i)
    have h1 := p1NLab_ne_one s i
    generalize p1NLab s i = k at h1 ⊢
    fin_cases k
    · exact p1nnMu_e0
    · exact absurd rfl h1
    · exact p1nnMu_e2
    · exact hk
  nodes := by
    change (Sym2.map (p1nnMuD p h0 h2)) '' (∅ : Set (Sym2 S2)) = ∅
    exact image_empty _

end DomSa

/-! ## 4. The objects of two charts of one stratum -/

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}

section Obj

variable (s : Fin 3) {c c' : p1Conf3} {r r' : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (h' : P1NFRad hA δ h0 hmono hD c' r')

/-- The map `u_x = M_c ∘ exp_{u₀}(η_x)` of the object of `x` over `a = 0`. -/
abbrev p1nnU0 (c : p1Conf3) (v : (p1NEuSc hA δ h0 hmono hD) 0) : S22 → S2 :=
  p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD v)

/-- The map `u_x = M_c ∘ ⊕_a exp_{u₀}(η_x) ∘ Ψ_a⁻¹` of the object of `x` over `a ≠ 0`. -/
abbrev p1nnUSa (c : p1Conf3) (β : ℝ → ℝ) (a : ℂ) (v : (p1NEuSc hA δ h0 hmono hD) 0) : S2 → S2 :=
  p1NMapSa p1NLoc c β a (p1NEta hA δ h0 hmono hD v)

/-- **No object over `a = 0` is isomorphic to one over `a ≠ 0`.** -/
theorem p1nn_not_iso_zero_ne (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r') (ha : x.1.1 = 0) (ha' : x'.1.1 ≠ 0)
    (f : (p1nfObj s h x).Iso (p1nfObj s h' x')) : False := by
  have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1NZeroObjO s h.zero le_rfl x.2 →
      α' = p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ p1NLoc_affine c' h'.glu x'.2 ha'
        (p1ng_small_of p1nf_small ha'
          (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x'.2).1)) s (δ 0) →
      α.Iso α' → False := by
    rintro _ _ rfl rfl f
    exact p1np_not_iso s (ha0 := ha')
      (ha := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x'.2).1) f.φ
  exact key _ _ (p1nfObj_of_zero s h x ha) (p1nfObj_of_ne s h' x' ha') f

/-- **No object over `a ≠ 0` is isomorphic to one over `a = 0`.** -/
theorem p1nn_not_iso_ne_zero (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r') (ha : x.1.1 ≠ 0) (ha' : x'.1.1 = 0)
    (f : (p1nfObj s h x).Iso (p1nfObj s h' x')) : False :=
  p1nn_not_iso_zero_ne s h' h x' x ha' ha f.symm

/-- **The gluing parameters vanish together**: if `Ψ_c(x) ≅ Ψ_{c'}(x')`, then `a = 0` iff
`a' = 0`. -/
theorem p1nn_iso_zero_iff_zero (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r') (f : (p1nfObj s h x).Iso (p1nfObj s h' x')) :
    x.1.1 = 0 ↔ x'.1.1 = 0 := by
  constructor
  · intro ha
    by_contra ha'
    exact p1nn_not_iso_zero_ne s h h' x x' ha ha' f
  · intro ha'
    by_contra ha
    exact p1nn_not_iso_ne_zero s h h' x x' ha ha' f

/-- **Over `a = a' = 0`: `Ψ_c(x) ≅ Ψ_{c'}(x')` iff `u_{x'} = u_x ∘ p1nnDom s q` for some
`q ≠ e₀, e₂`**: `M_{c'} ∘ exp(η') = M_c ∘ exp(η) ∘ μ_q` on the main sphere and
`M_{c'} ∘ exp(η') = M_c ∘ exp(η)` on the ghost. -/
theorem p1nn_iso_zero_iff (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r') (ha : x.1.1 = 0) (ha' : x'.1.1 = 0) :
    Nonempty ((p1nfObj s h x).Iso (p1nfObj s h' x')) ↔
      ∃ (q : S2) (hq0 : q ≠ pt 0) (hq2 : q ≠ pt 2), ∀ y,
        p1nnU0 c' x'.1.2 y = p1nnU0 c x.1.2 ((p1nnDom s q hq0 hq2).φ y) := by
  rw [p1nfObj_of_zero s h x ha, p1nfObj_of_zero s h' x' ha']
  constructor
  · rintro ⟨f⟩
    obtain ⟨q, hq0, hq2, hfq⟩ := p1nn_dom0_iso f.φ
    refine ⟨q, hq0, hq2, fun y => ?_⟩
    exact (congrArg (p1nnU0 c' x'.1.2) (hfq y)).symm.trans (f.comm _)
  · rintro ⟨q, hq0, hq2, hrel⟩
    refine ⟨⟨(p1nnDom s q hq0 hq2).symm, fun y => (hrel _).trans ?_⟩⟩
    exact congrArg (p1nnU0 c x.1.2) ((p1nnDom s q hq0 hq2).apply_symm_apply y)

/-- **The moved stabilization point** (Lemma 3.15): in `p1nn_iso_zero_iff`, `q` is a point of
the main sphere where `u_x = M_c ∘ exp(η)` takes the value `c'₁`. -/
theorem p1nn_iso_zero_sig (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r') {q : S2} {hq0 : q ≠ pt 0} {hq2 : q ≠ pt 2}
    (hrel : ∀ y, p1nnU0 c' x'.1.2 y = p1nnU0 c x.1.2 ((p1nnDom s q hq0 hq2).φ y)) :
    p1nnU0 c x.1.2 (Sum.inl q) = p1Pt c' 1 := by
  have e := hrel (Sum.inl (pt 1))
  rw [p1nnDom_inl, p1nnMu_e1] at e
  exact e.symm.trans (p1NMap0_eta p1NLoc hA δ h0 hmono hD c' x'.1.2).1

/-- **The section of the target point** (target composition after the domain map): in
`p1nn_iso_zero_iff`, `η'(y) = ex_{u₀(y)}⁻¹(M_{c'}⁻¹(u_x(D_q y)))`. -/
theorem p1nn_iso_zero_eta (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r') {q : S2} {hq0 : q ≠ pt 0} {hq2 : q ≠ pt 2}
    (hrel : ∀ y, p1nnU0 c' x'.1.2 y = p1nnU0 c x.1.2 ((p1nnDom s q hq0 hq2).φ y)) (y : S22) :
    p1NEta hA δ h0 hmono hD x'.1.2 y =
      p1NLocInv (p1NFold y) (p1MobInv c' (p1nnU0 c x.1.2 ((p1nnDom s q hq0 hq2).φ y))) := by
  have e := congrArg (p1MobInv c') (hrel y)
  change p1MobInv c' (p1Mob c' (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x'.1.2) y)) = _ at e
  rw [p1MobInv_p1Mob] at e
  rw [← e]
  exact (p1NLocInv_ex _ _).symm

/-- **Witness for `p1nn_iso_zero_iff`**: a point over `a = 0` and itself, with `q = e₁`. -/
theorem p1nn_iso_zero_iff_self (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) :
    ∀ y, p1nnU0 c x.1.2 y =
      p1nnU0 c x.1.2 ((p1nnDom s (pt 1) p1nn_pt01.symm p1nn_pt12).φ y) := fun y => by
  rw [p1nnDom_one]

/-- **Over `a, a' ≠ 0`: `Ψ_c(x) ≅ Ψ_{c'}(x')` iff there is `p ≠ e₀, e₂` with
`μ_p(χ⁻¹κ(c(a))) = χ⁻¹κ(c(a'))` and `u_{x'} ∘ μ_p = u_x`** on the sphere models. -/
theorem p1nn_iso_ne_iff (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r') (ha : x.1.1 ≠ 0) (ha' : x'.1.1 ≠ 0) :
    Nonempty ((p1nfObj s h x).Iso (p1nfObj s h' x')) ↔
      ∃ (p : S2) (hp0 : p ≠ pt 0) (hp2 : p ≠ pt 2),
        p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c x.1.1))) =
          nodeU_chart.symm (nodeSa_kappa (nodeSa_c x'.1.1)) ∧
        ∀ y, p1nnUSa c' β x'.1.1 x'.1.2 (p1nnMu p hp0 hp2 y) = p1nnUSa c β x.1.1 x.1.2 y := by
  have hs := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1
  have hs' := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x'.2).1
  rw [p1nfObj_of_ne s h x ha, p1nfObj_of_ne s h' x' ha']
  constructor
  · rintro ⟨f⟩
    obtain ⟨hp0, hp2, hf⟩ := p1nn_domSa_iso s (ha0 := ha) (ha := hs) (ha0' := ha') (ha' := hs') f.φ
    refine ⟨_, hp0, hp2, ?_, fun y => ?_⟩
    · have hm : f.φ.φ ((p1NDomSa s x.1.1 ha hs).marked (p1NGhost s 1)) =
          (p1NDomSa s x'.1.1 ha' hs').marked (p1NGhost s 1) := f.φ.marked (p1NGhost s 1)
      rw [p1NDomSa_marked_ghost1, p1NDomSa_marked_ghost1] at hm
      exact (hf _).symm.trans hm
    · exact (congrArg (p1nnUSa c' β x'.1.1 x'.1.2) (hf y)).symm.trans (f.comm y)
  · rintro ⟨p, hp0, hp2, hk, hrel⟩
    exact ⟨⟨p1nnDomSa s (ha0 := ha) (ha := hs) (ha0' := ha') (ha' := hs') hp0 hp2 hk, hrel⟩⟩

/-- **The moved stabilization point over `a ≠ 0`**: in `p1nn_iso_ne_iff`,
`u_x(μ_p⁻¹(-e₂)) = c'₁`. -/
theorem p1nn_iso_ne_sig (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r') (ha' : x'.1.1 ≠ 0) {p : S2} {hp0 : p ≠ pt 0}
    {hp2 : p ≠ pt 2}
    (hrel : ∀ y, p1nnUSa c' β x'.1.1 x'.1.2 (p1nnMu p hp0 hp2 y) = p1nnUSa c β x.1.1 x.1.2 y) :
    p1nnUSa c β x.1.1 x.1.2 (p1MobInv (p1nnConf p hp0 hp2) (-pt 2)) = p1Pt c' 1 := by
  have hs' := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x'.2).1
  refine (hrel _).symm.trans ?_
  change p1NMapSa p1NLoc c' β x'.1.1 (p1NEta hA δ h0 hmono hD x'.1.2)
    (p1Mob (p1nnConf p hp0 hp2) (p1MobInv (p1nnConf p hp0 hp2) (-pt 2))) = _
  rw [p1Mob_p1MobInv, p1np_mapSa_sigma p1NLoc hβ c' ha' hs']
  exact (p1NMap0_eta p1NLoc hA δ h0 hmono hD c' x'.1.2).1

end Obj

end GWMemoir
