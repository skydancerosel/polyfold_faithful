import GWMemoir.P1Zf14
import GWMemoir.P1BunY14
import GWMemoir.P1WId1

/-!
# Bundle charts with forms and their local comparison

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98) and
Proposition 3.39, for stable maps of genus `0` with three marked points in `S²`.

A chart of the strong bundle `W → Z` is an M-polyfold `O` with stable maps `o(x)`, a strong bundle
`K → O`, and a relation "`k ∈ K` represents the `(0,1)`-form `ξ` along `o(p k)`".  Two such charts,
of one or of two families, are compared at a pair of points with isomorphic objects by a local
strong bundle isomorphism which is the pull-back of forms.

* `P1zbB d`: a bundle chart with forms; `P1zbB.Good`: every vector represents a form, a form is
  represented by at most one vector, the objects have no automorphisms and are pairwise not
  isomorphic;
* `P1zbLocAt A B q q'`: the local comparison; **`P1zbLocAt.symm`**, **`P1zbLocAt.trans`**;
* `P1zbLocAt.sec`: it carries the vectors which represent `∂̄_J` to those which represent `∂̄_J`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

/-! ## 1. Pull-backs of forms -/

section Pull

variable {m : ℕ} {X Y : NodalSurface m}

/-- The pull-back depends on the map only. -/
theorem p1zb_pull_congr (f f' : X.Iso Y) (h : ∀ x, f.φ x = f'.φ x) (ξ : Form E2 Y) :
    f.pullbackForm ξ = f'.pullbackForm ξ := by
  have e : f'.pullbackForm ((f'.symm.trans f).pullbackForm ξ) = f.pullbackForm ξ := by
    have e1 : (f'.trans (f'.symm.trans f)).pullbackForm ξ =
        (f'.trans f'.symm).pullbackForm (f.pullbackForm ξ) := by
      rw [← NodalSurface.Iso.pullbackForm_trans]; rfl
    rw [← NodalSurface.Iso.pullbackForm_trans, e1]
    exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun x => f'.φ.symm_apply_apply x) _
  rw [← e, NodalSurface.Iso.pullbackForm_of_eq_id (f'.symm.trans f) (fun y => ?_) ξ]
  change f.φ (f'.φ.symm y) = y
  rw [h]
  exact f'.φ.apply_symm_apply y

variable {d : ℝ} {α β γ : StableMap omS2 3 3 d}

/-- The pull-back through an intermediate object. -/
theorem p1zb_pull_via (g : α.Iso β) (f : α.Iso γ) (ξ : Form E2 α.dom) :
    f.symm.φ.pullbackForm ξ =
      (g.symm.trans f).symm.φ.pullbackForm (g.symm.φ.pullbackForm ξ) := by
  rw [← NodalSurface.Iso.pullbackForm_trans]
  exact p1zb_pull_congr _ _ (fun y => (g.φ.φ.symm_apply_apply (f.φ.φ.symm y)).symm) ξ

end Pull

/-! ## 2. Bundle charts with forms -/

/-- **A bundle chart with forms**: an M-polyfold `O` with stable maps `ob`, a strong bundle
`p : K → O` and the relation `Rep k ξ`, "`k` represents `ξ`". -/
structure P1zbB (d : ℝ) where
  O : Type 1
  [topO : TopologicalSpace O]
  [t2O : T2Space O]
  [paraO : ParacompactSpace O]
  P : MPolyfold O
  ob : O → StableMap omS2 3 3 d
  K : Type 1
  [topK : TopologicalSpace K]
  [t2K : T2Space K]
  [paraK : ParacompactSpace K]
  p : K → O
  [addK : ∀ q, AddCommGroup (p ⁻¹' {q})]
  [modK : ∀ q, Module ℝ (p ⁻¹' {q})]
  B : StrongBundle P p
  Rep : ∀ k, Form E2 (ob (p k)).dom → Prop

attribute [instance] P1zbB.topO P1zbB.t2O P1zbB.paraO P1zbB.topK P1zbB.t2K P1zbB.paraK P1zbB.addK
  P1zbB.modK

variable {d : ℝ}

/-- **The conditions on a bundle chart with forms.** -/
structure P1zbB.Good (A : P1zbB d) : Prop where
  ex : ∀ k, ∃ ξ, A.Rep k ξ
  uniq : ∀ k k' (_ : A.p k = A.p k') (f : (A.ob (A.p k)).Iso (A.ob (A.p k'))) ξ,
    A.Rep k ξ → A.Rep k' (f.symm.φ.pullbackForm ξ) → k = k'
  rigid : ∀ x (f : (A.ob x).Iso (A.ob x)), f = StableMap.Iso.refl _
  inj : ∀ x y, Nonempty ((A.ob x).Iso (A.ob y)) → x = y

/-- **The local comparison of two bundle charts at a pair of points**: a local strong bundle
isomorphism `Θ` over an sc-diffeomorphism `τ` of an open neighbourhood of `q` onto an open set with
`τ(q) = q'`, `o(x) ≅ o'(τ x)`, continuous and linear on the fibres, which is the pull-back of
`(0,1)`-forms in both directions. -/
def P1zbLocAt (A B : P1zbB d) (q : A.O) (q' : B.O) : Prop :=
  ∃ (V : Set A.O) (V' : Set B.O) (τ : A.O → B.O) (Θ : A.K → B.K),
    q ∈ V ∧ τ q = q' ∧ MBLocIso A.B B.B τ Θ V V' ∧
    (∀ x ∈ V, Nonempty ((A.ob x).Iso (B.ob (τ x)))) ∧
    (∀ x ∈ V, ∃ t : A.p ⁻¹' {x} →L[ℝ] B.p ⁻¹' {τ x}, ∀ k, (t k : B.K) = Θ k) ∧
    ∀ k, A.p k ∈ V → ∀ f : (A.ob (A.p k)).Iso (B.ob (B.p (Θ k))),
      (∀ ξ, A.Rep k ξ → B.Rep (Θ k) (f.symm.φ.pullbackForm ξ)) ∧
        ∀ ξ, B.Rep (Θ k) ξ → A.Rep k (f.φ.pullbackForm ξ)

/-- **The comparison at every pair of points with isomorphic objects.** -/
def P1zbLoc (A B : P1zbB d) : Prop :=
  ∀ q q', Nonempty ((A.ob q).Iso (B.ob q')) → P1zbLocAt A B q q'

/-- **The base part.** -/
theorem P1zbLocAt.base {A B : P1zbB d} {q : A.O} {q' : B.O} (h : P1zbLocAt A B q q') :
    P1zfLocAt A.P A.ob B.P B.ob q q' := by
  obtain ⟨V, V', τ, Θ, hq, hqq, hl, hi, -, -⟩ := h
  obtain ⟨g, hg⟩ := hl.base
  exact ⟨V, τ, g, hl.isOpen, hq, hqq, hi, hg.image_eq ▸ hg⟩

/-- **Restriction** of the comparison data to a smaller open set. -/
theorem p1zb_restrict {A B : P1zbB d} {V : Set A.O} {V' : Set B.O} {τ : A.O → B.O}
    {Θ : A.K → B.K} (hl : MBLocIso A.B B.B τ Θ V V') {V₀ : Set A.O} (h₀ : IsOpen V₀) (hs : V₀ ⊆ V) :
    MBLocIso A.B B.B τ Θ V₀ (τ '' V₀) := hl.restrict h₀ hs

/-- **Symmetry.** -/
theorem P1zbLocAt.symm {A B : P1zbB d} {q : A.O} {q' : B.O} (h : P1zbLocAt A B q q') :
    P1zbLocAt B A q' q := by
  obtain ⟨V, V', τ, Θ, hq, rfl, hl, hi, ht, hr⟩ := h
  obtain ⟨g, hg⟩ := hl.base
  obtain ⟨Ψ, hΨ⟩ := hl.zero
  have hl' : MBLocIso B.B A.B g Ψ V' V := hl.symm_of hg.mapsTo_inv hg.right_inv hΨ.mapsTo_inv
    fun y hy => hΨ.right_inv y hy
  have hpg : ∀ k, B.p k ∈ V' → A.p (Ψ k) = g (B.p k) := fun k hk => hl.P_inv hg hΨ hk
  refine ⟨V', V, g, Ψ, hg.mapsTo hq, hg.left_inv q hq, hl', fun y hy => ?_, fun y hy => ?_,
    fun k hk f => ?_⟩
  · obtain ⟨f⟩ := hi (g y) (hg.mapsTo_inv hy)
    rw [hg.right_inv y hy] at f
    exact ⟨f.symm⟩
  · have hgy := hg.mapsTo_inv hy
    obtain ⟨t, ht⟩ := ht (g y) hgy
    have e : τ (g y) = y := hg.right_inv y hy
    have hS : ∀ k : B.p ⁻¹' {y}, A.p (Ψ k) = g y := fun k => by
      have hk : B.p k = y := k.2
      rw [hpg k (by rw [hk]; exact hy), hk]
    have hT : ∀ k : A.p ⁻¹' {g y}, B.p (Θ k) = y := fun k => by
      have h := (t k).2
      rw [ht k, mem_preimage, mem_singleton_iff, e] at h
      exact h
    revert t
    rw [e]
    intro t ht
    have hts : ∀ k : B.p ⁻¹' {y}, t ⟨Ψ k, hS k⟩ = k := fun k => Subtype.ext (by
      rw [ht]
      exact hΨ.right_inv k (by have hk : B.p k = y := k.2; rw [mem_preimage, hk]; exact hy))
    have hst : ∀ k : A.p ⁻¹' {g y}, Ψ (t k) = k := fun k => by
      rw [ht]
      exact hΨ.left_inv k (by have hk : A.p k = g y := k.2; rw [mem_preimage, hk]; exact hgy)
    have hc : Continuous fun k : B.p ⁻¹' {y} => (⟨Ψ k, hS k⟩ : A.p ⁻¹' {g y}) := by
      refine Continuous.subtype_mk ?_ _
      have h1 : ContinuousOn Ψ (B.p ⁻¹' V') := hΨ.symm.isScSmoothOn.continuousOn
      exact h1.comp_continuous continuous_subtype_val fun k => by
        have hk : B.p k = y := k.2
        rw [mem_preimage, hk]; exact hy
    have hinj : Injective t := fun a b hab => Subtype.ext (by
      rw [← hst a, ← hst b, hab])
    exact ⟨{ toFun := fun k => ⟨Ψ k, hS k⟩
             map_add' := fun a b => hinj (by rw [map_add, hts, hts, hts])
             map_smul' := fun c a => hinj (by rw [RingHom.id_apply, map_smul, hts, hts])
             cont := hc }, fun k => rfl⟩
  · have hk' : A.p (Ψ k) ∈ V := hΨ.mapsTo_inv hk
    have e : Θ (Ψ k) = k := hΨ.right_inv k hk
    have key := hr (Ψ k) hk'
    rw [e] at key
    exact ⟨fun ξ hξ => (key f.symm).2 ξ hξ, fun ξ hξ => (key f.symm).1 ξ hξ⟩

theorem P1zbLoc.symm {A B : P1zbB d} (h : P1zbLoc A B) : P1zbLoc B A := fun q q' ⟨f⟩ =>
  (h q' q ⟨f.symm⟩).symm

/-- **Composition.** -/
theorem P1zbLocAt.trans {A B C : P1zbB d} {q : A.O} {q' : B.O} {q'' : C.O}
    (h : P1zbLocAt A B q q') (h' : P1zbLocAt B C q' q'') : P1zbLocAt A C q q'' := by
  obtain ⟨V₁, V₁', τ₁, Θ₁, hq₁, rfl, hl₁, hi₁, ht₁, hr₁⟩ := h
  obtain ⟨V₂, V₂', τ₂, Θ₂, hq₂, rfl, hl₂, hi₂, ht₂, hr₂⟩ := h'
  obtain ⟨g₁, hg₁⟩ := hl₁.base
  set V := V₁ ∩ τ₁ ⁻¹' V₂ with hV
  have hVo : IsOpen V := hg₁.isScSmoothOn.continuousOn.isOpen_inter_preimage hl₁.isOpen hl₂.isOpen
  have hs₁ := hl₁.restrict hVo inter_subset_left
  have hsub : τ₁ '' V ⊆ V₂ := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hs₂ := hl₂.restrict hs₁.isOpen' hsub
  refine ⟨V, _, τ₂ ∘ τ₁, Θ₂ ∘ Θ₁, ⟨hq₁, hq₂⟩, rfl, hs₂.comp hs₁, fun x hx => ?_, fun x hx => ?_,
    fun k hk f => ?_⟩
  · obtain ⟨f₁⟩ := hi₁ x hx.1
    obtain ⟨f₂⟩ := hi₂ _ hx.2
    exact ⟨f₁.trans f₂⟩
  · obtain ⟨t₁, ht₁⟩ := ht₁ x hx.1
    obtain ⟨t₂, ht₂⟩ := ht₂ _ hx.2
    exact ⟨t₂.comp t₁, fun k => by
      change (t₂ (t₁ k) : C.K) = Θ₂ (Θ₁ k)
      rw [ht₂, ht₁]⟩
  · have hc : B.p (Θ₁ k) = τ₁ (A.p k) := hl₁.covers k hk.1
    have hk₂ : B.p (Θ₁ k) ∈ V₂ := by rw [hc]; exact hk.2
    obtain ⟨g⟩ : Nonempty ((A.ob (A.p k)).Iso (B.ob (B.p (Θ₁ k)))) := by
      rw [hc]; exact hi₁ _ hk.1
    have h1 := hr₁ k hk.1 g
    have h2 := hr₂ (Θ₁ k) hk₂ (g.symm.trans f)
    refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_⟩
    · rw [p1zb_pull_via g f ξ]
      exact h2.1 _ (h1.1 ξ hξ)
    · have h3 := h1.2 _ (h2.2 ξ hξ)
      have e : g.φ.pullbackForm ((g.symm.trans f).φ.pullbackForm ξ) = f.φ.pullbackForm ξ := by
        rw [← NodalSurface.Iso.pullbackForm_trans]
        refine p1zb_pull_congr _ _ (fun y => ?_) ξ
        change f.φ.φ (g.φ.φ.symm (g.φ.φ y)) = f.φ.φ y
        rw [g.φ.φ.symm_apply_apply]
      rwa [e] at h3

/-- **Composition through one chart.** -/
theorem P1zbLocAt.of_mid {A B C : P1zbB d} {q : A.O} {q' : B.O} {m : C.O}
    (h : P1zbLocAt A C q m) (h' : P1zbLocAt B C q' m) : P1zbLocAt A B q q' := h.trans h'.symm

/-- **The comparison of a chart with itself at a point.** -/
theorem p1zbLocAt_self {A : P1zbB d} (hA : A.Good) (q : A.O) : P1zbLocAt A A q q := by
  refine ⟨univ, univ, _root_.id, _root_.id, mem_univ _, rfl, MBLocIso.id A.B,
    fun x _ => ⟨StableMap.Iso.refl _⟩, fun x _ => ⟨ContinuousLinearMap.id ℝ _, fun k => rfl⟩,
    fun k _ f => ?_⟩
  obtain rfl := hA.rigid _ f
  have e : ∀ ξ : Form E2 (A.ob (A.p k)).dom, (StableMap.Iso.refl (A.ob (A.p k))).symm.φ.pullbackForm ξ =
      ξ :=
    fun ξ => NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
  have e' : ∀ ξ : Form E2 (A.ob (A.p k)).dom, (StableMap.Iso.refl (A.ob (A.p k))).φ.pullbackForm ξ = ξ :=
    fun ξ => NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
  refine ⟨fun ξ h => ?_, fun ξ h => ?_⟩
  · exact (e ξ).symm ▸ h
  · exact (e' ξ).symm ▸ h

/-- **A chart is comparable to itself.** -/
theorem p1zbLoc_self {A : P1zbB d} (hA : A.Good) : P1zbLoc A A := fun q q' h => by
  obtain rfl := hA.inj q q' h
  exact p1zbLocAt_self hA q

/-- **Vectors which represent `∂̄_J` correspond.** -/
theorem p1zb_sec {A B : P1zbB d} (hB : B.Good) {V : Set A.O} {V' : Set B.O} {τ : A.O → B.O}
    {Θ : A.K → B.K} (hl : MBLocIso A.B B.B τ Θ V V')
    (hi : ∀ x ∈ V, Nonempty ((A.ob x).Iso (B.ob (τ x))))
    (hr : ∀ k, A.p k ∈ V → ∀ f : (A.ob (A.p k)).Iso (B.ob (B.p (Θ k))),
      (∀ ξ, A.Rep k ξ → B.Rep (Θ k) (f.symm.φ.pullbackForm ξ)) ∧
        ∀ ξ, B.Rep (Θ k) ξ → A.Rep k (f.φ.pullbackForm ξ)) {k : A.K} (hk : A.p k ∈ V)
    (hs : A.Rep k ((A.ob (A.p k)).dbar jStd)) {k' : B.K} (hk' : B.p k' = τ (A.p k))
    (hs' : B.Rep k' ((B.ob (B.p k')).dbar jStd)) : Θ k = k' := by
  have hc : B.p (Θ k) = τ (A.p k) := hl.covers k hk
  obtain ⟨f⟩ : Nonempty ((A.ob (A.p k)).Iso (B.ob (B.p (Θ k)))) := by rw [hc]; exact hi _ hk
  have h1 := (hr k hk f).1 _ hs
  rw [f.symm.pullbackForm_dbar jStd] at h1
  obtain ⟨g⟩ : Nonempty ((B.ob (B.p (Θ k))).Iso (B.ob (B.p k'))) := by
    rw [hc, hk']; exact ⟨StableMap.Iso.refl _⟩
  refine hB.uniq _ _ (hc.trans hk'.symm) g _ h1 ?_
  rw [g.symm.pullbackForm_dbar jStd]
  exact hs'

end GWMemoir
