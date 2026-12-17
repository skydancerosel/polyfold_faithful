import GWMemoir.P1TripObjNT
import GWMemoir.P1TripDomIso
import GWMemoir.P1NP312Inj
import GWMemoir.P1NSigGen

/-!
# Proposition 3.12 for the charts at the triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69),
Definition 3.1 (stabilizations, p. 63) and Definition 3.9 (p. 70), for the charts of
`M̄₀,₃(ℙ¹, 1)` at the stratum `D₁₂₃` and the object map `p1TripObj` of `GWMemoir.P1TripObj`.

With the stabilization points `σ₁, σ₂` marked, an isomorphism of two objects is an isomorphism
of their domains, so by `GWMemoir.P1TripDomIso` it forces equal gluing parameters and equal
coordinates `κ`, and it is the identity; the maps then agree, and they determine the point of
`O` (`GWMemoir.P1NP312Inj`).  With `σ₁, σ₂` forgotten, the values `c₀, c₁` of the maps at
`σ₁, σ₂` determine these points (`GWMemoir.P1NSigGen`), so an isomorphism of the forgetful
objects is an isomorphism of the five-pointed objects.

## What is formalized

* **`p1trip_aut`**: every automorphism of `p1TripObj h hR x` is the identity;
* `p1tp_pt_eq`: the gluing parameter and the map determine the point of `O`, for the standard
  neck charts with `s₀ⱼ = 1`;
* **`p1trip_inj`**: `p1TripObj h hR x ≅ p1TripObj h' hR x'` (same `λ`, `κ, κ' ∈ Λ_λ`) forces
  `κ = κ'` and `x = x'`; `p1trip_iso_eq`: at most one isomorphism;
* `p1tpLift`: an isomorphism of forgetful objects fixing `σ₁, σ₂` is an isomorphism of the
  five-pointed objects; `P1tpFix`; **`p1tp_fix`**: every isomorphism of forgetful objects fixes
  `σ₁, σ₂`, for a radius with `P1NSGSig p1nsgD r` and sections vanishing at `inl e₀`;
* **`p1trip_autF`**, **`p1trip_injF`**, `p1trip_iso_eqF`: the same for the objects
  `p1TripObjF` of `M̄₀,₃(ℙ¹)`;
* `p1trip_exists_rad`: a radius with `P1TripObjRad` and `P1NSGSig p1nsgD`;
  **`p1trip_witness`**: at `λ = 1`, `κ = -1`, for the atlas of `p1to_witness`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

variable {l κ κ' : ℂ}

/-! ## 1. The five-pointed objects -/

section Obj

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {c : p1Conf3} {r : ℝ} (hR : P1NFRad hA δ h0 hmono hD c r)

/-- **Every automorphism of an object at `D₁₂₃` is the identity** (Proposition 3.12: the
isotropy of the chart is trivial): it is an automorphism of the domain `p1TripDom0 λ κ` or
`p1TripDomSa a λ κ`. -/
theorem p1trip_aut (h : P1TripLam l κ) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (g : (p1TripObj h hR x).Iso (p1TripObj h hR x)) : g = StableMap.Iso.refl _ := by
  by_cases ha0 : x.1.1 = 0
  · revert g
    rw [p1TripObj_of_zero h hR x ha0]
    intro g
    exact StableMap.Iso.ext fun z => (p1TripDom0_iso_eq (h := h) (h' := h) g.φ).2 z
  · revert g
    rw [p1TripObj_of_ne h hR x ha0]
    intro g
    exact StableMap.Iso.ext fun z => (p1TripDomSa_iso_eq (ha0 := ha0) (ha := p1to_half x)
      (ha0' := ha0) (ha' := p1to_half x) (h := h) (h' := h) g.φ).2.2 z

include hR in
/-- **The gluing parameter and the map determine the point of `O`**, for the standard neck
charts with `s₀ⱼ = 1`: `M_c ∘ exp_{u₀}(η)` over `a = 0`, `M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` over
`a ≠ 0`. -/
theorem p1tp_pt_eq (h1 : ∀ j, A.s0 j = 1) (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (ha : x.1.1 = x'.1.1)
    (hz : x.1.1 = 0 → p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) =
      p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x'.1.2))
    (hne : x.1.1 ≠ 0 → p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) =
      p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x'.1.2)) : x = x' := by
  refine p1np_pt_eq x x' ha ?_
  by_cases ha0 : x.1.1 = 0
  · exact p1np_map0_inj c (hz ha0)
  · have hmem := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2
    have hmem' := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x'.2
    have hhalf := saA1_half hG hmem.1
    obtain ⟨ζ, hN⟩ := (hR.glu x.1.2 (p1to_lt x)).neck
    obtain ⟨ζ', hN'⟩ := (hR.glu x'.1.2 (p1to_lt x')).neck
    have hK := p1np_saK (hσ := hσ) (hβ := hβ) ha0 hmem.1 x.1.2 hmem.2.1
    have hK' : SaK A δ h0 hmono hβ x.1.1 x'.1.2.1 := by
      rw [ha]
      exact p1np_saK (hσ := hσ) (hβ := hβ) (ha ▸ ha0) hmem'.1 x'.1.2 hmem'.2.1
    obtain ⟨hc, hm, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x.1.2
    obtain ⟨hc', hm', hr', -⟩ := p1NEta_spec hA δ h0 hmono hD x'.1.2
    exact p1np_eta_eq_sa hA δ h0 hmono hβ h1 ha0 hhalf hK hK' hc hc' hm hm' hr hr' hN hN'
      (p1np_gl_of_mapSa c ha0 hhalf (hne ha0))

/-- **Proposition 3.12 at `D₁₂₃`, injectivity**: an isomorphism
`p1TripObj h hR x ≅ p1TripObj h' hR x'` of objects with the same `λ` and `κ, κ' ∈ Λ_λ` forces
`κ = κ'` and `x = x'`, for the standard neck charts with `s₀ⱼ = 1`. -/
theorem p1trip_inj (h1 : ∀ j, A.s0 j = 1) (h : P1TripLam l κ) (h' : P1TripLam l κ')
    (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (f : (p1TripObj h hR x).Iso (p1TripObj h' hR x')) : κ = κ' ∧ x = x' := by
  by_cases ha0 : x.1.1 = 0 <;> by_cases ha0' : x'.1.1 = 0
  · revert f
    rw [p1TripObj_of_zero h hR x ha0, p1TripObj_of_zero h' hR x' ha0']
    intro f
    obtain ⟨hk, hid⟩ := p1TripDom0_iso_eq (h := h) (h' := h') f.φ
    refine ⟨hk, p1tp_pt_eq hR h1 x x' (ha0.trans ha0'.symm) (fun _ => funext fun z => ?_)
      (fun hne => absurd ha0 hne)⟩
    have e : p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x'.1.2) (f.φ.φ z) =
        p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) z := f.comm z
    exact e.symm.trans (congrArg (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x'.1.2)) (hid z))
  · revert f
    rw [p1TripObj_of_zero h hR x ha0, p1TripObj_of_ne h' hR x' ha0']
    intro f
    exact (p1TripDom0_not_iso_Sa (ha0 := ha0') (ha := p1to_half x') (h := h) (h' := h')
      f.φ).elim
  · revert f
    rw [p1TripObj_of_ne h hR x ha0, p1TripObj_of_zero h' hR x' ha0']
    intro f
    exact (p1TripDom0_not_iso_Sa (ha0 := ha0) (ha := p1to_half x) (h := h') (h' := h)
      f.symm.φ).elim
  · revert f
    rw [p1TripObj_of_ne h hR x ha0, p1TripObj_of_ne h' hR x' ha0']
    intro f
    obtain ⟨haa, hk, hid⟩ := p1TripDomSa_iso_eq (ha0 := ha0) (ha := p1to_half x)
      (ha0' := ha0') (ha' := p1to_half x') (h := h) (h' := h') f.φ
    refine ⟨hk, p1tp_pt_eq hR h1 x x' haa (fun h0' => (ha0 h0').elim)
      (fun _ => funext fun z => ?_)⟩
    have e : p1NMapSa p1NLoc c β x'.1.1 (p1NEta hA δ h0 hmono hD x'.1.2) (f.φ.φ z) =
        p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) z := f.comm z
    have e2 : p1NMapSa p1NLoc c β x'.1.1 (p1NEta hA δ h0 hmono hD x'.1.2) z =
        p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) z :=
      (congrArg (p1NMapSa p1NLoc c β x'.1.1 (p1NEta hA δ h0 hmono hD x'.1.2)) (hid z)).symm.trans e
    rw [← haa] at e2
    exact e2.symm

/-- **There is at most one isomorphism between two objects at `D₁₂₃`.** -/
theorem p1trip_iso_eq (h1 : ∀ j, A.s0 j = 1) (h : P1TripLam l κ) (h' : P1TripLam l κ')
    (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (f g : (p1TripObj h hR x).Iso (p1TripObj h' hR x')) : f = g := by
  obtain ⟨rfl, rfl⟩ := p1trip_inj hR h1 h h' x x' f
  rw [p1trip_aut hR h x f, p1trip_aut hR h x g]

end Obj

/-! ## 2. Isomorphisms of the forgetful objects -/

section Lift

variable {d : ℝ}

/-- **An isomorphism of the forgetful objects which fixes `σ₁, σ₂` is an isomorphism of the
five-pointed objects.** -/
def p1tpLift {α α' : StableMap omS2 5 3 d}
    {hα : ∀ y, (α.dom.forgetMarked p1TripLab).IsUnstableComponent y →
      0 < α.dom.area omS2 α.u y}
    {hα' : ∀ y, (α'.dom.forgetMarked p1TripLab).IsUnstableComponent y →
      0 < α'.dom.area omS2 α'.u y}
    (f : (α.forgetMarked p1TripLab hα).Iso (α'.forgetMarked p1TripLab hα'))
    (e0 : f.φ.φ (α.dom.marked 0) = α'.dom.marked 0)
    (e1 : f.φ.φ (α.dom.marked 1) = α'.dom.marked 1) : α.Iso α' where
  φ :=
    { φ := f.φ.φ
      holo := f.φ.holo
      marked := fun i => by
        fin_cases i
        · exact e0
        · exact e1
        · exact f.φ.marked 0
        · exact f.φ.marked 1
        · exact f.φ.marked 2
      nodes := f.φ.nodes }
  comm := f.comm

lemma p1tpLift_apply {α α' : StableMap omS2 5 3 d}
    {hα : ∀ y, (α.dom.forgetMarked p1TripLab).IsUnstableComponent y →
      0 < α.dom.area omS2 α.u y}
    {hα' : ∀ y, (α'.dom.forgetMarked p1TripLab).IsUnstableComponent y →
      0 < α'.dom.area omS2 α'.u y}
    (f : (α.forgetMarked p1TripLab hα).Iso (α'.forgetMarked p1TripLab hα'))
    (e0 : f.φ.φ (α.dom.marked 0) = α'.dom.marked 0)
    (e1 : f.φ.φ (α.dom.marked 1) = α'.dom.marked 1) (z : α.dom.S) :
    (p1tpLift f e0 e1).φ.φ z = f.φ.φ z := rfl

/-- **Every isomorphism of the forgetful objects fixes `σ₁, σ₂`.** -/
def P1tpFix (α α' : StableMap omS2 5 3 d) : Prop :=
  ∀ hα hα' (f : (α.forgetMarked p1TripLab hα).Iso (α'.forgetMarked p1TripLab hα')),
    f.φ.φ (α.dom.marked 0) = α'.dom.marked 0 ∧ f.φ.φ (α.dom.marked 1) = α'.dom.marked 1

/-- **Over `a = a' = 0`**: an isomorphism of the forgetful nodal domains fixes `-e₂` on the
ghost, so it maps the main sphere to the main sphere; if `u'` takes the values `q₀ = u(e₀)`,
`q₁ = u(e₁)` on the main sphere only at `e₀`, `e₁`, it fixes `σ₁ = e₀`, `σ₂ = e₁`. -/
theorem p1tp_fix0 (h : P1TripLam l κ) (h' : P1TripLam l κ') {u u' : twoSpheres.S → S2}
    {hr : P1NReg0 d u} {har : P1NArea0 u} {hr' : P1NReg0 d u'} {har' : P1NArea0 u'}
    {q₀ q₁ : S2} (hu0 : u (Sum.inl (pt 0)) = q₀) (hu1 : u (Sum.inl (pt 1)) = q₁)
    (hu0' : ∀ z, u' (Sum.inl z) = q₀ → z = pt 0) (hu1' : ∀ z, u' (Sum.inl z) = q₁ → z = pt 1) :
    P1tpFix (p1toObj0 h d u hr har) (p1toObj0 h' d u' hr' har') := by
  intro hα hα' f
  have hneg : f.φ.φ (Sum.inr (-pt 2)) = Sum.inr (-pt 2) := f.φ.marked 1
  have hneg' : f.φ.symm.φ (Sum.inr (-pt 2)) = Sum.inr (-pt 2) := by
    have e : f.φ.symm.φ (f.φ.φ (Sum.inr (-pt 2))) = Sum.inr (-pt 2) :=
      NodalSurface.Iso.symm_apply_apply f.φ _
    rwa [hneg] at e
  have hinl : ∀ p : S2, ∃ q : S2, f.φ.φ (Sum.inl p) = Sum.inl q := by
    intro p
    rcases hfp : (f.φ.φ (Sum.inl p) : S22) with q | q
    · exact ⟨q, rfl⟩
    · exfalso
      obtain ⟨y, hy⟩ := p1td_mapsTo_inr (g := f.φ.symm.φ) f.φ.symm.φ.continuous hneg' q
      have e : f.φ.symm.φ (f.φ.φ (Sum.inl p)) = Sum.inl p :=
        NodalSurface.Iso.symm_apply_apply f.φ _
      rw [hfp] at e
      rw [hy] at e
      exact Sum.inr_ne_inl e
  have key : ∀ {p q : S2}, u (Sum.inl p) = q → (∀ z, u' (Sum.inl z) = q → z = p) →
      f.φ.φ (Sum.inl p) = Sum.inl p := by
    intro p q hu hu'
    obtain ⟨y, hy⟩ := hinl p
    have e : u' (f.φ.φ (Sum.inl p)) = u (Sum.inl p) := f.comm _
    rw [hy] at e
    rw [hy, hu' y (e.trans hu)]
  exact ⟨key hu0 hu0', key hu1 hu1'⟩

/-- **Over `a, a' ≠ 0`**: if `u'` takes the values `q₀ = u(e₀)`, `q₁ = u(-e₂)` only at `e₀`,
`-e₂` (the images `Ψ_a(σ₁)`, `Ψ_a(σ₂)`), an isomorphism of the forgetful glued domains fixes
`σ₁, σ₂`. -/
theorem p1tp_fixSa (h : P1TripLam l κ) (h' : P1TripLam l κ') {a a' : ℂ} {ha0 : a ≠ 0}
    {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2} {u u' : S2 → S2}
    {hr : P1NRegSa a ha0 ha u} {har : P1NAreaSa a ha0 ha u} {hr' : P1NRegSa a' ha0' ha' u'}
    {har' : P1NAreaSa a' ha0' ha' u'} {q₀ q₁ : S2} (hu0 : u (pt 0) = q₀) (hu1 : u (-pt 2) = q₁)
    (hu0' : ∀ y, u' y = q₀ → y = pt 0) (hu1' : ∀ y, u' y = q₁ → y = -pt 2) :
    P1tpFix (p1toObjSa h ha0 ha d u hr har) (p1toObjSa h' ha0' ha' d u' hr' har') := by
  intro hα hα' f
  have m0 : @Eq S2 ((p1TripDomSa a l κ ha0 ha h).marked 0) (pt 0) :=
    p1TripDomSa_marked_zero ha0 ha h
  have m1 : @Eq S2 ((p1TripDomSa a l κ ha0 ha h).marked 1) (-pt 2) :=
    p1TripDomSa_marked_one ha0 ha h
  have m0' : @Eq S2 ((p1TripDomSa a' l κ' ha0' ha' h').marked 0) (pt 0) :=
    p1TripDomSa_marked_zero ha0' ha' h'
  have m1' : @Eq S2 ((p1TripDomSa a' l κ' ha0' ha' h').marked 1) (-pt 2) :=
    p1TripDomSa_marked_one ha0' ha' h'
  have key : ∀ {p q : S2} {i : Fin 5}, @Eq S2 ((p1TripDomSa a l κ ha0 ha h).marked i) p →
      @Eq S2 ((p1TripDomSa a' l κ' ha0' ha' h').marked i) p → u p = q →
      (∀ y, u' y = q → y = p) →
      @Eq S2 (f.φ.φ ((p1TripDomSa a l κ ha0 ha h).marked i))
        ((p1TripDomSa a' l κ' ha0' ha' h').marked i) := by
    intro p q i hm hm' hu hu'
    have e : u' (f.φ.φ p) = u p := f.comm p
    rw [hm, hm']
    exact hu' _ (e.trans hu)
  exact ⟨key m0 m0' hu0 hu0', key m1 m1' hu1 hu1'⟩

/-- **A nodal domain and a glued domain are not isomorphic**, also with `σ₁, σ₂` forgotten. -/
theorem p1tp_fix0Sa (h : P1TripLam l κ) (h' : P1TripLam l κ') {u : twoSpheres.S → S2}
    {hr : P1NReg0 d u} {har : P1NArea0 u} {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    {u' : S2 → S2} {hr' : P1NRegSa a ha0 ha u'} {har' : P1NAreaSa a ha0 ha u'} :
    P1tpFix (p1toObj0 h d u hr har) (p1toObjSa h' ha0 ha d u' hr' har') ∧
      P1tpFix (p1toObjSa h' ha0 ha d u' hr' har') (p1toObj0 h d u hr har) := by
  have h2 : s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ (p1TripDom0 l κ h).nodes := rfl
  refine ⟨fun hα hα' f => ?_, fun hα hα' f => ?_⟩
  · have e : Sym2.map f.φ.φ '' (p1TripDom0 l κ h).nodes = ∅ := f.φ.nodes
    exact (Set.notMem_empty _ (e ▸ Set.mem_image_of_mem _ h2)).elim
  · have e : Sym2.map f.φ.symm.φ '' (p1TripDom0 l κ h).nodes = ∅ := f.φ.symm.nodes
    exact (Set.notMem_empty _ (e ▸ Set.mem_image_of_mem _ h2)).elim

end Lift

/-! ## 3. The forgetful objects -/

section Forget

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {c : p1Conf3} {r : ℝ} (hR : P1NFRad hA δ h0 hmono hD c r)
  (hS : P1NSGSig hA δ h0 hmono hD p1nsgD r)

include hS in
/-- **Detection of `σ₁ = e₀`, `σ₂ = e₁` at a point of `O`** whose section vanishes at
`inl e₀`, for a radius with `P1NSGSig p1nsgD r`. -/
lemma p1tp_det (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (hE : p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl (pt 0)) = 0) :
    P1NSGDet p1NLoc (p1NEta hA δ h0 hmono hD x.1.2) p1nsgD :=
  hS x.1.2 (p1to_lt x) fun i => by
    fin_cases i
    · exact hE
    · exact (p1NEta_spec hA δ h0 hmono hD x.1.2).2.2.2

include hS in
/-- **Every isomorphism of the forgetful objects at `D₁₂₃` fixes `σ₁, σ₂`**, for a radius with
`P1NSGSig p1nsgD r` and points whose sections vanish at `inl e₀`: the maps take the values
`c₀, c₁` at `σ₁, σ₂` and only there, on the main sphere over `a = 0`. -/
theorem p1tp_fix (h : P1TripLam l κ) (h' : P1TripLam l κ')
    (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (hE : p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl (pt 0)) = 0)
    (hE' : p1NEta hA δ h0 hmono hD x'.1.2 (Sum.inl (pt 0)) = 0) :
    P1tpFix (p1TripObj h hR x) (p1TripObj h' hR x') := by
  have hd := p1tp_det hS x hE
  have hd' := p1tp_det hS x' hE'
  by_cases ha0 : x.1.1 = 0 <;> by_cases ha0' : x'.1.1 = 0
  · rw [p1TripObj_of_zero h hR x ha0, p1TripObj_of_zero h' hR x' ha0']
    exact p1tp_fix0 h h' (q₀ := p1Mob c (pt 0)) (q₁ := p1Mob c (pt 1))
      ((p1nsg_map0_det hd c 0 (pt 0)).2 rfl) ((p1nsg_map0_det hd c 1 (pt 1)).2 rfl)
      (fun z => (p1nsg_map0_det hd' c 0 z).1) (fun z => (p1nsg_map0_det hd' c 1 z).1)
  · rw [p1TripObj_of_zero h hR x ha0, p1TripObj_of_ne h' hR x' ha0']
    exact (p1tp_fix0Sa h h').1
  · rw [p1TripObj_of_ne h hR x ha0, p1TripObj_of_zero h' hR x' ha0']
    exact (p1tp_fix0Sa h' h).2
  · rw [p1TripObj_of_ne h hR x ha0, p1TripObj_of_ne h' hR x' ha0']
    obtain ⟨ζ, hN⟩ := (hR.glu x.1.2 (p1to_lt x)).neck
    obtain ⟨ζ', hN'⟩ := (hR.glu x'.1.2 (p1to_lt x')).neck
    have H := p1nsg_mapSa_det_D123 hβ hN ha0 (p1to_half x) hd c
    have H' := p1nsg_mapSa_det_D123 hβ hN' ha0' (p1to_half x') hd' c
    exact p1tp_fixSa h h' ((H _).1.2 rfl) ((H _).2.2 rfl) (fun y => (H' y).1.1)
      (fun y => (H' y).2.1)

/-- **An isomorphism of the forgetful objects is an isomorphism of the five-pointed objects**,
under the hypotheses of `p1tp_fix`. -/
def p1tripLiftF (h : P1TripLam l κ) (h' : P1TripLam l κ')
    (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (hE : p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl (pt 0)) = 0)
    (hE' : p1NEta hA δ h0 hmono hD x'.1.2 (Sum.inl (pt 0)) = 0)
    (f : (p1TripObjF h hR x).Iso (p1TripObjF h' hR x')) :
    (p1TripObj h hR x).Iso (p1TripObj h' hR x') :=
  p1tpLift f (p1tp_fix hR hS h h' x x' hE hE' _ _ f).1 (p1tp_fix hR hS h h' x x' hE hE' _ _ f).2

lemma p1tripLiftF_apply (h : P1TripLam l κ) (h' : P1TripLam l κ')
    (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (hE : p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl (pt 0)) = 0)
    (hE' : p1NEta hA δ h0 hmono hD x'.1.2 (Sum.inl (pt 0)) = 0)
    (f : (p1TripObjF h hR x).Iso (p1TripObjF h' hR x')) (z : (p1TripObj h hR x).dom.S) :
    (p1tripLiftF hR hS h h' x x' hE hE' f).φ.φ z = f.φ.φ z := rfl

include hS in
/-- **Every automorphism of a forgetful object at `D₁₂₃` is the identity** (Proposition 3.12
for the objects of `M̄₀,₃(ℙ¹)`), for a radius with `P1NSGSig p1nsgD r` and a point whose
section vanishes at `inl e₀`. -/
theorem p1trip_autF (h : P1TripLam l κ) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (hE : p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl (pt 0)) = 0)
    (g : (p1TripObjF h hR x).Iso (p1TripObjF h hR x)) : g = StableMap.Iso.refl _ := by
  have e := p1trip_aut hR h x (p1tripLiftF hR hS h h x x hE hE g)
  exact StableMap.Iso.ext fun z => congrArg (fun k => k.φ.φ z) e

include hS in
/-- **Proposition 3.12 at `D₁₂₃` for the forgetful objects, injectivity**:
`p1TripObjF h hR x ≅ p1TripObjF h' hR x'` forces `κ = κ'` and `x = x'`, for the standard neck
charts with `s₀ⱼ = 1`, a radius with `P1NSGSig p1nsgD r`, and points whose sections vanish at
`inl e₀`. -/
theorem p1trip_injF (h1 : ∀ j, A.s0 j = 1) (h : P1TripLam l κ) (h' : P1TripLam l κ')
    (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (hE : p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl (pt 0)) = 0)
    (hE' : p1NEta hA δ h0 hmono hD x'.1.2 (Sum.inl (pt 0)) = 0)
    (f : (p1TripObjF h hR x).Iso (p1TripObjF h' hR x')) : κ = κ' ∧ x = x' :=
  p1trip_inj hR h1 h h' x x' (p1tripLiftF hR hS h h' x x' hE hE' f)

include hS in
/-- **There is at most one isomorphism between two forgetful objects at `D₁₂₃`.** -/
theorem p1trip_iso_eqF (h1 : ∀ j, A.s0 j = 1) (h : P1TripLam l κ) (h' : P1TripLam l κ')
    (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (hE : p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl (pt 0)) = 0)
    (hE' : p1NEta hA δ h0 hmono hD x'.1.2 (Sum.inl (pt 0)) = 0)
    (f g : (p1TripObjF h hR x).Iso (p1TripObjF h' hR x')) : f = g := by
  obtain ⟨rfl, rfl⟩ := p1trip_injF hR hS h1 h h' x x' hE hE' f
  rw [p1trip_autF hR hS h x hE f, p1trip_autF hR hS h x hE g]

end Forget

/-! ## 4. The radius and the witnesses -/

section Rad

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

variable {hA δ h0 hmono hD} in
lemma p1tp_sig_mono {r r' : ℝ} (h : P1NSGSig hA δ h0 hmono hD p1nsgD r) (hle : r' ≤ r) :
    P1NSGSig hA δ h0 hmono hD p1nsgD r' := fun x hx => h x (hx.trans_le hle)

/-- **A radius for Proposition 3.12 at `D₁₂₃`**: `P1TripObjRad` and `P1NSGSig p1nsgD`, for an
atlas whose necks start at `s₀ ≥ 1` and `0 < δ₀ < 2π`; one radius serves every `(λ, κ)`. -/
theorem p1trip_exists_rad (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    (c : p1Conf3) :
    ∃ r, P1TripObjRad hA δ h0 hmono hD c r ∧ P1NSGSig hA δ h0 hmono hD p1nsgD r := by
  obtain ⟨r₁, h1⟩ := p1to_exists_rad hA δ h0 hmono hD hs0 hδ0 hδ c
  obtain ⟨r₂, hr₂, h2⟩ := p1nsg_exists_sigRad hA δ h0 hmono hD
    (fun j => zero_le_one.trans (hs0 j))
  exact ⟨min r₁ r₂, h1.mono (lt_min h1.pos hr₂) (min_le_left _ _),
    p1tp_sig_mono (h2 p1nsgD p1nsgD_pt) (min_le_right _ _)⟩

end Rad

/-- **Witness at `λ = 1`, `κ = -1`**: for an atlas of `twoSpheres` with the standard neck charts
starting at `s₀ = 1`, the weights `nodeWeights` and the density `p1n_dense`, every centre has a
radius with `P1TripObjRad` and `P1NSGSig p1nsgD`; the object of `(0, 0)` is
`p1TripCentre_negOne c`, every automorphism of an object is the identity, and an isomorphism
of the object of `x` to the object of `(κ', x')` forces `κ' = -1`, `x' = x`. -/
theorem p1trip_witness :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A) (hσ : P1NSigDisc A), (∀ j, A.s0 j = 1) ∧
      ∀ (c : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ r,
        ∃ hR : P1TripObjRad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) c r,
        P1NSGSig hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) p1nsgD r ∧
        p1TripObj (hG := hG) (hσ := hσ) (hδ0 := nodeWeights_spec.1) (hβ := hβ)
            p1tco_lam_one_neg_one hR.rad
            (p1NO0 hA _ _ _ _ hG hσ nodeWeights_spec.1 hβ hR.pos) =
          p1TripCentre_negOne c (nodeWeights_spec.2.2 0) ∧
        (∀ (x : p1NO hA _ _ _ _ hG hσ nodeWeights_spec.1 hβ r)
          (g : (p1TripObj p1tco_lam_one_neg_one hR.rad x).Iso
            (p1TripObj p1tco_lam_one_neg_one hR.rad x)), g = StableMap.Iso.refl _) ∧
        ∀ {κ' : ℂ} (h' : P1TripLam 1 κ') (x x' : p1NO hA _ _ _ _ hG hσ nodeWeights_spec.1 hβ r),
          Nonempty ((p1TripObj p1tco_lam_one_neg_one hR.rad x).Iso (p1TripObj h' hR.rad x')) →
          -1 = κ' ∧ x = x' := by
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  refine ⟨A, hA, hG, hσ, h1, fun c β hβ => ?_⟩
  obtain ⟨r, hR, hS⟩ := p1trip_exists_rad hA nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1)
    (fun j => (h1 j).ge) nodeWeights_spec.1 (nodeWeights_spec.2.2 0) c
  exact ⟨r, hR, hS, p1TripObj_centre p1tco_lam_one_neg_one hR.rad _,
    fun x g => p1trip_aut hR.rad _ x g,
    fun h' x x' ⟨f⟩ => p1trip_inj hR.rad h1 _ h' x x' f⟩

end GWMemoir
