import GWMemoir.NodeSaSphere

/-!
# Proposition 3.12 at the nodal constant map, for all gluing parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (9), (10),
Definition 3.9, Definition 3.11 and Proposition 3.12 (pp. 65–70), at the constant map `u ≡ q`
from two spheres joined at a node (`twoSpheres`), with the exponential gluing profile, the small
disk structure `nodeU_stdDisks` and a cut-off `β`.

The good uniformizing family of stable maps is
`α_{(a,η)} = (S_a, j(a), M_a, D_a, ⊕_a exp_u(η))`, `(a, η) ∈ K` (Definition 3.9).  Over `a = 0`
it is `(twoSpheres, exp_u(η))`; for `0 < |a| < 1/2` the domain is the Riemann sphere `S_a`
of `GWMemoir.NodeSaSphere` (`nodeSa_surf`), and the map is the glued map `nodeU_glued` read
through the identification `Ψ_a : S_a → S²` (`nodeSa_Psi`).  A stable map `α` of the library
(`StableMap`, with the isomorphisms `StableMap.Iso` of `GWMemoir.Skeleton`: a biholomorphism of
the noded Riemann surfaces, preserving the ordered marked points and the nodal pairs, commuting
with the maps) **represents** `α_{(a,η)}` if its domain is `S_a` and its map composed with `Ψ_a`
is `⊕_a exp_u(η)` (`nodeSa_IsUnif`, `nodeSa_IsUnif0`, `nodeSa_IsFam`).

At this map the stabilization is empty (`memoir_stabilization_node`), so Definition 3.6 (9)
asks nothing, and Definition 3.6 (10) is `memoir_definition_2_12_three_node`.

## Results

* **`memoir_proposition_3_12_node_sa`** (`a, a' ≠ 0`): if `α` represents `α_{(a,η)}`, `α'`
  represents `α_{(a',η')}`, `(a, η), (a', η') ∈ K`, and `α ≅ α'`, then `a' = a`, `η' = η` and
  `α' = α`.  The isomorphism of the domains is the identity of `S_a` (`nodeSa_iso_eq`); then
  `⊕_a exp_u(η) = ⊕_a exp_u(η')` and `memoir_uniformizer_injective_node` gives `η = η'`.
* `nodeSa_not_iso_zero`: `α_{(a,η)}` (`a ≠ 0`) and `α_{(0,η')}` are not isomorphic.
* **`memoir_proposition_3_12_node`**: **Proposition 3.12 at the nodal constant map**, for all
  `(a, η), (a', η') ∈ K`: `G = {1}`; if `α_{(a,η)} ≅ α_{(a',η')}`, then `(a', η') = (a, η)`, the
  two stable maps are equal, and every isomorphism between them is the identity `1_a`.
* Witnesses (`memoir_proposition_3_12_node_witness`): for every `a ∈ B_{1/2}` the constant map
  on `S_a` (`nodeSa_constStableMap`, for `a ≠ 0`) or on `twoSpheres` represents `α_{(a,0)}`, and
  `(a, 0) ∈ K`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck

section Prop312

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ψ : Q ≃ V) (q : Q) (β : ℝ → ℝ)

/-- **`α` represents `α_{(a,η)}` for `0 < |a| < 1/2`**: its domain is `S_a` and its map, composed
with the identification `Ψ_a : S_a → S²`, is the glued map `⊕_a exp_u(η)` on
`S_a = (S \ (D_x ∪ D_y)) ∪ Z_a`. -/
def nodeSa_IsUnif (α : StableMap om 4 k δ) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (η : twoSpheres.S → V) : Prop :=
  ∃ h : α.dom = nodeSa_surf a ha0 ha, ∀ z,
    α.u (cast (congrArg NodalSurface.S h.symm) (nodeSa_Psi a z)) =
      nodeU_glued ψ q nodeU_stdDisks β a η z

/-- **`α` represents `α_{(0,η)} = (twoSpheres, exp_u(η))`.** -/
def nodeSa_IsUnif0 (α : StableMap om 4 k δ) (η : twoSpheres.S → V) : Prop :=
  ∃ h : α.dom = twoSpheres, ∀ z,
    α.u (cast (congrArg NodalSurface.S h.symm) z) = nodeU_glued0 ψ q η z

/-- **`α` represents `α_{(a,η)}`, `|a| < 1/2`.** -/
def nodeSa_IsFam (α : StableMap om 4 k δ) (a : ℂ) (ha : ‖a‖ < 1 / 2) (η : twoSpheres.S → V) :
    Prop :=
  if h : a = 0 then nodeSa_IsUnif0 ψ q α η else nodeSa_IsUnif ψ q β α a h ha η

variable {ψ q β}

/-- **Proposition 3.12 for `a, a' ≠ 0`**: if `α ≅ α'` with `α` representing `α_{(a,η)}` and `α'`
representing `α_{(a',η')}`, `(a, η), (a', η') ∈ K`, then `a' = a`, `η' = η` and `α' = α`.
The isomorphism of the domains `S_a → S_{a'}` forces `a' = a` and is the identity
(`nodeSa_iso_eq`, Definition 3.6 (10)); then `⊕_a exp_u(η) = ⊕_a exp_u(η')` on `S_a`, and
`η = η'` by `memoir_uniformizer_injective_node`. -/
theorem memoir_proposition_3_12_node_sa (hβ : IsCutoff β) {α α' : StableMap om 4 k δ}
    {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}
    {η η' : twoSpheres.S → V} (hK : (a, η) ∈ nodeU_K nodeU_stdDisks β)
    (hK' : (a', η') ∈ nodeU_K nodeU_stdDisks β) (hα : nodeSa_IsUnif ψ q β α a ha0 ha η)
    (hα' : nodeSa_IsUnif ψ q β α' a' ha0' ha' η') (f : StableMap.Iso α α') :
    a = a' ∧ η = η' ∧ α = α' := by
  obtain ⟨d, u, c, n, r, mt, an, st⟩ := α
  obtain ⟨d', u', c', n', r', mt', an', st'⟩ := α'
  obtain ⟨h, hu⟩ := hα
  obtain ⟨h', hu'⟩ := hα'
  dsimp only at h h' hu hu'
  subst h h'
  replace hu : ∀ z, u (nodeSa_Psi a z) = nodeU_glued ψ q nodeU_stdDisks β a η z := hu
  replace hu' : ∀ z, u' (nodeSa_Psi a' z) = nodeU_glued ψ q nodeU_stdDisks β a' η' z := hu'
  obtain ⟨rfl, hid⟩ := nodeSa_iso_eq (ha0 := ha0) (ha := ha) (ha0' := ha0') (ha' := ha') f.φ
  have huu : ∀ x, u' x = u x := fun x => (congrArg u' (hid x)).symm.trans (f.comm x)
  have hg : nodeU_glued ψ q nodeU_stdDisks β a η = nodeU_glued ψ q nodeU_stdDisks β a η' :=
    funext fun z => (hu z).symm.trans ((huu (nodeSa_Psi a z)).symm.trans (hu' z))
  have hη := memoir_uniformizer_injective_node ψ q nodeU_stdDisks hβ ha0 hK hK' hg
  have hu'' : u' = u := funext huu
  subst hu''
  exact ⟨rfl, hη, rfl⟩

/-- An automorphism of a stable map on `S_a` is the identity. -/
theorem nodeSa_aut_of_dom {α : StableMap om 4 k δ} {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    (h : α.dom = nodeSa_surf a ha0 ha) (g : StableMap.Iso α α) : g = StableMap.Iso.refl α := by
  obtain ⟨d, u, c, n, r, mt, an, st⟩ := α
  dsimp only at h
  subst h
  exact StableMap.Iso.ext fun z => (nodeSa_iso_eq (ha0 := ha0) (ha := ha) (ha0' := ha0)
    (ha' := ha) g.φ).2 z

/-- An automorphism of a stable map on `twoSpheres` is the identity. -/
theorem nodeSa_aut_of_dom0 {α : StableMap om 4 k δ} (h : α.dom = twoSpheres)
    (g : StableMap.Iso α α) : g = StableMap.Iso.refl α := by
  obtain ⟨d, u, c, n, r, mt, an, st⟩ := α
  dsimp only at h
  subst h
  exact StableMap.Iso.ext fun z => nodeU_iso_apply g.φ z

/-- A stable map on `S_a` (`a ≠ 0`) is not isomorphic to one on `twoSpheres`. -/
theorem nodeSa_not_iso_of_dom {α α' : StableMap om 4 k δ} {a : ℂ} {ha0 : a ≠ 0}
    {ha : ‖a‖ < 1 / 2} (h : α.dom = nodeSa_surf a ha0 ha) (h' : α'.dom = twoSpheres)
    (f : StableMap.Iso α α') : False := by
  obtain ⟨d, u, c, n, r, mt, an, st⟩ := α
  obtain ⟨d', u', c', n', r', mt', an', st'⟩ := α'
  dsimp only at h h'
  subst h h'
  exact nodeSa_not_iso_twoSpheres (ha0 := ha0) (ha := ha) f.φ

/-- **`α_{(a,η)}` (`a ≠ 0`) and `α_{(0,η')}` are not isomorphic.** -/
theorem nodeSa_not_iso_zero {α α' : StableMap om 4 k δ} {a : ℂ} {ha0 : a ≠ 0}
    {ha : ‖a‖ < 1 / 2} {η η' : twoSpheres.S → V} (hα : nodeSa_IsUnif ψ q β α a ha0 ha η)
    (hα' : nodeSa_IsUnif0 ψ q α' η') :
    IsEmpty (StableMap.Iso α α') ∧ IsEmpty (StableMap.Iso α' α) :=
  ⟨⟨fun f => nodeSa_not_iso_of_dom hα.1 hα'.1 f⟩,
    ⟨fun f => nodeSa_not_iso_of_dom hα.1 hα'.1 f.symm⟩⟩

/-- **Proposition 3.12 over `a = 0`, for the representing stable maps**: if `α ≅ α'` with `α`
representing `α_{(0,η)}` and `α'` representing `α_{(0,η')}`, then `η = η'` and `α = α'`. -/
theorem nodeSa_proposition_3_12_zero {α α' : StableMap om 4 k δ} {η η' : twoSpheres.S → V}
    (hα : nodeSa_IsUnif0 ψ q α η) (hα' : nodeSa_IsUnif0 ψ q α' η') (f : StableMap.Iso α α') :
    η = η' ∧ α = α' := by
  obtain ⟨d, u, c, n, r, mt, an, st⟩ := α
  obtain ⟨d', u', c', n', r', mt', an', st'⟩ := α'
  obtain ⟨h, hu⟩ := hα
  obtain ⟨h', hu'⟩ := hα'
  dsimp only at h h' hu hu'
  subst h h'
  replace hu : ∀ z, u z = nodeU_glued0 ψ q η z := hu
  replace hu' : ∀ z, u' z = nodeU_glued0 ψ q η' z := hu'
  have huu : ∀ x, u' x = u x := fun x =>
    (congrArg u' (nodeU_iso_apply f.φ x)).symm.trans (f.comm x)
  have hη : η = η' := funext fun z => nodeU_exp_injective ψ q
    ((hu z).symm.trans ((huu z).symm.trans (hu' z)))
  have hu'' : u' = u := funext huu
  subst hu''
  exact ⟨hη, rfl⟩

/-- **Proposition 3.12 at the nodal constant map** (Memoir p. 69), for the good uniformizing
family `(a, η) ↦ α_{(a,η)}`, `(a, η) ∈ K`, `|a| < 1/2`: the automorphism group `G` is trivial;
if `α` represents `α_{(a,η)}`, `α'` represents `α_{(a',η')}` and `α ≅ α'`, then
`(a', η') = (a, η) = 1 ∗ (a, η)` and `α' = α`; and every isomorphism `α → α` is the identity
`1_a`. -/
theorem memoir_proposition_3_12_node (hβ : IsCutoff β) {α α' : StableMap om 4 k δ}
    {a a' : ℂ} (ha : ‖a‖ < 1 / 2) (ha' : ‖a'‖ < 1 / 2) {η η' : twoSpheres.S → V}
    (hK : (a, η) ∈ nodeU_K nodeU_stdDisks β) (hK' : (a', η') ∈ nodeU_K nodeU_stdDisks β)
    (hα : nodeSa_IsFam ψ q β α a ha η) (hα' : nodeSa_IsFam ψ q β α' a' ha' η') :
    (Nonempty (StableMap.Iso α α') → a = a' ∧ η = η' ∧ α = α') ∧
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  unfold nodeSa_IsFam at hα hα'
  by_cases h0 : a = 0 <;> by_cases h0' : a' = 0
  · rw [dif_pos h0] at hα
    rw [dif_pos h0'] at hα'
    refine ⟨fun ⟨f⟩ => ?_, nodeSa_aut_of_dom0 hα.1⟩
    obtain ⟨hη, hαα⟩ := nodeSa_proposition_3_12_zero hα hα' f
    exact ⟨h0.trans h0'.symm, hη, hαα⟩
  · rw [dif_pos h0] at hα
    rw [dif_neg h0'] at hα'
    exact ⟨fun ⟨f⟩ => ((nodeSa_not_iso_zero hα' hα).1.false f.symm).elim,
      nodeSa_aut_of_dom0 hα.1⟩
  · rw [dif_neg h0] at hα
    rw [dif_pos h0'] at hα'
    exact ⟨fun ⟨f⟩ => ((nodeSa_not_iso_zero hα hα').1.false f).elim, nodeSa_aut_of_dom hα.1⟩
  · rw [dif_neg h0] at hα
    rw [dif_neg h0'] at hα'
    exact ⟨fun ⟨f⟩ => memoir_proposition_3_12_node_sa hβ hK hK' hα hα' f,
      nodeSa_aut_of_dom hα.1⟩

end Prop312

/-! ## Witnesses -/

section Witness

variable {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}

/-- The only component of `S_a` carries four special points: it is stable. -/
theorem nodeSa_not_unstable (x : (nodeSa_surf a ha0 ha).S) :
    ¬ (nodeSa_surf a ha0 ha).IsUnstableComponent x := by
  have hC : connectedComponent x = univ :=
    PreconnectedSpace.connectedComponent_eq_univ (X := S2) x
  have hsp : (nodeSa_surf a ha0 ha).special ∩ connectedComponent x =
      (range (nodeSa_marked a) : Set S2) := by
    rw [hC, inter_univ]
    ext y
    exact ⟨fun h => h.elim id fun ⟨_, hp, _⟩ => absurd hp (Set.notMem_empty _), Or.inl⟩
  have h4 : ((nodeSa_surf a ha0 ha).special ∩ connectedComponent x).ncard = 4 := by
    rw [hsp]
    exact (ncard_range_of_injective (nodeSa_marked_injective ha0 ha)).trans (by simp)
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · omega
  · rw [h, ncard_empty] at h4; omega

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

variable (a ha0 ha) in
/-- **The constant stable map on `S_a`**, `u ≡ q`: it is `α_{(a,0)}` (`nodeSa_IsUnif`, witness
in `memoir_proposition_3_12_node_witness`). -/
def nodeSa_constStableMap (om : SymplecticForm E Q) (q : Q) (k : ℕ) (δ : ℝ) :
    StableMap om 4 k δ where
  dom := nodeSa_surf a ha0 ha
  u _ := q
  continuous := continuous_const
  nodal p hp := absurd hp (Set.notMem_empty p)
  regular x _ := isHlocNear_const _ S2_target k q x
  matching _ _ _ := rfl
  area_nonneg x := ((nodeSa_surf a ha0 ha).area_const om q x).symm.le
  stable x h := absurd h (nodeSa_not_unstable x)

/-- **Witnesses for `memoir_proposition_3_12_node`**: for every cut-off `β`, chart `ψ` and point
`q`, and every `a ∈ B_{1/2}`, the parameter `(a, 0)` lies in `K` and is represented by a stable map
(the constant map on `S_a` for `a ≠ 0`, on `twoSpheres` for `a = 0`), which is isomorphic to
itself; so all hypotheses of the proposition are met, including the existence of an
isomorphism. -/
theorem memoir_proposition_3_12_node_witness {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β : ℝ → ℝ} (hβ : IsCutoff β) (ψ : Q ≃ V) (om : SymplecticForm E Q) (q : Q) (k : ℕ)
    (δ : ℝ) :
    (∀ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2),
      (a, (0 : twoSpheres.S → V)) ∈ nodeU_K nodeU_stdDisks β ∧
      nodeSa_IsFam ψ q β (nodeSa_constStableMap a ha0 ha om q k δ) a ha 0 ∧
      Nonempty (StableMap.Iso (nodeSa_constStableMap a ha0 ha om q k δ)
        (nodeSa_constStableMap a ha0 ha om q k δ))) ∧
    ((0, (0 : twoSpheres.S → V)) ∈ nodeU_K nodeU_stdDisks β ∧
      nodeSa_IsFam ψ q β (twoSpheresStableMap om q k δ) 0 (by norm_num) 0) := by
  refine ⟨fun a ha0 ha => ⟨nodeU_zero_mem_K nodeU_stdDisks hβ ha, ?_, ⟨StableMap.Iso.refl _⟩⟩,
    nodeU_zero_mem_K nodeU_stdDisks hβ (by norm_num), ?_⟩
  · rw [nodeSa_IsFam, dif_neg ha0]
    exact ⟨rfl, fun z =>
      (congrFun (memoir_glued_centre_node ψ q nodeU_stdDisks (β := β) a).1 z).symm⟩
  · rw [nodeSa_IsFam, dif_pos rfl]
    exact ⟨rfl, fun z =>
      (congrFun (memoir_glued_centre_node ψ q nodeU_stdDisks (β := β) 0).2 z).symm⟩

end Witness

end GWMemoir
