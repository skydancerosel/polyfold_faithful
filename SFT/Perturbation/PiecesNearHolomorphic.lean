/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.PiecesNearHol
import SFT.Perturbation.PiecesNearFamily
import SFT.Perturbation.EndBlindSupport
import SFT.Perturbation.PieceLimitsVisible

/-!
# The pieces of the buildings near `p` which are holomorphic at large depth

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3, 13 and §18.1.

Let `X` be a chart at a building `p` whose trivial cylinders are orbit cylinders, and let `Ψ(x)`, `x` near the centre, be holomorphic at the depth `> ℓ₀` in the discs at the punctures and nodal points and at the points of the trivial cylinders of the centre.

* `eventually_subset_dom`: a compact set off the punctures and nodal points lies in the domains of all members near the centre;
* `exists_part_member`: the pieces of the members of a natural family, in the charts at the parts of `p`, with tests;
* **`piecesNearOfHolomorphic`**: the pieces of `Ψ(x)` are near the parts of `p`, by isomorphisms which are compatible with the inclusions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Compact sets in the domains -/

section Dom

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F : Set (NodedSurface.sigma Y).S} {N : ℕ} {𝓕 : BuildingFamily B P F}

/-- The necks of the members near the centre are long. -/
theorem eventually_glLength (v₀ : (ZSp δ hB N) 0) (M : ℝ) : ∀ᶠ y : (𝓕.PSp N hB) 0 in 𝓝 (𝓕.pZero N hB v₀), ∀ j, pairGl y.1 j ≠ 0 → M < glLength (pairGl y.1 j) := by
  have h1 : ∀ j, Tendsto (fun y : (𝓕.PSp N hB) 0 => pairGl y.1 j) (𝓝 (𝓕.pZero N hB v₀)) (𝓝 0) := fun j => by
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
    have h2 : GlueTendsto 𝒰 (fun y : (𝓕.PSp N hB) 0 => y.1) (𝓕.pZero N hB v₀).1 := .of_tendsto ((continuous_fst.tendsto (𝓕.pZero N hB v₀)).comp h𝒰)
    have h3 := h2.glPar (mem_glueDom_of_zero (hB := hB) (x := (𝓕.pZero N hB v₀).1) rfl rfl) s(pairPt (j, false), pairPt (j, true))
    have h4 : glPar (𝓕.pZero N hB v₀).1 s(pairPt (j, false), pairPt (j, true)) = 0 := by
      rw [← pairGl_eq]
      rcases j with z | e
      · exact orbitGluing_zero _ _ _
      · rfl
    rw [h4] at h3
    exact h3.congr fun y => (pairGl_eq _ _).symm
  exact eventually_all.2 fun j => (h1 j).eventually (eventually_lt_glLength M)

/-- **A closed set off the punctures and nodal points lies in the domains of the members near the centre.** -/
theorem eventually_subset_dom [HasProperEmbedding E Q] (v₀ : (ZSp δ hB N) 0) {K : Set (NodedSurface.sigma Y).S} (hK : IsClosed K) (h : ∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, x ∉ K) :
    ∀ᶠ p : (𝓕.PSp N hB) 0 in 𝓝 (𝓕.pZero N hB v₀), p.1 ∈ glueDom hB → K ⊆ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) := by
  obtain ⟨ℓ, h0, hℓ⟩ := exists_depth (hB := hB) 𝓕.𝔅 hK fun x hx => h x ((mem_pts_iff hB).1 hx)
  filter_upwards [eventually_glLength v₀ ℓ] with p h1 h2
  exact fun y hy => coreSet_subset_dom h2 (T := ∅) h0 h1 ⟨notMem_empty _, fun x hx hx' => hℓ x hx y hy (image_mono ball_subset_closedBall hx')⟩

end Dom

/-! ## 2. One part -/

section Part

variable [CompactSpace Q] [HasProperEmbedding E Q] {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (P₁ : PartData p) {Xc : ChartData δ} (Φc : Building.Iso P₁.y (Xc.glued Xc.center Xc.center_mem))

/-- The special points of the part, on the surfaces of the charts. -/
theorem partIncl_ends {z : (NodedSurface.sigma Xc.Y).S} (h : partIncl Φ P₁ Φc z ∈ (partBase Φ).punct ∪ (NodedSurface.sigma X.Y).nodalPts) : z ∈ (partBase Φc).punct ∪ (NodedSurface.sigma Xc.Y).nodalPts :=
  ((isDrop_partIncl Φ P₁ Φc).isRestr (isRange_partSet Φ P₁) (partBase_isBuilding Φ) (partBase_isBuilding Φc)).of_mem_ends (partBase_isBuilding Φ) h

/-- The punctures of the building at the centre, on the surface of the chart. -/
theorem mem_punct_partBase {q : Building H 3 (δ.δ 0).δ} {Z : ChartData δ} (Ψ : Building.Iso q (Z.glued Z.center Z.center_mem)) : (partBase Ψ).punct = Z.B.punct := by
  obtain ⟨Θ, hΘ⟩ := exists_baseIso Ψ
  ext z
  have h := Θ.punct_iff z
  rw [show Θ.φ.φ z = z from hΘ z] at h
  exact h

/-- **The compact sets for the tests of one part.** -/
theorem exists_test_sets (𝒩 : PartTest Φ P₁ Φc) : ∃ C' : Fin (𝒩.m ()) → Set (NodedSurface.sigma Xc.Y).S, ∀ j, IsCompact (C' j) ∧ 𝒩.C () j ⊆ interior (C' j) ∧ (∀ z ∈ C' j, z ∉ Xc.B.punct ∪ (NodedSurface.sigma Xc.Y).nodalPts) ∧ partIncl Φ P₁ Φc '' C' j ⊆ 𝒩.V () j := by
  have hc : Continuous (partIncl Φ P₁ Φc) := (isDrop_partIncl Φ P₁ Φc).emb.emb.continuous
  have h1 : ∀ j, ∃ K, IsCompact K ∧ 𝒩.C () j ⊆ interior K ∧ K ⊆ partIncl Φ P₁ Φc ⁻¹' 𝒩.V () j ∩ (Xc.B.punct ∪ (NodedSurface.sigma Xc.Y).nodalPts)ᶜ := fun j =>
    exists_compact_between (𝒩.compact () j) (((𝒩.isOpen () j).preimage hc).inter (Xc.hB.finite_punct.union (NodedSurface.sigma Xc.Y).finite_nodalPts).isClosed.isOpen_compl)
      fun z hz => ⟨𝒩.mem () j z hz _ ((partRel_iff Φ P₁ Φc z _).2 rfl), 𝒩.off () j z hz⟩
  choose C' a b c using h1
  exact ⟨C', fun j => ⟨a j, b j, fun z hz => (c j hz).2, image_subset_iff.2 fun z hz => (c j hz).1⟩⟩

/-- **The pieces over one part, in the chart at the part.** For a natural family at the building of the centre with small discs, a member near the centre which is holomorphic off the core at the depth `ℓ₀` and on the trivial cylinders, and all interfaces between the floors of the part are glued: the piece over the part is
isomorphic to a member of `Xc` with parameter in `U`, by an isomorphism which maps `[z]`, `z ∈ C_j`, to `[ε z']`, `z' ∈ C'_j`. -/
theorem exists_part_member (hn : 2 ≤ n) (hp : p.CylHolomorphic) (hh : P₁.h ≤ p.data.top) {U : Set (Xc.Sp 0)} (hU : U ∈ 𝓝 Xc.center) (𝒩 : PartTest Φ P₁ Φc) {C' : Fin (𝒩.m ()) → Set (NodedSurface.sigma Xc.Y).S}
    (hC : ∀ j, IsCompact (C' j) ∧ 𝒩.C () j ⊆ interior (C' j) ∧ (∀ z ∈ C' j, z ∉ Xc.B.punct ∪ (NodedSurface.sigma Xc.Y).nodalPts) ∧ partIncl Φ P₁ Φc '' C' j ⊆ 𝒩.V () j) :
    ∃ V : (NodedSurface.sigma X.Y).S → Set (NodedSurface.sigma X.Y).S, (∀ z, V z ∈ 𝓝 z) ∧ ∀ {P F : Set (NodedSurface.sigma X.Y).S} (𝓕 : BuildingFamily (partBase Φ) P F) {ρ : ℝ} (_ : 𝓕.IsNat ρ) (_ : OneOnCyl (partBase Φ) P)
      (_ : P.Finite) (_ : Disjoint P (partBase Φ).special) (_ : ∀ c, HasStableComponents (X.Y c) (piecePts ((partBase Φ).special ∪ P) c)) (_ : ∀ z ∈ (partBase Φ).punct ∪ (NodedSurface.sigma X.Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z)
      {N : ℕ} (L : BaseLoops (partBase Φ) N) (_ : ∀ z z', (partBase Φ).orbit z = (partBase Φ).orbit z' → ((partBase Φ).orbit z).isSome → L.γ z = L.γ z') {β : ℝ → ℝ} (_ : Neck.IsCutoff β) {v₀ : (ZSp δ (partBase_isBuilding Φ) N) 0} (_ : IsCenter 𝓕.𝔅 L v₀),
        ∀ ℓ₀ : ℝ, 0 ≤ ℓ₀ → ∀ᶠ p' in 𝓝 (𝓕.pZero N (partBase_isBuilding Φ) v₀), ∀ hm : IsMember 𝓕 L β p', ∀ hq : IsPieceAt 𝓕 L β (partSet Φ P₁) P₁.l P₁.h p', (∀ m : Fin (partBase Φ).top, P₁.l ≤ m → (m : ℕ) < P₁.h → p'.1.1 m ≠ 0) →
          (∃ α, GluedHolOff 𝓕 L β (cylSet (partBase Φ)) ℓ₀ p' α) → ∃ r ∈ U, ∃ (hr : r ∈ Xc.O) (G : Building.Iso (Xc.glued r hr) hq.bld), ∀ j, ∀ z ∈ 𝒩.C () j, ∃ y ∈ partIncl Φ P₁ Φc '' C' j,
            (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p'.1) (𝓕.agrees_parO p')).incl hq.isPart.clopen (G.φ.φ (Xc.pr r z)) = 𝓕.prP p' y := by
  have hD := isDrop_partIncl Φ P₁ Φc
  obtain ⟨V, hV, key⟩ := exists_piece_conv hn (partBase_isBuilding Φ) (partBase_isBuilding Φc) (isRange_partSet Φ P₁) hh hD fun q z _ _ h => isOrbitCyl_partBase Φ hp q z h
  refine ⟨V, hV, ?_⟩
  intro P F 𝓕 ρ h1 h2 h3 h4 h5 h6 N L hγ β hβ v₀ hv ℓ₀ hℓ
  obtain ⟨𝓕', L', v₀', -, -, -, hv', k⟩ := key 𝓕 h1 h2 h3 h4 h5 h6 L hγ (nonempty_targetProj L).some hβ hv
  obtain ⟨Θ, hΘ⟩ := exists_baseIso Φc
  have hT : IsTests Θ.symm (𝒩.C ()) fun j => interior (C' j) := by
    refine ⟨𝒩.compact (), fun j => disjoint_left.2 fun z hz h => 𝒩.off () j z hz (.inr h), fun j => isOpen_interior, fun j y hy => (hC j).2.1 ?_⟩
    have h7 : Θ.symm.φ.φ y = y := Θ.φ.φ.injective ((Θ.φ.φ.apply_symm_apply y).trans (hΘ y).symm)
    rwa [h7] at hy
  obtain ⟨ℓ, hℓ'⟩ := exists_near_member hβ hv' Xc Θ.symm hU 0 hT
  have hU' : {q : (𝓕'.PSp N (partBase_isBuilding Φc)) 0 | (∀ hq : IsMember 𝓕' L' β q, HasNearMember hq Xc U ℓ 0 (𝒩.C ()) fun j => interior (C' j)) ∧ q.1 ∈ glueOpen (partBase_isBuilding Φc)} ∈ 𝓝 (𝓕'.pZero N (partBase_isBuilding Φc) v₀') :=
    hℓ'.and (((isOpen_glueOpen _).preimage continuous_fst).mem_nhds (mem_glueDom_of_zero rfl rfl).1)
  have hK : ∀ j, ∀ᶠ p' : (𝓕.PSp N (partBase_isBuilding Φ)) 0 in 𝓝 (𝓕.pZero N (partBase_isBuilding Φ) v₀), p'.1 ∈ glueDom (partBase_isBuilding Φ) → partIncl Φ P₁ Φc '' C' j ⊆ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1) := fun j =>
    eventually_subset_dom v₀ ((hC j).1.image hD.emb.emb.continuous).isClosed fun x hx ⟨z, hz, e⟩ => by
      refine (hC j).2.2.1 z hz ?_
      rw [← mem_punct_partBase Φc]
      exact partIncl_ends Φ P₁ Φc (e ▸ hx)
  filter_upwards [k ℓ₀ hℓ _ hU', eventually_all.2 hK] with p' a1 a2 hm hq hr hol
  obtain ⟨p'', ⟨b1, b2⟩, b3, hb, hv'', G, hG⟩ := a1 hq hr hol
  have hm' : IsMember 𝓕' L' β p'' := ⟨⟨b2, b3⟩, hb, hv''⟩
  obtain ⟨r, r1, r2, e, -, r3⟩ := b1 hm'
  refine ⟨r, r1, r2, e.symm.trans G, fun j z hz => ?_⟩
  obtain ⟨y, hy, d1, d2⟩ := r3 j z hz
  refine ⟨_, ⟨y, interior_subset hy, rfl⟩, Eq.trans ?_ (hG y d1 (a2 j hm.dom ⟨y, interior_subset hy, rfl⟩))⟩
  refine congrArg _ (congrArg G.φ.φ ?_)
  change e.φ.φ.symm (Xc.pr r z) = _
  rw [show Xc.pr r z = e.φ.φ (𝓕'.prP p'' y) from d2.symm]
  exact e.φ.φ.symm_apply_apply _

end Part

/-! ## 3. All pieces -/

/-- **The support of `∂̄` of a member of a chart**: vanishing at depth `> ℓ₀` in the discs at the punctures and nodal points and on the trivial cylinders of the centre gives `GluedHolOff`. -/
theorem gluedHolOff_of_vanishesOn [CompactSpace Q] [HasProperEmbedding E Q] {X : ChartData δ} {x : X.Sp 0} (hx : x ∈ X.O) {ℓ₀ : ℝ} (hℓ : 0 ≤ ℓ₀)
    (h1 : ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.B.punct ℓ₀ ∪ {y | X.B.IsTrivialCyl y}) (X.glued x hx).cr.down) (h2 : ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart (NodedSurface.sigma X.Y).nodalPts ℓ₀) (X.glued x hx).cr.down) :
    GluedHolOff X.𝓕 X.L X.β (cylSet X.B) ℓ₀ x (X.glued x hx) := by
  refine gluedHolOff_of_vanishes hx (Building.Iso.refl _) fun ζ hζ => ?_
  rw [compl_coreSet hℓ] at hζ
  exact (deep_nodes_or hx hℓ (fun z hz hz' => disjoint_cylSet_disc hz hz') hζ).elim (h2 ζ) (h1 ζ)

/-- **Convergence of the pieces with their inclusions, for buildings which are holomorphic at large depths.** Let `X` be a full chart at `p`. For every cover by parts with charts, neighbourhoods and tests, and every `ℓ₀`: if `x` is near the centre and `∂̄_J̃` vanishes on `Ψ(x)` at the depth `> ℓ₀` and at the points of the trivial
cylinders of the centre, then every piece of `Ψ(x)` is isomorphic to a member of the chart at a part of `p` with parameter in the given neighbourhood, by an isomorphism which is compatible with the inclusions; and every piece of `p` belongs to the part of exactly one piece of `Ψ(x)`. -/
theorem piecesNearOfHolomorphic [CompactSpace Q] [HasProperEmbedding E Q] {K' : Type} [PartKeys δ K'] (hn : 2 ≤ n) (p : Building H 3 (δ.δ 0).δ) (a : K') : PiecesNearOfHolomorphic p a := by
  intro hpa hp X Φ hX 𝒞 ℓ
  have := 𝒞.fin
  -- the sets for the tests, and the discs
  choose C' hC using fun i => exists_test_sets Φ (𝒞.P i) (𝒞.Φc i) (𝒞.𝒩 i)
  have h1 : ∀ i, ∃ V : (NodedSurface.sigma X.Y).S → Set (NodedSurface.sigma X.Y).S, (∀ z, V z ∈ 𝓝 z) ∧ ((𝒞.P i).h ≤ p.data.top → _) := fun i => by
    by_cases hh : (𝒞.P i).h ≤ p.data.top
    · obtain ⟨V, hV, key⟩ := exists_part_member Φ (𝒞.P i) (𝒞.Φc i) hn hp hh (𝒞.mem_U i) (𝒞.𝒩 i) (hC i)
      exact ⟨V, hV, fun _ => @key⟩
    · exact ⟨fun _ => univ, fun _ => univ_mem, fun h => absurd h hh⟩
  choose V hV key using h1
  obtain ⟨V₀, hV₀, area⟩ := exists_areas_near (partBase_isBuilding Φ)
  -- the natural family
  obtain ⟨P', F', 𝓕, ρ, k1, ⟨k2, k3, k4, k5⟩, k6, k7⟩ := exists_one_target (hB := partBase_isBuilding Φ) (U := fun z => V₀ z ∩ ⋂ i, V i z) fun z => inter_mem (hV₀ z) (iInter_mem.2 fun i => hV i z)
  obtain ⟨N, L, hγ⟩ := exists_baseLoops_orbit (partBase_isBuilding Φ)
  obtain ⟨v₀, hv⟩ := exists_center 𝓕.𝔅 L (partBase_isBuilding Φ)
  obtain ⟨𝔗⟩ := k7 L X.hβ hv
  -- the transition from `X`
  obtain ⟨Θ, hΘ⟩ := exists_baseIso Φ
  obtain ⟨ℓ₁, hℓ₁, tr⟩ := 𝔗.exists_near_holOff X.hβ X.h₀ Θ (le_max_right ℓ 0)
  have hT : IsTests Θ (fun t : Σ i, Fin ((𝒞.𝒩 i).m ()) => partIncl Φ (𝒞.P t.1) (𝒞.Φc t.1) '' C' t.1 t.2) fun t => (𝒞.𝒩 t.1).V () t.2 := by
    refine ⟨fun t => (hC t.1 t.2).1.image (isDrop_partIncl Φ (𝒞.P t.1) (𝒞.Φc t.1)).emb.emb.continuous, fun t => disjoint_left.2 ?_, fun t => (𝒞.𝒩 t.1).isOpen () t.2, fun t y hy => (hC t.1 t.2).2.2.2 ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ h
      refine (hC t.1 t.2).2.2.1 z hz ?_
      rw [← mem_punct_partBase (𝒞.Φc t.1)]
      exact partIncl_ends Φ (𝒞.P t.1) (𝒞.Φc t.1) (.inr h)
    · rwa [show Θ.φ.φ y = y from hΘ y] at hy
  have hU := (area 𝓕 (fun z hz => (k6 z hz).trans inter_subset_left) L X.hβ hv).and (eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hh : (𝒞.P i).h ≤ p.data.top =>
    key i hh 𝓕 k1 k2 k3 k4 k5 (fun z hz => (k6 z hz).trans (inter_subset_right.trans (iInter_subset _ i))) L hγ X.hβ hv ℓ₁ hℓ₁)
  filter_upwards [tr hU hT, hX.eventually_mem Φ hpa] with x h hxa hx van van'
  have hol := gluedHolOff_of_vanishesOn hx (le_max_right ℓ 0) (van.mono (union_subset_union_left _ (discPart_anti _ _ (le_max_left _ _)))) (van'.mono (discPart_anti _ _ (le_max_left _ _)))
  obtain ⟨p', ⟨u1, u2⟩, hp', e, t1, t2⟩ := h (ChartData.isMember hx)
  obtain ⟨i, g1, g2⟩ := 𝒞.exists_pieceParts hpa hp' (u1 hp') (α := X.glued x hx) (hxa hx) e
  refine ⟨i, fun c => ?_, g2⟩
  obtain ⟨hs, hq, hh, hr, Ψ, hΨ⟩ := g1 c
  refine ⟨?_, hs⟩
  obtain ⟨r, r1, r2, G, hG⟩ := u2 (i c) hh hp' hq hr ⟨_, t2 _ hol⟩
  refine ⟨r, r2, G.trans Ψ.symm, r1, fun j z hz => ?_⟩
  obtain ⟨y, hy, e1⟩ := hG j z hz
  obtain ⟨s, hs, -, e2⟩ := t1 ⟨i c, j⟩ y hy
  refine ⟨s, hs, e.φ.φ.injective ((hΨ _).symm.trans (Eq.trans ?_ (e1.trans e2.symm)))⟩
  exact congrArg _ (Ψ.φ.φ.apply_symm_apply _)

end SFT
