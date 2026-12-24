import GWMemoir.General.GromovWittenMap
import GWMemoir.P1Hs3

/-!
# Holomorphic stable maps of class `0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.3–1.5 and Theorem 4.6.

Let `J` be tamed by `ω`.  The areas of the components of a `J`-holomorphic stable map are `≥ 0`, and positive where the map is not constant.
Their sum is `ω(A)`.  Hence a `J`-holomorphic stable map with `ω(A) = 0` is constant.  Every component then has at least three special points if
it is a sphere, so that for arithmetic genus `0` and three marked points there is one component and no node, and the domain is `S²` with three
points.

* `IsJHolMap.area_eq_zero`: the areas vanish if `ω(A) = 0`;
* **`IsJHolMap.exists_eq_const`**: the map is constant, for every genus and every number of marked points;
* `three_le_special`: the number of special points on the components of genus `0`;
* **`nodes_eq_empty_of_area_zero`**: a stable map of arithmetic genus `0` with three marked points and vanishing areas has no nodes;
* **`exists_iso_constStableMap`**: it is isomorphic to the constant map on `S²` with the marked points `e₀, e₁, e₂`;
* `constStableMap_iso_iff`, `subsingleton_iso_constStableMap`: isomorphisms between constant maps on `S²`;
* `hasInvariants_constStableMap`, `isJHolMap_constStableMap`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m k : ℕ} {δ : ℝ}

/-! ## 1. The map is constant -/

section Constant

variable (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)

/-- **The areas of the components vanish** if `ω(A) = 0`. -/
theorem area_eq_zero_of_homologyClass {α : StableMap om m k δ}
    (h0 : StableMap.homologyClass hk hδ hδ' α (deRhamClass om.toClosed) = 0) (x : α.dom.S) : α.dom.area om α.u x = 0 := by
  have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  let _ := Fintype.ofFinite (ConnectedComponents α.dom.S)
  rw [StableMap.homologyClass_symplectic, finsum_eq_sum_of_fintype] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun C _ => α.area_nonneg _).1 h0 (ConnectedComponents.mk x) (Finset.mem_univ _)
  have h2 : connectedComponent (ConnectedComponents.mk x).out = connectedComponent x :=
    ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
  change α.dom.surfaceIntegral (fun y => (connectedComponent (ConnectedComponents.mk x).out).indicator _ y) = 0 at h1
  rw [h2] at h1
  exact h1

/-- **A `J`-holomorphic stable map with `ω(A) = 0` is constant.** -/
theorem IsJHolMap.exists_eq_const [T2Space Q] (hJ : IsTame om J) {α : StableMap om m k δ} (h : IsJHolMap J α.dom α.u)
    (h0 : StableMap.homologyClass hk hδ hδ' α (deRhamClass om.toClosed) = 0) : ∃ q, ∀ x, α.u x = q := by
  have hc : ∀ x, ∀ y ∈ connectedComponent x, α.u y = α.u x := fun x y hy => by
    by_contra hne
    exact (h.area_pos hJ ⟨y, hy, hne⟩).ne' (area_eq_zero_of_homologyClass hk hδ hδ' h0 x)
  have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hloc : IsLocallyConstant α.u := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun y hy => hc x y hy
  let v : Quot (fun x y : α.dom.S => s(x, y) ∈ α.dom.nodes) → Q := Quot.lift α.u α.matching
  have hv : IsLocallyConstant v := fun s => isQuotientMap_quot_mk.isOpen_preimage.1 (hloc s)
  have := α.dom.connected
  obtain ⟨z⟩ := (inferInstance : Nonempty (Quot (fun x y : α.dom.S => s(x, y) ∈ α.dom.nodes)))
  exact ⟨v z, fun x => hv.apply_eq_of_preconnectedSpace (Quot.mk _ x) z⟩

end Constant

/-! ## 2. The domain -/

/-- **A component of genus `0` with area `0` has at least three special points.** -/
theorem three_le_special {α : StableMap om m k δ} {x : α.dom.S} (ha : α.dom.area om α.u x = 0)
    (hg : NodalSurface.genusOf (connectedComponent x) ⟨x, mem_connectedComponent⟩ = 0) :
    3 ≤ (α.dom.special ∩ connectedComponent x).ncard := by
  by_contra hlt
  refine (α.stable x (Or.inl ⟨?_, by omega⟩)).ne' ha
  obtain ⟨g, hP⟩ := p1ua_unif m α.dom x hg
  have he : Topology.IsEmbedding g := (hP.smooth.continuous.isClosedEmbedding hP.inj).isEmbedding
  have : SimplyConnectedSpace S2 := p1so_simplyConnected
  exact (he.toHomeomorph.trans (Homeomorph.setCongr hP.range_eq)).symm.toHomotopyEquiv.simplyConnectedSpace

/-- **There are no nodes**: a stable map of arithmetic genus `0` with three marked points and vanishing areas has one component, without
nodal pairs. -/
theorem nodes_eq_empty_of_area_zero {α : StableMap om 3 k δ} (hg : α.dom.arithGenus = 0) (ha : ∀ x, α.dom.area om α.u x = 0) :
    α.dom.nodes = ∅ := by
  classical
  have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  let _ := Fintype.ofFinite (ConnectedComponents α.dom.S)
  obtain ⟨h1, h2⟩ := p1so_tree α.dom hg
  have h3 := p1so_sum_sp α.dom
  rw [p1so_ncard_special] at h3
  have h4 : ∑ _C : ConnectedComponents α.dom.S, 3 ≤ ∑ C : ConnectedComponents α.dom.S, p1soSp α.dom C := by
    refine Finset.sum_le_sum fun C _ => ?_
    refine (three_le_special (ha C.out) (h2 C)).trans_eq ?_
    rw [p1soSp]
    congr 2
    ext y
    rw [mem_ofPred_eq, ← p1soK_eq, p1soK_out]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, h3] at h4
  exact (ncard_eq_zero α.dom.finite_nodes).1 (by omega)

/-- **The domain is `S²` with the marked points `e₀, e₁, e₂`.** -/
theorem nonempty_iso_sphere3_of_area_zero {α : StableMap om 3 k δ} (hg : α.dom.arithGenus = 0)
    (ha : ∀ x, α.dom.area om α.u x = 0) : Nonempty (α.dom.Iso sphere3) :=
  p1hs_dom_iso hg (nodes_eq_empty_of_area_zero hg ha)

/-- **A `J`-holomorphic stable map of arithmetic genus `0` with three marked points and `ω(A) = 0`** is isomorphic to a constant map
on `S²` with the marked points `e₀, e₁, e₂`. -/
theorem exists_iso_constStableMap [T2Space Q] (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (hJ : IsTame om J)
    {α : StableMap om 3 k δ} (h : IsJHolMap J α.dom α.u) (hg : α.dom.arithGenus = 0)
    (h0 : StableMap.homologyClass hk hδ hδ' α (deRhamClass om.toClosed) = 0) :
    ∃ q, Nonempty (StableMap.Iso α (constStableMap om q k δ)) := by
  obtain ⟨q, hq⟩ := h.exists_eq_const hk hδ hδ' hJ h0
  obtain ⟨f⟩ := nonempty_iso_sphere3_of_area_zero hg (area_eq_zero_of_homologyClass hk hδ hδ' h0)
  exact ⟨q, ⟨⟨f, fun x => (hq x).symm⟩⟩⟩

/-! ## 3. The constant maps on `S²` -/

/-- The constant maps solve `∂̄_J u = 0`. -/
theorem stableCR_constStableMap (J : AlmostComplexStructure E Q) (q : Q) : stableCR J (constStableMap om q k δ) = 0 := by
  funext z
  by_cases hz : z ∈ nodalPts (constStableMap om q k δ).dom
  · exact stableCR_node _ hz
  · exact (stableCR_eq_dbar _ hz).trans (isHolomorphic_constStableMap om J q k δ z)

/-- **The constant maps are `J`-holomorphic.** -/
theorem isJHolMap_constStableMap [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ < 2 * Real.pi) (q : Q) :
    IsJHolMap J (constStableMap om q k δ).dom (constStableMap om q k δ).u :=
  (stableCR_eq_zero_iff_isJHolMap hJ hk hδ hδ').1 (stableCR_constStableMap J q)

/-- **The constant maps have genus `0` and class `0`.** -/
theorem hasInvariants_constStableMap (h0 : 0 < δ) (h1 : δ < 2 * Real.pi) (q : Q) :
    HasInvariants h0 h1 0 0 (constStableMap om q 3 δ) := by
  refine ⟨arithGenus_sphere3, homologyClass_ext fun θ => ?_⟩
  have hz : (constStableMap om q 3 δ).dom.surfaceIntegral (fun _ => 0) = 0 := by
    simp [NodalSurface.surfaceIntegral, NodalSurface.chartIntegral]
  refine (StableMap.homologyClass_apply _ _ _ _ θ).trans (Eq.trans ?_ hz)
  congr 1
  funext y
  ext v w
  have : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (constStableMap om q 3 δ).u y : E2 →L[ℝ] E) = 0 := mfderiv_const
  rw [pullTwo, this]
  exact (congrArg (fun L : E →L[ℝ] ℝ => L 0) (map_zero (θ.1 q))).trans rfl

/-- Constant maps on `S²` are isomorphic only if they are equal. -/
theorem constStableMap_iso_iff {q q' : Q} :
    Nonempty (StableMap.Iso (constStableMap om q k δ) (constStableMap om q' k δ)) ↔ q = q' := by
  refine ⟨fun ⟨f⟩ => (f.comm (GWMemoir.pt 0 : S2)).symm, ?_⟩
  rintro rfl
  exact ⟨StableMap.Iso.refl _⟩

/-- **There is at most one isomorphism** from a stable map to a constant map on `S²`; in particular the automorphism groups of the maps
isomorphic to it are trivial. -/
theorem subsingleton_iso_constStableMap (α : StableMap om 3 k δ) (q : Q) :
    Subsingleton (StableMap.Iso α (constStableMap om q k δ)) := by
  refine ⟨fun f f' => ?_⟩
  have h : ∀ x, f.φ.φ x = f'.φ.φ x := fun x => by
    have h1 := sphere3_iso_apply (f'.φ.symm.trans f.φ) (f'.φ.φ x)
    have h2 : (f'.φ.symm.trans f.φ).φ (f'.φ.φ x) = f.φ.φ x := congrArg f.φ.φ (f'.φ.φ.symm_apply_apply x)
    exact h2.symm.trans h1
  obtain ⟨⟨φ, _, _, _⟩, _⟩ := f
  obtain ⟨⟨φ', _, _, _⟩, _⟩ := f'
  have : φ = φ' := Diffeomorph.ext h
  subst this
  rfl

/-- **The automorphism group is trivial.** -/
theorem subsingleton_aut_of_iso_constStableMap {α : StableMap om 3 k δ} {q : Q}
    (f : StableMap.Iso α (constStableMap om q k δ)) : Subsingleton (StableMap.Iso α α) := by
  refine ⟨fun a b => ?_⟩
  have h := (subsingleton_iso_constStableMap α q).elim (a.trans f) (b.trans f)
  have h' : ∀ x, a.φ.φ x = b.φ.φ x := fun x => f.φ.φ.injective (congrArg (fun F : StableMap.Iso α (constStableMap om q k δ) => F.φ.φ x) h)
  obtain ⟨⟨φ, _, _, _⟩, _⟩ := a
  obtain ⟨⟨φ', _, _, _⟩, _⟩ := b
  have : φ = φ' := Diffeomorph.ext h'
  subst this
  rfl

end GWMemoir.General
