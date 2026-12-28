import SFT.Invariance.PartsNear
import SFT.Perturbation.PiecesNumbers
import SFT.Perturbation.CollarExistsSame

/-!
# Arbitrary parts of the buildings near `p` are visibly near parts of `p`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and §18.3.

Let `X` be a chart at a building `p` whose trivial cylinders are orbit cylinders. `piecesVisiblyNear` treats the parts of a partition of the buildings `Ψ(x)`, `x` near the centre. Here the parts are arbitrary, so two of them may have components in common. Nothing is assumed on `∂̄_J̃` of `Ψ(x)`.

* `PartChart.VisiblyNear`: a part of `Ψ(x)` agrees up to the depth `ℓ` with a member of the chart at the part `P` of `p`.
* `eventually_link`: the points `[s]`, `s` near `s₀`, lie on the component of `[s₀]`.
* **`partsVisiblyNear`**: every part `S` with one floor of `Ψ(x)`, `x` near the centre, is visibly near a part `P` of the cover, and has the numbers of `P`; for finitely many given points `s` of the surface at the centre, `[s]` lies in `S` if and only if `s` lies over `P`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  [CompactSpace Q] [HasProperEmbedding E Q] {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ}

/-- **Points near `s₀` give points on the same component.** Every point `s₀` off the punctures and the nodal points has a neighbourhood `V`, inside a given one, such that for `x` near the centre `V` lies in the domain, and `[s]`, `[s₀]` lie on the same component of `Ψ(x)` for all `s ∈ V`. -/
theorem eventually_link {s₀ : (NodedSurface.sigma X.Y).S} (h₀ : s₀ ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) {V₀ : Set (NodedSurface.sigma X.Y).S} (hV₀ : V₀ ∈ 𝓝 s₀) :
    ∃ V ⊆ V₀, IsOpen V ∧ s₀ ∈ V ∧ ∀ᶠ x in 𝓝 X.center, V ⊆ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) ∧ ∀ s ∈ V, X.pr x s ∈ connectedComponent (X.pr x s₀) := by
  have hS : IsClosed (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) := (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).isClosed
  have : LocallyCompactSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyCompactSpace E2 _
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (inter_mem hV₀ (hS.isOpen_compl.mem_nhds h₀))
  have h1 : s₀ ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  have h2 : connectedComponentIn (interior K) s₀ ⊆ K := (connectedComponentIn_subset _ _).trans interior_subset
  refine ⟨connectedComponentIn (interior K) s₀, h2.trans (hKs.trans inter_subset_left), isOpen_interior.connectedComponentIn, mem_connectedComponentIn h1, ?_⟩
  filter_upwards [Perturbation.eventually_injOn_pr (X := X) (K := K) ⟨hKc, fun x hx => (hKs hx).2⟩] with x h3
  refine ⟨h2.trans h3.1, fun s hs => ?_⟩
  refine (isPreconnected_connectedComponentIn.image (X.pr x) fun y hy => ?_).subset_connectedComponent ⟨s₀, mem_connectedComponentIn h1, rfl⟩ ⟨s, hs, rfl⟩
  exact (MultiDisks.continuousAt_proj (X.𝓕.agrees_parO x) (h3.1 (h2 hy))).continuousWithinAt

variable {Φ : Building.Iso p (X.glued X.center X.center_mem)}

/-- **The part `S` of `Ψ(x)` is visibly near `P`**: it agrees up to the depth `ℓ` with a member of `X_c` with parameter in `U`, by an identification which is near the inclusion `ε` of `P` for the test. -/
def PartChart.VisiblyNear (c : PartChart Φ) {x : X.Sp 0} (hx : x ∈ X.O) {S : Set (X.glued x hx).dom.S} {l m : ℕ} (hS : (X.glued x hx).data.IsPart S l m) (ℓ : ℝ) : Prop :=
  ∃ (r : c.Xc.Sp 0) (hr : r ∈ c.Xc.O) (e : (c.Xc.glued r hr).dom.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).dom), r ∈ c.U ∧
    BuildingData.AgreesAlong e (c.Xc.glued r hr).data ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).data (ChartData.hidden r ℓ) ∧
    ∀ j, ∀ z ∈ c.𝒩.C () j, ∃ s ∈ c.𝒩.V () j, (X.glued x hx).dom.incl hS.clopen (e.φ (c.Xc.pr r z)) = X.pr x s

/-- **All parts of the buildings near `p` are visibly near parts of `p`.** Let the trivial cylinders of `p` be holomorphic. For every chart at `p`, every cover by parts with charts, neighbourhoods and tests, every depth `ℓ` and every finite set `F` of points off the punctures and nodal points: for `x` near the centre every part `S` of `Ψ(x)` with one floor agrees up to the depth `ℓ` with a member of the chart at a part `P` of `p`, by an identification which is near the inclusion.
`S` has the area, the Euler characteristic and the number of marked points of `P`; if `S` contains the marked points of the sphere, then so does `P`; and for `s ∈ F` the point `[s]` lies in `S` if and only if `s` lies over `P`. -/
theorem partsVisiblyNear (hcyl : p.CylHolomorphic) {a : BClass H} (𝒞 : PartCover Φ a) (ℓ : ℝ) {F : Set (NodedSurface.sigma X.Y).S} (hF : F.Finite) (hF' : ∀ s ∈ F, s ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) :
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ∀ (S : Set (X.glued x hx).dom.S) (m : ℕ) (hS : (X.glued x hx).data.IsPart S m m),
      ∃ i, ((X.glued x hx).data.sphereMark ⊆ S → p.data.sphereMark ⊆ (𝒞.P i).W) ∧ (∀ s ∈ F, X.pr x s ∈ S ↔ s ∈ partSet Φ (𝒞.P i)) ∧ (𝒞.partChart i).VisiblyNear hx hS ℓ ∧
        ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).data.partInv univ = (𝒞.P i).y.data.partInv univ := by
  have := 𝒞.fin
  have := hF.to_subtype
  choose K hKc hKi hKV using fun i => exists_test_nhds Φ (𝒞.P i) (𝒞.Φc i) (𝒞.𝒩 i)
  have h1 : ∀ i, ∃ V : (NodedSurface.sigma X.Y).S → Set (NodedSurface.sigma X.Y).S, (∀ z, V z ∈ 𝓝 z) ∧ ((𝒞.P i).h ≤ p.data.top → ∀ A : PieceFam (partBase_isBuilding Φ), (∀ z ∈ (partBase Φ).punct ∪ (NodedSurface.sigma X.Y).nodalPts, (A.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z) →
      ∀ᶠ p' in 𝓝 A.center, ∀ hq : IsPieceAt A.𝓕 A.L A.β (partSet Φ (𝒞.P i)) (𝒞.P i).l (𝒞.P i).h p', 𝒞.HasVisibleMember i A hq ℓ (K i)) := fun i => by
    by_cases hh : (𝒞.P i).h ≤ p.data.top
    · obtain ⟨V, hV, h⟩ := 𝒞.exists_visible_member hcyl i hh ℓ (fun j z hz => hKi i j ⟨z, hz, rfl⟩) (hKc i) fun j s hs => (hKV i j hs).2
      exact ⟨V, hV, fun _ => h⟩
    · exact ⟨fun _ => univ, fun _ => univ_mem, fun h => absurd h hh⟩
  choose V hV hvis using h1
  obtain ⟨Va, hVa, harea⟩ := exists_areas_near (δ := δ) (partBase_isBuilding Φ)
  obtain ⟨A, hA⟩ := exists_pieceFam (partBase_isBuilding Φ) X.hβ (U := fun z => (⋂ i, V i z) ∩ Va z) fun z => inter_mem (iInter_mem.2 fun i => hV i z) (hVa z)
  have h2 := harea A.𝓕 (fun z hz => (hA z hz).trans inter_subset_right) A.L A.hβ A.h₀
  have h3 : ∀ᶠ p' in 𝓝 A.center, ∀ i, (𝒞.P i).h ≤ p.data.top → ∀ hq : IsPieceAt A.𝓕 A.L A.β (partSet Φ (𝒞.P i)) (𝒞.P i).l (𝒞.P i).h p', 𝒞.HasVisibleMember i A hq ℓ (K i) := eventually_all.2 fun i => by
    by_cases hh : (𝒞.P i).h ≤ p.data.top
    · exact (hvis i hh A fun z hz => (hA z hz).trans (inter_subset_left.trans (iInter_subset _ i))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hh
  let A' : Perturbation.CenterFam δ := ⟨X.I, X.Y, partBase Φ, partBase_isBuilding Φ, A.N, A.L, A.P, A.F, A.𝓕, A.v₀, A.h₀, A.β, A.hβ⟩
  have h5 : ∀ᶠ p' in 𝓝 A.center, ∀ s ∈ F, s ∈ MultiDisks.dom A.𝓕.𝔅.𝒟 (gluePar p'.1) :=
    (Perturbation.CenterFam.visible_center (A := A') (K := F) ⟨hF.isCompact, fun s hs h => hF' s hs (h.imp_left fun h => punct_partBase Φ ▸ h)⟩).mono fun p' h s hs => (h s hs).1
  -- the given points
  choose V' _ hV'o hV'm hV' using fun s : F => eventually_link (hF' s.1 s.2) univ_mem
  obtain ⟨Θ, hΘ⟩ := exists_baseIso Φ
  let KT : (Σ i, Fin ((𝒞.𝒩 i).m ())) ⊕ F → Set (NodedSurface.sigma X.Y).S := Sum.elim (fun t => K t.1 t.2) fun s => {s.1}
  let VT : (Σ i, Fin ((𝒞.𝒩 i).m ())) ⊕ F → Set (NodedSurface.sigma X.Y).S := Sum.elim (fun t => (𝒞.𝒩 t.1).V () t.2) V'
  have hT : IsTests Θ KT VT :=
    { isCompact := by rintro (t | s); exacts [hKc t.1 t.2, isCompact_singleton]
      off := by rintro (t | s); exacts [disjoint_left.2 fun s hs h => (hKV t.1 t.2 hs).2 (.inr h), disjoint_singleton_left.2 fun h => hF' s.1 s.2 (.inr h)]
      isOpen := by rintro (t | s); exacts [(𝒞.𝒩 t.1).isOpen () t.2, hV'o s]
      mem := by
        rintro (t | s) y hy
        · exact (hKV t.1 t.2 (hΘ y ▸ hy)).1
        · have h4 : Θ.φ.φ y = s.1 := hy
          rw [hΘ] at h4
          exact h4 ▸ hV'm s }
  filter_upwards [A.tgt.exists_near_member X.hβ X.h₀ Θ ((h2.and h3).and h5) hT, eventually_all.2 hV'] with x hx hxF hxO S m hS
  obtain ⟨p', ⟨⟨k1, k2⟩, k3⟩, hp', e, hpass⟩ := hx (ChartData.isMember hxO)
  obtain ⟨i, i1, hh, hq, -, Ψ, hΨ⟩ := 𝒞.exists_index hp' (k1 hp') e hS
  have hbij : ∀ ζ, e.φ.φ ζ ∈ MultiDisks.proj A.𝓕.𝔅.𝒟 (gluePar p'.1) (A.𝓕.agrees_parO p') '' (partSet Φ (𝒞.P i) ∩ MultiDisks.dom A.𝓕.𝔅.𝒟 (gluePar p'.1)) ↔ ζ ∈ S := fun ζ => by
    have a1 := hp'.bld.dom.range_incl hq.isPart.clopen
    have a2 := (X.glued x hxO).dom.range_incl hS.clopen
    constructor
    · intro h
      obtain ⟨y, hy⟩ := a1.superset h
      have a3 := hΨ (Ψ.φ.φ.symm y)
      rw [show Ψ.φ.φ (Ψ.φ.φ.symm y) = y from Ψ.φ.φ.apply_symm_apply y, hy] at a3
      rw [e.φ.φ.injective a3]
      exact a2.subset ⟨_, rfl⟩
    · intro h
      obtain ⟨y, rfl⟩ := a2.superset h
      exact (Iff.of_eq (congrArg (· ∈ _) (hΨ y))).1 (a1.subset ⟨_, rfl⟩)
  refine ⟨i, i1, fun s hs => ?_, ?_, (Building.partInv_iso Ψ le_rfl (δ.δ 0).pos isClopen_univ).trans (partInv_isPieceAt _ hp' (k1 hp') hq)⟩
  · obtain ⟨s', b1, b2, b3⟩ := hpass (.inr ⟨s, hs⟩) s rfl
    have a1 : X.pr x s ∈ S ↔ X.pr x s' ∈ S := by
      have a2 := (hxF ⟨s, hs⟩).2 s' b1
      exact ⟨fun h => hS.clopen.connectedComponent_subset h a2, fun h => hS.clopen.connectedComponent_subset h (connectedComponent_eq a2 ▸ mem_connectedComponent)⟩
    refine a1.trans ((hbij (X.pr x s')).symm.trans ?_)
    refine (Iff.of_eq (congrArg (· ∈ _) b3)).trans (mem_image_proj_iff _ (isRange_partSet Φ (𝒞.P i)).clopen hq.isPart.clopen (k3 s hs))
  obtain ⟨r, hr, e₂, hrU, hag, hC⟩ := k2 i hh hq
  refine ⟨r, hr, e₂.trans Ψ.symm.φ, hrU, (hag.trans (Ψ.symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅)).mono (union_subset subset_rfl fun _ h => h.elim), fun j z hz => ?_⟩
  obtain ⟨y, hy, hyz⟩ := hC j z hz
  obtain ⟨s, hs, -, hsy⟩ := hpass (.inl ⟨i, j⟩) y hy
  refine ⟨s, hs, e.φ.injective ?_⟩
  refine Eq.trans ?_ hsy.symm
  refine (hΨ _).symm.trans (Eq.trans ?_ hyz)
  exact congrArg _ (Ψ.φ.φ.apply_symm_apply _)

end SFT
