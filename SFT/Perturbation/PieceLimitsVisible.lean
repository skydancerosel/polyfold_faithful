import SFT.Perturbation.PieceLimitsAssembly
import SFT.Perturbation.DecompositionFamily
import SFT.Perturbation.PlainNear

/-!
# The pieces of the buildings near `p` are visibly near the parts of `p`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 2.4, 12.3 and 13; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 7 and 8; blueprint for the consistent perturbations, D1.10.

Let `p` be a building whose trivial cylinders are holomorphic, `X` a chart at `p`, and `x` near its centre.

* `PieceFam hB`: a natural family at a building, with exactly one additional point on every trivial cylinder, loops, a cut-off function and a centre, into which there are transitions; **`exists_pieceFam`**: there are such families with arbitrarily small discs.
* **`PartCover.exists_visible_member`**: the points of a member of such a family over a part `P_i` agree up to the depth `ℓ` with a member of the chart `X_i`, by an identification which is near the inclusion on the compact sets of the test.
* **`piecesVisiblyNear`** (D1.10, first part): every piece of `Ψ(x)` agrees up to the depth `ℓ` with a member of a chart at a part of `p`, compatibly with the inclusions; every piece of `p` lies in the part of exactly one piece of `Ψ(x)`.
  Nothing is assumed about the necks at depths `> ℓ`: `Ψ(x)` is an arbitrary member of the chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Natural families for the pieces -/

/-- **A natural family for the pieces**: exactly one additional point lies on every trivial cylinder; the loops depend on the orbits only; there are transitions into the family. -/
structure PieceFam {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) where
  P : Set (NodedSurface.sigma Y).S
  F : Set (NodedSurface.sigma Y).S
  𝓕 : BuildingFamily B P F
  ρ : ℝ
  nat : 𝓕.IsNat ρ
  one : OneOnCyl B P
  finite : P.Finite
  disj : Disjoint P B.special
  stable : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)
  N : ℕ
  L : BaseLoops B N
  loops : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z'
  R : TargetProj L
  β : ℝ → ℝ
  hβ : IsCutoff β
  v₀ : (ZSp δ hB N) 0
  h₀ : IsCenter 𝓕.𝔅 L v₀
  tgt : FamTarget 𝓕 L hβ v₀

/-- The centre. -/
abbrev PieceFam.center {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} (A : PieceFam hB) : (A.𝓕.PSp A.N hB) 0 := A.𝓕.pZero A.N hB A.v₀

/-- **There are such families at every building**, with discs in given neighbourhoods. -/
theorem exists_pieceFam [CompactSpace Q] {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) {U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hU : ∀ z, U z ∈ 𝓝 z) :
    ∃ A : PieceFam hB, ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (A.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z := by
  obtain ⟨A, -, hA⟩ := exists_anchors hB
  obtain ⟨P', h1, -, h3, h4, h5⟩ := exists_oneOnCyl hB (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet)
  obtain ⟨𝓕', ρ, k1, k2, k3⟩ := exists_famTarget hB A hA P' (fun z hz => ⟨fun i hi => disjoint_left.1 h1 (Finset.mem_coe.2 hz) (.inr (mem_iUnion.2 ⟨i, hi⟩)), h5 z hz⟩) h3 hU
  obtain ⟨N, L, hL⟩ := exists_baseLoops_orbit hB
  obtain ⟨R⟩ := nonempty_targetProj L
  obtain ⟨v₀, h₀⟩ := exists_center 𝓕'.𝔅 L hB
  obtain ⟨T⟩ := k3 L hβ h₀
  exact ⟨⟨P', _, 𝓕', ρ, k1, h4, P'.finite_toSet, h1.mono_right subset_union_left, h3, N, L, hL, R, β, hβ, v₀, h₀, T⟩, k2⟩

/-! ## 2. The points over a part -/

section Part

variable [CompactSpace Q] [HasProperEmbedding E Q] {K' : Type} [PartKeys δ K'] {a : K'} {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} (𝒞 : PartCover Φ a)

/-- **The points over the part `P_i` agree up to the depth `ℓ` with a member of the chart `X_i`** with parameter in `U_i`; the identification maps `[z]`, `z ∈ C_j`, to a point `[y]` with `y ∈ K_j`. -/
def PartCover.HasVisibleMember (i : 𝒞.ι) (A : PieceFam (partBase_isBuilding Φ)) {p' : (A.𝓕.PSp A.N (partBase_isBuilding Φ)) 0} (hq : IsPieceAt A.𝓕 A.L A.β (partSet Φ (𝒞.P i)) (𝒞.P i).l (𝒞.P i).h p') (ℓ : ℝ) (K : Fin ((𝒞.𝒩 i).m ()) → Set (NodedSurface.sigma X.Y).S) : Prop :=
  ∃ (r : (𝒞.Xc i).Sp 0) (hr : r ∈ (𝒞.Xc i).O) (e : ((𝒞.Xc i).glued r hr).dom.Iso ((MultiDisks.glued A.𝓕.𝔅.𝒟 (gluePar p'.1) (A.𝓕.agrees_parO p')).clopen hq.isPart.clopen)), r ∈ 𝒞.U i ∧
    AgreesAlong e ((𝒞.Xc i).glued r hr).data ((glueBuilding A.β A.𝓕.𝔅 A.L (A.𝓕.agrees_parO p') p'.1).restrict hq.isPart.clopen (floorIndex p'.1.1 (𝒞.P i).l) (floorIndex p'.1.1 (𝒞.P i).h)) (ChartData.hidden r ℓ) ∧
    ∀ j, ∀ z ∈ (𝒞.𝒩 i).C () j, ∃ y ∈ K j, (MultiDisks.glued A.𝓕.𝔅.𝒟 (gluePar p'.1) (A.𝓕.agrees_parO p')).incl hq.isPart.clopen (e.φ ((𝒞.Xc i).pr r z)) = A.𝓕.prP p' y

/-- **The points over a part agree with a member of the chart at the part.** Let `N_j` be neighbourhoods of the images of the sets `C_j` of the test. For all families with small discs and all parameters near the centre, the points over the part `P_i` agree, up to the depth `ℓ`, with a member of the chart `X_i` with parameter in `U_i`;
the identification maps `[z]`, `z ∈ C_j`, to a point `[y]` with `y ∈ N_j`. -/
theorem PartCover.exists_visible_member (hcyl : p.CylHolomorphic) (i : 𝒞.ι) (hh : (𝒞.P i).h ≤ p.data.top) (ℓ : ℝ) {K : Fin ((𝒞.𝒩 i).m ()) → Set (NodedSurface.sigma X.Y).S} (hK : ∀ j, ∀ z ∈ (𝒞.𝒩 i).C () j, partIncl Φ (𝒞.P i) (𝒞.Φc i) z ∈ interior (K j))
    (hKc : ∀ j, IsCompact (K j)) (hKn : ∀ j, ∀ s ∈ K j, s ∉ (partBase Φ).punct ∪ (NodedSurface.sigma X.Y).nodalPts) :
    ∃ V : (NodedSurface.sigma X.Y).S → Set (NodedSurface.sigma X.Y).S, (∀ z, V z ∈ 𝓝 z) ∧ ∀ A : PieceFam (partBase_isBuilding Φ), (∀ z ∈ (partBase Φ).punct ∪ (NodedSurface.sigma X.Y).nodalPts, (A.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z) →
      ∀ᶠ p' in 𝓝 A.center, ∀ hq : IsPieceAt A.𝓕 A.L A.β (partSet Φ (𝒞.P i)) (𝒞.P i).l (𝒞.P i).h p', 𝒞.HasVisibleMember i A hq ℓ K := by
  have D := isDrop_partIncl Φ (𝒞.P i) (𝒞.Φc i)
  obtain ⟨V, hV, key⟩ := exists_piece_near (δ := δ) (partBase_isBuilding Φ) (partBase_isBuilding (𝒞.Φc i)) (isRange_partSet Φ (𝒞.P i)) hh D fun q z _ _ h => isOrbitCyl_partBase Φ hcyl q z h
  refine ⟨V, hV, fun A hA => ?_⟩
  obtain ⟨𝓕', L', v₀', -, -, -, hv', f, -, -, hg⟩ := key A.𝓕 A.nat A.one A.finite A.disj A.stable hA A.L A.loops A.R A.hβ A.h₀
  obtain ⟨Θ, hΘ⟩ := exists_baseIso (𝒞.Φc i)
  have hT : IsTests Θ.symm ((𝒞.𝒩 i).C ()) fun j => partIncl Φ (𝒞.P i) (𝒞.Φc i) ⁻¹' interior (K j) :=
    { isCompact := (𝒞.𝒩 i).compact ()
      off := fun j => disjoint_left.2 fun z hz h => (𝒞.𝒩 i).off () j z hz (.inr h)
      isOpen := fun j => isOpen_interior.preimage D.emb.emb.continuous
      mem := fun j y hy => by
        have h1 : Θ.symm.φ.φ y = y := by
          have h2 := Θ.φ.φ.symm_apply_apply y
          rwa [show Θ.φ.φ y = y from hΘ y] at h2
        exact hK j y (h1 ▸ hy) }
  obtain ⟨ℓ₂, h3⟩ := exists_near_member A.hβ hv' (𝒞.Xc i) Θ.symm (𝒞.mem_U i) ℓ hT
  obtain ⟨g, hgt, hgA⟩ := hg ℓ₂ (Nat.cast_nonneg _)
  let A' : Perturbation.CenterFam δ := ⟨X.I, X.Y, partBase Φ, partBase_isBuilding Φ, A.N, A.L, A.P, A.F, A.𝓕, A.v₀, A.h₀, A.β, A.hβ⟩
  have hdom : ∀ᶠ p' in 𝓝 A.center, ∀ j, ∀ s ∈ K j, s ∈ MultiDisks.dom A.𝓕.𝔅.𝒟 (gluePar p'.1) :=
    eventually_all.2 fun j => (Perturbation.CenterFam.visible_center (A := A') (K := K j) ⟨hKc j, hKn j⟩).mono fun p' h s hs => (h s hs).1
  have h4 := eventually_nhdsWithin_iff.1 (hgA.and ((hgt.eventually h3).and ((hgt.fst_nhds).eventually (((isOpen_glueOpen (partBase_isBuilding (𝒞.Φc i))).mem_nhds (mem_glueDom_of_zero (hB := partBase_isBuilding (𝒞.Φc i)) rfl rfl).1)))))
  filter_upwards [h4, hdom] with p' h5 h6 hq
  obtain ⟨h7, h8, h9⟩ := h5 hq.nonneg
  obtain ⟨⟨b1, b2, b3, b4⟩, -, -⟩ := h7 hq
  obtain ⟨e₂, he₂, he₂'⟩ := b4 hq.isPart.clopen
  have hm : IsMember 𝓕' L' A.β (g p') := ⟨⟨h9, b1⟩, b3, b2⟩
  obtain ⟨r, hrU, hr, e₃, h10, h11⟩ := h8 hm
  refine ⟨r, hr, e₃.symm.φ.trans e₂, hrU, ?_, fun j z hz => ?_⟩
  · refine ((e₃.symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅).trans he₂).mono ?_
    rintro ζ (h | h)
    · exact h.elim
    · have h12 := h10 _ h
      rwa [show e₃.φ.φ (e₃.symm.φ.φ ζ) = ζ from e₃.φ.φ.apply_symm_apply ζ] at h12
  · obtain ⟨y, hy, hyd, hyz⟩ := h11 j z hz
    have h12 : partIncl Φ (𝒞.P i) (𝒞.Φc i) y ∈ K j := interior_subset hy
    refine ⟨_, h12, ?_⟩
    have h13 : e₃.symm.φ.φ ((𝒞.Xc i).pr r z) = 𝓕'.prP (g p') y := by
      rw [show (𝒞.Xc i).pr r z = e₃.φ.φ (𝓕'.prP (g p') y) from hyz.symm]
      exact e₃.φ.φ.symm_apply_apply _
    change (MultiDisks.glued A.𝓕.𝔅.𝒟 (gluePar p'.1) (A.𝓕.agrees_parO p')).incl hq.isPart.clopen (e₂.φ (e₃.symm.φ.φ ((𝒞.Xc i).pr r z))) = _
    rw [h13]
    exact he₂' y hyd (h6 j _ h12)

end Part

/-! ## 3. The images of the test sets -/

section Sets

variable {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (P : PartData p) {Xc : ChartData δ} (Φc : Building.Iso P.y (Xc.glued Xc.center Xc.center_mem))

/-- The punctures of `partBase Φ` are the punctures of the chart. -/
theorem punct_partBase : (partBase Φ).punct = X.B.punct := by
  obtain ⟨Θ, -⟩ := exists_baseIso Φ
  have h1 := (readIso Φ).rel
  exact h1.punct

/-- **The inclusion of a part maps points which are neither punctures nor nodal points to such points.** -/
theorem partIncl_notMem {z : (NodedSurface.sigma Xc.Y).S} (hz : z ∉ Xc.B.punct ∪ (NodedSurface.sigma Xc.Y).nodalPts) : partIncl Φ P Φc z ∉ (partBase Φ).punct ∪ (NodedSurface.sigma X.Y).nodalPts := by
  have D := isDrop_partIncl Φ P Φc
  have h0 : partIncl Φ P Φc z ∉ (partBase Φ).punct := fun h => hz (.inl (punct_partBase Φc ▸ partIncl_mem Φ P Φc h))
  rintro (h | ⟨q, hq, hzq⟩)
  · exact h0 h
  · obtain ⟨s, rfl⟩ := Sym2.mem_iff_exists.1 hzq
    rcases (partBase_isBuilding Φ).floor_node _ _ hq with h1 | h1 | h1
    · have h1 : (partBase Φ).IsNode (partIncl Φ P Φc z) s := ⟨hq, h1⟩
      obtain ⟨z', rfl⟩ := D.node_mem (isRange_partSet Φ P) z s h1
      exact hz (.inr ⟨_, ((D.node z z').2 h1).1, Sym2.mem_mk_left _ _⟩)
    · exact h0 (.inl (.inr ⟨_, h1⟩))
    · exact h0 (.inr (.inr ⟨_, h1⟩))

/-- **Compact neighbourhoods of the images of the test sets**, inside the given neighbourhoods and off the punctures and the nodal points. -/
theorem exists_test_nhds (𝒩 : PartTest Φ P Φc) (j : Fin (𝒩.m ())) : ∃ K, IsCompact K ∧ partIncl Φ P Φc '' 𝒩.C () j ⊆ interior K ∧ K ⊆ 𝒩.V () j ∩ ((partBase Φ).punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ := by
  have D := isDrop_partIncl Φ P Φc
  have hS : IsClosed ((partBase Φ).punct ∪ (NodedSurface.sigma X.Y).nodalPts) := ((partBase_isBuilding Φ).finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).isClosed
  have : LocallyCompactSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyCompactSpace E2 _
  refine exists_compact_between ((𝒩.compact () j).image D.emb.emb.continuous) ((𝒩.isOpen () j).inter hS.isOpen_compl) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨𝒩.mem () j z hz _ ((partRel_iff Φ P Φc _ _).2 rfl), partIncl_notMem Φ P Φc (𝒩.off () j z hz)⟩

end Sets

/-! ## 4. The theorem -/

/-- The members of a full chart near the centre have the keys of the centre. -/
theorem ChartData.IsFull.eventually_mem [CompactSpace Q] [HasProperEmbedding E Q] {K' : Type} [DataKeys δ K'] {a : K'} {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} (hX : X.IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (hp : DataKeys.Mem a p) :
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, DataKeys.Mem a (X.glued x hx) := by
  obtain ⟨Φ', -⟩ := X.exists_isoCenter
  exact (hX.eventually_class_mem (DataKeys.isClopen_memSet (δ := δ) a).2 ((DataKeys.mem_memSet a _).2 ((hp.iso Φ).iso Φ'.symm))).mono fun x h hx => (DataKeys.mem_memSet a _).1 (h hx)

/-- **Visible convergence of the pieces with their inclusions** (D1.10, first part). Let the trivial cylinders of `p` be holomorphic. For every chart at `p`, every cover by parts with charts, neighbourhoods and tests, and every depth `ℓ`: for `x` near the centre every piece of `Ψ(x)` agrees up to the depth `ℓ` with a member of the chart at a part of `p`, by an identification which is near the inclusion;
every piece of `p` lies in the part of exactly one piece of `Ψ(x)`. -/
theorem piecesVisiblyNear [CompactSpace Q] [HasProperEmbedding E Q] {K' : Type} [PartKeys δ K'] (p : Building H 3 (δ.δ 0).δ) (a : K') : PiecesVisiblyNear p a := by
  intro hpa hcyl X Φ hX 𝒞 ℓ
  have := 𝒞.fin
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
  obtain ⟨Θ, hΘ⟩ := exists_baseIso Φ
  have hT : IsTests Θ (T := Σ i, Fin ((𝒞.𝒩 i).m ())) (fun t => K t.1 t.2) fun t => (𝒞.𝒩 t.1).V () t.2 :=
    { isCompact := fun t => hKc t.1 t.2
      off := fun t => disjoint_left.2 fun s hs h => (hKV t.1 t.2 hs).2 (.inr h)
      isOpen := fun t => (𝒞.𝒩 t.1).isOpen () t.2
      mem := fun t s hs => (hKV t.1 t.2 (hΘ s ▸ hs)).1 }
  filter_upwards [A.tgt.exists_near_member X.hβ X.h₀ Θ (h2.and h3) hT, hX.eventually_mem Φ hpa] with x hx hxa hxO
  obtain ⟨p', ⟨k1, k2⟩, hp', e, hpass⟩ := hx (ChartData.isMember hxO)
  obtain ⟨i, h4, h5⟩ := 𝒞.exists_pieceParts hpa hp' (k1 hp') (α := X.glued x hxO) (hxa hxO) e
  refine ⟨i, fun c => ?_, h5⟩
  obtain ⟨hs, hq, hh, -, Ψ, hΨ⟩ := h4 c
  refine ⟨?_, hs⟩
  obtain ⟨r, hr, e₂, hrU, hag, hC⟩ := k2 (i c) hh hq
  refine ⟨r, hr, e₂.trans Ψ.symm.φ, hrU, (hag.trans (Ψ.symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅)).mono (union_subset subset_rfl fun _ h => h.elim), fun j z hz => ?_⟩
  obtain ⟨y, hy, hyz⟩ := hC j z hz
  obtain ⟨s, hs, -, hsy⟩ := hpass ⟨i c, j⟩ y hy
  refine ⟨s, hs, e.φ.injective ?_⟩
  refine Eq.trans ?_ hsy.symm
  refine (hΨ _).symm.trans (Eq.trans ?_ hyz)
  exact congrArg _ (Ψ.φ.φ.apply_symm_apply _)

end SFT
