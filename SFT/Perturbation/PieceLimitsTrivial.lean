import SFT.Perturbation.PieceLimitsTransition
import SFT.Building.FacesArea
import SFT.Building.FacesInvariants
import SFT.Building.FiltrationSlab
import SFT.Building.PartTransitionNat

/-!
# Parts which consist of trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 2.4, Definition 3.1 and Lecture 8.4.

A part of a building which consists of trivial cylinders has area `0`, and every component has `2g - 2 + #(special points) = 0`. If a part has area `0` and contains another component, then the sum of the numbers `2g - 2 + #` over its components is at least `1`.
Area and this sum do not change under gluing.

* **`BuildingData.IsBuilding.trivial_iff_of_partInv_eq`**: two parts of buildings with the same area, Euler characteristic and number of marked points consist both, or both not, of trivial cylinders only.
* `partInv_glueBuilding`, `exists_areas_near`: corresponding parts of the building at the centre and of the members of a family near the centre have the same invariants.
* **`trivial_iff_glued`**: so a part of a glued building consists of trivial cylinders only if and only if the part of the building at the centre from which it is glued does.
* `ChartData.trivial_iff_glued`: the same for a chart.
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
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n}

/-! ## 1. The invariants of a part decide -/

section Inv

variable [CompactSpace Q] {X X' : NodedSurface} {B : BuildingData H X} {B' : BuildingData H X'} {κ κ' : ℕ} {δ₁ δ₁' : OrbitsStar H → ℝ}

/-- **A part whose area, Euler characteristic and number of marked points are `0` consists of trivial cylinders**, and conversely. -/
theorem BuildingData.IsBuilding.trivial_iff (hB : B.IsBuilding κ δ₁) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ₁ o) {V : Set X.S} (hV : IsClopen V) : (∀ x ∈ V, B.IsTrivialCyl x) ↔ B.partInv V = 0 := by
  refine ⟨fun h => hB.partInv_trivial hκ hδ hV h, fun h x hx => ?_⟩
  by_contra ht
  have h1 := hB.one_le_of_partArea_eq_zero hκ hδ hV (congrArg Prod.fst h) hx ht
  have h2 : B.partEuler V = 0 := congrArg (fun t => t.2.1) h
  have h3 : B.partMarks V = 0 := congrArg (fun t => t.2.2) h
  rw [h2, h3] at h1
  norm_num at h1

/-- **Parts with the same invariants** consist both, or both not, of trivial cylinders only. -/
theorem BuildingData.IsBuilding.trivial_iff_of_partInv_eq (hB : B.IsBuilding κ δ₁) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ₁ o) (hB' : B'.IsBuilding κ' δ₁') (hκ' : 3 ≤ κ') (hδ' : ∀ o, 0 < δ₁' o)
    {V : Set X.S} (hV : IsClopen V) {V' : Set X'.S} (hV' : IsClopen V') (h : B'.partInv V' = B.partInv V) : (∀ x ∈ V', B'.IsTrivialCyl x) ↔ ∀ x ∈ V, B.IsTrivialCyl x := by
  rw [hB.trivial_iff hκ hδ hV, hB'.trivial_iff hκ' hδ' hV', h]

end Inv

/-! ## 2. Open and closed sets of a glued surface -/

section Clopen

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {𝒟 : MultiDisks Y} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))
  {W : Set (NodedSurface.sigma Y).S} {W' : Set (𝒟.glued a hk).S}

/-- **The two points of a glued nodal pair** lie both in `W`, or both not, if `W` comes from a subset of the glued surface. -/
theorem mem_iff_of_glued_node (hW : IsClopen W) (h : ∀ y ∈ 𝒟.dom a, 𝒟.proj a hk y ∈ W' ↔ y ∈ W) {z z' : (NodedSurface.sigma Y).S} (hz : s(z, z') ∈ (NodedSurface.sigma Y).nodes) (h0 : a.at' z ≠ 0) : z ∈ W ↔ z' ∈ W := by
  obtain ⟨c, y, rfl, rfl⟩ := mem_nodes_sigma.1 hz
  rw [MultiPar.at_mk] at h0
  obtain ⟨p, q, hr⟩ := exists_relAt (𝒟 := 𝒟 c) h0
  have hd : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ 𝒟.dom a := hr.mem_dom
  have hd' : (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∈ 𝒟.dom a := hr.symm.mem_dom
  have e : 𝒟.proj a hk ⟨c, p⟩ = 𝒟.proj a hk ⟨c, q⟩ := (MultiDisks.proj_eq_iff hk hd hd').2 (.inr ⟨c, y, p, q, rfl, rfl, hr⟩)
  have disc : ∀ (x : General.nodalPts (Y c)) (p : (Y c).S), p ∈ (𝒟 c).disk x 1 → ((⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ W ↔ (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ W) := fun x p hp => by
    have h1 := disk_subset_cdisk (𝒟 := 𝒟 c) x 1 hp
    refine ⟨fun h2 => ?_, nodal_mem_of_disc hW h1⟩
    by_contra h3
    exact nodal_mem_of_disc (𝒟 := 𝒟) hW.compl h1 h3 h2
  exact (disc y p hr.2.1).trans (((h _ hd).symm.trans (Iff.of_eq (congrArg (· ∈ W') e))).trans ((h _ hd').trans (disc (partner y) q hr.2.2.1).symm))

/-- **Open and closed subsets of the glued surface come from open and closed subsets of `S`.** -/
theorem exists_clopen_lift (hW' : IsClopen W') : ∃ W : Set (NodedSurface.sigma Y).S, IsClopen W ∧ ∀ y ∈ 𝒟.dom a, 𝒟.proj a hk y ∈ W' ↔ y ∈ W := by
  have h1 : ∀ c, IsClopen {t : (𝒟 c).Glued (a c) | (⟨c, t⟩ : (𝒟.glued a hk).S) ∈ W'} := fun c => hW'.preimage continuous_sigmaMk
  choose W₀ h2 h3 using fun c => SmallDiskStructure.exists_lift (h1 c)
  refine ⟨{y | y.2 ∈ W₀ y.1}, ⟨isClosed_sigma_iff.2 fun c => (h2 c).1, isOpen_sigma_iff.2 fun c => (h2 c).2⟩, ?_⟩
  rintro ⟨c, y⟩ hy
  exact (h3 c y hy).symm

/-- Every component of `S` contains points of `S°`. -/
theorem exists_mem_dom (a : MultiPar Y) (y : (NodedSurface.sigma Y).S) : ∃ q ∈ 𝒟.dom a, ∀ V : Set (NodedSurface.sigma Y).S, IsClopen V → (q ∈ V ↔ y ∈ V) := by
  by_cases hy : y ∈ 𝒟.dom a
  · exact ⟨y, hy, fun _ _ => Iff.rfl⟩
  obtain ⟨c, y⟩ := y
  have h1 : ¬ ∀ x : General.nodalPts (Y c), (a c).at' x ≠ 0 → y ∉ (𝒟 c).cdisk x ‖(a c).at' x‖ := hy
  push Not at h1
  obtain ⟨x, h0, hx⟩ := h1
  have hx1 := SmallDiskStructure.cdisk_mono ((a c).norm_lt x).le hx
  obtain ⟨p, q, hr⟩ := exists_relAt (𝒟 := 𝒟 c) h0
  have hp1 := disk_subset_cdisk (𝒟 := 𝒟 c) x 1 hr.2.1
  have key : ∀ {s t : (Y c).S}, s ∈ (𝒟 c).cdisk x 1 → t ∈ (𝒟 c).cdisk x 1 → ∀ V : Set (NodedSurface.sigma Y).S, IsClopen V → (⟨c, s⟩ : (NodedSurface.sigma Y).S) ∈ V → (⟨c, t⟩ : (NodedSurface.sigma Y).S) ∈ V := fun {s t} hs ht V hV h => by
    by_contra h2
    exact nodal_mem_of_disc (𝒟 := 𝒟) hV.compl ht h2 (nodal_mem_of_disc (𝒟 := 𝒟) hV hs h)
  exact ⟨⟨c, p⟩, hr.mem_dom, fun V hV => ⟨key hp1 hx1 V hV, key hx1 hp1 V hV⟩⟩

end Clopen

/-! ## 3. Glued buildings -/

section Glued

variable {J : H.CompatibleJ} {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}

/-- **The invariants of a part `W'` of the glued data** are those of the part `W` from which it is glued. -/
theorem partInv_glueBuilding {𝔅 : BuildingDisks B} {L : BaseLoops B N} {β : ℝ → ℝ} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x : (GSp δ hB N) 0}
    (ha : SameAreas hk H B.u (glueBuilding β 𝔅 L hk x).u) {W : Set (NodedSurface.sigma Y).S} (hW : IsClopen W) {W' : Set (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S} (hW' : IsClopen W')
    (h : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y ∈ W' ↔ y ∈ W) : (glueBuilding β 𝔅 L hk x).partInv W' = B.partInv W := by
  have hc := 𝔅.free_subset_core (gluePar x)
  have hi := MultiDisks.injOn_core (𝒟 := 𝔅.𝒟) (a := gluePar x) hk
  have key : ∀ A : Set (NodedSurface.sigma Y).S, A ⊆ B.neg ∪ B.mark ∪ B.pos → (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' A ∩ W').ncard = (A ∩ W).ncard := fun A hA => by
    have h1 : MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' A ∩ W' = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' (A ∩ W) := by
      ext ζ
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h2⟩
        exact ⟨y, ⟨hy, (h y (MultiDisks.core_subset_dom (hc (hA hy)))).1 h2⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h2⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, (h y (MultiDisks.core_subset_dom (hc (hA hy)))).2 h2⟩
    rw [h1]
    exact (hi.mono fun y hy => hc (hA hy.1)).ncard_image
  refine Prod.ext (ha W' W hW' hW h) (Prod.ext ?_ ?_)
  · change nodalEuler _ W' - (((MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' B.neg) ∪ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' B.pos)) ∩ W').ncard = _
    rw [← image_union, key _ (union_subset (fun y hy => Or.inl (Or.inl hy)) fun y hy => Or.inr hy)]
    exact congrArg (· - (((B.neg ∪ B.pos) ∩ W).ncard : ℤ)) (nodalEuler_glued hk hW hW' h fun z z' hz h0 => mem_iff_of_glued_node hk hW h hz h0)
  · exact key _ fun y hy => Or.inl (Or.inr hy)

/-- **Trivial cylinders in glued data**: a part of a glued building consists of trivial cylinders only if and only if the part of the building at the centre from which it is glued does. -/
theorem trivial_iff_glued [CompactSpace Q] {𝔅 : BuildingDisks B} {L : BaseLoops B N} {β : ℝ → ℝ} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x : (GSp δ hB N) 0}
    (hb : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ) (ha : SameAreas hk H B.u (glueBuilding β 𝔅 L hk x).u) {W : Set (NodedSurface.sigma Y).S} (hW : IsClopen W)
    {W' : Set (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S} (hW' : IsClopen W') (h : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y ∈ W' ↔ y ∈ W) :
    (∀ ζ ∈ W', (glueBuilding β 𝔅 L hk x).IsTrivialCyl ζ) ↔ ∀ y ∈ W, B.IsTrivialCyl y :=
  hB.trivial_iff_of_partInv_eq le_rfl (δ.δ 0).pos hb le_rfl (δ.δ 0).pos hW hW' (partInv_glueBuilding hk ha hW hW' h)

/-- The same for the members of a chart. -/
theorem ChartData.trivial_iff_glued [CompactSpace Q] {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (X.glued p hp).data.u) {W : Set (NodedSurface.sigma X.Y).S} (hW : IsClopen W)
    {W' : Set (X.glued p hp).dom.S} (hW' : IsClopen W') (h : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), X.pr p y ∈ W' ↔ y ∈ W) : (∀ ζ ∈ W', (X.glued p hp).data.IsTrivialCyl ζ) ↔ ∀ y ∈ W, X.B.IsTrivialCyl y :=
  SFT.trivial_iff_glued (X.𝓕.agrees_parO p) (ChartData.isBuilding hp) ha hW hW' h

/-- `SameAreas` depends only on the values of the map off a finite set, and on the gluing parameter. -/
theorem SameAreas.congr {𝒟 : MultiDisks Y} {a a' : MultiPar Y} (e : a = a') {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c)) {u : (NodedSurface.sigma Y).S → Q}
    {v : (𝒟.glued a hk).S → Q} {v' : (𝒟.glued a' hk).S → Q} {N : Set (NodedSurface.sigma Y).S} (hN : N.Finite) (h : ∀ q ∈ 𝒟.dom a', q ∉ N → v (𝒟.proj a hk q) = v' (𝒟.proj a' hk q)) (hv : SameAreas hk H u v) : SameAreas hk H u v' := by
  subst e
  refine fun C' C hC' hC hCC => Eq.trans ?_ (hv C' C hC' hC hCC)
  have hN' : (𝒟.proj a hk '' N).Finite := hN.image _
  have key : ∀ ζ ∉ 𝒟.proj a hk '' N, v' ζ = v ζ := fun ζ hζ => by
    obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk ζ
    exact (h q hq fun hqN => hζ ⟨q, hqN, rfl⟩).symm
  refine surfaceIntegral_congr hN' fun ζ hζ => ?_
  have h1 : v' =ᶠ[𝓝 ζ] v := by
    filter_upwards [hN'.isClosed.isOpen_compl.mem_nhds hζ] with ζ' h2 using key ζ' h2
  by_cases h2 : ζ ∈ C'
  · rw [indicator_of_mem h2, indicator_of_mem h2, pullOm_congr h1]
  · rw [indicator_of_notMem h2, indicator_of_notMem h2]

/-- **The areas of the parts of the members near the centre**, for families with small discs. -/
theorem exists_areas_near [CompactSpace Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    ∃ V : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, V z ∈ 𝓝 z) ∧
      ∀ {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) (_ : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z)
        {N : ℕ} (L : BaseLoops B N) {β : ℝ → ℝ} (_ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (_ : IsCenter 𝓕.𝔅 L v₀),
        ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), IsMember 𝓕 L β p → SameAreas (𝓕.agrees_parO p) H B.u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).u := by
  obtain ⟨V, hV, h⟩ := exists_integral_glueBuilding hB
  refine ⟨V, hV, fun {P F} 𝓕 h𝔅 {N} L {β} hβ {v₀} h₀ => ?_⟩
  obtain ⟨R⟩ := nonempty_targetProj L
  have hv : v₀ ∈ tgtSet 𝓕.𝔅 L hB (range L.emb) := fun y hy => ⟨B.u y, (congrArg Prod.snd (h₀.1 y hy)).symm⟩
  have h1 := eventually_tgtDom (hβ := hβ) (𝔅 := 𝓕.𝔅) (R := R) (hB := hB) hv (h 𝓕.𝔅 h𝔅 L R hβ (v₀ := v₀) fun y hy => congrArg Prod.snd (h₀.1 y hy))
  have hc : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => p.1) (𝓕.pZero N hB v₀) := continuous_fst.continuousAt
  have h2 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O := eventually_all.2 fun c =>
    (𝓕.tendsto_famPar (hB := hB) v₀ c).eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem)
  have h3 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, PreservesOrientation (Y c) ((𝓕.S.G c).𝔡.j (p.2 c)) := eventually_all.2 fun c => by
    have h4 := eventually_preservesOrientation (X := Y c) ((𝓕.S.G c).𝔡.smooth 0 (𝓕.S.G c).𝔡.zero_mem) (𝓕.S.G c).𝔡.j_zero
    have h5 : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => p.2 c) (𝓕.pZero N hB v₀) := ((continuous_apply c).comp continuous_snd).continuousAt
    exact h5.eventually h4
  filter_upwards [hc.eventually h1, h2, h3] with p a1 a2 a3 hp
  have hr : ∀ m, 0 ≤ p.1.1 m := hp.dom.2
  obtain ⟨b1, b2⟩ := a1 hr
  have hk := 𝓕.agrees_parO p
  have b3 := b2 (fun m => by rw [tgt_r]; exact hr m) (tgt_tgt hk b1) hk (fun c => by rw [𝓕.parO_snd (a2 c)]; exact a3 c) fun z hz => 𝓕.agrees_free (𝓕.parO p) hz
  refine SameAreas.congr (gluePar_tgt p.1) hk hB.finite_punct (fun q hq hqp => ?_) b3
  obtain ⟨s, hs⟩ := hp.value (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) hk q) fun h => hqp ((((isShape_withAngles 𝓕.𝔅 p.1.2.2).proj_mem_glue_punct hk (admissible_withAngles hp.dom) (𝓕.𝔅.free_subset_core _) hq).1 h))
  have b4 : glueAt β 𝓕.𝔅 L hk (tgt hβ 𝓕.𝔅 R hB p.1) q = glueAt β 𝓕.𝔅 L hk p.1 q := by
    refine (glueAt_tgt hk b1.1 hq hqp).trans (Prod.ext rfl ?_)
    change R.toFun _ = _
    change L.emb s = (glueAt β 𝓕.𝔅 L hk p.1 q).2 at hs
    rw [← hs, R.apply_emb]
  exact (glueQ_eq hk ((congrArg Prod.snd b4).trans hs.symm)).trans (glueQ_eq hk hs.symm).symm

end Glued

end SFT
