import SFT.Perturbation.ProductPositionGerm
import SFT.Perturbation.InductionClasses
import SFT.Building.RegularizingCharts

/-!
# The piece of a variation of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.4 and 9.3, §18.3.

* `BuildingData.exists_glueIso_shift`: two glued data with one floor and the same parameters are isomorphic over `[y] ↦ [y]`, if the maps are equal up to a shift in `ℝ`.
* `BuildingData.Agree.exists_glued_part_proj`: the part of a glued building which comes from a part `C` is isomorphic to the glued building of `C`, over `[e(y)] ↦ [y]`.
* `Building.exists_floorPiece`: a connected part with one floor is a piece.
* **`PreChart.Part.isPieceAt_retr`**: for a point `p` of the chart at a building with `r = 0`, the point `X'.retr (res p)` of the chart at the part belongs to the corresponding part of `Ψ(p)`. The part need not be connected; if it is, then the corresponding part is a connected piece (`IsPieceAt.exists_connPiece`).
* **`PieceSystem.exists_germ`**, `PieceSystem.exists_eq_piece`: this holds for the variations `var u`, `varb_b u` near `0`, and for `u = 0` all pieces occur.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. Glued data with the same parameters -/

/-- **Two glued data with the same parameters, whose maps agree up to a shift**, are isomorphic by `[q] ↦ [q]`, and if one is a building, then so is the other. -/
theorem BuildingData.exists_glueIso_shift [T2Space Q] {I : Type} [Finite I] {Y : I → NodalSurface 0} {κ : ℕ} {δ' : OrbitsStar H → ℝ} (hδ : ∀ o, 0 ≤ δ' o) (D : BuildingData H (NodedSurface.sigma Y))
    {A A' : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → Set (E2 × E2)} (eA : A = A') (hD : ({ D with angle := A } : BuildingData H (NodedSurface.sigma Y)).IsShape) (𝒟 : MultiDisks Y)
    {m m' : MultiPar Y} (em : m = m') {r r' : Fin D.top → ℝ} (er : r = r') (ha : ({ D with angle := A } : BuildingData H (NodedSurface.sigma Y)).Admissible m r)
    (hc : D.neg ∪ D.mark ∪ D.pos ⊆ 𝒟.core m)
    {k k' : ∀ c, AlmostComplexStructure E2 (Y c).S} (ek : k = k') (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (hk' : ∀ c, (𝒟 c).AgreesOn (k' c))
    {a : (𝒟.glued m hk).S → ℝ} {u : (𝒟.glued m hk).S → Q} {a' : (𝒟.glued m' hk').S → ℝ} {u' : (𝒟.glued m' hk').S → Q} (c : ℝ)
    (h : ∀ q ∈ 𝒟.dom m, q ∉ D.punct → a (𝒟.proj m hk q) = a' (𝒟.proj m' hk' q) + c ∧ u (𝒟.proj m hk q) = u' (𝒟.proj m' hk' q))
    (hb : (({ D with angle := A' } : BuildingData H (NodedSurface.sigma Y)).glue 𝒟 m' r' hk' a' u').IsBuilding κ δ') :
    ∃ hb' : (({ D with angle := A } : BuildingData H (NodedSurface.sigma Y)).glue 𝒟 m r hk a u).IsBuilding κ δ', ∃ Θ : Building.Iso (⟨_, _, hb'⟩ : Building H κ δ') ⟨_, _, hb⟩, ∀ q, Θ.φ.φ (𝒟.proj m hk q) = 𝒟.proj m' hk' q := by
  subst eA em er ek
  set D₁ : BuildingData H (NodedSurface.sigma Y) := { D with angle := A }
  have hr : (D₁.glue 𝒟 m r hk a' u').Rel (D₁.glue 𝒟 m r hk a u) := by
    have key : ∀ x ∉ (D₁.glue 𝒟 m r hk a' u').punct, a x = a' x + c ∧ u x = u' x := fun x hx => by
      obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk x
      refine h q hq fun hp => hx ?_
      rw [hD.glue_punct hk ha hc]
      exact ⟨q, ⟨hp, hq⟩, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun x hx => (key x hx).2, fun _ => c, fun x hx => (key x hx).1⟩
  have hb' := hb.congr hδ hr rfl rfl
  exact ⟨hb', Building.Iso.ofRel (NodedSurface.Iso.refl _) (by rw [BuildingData.pull_refl]; exact hr.symm), fun _ => rfl⟩

/-! ## 2. The part of the glued building -/

namespace BuildingData.Agree

variable {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {N l : ℕ}
  {δ : WeightSequence J} (hA : BuildingData.Agree e C B l) {hC : C.IsBuilding 3 (δ.δ 0).δ} {hB : B.IsBuilding 3 (δ.δ 0).δ} (htop : C.top + l ≤ B.top) (hR : C.IsRestr B e)
  {𝔅' : BuildingDisks C} {𝔅 : BuildingDisks B} {L' : BaseLoops C N} {L : BaseLoops B N} {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S} {k : ∀ c, AlmostComplexStructure E2 (Y c).S}
include hA

/-- **The part of the glued building which comes from `C`** (as in `exists_glued_part`), with the isomorphism to the glued building of `C`: it is `[e(y)] ↦ [y]`. -/
theorem exists_glued_part_proj [T2Space Q] {β : ℝ → ℝ} (hβ : IsCutoff β) (hD : DiscRestr 𝔅' 𝔅 e) (hL : LoopRestr L' L e) (hk' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k' c)) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
    {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (hg : GlueEmb e 𝔅'.𝒟 𝔅.𝒟 (gluePar (hA.resG hC hB htop hR x)) (gluePar x) k' k) (h0 : Uncut C l x.1)
    (hb : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ) (hb' : (glueBuilding β 𝔅' L' hk' (hA.resG hC hB htop hR x)).IsBuilding 3 (δ.δ 0).δ)
    (hv : ∀ ζ ∉ (glueBuilding β 𝔅 L hk x).punct, (glueMap β 𝔅 L hk x ζ).2 ∈ range L.emb) {t : ℕ} (ht : floorIndex x.1 (l + C.top) = t) :
    ∃ hp : (glueBuilding β 𝔅 L hk x).IsPart (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' (range e ∩ MultiDisks.dom 𝔅.𝒟 (gluePar x))) (floorIndex x.1 l) t,
      ∃ Φ : Building.Iso ((⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ).restrict le_rfl (δ.δ 0).pos hp) (⟨_, _, hb'⟩ : Building H 3 (δ.δ 0).δ), ∀ y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar (hA.resG hC hB htop hR x)),
        ∀ ζ, (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).incl hp.clopen ζ = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (e y) → Φ.φ.φ ζ = MultiDisks.proj 𝔅'.𝒟 (gluePar (hA.resG hC hB htop hR x)) hk' y := by
  subst ht
  set x' := hA.resG hC hB htop hR x with hx'
  set G := glueBuilding β 𝔅 L hk x with hGdef
  set G' := glueBuilding β 𝔅' L' hk' x' with hG'def
  have hxd : x' ∈ glueDom hC := hA.resG_mem_glueDom htop hR hx
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hg.exists_emb hk' hk
  have hs := isShape_withAngles 𝔅 x.2.2
  have hs' := isShape_withAngles 𝔅' x'.2.2
  have ha := admissible_withAngles (𝔅 := 𝔅) hx
  have ha' := admissible_withAngles (𝔅 := 𝔅') hxd
  have hed : ∀ y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), e y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := fun y hy => (hg.mem_dom_iff y).2 hy
  have hfl : ∀ ζ, G.floor (ψ ζ) = G'.floor ζ + floorIndex x.1 l := fun ζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    rw [h2 y hy]
    refine (glueBuilding_floor hk hx (hed y hy)).trans (Eq.trans ?_ (congrArg (· + floorIndex x.1 l) (glueBuilding_floor hk' hxd hy)).symm)
    rw [hA.floor]
    exact floorIndex_shift htop (r := x.1) (r' := x'.1) (fun _ => rfl) (hC.floor_le y)
  have hpos : ∀ ζ, ψ ζ ∈ G.posAll ↔ ζ ∈ G'.posAll := fun ζ => by
    have e1 : G.posAll = _ := hs.glue_posAll hk ha (𝔅.free_subset_core _)
    have e2 : G'.posAll = _ := hs'.glue_posAll hk' ha' (𝔅'.free_subset_core _)
    rw [e1, e2]
    exact hg.image_iff hk' hk h2 (fun z hz => hs.punct_subset_core (𝔅.free_subset_core _) ⟨Or.inl hz.1, hz.2⟩) inter_subset_right (fun y => and_congr (hA.pos y) (hg.mem_dom_iff y)) ζ
  have hneg : ∀ ζ, ψ ζ ∈ G.negAll ↔ ζ ∈ G'.negAll := fun ζ => by
    have e1 : G.negAll = _ := hs.glue_negAll hk ha (𝔅.free_subset_core _)
    have e2 : G'.negAll = _ := hs'.glue_negAll hk' ha' (𝔅'.free_subset_core _)
    rw [e1, e2]
    exact hg.image_iff hk' hk h2 (fun z hz => hs.punct_subset_core (𝔅.free_subset_core _) ⟨Or.inr hz.1, hz.2⟩) inter_subset_right (fun y => and_congr (hA.neg y) (hg.mem_dom_iff y)) ζ
  have hpu : ∀ ζ, ψ ζ ∈ G.punct ↔ ζ ∈ G'.punct := fun ζ => or_congr (hpos ζ) (hneg ζ)
  -- the maps
  have hw : ∀ ζ ∉ G'.punct, glueMap β 𝔅' L' hk' x' ζ = glueMap β 𝔅 L hk x (ψ ζ) := fun ζ hζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    rw [h2 y hy]
    refine hA.glueMap_resG htop hR hβ hD hL hk' hk hg h0 hy fun h => hζ ?_
    have e2 : G'.punct = _ := glueBuilding_punct hk' hxd
    rw [e2]; exact ⟨y, ⟨h, hy⟩, rfl⟩
  have hu : ∀ ζ ∉ G'.punct, G'.u ζ = G.u (ψ ζ) := fun ζ hζ => by
    obtain ⟨q, hq⟩ := hv (ψ ζ) fun h => hζ ((hpu ζ).1 h)
    have e1 : glueQ β 𝔅 L hk x (ψ ζ) = q := glueQ_eq hk hq.symm
    have e2 : glueQ β 𝔅' L' hk' x' ζ = q := glueQ_eq hk' (by rw [hw ζ hζ, hL.emb]; exact hq.symm)
    exact e2.trans e1.symm
  -- the glued data of `C` with the maps of `G` also at the punctures
  let D : BuildingData H (MultiDisks.glued 𝔅'.𝒟 (gluePar x') hk') := { G' with a := fun ζ => G.a (ψ ζ), u := fun ζ => G.u (ψ ζ) }
  have hrel : G'.Rel D := ⟨rfl, rfl, rfl, rfl, rfl, fun ζ hζ => (hu ζ hζ).symm, 0, fun ζ hζ => ((congrArg Prod.fst (hw ζ hζ)).symm).trans (add_zero _).symm⟩
  have hDb : D.IsBuilding 3 (δ.δ 0).δ := hb'.congr (fun o => ((δ.δ 0).pos o).le) hrel rfl rfl
  have hag : BuildingData.Agree ψ D G (floorIndex x.1 l) := by
    refine ⟨h1, hfl, h4, ?_, ?_, fun ζ => (hpos ζ).trans (by rw [hrel.posAll]), fun ζ => (hneg ζ).trans (by rw [hrel.negAll]), ?_, fun _ => rfl, fun _ => rfl, ?_⟩
    · intro ζ ξ hξ
      obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
      rw [h2 y hy] at hξ
      obtain ⟨z, z', h6, h7, h8, rfl⟩ := (MultiDisks.mem_nodes_glued hk).1 hξ.1
      obtain ⟨hz, hz'⟩ := mem_core_of_nodes (𝒟 := 𝔅.𝒟) h6 h7
      obtain rfl := MultiDisks.eq_of_proj_eq hk hz (hed y hy) h8
      refine (h3 z' (MultiDisks.core_subset_dom hz')).2 ?_
      rcases hB.floor_node _ _ h6 with h9 | h9 | h9
      · exact hA.node_mem y z' ⟨h6, h9⟩
      · exact absurd ((hs.glue_isIface hk ha (a' := G.a) (u' := G.u)).2 ⟨e y, z', h9, h7, rfl, rfl⟩).2 (fun h => Nat.succ_ne_self _ (h.symm.trans hξ.2.symm))
      · exact absurd ((hs.glue_isIface hk ha (a' := G.a) (u' := G.u)).2 ⟨z', e y, h9, ((gluePar x).at_eq_of_mem_nodes h6).symm.trans h7, rfl, rfl⟩).2 (fun h => Nat.succ_ne_self _ (h.symm.trans hξ.2))
    · intro ζ
      exact hg.image_iff hk' hk h2 (fun z hz => 𝔅.free_subset_core _ (Or.inl (Or.inr hz))) (fun z hz => MultiDisks.core_subset_dom (𝔅'.free_subset_core _ (Or.inl (Or.inr hz)))) hA.mark ζ
    · intro ζ
      obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
      rw [h2 y hy]
      exact (hs'.glue_orbit hk' (𝔅'.free_subset_core _) hy).trans ((hA.orbit y).trans (hs.glue_orbit hk (𝔅.free_subset_core _) (hed y hy)).symm)
    · intro ζ ζ'
      ext w
      have key : ∀ (z z' : (NodedSurface.sigma Y').S) (hz : C.IsIface z z'), angleOf δ 𝔅' hC x'.2.2 z z' = Prod.map (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e z) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e z') ⁻¹' angleOf δ 𝔅 hB x.2.2 (e z) (e z') := fun z z' hz =>
        hR.angleOf_resZ hC hB hD 0 x.2.2 ⟨(z, z'), hz⟩ ((hA.isIface_iff z z').2 hz) rfl
      constructor
      · rintro ⟨z, z', h6, h7, rfl, rfl, w, h8, rfl⟩
        obtain ⟨hz, hz'⟩ := mem_core_of_nodes (𝒟 := 𝔅'.𝒟) h6.1 h7
        have hz := MultiDisks.core_subset_dom hz
        have hz' := MultiDisks.core_subset_dom hz'
        have h9 : w ∈ angleOf δ 𝔅' hC x'.2.2 z z' := h8
        rw [key z z' h6] at h9
        refine ⟨e z, e z', (hA.isIface_iff z z').2 h6, ((hg.par z h6.mem_nodalPts.1).symm).trans h7, (h2 z hz).symm, (h2 z' hz').symm, _, h9, ?_⟩
        exact Prod.ext (h5 z hz w.1).symm (h5 z' hz' w.2).symm
      · rintro ⟨p, p', h6, h7, h8, h9, v, h10, h11⟩
        obtain ⟨z, hz, rfl⟩ := MultiDisks.exists_rep hk' ζ
        obtain ⟨z', hz', rfl⟩ := MultiDisks.exists_rep hk' ζ'
        obtain ⟨hp, hp'⟩ := mem_core_of_nodes (𝒟 := 𝔅.𝒟) h6.1 h7
        obtain rfl := MultiDisks.eq_of_proj_eq hk hp (hed z hz) (h8.trans (h2 z hz))
        obtain rfl := MultiDisks.eq_of_proj_eq hk hp' (hed z' hz') (h9.trans (h2 z' hz'))
        have h12 : C.IsIface z z' := (hA.isIface_iff z z').1 h6
        obtain ⟨w₁, w₂⟩ := w
        obtain ⟨w₁, rfl⟩ := (MultiDisks.D_bijective hk' hz).2 w₁
        obtain ⟨w₂, rfl⟩ := (MultiDisks.D_bijective hk' hz').2 w₂
        have h13 := (MultiDisks.D_bijective hk (hed z hz)).1 ((congrArg Prod.fst h11).trans (h5 z hz w₁))
        have h14 := (MultiDisks.D_bijective hk (hed z' hz')).1 ((congrArg Prod.snd h11).trans (h5 z' hz' w₂))
        refine ⟨z, z', h12, (hg.par z h12.mem_nodalPts.1).trans h7, rfl, rfl, (w₁, w₂), ?_, rfl⟩
        change (w₁, w₂) ∈ angleOf δ 𝔅' hC x'.2.2 z z'
        rw [key z z' h12]
        have h15 : v = (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e z w₁, tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e z' w₂) := Prod.ext h13 h14
        have h16 : v ∈ angleOf δ 𝔅 hB x.2.2 (e z) (e z') := h10
        rw [h15] at h16
        exact h16
  have hrange : range ψ = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' (range e ∩ MultiDisks.dom 𝔅.𝒟 (gluePar x)) := by
    ext ξ
    obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ξ
    refine (h3 p hp).trans ⟨fun h => ⟨p, ⟨h, hp⟩, rfl⟩, ?_⟩
    rintro ⟨q, ⟨h6, h7⟩, h8⟩
    exact (h3 p hp).1 (h8 ▸ (h3 q h7).2 h6)
  have htp : floorIndex x.1 l + D.top = floorIndex x.1 (l + C.top) := by
    rw [add_comm l]
    exact (add_comm _ _).trans (floorIndex_shift htop (r := x.1) (r' := x'.1) (fun _ => rfl) le_rfl).symm
  have hpart := hag.isPart hDb hb
  rw [hrange, htp] at hpart
  refine ⟨hpart, ?_⟩
  let αD : Building H 3 (δ.δ 0).δ := ⟨_, D, hDb⟩
  let αG : Building H 3 (δ.δ 0).δ := ⟨_, G, hb⟩
  let α' : Building H 3 (δ.δ 0).δ := ⟨_, G', hb'⟩
  have hr : (fun y => (Building.Iso.refl αG).φ.φ (αG.dom.incl hpart.clopen y)) '' univ = range ψ := by
    rw [image_univ]
    exact ((MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).range_incl hpart.clopen).trans hrange.symm
  let i1 : Building.Iso (αG.restrict le_rfl (δ.δ 0).pos hpart) αD := Building.isoOfAgree (β₁ := αG) (β₂ := αG) (α₁ := αG.restrict le_rfl (δ.δ 0).pos hpart) (α₂ := αD) hpart.agree hag (Building.Iso.refl _) hr
  let i2 : Building.Iso αD α' := Building.Iso.ofRel (α := αD) (β := α') (NodedSurface.Iso.refl _) (by rw [BuildingData.pull_refl]; exact hrel.symm)
  refine ⟨i1.trans i2, fun y hy ζ hζ => ?_⟩
  have e1 : ψ (i1.φ.φ ζ) = αG.dom.incl hpart.clopen ζ := Building.isoOfAgree_apply (β₁ := αG) (β₂ := αG) (α₁ := αG.restrict le_rfl (δ.δ 0).pos hpart) (α₂ := αD) hpart.agree hag (Building.Iso.refl _) hr ζ
  exact h1.injective (e1.trans (hζ.trans (h2 y hy).symm))

end BuildingData.Agree

/-! ## 3. Parameters with one floor -/

section OneFloor

variable [T2Space Q] {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y)} {hC : C.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {𝔅 : BuildingDisks C} {L : BaseLoops C N}
  {k k' : ∀ c, AlmostComplexStructure E2 (Y c).S}

omit [T2Space Q] in
/-- The glued map does not depend on the complex structure. -/
theorem glueAt_congr_structure {β : ℝ → ℝ} (hβ : GWMemoir.Neck.IsCutoff β) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (hk' : ∀ c, (𝔅.𝒟 c).AgreesOn (k' c)) (x : (GSp δ hC N) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) :
    glueAt β 𝔅 L hk x y = glueAt β 𝔅 L hk' x y := (glueMap_proj (β := β) (𝔅 := 𝔅) (L := L) hk hβ x hy).trans (glueMap_proj (β := β) (𝔅 := 𝔅) (L := L) hk' hβ x hy).symm

/-- **One floor.** For the same gluing parameters at the nodes and the same complex structures, and glued maps which are equal up to a shift, the glued buildings are isomorphic over `[y] ↦ [y]`. -/
theorem exists_iso_of_shift {β : ℝ → ℝ} (hβ : GWMemoir.Neck.IsCutoff β) (hT : C.top = 0) (ek : k = k') (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (hk' : ∀ c, (𝔅.𝒟 c).AgreesOn (k' c)) {x x' : (GSp δ hC N) 0} (hx : x ∈ glueDom hC) (ha : x'.2.1 = x.2.1) (c : ℝ)
    (h : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), y ∉ C.punct → glueAt β 𝔅 L hk x' y = tShift c (glueAt β 𝔅 L hk x y)) (hv : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), y ∉ C.punct → (glueAt β 𝔅 L hk x y).2 ∈ range L.emb)
    (hb : (glueBuilding β 𝔅 L hk' x').IsBuilding 3 (δ.δ 0).δ) :
    ∃ hb' : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ, ∃ Θ : Building.Iso (⟨_, _, hb'⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb⟩, ∀ y, Θ.φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) = MultiDisks.proj 𝔅.𝒟 (gluePar x') hk' y := by
  have hg : gluePar x' = gluePar x := gluePar_floor hT ha
  have hi := isEmpty_ifacePair hC hT
  have hE : IsEmpty (Fin C.top) := by rw [hT]; infer_instance
  refine BuildingData.exists_glueIso_shift (fun o => ((δ.δ 0).pos o).le) C (A := angleOf δ 𝔅 hC x.2.2) (A' := angleOf δ 𝔅 hC x'.2.2)
    (funext fun z => funext fun z' => ?_) (isShape_withAngles 𝔅 x.2.2) 𝔅.𝒟 hg.symm (funext fun m => hE.elim m) (admissible_withAngles hx)
    ((Set.union_subset_iff.1 (𝔅.free_subset_core _)) |> fun h => Set.union_subset h.1 h.2) ek hk hk' (-c) (fun q hq hqp => ?_) hb
  · ext w
    rw [mem_angleOf, mem_angleOf]
    exact ⟨fun ⟨h, _⟩ => hi.elim ⟨(z, z'), h⟩, fun ⟨h, _⟩ => hi.elim ⟨(z, z'), h⟩⟩
  · have h1 := h q hq hqp
    rw [glueAt_congr_structure hβ hk hk' x' (hg.symm ▸ hq)] at h1
    obtain ⟨s, hs⟩ := hv q hq hqp
    refine ⟨?_, ?_⟩
    · have h2 := congrArg Prod.fst h1
      change (glueAt β 𝔅 L hk x q).1 = (glueAt β 𝔅 L hk' x' q).1 + -c
      rw [h2]
      exact (add_neg_cancel_right _ _).symm
    · exact (glueQ_eq hk hs.symm).trans (glueQ_eq hk' ((congrArg Prod.snd h1).trans hs.symm)).symm

end OneFloor

/-! ## 4. Connected parts are pieces -/

namespace Building

variable [T2Space Q] {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ}

/-- **A connected part with one floor is a piece.** -/
theorem exists_floorPiece {W : Set α.dom.S} {l : ℕ} (hW : α.data.IsPart W l l) (hc : (α.restrict le_rfl (δ.δ 0).pos hW).cls.IsConn) : ∃ c : α.floorPieces, pieceSet c = W ∧ pieceFloor c = l := by
  obtain ⟨x, hx, hxl, hxt⟩ := hW.nontrivial l le_rfl le_rfl
  obtain ⟨c, hxc⟩ := exists_pieceSet hxt
  have hfl : ∀ z ∈ W, α.data.floor z = l := fun z hz => le_antisymm (hW.floor_le z hz) (hW.floor_ge z hz)
  have hA := hW.agree
  have hr := α.dom.range_incl hW.clopen
  have hc0 : pieceFloor c = l := (floor_of_mem_pieceSet hxc).symm.trans hxl
  refine ⟨c, Subset.antisymm (fun z hz => ?_) fun z hz => ?_, hc0⟩
  · refine NodedSurface.mem_of_pieceOf_eq (X := α.data.inner) hW.clopen (fun a b hab ha => ?_) ((hxc : _ = _).trans (hz : _ = _).symm) hx
    exact hW.node a b (BuildingData.mem_inner_nodes.1 hab) ha
  · obtain ⟨x', rfl⟩ := hr.superset hx
    obtain ⟨z', rfl⟩ := hr.superset hz
    have h1 := pieceOf_eq_of_isConn hc x' z'
    have h2 : IsClopen (α.dom.incl hW.clopen ⁻¹' pieceSet c) := (isPart_pieceSet c).clopen.preimage hA.emb.continuous
    refine NodedSurface.mem_of_pieceOf_eq (X := (α.restrict le_rfl (δ.δ 0).pos hW).dom) h2 (fun a b hab ha => ?_) h1 hxc
    have h3 : s(α.dom.incl hW.clopen a, α.dom.incl hW.clopen b) ∈ α.dom.nodes := (hA.nodes a b).2 hab
    exact (isPart_pieceSet c).node _ _ ⟨h3, (hfl _ (hr.subset ⟨a, rfl⟩)).trans (hfl _ (hr.subset ⟨b, rfl⟩)).symm⟩ ha

/-- An isomorphism of a part, as an isomorphism of a piece. -/
theorem exists_iso_floorPiece {W : Set α.dom.S} {l : ℕ} (hW : α.data.IsPart W l l) {c : α.floorPieces} (h : pieceSet c = W) (h' : pieceFloor c = l) {β : Building H 3 (δ.δ 0).δ} (Φ : (α.restrict le_rfl (δ.δ 0).pos hW).Iso β) {P : α.dom.S → β.dom.S → Prop}
    (hP : ∀ ζ, P (α.dom.incl hW.clopen ζ) (Φ.φ.φ ζ)) : ∃ Φ' : (pieceBuilding le_rfl (δ.δ 0).pos c).Iso β, ∀ ζ, P (α.dom.incl (isPart_pieceSet c).clopen ζ) (Φ'.φ.φ ζ) := by
  subst h h'
  exact ⟨Φ, hP⟩

end Building

/-- The buildings of a chart at a connected building are connected. -/
theorem ChartData.isConn_glued [T2Space Q] {δ : WeightSequence J} {X : ChartData δ} (h : (bld X.hB).cls.IsConn) {q : X.Sp 0} (hq : q ∈ X.O) : (ChartData.glued q hq).cls.IsConn := by
  have h1 : (ChartData.glued q hq).cls.1 = (bld X.hB).cls.1 := ChartData.type_glued hq
  rw [BClass.IsConn, h1]
  exact h

/-! ## 5. The restriction of a point of the chart -/

namespace PreChart.Part

variable [T2Space Q] {δ : WeightSequence J} {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
  {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e)
  {β : ℝ → ℝ} {hβ : GWMemoir.Neck.IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ)

/-- The deformation parameters of `p` and of its restriction lie in the domains of the families. -/
structure Good (p : (D.chart S).Sp 0) : Prop where
  par : ∀ c, D.𝓕.famPar p c ∈ (D.𝓕.T.F c).O
  par' : ∀ c, 𝔮.D'.𝓕.famPar (𝔮.res p) c ∈ (𝔮.D'.𝓕.T.F c).O
  dom : ∀ c, p.2 c ∈ (D.𝓕.S.G c).𝔡.V
  dom' : ∀ c, 𝔮.lam p.2 c ∈ (𝔮.D'.𝓕.S.G c).𝔡.V

theorem continuous_res : Continuous 𝔮.res := continuous_of_isScSmooth 𝔮.isScSmooth_res

theorem eventually_good : ∀ᶠ p in 𝓝 (D.chart S).center, 𝔮.Good S p := by
  have h1 : ∀ᶠ p in 𝓝 (D.𝓕.pZero N hB D.v₀), ∀ c, D.𝓕.famPar p c ∈ (D.𝓕.T.F c).O := eventually_all.2 fun c =>
    (D.𝓕.tendsto_famPar (hB := hB) D.v₀ c).eventually ((D.𝓕.T.F c).isOpen_O.mem_nhds (D.𝓕.T.F c).zero_mem)
  have h2 : ∀ᶠ p in 𝓝 (𝔮.D'.𝓕.pZero N hC 𝔮.D'.v₀), ∀ c, 𝔮.D'.𝓕.famPar p c ∈ (𝔮.D'.𝓕.T.F c).O := eventually_all.2 fun c =>
    (𝔮.D'.𝓕.tendsto_famPar (hB := hC) _ c).eventually ((𝔮.D'.𝓕.T.F c).isOpen_O.mem_nhds (𝔮.D'.𝓕.T.F c).zero_mem)
  have h3 : ∀ᶠ p in 𝓝 (D.𝓕.pZero N hB D.v₀), (∀ c, p.2 c ∈ (D.𝓕.S.G c).𝔡.V) ∧ ∀ c, 𝔮.lam p.2 c ∈ (𝔮.D'.𝓕.S.G c).𝔡.V :=
    (continuous_snd.tendsto (D.𝓕.pZero N hB D.v₀)).eventually 𝔮.defr.dom
  have h4 : 𝔮.res (D.𝓕.pZero N hB D.v₀) = 𝔮.D'.𝓕.pZero N hC 𝔮.D'.v₀ := Prod.ext (Prod.ext rfl (Prod.ext rfl 𝔮.restr.center.symm)) (map_zero 𝔮.lam)
  have h5 : Tendsto 𝔮.res (𝓝 (D.𝓕.pZero N hB D.v₀)) (𝓝 (𝔮.D'.𝓕.pZero N hC 𝔮.D'.v₀)) := h4 ▸ 𝔮.continuous_res.tendsto _
  filter_upwards [h1, h5.eventually h2, h3] with p a1 a2 a3
  exact ⟨a1, a2, a3.1, a3.2⟩

variable {S S'}

/-- The values of the glued map of the restriction lie in `ℝ × Q`. -/
theorem glueAt_res_mem {p : (D.chart S).Sp 0} (hp : p ∈ (D.chart S).O) (hr : ∀ m, p.1.1 m = 0) {y : (NodedSurface.sigma Y').S} (hy : y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1)) (hy' : y ∉ C.punct) :
    (glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) 𝔮.D'.agrees_zero (𝔮.res p).1 y).2 ∈ range L.emb := by
  have hd := ChartData.mem_glueDom hp
  have h1 := 𝔮.glueAt_res D.agrees_zero 𝔮.D'.agrees_zero hβ hd hr hy hy'
  refine (congrArg (fun t : Tgt N => t.2 ∈ range L.emb) h1).mpr ?_
  exact ChartData.glueAt_mem_range hp D.agrees_zero (((𝔮.glueEmb hd hr).mem_dom_iff y).2 hy) fun h => hy' ((𝔮.hR.punct y).1 h)

/-- The glued map after the shift. -/
theorem glueAt_toLevel_res (p : (D.chart S).Sp 0) {y : (NodedSurface.sigma Y').S} (hy : y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1)) (hy' : y ∉ C.punct) :
    glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) 𝔮.D'.agrees_zero ((𝔮.D'.chart S').toLevel (𝔮.res p)).1 y =
      tShift ((𝔮.D'.chart S').lam 0 - (𝔮.D'.chart S').level (𝔮.res p) 0) (glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) 𝔮.D'.agrees_zero (𝔮.res p).1 y) :=
  glueAt_zShift hβ 𝔮.top 𝔮.D'.agrees_zero (𝔮.res p).1 (fun i => (𝔮.D'.chart S').lam i - (𝔮.D'.chart S').level (𝔮.res p) i) hy hy'

include 𝔮 in
/-- The constraints on the part are of the first kind. -/
theorem lev_eq_none {y : (NodedSurface.sigma Y').S} (hy : e y ∈ D.K.pts) : (D.K.type (e y)).lev = none := by
  by_contra h2
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h2
  exact 𝔮.not_cyl y ((D.con _ hy).2.2.1.second r hr).1

theorem mem_pts {y : (NodedSurface.sigma Y').S} (hy : y ∈ 𝔮.D'.K.pts) : e y ∈ D.K.pts := by
  have h1 : y ∈ 𝔮.D'.P := 𝔮.D'.pts_eq.symm ▸ Finset.mem_coe.2 hy
  have h2 : e y ∈ D.P := 𝔮.restr.pts.subset h1
  exact Finset.mem_coe.1 (D.pts_eq.symm.subset h2)

/-- The restriction satisfies the constraints after the shift. -/
theorem sat_toLevel_res {p : (D.chart S).Sp 0} (hp : p ∈ (D.chart S).O) : 𝔮.D'.K.Sat (L.restr D.hL 𝔮.hR hC) hC ((𝔮.D'.chart S').toLevel (𝔮.res p)).1.2.2 := by
  intro y hy
  have h1 := ChartData.sat_of_mem hp (e y) (𝔮.mem_pts hy)
  have hy' : y ∉ C.punct := ChartData.notMem_punct (𝔮.D'.chart S') (Or.inr (𝔮.D'.pts_eq.subset hy)) (𝔮.D'.con y hy).1
  have h2 := ChartData.mapOf_toLevel (X := 𝔮.D'.chart S') (𝔮.res p) hy'
  have h3 := 𝔮.mapOf_res p hy'
  rw [𝔮.restr.type y]
  have h4 : (mapOf δ 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) hC ((𝔮.D'.chart S').toLevel (𝔮.res p)).1.2.2 y).2 = (mapOf δ D.𝓕.𝔅 L hB p.1.2.2 (e y)).2 :=
    (congrArg Prod.snd h2).trans ((add_zero _).trans (congrArg Prod.snd h3))
  refine ⟨h4 ▸ h1.1, h4 ▸ h1.2.1, ?_⟩
  unfold ConstraintType.dev
  rw [𝔮.lev_eq_none (𝔮.mem_pts hy)]; rfl

variable (S S')

/-- **The piece of a building near the centre.** Let `p` be a point of the chart with `r = 0` whose restriction lies in the domain of the retraction of the chart of the part, and let `q` be the point of this chart. The points `[e(y)]` are a part of the building `Ψ(p)`, with one floor, and
`[e(y)] ↦ [y]` is an isomorphism of this part with the building `Ψ'(q)`. -/
theorem exists_part_iso {p : (D.chart S).Sp 0} (hp : p ∈ (D.chart S).O) (hr : ∀ m, p.1.1 m = 0) (hg : 𝔮.Good S p) (hU : 𝔮.res p ∈ (𝔮.D'.chart S').retr.U) {q : (𝔮.D'.chart S').Sp 0} (hq : q ∈ (𝔮.D'.chart S').O) (hqe : q = (𝔮.D'.chart S').retr (𝔮.res p)) :
    ∃ (l : ℕ) (hW : (ChartData.glued p hp).data.IsPart (ChartData.pr (X := D.chart S) p '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1))) l l) (Φ : ((ChartData.glued p hp).restrict le_rfl (δ.δ 0).pos hW).Iso (ChartData.glued q hq)),
      ∀ y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1), ∀ ζ, (ChartData.glued p hp).dom.incl hW.clopen ζ = ChartData.pr (X := D.chart S) p (e y) → Φ.φ.φ ζ = ChartData.pr (X := 𝔮.D'.chart S') q y := by
  subst hqe
  set q := (𝔮.D'.chart S').retr (𝔮.res p) with hqd
  have hx : p.1 ∈ glueDom hB := ChartData.mem_glueDom hp
  have h0 := 𝔮.uncut hr
  have hk := D.𝓕.agrees_parO p
  have hk' := 𝔮.D'.𝓕.agrees_parO (𝔮.res p)
  have hkq := 𝔮.D'.𝓕.agrees_parO q
  have hxd : (𝔮.res p).1 ∈ glueDom hC := 𝔮.agree.resG_mem_glueDom 𝔮.htop 𝔮.hR hx
  have hho : ∀ (y : (NodedSurface.sigma Y').S) (v : E2), tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y (((𝔮.D'.𝓕.S.G y.1).𝔡.j (𝔮.D'.𝓕.parO (𝔮.res p) y.1).1.2).J y.2 v) =
      ((D.𝓕.S.G (e y).1).𝔡.j (D.𝓕.parO p (e y).1).1.2).J (e y).2 (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y v) := by
    rintro ⟨c', y⟩ v
    have h1 := 𝔮.defr.hol p.2 hg.dom hg.dom' c' y v
    rw [𝔮.emb.tm_eq, 𝔮.emb.tm_eq]
    have h2 := congrArg (fun s : (NodedSurface.sigma Y).S => ((D.𝓕.S.G s.1).𝔡.j (D.𝓕.parO p s.1).1.2).J s.2 (tf (𝔮.emb.f c').f y v)) (𝔮.emb.spec c' y)
    refine Eq.trans ?_ h2.symm
    simp only
    rw [𝔮.D'.𝓕.parO_snd (hg.par' c'), D.𝓕.parO_snd (hg.par (𝔮.emb.κ c'))]
    exact h1
  have hgE := 𝔮.agree.glueEmb (hC := hC) (k' := fun c => (𝔮.D'.𝓕.S.G c).𝔡.j (𝔮.D'.𝓕.parO (𝔮.res p) c).1.2) (k := fun c => (D.𝓕.S.G c).𝔡.j (D.𝓕.parO p c).1.2) 𝔮.htop 𝔮.hR 𝔮.part' 𝔮.restr.disc hho hx h0
  have hvζ : ∀ ζ ∉ (glueBuilding β D.𝓕.𝔅 L hk p.1).punct, (glueMap β D.𝓕.𝔅 L hk p.1 ζ).2 ∈ range L.emb := fun ζ hζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
    refine ChartData.glueAt_mem_range hp hk hy fun h1 => hζ ?_
    have h2 : (glueBuilding β D.𝓕.𝔅 L hk p.1).punct = _ := glueBuilding_punct (β := β) (L := L) hk hx
    exact h2.superset ⟨y, ⟨h1, hy⟩, rfl⟩
  -- the glued building of the restriction is the one of `q`
  have hdom : gluePar ((𝔮.D'.chart S').toLevel (𝔮.res p)).1 = gluePar (𝔮.res p).1 := gluePar_floor 𝔮.top rfl
  have hpar : 𝔮.D'.𝓕.parO (𝔮.res p) = 𝔮.D'.𝓕.parO q := by
    refine congrArg (fun f => fun c => optO (𝔮.D'.𝓕.T.F c) (f c)) (funext fun c => ?_)
    exact Prod.ext (funext fun z => (glPar_floor (hC := hC) 𝔮.top (x' := q.1) (x := (𝔮.res p).1) rfl _).symm) rfl
  have hshift : ∀ y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1), y ∉ C.punct → glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) 𝔮.D'.agrees_zero q.1 y =
      tShift ((𝔮.D'.chart S').lam 0 - (𝔮.D'.chart S').level (𝔮.res p) 0) (glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) 𝔮.D'.agrees_zero (𝔮.res p).1 y) := fun y hy hy' => by
    refine (ChartData.glueAt_retr (X := 𝔮.D'.chart S') hU (𝔮.sat_toLevel_res hp) 𝔮.D'.agrees_zero (fun w hw hw' => ?_) (hdom.symm ▸ hy) hy').trans (𝔮.glueAt_toLevel_res _ hy hy')
    have h1 := 𝔮.glueAt_toLevel_res (S' := S') p (hdom ▸ hw) hw'
    exact (congrArg (fun t : Tgt N => t.2 ∈ range L.emb) h1).mpr (𝔮.glueAt_res_mem hp hr (hdom ▸ hw) hw')
  have hqg : gluePar q.1 = gluePar (𝔮.res p).1 := gluePar_floor 𝔮.top rfl
  obtain ⟨hb', Θ, hΘ⟩ := exists_iso_of_shift (𝔅 := 𝔮.D'.𝓕.𝔅) (L := L.restr D.hL 𝔮.hR hC) hβ 𝔮.top (congrArg (fun o : 𝔮.D'.𝓕.T.Par => fun c => (𝔮.D'.𝓕.S.G c).𝔡.j (o c).1.2) hpar) hk' hkq hxd (x' := q.1) rfl ((𝔮.D'.chart S').lam 0 - (𝔮.D'.chart S').level (𝔮.res p) 0)
    (fun y hy hy' => (glueAt_congr_structure hβ hk' 𝔮.D'.agrees_zero q.1 (hqg.symm ▸ hy)).trans ((hshift y hy hy').trans (congrArg (tShift _) (glueAt_congr_structure hβ hk' 𝔮.D'.agrees_zero (𝔮.res p).1 hy).symm)))
    (fun y hy hy' => by
      rw [glueAt_congr_structure hβ hk' 𝔮.D'.agrees_zero _ hy]
      exact 𝔮.glueAt_res_mem hp hr hy hy') (ChartData.isBuilding hq)
  have h6 := 𝔮.agree.exists_glued_part_proj (hC := hC) (hB := hB) 𝔮.htop 𝔮.hR hβ 𝔮.restr.disc (L.loopRestr D.hL 𝔮.hR hC) hk' hk hx hgE h0 (ChartData.isBuilding hp) hb' hvζ (t := floorIndex p.1.1 𝔮.i) (congrArg (fun m => floorIndex p.1.1 (𝔮.i + m)) 𝔮.top)
  obtain ⟨hW, Φ, hΦ⟩ := h6
  exact ⟨_, hW, Φ.trans Θ, fun y hy ζ hζ => (congrArg Θ.φ.φ (hΦ y hy ζ hζ)).trans (hΘ y)⟩

/-- **`q` is a part of `p`**: the points `[e(y)]` are a part of the building `Ψ(p)` with one floor, and `[e(y)] ↦ [y]` is an isomorphism of this part with the building `Ψ'(q)`. -/
def IsPieceAt (p : (D.chart S).Sp 0) (q : (𝔮.D'.chart S').Sp 0) : Prop :=
  ∃ (hp : p ∈ (D.chart S).O) (hq : q ∈ (𝔮.D'.chart S').O) (l : ℕ) (hW : (ChartData.glued p hp).data.IsPart (ChartData.pr (X := D.chart S) p '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1))) l l),
    ∃ Φ : ((ChartData.glued p hp).restrict le_rfl (δ.δ 0).pos hW).Iso (ChartData.glued q hq), ∀ ζ, ∀ y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1),
      (ChartData.glued p hp).dom.incl hW.clopen ζ = ChartData.pr (X := D.chart S) p (e y) → Φ.φ.φ ζ = ChartData.pr (X := 𝔮.D'.chart S') q y

/-- **The part of a building near the centre**: `[e(y)] ↦ [y]` is an isomorphism of a part of the building `Ψ(p)` with the building `Ψ'(q)`. The part need not be connected. -/
theorem isPieceAt_retr {p : (D.chart S).Sp 0} (hp : p ∈ (D.chart S).O) (hr : ∀ m, p.1.1 m = 0) (hg : 𝔮.Good S p) (hU : 𝔮.res p ∈ (𝔮.D'.chart S').retr.U) : 𝔮.IsPieceAt S S' p ((𝔮.D'.chart S').retr (𝔮.res p)) := by
  have hq := (𝔮.D'.chart S').retr.apply_mem_retract hU
  obtain ⟨l, hW, Φ, hΦ⟩ := 𝔮.exists_part_iso S S' hp hr hg hU hq rfl
  exact ⟨hp, hq, l, hW, Φ, fun ζ y hy h => hΦ y hy ζ h⟩

/-- **If the building at the centre of the part is connected, then the part is a connected piece** of the building `Ψ(p)`. -/
theorem IsPieceAt.exists_connPiece {p : (D.chart S).Sp 0} {q : (𝔮.D'.chart S').Sp 0} (h : 𝔮.IsPieceAt S S' p q) (hconn : (bld hC).cls.IsConn) (hp : p ∈ (D.chart S).O) :
    ∃ c : (ChartData.glued p hp).floorPieces, Building.pieceSet c = ChartData.pr (X := D.chart S) p '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1)) := by
  obtain ⟨_, hq, l, hW, Φ, -⟩ := h
  have h1 : (ChartData.glued q hq).cls.IsConn := ChartData.isConn_glued hconn hq
  rw [Building.cls_iso Φ le_rfl (δ.δ 0).pos (δ.δ 0).lt] at h1
  obtain ⟨c, h2, -⟩ := Building.exists_floorPiece hW h1
  exact ⟨c, h2⟩

end PreChart.Part

/-! ## 6. All pieces together -/

namespace PieceSystem

variable [T2Space Q] {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R}
  {𝒥 : Type} [Finite 𝒥] (𝔓 : PieceSystem hB 𝒥) (𝔮 : ∀ b, D.Part (𝔓.hC b) (𝔓.e b)) {β : ℝ → ℝ} {hβ : GWMemoir.Neck.IsCutoff β} (S : D.Dom hβ) (S' : ∀ b, (𝔮 b).D'.Dom hβ)

/-- **The variations of a building and of its pieces.** For `u` in a neighbourhood `U` of `0`, `var u` is a point of the chart at the building with `r = 0`, and `varb_b u` the point of the chart at the piece `b` over the corresponding piece of the building `Ψ(var u)`. For `u = 0` all pieces of the
building occur. -/
theorem exists_germ (h : D.v₀ ∈ (ZSp δ hB N).smooth) {W : Set ((D.chart S).Var 0)} (hW : W ∈ 𝓝 0) : ∃ U : Set ((D.chart S).Var 0), IsOpen U ∧ 0 ∈ U ∧ U ⊆ W ∧ U ⊆ (D.chart S).varDom ∧ (∀ b, U ⊆ (𝔮 b).varbDom S (S' b)) ∧
    ∀ u ∈ U, ∀ b, (𝔮 b).IsPieceAt S (S' b) ((D.chart S).var u) ((𝔮 b).varb S (S' b) u) := by
  have h0 := (D.chart S).isOpen_varDom.mem_nhds (D.chart S).zero_mem_varDom
  have h1 : ContinuousAt (D.chart S).var 0 := ((D.chart S).isScSmooth_var h).isSc1.isSc0.continuousOn_base.continuousAt h0
  have h2 : ∀ᶠ u in 𝓝 (0 : (D.chart S).Var 0), ∀ b, u ∈ (𝔮 b).varbDom S (S' b) ∧ (𝔮 b).Good S ((D.chart S).var u) := eventually_all.2 fun b => by
    have h4 : ∀ᶠ u in 𝓝 (0 : (D.chart S).Var 0), u ∈ (𝔮 b).varbDom S (S' b) := ((𝔮 b).isOpen_varbDom S (S' b) h).mem_nhds ((𝔮 b).zero_mem_varbDom S (S' b))
    refine h4.and ?_
    have h3 := h1.tendsto
    rw [(D.chart S).var_zero] at h3
    exact h3.eventually ((𝔮 b).eventually_good S)
  obtain ⟨U, a1, a2, a3⟩ := _root_.eventually_nhds_iff.1 (h2.and (Filter.Eventually.and hW h0))
  exact ⟨U, a2, a3, fun u hu => (a1 u hu).2.1, fun u hu => (a1 u hu).2.2, fun b u hu => ((a1 u hu).1 b).1, fun u hu b =>
    (𝔮 b).isPieceAt_retr S (S' b) ((D.chart S).var_mem (a1 u hu).2.2) ((D.chart S).var_r u) ((a1 u hu).1 b).2 ((a1 u hu).1 b).1.2⟩

/-- At the centre every piece of the building is one of the pieces `b`. -/
theorem exists_eq_piece (c : (ChartData.glued (D.chart S).center (D.chart S).center_mem).floorPieces) :
    ∃ b, ∀ c' : (ChartData.glued (D.chart S).center (D.chart S).center_mem).floorPieces, Building.pieceSet c' = ChartData.pr (X := D.chart S) (D.chart S).center '' (range (𝔓.e b) ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (D.chart S).center.1)) → c' = c := by
  obtain ⟨Φ, hΦ⟩ := (D.chart S).exists_isoCenter
  obtain ⟨y, hy, hyc⟩ := ChartData.exists_pr (X := D.chart S) (D.chart S).center (Building.pieceBase c)
  have h1 : ¬ B.IsTrivialCyl y := fun h => Building.pieceBase_not c (hyc ▸ hΦ y ▸ (Building.isTrivialCyl_iso Φ y).2 h)
  obtain ⟨b, z, rfl⟩ := 𝔓.cover y h1
  refine ⟨b, fun c' hc' => ?_⟩
  by_contra h2
  exact disjoint_left.1 (Building.pieceSet_disjoint h2) (hc'.superset ⟨_, ⟨⟨z, rfl⟩, hy⟩, hyc⟩) rfl

end PieceSystem

/-- The pieces of a building are connected, and those of `Building.exists_pieceSystem` are isomorphic to them. -/
theorem Building.isConn_of_iso_piece [T2Space Q] {δ : WeightSequence J} {α β : Building H 3 (δ.δ 0).δ} {c : α.floorPieces} (g : Iso β (pieceBuilding le_rfl (δ.δ 0).pos c)) : β.cls.IsConn := by
  have h1 := Building.cls_pieceBuilding_isConn c
  rwa [cls_iso g le_rfl (δ.δ 0).pos (δ.δ 0).lt] at h1

/-- The centre of a chart is smooth if its building is of all classes `(3 + m, δ_m)`. -/
theorem ChartData.center_smooth_of_isLevel [T2Space Q] [CompactSpace Q] {δ : WeightSequence J} {X : ChartData δ} (hl : ∀ m, (bld X.hB).IsLevel δ m) : X.v₀ ∈ (ZSp δ X.hB X.N).smooth := by
  refine ((ZSp δ X.hB X.N).mem_smooth_iff).2 fun m => ?_
  obtain ⟨y, hy⟩ := (mem_levelSet_iff _).1 (center_mem_levelSet (hl m))
  refine ⟨y.1.2.2, ?_⟩
  have h1 : X.Sp.toBase m y = X.center := hy
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase] at h1
  exact congrArg (fun p : X.Sp 0 => p.1.2.2) h1

end SFT
