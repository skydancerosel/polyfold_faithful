import SFT.Building.DropCylinderDrop
import SFT.Building.DropCylinderSteps
import SFT.Building.DropCylinderBuilding

/-!
# Removing trivial cylinders, 10: the centre of the universal family is the domain of the building without the dropped floors

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 8.4.

Let `W` be a range of floors of a stable building `B`, let `C` be the building without the dropped floors, with the inclusion `E`, and let `Z` be a connected piece of `W`, that is, the domain is cut only at the nodal pairs which leave `W`. If the additional points on the dropped
trivial cylinders are forgotten, the stabilization of `Z` is a connected piece of the domain of `C`, with the punctures, marked points, nodal points and the other additional points.

* `StabilizesTo.exists_drop`: the stabilization of a surface with a finite number of spheres with at most two special points each, if all other components stay stable.
* `DomainPart.IsPieceOf`: `Z` is a connected piece of `W`. `DomainPart.dropPts`: the additional points which are forgotten.
* **`DomainPart.dropRel_iff`**: two points on kept floors are joined by a chain if and only if they are a node or the ends of a chain of interface pairs.
* **`DomainPart.stabilization_eq`**: the stabilization of `Z` is a piece of the domain of `C`.
* **`DomainPart.exists_centre`**: the germ of the stabilizations near `Z` exists, and the centre of its universal family is a piece of the domain of `C`.
* **`DomainPart.exists_drop_centre`**: the same together with the existence of the building without the dropped floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Relation
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.General.MarkedSurface Polyfold Polyfold.CylinderSobolev SFT.NodedSurface

noncomputable section

namespace SFT

/-! ## 1. Embeddings -/

/-- A holomorphic embedding onto an open set, for connected surfaces and for surfaces with several pieces. -/
theorem isEmb_of_isHolEmb {X Y : NodalSurface 0} {F : X.S → Y.S} (h : IsHolEmb X Y F) : NodedSurface.IsEmb (X := ofNodal Y) (Y := ofNodal X) F where
  emb := h.openEmbedding
  smooth x := (h.hol x).contMDiffAt
  holo x v := congrArg (fun T : E2 →L[ℝ] E2 => T v) (HolMapAt.holo (h.hol x))
  inv x := by
    classical
    obtain ⟨κ, hκ, hs, -⟩ := p1so_exists_holChart X x
    obtain ⟨χ, hχ, c1, c2, c3, c4⟩ := exists_holChart_of_injOn (X := Y) (g := fun z => F (κ.symm z)) κ.open_target
      (fun z hz => h.holInto (HolInto.of_chart hκ analyticAt_id hz)) (fun z hz w hw hzw => κ.symm.injOn hz hw (h.inj hzw))
    have hκχ : ∀ q ∈ κ.source, χ (F q) = κ q := fun q hq => by
      have := c4 (κ q) (κ.map_source hq)
      simpa only [κ.left_inv hq] using this
    let g : Y.S → X.S := fun y => if hy : ∃ z, F z = y then hy.choose else x
    have hg : ∀ z, g (F z) = z := fun z => by
      have hy : ∃ z', F z' = F z := ⟨z, rfl⟩
      exact (dif_pos hy).trans (h.inj hy.choose_spec)
    refine ⟨g, hg, ?_⟩
    have hx : F x ∈ χ.source := by rw [c2]; exact ⟨κ x, κ.map_source hs, congrArg F (κ.left_inv hs)⟩
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => κ.symm (χ y)) (F x) :=
      ContMDiffAt.comp (F x) (hκ.smooth_symm _ (by rw [hκχ x hs]; exact κ.map_source hs)) (hχ.smooth _ hx)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [χ.open_source.mem_nhds hx] with y hy
    rw [c2] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hz' := κ.map_target hz
    change g (F (κ.symm z)) = κ.symm (χ (F (κ.symm z)))
    rw [hg, hκχ _ hz', κ.right_inv hz]

/-- If `F = E ∘ V` and `E`, `F` are embeddings, then `V` is an embedding. -/
theorem NodedSurface.IsEmb.of_comp {X Y Z : NodedSurface} {F : Z.S → X.S} {G : Y.S → X.S} {V : Z.S → Y.S} (hF : NodedSurface.IsEmb (X := X) (Y := Z) F) (hG : NodedSurface.IsEmb (X := X) (Y := Y) G) (h : ∀ z, G (V z) = F z) :
    NodedSurface.IsEmb (X := Y) (Y := Z) V := by
  have he : G ∘ V = F := funext h
  have hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ V := fun z => by
    obtain ⟨g, h1, h2⟩ := hG.inv (V z)
    have h3 : V = g ∘ F := funext fun w => by rw [comp_apply, ← h, h1]
    rw [h3]
    exact ContMDiffAt.comp z (by rw [← h]; exact h2) (hF.smooth z)
  have htm : ∀ z v, tm Y X G (V z) (tm Z Y V z v) = tm Z X F z v := fun z v => by
    have h1 := mfderiv_comp z (hG.mdiff (V z)) ((hsm z).mdifferentiableAt (by simp))
    rw [he] at h1
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h1).symm
  refine ⟨(hG.emb.of_comp_iff V).1 (he ▸ hF.emb), hsm, fun z => ?_, fun z v => hG.tm_injective (V z) ?_⟩
  · obtain ⟨g, h1, h2⟩ := hF.inv z
    refine ⟨g ∘ G, fun w => by rw [comp_apply, h, h1], ?_⟩
    exact ContMDiffAt.comp (V z) (by rw [h]; exact h2) (hG.smooth (V z))
  · rw [hG.holo, htm, htm, hF.holo, h]

/-! ## 2. The stabilization of a surface with several unstable spheres -/

/-- **The stabilization, if the unstable components are known.** `𝒟` is a finite set of spheres with at most two special points each, and every other sphere has at least three points which are marked or nodal after the contraction. -/
theorem _root_.GWMemoir.General.MarkedSurface.StabilizesTo.exists_drop {L : Type} {α γ : MarkedSurface L} {F : γ.X.S → α.X.S} (h : StabilizesTo α γ F) (hα : α.Admissible) (hγ : γ.IsStable) {𝒟 : Set (Set α.X.S)} (hf : 𝒟.Finite)
    (h1 : ∀ C ∈ 𝒟, C ∈ sphereComponents α.X ∧ ((α.marks ∪ nodalPts α.X) ∩ C).ncard ≤ 2)
    (h2 : ∀ x ∉ ⋃₀ 𝒟, SimplyConnectedSpace (connectedComponent x) →
      ∃ M ⊆ connectedComponent x, 3 ≤ M.ncard ∧ ∀ z ∈ M, (∃ l, ∃ r ∈ α.P l, DropRel α.X.nodes 𝒟 z r) ∨ ∃ b ∉ ⋃₀ 𝒟, z ≠ b ∧ DropRel α.X.nodes 𝒟 z b) :
    range F = (⋃₀ 𝒟)ᶜ ∧ (∀ y y', s(y, y') ∈ γ.X.nodes ↔ y ≠ y' ∧ DropRel α.X.nodes 𝒟 (F y) (F y')) ∧ (∀ l y, y ∈ γ.P l ↔ ∃ r ∈ α.P l, DropRel α.X.nodes 𝒟 (F y) r) ∧
      ∀ y ∈ γ.marks ∪ nodalPts γ.X, F y ∈ α.marks ∪ nodalPts α.X := by
  have hs := hα.adm
  obtain ⟨𝒟, rfl⟩ := hf.exists_finset_coe
  obtain ⟨t, t1, t2, t3, t4, t5, t6⟩ := exists_steps (𝒞 := sphereComponents α.X) 𝒟 (s := α.state) hs (fun C hC => ⟨(h1 C hC).1, by
    obtain ⟨x, rfl, -⟩ := (h1 C hC).1
    exact ⟨x, mem_connectedComponent⟩, fun _ _ => trivial, (h1 C hC).2⟩) ((pairwiseDisjoint_sphereComponents α.X).subset fun C hC => (h1 C hC).1)
  have hid : IsHolEmb α.X α.X id := isHolEmb_iso (NodalSurface.Iso.refl _)
  have hid' : α.state.map id = α.state := by
    ext1
    · exact image_id _
    · change Sym2.map id '' _ = _
      rw [Sym2.map_id, image_id]
    · exact funext fun l => image_id _
  obtain ⟨s1, a1⟩ := h.steps hid hs
  rw [hid'] at s1
  have hsp : ∀ z, z ∈ t.sp ↔ z ∉ ⋃₀ (𝒟 : Set (Set α.X.S)) ∧ ((∃ l, ∃ r ∈ α.P l, DropRel α.X.nodes 𝒟 z r) ∨ ∃ b ∉ ⋃₀ (𝒟 : Set (Set α.X.S)), z ≠ b ∧ DropRel α.X.nodes 𝒟 z b) := fun z => by
    rw [NodalState.mem_sp]
    constructor
    · rintro (⟨l, hl⟩ | ⟨b, hb⟩)
      · obtain ⟨h3, h4⟩ := (t6 l z).1 hl
        exact ⟨h3, Or.inl ⟨l, h4⟩⟩
      · obtain ⟨h3, h4, h5, h6⟩ := (t5 z b).1 hb
        exact ⟨h3, Or.inr ⟨b, h4, h5, h6⟩⟩
    · rintro ⟨h3, ⟨l, h4⟩ | ⟨b, h4, h5, h6⟩⟩
      · exact Or.inl ⟨l, (t6 l z).2 ⟨h3, h4⟩⟩
      · exact Or.inr ⟨b, (t5 z b).2 ⟨h3, h4, h5, h6⟩⟩
  have hno : ∀ u, ¬ NodalState.Step (sphereComponents α.X) t u := by
    rintro u ⟨-, C, ⟨x, rfl, hsc⟩, hU, hn, -⟩
    have hx : x ∉ ⋃₀ (𝒟 : Set (Set α.X.S)) := by
      have h3 := hU (mem_connectedComponent : x ∈ connectedComponent x)
      rw [t4] at h3; exact h3.2
    obtain ⟨M, hM, h4, h5⟩ := h2 x hx hsc
    have h6 : M ⊆ t.sp ∩ connectedComponent x := fun z hz => ⟨(hsp z).2 ⟨by have h7 := hU (hM hz); rw [t4] at h7; exact h7.2, h5 z hz⟩, hM hz⟩
    have h7 := ncard_le_ncard h6 (t2.finite.subset inter_subset_left)
    omega
  have e := NodalState.unique_of_steps (pairwiseDisjoint_sphereComponents α.X) s1 t1 (hγ.no_step a1 (hid.comp h.isHolEmb)) hno
  have hinj := h.isHolEmb.inj
  have eN : ∀ y y', s(F y, F y') ∈ t.N ↔ s(y, y') ∈ γ.X.nodes := fun y y' => by
    rw [← e]
    constructor
    · rintro ⟨p, hp, h3⟩
      rwa [← Sym2.map.injective hinj (h3.trans (show s(F y, F y') = Sym2.map F s(y, y') from rfl))]
    · exact fun h3 => ⟨_, h3, rfl⟩
  have eP : ∀ l y, F y ∈ t.P l ↔ y ∈ γ.P l := fun l y => by
    rw [← e]; exact hinj.mem_set_image
  have eU : range F = (⋃₀ (𝒟 : Set (Set α.X.S)))ᶜ := by
    have h3 : F '' univ = t.U := by rw [← e]; rfl
    rw [← image_univ, h3, t4]; exact compl_eq_univ_sdiff _ |>.symm
  have hoff : ∀ y, F y ∉ ⋃₀ (𝒟 : Set (Set α.X.S)) := fun y => eU.subset ⟨y, rfl⟩
  refine ⟨eU, fun y y' => ?_, fun l y => ?_, fun y hy => ?_⟩
  · rw [← eN, t5]
    exact ⟨fun h3 => ⟨fun h4 => h3.2.2.1 (congrArg F h4), h3.2.2.2⟩, fun h3 => ⟨hoff y, hoff y', hinj.ne h3.1, h3.2⟩⟩
  · rw [← eP, t6]; exact and_iff_right (hoff y)
  · refine t3 ?_
    rw [← e, NodalState.sp_map]
    exact ⟨y, hy, rfl⟩

/-! ## 3. Pieces of a range of floors -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {Z : NodalSurface 0}

namespace DomainPart

open BuildingData

/-- **`Z` is a connected piece of `W`**: a holomorphic part of the domain in `W` which is cut only at the nodal pairs which leave `W`. -/
structure IsPieceOf (D : DomainPart B Z) (W : Set (NodedSurface.sigma Y).S) : Prop where
  emb : NodedSurface.IsEmb (X := NodedSurface.sigma Y) (Y := ofNodal Z) D.ι
  mem : ∀ x, D.ι x ∈ W
  node : ∀ x w, s(D.ι x, w) ∈ (NodedSurface.sigma Y).nodes → w ∈ W → ∃ x', D.ι x' = w ∧ s(x, x') ∈ Z.nodes

/-- The components of `Z` on dropped floors. -/
def dropped (D : DomainPart B Z) (W : Set (NodedSurface.sigma Y).S) : Set (Set Z.S) := {K | ∃ x, K = connectedComponent x ∧ ¬ B.Kept W (B.floor (D.ι x))}

/-- The additional points on dropped floors. -/
def dropPts (D : DomainPart B Z) (P W : Set (NodedSurface.sigma Y).S) : Set Z.S := {x | D.ι x ∈ P ∧ ¬ B.Kept W (B.floor (D.ι x))}

variable {D : DomainPart B Z} {P W : Set (NodedSurface.sigma Y).S} {l h : ℕ} {k : ℕ} {δ : OrbitsStar H → ℝ}

section Chains

variable (hB : B.IsBuilding k δ) (hW : B.IsRange W l h) (hD : D.IsPieceOf W)
include hB

theorem floor_component {x y : Z.S} (hy : y ∈ connectedComponent x) : B.floor (D.ι y) = B.floor (D.ι x) :=
  hB.floor_component (by rw [← D.image_component]; exact ⟨y, hy, rfl⟩)

theorem notMem_dropped {x : Z.S} : x ∉ ⋃₀ (D.dropped W) ↔ B.Kept W (B.floor (D.ι x)) := by
  constructor
  · intro h1; by_contra h2
    exact h1 ⟨_, ⟨x, rfl, h2⟩, mem_connectedComponent⟩
  · rintro h1 ⟨_, ⟨y, rfl, h2⟩, hx⟩
    exact h2 (floor_component hB hx ▸ h1)

/-- Two points of one component on a dropped floor are joined. -/
theorem dropRel_comp {x y : Z.S} (hy : y ∈ connectedComponent x) (hx : ¬ B.Kept W (B.floor (D.ι x))) : DropRel Z.nodes (D.dropped W) x y :=
  .comp ⟨x, rfl, hx⟩ mem_connectedComponent hy

theorem exists_component {x : Z.S} {w : (NodedSurface.sigma Y).S} (hw : w ∈ connectedComponent (D.ι x)) : ∃ y ∈ connectedComponent x, D.ι y = w := by
  rw [← D.image_component] at hw; exact hw

include hD

/-- The points of a chain of `B` which begins in `Z` are joined in `Z`. -/
theorem dropRel_of_chain {z q : (NodedSurface.sigma Y).S} {R : Set (E2 × E2)} (hc : Chain B W z q R) {x : Z.S} (hx : D.ι x = z) : ∃ y, D.ι y = q ∧ DropRel Z.nodes (D.dropped W) x y := by
  induction hc with
  | base _ _ h1 hq =>
    obtain ⟨y, hy, h2⟩ := hD.node x _ (hx ▸ h1.1) hq
    exact ⟨y, hy, .node h2⟩
  | step _ hk hp h1 hq ih =>
    obtain ⟨y, rfl, h2⟩ := ih
    obtain ⟨y', h3, rfl⟩ := exists_component hB hp.2.2.1
    obtain ⟨y'', h4, h5⟩ := hD.node y' _ h1.1 hq
    exact ⟨y'', h4, (h2.trans (dropRel_comp hB h3 hk)).trans (.node h5)⟩

/-- The paths from a point: nodal pairs, and passages from one nodal point of a dropped component to another one. -/
private inductive Path (D : DomainPart B Z) (W : Set (NodedSurface.sigma Y).S) (a : Z.S) : Z.S → Prop
  | first {x : Z.S} (h : s(a, x) ∈ Z.nodes) : Path D W a x
  | cross {x x' x'' : Z.S} (hx : Path D W a x) (hk : ¬ B.Kept W (B.floor (D.ι x))) (hx' : x' ∈ connectedComponent x) (hne : x' ≠ x) (h : s(x', x'') ∈ Z.nodes) : Path D W a x''

private theorem path_of_dropRel {a b : Z.S} (ha : B.Kept W (B.floor (D.ι a))) (hb : B.Kept W (B.floor (D.ι b))) (hne : a ≠ b) (h1 : DropRel Z.nodes (D.dropped W) a b) : Path D W a b := by
  have huniq : ∀ {x y z : Z.S}, s(x, y) ∈ Z.nodes → s(x, z) ∈ Z.nodes → y = z := fun {x y z} h2 h3 => eq_of_nodes (X := ofNodal Z) h2 h3
  have hdr : ∀ {K : Set Z.S} {x : Z.S}, K ∈ D.dropped W → x ∈ K → K = connectedComponent x ∧ ¬ B.Kept W (B.floor (D.ι x)) := fun {K x} hK hx => by
    obtain ⟨y, rfl, hy⟩ := hK
    exact ⟨connectedComponent_eq hx, by rwa [floor_component hB hx]⟩
  have key : b ∈ {x | x = a ∨ Path D W a x ∨ ∃ y, Path D W a y ∧ ¬ B.Kept W (B.floor (D.ι y)) ∧ x ∈ connectedComponent y} := by
    refine h1.mem_of_closed ?_ (Or.inl rfl)
    -- the nodal partner of a point of a path
    have hback : ∀ x y, Path D W a x → s(x, y) ∈ Z.nodes → y = a ∨ ∃ y', Path D W a y' ∧ ¬ B.Kept W (B.floor (D.ι y')) ∧ y ∈ connectedComponent y' := fun x y hx hxy => by
      cases hx with
      | first h2 => exact Or.inl (huniq hxy (by rw [Sym2.eq_swap]; exact h2))
      | @cross w w' _ hw hk hw' _ h2 =>
        obtain rfl := huniq hxy (by rw [Sym2.eq_swap]; exact h2)
        exact Or.inr ⟨w, hw, hk, hw'⟩
    rintro x (rfl | hx | ⟨w, hw, hk, hx⟩) y (h2 | ⟨K, hK, h2, h3⟩)
    · exact Or.inr (Or.inl (.first h2))
    · exact absurd ha (hdr hK h2).2
    · exact (hback x y hx h2).imp_right Or.inr
    · obtain ⟨rfl, h4⟩ := hdr hK h2
      exact Or.inr (Or.inr ⟨x, hx, h4, h3⟩)
    · by_cases h4 : x = w
      · subst h4; exact (hback x y hw h2).imp_right Or.inr
      · exact Or.inr (Or.inl (.cross hw hk hx h4 h2))
    · obtain ⟨rfl, h4⟩ := hdr hK h2
      exact Or.inr (Or.inr ⟨w, hw, hk, by rw [connectedComponent_eq hx]; exact h3⟩)
  rcases key with h2 | h2 | ⟨y, -, h2, h3⟩
  · exact absurd h2.symm hne
  · exact h2
  · exact absurd (floor_component hB h3 ▸ hb) h2

/-- A path stays on the floor and ends there, or it goes up along a chain, or it goes down. -/
private theorem path_cases {a x : Z.S} (ha : B.Kept W (B.floor (D.ι a))) (h1 : Path D W a x) : B.IsNode (D.ι a) (D.ι x) ∨ (∃ R, Chain B W (D.ι a) (D.ι x) R) ∨
    D.ι a ∈ B.negAll ∧ D.ι x ∈ B.posAll ∧ B.floor (D.ι x) < B.floor (D.ι a) := by
  have hpq : ∀ {x y : Z.S}, s(x, y) ∈ Z.nodes → (B.IsNode (D.ι x) (D.ι y) ∧ D.ι x ∉ B.punct) ∨ B.IsIface (D.ι x) (D.ι y) ∨ B.IsIface (D.ι y) (D.ι x) := fun {x y} h2 => by
    rcases hB.floor_node _ _ (D.nodes _ _ h2) with h3 | h3
    · exact Or.inl ⟨⟨D.nodes _ _ h2, h3⟩, hB.notMem_punct ⟨D.nodes _ _ h2, h3⟩⟩
    · exact Or.inr h3
  -- the other puncture of a trivial cylinder
  have hoth : ∀ {x x' x'' : Z.S}, ¬ B.Kept W (B.floor (D.ι x)) → x' ∈ connectedComponent x → s(x', x'') ∈ Z.nodes → D.ι x' ∈ connectedComponent (D.ι x) ∧ D.ι x' ∈ B.punct := fun {x x' x''} hk hx' h2 => by
    have h3 : D.ι x' ∈ connectedComponent (D.ι x) := by rw [← D.image_component]; exact ⟨x', hx', rfl⟩
    refine ⟨h3, ?_⟩
    obtain ⟨-, z, hz, z', hz', -, hs, -⟩ := not_kept (hD.mem x) hk
    rcases hs.subset ⟨Or.inr ⟨_, D.nodes _ _ h2, Sym2.mem_mk_left _ _⟩, h3⟩ with h4 | h4
    · rw [h4]; exact Or.inl hz
    · rw [mem_singleton_iff.1 h4]; exact Or.inr hz'
  induction h1 with
  | first h2 =>
    rcases hpq h2 with ⟨h3, -⟩ | h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl ⟨_, .base (hD.mem _) ha h3 (hD.mem _)⟩)
    · exact Or.inr (Or.inr ⟨Or.inr ⟨_, h3⟩, Or.inr ⟨_, h3⟩, by have := h3.2; omega⟩)
  | @cross x x' x'' _ hk hx' hne h2 ih =>
    obtain ⟨hc, hpu⟩ := hoth hk hx' h2
    have hne' : D.ι x' ≠ D.ι x := D.emb.injective.ne hne
    have ht := not_kept (hD.mem x) hk
    obtain ⟨z, -, z', -, -, -, -, -, u1, u2⟩ := IsTrivialCyl.exists_punct hB ht
    rcases ih with h3 | ⟨R, h3⟩ | ⟨h3, h4, h5⟩
    · exact absurd (h3.2 ▸ ha) hk
    · have hn := h3.mem_right.2
      have hp : D.ι x' ∈ B.posAll := hpu.resolve_right fun h4 => hne' ((u2 _ h4 hc).trans (u2 _ hn mem_connectedComponent).symm)
      rcases hpq h2 with ⟨-, h4⟩ | h4 | h4
      · exact absurd hpu h4
      · exact Or.inr (Or.inl ⟨_, .step h3 hk ⟨hn, hp, hc, ht⟩ h4 (hD.mem _)⟩)
      · exact absurd (Or.inr ⟨_, h4⟩) (disjoint_left.1 hB.disjoint_punct hp)
    · have hn : D.ι x' ∈ B.negAll := hpu.resolve_left fun h6 => hne' ((u1 _ h6 hc).trans (u1 _ h4 mem_connectedComponent).symm)
      rcases hpq h2 with ⟨-, h6⟩ | h6 | h6
      · exact absurd hpu h6
      · exact absurd hn (disjoint_left.1 hB.disjoint_punct (Or.inr ⟨_, h6⟩))
      · refine Or.inr (Or.inr ⟨h3, Or.inr ⟨_, h6⟩, ?_⟩)
        have := h6.2; have := hB.floor_component hc; omega

/-- **Two points on kept floors are joined by nodal pairs and dropped cylinders if and only if they are a node, or the ends of a chain.** -/
theorem dropRel_iff {a b : Z.S} (ha : B.Kept W (B.floor (D.ι a))) (hb : B.Kept W (B.floor (D.ι b))) (hne : a ≠ b) : DropRel Z.nodes (D.dropped W) a b ↔
    B.IsNode (D.ι a) (D.ι b) ∨ (∃ R, Chain B W (D.ι a) (D.ι b) R) ∨ ∃ R, Chain B W (D.ι b) (D.ι a) R := by
  constructor
  · intro h1
    rcases path_cases hB hD ha (path_of_dropRel hB hD ha hb hne h1) with h2 | h2 | ⟨-, -, h2⟩
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · rcases path_cases hB hD hb (path_of_dropRel hB hD hb ha hne.symm h1.symm) with h3 | h3 | ⟨-, -, h3⟩
      · have := h3.2; omega
      · exact Or.inr (Or.inr h3)
      · omega
  · rintro (h1 | ⟨R, h1⟩ | ⟨R, h1⟩)
    · obtain ⟨x, hx, h2⟩ := hD.node a _ h1.1 (hD.mem b)
      obtain rfl := D.emb.injective hx
      exact .node h2
    · obtain ⟨x, hx, h2⟩ := dropRel_of_chain hB hD h1 rfl
      obtain rfl := D.emb.injective hx
      exact h2
    · obtain ⟨x, hx, h2⟩ := dropRel_of_chain hB hD h1 rfl
      obtain rfl := D.emb.injective hx
      exact h2.symm

include hW in
/-- **A nodal point on a kept floor is joined to another point on a kept floor or to a free puncture.** -/
theorem exists_end (hP : Disjoint P B.special) {a : Z.S} (ha : B.Kept W (B.floor (D.ι a))) (hn : a ∈ nodalPts Z) : (∃ b, B.Kept W (B.floor (D.ι b)) ∧ a ≠ b ∧ DropRel Z.nodes (D.dropped W) a b) ∨
    ∃ r ∈ (D.surf P).marks, r ∉ D.dropPts P W ∧ DropRel Z.nodes (D.dropped W) a r := by
  -- a dropped cylinder: the other puncture is nodal or a marked point
  have key : ∀ (x x' : Z.S), DropRel Z.nodes (D.dropped W) a x → ¬ B.Kept W (B.floor (D.ι x)) → x' ∈ connectedComponent x → D.ι x' ∈ B.punct →
      (∃ x'', s(x', x'') ∈ Z.nodes ∧ DropRel Z.nodes (D.dropped W) a x'') ∨ ∃ r ∈ (D.surf P).marks, r ∉ D.dropPts P W ∧ DropRel Z.nodes (D.dropped W) a r := fun x x' h1 hk hx' hp => by
    have h2 := h1.trans (dropRel_comp hB hx' hk)
    by_cases h3 : x' ∈ nodalPts Z
    · obtain ⟨p, hp, h4⟩ := h3
      obtain ⟨x'', rfl⟩ := Sym2.mem_iff_exists.1 h4
      exact Or.inl ⟨x'', hp, h2.trans (.node hp)⟩
    · refine Or.inr ⟨x', ?_, fun h4 => disjoint_left.1 hP h4.1 (punct_subset_special hp), h2⟩
      rw [D.marks_surf]; exact ⟨Or.inl (punct_subset_special hp), h3⟩
  have hup : ∀ (m : ℕ) (x : Z.S), D.ι x ∈ B.negAll → B.floor (D.ι a) < B.floor (D.ι x) → DropRel Z.nodes (D.dropped W) a x → h - B.floor (D.ι x) = m →
      (∃ b, B.Kept W (B.floor (D.ι b)) ∧ a ≠ b ∧ DropRel Z.nodes (D.dropped W) a b) ∨ ∃ r ∈ (D.surf P).marks, r ∉ D.dropPts P W ∧ DropRel Z.nodes (D.dropped W) a r := fun m => by
    induction m with
    | zero | succ m ih =>
      intro x hx hf h1 hm
      by_cases hk : B.Kept W (B.floor (D.ι x))
      · exact Or.inl ⟨x, hk, fun e => by rw [e] at hf; omega, h1⟩
      · obtain ⟨p, hp⟩ := exists_cylPair_right hB hx (not_kept (hD.mem x) hk)
        obtain ⟨x', hx', rfl⟩ := exists_component hB hp.2.2.1
        rcases key x x' h1 hk hx' (Or.inl hp.2.1) with ⟨x'', h2, h3⟩ | h2
        · have h4 : B.IsIface (D.ι x') (D.ι x'') := by
            rcases hB.floor_node _ _ (D.nodes _ _ h2) with h5 | h5 | h5
            · exact absurd (Or.inl hp.2.1) (hB.notMem_punct ⟨D.nodes _ _ h2, h5⟩)
            · exact h5
            · exact absurd (Or.inr ⟨_, h5⟩) (disjoint_left.1 hB.disjoint_punct hp.2.1)
          have h5 := h4.2
          have h6 := hp.floor_eq hB
          have h7 := hW.floor_le _ (hD.mem x'')
          first
          | omega
          | exact ih x'' (Or.inr ⟨_, h4⟩) (by omega) h3 (by omega)
        · exact Or.inr h2
  have hdown : ∀ (m : ℕ) (x : Z.S), D.ι x ∈ B.posAll → B.floor (D.ι x) < B.floor (D.ι a) → DropRel Z.nodes (D.dropped W) a x → B.floor (D.ι x) = m →
      (∃ b, B.Kept W (B.floor (D.ι b)) ∧ a ≠ b ∧ DropRel Z.nodes (D.dropped W) a b) ∨ ∃ r ∈ (D.surf P).marks, r ∉ D.dropPts P W ∧ DropRel Z.nodes (D.dropped W) a r := fun m => by
    induction m with
    | zero | succ m ih =>
      intro x hx hf h1 hm
      by_cases hk : B.Kept W (B.floor (D.ι x))
      · exact Or.inl ⟨x, hk, fun e => by rw [e] at hf; omega, h1⟩
      · obtain ⟨q, hq⟩ := exists_cylPair_left hB hx (not_kept (hD.mem x) hk)
        have hqc : q ∈ connectedComponent (D.ι x) := by rw [← connectedComponent_eq hq.2.2.1]; exact mem_connectedComponent
        obtain ⟨x', hx', rfl⟩ := exists_component hB hqc
        rcases key x x' h1 hk hx' (Or.inr hq.1) with ⟨x'', h2, h3⟩ | h2
        · have h4 : B.IsIface (D.ι x'') (D.ι x') := by
            rcases hB.floor_node _ _ (D.nodes _ _ h2) with h5 | h5 | h5
            · exact absurd (Or.inr hq.1) (hB.notMem_punct ⟨D.nodes _ _ h2, h5⟩)
            · exact absurd hq.1 (disjoint_left.1 hB.disjoint_punct (Or.inr ⟨_, h5⟩))
            · exact h5
          have h5 := h4.2
          have h6 := hq.floor_eq hB
          first
          | omega
          | exact ih x'' (Or.inr ⟨_, h4⟩) (by omega) h3 (by omega)
        · exact Or.inr h2
  obtain ⟨p, hp, h4⟩ := hn
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 h4
  rcases hB.floor_node _ _ (D.nodes _ _ hp) with h5 | h5 | h5
  · refine Or.inl ⟨x, h5 ▸ ha, ?_, .node hp⟩
    rintro rfl
    exact Z.not_diag _ hp (Sym2.mk_isDiag_iff.2 rfl)
  · exact hup _ x (Or.inr ⟨_, h5⟩) (by have := h5.2; omega) (.node hp) rfl
  · exact hdown _ x (Or.inr ⟨_, h5⟩) (by have := h5.2; omega) (.node hp) rfl

end Chains

/-! ## 4. The stabilization of a piece -/

section Stabilization

variable (hB : B.IsBuilding k δ) (hW : B.IsRange W l h) (hD : D.IsPieceOf W) (hPf : P.Finite) (hP : Disjoint P B.special) (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c))
include hB hW hD hPf hP

theorem finite_dropped : (D.dropped W).Finite := by
  refine ((hB.finite_punct.preimage D.emb.injective.injOn).image fun x => connectedComponent x).subset ?_
  rintro _ ⟨x, rfl, hk⟩
  obtain ⟨z, hz, -, -, h1, -⟩ := IsTrivialCyl.exists_punct hB (not_kept (hD.mem x) hk)
  obtain ⟨y, hy, rfl⟩ := exists_component hB h1
  exact ⟨y, Or.inl hz, (connectedComponent_eq hy).symm⟩

include hst

/-- **The stabilization of a piece `Z` of `W` without the additional points on the dropped trivial cylinders is a piece of the domain of the building `C` without the dropped floors.** `F` is the inclusion of the stabilization `γ` in `Z`. There is a holomorphic embedding
`V` of `γ` onto an open and closed part of the domain of `C`, which consists of the points on `Z`; it is compatible with the inclusions, the nodal pairs of `γ` are those of the domain of `C`, and the marked and nodal points of `γ` are the special points of `C` and the additional
points. The label of a marked point is the point of `Z` to which it is joined by a chain. -/
theorem stabilization_eq {Y' : NodedSurface} {C : BuildingData H Y'} {G : Y'.S → (NodedSurface.sigma Y).S} (hC : C.IsBuilding k δ) (hG : IsDrop B W h C G) {γ : MarkedSurface (D.surf P).marks} {F : γ.X.S → Z.S}
    (hF : StabilizesTo ((pointed (D.surf P)).eraseSet (dropLabels (D.surf P) (D.dropPts P W))) γ F) (hγ : γ.IsStable) :
    range F = {x | B.Kept W (B.floor (D.ι x))} ∧ ∃ V : γ.X.S → Y'.S, NodedSurface.IsEmb (X := Y') (Y := ofNodal γ.X) V ∧ (∀ y, G (V y) = D.ι (F y)) ∧ range V = {v | G v ∈ range D.ι} ∧
      (∀ y y', s(y, y') ∈ γ.X.nodes ↔ s(V y, V y') ∈ Y'.nodes) ∧ (∀ y, y ∈ γ.marks ∪ nodalPts γ.X ↔ V y ∈ C.special ∪ G ⁻¹' P) ∧
      ∀ r y, y ∈ γ.P r ↔ r.1 ∉ D.dropPts P W ∧ DropRel Z.nodes (D.dropped W) (F y) r.1 := by
  have hadm := D.admissible_surf hB hPf
  set β : MarkedSurface (D.surf P).marks := (pointed (D.surf P)).eraseSet (dropLabels (D.surf P) (D.dropPts P W)) with hβ
  have hβa : β.Admissible := (admissible_pointed hadm).eraseSet _
  have hβP : ∀ (r : (D.surf P).marks) (x : Z.S), x ∈ β.P r ↔ r.1 ∉ D.dropPts P W ∧ x = r.1 := fun r x => mem_eraseSet (α := pointed (D.surf P)) (S := dropLabels (D.surf P) (D.dropPts P W))
  have hβm : β.marks = (D.surf P).marks \ D.dropPts P W := marks_eraseSet_pointed _
  have hnk : ∀ x : Z.S, x ∉ ⋃₀ (D.dropped W) ↔ B.Kept W (B.floor (D.ι x)) := fun x => notMem_dropped hB
  have hmu : ∀ x : Z.S, x ∈ (D.surf P).marks ∨ x ∈ nodalPts Z ↔ D.ι x ∈ B.special ∪ P := fun x => by
    have h1 := D.marks_union (P := P)
    exact ⟨fun h2 => h1.subset h2, fun h2 => h1.superset h2⟩
  have hdrop : ∀ K ∈ D.dropped W, K ∈ sphereComponents β.X ∧ ((β.marks ∪ nodalPts β.X) ∩ K).ncard ≤ 2 := by
    rintro _ ⟨x, rfl, hk⟩
    have ht := not_kept (hD.mem x) hk
    have hsc : SimplyConnectedSpace (connectedComponent x) := by
      have h1 : SimplyConnectedSpace (connectedComponent (D.ι x)) := ht.1
      rw [← D.image_component x] at h1
      exact (D.emb.isEmbedding.homeomorphImage (connectedComponent x)).toHomotopyEquiv.simplyConnectedSpace_iff.2 h1
    refine ⟨⟨x, rfl, hsc⟩, ?_⟩
    obtain ⟨-, z, -, z', -, hne, hs, -⟩ := ht
    refine (congrArg (fun M : Set Z.S => ((M ∪ nodalPts Z) ∩ connectedComponent x).ncard ≤ 2) hβm).mpr ?_
    rw [← ncard_image_of_injective _ D.emb.injective, ← ncard_pair hne, ← hs]
    refine ncard_le_ncard ?_ (hs ▸ toFinite _)
    rintro _ ⟨y, ⟨hy', hyc⟩, rfl⟩
    refine ⟨?_, by rw [← D.image_component]; exact ⟨y, hyc, rfl⟩⟩
    rcases hy' with ⟨h1, h2⟩ | h1
    · refine ((hmu y).1 (Or.inl h1)).resolve_right fun h3 => h2 ⟨h3, ?_⟩
      rwa [floor_component hB hyc]
    · exact Or.inr (D.mem_nodalPts h1)
  -- the marked and nodal points after the contraction
  have hsp : ∀ x : Z.S, B.Kept W (B.floor (D.ι x)) → D.ι x ∈ B.special ∪ P → (∃ r, ∃ r' ∈ β.P r, DropRel Z.nodes (D.dropped W) x r') ∨ ∃ b ∉ ⋃₀ (D.dropped W), x ≠ b ∧ DropRel Z.nodes (D.dropped W) x b := fun x hx hxs => by
    rcases (hmu x).2 hxs with h1 | h1
    · exact Or.inl ⟨⟨x, h1⟩, x, (hβP _ _).2 ⟨fun h2 => h2.2 hx, rfl⟩, .refl x⟩
    · rcases exists_end hB hW hD hP hx h1 with ⟨b, h2, h3, h4⟩ | ⟨r, h2, h3, h4⟩
      · exact Or.inr ⟨b, (hnk b).2 h2, h3, h4⟩
      · exact Or.inl ⟨⟨r, h2⟩, r, (hβP _ _).2 ⟨h3, rfl⟩, h4⟩
  obtain ⟨c1, c2, c3, c4⟩ := hF.exists_drop hβa hγ (finite_dropped hB hW hD hPf hP) hdrop fun x hx hsc => by
    have hk := (hnk x).1 hx
    refine ⟨((D.surf P).marks ∪ nodalPts Z) ∩ connectedComponent x, inter_subset_right, ?_, fun z hz => hsp z ((congrArg (B.Kept W) (floor_component (D := D) hB hz.2)).mpr hk) ((hmu z).1 hz.1)⟩
    by_contra hcon
    exact D.not_isUnstableOn hst (M := (D.surf P).marks) (x := x) (by rw [← D.marks_union]; rfl) (Or.inl ⟨hsc, Nat.lt_succ_iff.1 (not_le.1 hcon)⟩)
  have hrF : range F = {x | B.Kept W (B.floor (D.ι x))} := c1.trans (Set.ext fun x => hnk x)
  have hkF : ∀ y, B.Kept W (B.floor (D.ι (F y))) := fun y => hrF.subset ⟨y, rfl⟩
  have hFe : NodedSurface.IsEmb (X := ofNodal Z) (Y := ofNodal γ.X) F := isEmb_of_isHolEmb hF.isHolEmb
  have hV : ∀ y, ∃ v, G v = D.ι (F y) := fun y => hG.range.superset ⟨hD.mem _, hW.floor_le _ (hD.mem _), hkF y⟩
  choose V hV using hV
  have hinj := hF.isHolEmb.inj
  refine ⟨hrF, V, NodedSurface.IsEmb.of_comp (hD.emb.comp hFe) hG.emb hV, hV, ?_, fun y y' => ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩, fun r y => ?_⟩
  · ext v
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨F y, (hV y).symm⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := hrF.superset (show x ∈ {x | B.Kept W (B.floor (D.ι x))} from (congrArg (fun w => B.Kept W (B.floor w)) hx).mpr (hG.range.subset ⟨v, rfl⟩).2.2)
      exact ⟨y, hG.emb.injective ((hV y).trans hx)⟩
  · rw [c2]
    have h1 : s(V y, V y') ∈ Y'.nodes ↔ B.IsNode (D.ι (F y)) (D.ι (F y')) ∨ (∃ R, Chain B W (D.ι (F y)) (D.ι (F y')) R) ∨ ∃ R, Chain B W (D.ι (F y')) (D.ι (F y)) R := by
      rw [← hV y, ← hV y', ← hG.node, ← hG.iface, ← hG.iface]
      constructor
      · exact fun h2 => (hC.floor_node _ _ h2).imp_left fun h3 => ⟨h2, h3⟩
      · rintro (h2 | h2 | h2)
        · exact h2.1
        · exact h2.1
        · rw [Sym2.eq_swap]; exact h2.1
    rw [h1]
    constructor
    · exact fun h2 => (dropRel_iff hB hD (hkF y) (hkF y') (hinj.ne h2.1)).1 h2.2
    · intro h2
      have hne : y ≠ y' := by
        rintro rfl
        exact Y'.not_diag _ (h1.2 h2) (Sym2.mk_isDiag_iff.2 rfl)
      exact ⟨hne, (dropRel_iff hB hD (hkF y) (hkF y') (hinj.ne hne)).2 h2⟩
  · have h1 : F y ∈ (D.surf P).marks \ D.dropPts P W ∨ F y ∈ nodalPts Z := by rw [← hβm]; exact c4 y hy
    have h2 := (hmu (F y)).1 (h1.imp_left fun h3 => h3.1)
    rw [← hV] at h2
    exact h2.imp_left (hG.special_iff hW hB hC (V y)).1
  · have h2 : D.ι (F y) ∈ B.special ∪ P := by
      rw [← hV]; exact hy.imp_left (hG.special_iff hW hB hC (V y)).2
    rcases hsp (F y) (hkF y) h2 with ⟨r, r', h3, h4⟩ | ⟨b, h3, h4, h5⟩
    · exact Or.inl (mem_iUnion.2 ⟨r, (c3 r y).2 ⟨r', h3, h4⟩⟩)
    · obtain ⟨y', rfl⟩ := hrF.superset ((hnk b).1 h3)
      exact Or.inr ⟨_, (c2 y y').2 ⟨fun e => h4 (congrArg F e), h5⟩, Sym2.mem_mk_left _ _⟩
  · rw [c3]
    constructor
    · rintro ⟨r', h3, h4⟩
      obtain ⟨h5, rfl⟩ := (hβP _ _).1 h3
      exact ⟨h5, h4⟩
    · rintro ⟨h5, h4⟩
      exact ⟨r.1, (hβP _ _).2 ⟨h5, rfl⟩, h4⟩

end Stabilization

/-! ## 5. The centre of the universal family -/

/-- The centre of the universal family of a germ is a stabilization of the surface without the forgotten points. -/
theorem _root_.SFT.DropGerm.exists_stabilizesTo {L : Type} {α : MarkedSurface L} {κ : GluingProfile} {𝒟 : SmallDiskStructure α.X} {A : Set α.X.S} (G : DropGerm κ 𝒟 A) :
    ∃ F : G.γ.X.S → α.X.S, StabilizesTo ((pointed α).eraseSet (dropLabels α A)) G.γ F := by
  obtain ⟨g⟩ := nonempty_iso_centrePar (α := α) κ 𝒟
  have h1 := G.stab.self_of_nhds.iso_left (g.eraseSet (dropLabels α A))
  have key : ∀ (o : G.F'.O), o = 0 → ∀ E : (G.F'.surf .logarithmic o).X.S → α.X.S, StabilizesTo ((pointed α).eraseSet (dropLabels α A)) (G.F'.surf .logarithmic o) E →
      ∃ F : G.γ.X.S → α.X.S, StabilizesTo ((pointed α).eraseSet (dropLabels α A)) G.γ F := by
    rintro _ rfl E hE
    exact ⟨_, hE.iso_right (G.F'.isoZero .logarithmic)⟩
  exact key _ G.centre _ h1

section Centre

variable (hB : B.IsBuilding k δ) (hW : B.IsRange W l h) (hD : D.IsPieceOf W) (hPf : P.Finite) (hP : Disjoint P B.special) (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c))
include hB hD hPf hP hst

/-- `2 g + m ≥ 3` for a piece with a component which is not a trivial cylinder, if only the additional points on dropped floors are forgotten. -/
theorem three_le_dropPts {x₀ : Z.S} (h0 : ¬ B.IsTrivialCyl (D.ι x₀)) : 3 ≤ 2 * Z.arithGenus + ((D.surf P).marks \ D.dropPts P W).ncard := by
  have h1 : D.dropPts P W ⊆ D.cylPts P := fun x hx => ⟨hx.1, not_kept (hD.mem x) hx.2⟩
  have h2 := ncard_le_ncard (sdiff_subset_sdiff_right (s := (D.surf P).marks) h1) ((D.admissible_surf hB hPf).finite.subset sdiff_subset)
  have h3 := D.three_le hB hPf hP hst h0
  omega

include hW

/-- **The centre of the universal family is a piece of the domain of the building without the dropped floors.** For every small disk structure on `Z` there is a germ of the stabilizations of the surfaces near `Z` without the additional points on dropped trivial
cylinders, and for every such germ the centre `γ` of its universal family is embedded holomorphically onto the part of the domain of `C` on `Z`, with the nodal pairs, the special points and the other additional points. -/
theorem exists_centre {Y' : NodedSurface} {C : BuildingData H Y'} {G : Y'.S → (NodedSurface.sigma Y).S} (hC : C.IsBuilding k δ) (hG : IsDrop B W h C G) {x₀ : Z.S} (h0 : ¬ B.IsTrivialCyl (D.ι x₀)) (𝒟 : SmallDiskStructure Z) :
    Nonempty (DropGerm (α := D.surf P) .exponential 𝒟 (D.dropPts P W)) ∧ ∀ (κ : GluingProfile) (T : DropGerm (α := D.surf P) κ 𝒟 (D.dropPts P W)), ∃ F : T.γ.X.S → Z.S,
      StabilizesTo ((pointed (D.surf P)).eraseSet (dropLabels (D.surf P) (D.dropPts P W))) T.γ F ∧ range F = {x | B.Kept W (B.floor (D.ι x))} ∧
      ∃ V : T.γ.X.S → Y'.S, NodedSurface.IsEmb (X := Y') (Y := ofNodal T.γ.X) V ∧ (∀ y, G (V y) = D.ι (F y)) ∧ range V = {v | G v ∈ range D.ι} ∧
        (∀ y y', s(y, y') ∈ T.γ.X.nodes ↔ s(V y, V y') ∈ Y'.nodes) ∧ (∀ y, y ∈ T.γ.marks ∪ nodalPts T.γ.X ↔ V y ∈ C.special ∪ G ⁻¹' P) ∧
        ∀ r y, y ∈ T.γ.P r ↔ r.1 ∉ D.dropPts P W ∧ DropRel Z.nodes (D.dropped W) (F y) r.1 := by
  refine ⟨exists_dropGerm_exponential (D.admissible_surf hB hPf) (D.isStable_surf hB hPf hst) 𝒟 _ (three_le_dropPts hB hD hPf hP hst h0), fun κ T => ?_⟩
  obtain ⟨F, hF⟩ := T.exists_stabilizesTo
  exact ⟨F, hF, stabilization_eq hB hW hD hPf hP hst hC hG hF T.universal.toIsUniformizing.stable_center⟩

/-- **The two statements together.** If the trivial cylinders on dropped floors of `W` are orbit cylinders and `Z` has a component which is not a trivial cylinder, then there is a building `y` without the dropped floors, and for all discs on `Z` the centre of the universal family is
the part of the domain of `y` on `Z`. -/
theorem exists_drop_centre [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hO : ∀ q p, q ∈ W → ¬ B.Kept W (B.floor q) → B.IsCylPair q p → B.IsOrbitCyl p q) {x₀ : Z.S} (h0 : ¬ B.IsTrivialCyl (D.ι x₀)) :
    ∃ (y : Building H k δ) (G : y.dom.S → (NodedSurface.sigma Y).S), IsDrop B W h y.data G ∧ ∀ (𝒟 : SmallDiskStructure Z) (κ : GluingProfile) (T : DropGerm (α := D.surf P) κ 𝒟 (D.dropPts P W)), ∃ (F : T.γ.X.S → Z.S) (V : T.γ.X.S → y.dom.S),
      StabilizesTo ((pointed (D.surf P)).eraseSet (dropLabels (D.surf P) (D.dropPts P W))) T.γ F ∧ NodedSurface.IsEmb (X := y.dom) (Y := ofNodal T.γ.X) V ∧ (∀ s, G (V s) = D.ι (F s)) ∧ range V = {v | G v ∈ range D.ι} ∧
        (∀ s s', s(s, s') ∈ T.γ.X.nodes ↔ s(V s, V s') ∈ y.dom.nodes) ∧ ∀ s, s ∈ T.γ.marks ∪ nodalPts T.γ.X ↔ V s ∈ y.data.special ∪ G ⁻¹' P := by
  obtain ⟨y, G, hG⟩ := Building.exists_drop hk hδ ⟨NodedSurface.sigma Y, B, hB⟩ hW hO ⟨D.ι x₀, hD.mem x₀, h0⟩
  refine ⟨y, G, hG, fun 𝒟 κ T => ?_⟩
  obtain ⟨F, h1, -, V, h2, h3, h4, h5, h6, -⟩ := (exists_centre hB hW hD hPf hP hst y.isBuilding hG h0 𝒟).2 κ T
  exact ⟨F, V, h1, h2, h3, h4, h5, h6⟩

end Centre

end DomainPart

end SFT
