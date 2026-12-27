import SFT.Building.RestrictMaps
import SFT.Building.NaturalFamily

/-!
# Restriction of the connected surfaces and of the discs along an embedding

Source: HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

Let the building `C` on `⨆ Y'` lie in the building `B` on `⨆ Y` by an embedding `e`, and let the two points of every interface pair of `C` be mapped into the same surface `Y_c`.

* `HolEmb.mkSigma`, `HolEmb.lift`, `HolEmb.ofIsEmb`: embeddings into disjoint unions.
* **`PieceEmbs e`**: `e` maps every `Y'_{c'}` into one `Y_c`, `c = κ(c')`, by a holomorphic open embedding `f_{c'}`. **`exists_pieceEmbs`**.
* `PieceEmbs.preimage_Z`, `PieceEmbs.preimage_S`: the marked and nodal points and the special points.
* **`PieceEmbs.hasStable`**: stability of the components.
* **`PieceEmbs.image_disc`**: the isomorphisms between the surfaces of `C` map the restricted natural discs onto each other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. Embeddings into a disjoint union -/

namespace HolEmb

section General

variable {M M' M₁ : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']
  [TopologicalSpace M₁] [ChartedSpace E2 M₁] [IsManifold 𝓘(ℝ, E2) ∞ M₁]
  {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'} {k₁ : AlmostComplexStructure E2 M₁}

/-- An embedding whose image lies in the image of another one. -/
def lift (f : HolEmb k' k) (i : HolEmb k₁ k) (h : ∀ y, f.f y ∈ range i.f) : HolEmb k' k₁ :=
  have h1 : ∀ y, i.f (i.g (f.f y)) = f.f y := fun y => by obtain ⟨z, hz⟩ := h y; rw [← hz, i.left]
  have h2 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun y => i.g (f.f y) := fun y => by
    obtain ⟨z, hz⟩ := h y
    exact ContMDiffAt.comp y (hz ▸ i.smooth_g z) (f.smooth y)
  { f := fun y => i.g (f.f y)
    g := fun x => f.g (i.f x)
    emb := IsOpenEmbedding.of_comp _ i.emb (by rw [show i.f ∘ (fun y => i.g (f.f y)) = f.f from funext h1]; exact f.emb)
    smooth := h2
    smooth_g := fun y => ContMDiffAt.comp (i.g (f.f y)) (g := f.g) (by rw [h1]; exact f.smooth_g y) (i.smooth _)
    left := fun y => by rw [h1, f.left]
    holo := fun y v => by
      have h3 : ∀ v, tf f.f y v = tf i.f (i.g (f.f y)) (tf (fun y => i.g (f.f y)) y v) := fun v => by
        have h4 := tf_comp (f := i.f) (h := fun y => i.g (f.f y)) (y := y) ((i.smooth _).mdifferentiableAt (by simp)) ((h2 y).mdifferentiableAt (by simp)) v
        rwa [show (fun z => i.f (i.g (f.f z))) = f.f from funext h1] at h4
      refine i.tf_inj (i.g (f.f y)) ?_
      rw [← h3, i.holo, ← h3, f.holo, h1] }

theorem lift_f (f : HolEmb k' k) (i : HolEmb k₁ k) (h : ∀ y, f.f y ∈ range i.f) (y : M') : i.f ((f.lift i h).f y) = f.f y := by
  obtain ⟨z, hz⟩ := h y
  change i.f (i.g (f.f y)) = f.f y
  rw [← hz, i.left]

end General

open Classical in
/-- The inclusion of a surface into a disjoint union. -/
def mkSigma {I : Type} [Finite I] (Y : I → NodalSurface 0) (c : I) : HolEmb (Y c).j (NodedSurface.sigma Y).j where
  f x := (⟨c, x⟩ : (NodedSurface.sigma Y).S)
  g x := if h : x.1 = c then h ▸ x.2 else (Y c).nonempty.some
  emb := isOpenEmbedding_pieceMk c
  smooth := contMDiff_sigmaMk (M := fun c => (Y c).S) c
  smooth_g x := by
    refine (contMDiffAt_sigma_iff (M := fun c => (Y c).S)).2 (contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))
    exact dif_pos rfl
  left _ := dif_pos rfl
  holo x v := by
    have h : ∀ w, tf (fun x => (⟨c, x⟩ : (NodedSurface.sigma Y).S)) x w = w := fun w => congrArg (fun L : E2 →L[ℝ] E2 => L w) (mfderiv_sigmaMk (M := fun c => (Y c).S) c x)
    exact (h _).trans (congrArg ((Y c).j.J x) (h v)).symm

/-- A holomorphic open embedding of noded surfaces with a point. -/
def ofIsEmb {X Y : NodedSurface} {e : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) e) (y₀ : Y.S) : HolEmb Y.j X.j where
  f := e
  g := (h.inv y₀).choose
  emb := h.emb
  smooth := h.smooth
  smooth_g y := by
    obtain ⟨g, h1, h2⟩ := h.inv y
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [h.emb.isOpen_range.mem_nhds ⟨y, rfl⟩] with z hz
    obtain ⟨z, rfl⟩ := hz
    rw [h1, (h.inv y₀).choose_spec.1]
  left := (h.inv y₀).choose_spec.1
  holo := h.holo

end HolEmb

/-! ## 2. The maps of the pieces -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}

/-- `e` maps the surface `Y'_{c'}` into the surface `Y_{κ(c')}`. -/
structure PieceEmbs (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) where
  κ : I' → I
  f : ∀ c', HolEmb (Y' c').j (Y (κ c')).j
  spec : ∀ c' x, e ⟨c', x⟩ = ⟨κ c', (f c').f x⟩

variable {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

/-- **They exist**, if the two points of every interface pair of `C` are mapped into the same surface. -/
theorem exists_pieceEmbs {k : ℕ} {δ₁ : OrbitsStar H → ℝ} (hR : C.IsRestr B e) (hC : C.IsBuilding k δ₁) (hq : ∀ y y', C.IsIface y y' → (e y).1 = (e y').1) : Nonempty (PieceEmbs e) := by
  have h1 : ∀ c' (x x' : (Y' c').S), (e ⟨c', x⟩).1 = (e ⟨c', x'⟩).1 := fun c' x x' => by
    let _ : TopologicalSpace I := ⊥
    have : DiscreteTopology I := ⟨rfl⟩
    have h2 : ∀ x y : (Y' c').S, s(x, y) ∈ (Y' c').nodes → (e ⟨c', x⟩).1 = (e ⟨c', y⟩).1 := fun x y h => by
      have h3 : s((⟨c', x⟩ : (NodedSurface.sigma Y').S), ⟨c', y⟩) ∈ (NodedSurface.sigma Y').nodes := ⟨c', _, h, rfl⟩
      rcases hC.floor_node _ _ h3 with h4 | h4 | h4
      · obtain ⟨c, q, -, h5⟩ := (hR.node _ _ ⟨h3, h4⟩).1
        have h6 : ∀ z ∈ s(e ⟨c', x⟩, e ⟨c', y⟩), z.1 = c := fun z hz => by
          rw [h5] at hz
          obtain ⟨w, -, rfl⟩ := Sym2.mem_map.1 hz
          rfl
        exact (h6 _ (Sym2.mem_mk_left _ _)).trans (h6 _ (Sym2.mem_mk_right _ _)).symm
      · exact hq _ _ h4
      · exact (hq _ _ h4).symm
    have hcs : ConnectedSpace (Quot fun x y : (Y' c').S => s(x, y) ∈ (Y' c').nodes) := (Y' c').connected
    let q : (Quot fun x y : (Y' c').S => s(x, y) ∈ (Y' c').nodes) → I := Quot.lift (fun x => (e ⟨c', x⟩).1) h2
    have hfst : Continuous fun x : (NodedSurface.sigma Y).S => x.1 := continuous_sigma fun c => continuous_const
    have hq' : Continuous q := continuous_quot_lift _ (hfst.comp (hR.emb.continuous.comp (isOpenEmbedding_pieceMk c').continuous))
    exact PreconnectedSpace.constant hcs.toPreconnectedSpace hq' (x := Quot.mk _ x) (y := Quot.mk _ x')
  let κ : I' → I := fun c' => (e ⟨c', (Y' c').nonempty.some⟩).1
  let F : ∀ c', HolEmb (Y' c').j (NodedSurface.sigma Y).j := fun c' => (HolEmb.ofIsEmb hR.emb ⟨c', (Y' c').nonempty.some⟩).comp (HolEmb.mkSigma Y' c')
  have hF : ∀ c' x, (F c').f x ∈ range (HolEmb.mkSigma Y (κ c')).f := fun c' x => by
    have h2 : (e ⟨c', x⟩).1 = κ c' := h1 c' _ _
    change e ⟨c', x⟩ ∈ _
    revert h2
    generalize e ⟨c', x⟩ = p
    obtain ⟨c, p⟩ := p
    rintro h2
    change c = κ c' at h2
    subst h2
    exact ⟨p, rfl⟩
  exact ⟨⟨κ, fun c' => (F c').lift _ (hF c'), fun c' x => ((F c').lift_f _ (hF c') x).symm⟩⟩

theorem mem_Z_markedPieces {B : BuildingData H (NodedSurface.sigma Y)} {P : Set (NodedSurface.sigma Y).S} {c : I} {x : (Y c).S} : x ∈ (markedPieces B P c).Z ↔ (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.special ∪ P := by
  refine ⟨fun h => h.elim (fun h => ?_) fun h => Or.inl (Or.inr (mem_nodalPts_sigma.2 h)), fun h => ?_⟩
  · rcases mem_marks_markedPieces.1 h with h | h
    exacts [Or.inl (Or.inl h), Or.inr h]
  · rcases h with (h | h) | h
    exacts [Or.inl (mem_marks_markedPieces.2 (Or.inl h)), Or.inr (mem_nodalPts_sigma.1 h), Or.inl (mem_marks_markedPieces.2 (Or.inr h))]

namespace PieceEmbs

variable (𝔭 : PieceEmbs e) (hR : C.IsRestr B e) {P : Set (NodedSurface.sigma Y).S}

include hR in
/-- The marked and nodal points. -/
theorem preimage_Z (c' : I') : (𝔭.f c').f ⁻¹' (markedPieces B P (𝔭.κ c')).Z = (markedPieces C (e ⁻¹' P) c').Z := by
  ext x
  refine (mem_Z_markedPieces (B := B) (P := P) (x := (𝔭.f c').f x)).trans (Iff.trans ?_ mem_Z_markedPieces.symm)
  rw [← 𝔭.spec]
  exact or_congr (hR.special _) Iff.rfl

include hR in
/-- The special points. -/
theorem preimage_S (c' : I') : (𝔭.f c').f ⁻¹' piecePts B.special (𝔭.κ c') = piecePts C.special c' := by
  ext x
  change (⟨𝔭.κ c', (𝔭.f c').f x⟩ : (NodedSurface.sigma Y).S) ∈ B.special ↔ _
  rw [← 𝔭.spec]; exact hR.special _

theorem isClosed_range (c' : I') : IsClopen (range (𝔭.f c').f) := ⟨(isCompact_range (𝔭.f c').smooth.continuous).isClosed, (𝔭.f c').emb.isOpen_range⟩

include 𝔭 hR in
/-- **The components of `C` with their points are stable**, if this is so for `B`. -/
theorem hasStable (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (c' : I') : HasStableComponents (Y' c') (piecePts (C.special ∪ e ⁻¹' P) c') := fun x hx => by
  refine hst (𝔭.κ c') ((𝔭.f c').f x) ?_
  have hpre : ∀ z, (𝔭.f c').f z ∈ piecePts (B.special ∪ P) (𝔭.κ c') ∪ (Y (𝔭.κ c')).nodalPts ↔ z ∈ piecePts (C.special ∪ e ⁻¹' P) c' ∪ (Y' c').nodalPts := fun z => by
    have h1 : ∀ w, w ∈ piecePts (B.special ∪ P) (𝔭.κ c') ∪ (Y (𝔭.κ c')).nodalPts ↔ w ∈ (markedPieces B P (𝔭.κ c')).Z := fun w =>
      ⟨fun h => h.elim (fun h => mem_Z_markedPieces.2 h) fun h => Or.inr h, fun h => Or.inl (mem_Z_markedPieces.1 h)⟩
    have h2 : ∀ w, w ∈ piecePts (C.special ∪ e ⁻¹' P) c' ∪ (Y' c').nodalPts ↔ w ∈ (markedPieces C (e ⁻¹' P) c').Z := fun w =>
      ⟨fun h => h.elim (fun h => mem_Z_markedPieces.2 h) fun h => Or.inr h, fun h => Or.inl (mem_Z_markedPieces.1 h)⟩
    exact (h1 _).trans ((Set.ext_iff.1 (𝔭.preimage_Z hR c') z).trans (h2 z).symm)
  have hcomp : (𝔭.f c').f '' connectedComponent x = connectedComponent ((𝔭.f c').f x) := by
    refine Subset.antisymm ((𝔭.f c').smooth.continuous.image_connectedComponent_subset x) ?_
    have h1 := (𝔭.isClosed_range c').connectedComponent_subset ⟨x, rfl⟩
    rw [← image_preimage_eq_iff.2 h1]
    exact image_mono ((isPreconnected_connectedComponent.preimage_of_isOpenMap (𝔭.f c').inj (𝔭.f c').emb.isOpenMap h1).subset_connectedComponent mem_connectedComponent)
  let h₀ : connectedComponent x ≃ₜ connectedComponent ((𝔭.f c').f x) := ((𝔭.f c').emb.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hcomp)
  have hset : (𝔭.f c').f '' ((piecePts (C.special ∪ e ⁻¹' P) c' ∪ (Y' c').nodalPts) ∩ connectedComponent x) = (piecePts (B.special ∪ P) (𝔭.κ c') ∪ (Y (𝔭.κ c')).nodalPts) ∩ connectedComponent ((𝔭.f c').f x) := by
    ext w
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨(hpre z).2 h1, hcomp.subset ⟨z, h2, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨z, h3, rfl⟩ := hcomp.superset h2
      exact ⟨z, ⟨(hpre z).1 h1, h3⟩, rfl⟩
  unfold IsUnstableWith IsUnstableOn at hx ⊢
  rw [← hset, ncard_image_of_injective _ (𝔭.f c').inj, image_eq_empty]
  refine hx.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨loops_comm h₀ h.1, h.2⟩
  have := h.1
  exact h₀.symm.toHomotopyEquiv.simplyConnectedSpace

variable {ρ : ℝ}

include hR in
/-- **The isomorphisms between the surfaces of `C` map the restricted discs onto each other.** -/
theorem image_disc (hD : DiscCompat (markedPieces B P) (piecePts B.special) ρ) {c₁ c₂ : I'} (g : MarkedSurface.Iso (markedPieces C (e ⁻¹' P) c₁) (markedPieces C (e ⁻¹' P) c₂)) {x : (Y' c₁).S} (hx : x ∈ piecePts C.special c₁) :
    g.φ '' ((𝔭.f c₁).f ⁻¹' natDisc (markedPieces B P (𝔭.κ c₁)) (piecePts B.special (𝔭.κ c₁)) ((𝔭.f c₁).f x) ρ) =
      (𝔭.f c₂).f ⁻¹' natDisc (markedPieces B P (𝔭.κ c₂)) (piecePts B.special (𝔭.κ c₂)) ((𝔭.f c₂).f (g.φ x)) ρ := by
  let β₁ := markedPieces C (e ⁻¹' P) c₁
  let q : HolEmb β₁.X.j (Y (𝔭.κ c₂)).j := (𝔭.f c₂).comp (isoEmb g)
  have hZ : q.f ⁻¹' (markedPieces B P (𝔭.κ c₂)).Z = β₁.Z := by
    rw [← isoEmb_preimage_Z g, ← 𝔭.preimage_Z hR c₂]; rfl
  have hS : q.f ⁻¹' piecePts B.special (𝔭.κ c₂) = piecePts C.special c₁ := by
    rw [← preimage_special g, ← 𝔭.preimage_S hR c₂]; rfl
  obtain ⟨x₀, hx₀⟩ := mem_range_compι.2 (rfl : ConnectedComponents.mk x = ConnectedComponents.mk x)
  obtain ⟨C₁, g₁, h1⟩ := exists_pieceS_iso (β := markedPieces B P (𝔭.κ c₁)) (β' := β₁) (𝔭.f c₁) (𝔭.preimage_Z hR c₁) (𝔭.preimage_S hR c₁) (ConnectedComponents.mk x)
  obtain ⟨C₂, g₂, h2⟩ := exists_pieceS_iso (β := markedPieces B P (𝔭.κ c₂)) (β' := β₁) q hZ hS (ConnectedComponents.mk x)
  have h3 : (compι (Y (𝔭.κ c₁)) C₁).f (g₁.φ x₀) = (𝔭.f c₁).f x := (h1 x₀).trans (congrArg _ hx₀)
  have h4 : (compι (Y (𝔭.κ c₂)) C₂).f (g₂.φ x₀) = (𝔭.f c₂).f (g.φ x) := (h2 x₀).trans (congrArg q.f hx₀)
  obtain ⟨h5, h6⟩ := hD (𝔭.κ c₁) (𝔭.κ c₂) C₁ C₂ (g₁.symm.trans g₂) (g₁.φ x₀) (by
    change (compι (Y (𝔭.κ c₁)) C₁).f (g₁.φ x₀) ∈ _
    rw [h3]; exact (𝔭.preimage_S hR c₁).superset hx)
  have h7 : (g₁.symm.trans g₂).φ (g₁.φ x₀) = g₂.φ x₀ := congrArg g₂.φ (g₁.symm_apply_apply x₀)
  replace h5 : natDisc (markedPieces B P (𝔭.κ c₁)) (piecePts B.special (𝔭.κ c₁)) ((𝔭.f c₁).f x) ρ ⊆ range (compι (Y (𝔭.κ c₁)) C₁).f :=
    (congrArg (fun z => natDisc (markedPieces B P (𝔭.κ c₁)) (piecePts B.special (𝔭.κ c₁)) z ρ) h3).symm.subset.trans h5
  replace h6 : (fun p => (compι (Y (𝔭.κ c₂)) C₂).f ((g₁.symm.trans g₂).φ p)) '' ((compι (Y (𝔭.κ c₁)) C₁).f ⁻¹' natDisc (markedPieces B P (𝔭.κ c₁)) (piecePts B.special (𝔭.κ c₁)) ((𝔭.f c₁).f x) ρ) =
      natDisc (markedPieces B P (𝔭.κ c₂)) (piecePts B.special (𝔭.κ c₂)) ((𝔭.f c₂).f (g.φ x)) ρ :=
    (congrArg (fun z => (fun p => (compι (Y (𝔭.κ c₂)) C₂).f ((g₁.symm.trans g₂).φ p)) '' ((compι (Y (𝔭.κ c₁)) C₁).f ⁻¹' natDisc (markedPieces B P (𝔭.κ c₁)) (piecePts B.special (𝔭.κ c₁)) z ρ)) h3).symm.trans
      (h6.trans (congrArg (fun z => natDisc (markedPieces B P (𝔭.κ c₂)) (piecePts B.special (𝔭.κ c₂)) z ρ) ((congrArg (compι (Y (𝔭.κ c₂)) C₂).f h7).trans h4)))
  let D₁ : Set (Y (𝔭.κ c₁)).S := natDisc (markedPieces B P (𝔭.κ c₁)) (piecePts B.special (𝔭.κ c₁)) ((𝔭.f c₁).f x) ρ
  -- the points of the disc of `C`
  have key : ∀ p, (compι (Y (𝔭.κ c₂)) C₂).f ((g₁.symm.trans g₂).φ (g₁.φ p)) = (𝔭.f c₂).f (g.φ ((compι (Y' c₁) _).f p)) := fun p =>
    (congrArg (fun z => (compι (Y (𝔭.κ c₂)) C₂).f (g₂.φ z)) (g₁.symm_apply_apply p)).trans (h2 p)
  have hsurj : ∀ q, ∃ p, g₁.φ p = q := fun q => ⟨g₁.symm.φ q, g₁.apply_symm_apply q⟩
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q', hq'⟩ := h5 hp
    obtain ⟨p', rfl⟩ := hsurj q'
    obtain rfl : (compι (Y' c₁) _).f p' = p := (𝔭.f c₁).inj ((h1 p').symm.trans hq')
    refine h6.subset ⟨g₁.φ p', ?_, key p'⟩
    have h8 : (𝔭.f c₁).f ((compι (Y' c₁) (ConnectedComponents.mk x)).f p') ∈ D₁ := hp
    have h9 : (compι (Y (𝔭.κ c₁)) C₁).f (g₁.φ p') ∈ D₁ := by rw [hq']; exact h8
    exact h9
  · intro hz
    obtain ⟨q', hq', h8⟩ := h6.superset hz
    obtain ⟨p', rfl⟩ := hsurj q'
    refine ⟨(compι (Y' c₁) _).f p', ?_, (𝔭.f c₂).inj ((key p').symm.trans h8)⟩
    have h9 : (compι (Y (𝔭.κ c₁)) C₁).f (g₁.φ p') ∈ D₁ := hq'
    have h10 : (𝔭.f c₁).f ((compι (Y' c₁) (ConnectedComponents.mk x)).f p') ∈ D₁ := (congrArg (· ∈ D₁) (h1 p')).mp h9
    exact h10

end PieceEmbs

end SFT
