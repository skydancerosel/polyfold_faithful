import SFT.Perturbation.UniqueSurfacesCentre
import SFT.Building.CutDeformation
import SFT.Perturbation.RestrictFamilyDiscs
import SFT.Building.CylPlus

/-!
# The family of the joined domain, and its restrictions to the pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

`P = ⨆ W_i` is the domain of a building `p` without its trivial cylinders, `Z_b` are the surfaces of the charts `X_b` at the pieces of `p`.

* `JoinedFamily`: a natural family of `P`, and its restrictions to the `Z_b`; **`exists_joinedFamily`**. The family of the chart `X_b` itself need not be a restriction of a family of `P`.
* `JoinedFamily.cutMap`: the surface `W_i` is cut into the surfaces of the `X_b` which lie in it; **`JoinedFamily.isCut`**, `JoinedFamily.isDiscs`.
* **`JoinedFamily.exists_lam`**: the deformations of `W_i` are the products of the deformations of these surfaces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}

/-- **A natural family of the joined domain and its restrictions to the surfaces of the `X_b`.** -/
structure JoinedFamily (D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)) where
  𝓕 : BuildingFamily D.data D.pts ∅
  ρ : ℝ
  nat : 𝓕.IsNat ρ
  𝔭 : ∀ b, PieceEmbs (D.e b)
  𝓕' : ∀ b, BuildingFamily (Xb b).B (D.e b ⁻¹' D.pts) (D.e b ⁻¹' ∅)
  nat' : ∀ b c, IsNatural ((𝓕' b).S.G c).𝔡 ∧ IsSplit ((𝓕' b).S.G c).𝔡
  restr : ∀ b, DiscRestr (𝓕' b).𝔅 𝓕.𝔅 (D.e b)
  /-- the coordinates at the nodal points are those of `𝓕`, with their domains -/
  discs : ∀ b c (x : nodalPts ((Xb b).Y c)) y, (((𝓕' b).S.G c).𝒟.chart x) y = 𝓕.𝔅.chart (D.e b ⟨c, x.1⟩) (D.e b ⟨c, y⟩) ∧ (y ∈ (((𝓕' b).S.G c).𝒟.chart x).source ↔ D.e b ⟨c, y⟩ ∈ (𝓕.𝔅.chart (D.e b ⟨c, x.1⟩)).source)

/-- **The families exist**, with discs in given neighbourhoods. -/
theorem exists_joinedFamily (D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)) {V : (NodedSurface.sigma D.W).S → Set (NodedSurface.sigma D.W).S} (hV : ∀ z, V z ∈ 𝓝 z) :
    ∃ 𝓙 : JoinedFamily D, ∀ z ∈ D.data.punct ∪ (NodedSurface.sigma D.W).nodalPts, (𝓙.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z := by
  obtain ⟨𝓕, ρ, h1, h2⟩ := D.marked.exists_natFamily D.finite_pts D.disjoint_pts D.hasStable finite_empty hV
  choose 𝔭 _ using fun b => (D.exists_embs b).elim fun 𝔭 => (⟨𝔭, trivial⟩ : ∃ _ : PieceEmbs (D.e b), True)
  choose 𝓕' h3 h4 h5 using fun b => h1.exists_restrict_discs (Xb b).hB D.finite_pts D.disjoint_pts D.hasStable (D.restr b) (𝔭 b)
  exact ⟨⟨𝓕, ρ, h1, 𝔭, 𝓕', h3, h4, h5⟩, h2⟩

namespace JoinedFamily

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} (𝓙 : JoinedFamily D)

/-- The surfaces `(Z_b)_c` of the `X_b` which lie in `W_i`. -/
structure Idx (i : D.I₀) where
  b : p.floorPieces
  c : (Xb b).I
  eq : (𝓙.𝔭 b).κ c = i

theorem Idx.ext' {i : D.I₀} {k k' : 𝓙.Idx i} (h : (⟨k.b, k.c⟩ : Σ b, (Xb b).I) = ⟨k'.b, k'.c⟩) : k = k' := by
  obtain ⟨b, c, h1⟩ := k
  obtain ⟨b', c', h2⟩ := k'
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq h3
  rfl

instance (i : D.I₀) : Fintype (𝓙.Idx i) := by
  have : Finite (𝓙.Idx i) := Finite.of_injective (fun k => (⟨k.b, k.c⟩ : Σ b, (Xb b).I)) fun _ _ h => Idx.ext' 𝓙 h
  exact Fintype.ofFinite _

/-- The surface `k`. -/
abbrev surf (i : D.I₀) (k : 𝓙.Idx i) : NodalSurface 0 := (Xb k.b).Y k.c

theorem exists_cutMap (i : D.I₀) (x : Σ k, (𝓙.surf i k).S) : ∃ y : (D.W i).S, D.e x.1.b ⟨x.1.c, x.2⟩ = ⟨i, y⟩ := by
  obtain ⟨⟨b, c, rfl⟩, x⟩ := x
  exact ⟨_, (𝓙.𝔭 b).spec c x⟩

/-- **The surfaces of the `X_b` in `W_i`.** -/
def cutMap (i : D.I₀) (x : (NodedSurface.sigma (𝓙.surf i)).S) : (D.W i).S := (𝓙.exists_cutMap i x).choose

theorem cutMap_spec (i : D.I₀) (k : 𝓙.Idx i) (x : (𝓙.surf i k).S) : D.e k.b ⟨k.c, x⟩ = ⟨i, 𝓙.cutMap i ⟨k, x⟩⟩ := (𝓙.exists_cutMap i ⟨k, x⟩).choose_spec

/-- Every point of `W_i` lies on one of the surfaces. -/
theorem exists_cutMap_eq (i : D.I₀) (y : (D.W i).S) : ∃ k x, 𝓙.cutMap i ⟨k, x⟩ = y := by
  obtain ⟨b, ⟨c, x⟩, h⟩ := D.surj ⟨i, y⟩
  have h1 : (𝓙.𝔭 b).κ c = i := congrArg Sigma.fst (((𝓙.𝔭 b).spec c x).symm.trans h)
  exact ⟨⟨b, c, h1⟩, x, sigma_mk_injective (β := fun c => (D.W c).S) ((𝓙.cutMap_spec i ⟨b, c, h1⟩ x).symm.trans h)⟩

/-- **`W_i` is cut into the surfaces of the `X_b` which lie in it.** -/
theorem isCut (i : D.I₀) : IsCut (D.W i) (𝓙.surf i) (𝓙.cutMap i) where
  emb := by
    have h1 : ∀ k : 𝓙.Idx i, NodedSurface.IsEmb (X := ofNodal (D.W i)) (Y := ofNodal (𝓙.surf i k)) fun x => 𝓙.cutMap i ⟨k, x⟩ := fun k =>
      (isEmb_sigmaMk (Z := D.W) i).factor (((D.restr k.b).emb).comp (isEmb_sigmaMk (Z := (Xb k.b).Y) k.c)) fun x => (𝓙.cutMap_spec i k x).symm
    have h2 := NodedSurface.isEmb_dDesc (𝒴 := fun k => ofNodal (𝓙.surf i k)) h1 fun k k' y y' h => by
      have h3 := (𝓙.cutMap_spec i k y).trans ((congrArg (Sigma.mk i) h).trans (𝓙.cutMap_spec i k' y').symm)
      have h4 := D.inj h3
      exact Idx.ext' 𝓙 <| congrArg (fun w : Σ b, (NodedSurface.sigma (Xb b).Y).S => (⟨w.1, w.2.1⟩ : Σ b, (Xb b).I)) h4
    exact ⟨h2.emb, h2.smooth, h2.inv, h2.holo⟩
  surj y := by
    obtain ⟨k, x, h⟩ := 𝓙.exists_cutMap_eq i y
    exact ⟨⟨k, x⟩, h⟩
  nodes x y h := by
    obtain ⟨k, z, rfl, rfl⟩ := mem_nodes_sigma.1 h
    have h1 := (D.nodes k.b ⟨k.c, z.1⟩ k.b ⟨k.c, (partner z).1⟩).2 (Or.inl ⟨rfl, mem_nodes_sigma.2 ⟨k.c, z, rfl, rfl⟩⟩)
    rw [𝓙.cutMap_spec, 𝓙.cutMap_spec] at h1
    obtain ⟨i', w, h2, h3⟩ := mem_nodes_sigma.1 h1
    obtain rfl : i = i' := congrArg Sigma.fst h2
    rw [sigma_mk_injective (β := fun c => (D.W c).S) h2, sigma_mk_injective (β := fun c => (D.W c).S) h3]
    exact pair_mem w

/-- The marked surface `k`, with the family of `X_b`. -/
abbrev piece (i : D.I₀) (k : 𝓙.Idx i) : MarkedSurface PointLabel := markedPieces (Xb k.b).B (D.e k.b ⁻¹' D.pts) k.c

/-- The coordinate of the family at a nodal point of `W_i`. -/
theorem chart_eq (i : D.I₀) (y : nodalPts (D.W i)) : 𝓙.𝓕.𝔅.chart ⟨i, y.1⟩ = sigmaChart i ((𝓙.𝓕.S.G i).𝒟.chart y) := by
  have h1 : (⟨i, y.1⟩ : (NodedSurface.sigma D.W).S) ∉ D.data.neg ∪ D.data.pos := fun h =>
    disjoint_left.1 D.marked.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 y.2)
  rw [BuildingDisks.chart_nodal' y h1, 𝓙.𝓕.discs i]

/-- The coordinate of a restriction at a nodal point. -/
theorem chart_restr (b : p.floorPieces) (c : (Xb b).I) (x : nodalPts ((Xb b).Y c)) : (𝓙.𝓕' b).𝔅.chart ⟨c, x.1⟩ = sigmaChart c (((𝓙.𝓕' b).S.G c).𝒟.chart x) := by
  have h2 : (⟨c, x.1⟩ : (NodedSurface.sigma (Xb b).Y).S) ∉ (Xb b).B.neg ∪ (Xb b).B.pos := fun h =>
    disjoint_left.1 (Xb b).hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2)
  rw [BuildingDisks.chart_nodal' x h2, (𝓙.𝓕' b).discs]

/-- **The discs of the restrictions are the discs of the family.** -/
theorem isDiscs (i : D.I₀) : (𝓙.isCut i).IsDiscs (𝓙.𝓕.S.G i).𝒟 fun k => ((𝓙.𝓕' k.b).S.G k.c).𝒟 := fun k x => by
  have h0 : D.e k.b ⟨k.c, x.1⟩ = ⟨i, ((𝓙.isCut i).pt k x).1⟩ := 𝓙.cutMap_spec i k x.1
  have h1 : 𝓙.𝓕.𝔅.chart (D.e k.b ⟨k.c, x.1⟩) = sigmaChart i ((𝓙.𝓕.S.G i).𝒟.chart ((𝓙.isCut i).pt k x)) := by rw [h0, 𝓙.chart_eq]
  refine ⟨fun y => ?_, fun y => ?_, fun w hw => ?_⟩
  · refine (𝓙.discs k.b k.c x y).1.trans ?_
    rw [h1, 𝓙.cutMap_spec]
    exact sigmaChart_apply (Y := D.W) i _ _
  · refine (𝓙.discs k.b k.c x y).2.trans ?_
    rw [h1, 𝓙.cutMap_spec]
    refine (iff_of_eq (congrArg (_ ∈ ·) (sigmaChart_source (Y := D.W) i _))).trans ?_
    exact (sigma_mk_injective (β := fun c => (D.W c).S)).mem_set_image
  · have hx : (⟨k.c, x.1⟩ : (NodedSurface.sigma (Xb k.b).Y).S) ∈ (NodedSurface.sigma (Xb k.b).Y).nodalPts := mem_nodalPts_sigma.2 x.2
    have h3 := 𝓙.restr k.b ⟨k.c, x.1⟩ (Or.inr hx) w (mem_closedBall_zero_iff.2 hw)
    have h4 : ((𝓙.𝓕' k.b).𝔅.chart ⟨k.c, x.1⟩).symm w = ⟨k.c, (((𝓙.𝓕' k.b).S.G k.c).𝒟.chart x).symm w⟩ :=
      (congrArg (fun φ : OpenPartialHomeomorph (NodedSurface.sigma (Xb k.b).Y).S ℂ => φ.symm w) (𝓙.chart_restr k.b k.c x)).trans (sigmaChart_symm (Y := (Xb k.b).Y) k.c _ w)
    rw [h4, h1] at h3
    exact sigma_mk_injective (β := fun c => (D.W c).S) ((𝓙.cutMap_spec i k _).symm.trans (h3.trans (sigmaChart_symm (Y := D.W) i _ w)))

theorem mem_Z_cutMap (i : D.I₀) (k : 𝓙.Idx i) (x : (𝓙.surf i k).S) : 𝓙.cutMap i ⟨k, x⟩ ∈ (markedPieces D.data D.pts i).Z ↔ x ∈ (𝓙.piece i k).Z := by
  refine mem_Z_markedPieces.trans (Iff.trans ?_ mem_Z_markedPieces.symm)
  rw [← 𝓙.cutMap_spec]
  exact or_congr ((D.restr k.b).special _) Iff.rfl

/-- **The deformations of `W_i` are the products of the deformations of the surfaces in it.** -/
theorem exists_lam (i : D.I₀) : ∃ lam : ∀ k : 𝓙.Idx i, (𝓙.𝓕.S.G i).𝔡.E →L[ℂ] ((𝓙.𝓕' k.b).S.G k.c).𝔡.E, Bijective (fun v k => lam k v) ∧
    ∀ᶠ v in 𝓝 (0 : (𝓙.𝓕.S.G i).𝔡.E), ∀ k x, Intertwines (((𝓙.𝓕' k.b).S.G k.c).𝔡.j (lam k v)) ((𝓙.𝓕.S.G i).𝔡.j v) (fun x => 𝓙.cutMap i ⟨k, x⟩) x := by
  have hZ : ∀ k x, 𝓙.cutMap i ⟨k, x⟩ ∈ (markedPieces D.data D.pts i).Z ↔ x ∈ (𝓙.piece i k).Z := 𝓙.mem_Z_cutMap i
  choose lam _ h2 using fun k : 𝓙.Idx i => (𝓙.nat.natural i).exists_restrict (𝓙.nat' k.b k.c).1 ((𝓙.isCut i).pieceEmb k) (Set.ext fun x => hZ k x) fun x hx => (hZ k x).2 hx
  have hV : ∀ᶠ v in 𝓝 (0 : (𝓙.𝓕.S.G i).𝔡.E), v ∈ (𝓙.𝓕.S.G i).𝔡.V ∧ ∀ k, lam k v ∈ ((𝓙.𝓕' k.b).S.G k.c).𝔡.V := by
    refine ((𝓙.𝓕.S.G i).𝔡.isOpen_V.eventually_mem (𝓙.𝓕.S.G i).𝔡.zero_mem).and (eventually_all.2 fun k => ?_)
    have h := (lam k).continuous.tendsto 0
    rw [map_zero] at h
    exact h.eventually (((𝓙.𝓕' k.b).S.G k.c).𝔡.isOpen_V.mem_nhds ((𝓙.𝓕' k.b).S.G k.c).𝔡.zero_mem)
  have hI : ∀ᶠ v in 𝓝 (0 : (𝓙.𝓕.S.G i).𝔡.E), ∀ k x, Intertwines (((𝓙.𝓕' k.b).S.G k.c).𝔡.j (lam k v)) ((𝓙.𝓕.S.G i).𝔡.j v) (fun x => 𝓙.cutMap i ⟨k, x⟩) x := by
    filter_upwards [hV] with v hv k x
    exact ⟨tf ((𝓙.isCut i).pieceEmb k).f x, ((((𝓙.isCut i).pieceEmb k).smooth x).mdifferentiableAt (by simp)).hasMFDerivAt, fun w => h2 k v hv.1 (hv.2 k) x w⟩
  have hP : ∀ b, (D.e b ⁻¹' D.pts).Finite := fun b => D.finite_pts.preimage (D.restr b).emb.injective.injOn
  have hPs : ∀ b, Disjoint (D.e b ⁻¹' D.pts) (Xb b).B.special := fun b => disjoint_left.2 fun y h1 h2 => disjoint_left.1 D.disjoint_pts h1 (((D.restr b).special y).2 h2)
  have hst : ∀ b c, HasStableComponents ((Xb b).Y c) (piecePts ((Xb b).B.special ∪ D.e b ⁻¹' D.pts) c) := fun b => (𝓙.𝔭 b).hasStable (D.restr b) D.hasStable
  refine ⟨lam, (𝓙.isCut i).bijective_of_natural hZ (𝓙.nat.natural i) (fun k => (𝓙.nat' k.b k.c).1) (fun k : 𝓙.Idx i => admissible_markedPieces (Xb k.b).hB (hP _) (hPs _) k.c)
    (fun (k : 𝓙.Idx i) C => isStable_piece (admissible_markedPieces (Xb k.b).hB (hP _) (hPs _) k.c) (hasStable_markedPieces (hst _) k.c) C) lam hI, hI⟩

end JoinedFamily

end SFT
