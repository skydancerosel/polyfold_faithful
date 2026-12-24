import SFT.Building.MovingPoints
import SFT.Building.StabilizingPoints

/-!
# The family of domains of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §8.4 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248,
no. 1179, §2.1.

Let `B` be a building on the disjoint union of the noded surfaces `Y c`, and `Ξ` a finite set of additional points, invariant under the automorphisms, so that the `Y c`
with the special points and the points of `Ξ` are stable. The free negative punctures, the marked points, the free positive punctures and the points of `Ξ` are marked points
with four labels; the points with one label are not ordered.

* `markedPieces B Ξ`: the marked surfaces; `admissible_markedPieces`, `isStable_markedPieces`.
* **`isoMulti`**: an automorphism of the building is an automorphism of the marked surfaces; `isoMulti_trans`, `isoMulti_injective`.
* **`BuildingFamily B Ξ F`**: a uniformizing family for these surfaces together with discs `𝔅` at the nodal points and the free punctures, off the points of `Ξ` and `F`.
  The discs at the nodal points are those of the family, and `j(v) = j` on all discs. The discs at the free punctures are not required to be invariant.
* **`exists_buildingFamily`**: it exists, for every finite set `F`.
* **`Building.exists_family`**: for every building over a closed manifold there are such a family, constraints `K` with `Ξ = K.pts`, and a centre `v₀`, `κ(v₀) = v₀`,
  for the same discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {I : Type} [Finite I] {Y : I → NodalSurface 0}

/-! ## 1. The marked surfaces -/

/-- The labels of the marked points: `Γ⁻₀`, `M`, `Γ⁺_k` and `Ξ`. -/
inductive PointLabel where
  | neg
  | mark
  | pos
  | extra

/-- The points with a label. -/
def labelled (B : BuildingData H (NodedSurface.sigma Y)) (P : Set (NodedSurface.sigma Y).S) : PointLabel → Set (NodedSurface.sigma Y).S
  | .neg => B.neg
  | .mark => B.mark
  | .pos => B.pos
  | .extra => P

/-- **The noded surfaces `Y c` with the punctures, the marked points and the additional points `P`.** -/
def markedPieces (B : BuildingData H (NodedSurface.sigma Y)) (P : Set (NodedSurface.sigma Y).S) (c : I) : MarkedSurface PointLabel :=
  ⟨Y c, fun l => piecePts (labelled B P l) c⟩

section Marked

variable {B : BuildingData H (NodedSurface.sigma Y)} {P : Set (NodedSurface.sigma Y).S}

theorem mem_marks_markedPieces {c : I} {x : (Y c).S} :
    x ∈ (markedPieces B P c).marks ↔ (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.mark ∪ B.pos ∪ P := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    cases l
    exacts [Or.inl (Or.inl (Or.inl hl)), Or.inl (Or.inl (Or.inr hl)), Or.inl (Or.inr hl), Or.inr hl]
  · rintro (((h | h) | h) | h)
    exacts [mem_iUnion.2 ⟨.neg, h⟩, mem_iUnion.2 ⟨.mark, h⟩, mem_iUnion.2 ⟨.pos, h⟩, mem_iUnion.2 ⟨.extra, h⟩]

variable {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) (hP : P.Finite) (hPs : Disjoint P B.special)
include hB hP hPs

theorem admissible_markedPieces (c : I) : (markedPieces B P c).Admissible where
  finite := by
    have h1 : (B.neg ∪ B.mark ∪ B.pos ∪ P).Finite := ((hB.finite_neg.union hB.finite_mark).union hB.finite_pos).union hP
    exact (h1.preimage (sigma_mk_injective (β := fun c => (Y c).S) (i := c)).injOn).subset fun x hx => mem_marks_markedPieces.1 hx
  disjoint l l' hne := by
    have h1 : Pairwise fun l l' => Disjoint (labelled B P l) (labelled B P l') := by
      have e1 : Disjoint P B.neg := hPs.mono_right fun x hx => Or.inl (Or.inl (Or.inl hx))
      have e2 : Disjoint P B.mark := hPs.mono_right fun x hx => Or.inl (Or.inl (Or.inr hx))
      have e3 : Disjoint P B.pos := hPs.mono_right fun x hx => Or.inl (Or.inr hx)
      intro l l' h
      cases l <;> cases l' <;> first | exact absurd rfl h | skip
      exacts [hB.neg_mark, hB.neg_pos, e1.symm, hB.neg_mark.symm, hB.mark_pos, e2.symm, hB.neg_pos.symm, hB.mark_pos.symm, e3.symm, e1, e2, e3]
    exact disjoint_left.2 fun x hx hx' => disjoint_left.1 (h1 hne) hx hx'
  off_nodes := disjoint_left.2 fun x hx hx' => by
    have h2 : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := mem_nodalPts_sigma.2 hx'
    rcases mem_marks_markedPieces.1 hx with h | h
    · exact disjoint_left.1 hB.free_nodal h h2
    · exact disjoint_left.1 hPs h (Or.inr h2)

theorem isStable_markedPieces (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (c : I) : (markedPieces B P c).IsStable := by
  refine MarkedSurface.isStable_of_components (admissible_markedPieces hB hP hPs c) ?_
  have h1 : (markedPieces B P c).marks ∪ nodalPts (Y c) = piecePts (B.special ∪ P) c ∪ nodalPts (Y c) := by
    ext x
    refine ⟨fun h => h.elim (fun h => Or.inl ?_) Or.inr, fun h => h.elim (fun h => ?_) Or.inr⟩
    · rcases mem_marks_markedPieces.1 h with h | h
      exacts [Or.inl (Or.inl h), Or.inr h]
    · rcases h with (h | h) | h
      exacts [Or.inl (mem_marks_markedPieces.2 (Or.inl h)), Or.inr (mem_nodalPts_sigma.1 h), Or.inl (mem_marks_markedPieces.2 (Or.inr h))]
  intro x hx
  refine hst c x ?_
  unfold IsUnstableWith IsUnstableOn at hx ⊢
  have h2 : (markedPieces B P c).marks ∪ (markedPieces B P c).X.nodalPts = piecePts (B.special ∪ P) c ∪ (Y c).nodalPts := h1
  rw [← h2]; exact hx

end Marked

/-! ## 2. The automorphisms -/

section Automorphisms

variable {B : BuildingData H (NodedSurface.sigma Y)} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P : Set (NodedSurface.sigma Y).S}

/-- **An automorphism of the building which preserves `P` as an automorphism of the marked surfaces.** It may interchange the pieces and the points with one label. -/
def isoMulti (f : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) : MultiAut (markedPieces B P) :=
  ⟨f.φ, fun l => by cases l; exacts [f.neg, f.mark, f.pos, hf]⟩

theorem isoMulti_app (f : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) (c : I) (x : (Y c).S) : (isoMulti f hf).app c x = f.φ.φ ⟨c, x⟩ := rfl

theorem isoMulti_trans (f g : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) (hg : g.φ.φ '' P = P) (hfg : (f.trans g).φ.φ '' P = P) :
    isoMulti (f.trans g) hfg = isoMulti g hg * isoMulti f hf := rfl

theorem isoMulti_refl (h : (Building.Iso.refl (bld hB)).φ.φ '' P = P) : isoMulti (Building.Iso.refl (bld hB)) h = 1 := rfl

theorem isoMulti_injective {f g : Building.Iso (bld hB) (bld hB)} {hf : f.φ.φ '' P = P} {hg : g.φ.φ '' P = P} (h : isoMulti f hf = isoMulti g hg) : f = g :=
  Building.Iso.ext (congrArg Subtype.val h)

end Automorphisms

/-! ## 3. The discs -/

section Discs

variable {B : BuildingData H (NodedSurface.sigma Y)}

/-- Discs at the free punctures, for given discs at the nodal points off the free punctures and the marked points, in given neighbourhoods. -/
theorem exists_buildingDisks_of {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) (𝒟 : ∀ c, SmallDiskStructure (Y c))
    (h𝒟 : ∀ c x, Disjoint (Sigma.mk c '' (𝒟 c).cdisk x 1) (B.neg ∪ B.mark ∪ B.pos)) {U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hU : ∀ x ∈ B.neg ∪ B.pos, U x ∈ 𝓝 x) :
    ∃ 𝔅 : BuildingDisks B, 𝔅.𝒟 = 𝒟 ∧ ∀ z hz, (𝔅.free z hz).symm '' closedBall 0 1 ⊆ U z := by
  classical
  have hfin : (B.neg ∪ B.pos ∪ B.mark).Finite := (hB.finite_neg.union hB.finite_pos).union hB.finite_mark
  obtain ⟨V, hV, hVd⟩ := hfin.t2_separation
  let D : Set (NodedSurface.sigma Y).S := ⋃ p : Σ c, nodalPts (Y c), Sigma.mk p.1 '' (𝒟 p.1).cdisk p.2 1
  have hfn : ∀ c, Finite (nodalPts (Y c)) := fun c => (finite_nodalPts (Y c)).to_subtype
  have hDc : IsClosed D := isClosed_iUnion_of_finite fun p => (Topology.IsClosedEmbedding.sigmaMk (σ := fun c => (Y c).S)).isClosedMap _ (SmallDiskStructure.isClosed_cdisk p.2 le_rfl)
  have hzD : ∀ z ∈ B.neg ∪ B.pos, z ∉ D := fun z hz h => by
    obtain ⟨p, hp⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (h𝒟 p.1 p.2) hp (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr)
  have hW : ∀ z ∈ B.neg ∪ B.pos, U z ∩ V z ∩ Dᶜ ∈ 𝓝 z := fun z hz =>
    inter_mem (inter_mem (hU z hz) ((hV z).2.mem_nhds (hV z).1)) (hDc.isOpen_compl.mem_nhds (hzD z hz))
  choose φ hφ1 hφ2 hφ3 using fun (z : (NodedSurface.sigma Y).S) (hz : z ∈ B.neg ∪ B.pos) => (NodedSurface.sigma Y).exists_small_chart z (hW z hz)
  have hφ : ∀ z hz, (φ z hz).symm '' closedBall 0 1 ⊆ U z ∩ V z ∩ Dᶜ := fun z hz => by
    rintro _ ⟨w, hw, rfl⟩
    exact hφ3 z hz ((φ z hz).map_target (hφ2 z hz (closedBall_subset_closedBall (by norm_num) hw)))
  refine ⟨
    { 𝒟 := 𝒟
      free := φ
      free_hol := hφ1
      free_target := fun z hz => (closedBall_subset_closedBall (by norm_num)).trans (hφ2 z hz)
      free_disjoint := fun z hz z' hz' hne => (hVd (Or.inl hz) (Or.inl hz') hne).mono (fun x hx => (hφ z hz hx).1.2) fun x hx => (hφ z' hz' hx).1.2
      free_nodal := fun z hz c x => disjoint_left.2 fun y hy hy' => (hφ z hz hy).2 (mem_iUnion.2 ⟨⟨c, x⟩, hy'⟩)
      free_mark := fun z hz => disjoint_left.2 fun y hy hy' => by
        have h1 : z ≠ y := fun h => hz.elim (fun h2 => disjoint_left.1 hB.neg_mark h2 (h ▸ hy')) fun h2 => disjoint_left.1 hB.mark_pos (h ▸ hy') h2
        exact disjoint_left.1 (hVd (Or.inl hz) (Or.inr hy') h1) (hφ z hz hy).1.2 (hV y).1
      node_mark := fun c x => (h𝒟 c x).mono_right fun y hy => Or.inl (Or.inr hy) }, rfl, fun z hz x hx => (hφ z hz hx).1.1⟩

/-- **A uniformizing family of the domain with the additional points `P`, and discs**, off the points of `P` and of a finite set `F`. -/
structure BuildingFamily (B : BuildingData H (NodedSurface.sigma Y)) (P F : Set (NodedSurface.sigma Y).S) where
  /-- the deformations and the discs of the pieces, equal for isomorphic pieces -/
  S : GluingSystem (markedPieces B P)
  /-- the uniformizing families -/
  T : FamilySystem S
  /-- the discs at the nodal points and at the free punctures -/
  𝔅 : BuildingDisks B
  complex : ∀ c, (S.G c).𝔡.IsStronglyComplex
  /-- the discs at the nodal points are those of the family -/
  discs : ∀ c, 𝔅.𝒟 c = (S.G c).𝒟
  /-- `j(v) = j` on the discs at the free punctures -/
  free_agrees : ∀ z hz c x, (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ (𝔅.free z hz).symm '' closedBall 0 1 → ∀ v ∈ (S.G c).𝔡.V, ((S.G c).𝔡.j v).J x = (Y c).j.J x
  /-- the discs contain no other special points and no points of `P` and `F` -/
  off : ∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, ∀ y ∈ F ∪ P, y ∈ (𝔅.chart x).symm '' closedBall 0 1 → y = x

/-- **The family exists.** -/
theorem exists_buildingFamily {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) {P F : Set (NodedSurface.sigma Y).S} (hP : P.Finite) (hPs : Disjoint P B.special)
    (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (hF : F.Finite) : Nonempty (BuildingFamily B P F) := by
  have hα := admissible_markedPieces hB hP hPs
  have hs := isStable_markedPieces hB hP hPs hst
  -- the discs at the nodal points are off all points which are not nodal
  let R : Set (NodedSurface.sigma Y).S := (B.neg ∪ B.mark ∪ B.pos ∪ (F ∪ P)) \ (NodedSurface.sigma Y).nodalPts
  have hRf : R.Finite := ((((hB.finite_neg.union hB.finite_mark).union hB.finite_pos).union (hF.union hP)).subset sdiff_subset)
  have hmk : ∀ c, Injective fun x : (Y c).S => (⟨c, x⟩ : (NodedSurface.sigma Y).S) := fun c => sigma_mk_injective (β := fun c => (Y c).S)
  obtain ⟨S, h1, h2⟩ := exists_gluingSystem hα hs (N := fun c => (piecePts R c)ᶜ) (fun c => ((hRf.preimage (hmk c).injOn).isClosed).isOpen_compl)
    fun c x hx h => h.2 (mem_nodalPts_sigma.2 hx)
  obtain ⟨T, -⟩ := S.exists_familySystem hα hs (W := fun _ => univ) fun _ => univ_mem
  have h3 : ∀ c x, ∀ y ∈ Sigma.mk c '' (S.G c).𝒟.cdisk x 1, y ∉ R := fun c x => by
    rintro _ ⟨y, hy, rfl⟩ h
    exact h2 c (SmallDiskStructure.mem_union.2 ⟨x, hy⟩) h
  -- the discs at the free punctures
  choose U hUo hUZ hUj using fun c => (S.G c).𝔡.constant
  have hUn : ∀ z ∈ B.neg ∪ B.pos, {y : (NodedSurface.sigma Y).S | y.2 ∈ U y.1} ∩ ((F ∪ P) \ {z})ᶜ ∈ 𝓝 z := fun z hz => by
    refine inter_mem (IsOpen.mem_nhds (isOpen_sigma_iff.2 hUo) (hUZ z.1 (Or.inl ?_)))
      ((((hF.union hP).subset sdiff_subset).isClosed).isOpen_compl.mem_nhds fun h => h.2 rfl)
    exact mem_marks_markedPieces.2 (Or.inl (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr))
  obtain ⟨𝔅, h4, h5⟩ := exists_buildingDisks_of hB (fun c => (S.G c).𝒟) (fun c x => disjoint_left.2 fun y hy hy' =>
    h3 c x y hy ⟨Or.inl hy', fun h => disjoint_left.1 hB.free_nodal hy' h⟩) hUn
  refine ⟨⟨S, T, 𝔅, h1, fun c => congrFun h4 c, fun z hz c x hx v hv => hUj c v hv x (h5 z hz hx).1, fun x hx y hy hyx => ?_⟩⟩
  by_cases hf : x ∈ B.neg ∪ B.pos
  · rw [chart_free hf] at hyx
    by_contra hne
    exact (h5 x hf hyx).2 ⟨hy, hne⟩
  · have hn : x.2 ∈ nodalPts (Y x.1) := (free_or_nodal hx).resolve_left hf
    obtain ⟨c, x⟩ := x
    rw [chart_nodal' (𝔅 := 𝔅) ⟨x, hn⟩ hf, image_nodal, congrFun h4 c] at hyx
    have h6 : y ∈ (NodedSurface.sigma Y).nodalPts := by
      by_contra h; exact h3 c _ y hyx ⟨Or.inr hy, h⟩
    obtain ⟨p, hp, rfl⟩ := hyx
    exact congrArg (Sigma.mk c) (congrArg Subtype.val (SmallDiskStructure.eq_of_mem (SmallDiskStructure.self_mem_cdisk ⟨p, mem_nodalPts_sigma.1 h6⟩ zero_le_one) hp))

namespace BuildingFamily

variable {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F)

/-- `j(v) = j` on all closed discs. -/
theorem agrees_nodal (o : 𝓕.T.Par) (c : I) : (𝓕.𝔅.𝒟 c).AgreesOn ((𝓕.S.G c).𝔡.j (o c).1.2) := by
  rw [𝓕.discs c]; exact (𝓕.T.F c).agreesOn (o c)

/-- The points of `P` and `F` which are not special lie in no disc. -/
theorem notMem_disc {x y : (NodedSurface.sigma Y).S} (hx : x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (hy : y ∈ F ∪ P) (h : y ∉ B.special) :
    y ∉ (𝓕.𝔅.chart x).symm '' closedBall 0 1 := fun h1 =>
  h (𝓕.off x hx y hy h1 ▸ union_subset BuildingData.punct_subset_special subset_union_right hx)

end BuildingFamily

end Discs

/-! ## 4. Members of the family -/

namespace ParamSystem

variable {L : Type} {α : I → MarkedSurface L} {S : GluingSystem α}

/-- **In every neighbourhood of `0` there are members with all gluing parameters different from `0`.** -/
theorem exists_ne_zero (T : ParamSystem S) {W : Set T.Par} (hW : W ∈ 𝓝 0) : ∃ o ∈ W, (∀ c, (o c).1.2 = 0) ∧ ∀ c p, (o c).1.1 p ≠ 0 := by
  let γ : ∀ c, ℝ → (S.G c).Param := fun c t => (fun _ => (t : ℂ), 0)
  have h1 : ∀ c, Continuous (γ c) := fun c => (continuous_pi fun _ => Complex.continuous_ofReal).prodMk continuous_const
  have h2 : ∀ c, γ c 0 = 0 := fun c => Prod.ext (funext fun _ => Complex.ofReal_zero) rfl
  have h3 : ∀ c, ∀ᶠ t in 𝓝 (0 : ℝ), γ c t ∈ T.O c := fun c => (h1 c).continuousAt.eventually ((T.isOpen_O c).mem_nhds (by rw [h2]; exact T.zero_mem c))
  classical
  let o : ℝ → T.Par := fun t c => if h : γ c t ∈ T.O c then ⟨γ c t, h⟩ else 0
  have h4 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c, (o t c).1 = γ c t := (eventually_all.2 h3).mono fun t ht c => congrArg Subtype.val (dif_pos (ht c))
  have h5 : ContinuousAt o 0 := continuousAt_pi.2 fun c => Topology.IsInducing.subtypeVal.continuousAt_iff.2
    ((h1 c).continuousAt.congr (h4.mono fun t ht => (ht c).symm))
  have h6 : o 0 = 0 := funext fun c => Subtype.ext ((h4.self_of_nhds c).trans (h2 c))
  have h7 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), o t ∈ W ∧ (∀ c, (o t c).1 = γ c t) ∧ t ≠ 0 :=
    ((h5.eventually (by rw [h6]; exact hW)).filter_mono nhdsWithin_le_nhds).and ((h4.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨t, b1, b2, b3⟩ := h7.exists
  exact ⟨o t, b1, fun c => congrArg Prod.snd (b2 c), fun c p => by rw [b2 c]; exact Complex.ofReal_ne_zero.2 b3⟩

end ParamSystem

/-! ## 5. Every building -/

/-- **The family of domains with constraints, for every building over a closed manifold.** The building is written on a finite family of nodal surfaces `Y c`; there are
base parametrizations, invariant anchor sets `Υ`, constraints `K`, a uniformizing family of the domain with the additional points `K.pts`, with its discs, and a centre `v₀`. The
automorphisms of the building act on the family by `isoMulti`. -/
theorem Building.exists_family [T2Space Q] [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) :
    ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ) (N : ℕ)
      (L : BaseLoops (α.data.pull e) N) (ℛ : RN N → RN N) (O₁ : Set (RN N)) (A : Anchors (α.data.pull e)) (P : Finset (NodedSurface.sigma Y).S)
      (𝓕 : BuildingFamily (α.data.pull e) P (⋃ i, A.Υ i)) (K : Constraints (E := E) 𝓕.𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0),
      K.pts = P ∧ (ContDiff ℝ ∞ ℛ ∧ IsOpen O₁ ∧ range L.emb ⊆ O₁ ∧ (∀ q, ℛ (L.emb q) = L.emb q) ∧ ∀ y ∈ O₁, ℛ y ∈ range L.emb) ∧
      (∀ i, ∀ x ∈ A.Υ i, ¬ (α.data.pull e).IsTrivialCyl x ∧ x ∉ (α.data.pull e).special) ∧
      (∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i) ∧
      IsCenter 𝓕.𝔅 L v₀ ∧ (∀ c, HasStableComponents (Y c) (piecePts ((α.data.pull e).special ∪ P) c)) ∧
      (∀ z ∈ P, z ∉ (α.data.pull e).special ∧ (∀ i, z ∉ A.Υ i) ∧ ConstraintAt A hB (K.type z) z ∧
        ((K.type z).lev = none → (α.data.pull e).u z ∉ (α.data.pull e).circles ∧ (α.data.pull e).u z ∉ (α.data.pull e).u '' (α.data.pull e).special)) ∧
      (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ ∧ f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P) ∧ v₀ ∈ K.dom L hB ∧ K.kap L hB v₀ = v₀ := by
  obtain ⟨I, hI, Y, e, hB, N, L, ℛ, O₁, A, 𝔅₀, K₀, v, h1, h2, h3, -, h5, h6, -, h8, -, -⟩ := α.exists_stabilizing_constraints δ
  have hPs : Disjoint (K₀.pts : Set (NodedSurface.sigma Y).S) (α.data.pull e).special := disjoint_left.2 fun z hz => (h6 z hz).1
  obtain ⟨𝓕⟩ := exists_buildingFamily hB K₀.pts.finite_toSet hPs h5 (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet)
  obtain ⟨v₀, hv₀⟩ := exists_center 𝓕.𝔅 L hB
  obtain ⟨K, k1, k2, -, k4, k5, k6⟩ := exists_constraints hB 𝓕.𝔅 L A h3 K₀.pts (fun f z hz => ((h8 f).pts z).1 hz)
    (fun z hz x hx => 𝓕.notMem_disc hx (Or.inr hz) (h6 z hz).1) (fun z hz => (h6 z hz).2.1) K₀.type (fun f z hz => (h8 f).type z hz)
    (fun z hz => (h6 z hz).2.2.1) (U := fun _ => univ) (fun _ _ => univ_mem) hv₀
  refine ⟨I, hI, Y, e, hB, N, L, ℛ, O₁, A, K₀.pts, 𝓕, K, v₀, k1, h1, h2, h3, hv₀, h5, fun z hz => ?_, fun f => ⟨k4 f, ?_⟩, k5, k6⟩
  · rw [k2]; exact h6 z hz
  · ext y
    obtain ⟨z, rfl⟩ := f.φ.surjective y
    exact f.φ.injective.mem_set_image.trans ((h8 f).pts z)

end SFT
