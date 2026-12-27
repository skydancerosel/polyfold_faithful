import SFT.Perturbation.UniqueSurfacesMarks
import SFT.Perturbation.UniqueSurfacesMember

/-!
# The images of the pieces over the components of the joined domain

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 3.

A decomposition divides the glued part `R` of the building into the images `R_i` of the pieces over the components `W_i` of the joined domain.

It is not used that a piece is connected, only that it has one floor (`top = 0`); the connected surfaces in `range_eq_of_iUnion` are the `W_i`.

* `JoinedFamily.Placed.idx_eq`: the sets `R_i` are disjoint; `iUnion_imageOver`: their union is `R`.
* **`JoinedFamily.Placed.imageOver_eq`**: for two exact decompositions of the same shape for which `R_i` meets `R'_i`, the sets `R_i`, `R'_i` and the nodes over `W_i` correspond to each other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L L' : ℝ} {d d' : p.floorPieces → DiscFam δ} {β β' : p.floorPieces → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ}
  {Λ₀ : Type} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] [FiniteDimensional ℝ Λ₀]
  {q q' : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {hq' : ∀ b, q' b ∈ (Xb b).O}

namespace JoinedFamily

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} {𝓙 : JoinedFamily D} {tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)}

/-- Joined ends lie over the same component. -/
theorem idx_of_joined (𝓙 : JoinedFamily D) {e e' : Σ b, (NodedSurface.sigma (Xb b).Y).S} (h : Joined Φb e e') : (𝓙.𝔭 e.1).κ e.2.1 = (𝓙.𝔭 e'.1).κ e'.2.1 := by
  have h1 := fst_eq_of_mem_nodes_sigma ((D.nodes e.1 e.2 e'.1 e'.2).2 (Or.inr h))
  let k : 𝓙.Idx ((𝓙.𝔭 e.1).κ e.2.1) := ⟨e.1, e.2.1, rfl⟩
  let k' : 𝓙.Idx ((𝓙.𝔭 e'.1).κ e'.2.1) := ⟨e'.1, e'.2.1, rfl⟩
  exact (congrArg Sigma.fst (𝓙.cutMap_spec _ k e.2.2)).symm.trans (h1.trans (congrArg Sigma.fst (𝓙.cutMap_spec _ k' e'.2.2)))

namespace Placed

variable {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {M M' : ℝ} {G G' : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l l' : Λ₀} {ε ε' : ℝ}
  {𝔡' : Decomposition ρ L' d' β' α'} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))}

/-- The image `R_i` of the pieces over `W_i`. -/
def imageOver (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (i : D.I₀) : Set α.dom.S := 𝔡.Θ '' (𝔡.𝔓.dom (endDiscs 𝔡.φ) 𝔡.r univ ∩ range (𝓙.place Pl.θ i))

/-- **The images over different components are disjoint.** -/
theorem idx_eq (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) {i i' : D.I₀} {t : α.dom.S} (h : t ∈ Pl.imageOver i) (h' : t ∈ Pl.imageOver i') : i = i' := by
  obtain ⟨_, ⟨hy, y, rfl⟩, rfl⟩ := h
  obtain ⟨_, ⟨hy', y', rfl⟩, h1⟩ := h'
  rcases (𝔡.gluing.eq_iff _ hy _ hy').1 h1.symm with h2 | ⟨e, he, -, ⟨h3, -⟩, ⟨h4, -⟩, -⟩
  · exact 𝓙.place_idx Pl.θ h2
  · obtain ⟨e, rfl⟩ := exists_endAt Ψ (𝔡.ends he)
    obtain ⟨e', he', h5⟩ := (Pl.adapted.mem _ e.2).1 he
    have h6 : 𝔡.𝔓.σ (endAt Ψ e) = endAt Ψ ⟨e', he'⟩ := Pl.adapted.partner _ e.2 _ he' h5
    rw [h6] at h4
    exact (𝓙.idx_of_mem_disc tr 𝔡 Ψ Pl.piece e h3).symm.trans ((𝓙.idx_of_joined h5).trans (𝓙.idx_of_mem_disc tr 𝔡 Ψ Pl.piece ⟨e', he'⟩ h4))

theorem iUnion_imageOver (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) : ⋃ i, Pl.imageOver i = 𝔡.R := by
  ext t; constructor
  · intro h
    obtain ⟨i, y, ⟨hy, -⟩, rfl⟩ := mem_iUnion.1 h
    exact (𝔡.gluing.onto _).2 ⟨y, hy, rfl⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := (𝔡.gluing.onto t).1 h
    obtain ⟨i, z, hz⟩ := 𝓙.exists_place Pl.θ y
    exact mem_iUnion.2 ⟨i, y, ⟨hy, z, hz⟩, rfl⟩

/-- **The images over each component, with their nodes, are the same** for two exact decompositions of the same shape, if they meet. -/
theorem imageOver_eq (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M' G' l' ε') {Ξ : Building.Iso α α'} (h : 𝔡.SameShape 𝔡' Ξ Ψ Ψ') {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} {N' : ∀ b, ∀ y : (β' b).dom.S, Set (CoordAt (β' b).dom y)}
    (hE : 𝔡.IsExact N) (hE' : 𝔡'.IsExact N') (hβ : ∀ b, (β b).data.top = 0) (hβ' : ∀ b, (β' b).data.top = 0) (u u' : ∀ i, (𝓙.𝓕.T.F i).Param)
    (hin : ∀ i (k : 𝓙.Idx i) e, (𝓙.idxParam tr q i k).1.1 e = (u i).1 ((𝓙.cut i).nodeMap k e)) (hin' : ∀ i (k : 𝓙.Idx i) e, (𝓙.idxParam tr q' i k).1.1 e = (u' i).1 ((𝓙.cut i).nodeMap k e))
    (hcut : ∀ i, ∀ x ∉ IsCut.inner _ (𝓙.cut i), gluingConst ((u i).1 (nodeOf x)) = 0 ↔ 𝔡.𝔓.c (D.endOf Ψ i x) = 0) (hcut' : ∀ i, ∀ x ∉ IsCut.inner _ (𝓙.cut i), gluingConst ((u' i).1 (nodeOf x)) = 0 ↔ 𝔡'.𝔓.c (D.endOf Ψ' i x) = 0)
    {X X' : D.I₀ → NodalSurface 0} {f : ∀ i, (X i).S → α.dom.S} {f' : ∀ i, (X' i).S → α'.dom.S} (hf : ∀ i, Injective (f i)) (hf' : ∀ i, Injective (f' i)) (hol : ∀ i x, Intertwines (X i).j α.dom.j (f i) x) (hol' : ∀ i x, Intertwines (X' i).j α'.dom.j (f' i) x)
    (hr : ∀ i, range (f i) = Pl.imageOver i) (hr' : ∀ i, range (f' i) = Pl'.imageOver i) (hn : ∀ i, Sym2.map (f i) '' (X i).nodes = Pl.nodesOver i (u i)) (hn' : ∀ i, Sym2.map (f' i) '' (X' i).nodes = Pl'.nodesOver i (u' i))
    (hm : ∀ i, ∃ t ∈ Pl.imageOver i, Ξ.φ.φ t ∈ Pl'.imageOver i) (i : D.I₀) : Ξ.φ.φ '' Pl.imageOver i = Pl'.imageOver i ∧ Sym2.map Ξ.φ.φ '' Pl.nodesOver i (u i) = Pl'.nodesOver i (u' i) := by
  have e1 : ∀ i, range (fun x => Ξ.φ.φ (f i x)) = Ξ.φ.φ '' Pl.imageOver i := fun i => by rw [← hr i, ← range_comp]; rfl
  have e2 : ∀ i, Sym2.map (fun x => Ξ.φ.φ (f i x)) '' (X i).nodes = Sym2.map Ξ.φ.φ '' Pl.nodesOver i (u i) := fun i => by
    rw [← hn i, ← image_comp, ← Sym2.map_comp]; rfl
  have key := range_eq_of_iUnion (Y := α'.dom) (f := fun i x => Ξ.φ.φ (f i x)) (f' := f') (fun i => Ξ.φ.φ.injective.comp (hf i)) hf'
    (fun i x => Intertwines.comp (χ := Ξ.φ.φ) (θ := f i) (isLocalHolIso_iso Ξ.φ (f i x)).hol.self_of_nhds (hol i x)) hol'
    (fun i j x y hxy => Pl.idx_eq (hr i ▸ mem_range_self x) ((Ξ.φ.φ.injective hxy) ▸ hr j ▸ mem_range_self y)) (fun i j x y hxy => Pl'.idx_eq (hr' i ▸ mem_range_self x) (hxy ▸ hr' j ▸ mem_range_self y))
    (by
      rw [iUnion_congr e1, iUnion_congr hr', ← image_iUnion, Pl.iUnion_imageOver, Pl'.iUnion_imageOver]
      ext t; constructor
      · rintro ⟨s, hs, rfl⟩; exact (h.image s).2 hs
      · intro ht
        refine ⟨Ξ.φ.φ.symm t, (h.image _).1 ?_, Ξ.φ.φ.apply_symm_apply t⟩
        rw [Ξ.φ.φ.apply_symm_apply]; exact ht)
    (by
      rw [iUnion_congr e2, iUnion_congr hn', ← image_iUnion, Pl.iUnion_nodesOver u hin hcut, Pl'.iUnion_nodesOver u' hin' hcut', image_union, 𝔡.nodeSet_iso 𝔡' Ξ hE hE' Pl.adapted Pl'.adapted hβ hβ', h.endSet Pl.adapted])
    (fun i => by
      obtain ⟨t, h1, h2⟩ := hm i
      rw [← hr i] at h1; rw [← hr' i] at h2
      obtain ⟨x, rfl⟩ := h1
      obtain ⟨y, hy⟩ := h2
      exact ⟨x, y, hy.symm⟩) i
  rw [e1, e2, hr', hn'] at key
  exact key

end Placed

end JoinedFamily

end SFT
