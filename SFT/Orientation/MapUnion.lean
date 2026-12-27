import SFT.Orientation.MapOr
import SFT.Orientation.UnionSurf

/-!
# The orientation of the linearized operator of a map on a disjoint union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the orientation of a disjoint union is the product of the orientations); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3.

The surface `X` is the disjoint union of two open and closed parts, no nodal pair has its points in different parts, and `(a, u)` is a map on `X` with ends over periodic orbits.

* `isSplit_map`: the bundles and the terms of order zero on the parts are the restrictions.
* `LimFrames.shrink`, `LimFrames.part`: the frames on smaller neighbourhoods of the punctures, and on the parts.
* **`mapOr_union`**: the orientation for the order `x₁, …, x_r, y₁, …, y_s` of the punctures, first those of the first part, is the sum of the orientations of the two restrictions. **`mapOr_union_perm`**: any order of the punctures, with the sign of the permutation of the odd ones.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open NodedSurface EndSystem EndSystem.EndBundle Orientation SFT.Glue

namespace EndSystem.EndBundle.Frame

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The same frame on a smaller set.** -/
def shrink (Φ : B.Frame V A) (N : Set X.S) (hN : IsOpen N) : B.Frame V A :=
  { Φ with
    U := Φ.U ∩ N
    isOpen := Φ.isOpen.inter hN
    sub := inter_subset_left.trans Φ.sub
    pt := fun y hy => Φ.pt y hy.1
    off := Φ.off.imp id fun h h' => h h'.1
    smooth := fun y hy => Φ.smooth y hy.1
    smooth' := fun y hy => Φ.smooth' y hy.1
    inv := fun y hy => Φ.inv y hy.1
    proj := fun y hy => Φ.proj y hy.1
    cplx := fun y hy => Φ.cplx y hy.1 }

end EndSystem.EndBundle.Frame

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {ℓ m : ℕ}

namespace Orientation

/-! ## 1. The frames -/

section Frames

variable {I : Type} (𝒰 : W.Partition I)

/-- **The bundles and the terms of the restrictions.** -/
theorem isSplit_map : EndSystem.Partition.IsSplit 𝒰 (mapBundle 𝒜 h) (fun i => mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))) (mapTerm 𝒜 a u) fun i => mapTerm 𝒜 (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y) where
  P i y := rfl
  K i y := rfl
  A i y hy := mapTerm_restr 𝒜 h fun h' => hy ((pts_restr (𝒰.sat i)).2 h')

variable {𝒜 h 𝒰} {𝒪 : OrbitData W J a u}

/-- **The frames on smaller neighbourhoods of the punctures.** -/
def LimFrames.shrink (L : LimFrames 𝒜 h 𝒪) (N : W.Γ → Set X.S) (hN : ∀ x, IsOpen (N x)) (hx : ∀ x, x.1 ∈ N x) : LimFrames 𝒜 h 𝒪 where
  Θ x := (L.Θ x).shrink (N x) (hN x)
  at_x := L.at_x
  mem x := ⟨L.mem x, by have := hx x; rwa [← L.at_x x] at this⟩
  cx := L.cx
  loop := L.loop
  chart := L.chart
  limG := L.limG
  limL := L.limL

variable [Fintype I]

/-- **The frames on the parts.** -/
def LimFrames.part (L : LimFrames 𝒜 h 𝒪) (i : I) : LimFrames 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i)) (𝒰.orbits 𝒪 i) where
  Θ := ((isSplit_map 𝒜 h 𝒰).partFrames L.pf i).Φ
  at_x := ((isSplit_map 𝒜 h 𝒰).partFrames L.pf i).at_x
  mem := ((isSplit_map 𝒜 h 𝒰).partFrames L.pf i).mem
  cx x := L.cx (Partition.IsSplit.pt 𝒰 i x)
  loop x := L.loop (Partition.IsSplit.pt 𝒰 i x)
  chart x := congrArg (fun φ => down (𝒰.closed i) φ x.1) (L.chart (Partition.IsSplit.pt 𝒰 i x))
  limG x k m := by
    have h1 := L.limG (Partition.IsSplit.pt 𝒰 i x) k m
    rw [L.at_x] at h1
    have hφ : X.IsHolChart (L.Θ (Partition.IsSplit.pt 𝒰 i x)).φ (𝒰.val i x.1) := by have h := (L.Θ (Partition.IsSplit.pt 𝒰 i x)).hφ; rw [L.at_x] at h; exact h
    obtain ⟨s, hs⟩ := exists_polar_down hφ
    refine h1.congr (s₁ := s) fun p hp => ?_
    rw [← (hs p hp).2]; rfl
  limL x k m := by
    have h1 := L.limL (Partition.IsSplit.pt 𝒰 i x) k m
    rw [L.at_x] at h1
    have hφ : X.IsHolChart (L.Θ (Partition.IsSplit.pt 𝒰 i x)).φ (𝒰.val i x.1) := by have h := (L.Θ (Partition.IsSplit.pt 𝒰 i x)).hφ; rw [L.at_x] at h; exact h
    obtain ⟨s, hs⟩ := exists_polar_down hφ
    refine h1.congr (s₁ := s) fun p hp => ?_
    rw [← (hs p hp).2]; rfl

variable {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)}

theorem _root_.SFT.OrbitData.Uses.part {k : ℕ} {𝔉 : OrbitFrames d k} (hU : 𝒪.Uses 𝔉 m) (i : I) : (𝒰.orbits 𝒪 i).Uses 𝔉 m := ⟨fun x => hU.ψ_eq (Partition.IsSplit.pt 𝒰 i x), fun x => hU.w_eq (Partition.IsSplit.pt 𝒰 i x)⟩

/-- **The orientations of the ends of the parts.** -/
theorem LimFrames.ends_part (hℓ : 2 ≤ ℓ) (L : LimFrames 𝒜 h 𝒪) (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) (i : I) (x : (𝒰.sys i).Γ) :
    glue ((isSplit_map 𝒜 h 𝒰).near_end (𝓕 := L.pf) m ℓ hℓ i x) ((L.part (𝒰 := 𝒰) i).ends (hU.part i) hk x) = L.ends hU hk (Partition.IsSplit.pt 𝒰 i x) :=
  (glue_mapE_refl hk _ _ rfl rfl (congrArg (W.w m) (L.at_x (Partition.IsSplit.pt 𝒰 i x)).symm) _ _).trans (endCast_endCast _ _ _ _ _ _ _ _ _ _)

end Frames

/-! ## 2. The orientation -/

section Main

variable {𝒜 h} (𝒰 : W.Partition Bool) {𝒪 : OrbitData W J a u} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)}
  [DecidableEq W.Γ] [Fintype W.Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] [∀ i, Fintype (𝒰.sys i).Γ] (hℓ : 2 ≤ ℓ) (hU : 𝒪.Uses 𝔉 m) {l : ∀ i, List (𝒰.sys i).Γ} (hn : ∀ i, (l i).Nodup) (hn' : ∀ i x, x ∈ l i)

variable (𝒜 h 𝒪 m) in
/-- **The linearized operator of a disjoint union** is the direct sum of the linearized operators of the restrictions. -/
theorem near_union : Near ((isSplit_map 𝒜 h 𝒰).secU (isMatched_mapBundle 𝒜 h) (fun _ => isMatched_mapBundle 𝒜 _) (hℓ.trans (Nat.le_succ ℓ)) m) ((isSplit_map 𝒜 h 𝒰).formU hℓ m)
    (SFT.Orientation.prodOp (floorSec 𝒜 (h.restr (𝒰.sat true) (hU := 𝒰.closed true)) (𝒰.orbits 𝒪 true).hasOrbitEnds hℓ m) (floorSec 𝒜 (h.restr (𝒰.sat false) (hU := 𝒰.closed false)) (𝒰.orbits 𝒪 false).hasOrbitEnds hℓ m)) (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m) :=
  (isSplit_map 𝒜 h 𝒰).near_split (isZeroOrder_mapTerm 𝒜 h) (fun _ => isZeroOrder_mapTerm 𝒜 _) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) fun i => exists_mapFrame 𝒜 _ (𝒰.orbits 𝒪 i).hasOrbitEnds

/-- The orientation of a restriction, for the restrictions of given frames. -/
theorem isSurfOr_part (L : LimFrames 𝒜 h 𝒪) (i : Bool) (𝒞' : Cuts ((isSplit_map 𝒜 h 𝒰).partFrames L.pf i) (isMatched_mapBundle 𝒜 _) hℓ m) :
    IsSurfOr 𝒞' (isCxMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) (exists_mapFrame 𝒜 _ (𝒰.orbits 𝒪 i).hasOrbitEnds) ((L.part (𝒰 := 𝒰) i).ends (hU.part i) (hℓ.trans (Nat.le_add_right ℓ m))) (l i).reverse (mapOr 𝒜 _ hℓ (hU.part i) (hn i) (hn' i)) :=
  mapOr_spec 𝒜 _ hℓ (hU.part i) (hn i) (hn' i) (L.part i) 𝒞'

/-- The orientation for given frames, whose neighbourhoods lie in the parts. -/
theorem isSurfOr_union (L : LimFrames 𝒜 h 𝒪) (hi : ∀ i x, (L.pf.Φ (Partition.IsSplit.pt 𝒰 i x)).U ⊆ 𝒰.U i) (𝒞 : Cuts L.pf (isMatched_mapBundle 𝒜 h) hℓ m) :
    IsSurfOr 𝒞 (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) ((l false).reverse.map (Partition.IsSplit.pt 𝒰 false) ++ (l true).reverse.map (Partition.IsSplit.pt 𝒰 true))
      (glue (near_union 𝒜 h m 𝒰 𝒪 hℓ) (sumRay (mapOr 𝒜 _ hℓ (hU.part true) (hn true) (hn' true)) (mapOr 𝒜 _ hℓ (hU.part false) (hn false) (hn' false)))) := by
  have h1 := fun i => isSurfOr_part 𝒰 hℓ hU hn hn' L i ((isSplit_map 𝒜 h 𝒰).partCuts (hB' := fun i => isMatched_mapBundle 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))) 𝒞 i)
  have h2 := L.ends_part (𝒰 := 𝒰) hℓ hU (hℓ.trans (Nat.le_add_right ℓ m))
  have h3 := IsSurfOr.union (isSplit_map 𝒜 h 𝒰) hi 𝒞 (h := isCxMatched_mapBundle 𝒜 h) (hA := isZeroOrder_mapTerm 𝒜 h) (hE := exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) h2 h1
  exact h3

/-- There are frames whose neighbourhoods lie in the parts. -/
theorem exists_limFrames_part : ∃ L : LimFrames 𝒜 h 𝒪, ∀ i x, (L.pf.Φ (Partition.IsSplit.pt 𝒰 i x)).U ⊆ 𝒰.U i := by
  obtain ⟨L₀⟩ := LimFrames.nonempty 𝒜 h 𝒪
  choose j hj using fun x : W.Γ => (𝒰.cover x.1).exists
  refine ⟨L₀.shrink (fun x => (𝒰.U (j x) : Set X.S)) (fun x => (𝒰.U (j x)).isOpen) hj, fun i x => ?_⟩
  have e : j (Partition.IsSplit.pt 𝒰 i x) = i := (𝒰.cover _).unique (hj _) (pval_mem x.1)
  have e' : (𝒰.U (j (Partition.IsSplit.pt 𝒰 i x)) : Set X.S) = 𝒰.U i := by rw [e]
  exact inter_subset_right.trans e'.subset

/-- **The orientation of the linearized operator on a disjoint union** is the sum of the orientations of the restrictions, if the punctures of the first part come first. -/
theorem mapOr_union {l₀ : List W.Γ} (e : l₀ = (l true).map (Partition.IsSplit.pt 𝒰 true) ++ (l false).map (Partition.IsSplit.pt 𝒰 false)) (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) :
    glue (near_union 𝒜 h m 𝒰 𝒪 hℓ) (sumRay (mapOr 𝒜 _ hℓ (hU.part true) (hn true) (hn' true)) (mapOr 𝒜 _ hℓ (hU.part false) (hn false) (hn' false))) = mapOr 𝒜 h hℓ hU hl hl' := by
  obtain ⟨L, hi⟩ := exists_limFrames_part (h := h) (𝒜 := 𝒜) (𝒪 := 𝒪) 𝒰
  obtain ⟨𝒞, -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := L.pf) (N := fun _ => univ) fun _ => univ_mem
  have e' : (l false).reverse.map (Partition.IsSplit.pt 𝒰 false) ++ (l true).reverse.map (Partition.IsSplit.pt 𝒰 true) = l₀.reverse := by rw [e, List.map_reverse, List.map_reverse, ← List.reverse_append]
  exact eq_mapOr 𝒜 h hℓ hU hl hl' L 𝒞 (e' ▸ isSurfOr_union 𝒰 hℓ hU hn hn' L hi 𝒞)

/-- **Any order of the punctures**: the sign is that of the permutation of the odd ones. -/
theorem mapOr_union_perm {l₀ : List W.Γ} (hp : ((l true).map (Partition.IsSplit.pt 𝒰 true) ++ (l false).map (Partition.IsSplit.pt 𝒰 false)).Perm l₀) (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) :
    mapOr 𝒜 h hℓ hU hl hl' = sgZ (Weyl.koszulExp (ptPr 𝒪 𝔉) ((l true).map (Partition.IsSplit.pt 𝒰 true) ++ (l false).map (Partition.IsSplit.pt 𝒰 false)).reverse l₀.reverse)
      (glue (near_union 𝒜 h m 𝒰 𝒪 hℓ) (sumRay (mapOr 𝒜 _ hℓ (hU.part true) (hn true) (hn' true)) (mapOr 𝒜 _ hℓ (hU.part false) (hn false) (hn' false)))) := by
  rw [mapOr_union 𝒰 hℓ hU hn hn' rfl (hp.nodup_iff.2 hl) fun x => hp.mem_iff.2 (hl' x)]
  exact mapOr_perm 𝒜 h hℓ hU _ _ hp

end Main

end Orientation

end SFT
