import SFT.SectionIndex.BuildingIndex
import SFT.Building.CylRegularRepBuilding
import SFT.Perturbation.ProductPositionFaceExists
import SFT.Hamiltonian.JoinSolutions

/-!
# The index of a building is the sum of the indices of its pieces

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Proposition 1.7.1 and Section 1.7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1, 3.2 and §18.3.

A floor of a stable building consists of pieces: the components which are joined at nodes inside the floor. Some of them are trivial cylinders. The pieces which are not trivial cylinders are stable buildings with one floor.

* `sysNum`: the number `(n - 3)(2 ∑(1 - g) - 2 #D - #Γ) + s` for a surface with punctures `Γ` and nodal pairs `D`; `sysNum_add`: it is additive, for independent trivializations of the orbits; **`Building.indNum_eq_sysNum`**: for a building,
  with the interfaces as punctures of both floors, this is the number of the index formula without the marked points.
* `sysNum_cyl`: it is `0` for a trivial cylinder on which the map is `J̃`-holomorphic. A trivial cylinder has no index `HasInd`, since it is not a stable building.
* **`Building.indNum_pieces`**, **`hasInd_pieces`**: `ind D_α = ∑_p ind D_{α_p}` over the pieces which are not trivial cylinders, if `α` is `J̃`-holomorphic on its trivial cylinders.
* **`indexAdditive`**: the same as `IndexAdditive`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle EndSystem.EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The number of a surface with punctures -/

section Sys

/-- **The number of a surface with punctures and nodal pairs**: `(n - 3)(2 ∑(1 - g) - 2 #D - #Γ) + s`. -/
def sysNum (n : ℕ) {X : NodedSurface} (W : EndSystem X) (s : ℤ) : ℤ := ((n : ℤ) - 3) * (2 * halfEuler (univ : Set X.S) - 2 * W.D.ncard - W.Γ.ncard) + s

theorem halfEuler_conn (X : NodedSurface) [Nonempty X.S] : (1 + X.conn.nodes.ncard - X.conn.arithGenus : ℤ) = halfEuler (univ : Set X.S) := (NodedSurface.halfEuler_nodal X.conn).symm

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)

/-- `∑_x ε_x μ(P_x) + 2 c₁`. -/
def OrbitData.tot [Nonempty X.S] [Fintype W.Γ] (𝒪 : OrbitData W J a u) : ℤ := ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.c1 𝒜 h

/-- It does not depend on the trivializations. -/
theorem OrbitData.tot_eq [Nonempty X.S] [Fintype W.Γ] (𝒪 𝒪' : OrbitData W J a u) : 𝒪.tot 𝒜 h = 𝒪'.tot 𝒜 h := by
  obtain ⟨D⟩ := nonempty_punctChoice h
  have e1 := (𝒪.index_full_all 𝒜 h D (ℓ := 2) le_rfl 0).2
  have e2 := (𝒪'.index_full_all 𝒜 h D (ℓ := 2) le_rfl 0).2
  rw [e1] at e2
  rw [OrbitData.tot, OrbitData.tot]
  linarith

/-- The same number for equal systems. -/
theorem sysNum_congr [Nonempty X.S] {W W' : EndSystem X} (e : W = W') [i : Fintype W.Γ] [i' : Fintype W'.Γ] (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a u)
    (𝒪 : OrbitData W J a u) (𝒪' : OrbitData W' J a u) : sysNum n W (𝒪.tot 𝒜 h) = sysNum n W' (𝒪'.tot 𝒜 h') := by
  subst e
  obtain rfl : i = i' := Subsingleton.elim _ _
  rw [𝒪.tot_eq 𝒜 h 𝒪']

/-- **It is additive over the parts of the surface**, for independent trivializations at the punctures. -/
theorem sysNum_add {I : Type} [Fintype I] (𝒰 : W.Partition I) [∀ i, Nonempty (𝒰.surf i).S] [Fintype W.Γ] [∀ i, Fintype (𝒰.sys i).Γ] [Nonempty X.S] (𝒪 : OrbitData W J a u)
    (𝒪' : ∀ i, OrbitData (𝒰.sys i) J (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y))) :
    sysNum n W (𝒪.tot 𝒜 h) = ∑ i, sysNum n (𝒰.sys i) ((𝒪' i).tot 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))) := by
  have h1 : halfEuler (univ : Set X.S) = ∑ i, halfEuler (univ : Set (𝒰.surf i).S) := by
    rw [← halfEuler_conn X, 𝒰.chi_add]
    exact Finset.sum_congr rfl fun i _ => halfEuler_conn (𝒰.surf i)
  have h2 : 𝒪.tot 𝒜 h = ∑ i, (𝒪' i).tot 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i)) := 𝒰.c1_add' 𝒜 h 𝒪 𝒪'
  simp only [sysNum]
  rw [h1, h2, 𝒰.ncard_punct, 𝒰.ncard_pairs, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  rfl

end Sys

/-! ## 2. The number of a building -/

namespace Building

variable {α : Building H 3 (δ.δ 0).δ} {ψ : orbits H → SpecialCoord J (stdCS (n - 1))} {𝒪 : OrbitData (α.ends δ) J α.data.a α.data.u} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-- **The number of the index formula** in terms of the surface before gluing: at the interfaces the punctures of both floors are counted, and `μ` cancels there. -/
theorem indNum_eq_sysNum [Fintype (α.ends δ).Γ] (hl : ∀ m, α.IsLevel δ m) (h𝒪 : HasTriv ψ 𝒪) :
    α.indNum 𝒪 (𝒪.c1 𝒜 (isSmoothCylMap hl)) = sysNum n (α.ends δ) (𝒪.tot 𝒜 (isSmoothCylMap hl)) + 2 * α.data.mark.ncard := by
  have e2 : α.dom.nodalEuler univ = 2 * halfEuler (univ : Set α.dom.S) - 2 * α.dom.nodes.ncard := by
    rw [NodedSurface.nodalEuler, inter_univ, ncard_nodalPts_eq]; push_cast; ring
  rw [indNum, sysNum, OrbitData.tot, sum_mu hl 𝒪 h𝒪.iface, e2, ncard_nodes (α := α) (d := δ), ncard_ends (d := δ) hl]
  push_cast; ring

/-- The partition of the domain into the pieces of the floors, trivial cylinders included. -/
def pieceParts (α : Building H 3 (δ.δ 0).δ) : (α.ends δ).Partition α.data.inner.PieceIdx :=
  EndSystem.Partition.ofMap α.data.inner.pieceOf ((IsLocallyConstant.iff_continuous _).2 α.data.inner.continuous_pieceOf) fun x y h =>
    α.data.inner.pieceOf_eq (BuildingData.mem_inner_nodes.2 ⟨h.1, by
      have hx : x ∉ α.data.punct := h.2 x (Sym2.mem_mk_left _ _)
      rcases α.isBuilding.floor_node x y h.1 with h1 | h1 | h1
      · exact h1
      · exact absurd (Or.inl (Or.inr ⟨y, h1⟩)) hx
      · exact absurd (Or.inr (Or.inr ⟨y, h1⟩)) hx⟩)

/-- A trivial cylinder is a piece by itself. -/
theorem pieceOf_cyl {x : α.dom.S} (hx : α.data.IsTrivialCyl x) : {y | α.data.inner.pieceOf y = α.data.inner.pieceOf x} = connectedComponent x := by
  classical
  have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hC : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  refine Subset.antisymm (fun y hy => ?_) ((α.data.inner.isClopen_piece (α.data.inner.pieceOf x)).connectedComponent_subset (show x ∈ α.data.inner.pieceOf ⁻¹' {α.data.inner.pieceOf x} from rfl))
  let f : α.dom.S → ℕ := fun z => if z ∈ connectedComponent x then 1 else 0
  have hf : Continuous f := continuous_const.if (fun z hz => by
    have h1 : z ∈ frontier (connectedComponent x) := hz
    rw [hC.frontier_eq] at h1; exact h1.elim) continuous_const
  have h1 : f y = f x := NodedSurface.eq_of_pieceOf (X := α.data.inner) hf (fun a b hab => by
    have h2 := BuildingData.mem_inner_nodes.1 hab
    have h3 : ∀ z w, α.data.IsNode z w → f z = 0 := fun z w hzw => if_neg fun hz => α.isBuilding.not_isTrivialCyl_of_isNode hzw (hx.of_mem hz)
    rw [h3 a b h2, h3 b a h2.symm]) hy
  by_contra h2
  rw [show f y = 0 from if_neg h2, show f x = 1 from if_pos mem_connectedComponent] at h1
  exact zero_ne_one h1

/-- `J̃`-holomorphic at a point: the two forms. -/
theorem hol_of_crSection {x : α.dom.S} (h : α.crSection δ x = 0) (h1 : x ∉ α.data.punct) (h2 : x ∉ α.dom.nodalPts) (v : E2) :
    α.dom.tmap α.data.a α.data.u x (α.dom.j.J x v) = J.Jtilde (α.data.u x) (α.dom.tmap α.data.a α.data.u x v) := by
  have h3 := crSection_apply (d := δ) h1 h2 v
  rw [h, _root_.zero_apply] at h3
  have h4 := (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)).1 h3.symm
  rw [eq_neg_of_add_eq_zero_left h4, map_neg]
  exact (neg_eq_iff_eq_neg.2 (J.toCylJ.sq _ _)).symm

/-- The special points of a trivial cylinder are its two punctures. -/
theorem cyl_special {x : α.dom.S} (hx : α.data.IsTrivialCyl x) : ∃ z z', z ≠ z' ∧ z ∈ α.data.punct ∧ z' ∈ α.data.punct ∧ α.data.special ∩ connectedComponent x = {z, z'} := by
  obtain ⟨-, z, hz, z', hz', hne, hsp, -⟩ := hx
  exact ⟨z, z', hne, Or.inl hz, Or.inr hz', hsp⟩

/-- No marked point lies on a trivial cylinder. -/
theorem notMem_mark_cyl {x : α.dom.S} (hx : α.data.IsTrivialCyl x) : x ∉ α.data.mark := fun hm => by
  obtain ⟨z, z', -, hz, hz', hsp⟩ := cyl_special hx
  have h1 : x ∈ α.data.special ∩ connectedComponent x := ⟨Or.inl (Or.inl (Or.inr hm)), mem_connectedComponent⟩
  have h2 : x ∈ α.data.punct := by
    rw [hsp] at h1
    rcases h1 with rfl | rfl
    exacts [hz, hz']
  have hB := α.isBuilding
  have hn : x ∉ α.dom.nodalPts := fun h => disjoint_left.1 hB.free_nodal (Or.inl (Or.inr hm)) h
  rcases h2 with (h2 | ⟨w, h2⟩) | (h2 | ⟨w, h2⟩)
  · exact disjoint_left.1 hB.mark_pos hm h2
  · exact hn ⟨_, h2.1, Sym2.mem_mk_left _ _⟩
  · exact disjoint_left.1 hB.neg_mark h2 hm
  · exact hn ⟨_, h2.1, Sym2.mem_mk_right _ _⟩

/-- **The number of a trivial cylinder is `0`**, if the map is `J̃`-holomorphic there: the index of the operator with all asymptotic constants is `2`. -/
theorem sysNum_cyl [CompactSpace Q] (hl : ∀ m, α.IsLevel δ m) {x : α.dom.S} (ht : α.data.IsTrivialCyl x) {U : Opens α.dom.S} (hU : IsClosed (U : Set α.dom.S)) (hx : (U : Set α.dom.S) = connectedComponent x)
    (hol : ∀ y ∈ U, α.crSection δ y = 0) [Fintype ((α.ends δ).restr U hU).Γ] [Nonempty (α.dom.part U hU).S]
    (h : ((α.ends δ).restr U hU).IsSmoothCylMap J.Jtilde (fun y => α.data.a (pval hU y)) (fun y => α.data.u (pval hU y)))
    (𝒪 : OrbitData ((α.ends δ).restr U hU) J (fun y => α.data.a (pval hU y)) (fun y => α.data.u (pval hU y))) : sysNum n ((α.ends δ).restr U hU) (𝒪.tot 𝒜 h) = 0 := by
  obtain ⟨D⟩ := nonempty_punctChoice h
  obtain ⟨_, k⟩ := cyl_regular_component 𝒜 hl ht hU hx (fun y hy h1 h2 v => hol_of_crSection (hol y hy) h1 h2 v) D
  obtain ⟨k1, k2, -⟩ := k (ℓ := 2) le_rfl 0
  have hi : fredholmIndex ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (ℓ := 2) le_rfl 0) = 2 := by
    have h4 : finrank ℝ (_ ⧸ LinearMap.range ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (ℓ := 2) le_rfl 0).toLinearMap) = 0 := by
      have : Subsingleton (_ ⧸ LinearMap.range ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (ℓ := 2) le_rfl 0).toLinearMap) := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 k1)
      exact finrank_zero_of_subsingleton
    exact (congrArg₂ (fun a b : ℕ => (a : ℤ) - b) k2 h4).trans (by norm_num)
  have e1 := (𝒪.index_full_all 𝒜 h D (ℓ := 2) le_rfl 0).2
  rw [hi, halfEuler_conn (α.dom.part U hU)] at e1
  obtain ⟨z, z', hne, hz, hz', hsp⟩ := cyl_special ht
  have hsp' : ∀ y : (α.dom.part U hU).S, pval hU y ∈ α.data.special → pval hU y = z ∨ pval hU y = z' := fun y hy => by
    have h1 : pval hU y ∈ α.data.special ∩ connectedComponent x := ⟨hy, hx ▸ pval_mem y⟩
    rw [hsp] at h1; exact h1
  have hzU : ∀ w, w = z ∨ w = z' → ∃ y : (α.dom.part U hU).S, pval hU y = w := fun w hw => exists_pval (by
    have h1 : w ∈ α.data.special ∩ connectedComponent x := by rw [hsp]; exact hw
    change w ∈ (U : Set α.dom.S)
    rw [hx]; exact h1.2)
  -- two punctures
  have n1 : ((α.ends δ).restr U hU).Γ.ncard = 2 := by
    have h1 : pval hU '' ((α.ends δ).restr U hU).Γ = {z, z'} := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hsp' y (BuildingData.punct_subset_special hy)
      · intro hw
        obtain ⟨y, rfl⟩ := hzU w hw
        refine ⟨y, ?_, rfl⟩
        change pval hU y ∈ α.data.punct
        rcases hw with hw | hw <;> rw [hw]
        exacts [hz, hz']
    rw [← ncard_image_of_injective _ (pval_injective (hU := hU)), h1, ncard_pair hne]
  -- no pairs
  have n2 : ((α.ends δ).restr U hU).D.ncard = 0 := by
    have h1 : ((α.ends δ).restr U hU).D = ∅ := eq_empty_of_forall_notMem fun p => by
      induction p using Sym2.ind with
      | _ y y' =>
        intro hp
        have hp' : s(pval hU y, pval hU y') ∈ (α.ends δ).D := hp
        have h2 := hp'.2 _ (Sym2.mem_mk_left _ _)
        rcases hsp' y (Or.inr ⟨_, hp'.1, Sym2.mem_mk_left _ _⟩) with h3 | h3 <;> rw [h3] at h2
        exacts [h2 hz, h2 hz']
    rw [h1, ncard_empty]
  -- a sphere
  have n3 : halfEuler (univ : Set (α.dom.part U hU).S) = 1 := by
    have hs := simplyConnected_part (hU := hU) hx ht.1
    obtain ⟨y₀⟩ := (inferInstance : Nonempty (α.dom.part U hU).S)
    let _ : Unique (ConnectedComponents (α.dom.part U hU).S) :=
      { default := (y₀ : ConnectedComponents (α.dom.part U hU).S)
        uniq := fun C => by
          obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
          exact ConnectedComponents.coe_eq_coe'.2 ((hs y₀).1.symm ▸ mem_univ y) }
    have h1 : {C : ConnectedComponents (α.dom.part U hU).S | (C.out : (α.dom.part U hU).S) ∈ (univ : Set (α.dom.part U hU).S)} = univ := eq_univ_of_forall fun _ => mem_univ _
    rw [halfEuler, h1, finsum_mem_univ, finsum_unique]
    exact compWeight_of_simplyConnected (hs _).2
  rw [n1, n2, n3] at e1
  rw [sysNum, n1, n2, n3, OrbitData.tot]
  push_cast at e1 ⊢
  linarith

/-- The points of a piece with their weights are those of the building. -/
theorem restr_pieceSet (c : α.floorPieces) : (α.ends δ).restr ⟨pieceSet c, (isPart_pieceSet c).clopen.2⟩ (isPart_pieceSet c).clopen.1 = (α.piece c).ends δ := by
  have hA := α.agree_piece c
  have hp : ∀ y, α.pieceIncl c y ∈ α.data.punct ↔ y ∈ (α.piece c).data.punct := fun y => or_congr (hA.pos y) (hA.neg y)
  have key : ∀ (X : NodedSurface) (W W' : EndSystem X), W.Γ = W'.Γ → W.D = W'.D → W.w = W'.w → W = W' := by
    rintro X ⟨Γ, D, _, _, _, w, _, _, _⟩ ⟨Γ', D', _, _, _, w', _, _, _⟩ (rfl : Γ = Γ') (rfl : D = D') (rfl : w = w'); rfl
  refine key _ _ _ (Set.ext hp) (Set.ext fun p => ?_) rfl
  induction p using Sym2.ind with
  | _ y y' =>
    refine and_congr Iff.rfl ⟨fun h x hx hx' => ?_, fun h x hx hx' => ?_⟩
    · exact h _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩) ((hp x).2 hx')
    · obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.1 hx
      exact h w hw ((hp w).1 hx')

/-- **The number of a piece** as a part of the building and as a building. -/
theorem sysNum_piece (c : α.floorPieces) {U : Opens α.dom.S} (hU : IsClosed (U : Set α.dom.S)) (hUc : (U : Set α.dom.S) = pieceSet c) [i₁ : Fintype ((α.ends δ).restr U hU).Γ] [Nonempty (α.dom.part U hU).S] [Fintype ((α.piece c).ends δ).Γ]
    (h : ((α.ends δ).restr U hU).IsSmoothCylMap J.Jtilde (fun y => α.data.a (pval hU y)) (fun y => α.data.u (pval hU y))) (𝒪 : OrbitData ((α.ends δ).restr U hU) J (fun y => α.data.a (pval hU y)) (fun y => α.data.u (pval hU y)))
    (h' : ((α.piece c).ends δ).IsSmoothCylMap J.Jtilde (α.piece c).data.a (α.piece c).data.u) (𝒪' : OrbitData ((α.piece c).ends δ) J (α.piece c).data.a (α.piece c).data.u) :
    sysNum n ((α.ends δ).restr U hU) (𝒪.tot 𝒜 h) = sysNum n ((α.piece c).ends δ) (𝒪'.tot 𝒜 h') := by
  obtain rfl : U = ⟨pieceSet c, (isPart_pieceSet c).clopen.2⟩ := Opens.ext hUc
  have i : Nonempty (α.piece c).dom.S := (α.piece c).nonempty_dom
  exact sysNum_congr (X := (α.piece c).dom) (a := (α.piece c).data.a) (u := (α.piece c).data.u) 𝒜 (i := i₁) (restr_pieceSet c) h h' 𝒪 𝒪'

/-- **The number of the index formula is the sum over the pieces which are not trivial cylinders**, if `α` is `J̃`-holomorphic on its trivial cylinders. -/
theorem indNum_pieces [CompactSpace Q] (hl : ∀ m, α.IsLevel δ m) (hcyl : α.CylHolomorphic) (h𝒪 : HasTriv ψ 𝒪) (hlp : ∀ (c : α.floorPieces) m, (α.piece c).IsLevel δ m)
    {𝒪p : ∀ c : α.floorPieces, OrbitData ((α.piece c).ends δ) J (α.piece c).data.a (α.piece c).data.u} (h𝒪p : ∀ c, HasTriv ψ (𝒪p c)) :
    α.indNum 𝒪 (𝒪.c1 𝒜 (isSmoothCylMap hl)) = ∑ c : α.floorPieces, (α.piece c).indNum (𝒪p c) ((𝒪p c).c1 𝒜 (isSmoothCylMap (hlp c))) := by
  classical
  have h := isSmoothCylMap hl
  have hB := α.isBuilding
  let 𝒰 := α.pieceParts
  let _ : Fintype α.data.inner.PieceIdx := Fintype.ofFinite _
  let _ : Fintype (α.ends δ).Γ := (α.ends δ).finite.fintype
  let _ : ∀ i, Fintype (𝒰.sys i).Γ := fun i => (𝒰.sys i).finite.fintype
  let _ : ∀ c : α.floorPieces, Fintype ((α.piece c).ends δ).Γ := fun c => ((α.piece c).ends δ).finite.fintype
  have hsurj : ∀ i : α.data.inner.PieceIdx, ∃ x : α.dom.S, α.data.inner.pieceOf x = i := fun i => by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe i
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact ⟨x, rfl⟩
  have i1 : ∀ i, Nonempty (𝒰.surf i).S := fun i => by
    obtain ⟨x, hx⟩ := hsurj i
    exact ⟨(exists_pval (hU := 𝒰.closed i) (show x ∈ 𝒰.U i from hx)).choose⟩
  have i2 : Nonempty α.dom.S := α.nonempty_dom
  let t : α.data.inner.PieceIdx → ℤ := fun i => sysNum n (𝒰.sys i) ((𝒰.orbits 𝒪 i).tot 𝒜 (h.restr (𝒰.sat i) (hU := 𝒰.closed i))) + 2 * (𝒰.val i ⁻¹' α.data.mark).ncard
  -- the marked points
  have hm : α.data.mark.ncard = ∑ i, (𝒰.val i ⁻¹' α.data.mark).ncard := by
    have hf : ∀ i, Finite {y : (𝒰.surf i).S // 𝒰.val i y ∈ α.data.mark} := fun i => (hB.finite_mark.preimage pval_injective.injOn).to_subtype
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective _ (𝒰.bijective_sigma (· ∈ α.data.mark))), Nat.card_sigma]
    exact Finset.sum_congr rfl fun i _ => Nat.card_coe_set_eq (𝒰.val i ⁻¹' α.data.mark)
  have h1 : α.indNum 𝒪 (𝒪.c1 𝒜 (isSmoothCylMap hl)) = ∑ i, t i := by
    rw [indNum_eq_sysNum 𝒜 hl h𝒪, sysNum_add 𝒜 h 𝒰 𝒪 (𝒰.orbits 𝒪), hm, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum]
  -- the trivial cylinders
  have h2 : ∀ i ∉ α.floorPieces, t i = 0 := fun i hi => by
    obtain ⟨x, hx⟩ := hsurj i
    have ht : α.data.IsTrivialCyl x := by
      by_contra ht
      exact hi (α.mem_floorPieces.2 ⟨x, hx, ht⟩)
    have hU : ((𝒰.U i : Opens α.dom.S) : Set α.dom.S) = connectedComponent x := by
      rw [← pieceOf_cyl ht, hx]; rfl
    have hc : ∀ y ∈ 𝒰.U i, α.data.IsTrivialCyl y := fun y hy => ht.of_mem (hU ▸ hy : y ∈ connectedComponent x)
    have e1 := sysNum_cyl 𝒜 hl ht (𝒰.closed i) hU (fun y hy => hcyl y (hc y hy)) (h.restr (𝒰.sat i) (hU := 𝒰.closed i)) (𝒰.orbits 𝒪 i)
    have e2 : 𝒰.val i ⁻¹' α.data.mark = ∅ := eq_empty_of_forall_notMem fun y hy => notMem_mark_cyl (hc _ (pval_mem y)) hy
    change sysNum n (𝒰.sys i) _ + 2 * ((𝒰.val i ⁻¹' α.data.mark).ncard : ℤ) = 0
    rw [e1, e2, ncard_empty]; norm_num
  -- the other pieces
  have h3 : ∀ c : α.floorPieces, t c.1 = (α.piece c).indNum (𝒪p c) ((𝒪p c).c1 𝒜 (isSmoothCylMap (hlp c))) := fun c => by
    have hU : ((𝒰.U c.1 : Opens α.dom.S) : Set α.dom.S) = pieceSet c := by
      ext y
      change α.data.inner.pieceOf y = c.1 ↔ α.data.inner.pieceOf y = α.data.inner.pieceOf (pieceBase c)
      rw [pieceBase_mem c]
    have e3 : (𝒰.val c.1 ⁻¹' α.data.mark).ncard = (α.piece c).data.mark.ncard := by
      have a1 : 𝒰.val c.1 '' (𝒰.val c.1 ⁻¹' α.data.mark) = α.data.mark ∩ pieceSet c := by
        rw [image_preimage_eq_inter_range, ← hU]
        exact congrArg _ Subtype.range_coe
      have a2 : α.pieceIncl c '' (α.piece c).data.mark = α.data.mark ∩ pieceSet c := by
        have a3 : (α.piece c).data.mark = α.pieceIncl c ⁻¹' α.data.mark := rfl
        rw [a3, image_preimage_eq_inter_range]
        exact congrArg _ (α.dom.range_incl _)
      rw [← ncard_image_of_injective _ (pval_injective (hU := 𝒰.closed c.1)), a1, ← a2]
      exact ncard_image_of_injective _ (pval_injective (U := ⟨pieceSet c, (isPart_pieceSet c).clopen.2⟩) (hU := (isPart_pieceSet c).clopen.1))
    rw [indNum_eq_sysNum 𝒜 (hlp c) (h𝒪p c), ← e3]
    exact congrArg (· + 2 * ((𝒰.val c.1 ⁻¹' α.data.mark).ncard : ℤ)) (sysNum_piece 𝒜 c (𝒰.closed c.1) hU _ _ _ _)
  rw [h1, ← Finset.sum_subset (Finset.subset_univ α.floorPieces) fun i _ hi => h2 i hi, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun c _ => h3 c

end Building

/-! ## 3. The index of a building and of its pieces -/

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {α : Building H 3 (δ.δ 0).δ}

/-- **The index is additive over the pieces**: `ind D_α = ∑_p ind D_{α_p}`, where `p` runs over the pieces of the floors which are not trivial cylinders, for every building `α` of all classes which is `J̃`-holomorphic on its trivial cylinders. -/
theorem hasInd_pieces (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hcyl : α.CylHolomorphic)
    {i : ℤ} (hi : HasInd R α i) {ip : α.floorPieces → ℤ} (hip : ∀ p, HasInd R (α.piece p) (ip p)) : i = ∑ p, ip p := by
  have hl := hi.isLevel hF
  obtain ⟨γ, ψ, hψ⟩ := SFT.Glue.exists_trivs J
  obtain ⟨N, φ, ⟨𝒜⟩⟩ := exists_ambient_some J
  have hlp : ∀ (c : α.floorPieces) m, (α.piece c).IsLevel δ m := fun c m => Building.isLevel_piece (hl m) c
  obtain ⟨𝒪, h𝒪⟩ := Building.exists_hasTriv hl hψ
  choose 𝒪p h𝒪p using fun c => Building.exists_hasTriv (hlp c) hψ
  rw [(hasInd_iff hn hR hF hl hψ h𝒪 𝒜).1 hi, Building.indNum_pieces 𝒜 hl hcyl h𝒪 hlp h𝒪p]
  exact Finset.sum_congr rfl fun c _ => ((hasInd_iff hn hR hF (hlp c) hψ (h𝒪p c) 𝒜).1 (hip c)).symm

/-- **The index of a building is the sum of the indices of its pieces**, in the form used for the solutions of a perturbation. -/
theorem indexAdditive (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) : IndexAdditive R := fun _ _ _ hcyl hi hip => hasInd_pieces hn hR hF hcyl hi hip

end SFT
