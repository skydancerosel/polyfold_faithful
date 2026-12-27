import SFT.SectionIndex.CentreIndex
import SFT.Building.IndexGlueIndex
import SFT.Building.IndexOrbitDeform

/-!
# The number of the parameters, and the index at the centre of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Proposition 1.7.1 and Theorem 1.2.1; HWZ, *Applications of
Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Definition 2.6 and Proposition 2.5, for the good deformations.

Let `B` be the building at the centre of a chart, with `top + 1` floors, `#D` nodes inside the floors, `L` interface pairs, `f` free punctures, `r` marked points and `p` additional points; `E(B)` is its Euler characteristic after
gluing at all nodes and interfaces.

* **`finrank_goodDeformation`**, **`finrank_defPar`**: the deformations of the surface with its special points have the real dimension `2 (f + r + p) - 3 E - 2 #D - 2 L`.
* `finrank_parX`: the parameters `(r, a, v, n)` have the dimension `top + 2 #D + dim v + 4 L + 2 f`.
* **`index_count`**: with the index `n E - (n + 1) f - 2 L + ∑₊ μ - ∑₋ μ + 2 c₁` of the operator on the sections which vanish at the punctures and the `(top + 1) + 2 p` conditions the sum is
  `(n - 3)(E - f) + ∑₊ μ - ∑₋ μ + 2 c₁ + 2 r - 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

/-! ## 1. The dimension of the deformations -/

/-- **The dimension of a good deformation** of a stable marked surface, over `ℝ`. -/
theorem finrank_goodDeformation {L : Type} {α : MarkedSurface L} (ha : α.Admissible) (hst : α.IsStable) (𝔡 : GoodDeformation α) :
    (finrank ℝ 𝔡.E : ℤ) = 2 * α.Z.ncard - 6 * (1 + α.X.nodes.ncard - α.X.arithGenus) := by
  obtain ⟨e, -⟩ := 𝔡.natural
  obtain ⟨f1, f2, h1⟩ := finrank_H1_sub_holFields (X := α.X) (MarkedSurface.finite_Z ha)
  have h2 : holFields α.X.j α.Z = ⊥ := (Submodule.eq_bot_iff _).2 fun ξ hξ => MarkedSurface.dbar_injective_of_stable hst hξ.1 hξ.2
  rw [h2, finrank_bot, Nat.cast_zero, sub_zero] at h1
  rw [← h1]
  exact congrArg Nat.cast (LinearEquiv.finrank_eq (e.restrictScalars ℝ))

section Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {P F₀ : Set (NodedSurface.sigma Y).S}

/-- **The number of the parameters `v`** of a family at a building: `2 #(special points) - 3 (E + 2 #nodes)`. -/
theorem finrank_defPar {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) (hP : P.Finite) (hPs : Disjoint P B.special) (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (𝓕 : BuildingFamily B P F₀) :
    (finrank ℝ 𝓕.DefPar : ℤ) = 2 * (B.neg.ncard + B.mark.ncard + B.pos.ncard + P.ncard) - 3 * (NodedSurface.sigma Y).nodalEuler univ - 2 * (NodedSurface.sigma Y).nodes.ncard := by
  classical
  have ha := admissible_markedPieces hB hP hPs
  have hs := isStable_markedPieces hB hP hPs hst
  have h1 : (finrank ℝ 𝓕.DefPar : ℤ) = ∑ c, (2 * ((markedPieces B P c).Z.ncard : ℤ) - 6 * (1 + (Y c).nodes.ncard - (Y c).arithGenus)) := by
    rw [finrank_pi_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun c _ => finrank_goodDeformation (ha c) (hs c) _
  have hfs : (B.special ∪ P).Finite := (((hB.finite_neg.union hB.finite_mark).union hB.finite_pos).union (NodedSurface.sigma Y).finite_nodalPts).union hP
  have hZ : {z : (NodedSurface.sigma Y).S | z.2 ∈ (markedPieces B P z.1).Z} = B.special ∪ P := by
    ext z
    constructor
    · rintro (h | h)
      · rcases mem_marks_markedPieces.1 h with h | h
        exacts [Or.inl (Or.inl h), Or.inr h]
      · exact Or.inl (Or.inr (mem_nodalPts_sigma.2 h))
    · rintro ((h | h) | h)
      exacts [Or.inl (mem_marks_markedPieces.2 (Or.inl h)), Or.inr (mem_nodalPts_sigma.1 h), Or.inl (mem_marks_markedPieces.2 (Or.inr h))]
  have h2 : ∑ c, (markedPieces B P c).Z.ncard = (B.special ∪ P).ncard := by
    rw [← hZ]
    exact (ncard_sigma (M := fun c => (Y c).S) (A := fun c => (markedPieces B P c).Z) fun c => MarkedSurface.finite_Z (ha c)).symm
  have h3 : (B.special ∪ P).ncard = B.neg.ncard + B.mark.ncard + B.pos.ncard + 2 * (NodedSurface.sigma Y).nodes.ncard + P.ncard := by
    rw [ncard_union_eq hPs.symm (hfs.subset subset_union_left) hP]
    change (B.neg ∪ B.mark ∪ B.pos ∪ (NodedSurface.sigma Y).nodalPts).ncard + _ = _
    rw [ncard_union_eq hB.free_nodal ((hB.finite_neg.union hB.finite_mark).union hB.finite_pos) (NodedSurface.sigma Y).finite_nodalPts,
      ncard_union_eq (disjoint_union_left.2 ⟨hB.neg_pos, hB.mark_pos⟩) (hB.finite_neg.union hB.finite_mark) hB.finite_pos, ncard_union_eq hB.neg_mark hB.finite_neg hB.finite_mark, ncard_nodalPts_eq]
  have h4 : 2 * ∑ c, (1 + ((Y c).nodes.ncard : ℤ) - (Y c).arithGenus) = (NodedSurface.sigma Y).nodalEuler univ + 2 * (NodedSurface.sigma Y).nodes.ncard := by
    have h0 : ∀ c, LocallyPathConnectedSpace (Y c).S := fun c => ChartedSpace.locallyPathConnectedSpace E2 (Y c).S
    have h0' : LocallyPathConnectedSpace (Σ c, (Y c).S) := inferInstanceAs (LocallyPathConnectedSpace (NodedSurface.sigma Y).S)
    have h0'' : CompactSpace (Σ c, (Y c).S) := inferInstanceAs (CompactSpace (NodedSurface.sigma Y).S)
    have hne : ∀ c, Nonempty (Y c).S := fun c => (Y c).connected.toNonempty.elim fun q => ⟨(Quot.exists_rep q).choose⟩
    have h5 : halfEuler (univ : Set (NodedSurface.sigma Y).S) = ∑ c, (1 + ((Y c).nodes.ncard : ℤ) - (Y c).arithGenus) :=
      (halfEuler_sigma (M := fun c => (Y c).S)).trans (Finset.sum_congr rfl fun c _ => NodedSurface.halfEuler_nodal (Y c))
    rw [NodedSurface.nodalEuler, inter_univ, h5, ncard_nodalPts_eq]
    push_cast; ring
  have h6 : ∑ c, (2 * ((markedPieces B P c).Z.ncard : ℤ) - 6 * (1 + (Y c).nodes.ncard - (Y c).arithGenus)) =
      2 * ((∑ c, (markedPieces B P c).Z.ncard : ℕ) : ℤ) - 3 * (2 * ∑ c, (1 + ((Y c).nodes.ncard : ℤ) - (Y c).arithGenus)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Nat.cast_sum]; ring
  rw [h1, h6, h2, h3, h4]
  push_cast; ring

end Family

namespace Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-! ## 2. The parameters of a chart -/

variable (X : ChartData δ)

/-- The interface pairs correspond to their lower points. -/
theorem card_ifacePair : Nat.card (IfacePair X.B) = (low (bld X.hB)).ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun z : IfacePair X.B => (⟨z.1.1, z.1.2, z.2⟩ : low (bld X.hB))) ⟨fun z z' e => ?_, fun z => ?_⟩)
  · have h1 : z.1.1 = z'.1.1 := congrArg Subtype.val e
    have h2 := z.2
    rw [h1] at h2
    exact Subtype.ext (Prod.ext h1 (Building.iface_unique (α := bld X.hB) h2 z'.2))
  · obtain ⟨z, z', h⟩ := z
    exact ⟨⟨(z, z'), h⟩, rfl⟩

/-- **The number of the parameters** `(r, a, v, n)`: `top + 2 #D + dim v + 4 L + 2 f`. -/
theorem finrank_parX : finrank ℝ (ParX X) = X.B.top + 2 * ((bld X.hB).ends δ).D.ncard + finrank ℝ X.𝓕.DefPar + 4 * (low (bld X.hB)).ncard + 2 * (X.B.neg.ncard + X.B.pos.ncard) := by
  classical
  let _ : Fintype (IfacePair X.B) := Fintype.ofFinite _
  have h1 : finrank ℝ (FloorNode X.B → ℂ) = 2 * ((bld X.hB).ends δ).D.ncard := by
    rw [finrank_pi_fintype, Finset.sum_congr rfl fun _ _ => Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
    congr 1
  have h2 : finrank ℝ (IfacePair X.B → ℝ × ℝ × ℝ × ℝ) = 4 * (low (bld X.hB)).ncard := by
    rw [finrank_pi_fintype, Finset.sum_congr rfl fun _ _ => show finrank ℝ (ℝ × ℝ × ℝ × ℝ) = 4 by simp [finrank_prod], Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm, card_ifacePair]
  have h3 : finrank ℝ (FreePunct X.B → ℝ × ℝ) = 2 * (X.B.neg.ncard + X.B.pos.ncard) := by
    rw [finrank_pi_fintype, Finset.sum_congr rfl fun _ _ => show finrank ℝ (ℝ × ℝ) = 2 by simp [finrank_prod], Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm,
      ← ncard_union_eq X.hB.neg_pos X.hB.finite_neg X.hB.finite_pos, ← Nat.card_coe_set_eq]
  rw [finrank_prod, finrank_prod, finrank_prod, finrank_fin_fun, h1, finrank_prod, h2, h3]
  ring

/-- The additional points of a chart, with their number. -/
theorem ncard_P : X.P.ncard = X.K.pts.card := (congrArg ncard X.pts_eq).symm.trans (ncard_coe_finset _)

theorem finite_P : X.P.Finite := by rw [← X.pts_eq]; exact X.K.pts.finite_toSet

theorem disjoint_P : Disjoint X.P X.B.special := disjoint_left.2 fun z hz => by
  rw [← X.pts_eq] at hz
  exact (X.con z hz).1

/-! ## 3. The count -/

variable {X} {ψ : orbits H → SpecialCoord J (stdCS (n - 1))} {𝒪 : OrbitData ((bld X.hB).ends δ) J X.B.a X.B.u}

variable (X) in
/-- **The number of the index formula** `(n - 3)(E - f) + ∑₊ μ - ∑₋ μ + 2 c₁ + 2 r` for the building at the centre. -/
abbrev centreInd (𝒪 : OrbitData ((bld X.hB).ends δ) J X.B.a X.B.u) (c : ℤ) : ℤ :=
  ((n : ℤ) - 3) * ((bld X.hB).dom.nodalEuler univ - X.B.pos.ncard - X.B.neg.ncard) + (∑ᶠ x ∈ X.B.pos, muF (α := bld X.hB) 𝒪 x - ∑ᶠ x ∈ X.B.neg, muF (α := bld X.hB) 𝒪 x) + 2 * c + 2 * X.B.mark.ncard

/-- **The index at the centre**: the index of the operator on the sections, the parameters and the conditions add up to the number of the index formula, minus `1` for the `ℝ`-action. -/
theorem index_count (hl : ∀ m, (bld X.hB).IsLevel δ m) [Nonempty X.Srf.S] (h𝒪 : HasTriv (α := bld X.hB) ψ 𝒪) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u)
    {T₀ : ScOperator (SecX X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl)}
    (hT₀ : ∀ m v y, (mapBundle 𝒜 h).ev le_rfl m y (T₀ m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z v) y) :
    (T₀ 0).IsFredholm ∧ fredholmIndex (T₀ 0) + finrank ℝ (ParX X) - (X.B.top + 1 + 2 * X.K.pts.card) = centreInd X 𝒪 (OrbitData.c1 (W := (bld X.hB).ends δ) 𝒜 𝒪 h) - 1 := by
  let _ : Fintype ((bld X.hB).ends δ).Γ := ((bld X.hB).ends δ).finite.fintype
  obtain ⟨h1, h2⟩ := 𝒪.index_orbits_all 𝒜 h 0 hT₀
  refine ⟨h1, ?_⟩
  have e1 : (1 + (bld X.hB).dom.conn.nodes.ncard - (bld X.hB).dom.conn.arithGenus : ℤ) = halfEuler (univ : Set (bld X.hB).dom.S) := (NodedSurface.halfEuler_nodal (bld X.hB).dom.conn).symm
  have e2 : (bld X.hB).dom.nodalEuler univ = 2 * halfEuler (univ : Set (bld X.hB).dom.S) - 2 * (bld X.hB).dom.nodes.ncard := by
    rw [NodedSurface.nodalEuler, inter_univ, ncard_nodalPts_eq]; push_cast; ring
  have e3 := ncard_nodes (α := bld X.hB) (d := δ)
  have e4 := ncard_ends (d := δ) hl
  have e5 := sum_mu hl 𝒪 h𝒪.iface
  have e6 := finrank_defPar X.hB (finite_P X) (disjoint_P X) X.stable X.𝓕
  have e7 := finrank_parX X
  have e6' : (finrank ℝ X.𝓕.DefPar : ℤ) = 2 * (X.B.neg.ncard + X.B.mark.ncard + X.B.pos.ncard + X.K.pts.card) - 3 * (bld X.hB).dom.nodalEuler univ - 2 * (bld X.hB).dom.nodes.ncard := by
    rw [← ncard_P]; exact e6
  have e8 : (((bld X.hB).ends δ).Γ.ncard : ℤ) = X.B.pos.ncard + X.B.neg.ncard + 2 * (low (bld X.hB)).ncard := by rw [e4]; push_cast; rfl
  have e9 : ((bld X.hB).dom.nodes.ncard : ℤ) = ((bld X.hB).ends δ).D.ncard + (low (bld X.hB)).ncard := by rw [e3]; push_cast; rfl
  have h2' : fredholmIndex (T₀ 0) = 2 * n * (halfEuler (univ : Set (bld X.hB).dom.S) - ((bld X.hB).ends δ).D.ncard) - (n + 1) * (X.B.pos.ncard + X.B.neg.ncard + 2 * (low (bld X.hB)).ncard) +
      (∑ᶠ x ∈ X.B.pos, muF (α := bld X.hB) 𝒪 x - ∑ᶠ x ∈ X.B.neg, muF (α := bld X.hB) 𝒪 x) + 2 * OrbitData.c1 (W := (bld X.hB).ends δ) 𝒜 𝒪 h := by
    refine h2.trans ?_
    rw [← e8, ← e1, ← e5]
  rw [h2', e7]
  push_cast
  rw [e6', centreInd, e2, e9]
  ring

/-- **The index of the Cauchy–Riemann section at the centre of a full chart** is the number of the index formula, minus `1`. -/
theorem hasGermIndex_model (hl : ∀ m, (bld X.hB).IsLevel δ m) [Nonempty X.Srf.S] (h𝒪 : HasTriv (α := bld X.hB) ψ 𝒪) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (C : SecCoord X 𝒜 h)
    (hL : LinkNear C) (D : X.CRData) (o₀ : X.O) :
    (D.model.bundle o₀).HasGermIndex (D.model.sec D.model_sec) (ULift.up ⟨X.center, X.center_mem⟩) (centreInd X 𝒪 (OrbitData.c1 (W := (bld X.hB).ends δ) 𝒜 𝒪 h) - 1) := by
  obtain ⟨T₀, hT₀⟩ := exists_crOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (ℓ := 2) le_rfl
  obtain ⟨h1, h2⟩ := index_count hl h𝒪 𝒜 h hT₀
  rw [← h2]
  exact hasGermIndex_centre hl C hL D hT₀ h1 o₀

end Filler

end SFT
