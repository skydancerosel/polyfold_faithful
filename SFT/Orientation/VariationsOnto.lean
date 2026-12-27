import SFT.Orientation.VariationsGlue

/-!
# The constraints are onto on sections without variation and with zero constants

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

The points of the constraints are off the punctures and off the anchors. So sections with support near these points already take all values of the constraints; they have no variation, and their asymptotic constants are zero, in particular equal at the two sides of an interface.

* `exists_bump_sec`: a section with a prescribed value at one point, support in a given neighbourhood and zero constants.
* **`PointCon.con_sec_surjective`**: the constraints are onto on these sections.
* **`endCon_onto`**: the condition `onto` of `IsFloorGluing` for two floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {ℓ : ℕ}

/-- **A section with a prescribed value at `z`**, support in a given neighbourhood of `z`, and zero constants. -/
theorem exists_bump_sec (hB : B.IsMatched) (Z : B.EndFields A C) (hℓ : 2 ≤ ℓ) (m : ℕ) {z : X.S} (hz : z ∉ W.pts) {U : Set X.S} (hU : U ∈ 𝓝 z) {w : F} (hw : B.P z w = w) :
    ∃ v : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, fullEv m hB Z hℓ z (0, v) = w ∧ ∀ y ∉ U, fullEv m hB Z hℓ y (0, v) = 0 := by
  have h0 : U ∩ W.ptsᶜ ∈ 𝓝 z := inter_mem hU (W.finite_pts.isClosed.isOpen_compl.mem_nhds hz)
  obtain ⟨V, h1, h2, h3⟩ := exists_mem_nhds_isClosed_subset h0
  obtain ⟨χ, a1, a2, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E2) (n := ⊤) (isOpen_interior (s := V)).isClosed_compl
    (isClosed_singleton (x := z)) (disjoint_left.2 fun x hx hx' => hx (by rw [hx']; exact mem_interior_iff_mem_nhds.2 h1))
  have hs : tsupport χ ⊆ U ∩ W.ptsᶜ := (closure_minimal (fun y hy => by
    by_contra h4
    exact hy (a1 fun h5 => h4 (interior_subset h5))) h2).trans h3
  have h0' : ∀ y, y ∉ U ∩ W.ptsᶜ → χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h' => hy (hs h')
  let g : X.S → F := fun y => χ y • B.P y w
  have g0 : ∀ y ∈ W.pts, g y = 0 := fun y hy => by simp only [g]; rw [h0' y fun h' => h'.2 hy, zero_smul]
  obtain ⟨v, hv⟩ := exists_sec_of_smooth (h := g) hB (hℓ.trans (Nat.le_succ ℓ)) (fun y hy => (χ.contMDiff y).smul ((B.P_coeff.smooth y hy).clm_apply contMDiffAt_const))
    (fun y hy => by simp only [g, map_smul, B.P_P y hy]) (fun x hx => g0 x (Or.inl hx)) (fun x y hxy => by rw [g0 x (EndSystem.mem_pts_left W hxy), g0 y (EndSystem.mem_pts_right W hxy)])
    (fun x hx => by
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      have h5 : (tsupport χ)ᶜ ∈ 𝓝 x := (isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' => (hs h').2 hx
      obtain ⟨s, h6⟩ := hφ.exists_polar_mem (nhdsWithin_le_nhds h5)
      refine ⟨φ, hφ, fun k m => (end_zero (W.w_nonneg m x)).congr (s₁ := s) fun p hp => ?_⟩
      have h7 : χ (X.polar φ p) = 0 := image_eq_zero_of_notMem_tsupport (h6 p hp).2
      simp only [g, h7, zero_smul, h0' x fun h' => h'.2 hx, sub_zero]) m
  refine ⟨v, ?_, fun y hy => ?_⟩
  · rw [fullEv_apply, hv, map_zero, Pi.zero_apply, add_zero]
    simp only [g]
    rw [show χ z = 1 from a2 rfl, one_smul, hw]
  · rw [fullEv_apply, hv, map_zero, Pi.zero_apply, add_zero]
    simp only [g]
    rw [h0' y fun h' => hy h'.1, zero_smul]

end SFT.EndSystem.EndBundle

namespace SFT

open EndSystem.EndBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N)

/-- **The constraints are onto on the sections with zero constants**, for a map which is transversal to them. -/
theorem PointCon.con_sec_surjective (ht : 𝒦.IsTransversal Φ a u) (n : ∀ p, N p) : ∃ y : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (0, y) = n := by
  classical
  choose t ht₂ using fun p => (ht p).2 (n p)
  let w : P → ℝ × (ι → ℝ) := fun p => X.d (ambMap Φ a u) (𝒦.pt p) (t p)
  have hw : ∀ p, (mapBundle 𝒜 h).P (𝒦.pt p) (w p) = w p := fun p => by
    have h1 := h.smooth _ (𝒦.off p)
    exact aP_d_ambMap 𝒜 (h1.1.mdifferentiableAt (by simp)) (h1.2.mdifferentiableAt (by simp)) (t p)
  let S : P → Set X.S := fun p => (𝒦.pt '' {p' | p' ≠ p}) ∪ ⋃ i, (𝓁.Υ i : Set X.S)
  have hS : ∀ p, (S p)ᶜ ∈ 𝓝 (𝒦.pt p) := fun p => by
    refine (((toFinite _).image _).union (finite_iUnion fun i => (𝓁.Υ i).finite_toSet)).isClosed.isOpen_compl.mem_nhds ?_
    rintro (⟨p', h1, h2⟩ | h1)
    · exact h1 (𝒦.inj h2)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1; exact 𝒦.anchor p i hi
  choose q hq hq' using fun p => exists_bump_sec (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ m (𝒦.off p) (hS p) (hw p)
  let j : ((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := ContinuousLinearMap.inr ℝ _ _
  have hq0 : ∀ p', ∀ y ∈ S p', fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (j (q p')) = 0 := fun p' y h2 => hq' p' y fun h3 => h3 h2
  have e0 : ((0, ∑ p', q p') : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) = ∑ p', j (q p') := map_sum j q _
  have e1 : ∀ p, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒦.pt p) (∑ p', j (q p')) = w p := fun p => by
    rw [map_sum, Finset.sum_eq_single p (fun p' _ h' => hq0 p' _ (Or.inl ⟨p, h'.symm, rfl⟩)) fun h' => absurd (Finset.mem_univ _) h']; exact hq p
  have e2 : ∀ i, 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (∑ p', j (q p')) i = 0 := fun i => by
    rw [𝓁.lev_apply]
    refine 𝓁.lvl_const fun x hx => ?_
    rw [map_sum, Finset.sum_eq_zero fun p' _ => hq0 p' x (Or.inr (mem_iUnion.2 ⟨i, hx⟩))]; rfl
  refine ⟨∑ p, q p, funext fun p => ?_⟩
  rw [e0, 𝒦.con_apply, e1, e2]
  exact (congrArg (𝒦.L p) (sub_zero _)).trans (ht₂ p)

/-- The same in the variables of `endSort`: the variation, the constants of the free ends and those of the interface are zero. -/
theorem endCon_sec_surjective (p : W.Γ → Prop) [DecidablePred p] (ht : 𝒦.IsTransversal Φ a u) (n : ∀ p, N p) :
    ∃ y, endCon (V := V) 𝒜 h D₀ hℓ m p 𝒦 (0, (y, 0)) = n := by
  obtain ⟨y, hy⟩ := 𝒦.con_sec_surjective 𝒜 h D₀ hℓ m ht n
  refine ⟨y, ?_⟩
  have e : endSort 𝒜 h hℓ m p V (0, (0, y)) = (0, (y, 0)) := rfl
  rw [← e, endCon_sort]
  exact hy

/-- **The condition `onto` for two floors**: with zero variations and equal constants (here zero) at the interface the constraints of both floors take all values. The two interfaces are identified by any `θ`. -/
theorem endCon_onto {X' : NodedSurface} {W' : EndSystem X'} {a' : X'.S → ℝ} {u' : X'.S → Q} (h' : W'.IsSmoothCylMap J.Jtilde a' u') [Fintype W'.Γ] (D₀' : PunctChoice W' J a' u') {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
    {I' : Type} [Fintype I'] [DecidableEq I'] {𝓁' : FloorLevels W' I'} {P' : Type} [Fintype P'] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)] (𝒦' : PointCon 𝓁' ι P' N')
    (p : W.Γ → Prop) [DecidablePred p] (p' : W'.Γ → Prop) [DecidablePred p'] (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ a' u') {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] (θ : K ≃L[ℝ] ({x // p x} → ℝ × ℝ)) (θ' : K ≃L[ℝ] ({x // p' x} → ℝ × ℝ))
    (n : ∀ p, N p) (n' : ∀ p, N' p) :
    ∃ q : (((sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) × K,
      endCon (V := V) 𝒜 h D₀ hℓ m p 𝒦 (0, (q.1.2, θ q.2)) = n ∧ endCon (V := V') 𝒜 h' D₀' hℓ m p' 𝒦' (0, (q.1.1, θ' q.2)) = n' := by
  obtain ⟨y, hy⟩ := endCon_sec_surjective (V := V) 𝒜 h D₀ hℓ m 𝒦 p ht n
  obtain ⟨y', hy'⟩ := endCon_sec_surjective (V := V') 𝒜 h' D₀' hℓ m 𝒦' p' ht' n'
  exact ⟨((y', y), 0), by rw [map_zero]; exact hy, by rw [map_zero]; exact hy'⟩

end SFT
