import SFT.Perturbation.PieceLimitsDropIso
import SFT.Perturbation.JoinedCylinders
import SFT.Building.PartGlueSurface
import SFT.Building.InterleaveAngles

/-!
# A glued chain of trivial cylinders is a sphere with two punctures

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 8; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 4 and 9.

Let `W` be a part of the domain of a building which consists of one trivial cylinder `(q_i, p_i)` on every floor `i`, with the coordinates `φ_i = 1/φ'_i`, `φ'_i(p_i) = 0`, and the discs `d₁ φ_i` at `q_i`, `d₂ φ'_i` at `p_i`. If the necks at all interface pairs `(p_i, q_{i+1})` are glued, with the constants `a_i ≠ 0`, then the part of
the glued surface over `W` is a sphere `S²` with the punctures `0` (the highest one) and `∞` (the lowest one).

* `ColumnData`: the cylinders, coordinates and factors of the discs; `IsColumn.exists_columnData`.
* `ColumnData.m`: the factors `m_top = 1`, `m_i = m_{i+1} d₂(i) d₁(i+1) / a_i`.
* **`ColumnData.exists_emb`**: the embedding `Φ` of the sphere, `Φ(ζ = m_i w) = [φ'_i = w]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface BuildingDisks BuildingData CylEnd

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

/-! ## 1. Cylinders with a scaled coordinate -/

/-- The parametrization of a cylinder by the sphere, with a factor in the coordinate. -/
theorem NodedSurface.IsCylCoord.exists_emb_scaled {X : NodedSurface} {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (h : X.IsCylCoord z z' φ φ') {m : ℂ} (hm : m ≠ 0) :
    ∃ κ : CylEnd.Sp.S → X.S, IsEmb (X := X) (Y := CylEnd.Sp) κ ∧ κ pI = z' ∧ ∀ w, κ (zt.symm (m * w)) = φ.symm w := by
  obtain ⟨κ, h1, h2, h3, h4⟩ := h.exists_emb
  obtain ⟨q, hq, -⟩ := exists_expPolar_eq (inv_ne_zero hm)
  refine ⟨fun y => κ ((shift q).φ y), h1.comp (isEmb_iso (shift q)), (congrArg κ (shift_pI q)).trans h3, fun w => ?_⟩
  by_cases hw : w = 0
  · subst hw
    rw [mul_zero, h.symm_zero, show zt.symm (0 : ℂ) = p0 from isCylCoord_sp.symm_zero]
    exact (congrArg κ (shift_p0 q)).trans h2
  · obtain ⟨p, hp, -⟩ := exists_expPolar_eq (mul_ne_zero hm hw)
    rw [← hp, show zt.symm (expPolar p) = pt p from polar_z p]
    refine (congrArg κ (shift_pt q p)).trans ((h4 _).trans (congrArg φ.symm ?_))
    rw [expPolar_add_eq, hp, hq]
    field_simp

/-- Points of the sphere. -/
theorem CylEnd.eq_pI_or (ζ : CylEnd.Sp.S) : ζ = pI ∨ ∃ v : ℂ, ζ = zt.symm v := by
  have := Building.connected_Sp
  exact isCylCoord_sp.cover (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

/-! ## 2. The discs of a building -/

section Discs

variable {𝔅 : BuildingDisks B} {a : MultiPar Y}

variable {κ : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ)
include hB

theorem chart_symm_pt {c : I} (x : nodalPts (Y c)) (w : ℂ) : (𝔅.chart ⟨c, x.1⟩).symm w = ⟨c, (𝔅.𝒟 c).pt x w⟩ := by
  have h : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := nodal_piece.2 x.2
  rw [chart_nodal' x fun h' => disjoint_left.1 hB.free_nodal (h'.elim (fun h => Or.inl (Or.inl h)) Or.inr) h, sigmaChart_symm]
  rfl

/-- The points which are not removed. -/
theorem mem_dom_iff_disc {y : (NodedSurface.sigma Y).S} : y ∈ MultiDisks.dom 𝔅.𝒟 a ↔ ∀ z ∈ (NodedSurface.sigma Y).nodalPts, a.at' z ≠ 0 → ∀ w : ℂ, ‖w‖ ≤ ‖a.at' z‖ → y ≠ (𝔅.chart z).symm w := by
  have key : ∀ (c : I) (x : nodalPts (Y c)), (𝔅.𝒟 c).cdisk x ‖(a c).at' x‖ = (𝔅.𝒟 c).pt x '' closedBall 0 ‖(a c).at' x‖ := fun c x => SmallDiskStructure.cdisk_eq_image (PlumbingPar.norm_lt _ x).le
  constructor
  · rintro h ⟨c, x⟩ hz h0 w hw rfl
    let x' : nodalPts (Y c) := ⟨x, nodal_piece.1 hz⟩
    have e : a.at' ⟨c, x⟩ = (a c).at' x' := a.at_mk x'
    rw [e] at h0 hw
    rw [show (⟨c, x⟩ : (NodedSurface.sigma Y).S) = ⟨c, x'.1⟩ from rfl, chart_symm_pt hB x'] at h
    exact h x' h0 (key c x' ▸ ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩)
  · obtain ⟨c, y⟩ := y
    intro h x h0 hx
    rw [key c x] at hx
    obtain ⟨w, hw, hy⟩ := hx
    refine h ⟨c, x.1⟩ (nodal_piece.2 x.2) (by rw [a.at_mk]; exact h0) w (by rw [a.at_mk]; exact mem_closedBall_zero_iff.1 hw) ?_
    exact (congrArg (Sigma.mk c) hy).symm.trans (chart_symm_pt hB x w).symm

/-- The gluing relation in the coordinates. -/
theorem rel_iff_disc {y y' : (NodedSurface.sigma Y).S} : MultiDisks.Rel 𝔅.𝒟 a y y' ↔ ∃ z z' : (NodedSurface.sigma Y).S, s(z, z') ∈ (NodedSurface.sigma Y).nodes ∧ a.at' z ≠ 0 ∧ ∃ w w' : ℂ, ‖w‖ < 1 ∧ ‖w'‖ < 1 ∧ w * w' = a.at' z ∧
    y = (𝔅.chart z).symm w ∧ y' = (𝔅.chart z').symm w' := by
  rw [MultiDisks.rel_iff_pt]
  constructor
  · rintro ⟨c, x, w, w', h0, h1, h2, h3, rfl, rfl⟩
    exact ⟨⟨c, x.1⟩, ⟨c, (partner x).1⟩, mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩, by rw [a.at_mk]; exact h0, w, w', h1, h2, by rw [a.at_mk]; exact h3, (chart_symm_pt hB x w).symm, (chart_symm_pt hB _ w').symm⟩
  · rintro ⟨z, z', hz, h0, w, w', h1, h2, h3, rfl, rfl⟩
    obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 hz
    rw [a.at_mk] at h0 h3
    exact ⟨c, x, w, w', h0, h1, h2, h3, chart_symm_pt hB x w, chart_symm_pt hB _ w'⟩

omit hB in
/-- The discs lie in the components of their centres. -/
theorem chart_symm_mem {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {w : ℂ} (hw : ‖w‖ ≤ 1) : (𝔅.chart z).symm w ∈ connectedComponent z := by
  have h1 : IsPreconnected ((𝔅.chart z).symm '' closedBall 0 1) := ((convex_closedBall (0 : ℂ) 1).isPreconnected).image _ ((𝔅.chart z).continuousOn_symm.mono (𝔅.isHolChart hz).2)
  exact h1.subset_connectedComponent ⟨0, by simp, chart_symm_zero_of hz⟩ ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩

end Discs

/-! ## 3. A chain of trivial cylinders, one on every floor -/

/-- **A chain of trivial cylinders** `(q_i, p_i)`, `i ≤ N`, in `W`, which are joined by the interface pairs `(p_i, q_{i+1})`, with coordinates `φ_i`, `φ'_i = 1/φ_i` for the structure `k`, in which the discs of `𝔅` are linear, and gluing constants `a(p_i) ≠ 0`. -/
structure ColumnData (B : BuildingData H (NodedSurface.sigma Y)) (W : Set (NodedSurface.sigma Y).S) (𝔅 : BuildingDisks B) (a : MultiPar Y) (k : ∀ c, AlmostComplexStructure E2 (Y c).S) where
  q : ℕ → (NodedSurface.sigma Y).S
  p : ℕ → (NodedSurface.sigma Y).S
  φ : ℕ → OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ
  φ' : ℕ → OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ
  d₁ : ℕ → ℂ
  d₂ : ℕ → ℂ
  mem : ∀ i ≤ B.top, q i ∈ W
  pair : ∀ i ≤ B.top, B.IsCylPair (q i) (p i)
  floor : ∀ i ≤ B.top, B.floor (q i) = i
  iface : ∀ i < B.top, B.IsIface (p i) (q (i + 1))
  coord : ∀ i ≤ B.top, (MultiDisks.withK k).IsCylCoord (q i) (p i) (φ i) (φ' i)
  d₁_ne : ∀ i ≤ B.top, d₁ i ≠ 0
  d₂_ne : ∀ i ≤ B.top, d₂ i ≠ 0
  disc₁ : ∀ i ≤ B.top, ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart (q i)).symm w = (φ i).symm (w / d₁ i)
  disc₂ : ∀ i ≤ B.top, ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart (p i)).symm w = (φ' i).symm (w / d₂ i)
  a_ne : ∀ i < B.top, a.at' (p i) ≠ 0
  cover : ∀ x ∈ W, ∃ i ≤ B.top, x ∈ connectedComponent (q i)

namespace ColumnData

variable {W : Set (NodedSurface.sigma Y).S} {𝔅 : BuildingDisks B} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (D : ColumnData B W 𝔅 a k)

/-- **The factors of the coordinates**: `m_top = 1` and `m_i = m_{i+1} d₂(i) d₁(i+1) / a(p_i)`. -/
def m (i : ℕ) : ℂ := ∏ j ∈ Finset.Ico i B.top, D.d₂ j * D.d₁ (j + 1) / a.at' (D.p j)

theorem m_top : D.m B.top = 1 := by rw [m, Finset.Ico_self, Finset.prod_empty]

theorem m_eq {i : ℕ} (hi : i < B.top) : D.m i = D.d₂ i * D.d₁ (i + 1) / a.at' (D.p i) * D.m (i + 1) := Finset.prod_eq_prod_Ico_succ_bot hi _

theorem m_ne (i : ℕ) : D.m i ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj => by
  have h := (Finset.mem_Ico.1 hj).2
  exact div_ne_zero (mul_ne_zero (D.d₂_ne j h.le) (D.d₁_ne _ h)) (D.a_ne j h)

/-- The relation in the neck between the floors `i` and `i + 1`. -/
theorem m_mul {i : ℕ} (hi : i < B.top) {w w' : ℂ} (h : w * w' = a.at' (D.p i)) : D.m i * (w / D.d₂ i) = D.m (i + 1) * (D.d₁ (i + 1) / w') := by
  have h0 := D.a_ne i hi
  have hw' : w' ≠ 0 := fun h' => h0 (by rw [← h, h', mul_zero])
  have hw : w ≠ 0 := fun h' => h0 (by rw [← h, h', zero_mul])
  have h2 := D.d₂_ne i hi.le
  rw [D.m_eq hi, ← h]
  field_simp

theorem p_mem {i : ℕ} (hi : i ≤ B.top) : D.p i ∈ connectedComponent (D.q i) := (D.pair i hi).2.2.1

section Building

variable {κ : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ)
include hB

theorem floor_of_mem {i : ℕ} (hi : i ≤ B.top) {x : (NodedSurface.sigma Y).S} (h : x ∈ connectedComponent (D.q i)) : B.floor x = i := (hB.floor_component h).trans (D.floor i hi)

/-- The components of the cylinders are different. -/
theorem eq_of_mem {i j : ℕ} (hi : i ≤ B.top) (hj : j ≤ B.top) {x : (NodedSurface.sigma Y).S} (h : x ∈ connectedComponent (D.q i)) (h' : x ∈ connectedComponent (D.q j)) : i = j :=
  (D.floor_of_mem hB hi h).symm.trans (D.floor_of_mem hB hj h')

/-- The nodal points of a cylinder. -/
theorem nodal_cases {i : ℕ} (hi : i ≤ B.top) {z : (NodedSurface.sigma Y).S} (hz : z ∈ (NodedSurface.sigma Y).nodalPts) (h : z ∈ connectedComponent (D.q i)) : (z = D.p i ∧ i < B.top) ∨ (z = D.q i ∧ 0 < i) := by
  obtain ⟨hq, hp, hc, ht⟩ := D.pair i hi
  obtain ⟨-, x, hx, x', hx', -, hs, -⟩ := ht
  have h1 : ∀ w ∈ B.special, w ∈ connectedComponent (D.q i) → w = x ∨ w = x' := fun w hw hw' => hs.subset ⟨hw, hw'⟩
  have hd := hB.disjoint_punct
  have e1 : D.p i = x := (h1 _ (punct_subset_special (Or.inl hp)) hc).resolve_right fun e => disjoint_left.1 hd hp (e ▸ hx')
  have e2 : D.q i = x' := (h1 _ (punct_subset_special (Or.inr hq)) mem_connectedComponent).resolve_left fun e => disjoint_left.1 hd (e ▸ hx) hq
  rcases h1 z (Or.inr hz) h with rfl | rfl
  · refine Or.inl ⟨e1.symm, lt_of_le_of_ne hi fun he => ?_⟩
    have hf := D.floor_of_mem hB hi h
    exact disjoint_left.1 hB.free_nodal (Or.inr ((hB.mem_pos_iff).2 ⟨hx, hf.trans he⟩)) hz
  · refine Or.inr ⟨e2.symm, Nat.pos_of_ne_zero fun he => ?_⟩
    have hf := D.floor_of_mem hB hi h
    exact disjoint_left.1 hB.free_nodal (Or.inl (Or.inl ((hB.mem_neg_iff).2 ⟨hx', hf.trans he⟩))) hz

/-- **Every trivial cylinder of `W` is one of the cylinders of the chain.** -/
theorem exists_eq_of_pair {q p : (NodedSurface.sigma Y).S} (h : B.IsCylPair q p) (hq : q ∈ W) : ∃ i ≤ B.top, q = D.q i ∧ p = D.p i := by
  obtain ⟨i, hi, h1⟩ := D.cover q hq
  have h2 : B.IsCylPair (D.q i) p := ⟨(D.pair i hi).1, h.2.1, by rw [connectedComponent_eq h1]; exact h.2.2.1, (D.pair i hi).2.2.2⟩
  obtain rfl := h2.unique_right hB (D.pair i hi)
  exact ⟨i, hi, h.unique_left hB (D.pair i hi), rfl⟩

/-- Every interface pair of `W` is one of the pairs `(p_i, q_{i+1})`. -/
theorem exists_eq_of_iface {z z' : (NodedSurface.sigma Y).S} (h : B.IsIface z z') (hz : z ∈ W) : ∃ i < B.top, z = D.p i ∧ z' = D.q (i + 1) := by
  obtain ⟨i, hi, h1⟩ := D.cover z hz
  rcases D.nodal_cases hB hi ⟨_, h.1, Sym2.mem_mk_left _ _⟩ h1 with ⟨rfl, h2⟩ | ⟨rfl, -⟩
  · exact ⟨i, h2, rfl, h.eq_right (D.iface i h2)⟩
  · exact absurd (D.pair i hi).1 (disjoint_left.1 hB.disjoint_punct (Or.inr ⟨_, h⟩))

theorem p_nodal {i : ℕ} (hi : i < B.top) : D.p i ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, (D.iface i hi).1, Sym2.mem_mk_left _ _⟩

theorem q_nodal {i : ℕ} (hi : i < B.top) : D.q (i + 1) ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, (D.iface i hi).1, Sym2.mem_mk_right _ _⟩

theorem a_q {i : ℕ} (hi : i < B.top) : a.at' (D.q (i + 1)) = a.at' (D.p i) := (a.at_eq_of_mem_nodes (D.iface i hi).1).symm

/-- `φ'_i = u` has the coordinate `φ_i = 1/u`. -/
theorem symm_eq_iff {i : ℕ} (hi : i ≤ B.top) (u v : ℂ) : (D.φ' i).symm u = (D.φ i).symm v ↔ u * v = 1 := (D.coord i hi).symm.symm_eq_iff u v

theorem symm_injective {i : ℕ} (hi : i ≤ B.top) : Injective (D.φ' i).symm := fun u v h =>
  (D.φ' i).symm.injOn (by rw [OpenPartialHomeomorph.symm_source, (D.coord i hi).target']; trivial) (by rw [OpenPartialHomeomorph.symm_source, (D.coord i hi).target']; trivial) h

theorem symm_mem {i : ℕ} (hi : i ≤ B.top) (u : ℂ) : (D.φ' i).symm u ∈ connectedComponent (D.q i) := by
  have h1 := (D.φ' i).map_target (show u ∈ (D.φ' i).target by rw [(D.coord i hi).target']; trivial)
  rw [(D.coord i hi).symm.source] at h1
  exact (connectedComponent_eq (D.p_mem hi)) ▸ h1.1

/-- **The points `φ'_i = u` which are not removed.** -/
theorem symm_mem_dom_iff {i : ℕ} (hi : i ≤ B.top) (u : ℂ) : (D.φ' i).symm u ∈ MultiDisks.dom 𝔅.𝒟 a ↔ (i < B.top → ‖a.at' (D.p i)‖ < ‖u * D.d₂ i‖) ∧ ∀ j, i = j + 1 → ‖a.at' (D.p j)‖ * ‖u‖ < ‖D.d₁ i‖ := by
  have h1 := D.d₁_ne i hi
  have h2 := D.d₂_ne i hi
  rw [mem_dom_iff_disc hB]
  constructor
  · refine fun h => ⟨fun hi' => ?_, fun j hj => ?_⟩ <;> by_contra hcon <;> rw [not_lt] at hcon
    · refine h _ (D.p_nodal hB hi') (D.a_ne i hi') _ hcon ?_
      rw [D.disc₂ i hi _ (hcon.trans_lt (norm_at_lt a _)), mul_div_cancel_right₀ _ h2]
    · subst hj
      have hu : u ≠ 0 := fun hu => h1 (norm_le_zero_iff.1 (by simpa [hu] using hcon))
      have hw : ‖D.d₁ (j + 1) / u‖ ≤ ‖a.at' (D.q (j + 1))‖ := by
        rw [D.a_q hB hi, norm_div, div_le_iff₀ (norm_pos_iff.2 hu)]; exact hcon
      refine h _ (D.q_nodal hB hi) (by rw [D.a_q hB hi]; exact D.a_ne j hi) _ hw ?_
      rw [D.disc₁ _ hi _ (hw.trans_lt (norm_at_lt a _)), D.symm_eq_iff hB hi]
      field_simp
  · rintro ⟨c1, c2⟩ z hz h0 w hw e
    have hw1 : ‖w‖ < 1 := hw.trans_lt (norm_at_lt a _)
    have h3 : z ∈ connectedComponent (D.q i) := by
      have h4 := chart_symm_mem (𝔅 := 𝔅) (Or.inr hz) hw1.le
      rw [← e] at h4
      rw [connectedComponent_eq (D.symm_mem hB hi u), ← connectedComponent_eq h4]
      exact mem_connectedComponent
    rcases D.nodal_cases hB hi hz h3 with ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩
    · rw [D.disc₂ i hi w hw1] at e
      have h5 := c1 hi'
      rw [D.symm_injective hB hi e, div_mul_cancel₀ _ h2] at h5
      exact absurd hw (not_le.2 h5)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'.ne'
      rw [D.disc₁ _ hi w hw1, D.symm_eq_iff hB hi] at e
      have h5 := c2 j rfl
      have h6 : u * w = D.d₁ (j + 1) := by field_simp at e; exact e
      rw [← h6, norm_mul, mul_comm] at h5
      have hw2 : ‖w‖ ≤ ‖a.at' (D.p j)‖ := (D.a_q hB hi) ▸ hw
      exact absurd (mul_le_mul_of_nonneg_left hw2 (norm_nonneg u)) (not_le.2 h5)

/-- The point `q_i` is not removed only for the lowest cylinder. -/
theorem q_mem_dom_iff {i : ℕ} (hi : i ≤ B.top) : D.q i ∈ MultiDisks.dom 𝔅.𝒟 a ↔ i = 0 := by
  rw [mem_dom_iff_disc hB]
  constructor
  · intro h
    by_contra h0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact h _ (D.q_nodal hB hi) (by rw [D.a_q hB hi]; exact D.a_ne j hi) 0 (by rw [norm_zero]; exact norm_nonneg _) (chart_symm_zero_of (Or.inr (D.q_nodal hB hi))).symm
  · rintro rfl z hz h0 w hw e
    have hw1 : ‖w‖ < 1 := hw.trans_lt (norm_at_lt a _)
    have h4 := chart_symm_mem (𝔅 := 𝔅) (Or.inr hz) hw1.le
    rw [← e] at h4
    rcases D.nodal_cases hB hi hz (connectedComponent_eq h4 ▸ mem_connectedComponent) with ⟨rfl, -⟩ | ⟨-, hi'⟩
    · rw [D.disc₂ 0 hi w hw1, ← (D.coord 0 hi).symm_zero] at e
      have h5 := (D.symm_eq_iff hB hi _ _).1 e.symm
      rw [mul_zero] at h5
      exact zero_ne_one h5
    · exact lt_irrefl _ hi'

/-- The discs at the two ends of a cylinder are disjoint. -/
theorem one_le_norm {i : ℕ} (hi : i ≤ B.top) : 1 ≤ ‖D.d₁ i‖ * ‖D.d₂ i‖ := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 := D.d₁_ne i hi
  have h2 := D.d₂_ne i hi
  have hr0 : 0 < ‖D.d₁ i‖ * ‖D.d₂ i‖ := mul_pos (norm_pos_iff.2 h1) (norm_pos_iff.2 h2)
  -- numbers `w₁ w₂ = d₁ d₂` with `|w₁|, |w₂| < 1`
  obtain ⟨t, ht1, ht2⟩ := exists_between hcon
  have ht0 : (0 : ℝ) < t := hr0.trans ht1
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hw1 : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hw2 : ‖D.d₁ i * D.d₂ i / t‖ < 1 := by rwa [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_lt_one ht0]
  have hpq := (D.pair i hi).ne hB
  refine disjoint_left.1 (disjoint_disc 𝔅 (z := D.p i) (z' := D.q i) (Or.inl (Or.inl (D.pair i hi).2.1)) (Or.inl (Or.inr (D.pair i hi).1)) hpq)
    ⟨t, mem_closedBall_zero_iff.2 hw1.le, rfl⟩ ⟨_, mem_closedBall_zero_iff.2 hw2.le, ?_⟩
  rw [D.disc₁ i hi _ hw2, D.disc₂ i hi _ hw1]
  refine ((D.symm_eq_iff hB hi _ _).2 ?_).symm
  field_simp

/-! ### The parametrizations of the cylinders -/

omit hB in
/-- **The parametrizations** `λ_i` of the cylinders by the sphere, with `ζ = m_i φ'_i`. -/
theorem exists_param : ∃ lam : ℕ → CylEnd.Sp.S → (NodedSurface.sigma Y).S, ∀ i ≤ B.top, NodedSurface.IsEmb (X := MultiDisks.withK k) (Y := CylEnd.Sp) (lam i) ∧ lam i pI = D.q i ∧ ∀ w, lam i (zt.symm (D.m i * w)) = (D.φ' i).symm w := by
  have h : ∀ i, ∃ f : CylEnd.Sp.S → (NodedSurface.sigma Y).S, i ≤ B.top → NodedSurface.IsEmb (X := MultiDisks.withK k) (Y := CylEnd.Sp) f ∧ f pI = D.q i ∧ ∀ w, f (zt.symm (D.m i * w)) = (D.φ' i).symm w := fun i => by
    by_cases hi : i ≤ B.top
    · obtain ⟨f, hf⟩ := (D.coord i hi).symm.exists_emb_scaled (D.m_ne i)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => D.q 0, fun h => absurd h hi⟩
  choose f hf using h
  exact ⟨f, hf⟩

variable {lam : ℕ → CylEnd.Sp.S → (NodedSurface.sigma Y).S} (hl : ∀ i ≤ B.top, NodedSurface.IsEmb (X := MultiDisks.withK k) (Y := CylEnd.Sp) (lam i) ∧ lam i pI = D.q i ∧ ∀ w, lam i (zt.symm (D.m i * w)) = (D.φ' i).symm w)

omit hB in
include hl in
theorem lam_symm {i : ℕ} (hi : i ≤ B.top) (v : ℂ) : lam i (zt.symm v) = (D.φ' i).symm (v / D.m i) := by
  rw [← (hl i hi).2.2, mul_div_cancel₀ _ (D.m_ne i)]

include hl in
theorem lam_mem {i : ℕ} (hi : i ≤ B.top) (ζ : CylEnd.Sp.S) : lam i ζ ∈ connectedComponent (D.q i) := by
  rcases eq_pI_or ζ with rfl | ⟨v, rfl⟩
  · rw [(hl i hi).2.1]; exact mem_connectedComponent
  · rw [D.lam_symm hl hi]; exact D.symm_mem hB hi _

include hl in
theorem range_lam {i : ℕ} (hi : i ≤ B.top) : range (lam i) = connectedComponent (D.q i) := by
  have := Building.connected_Sp
  have h := (hl i hi).1.image_component pI
  rw [PreconnectedSpace.connectedComponent_eq_univ] at h
  exact image_univ.symm.trans (h.trans (congrArg _ (hl i hi).2.1))

include hl in
/-- **The points `ζ = v` of the cylinder `i` which are not removed** form an annulus. -/
theorem lam_mem_dom_iff {i : ℕ} (hi : i ≤ B.top) (v : ℂ) : lam i (zt.symm v) ∈ MultiDisks.dom 𝔅.𝒟 a ↔ (i < B.top → ‖a.at' (D.p i)‖ * ‖D.m i‖ < ‖v‖ * ‖D.d₂ i‖) ∧ ∀ j, i = j + 1 → ‖a.at' (D.p j)‖ * ‖v‖ < ‖D.d₁ i‖ * ‖D.m i‖ := by
  have hm : 0 < ‖D.m i‖ := norm_pos_iff.2 (D.m_ne i)
  rw [D.lam_symm hl hi, D.symm_mem_dom_iff hB hi]
  refine and_congr (forall_congr' fun _ => ?_) (forall_congr' fun j => forall_congr' fun _ => ?_)
  · rw [norm_mul, norm_div, div_mul_eq_mul_div, lt_div_iff₀ hm]
  · rw [norm_div, ← mul_div_assoc, div_lt_iff₀ hm]

omit hB in
/-- The norms of the factors. -/
theorem norm_m {i : ℕ} (hi : i < B.top) : ‖a.at' (D.p i)‖ * ‖D.m i‖ = ‖D.d₂ i‖ * (‖D.m (i + 1)‖ * ‖D.d₁ (i + 1)‖) := by
  have h : a.at' (D.p i) * D.m i = D.d₂ i * (D.m (i + 1) * D.d₁ (i + 1)) := by
    rw [D.m_eq hi]
    have h0 := D.a_ne i hi
    field_simp
  rw [← norm_mul, h, norm_mul, norm_mul]

omit hB in
theorem norm_a_pos {i : ℕ} (hi : i < B.top) : 0 < ‖a.at' (D.p i)‖ := norm_pos_iff.2 (D.a_ne i hi)

/-- The radii at which the discs at the `q_i` begin decrease. -/
theorem radius_le {i j : ℕ} (hj : j ≤ B.top) (hij : i ≤ j) : ‖D.m j‖ * ‖D.d₁ j‖ ≤ ‖D.m i‖ * ‖D.d₁ i‖ := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ l hl ih =>
    refine le_trans ?_ (ih (by omega))
    have hl' : l < B.top := hj
    have h2 : 0 < ‖D.d₂ l‖ := norm_pos_iff.2 (D.d₂_ne l hl'.le)
    have h3 := D.norm_m hl'
    have h4 := D.one_le_norm hB hl'.le
    have h5 : 0 ≤ ‖D.m l‖ := norm_nonneg _
    have h6 := (norm_at_lt a (D.p l)).le
    refine le_of_mul_le_mul_left ?_ h2
    rw [← h3]
    calc ‖a.at' (D.p l)‖ * ‖D.m l‖ ≤ 1 * ‖D.m l‖ := mul_le_mul_of_nonneg_right h6 h5
      _ ≤ (‖D.d₁ l‖ * ‖D.d₂ l‖) * ‖D.m l‖ := mul_le_mul_of_nonneg_right h4 h5
      _ = ‖D.d₂ l‖ * (‖D.m l‖ * ‖D.d₁ l‖) := by ring

include hl in
/-- **The annuli cover the sphere.** -/
theorem exists_mem_dom (ζ : CylEnd.Sp.S) : ∃ i ≤ B.top, lam i ζ ∈ MultiDisks.dom 𝔅.𝒟 a := by
  classical
  rcases eq_pI_or ζ with rfl | ⟨v, rfl⟩
  · exact ⟨0, Nat.zero_le _, by rw [(hl 0 (Nat.zero_le _)).2.1]; exact (D.q_mem_dom_iff hB (Nat.zero_le _)).2 rfl⟩
  let P : ℕ → Prop := fun i => ∀ j, i = j + 1 → ‖a.at' (D.p j)‖ * ‖v‖ < ‖D.d₁ i‖ * ‖D.m i‖
  have h0 : P 0 := fun j hj => absurd hj (by omega)
  have h1 : P (Nat.findGreatest P B.top) := Nat.findGreatest_spec (Nat.zero_le _) h0
  have h2 : Nat.findGreatest P B.top ≤ B.top := Nat.findGreatest_le _
  refine ⟨_, h2, (D.lam_mem_dom_iff hB hl h2 v).2 ⟨fun hi => ?_, h1⟩⟩
  have h3 : ¬ P (Nat.findGreatest P B.top + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hi
  set i := Nat.findGreatest P B.top
  have h4 : ‖D.d₁ (i + 1)‖ * ‖D.m (i + 1)‖ ≤ ‖a.at' (D.p i)‖ * ‖v‖ := by
    by_contra hcon
    refine h3 fun j hj => ?_
    obtain rfl : i = j := by omega
    exact not_le.1 hcon
  have ha := D.norm_a_pos hi
  have ha1 := norm_at_lt a (D.p i)
  have h5 := D.norm_m hi
  have h6 : 0 ≤ ‖D.d₂ i‖ := norm_nonneg _
  have h7 : 0 < ‖D.m i‖ := norm_pos_iff.2 (D.m_ne i)
  have h8 : ‖a.at' (D.p i)‖ * ‖D.m i‖ ≤ ‖a.at' (D.p i)‖ * (‖v‖ * ‖D.d₂ i‖) := by
    rw [h5]
    calc ‖D.d₂ i‖ * (‖D.m (i + 1)‖ * ‖D.d₁ (i + 1)‖) = ‖D.d₂ i‖ * (‖D.d₁ (i + 1)‖ * ‖D.m (i + 1)‖) := by ring
      _ ≤ ‖D.d₂ i‖ * (‖a.at' (D.p i)‖ * ‖v‖) := mul_le_mul_of_nonneg_left h4 h6
      _ = _ := by ring
  have h9 := le_of_mul_le_mul_left h8 ha
  exact (mul_lt_of_lt_one_left h7 ha1).trans_le h9

variable (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))

include hl in
/-- **Points of two cylinders with the same `ζ`** are the same point of the glued surface. -/
theorem proj_lam_eq {i j : ℕ} (hij : i < j) (hj : j ≤ B.top) {ζ : CylEnd.Sp.S} (h1 : lam i ζ ∈ MultiDisks.dom 𝔅.𝒟 a) (h2 : lam j ζ ∈ MultiDisks.dom 𝔅.𝒟 a) : MultiDisks.proj 𝔅.𝒟 a hk (lam i ζ) = MultiDisks.proj 𝔅.𝒟 a hk (lam j ζ) := by
  have hi : i < B.top := hij.trans_le hj
  rcases eq_pI_or ζ with rfl | ⟨v, rfl⟩
  · rw [(hl j hj).2.1, D.q_mem_dom_iff hB hj] at h2
    omega
  have c1 := ((D.lam_mem_dom_iff hB hl hi.le v).1 h1).1 hi
  obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  have c2 := ((D.lam_mem_dom_iff hB hl hj v).1 h2).2 j rfl
  have hj' : j < B.top := hj
  have b1 : 0 < ‖D.d₂ i‖ := norm_pos_iff.2 (D.d₂_ne i hi.le)
  have b2 : 0 < ‖D.d₂ j‖ := norm_pos_iff.2 (D.d₂_ne j hj'.le)
  have e1 : ‖D.m (i + 1)‖ * ‖D.d₁ (i + 1)‖ < ‖v‖ := by
    rw [D.norm_m hi, mul_comm ‖v‖] at c1
    exact lt_of_mul_lt_mul_left c1 b1.le
  have e2 : ‖D.d₂ j‖ * ‖v‖ < ‖D.m j‖ := by
    have h3 := mul_lt_mul_of_pos_left c2 b2
    rw [mul_comm ‖D.d₁ (j + 1)‖, ← D.norm_m hj', ← mul_assoc, mul_comm ‖D.d₂ j‖, mul_assoc] at h3
    exact lt_of_mul_lt_mul_left h3 (D.norm_a_pos hj').le
  obtain rfl : i = j := by
    by_contra hne
    have e3 : ‖v‖ < ‖D.m j‖ * ‖D.d₁ j‖ := by
      refine lt_of_mul_lt_mul_left (e2.trans_le ?_) b2.le
      calc ‖D.m j‖ = 1 * ‖D.m j‖ := (one_mul _).symm
        _ ≤ (‖D.d₁ j‖ * ‖D.d₂ j‖) * ‖D.m j‖ := mul_le_mul_of_nonneg_right (D.one_le_norm hB hj'.le) (norm_nonneg _)
        _ = _ := by ring
    exact absurd (e3.trans_le (D.radius_le hB hj'.le (show i + 1 ≤ j by omega))) (not_lt.2 e1.le)
  have hv : v ≠ 0 := fun h => by
    rw [h, norm_zero] at e1
    exact absurd e1 (not_lt.2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hm := D.m_ne i
  have hm' := D.m_ne (i + 1)
  have hd := D.d₂_ne i hi.le
  have hd' := D.d₁_ne (i + 1) hj
  have ha := D.a_ne i hi
  have hw : ‖v * D.d₂ i / D.m i‖ < 1 := by
    rw [norm_div, norm_mul, div_lt_one (norm_pos_iff.2 hm), mul_comm]; exact e2
  have hw' : ‖a.at' (D.p i) * D.m i / (v * D.d₂ i)‖ < 1 := by
    rw [norm_div, norm_mul, norm_mul, div_lt_one (mul_pos (norm_pos_iff.2 hv) b1)]; exact c1
  refine MultiDisks.Rel.proj_eq hk ((rel_iff_disc hB).2 ⟨_, _, (D.iface i hi).1, ha, _, _, hw, hw', by field_simp, ?_, ?_⟩)
  · rw [D.lam_symm hl hi.le, D.disc₂ i hi.le _ hw]
    congr 1; field_simp
  · rw [D.lam_symm hl hj, D.disc₁ _ hj _ hw', D.symm_eq_iff hB hj, D.m_eq hi]
    field_simp

include hl in
theorem eq_of_neck {i j : ℕ} (hi : i < B.top) (hj : j ≤ B.top) {ζ ζ' : CylEnd.Sp.S} {z' : (NodedSurface.sigma Y).S} (hz : s(D.p i, z') ∈ (NodedSurface.sigma Y).nodes) {w w' : ℂ} (h1 : ‖w‖ < 1) (h2 : ‖w'‖ < 1) (h3 : w * w' = a.at' (D.p i))
    (e : lam i ζ = (𝔅.chart (D.p i)).symm w) (e' : lam j ζ' = (𝔅.chart z').symm w') : ζ = ζ' := by
  obtain rfl : z' = D.q (i + 1) := eq_of_nodes hz (D.iface i hi).1
  have h4 := chart_symm_mem (𝔅 := 𝔅) (Or.inr (D.q_nodal hB hi)) h2.le
  rw [← e'] at h4
  obtain rfl : j = i + 1 := D.eq_of_mem hB hj hi (D.lam_mem hB hl hj ζ') h4
  have hw' : w' ≠ 0 := fun h' => D.a_ne i hi (by rw [← h3, h', mul_zero])
  have hd := D.d₁_ne (i + 1) hi
  rw [D.disc₂ i hi.le w h1, ← (hl i hi.le).2.2] at e
  rw [D.disc₁ _ hi w' h2, ← (D.symm_eq_iff hB hi (D.d₁ (i + 1) / w') _).2 (by field_simp), ← (hl _ hi).2.2] at e'
  rw [(hl i hi.le).1.injective e, (hl _ hi).1.injective e', D.m_mul hi h3]

include hl in
/-- **Different `ζ` give different points** of the glued surface. -/
theorem eq_of_proj_lam {i j : ℕ} (hi : i ≤ B.top) (hj : j ≤ B.top) {ζ ζ' : CylEnd.Sp.S} (h1 : lam i ζ ∈ MultiDisks.dom 𝔅.𝒟 a) (h2 : lam j ζ' ∈ MultiDisks.dom 𝔅.𝒟 a) (h : MultiDisks.proj 𝔅.𝒟 a hk (lam i ζ) = MultiDisks.proj 𝔅.𝒟 a hk (lam j ζ')) : ζ = ζ' := by
  rcases (MultiDisks.proj_eq_iff hk h1 h2).1 h with e | hr
  · obtain rfl := D.eq_of_mem hB hi hj (D.lam_mem hB hl hi ζ) (e ▸ D.lam_mem hB hl hj ζ')
    exact (hl i hi).1.injective e
  obtain ⟨z, z', hz, h0, w, w', c1, c2, c3, e, e'⟩ := (rel_iff_disc hB).1 hr
  have h4 := chart_symm_mem (𝔅 := 𝔅) (Or.inr ⟨_, hz, Sym2.mem_mk_left _ _⟩) c1.le
  rw [← e] at h4
  have h5 : z ∈ connectedComponent (D.q i) := by
    rw [connectedComponent_eq (D.lam_mem hB hl hi ζ), ← connectedComponent_eq h4]; exact mem_connectedComponent
  rcases D.nodal_cases hB hi ⟨_, hz, Sym2.mem_mk_left _ _⟩ h5 with ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩
  · exact D.eq_of_neck hB hl hi' hj hz c1 c2 c3 e e'
  · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    have hz' : s(z', D.q (l + 1)) ∈ (NodedSurface.sigma Y).nodes := by rw [Sym2.eq_swap]; exact hz
    obtain rfl : z' = D.p l := eq_of_nodes (x := D.q (l + 1)) hz (by rw [Sym2.eq_swap]; exact (D.iface l hi).1)
    have h6 := chart_symm_mem (𝔅 := 𝔅) (Or.inr (D.p_nodal hB hi)) c2.le
    rw [← e', ← connectedComponent_eq (D.p_mem (Nat.le_of_succ_le hi))] at h6
    obtain rfl : j = l := D.eq_of_mem hB hj (Nat.le_of_succ_le hi) (D.lam_mem hB hl hj ζ') h6
    exact (D.eq_of_neck hB hl hi (i := j) (j := j + 1) hi hz' c2 c1 (by rw [mul_comm, c3, D.a_q hB hi]) e' e).symm

/-! ### The embedding -/

/-- **A glued chain of trivial cylinders is a sphere with two punctures**: `0` is the highest and `∞` the lowest puncture, and `Φ(ζ = m_i w) = [φ'_i = w]` on the cylinder of the floor `i`. -/
theorem exists_emb (hW : IsClopen W) : ∃ Φ : CylEnd.Sp.S → (MultiDisks.glued 𝔅.𝒟 a hk).S, NodedSurface.IsEmb (X := MultiDisks.glued 𝔅.𝒟 a hk) (Y := CylEnd.Sp) Φ ∧ range Φ = MultiDisks.proj 𝔅.𝒟 a hk '' (W ∩ MultiDisks.dom 𝔅.𝒟 a) ∧
    (D.p B.top ∈ MultiDisks.dom 𝔅.𝒟 a ∧ Φ p0 = MultiDisks.proj 𝔅.𝒟 a hk (D.p B.top)) ∧ (D.q 0 ∈ MultiDisks.dom 𝔅.𝒟 a ∧ Φ pI = MultiDisks.proj 𝔅.𝒟 a hk (D.q 0)) ∧ (∀ ζ, Φ ζ ∉ (MultiDisks.glued 𝔅.𝒟 a hk).nodalPts) ∧
    ∀ i ≤ B.top, ∀ w : ℂ, (D.φ' i).symm w ∈ MultiDisks.dom 𝔅.𝒟 a → Φ (zt.symm (D.m i * w)) = MultiDisks.proj 𝔅.𝒟 a hk ((D.φ' i).symm w) := by
  classical
  obtain ⟨lam, hl⟩ := D.exists_param
  choose f hf hd using D.exists_mem_dom hB hl
  let Φ : CylEnd.Sp.S → (MultiDisks.glued 𝔅.𝒟 a hk).S := fun ζ => MultiDisks.proj 𝔅.𝒟 a hk (lam (f ζ) ζ)
  have hΦ : ∀ ζ, ∀ i ≤ B.top, lam i ζ ∈ MultiDisks.dom 𝔅.𝒟 a → Φ ζ = MultiDisks.proj 𝔅.𝒟 a hk (lam i ζ) := fun ζ i hi h => by
    rcases lt_trichotomy (f ζ) i with h1 | h1 | h1
    · exact D.proj_lam_eq hB hl hk h1 hi (hd ζ) h
    · change MultiDisks.proj 𝔅.𝒟 a hk (lam (f ζ) ζ) = _; rw [h1]
    · exact (D.proj_lam_eq hB hl hk h1 (hf ζ) h (hd ζ)).symm
  have hinj : Injective Φ := fun ζ ζ' h => D.eq_of_proj_lam hB hl hk (hf ζ) (hf ζ') (hd ζ) (hd ζ') h
  have hloc : ∀ ζ, ∀ᶠ ζ' in 𝓝 ζ, lam (f ζ) ζ' ∈ MultiDisks.dom 𝔅.𝒟 a := fun ζ => (hl _ (hf ζ)).1.continuous.continuousAt.eventually (MultiDisks.isOpen_dom.mem_nhds (hd ζ))
  have heq : ∀ ζ, Φ =ᶠ[𝓝 ζ] MultiDisks.proj 𝔅.𝒟 a hk ∘ lam (f ζ) := fun ζ => (hloc ζ).mono fun ζ' h => hΦ ζ' _ (hf ζ) h
  have hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ Φ := fun ζ => ((MultiDisks.contMDiffAt_proj hk (hd ζ)).comp ζ ((hl _ (hf ζ)).1.smooth ζ)).congr_of_eventuallyEq (heq ζ)
  have hopen : IsOpenMap Φ := isOpenMap_iff_nhds_le.2 fun ζ => by
    have h1 : (𝓝 ζ).map (lam (f ζ)) = 𝓝 (lam (f ζ) ζ) := (hl _ (hf ζ)).1.emb.map_nhds_eq ζ
    rw [map_congr (heq ζ), ← Filter.map_map, h1]
    exact (MultiDisks.map_nhds_proj hk (hd ζ)).ge
  refine ⟨Φ, ⟨.of_continuous_injective_isOpenMap hsm.continuous hinj hopen, hsm, fun ζ => ?_, fun ζ v => ?_⟩, ?_, ?_, ?_, fun ζ h => ?_, fun i hi w hw => ?_⟩
  · refine ⟨invFun Φ, leftInverse_invFun hinj, ?_⟩
    obtain ⟨g, g1, g2⟩ := (hl _ (hf ζ)).1.inv ζ
    refine (MultiDisks.contMDiffAt_iff_comp_proj hk (hd ζ)).2 (g2.congr_of_eventuallyEq ?_)
    have h1 : (𝓝 ζ).map (lam (f ζ)) = 𝓝 (lam (f ζ) ζ) := (hl _ (hf ζ)).1.emb.map_nhds_eq ζ
    refine Filter.Eventually.filter_mono h1.ge (eventually_map.2 ?_)
    filter_upwards [hloc ζ] with ζ' h
    rw [g1, comp_apply, ← hΦ ζ' _ (hf ζ) h]
    exact leftInverse_invFun hinj ζ'
  · have h1 : ∀ v, tm CylEnd.Sp (MultiDisks.glued 𝔅.𝒟 a hk) Φ ζ v = MultiDisks.D 𝔅.𝒟 a hk (lam (f ζ) ζ) (tm CylEnd.Sp (MultiDisks.withK k) (lam (f ζ)) ζ v) := fun v => by
      have h2 := (heq ζ).mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2))
      have h3 := mfderiv_comp ζ (MultiDisks.mdifferentiableAt_proj hk (hd ζ)) ((hl _ (hf ζ)).1.mdiff ζ)
      exact congrArg (fun L : E2 →L[ℝ] E2 => L v) (h2.trans h3)
    rw [h1, h1, (hl _ (hf ζ)).1.holo]
    exact MultiDisks.D_J hk (hd ζ) _
  · ext η
    constructor
    · rintro ⟨ζ, rfl⟩
      exact ⟨_, ⟨hW.connectedComponent_subset (D.mem _ (hf ζ)) (D.lam_mem hB hl (hf ζ) ζ), hd ζ⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      obtain ⟨i, hi, h1⟩ := D.cover x hx
      rw [← D.range_lam hB hl hi] at h1
      obtain ⟨ζ, rfl⟩ := h1
      exact ⟨ζ, hΦ ζ i hi hx'⟩
  · have h1 : (D.φ' B.top).symm 0 = D.p B.top := (D.coord _ le_rfl).symm_zero'
    have h2 : D.p B.top ∈ MultiDisks.dom 𝔅.𝒟 a := by
      rw [← h1, D.symm_mem_dom_iff hB le_rfl]
      exact ⟨fun h => absurd h (lt_irrefl _), fun j _ => by rw [norm_zero, mul_zero]; exact norm_pos_iff.2 (D.d₁_ne _ le_rfl)⟩
    have h3 : lam B.top p0 = D.p B.top := by
      rw [← h1, ← (hl _ le_rfl).2.2 0, mul_zero, show zt.symm (0 : ℂ) = p0 from isCylCoord_sp.symm_zero]
    exact ⟨h2, by rw [hΦ p0 _ le_rfl (h3 ▸ h2), h3]⟩
  · have h1 := (hl 0 (Nat.zero_le _)).2.1
    have h2 := (D.q_mem_dom_iff hB (Nat.zero_le _)).2 rfl
    exact ⟨h2, by rw [hΦ pI 0 (Nat.zero_le _) (h1 ▸ h2), h1]⟩
  · obtain ⟨z, hz, h0, h1⟩ := (MultiDisks.mem_nodalPts_glued hk).1 h
    have h2 : z = lam (f ζ) ζ := MultiDisks.eq_of_proj_eq hk (MultiDisks.mem_core_of_at hz h0) (hd ζ) h1
    rcases D.nodal_cases hB (hf ζ) hz (h2 ▸ D.lam_mem hB hl (hf ζ) ζ) with ⟨h3, hi⟩ | ⟨h3, hi⟩
    · exact D.a_ne _ hi (h3 ▸ h0)
    · obtain ⟨l, hl'⟩ : ∃ l, f ζ = l + 1 := ⟨f ζ - 1, by omega⟩
      have hl2 : l < B.top := by have := hf ζ; omega
      rw [h3, hl', D.a_q hB hl2] at h0
      exact D.a_ne _ hl2 h0
  · rw [← (hl i hi).2.2 w] at hw ⊢
    exact hΦ _ i hi hw

end Building

end ColumnData

/-! ## 4. The chain of a part of a building -/

/-- **A part `W` of a building which consists of trivial cylinders**, with exactly one of them on the floor `0`, is such a chain. The products `d₁ d₂` are given by the numbers `Λ`, which do not depend on the coordinates. -/
theorem exists_columnData {κ : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ) {W : Set (NodedSurface.sigma Y).S} {𝔅 : BuildingDisks B} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hW : B.IsRange W 0 B.top)
    (Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ) (ht : ∀ x ∈ W, B.IsTrivialCyl x) {q₀ : (NodedSurface.sigma Y).S} (h0 : q₀ ∈ W ∧ q₀ ∈ B.negAll ∧ B.floor q₀ = 0) (h1 : ∀ q ∈ W, q ∈ B.negAll → B.floor q = 0 → q = q₀)
    (cyl : ∀ q p, q ∈ W → B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ), (MultiDisks.withK k).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ q p ∧
      (∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart p).symm w = φ'.symm (w / d₂))
    (ha : ∀ z z', B.IsIface z z' → z ∈ W → a.at' z ≠ 0) : ∃ D : ColumnData B W 𝔅 a k, D.q 0 = q₀ ∧ ∀ i ≤ B.top, D.d₁ i * D.d₂ i = Λ (D.q i) (D.p i) := by
  classical
  -- exactly one negative puncture on every floor
  have key : ∀ i ≤ B.top, ∃ q ∈ W, q ∈ B.negAll ∧ B.floor q = i ∧ ∀ q' ∈ W, q' ∈ B.negAll → B.floor q' = i → q' = q := fun i => by
    induction i with
    | zero => exact fun _ => ⟨q₀, h0.1, h0.2.1, h0.2.2, h1⟩
    | succ i ih =>
      intro hi
      obtain ⟨q, c1, c2, c3, c4⟩ := ih (by omega)
      obtain ⟨p, hp⟩ := exists_cylPair_right hB c2 (ht q c1)
      have hpW : p ∈ W := hW.clopen.connectedComponent_subset c1 hp.2.2.1
      obtain ⟨q', e1, e2⟩ := DropGluing.exists_iface_up hW hpW hp.2.1 (by rw [hp.floor_eq hB, c3]; exact hi)
      refine ⟨q', e1, Or.inr ⟨p, e2⟩, by rw [e2.2, hp.floor_eq hB, c3], fun q'' f1 f2 f3 => ?_⟩
      obtain ⟨p', g1, g2⟩ := DropGluing.exists_iface_down hW f1 f2 (by omega)
      obtain ⟨r, hr⟩ := exists_cylPair_left hB (Or.inr ⟨q'', g2⟩ : p' ∈ B.posAll) (ht p' g1)
      have g3 : r ∈ W := hW.clopen.connectedComponent_subset g1 (by rw [← connectedComponent_eq hr.2.2.1]; exact mem_connectedComponent)
      have g4 : B.floor r = i := by have := g2.2; have := hr.floor_eq hB; omega
      obtain rfl := c4 r g3 hr.1 g4
      obtain rfl := hr.unique_right hB hp
      exact g2.eq_right e2
  have key' : ∀ i, ∃ q, i ≤ B.top → q ∈ W ∧ q ∈ B.negAll ∧ B.floor q = i ∧ ∀ q' ∈ W, q' ∈ B.negAll → B.floor q' = i → q' = q := fun i => by
    by_cases hi : i ≤ B.top
    · obtain ⟨q, h⟩ := key i hi; exact ⟨q, fun _ => h⟩
    · exact ⟨q₀, fun h => absurd h hi⟩
  choose q hq using key'
  have hp : ∀ i, ∃ p, i ≤ B.top → B.IsCylPair (q i) p := fun i => by
    by_cases hi : i ≤ B.top
    · obtain ⟨p, h⟩ := exists_cylPair_right hB (hq i hi).2.1 (ht _ (hq i hi).1); exact ⟨p, fun _ => h⟩
    · exact ⟨q₀, fun h => absurd h hi⟩
  choose p hp using hp
  have hc : ∀ i, ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ), i ≤ B.top → (MultiDisks.withK k).IsCylCoord (q i) (p i) φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ (q i) (p i) ∧
      (∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart (q i)).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart (p i)).symm w = φ'.symm (w / d₂) := fun i => by
    by_cases hi : i ≤ B.top
    · obtain ⟨φ, φ', d₁, d₂, h⟩ := cyl _ _ (hq i hi).1 (hp i hi); exact ⟨φ, φ', d₁, d₂, fun _ => h⟩
    · exact ⟨𝔅.chart q₀, 𝔅.chart q₀, 0, 0, fun h => absurd h hi⟩
  choose φ φ' d₁ d₂ hc using hc
  have hpW : ∀ i ≤ B.top, p i ∈ W := fun i hi => hW.clopen.connectedComponent_subset (hq i hi).1 (hp i hi).2.2.1
  have hif : ∀ i < B.top, B.IsIface (p i) (q (i + 1)) := fun i hi => by
    have hf : B.floor (p i) = i := ((hp i hi.le).floor_eq hB).trans (hq i hi.le).2.2.1
    obtain ⟨q', e1, e2⟩ := DropGluing.exists_iface_up hW (hpW i hi.le) (hp i hi.le).2.1 (by omega)
    rwa [← (hq (i + 1) hi).2.2.2 q' e1 (Or.inr ⟨_, e2⟩) (by rw [e2.2, hf])]
  refine ⟨⟨q, p, φ, φ', d₁, d₂, fun i hi => (hq i hi).1, hp, fun i hi => (hq i hi).2.2.1, hif, fun i hi => (hc i hi).1, fun i hi => (hc i hi).2.1, fun i hi => (hc i hi).2.2.1, fun i hi => (hc i hi).2.2.2.2.1, fun i hi => (hc i hi).2.2.2.2.2,
    fun i hi => ha _ _ (hif i hi) (hpW i hi.le), fun x hx => ?_⟩, h1 _ (hq 0 (Nat.zero_le _)).1 (hq 0 (Nat.zero_le _)).2.1 (hq 0 (Nat.zero_le _)).2.2.1, fun i hi => (hc i hi).2.2.2.1⟩
  obtain ⟨-, -, r, hr, -, hrx, -⟩ := IsTrivialCyl.exists_punct hB (ht x hx)
  have hrW : r ∈ W := hW.clopen.connectedComponent_subset hx hrx
  have hi := hW.floor_le r hrW
  refine ⟨B.floor r, hi, ?_⟩
  rw [← (hq _ hi).2.2.2 r hrW hr rfl, ← connectedComponent_eq hrx]
  exact mem_connectedComponent

end SFT
