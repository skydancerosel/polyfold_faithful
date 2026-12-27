import SFT.Building.StraightenSplitParts
import SFT.Building.DropCylinderChain
import SFT.Building.Pieces

/-!
# Decomposition of glued surfaces, 13: the trivial cylinders of a building

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3, 8 and 13.

* `LinearCyls 𝔅`: at the punctures of the trivial cylinders the coordinates of `𝔅` are linear functions of the coordinate `w` of the cylinder with `w = 0` there.
* **`LinearCyls.exists_cylData`**: then the trivial cylinders satisfy the hypotheses of `exists_partGluing`, for all coordinate changes at the ends which are the identity at the ends of the cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

/-- **The cylinders in smaller discs.** -/
theorem EndDiscs.IsCyl.scale {S E : Type} {𝔇 : EndDiscs S E} {C : Set S} {e₁ e₂ : E} {g₁ g₂ : ℂ → S} {s : ℂ} (h : 𝔇.IsCyl C e₁ e₂ g₁ g₂ s) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : (𝔇.scale ρ).IsCyl C e₁ e₂ g₁ g₂ (s / ρ) := by
  have h0 : ∀ t : ℂ, ‖s / ρ * t‖ = ‖s * t‖ / ρ := fun t => by rw [div_mul_eq_mul_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have h1 : ∀ t : ℂ, ‖s / ρ * t‖ < 1 ↔ ‖s * t‖ < ρ := fun t => by rw [h0, div_lt_one hρ]
  refine ⟨?_, fun p hp => h.sub₁ hp.1, fun p hp => h.sub₂ hp.1, h.mem₁, h.mem₂, h.inj₁, h.inj₂, h.eq_iff, h.cover₁, h.cover₂, fun t => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have := h0 1
    rw [mul_one, mul_one] at this
    rw [this, le_div_iff₀ hρ, one_mul]; exact hρ1.trans h.one_le
  · rw [h1]
    constructor
    · rintro ⟨h2, h3⟩
      rwa [h.val₁ t ((h.disc₁ t).1 h2)] at h3
    · intro h2
      have h3 := h2.trans_le hρ1
      exact ⟨(h.disc₁ t).2 h3, by rw [h.val₁ t h3]; exact h2⟩
  · rw [h1]
    constructor
    · rintro ⟨h2, h3⟩
      rwa [h.val₂ t ((h.disc₂ t).1 h2)] at h3
    · intro h2
      have h3 := h2.trans_le hρ1
      exact ⟨(h.disc₂ t).2 h3, by rw [h.val₂ t h3]; exact h2⟩
  · have h3 := ((h1 t).1 ht).trans_le hρ1
    change 𝔇.h e₁ (g₁ t) / ρ = _
    rw [h.val₁ t h3, div_mul_eq_mul_div]
  · have h3 := ((h1 t).1 ht).trans_le hρ1
    change 𝔇.h e₂ (g₂ t) / ρ = _
    rw [h.val₂ t h3, div_mul_eq_mul_div]

/-- The inverse of a chart is holomorphic. -/
theorem NodedSurface.IsHolChart.holCurve_symm {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) {t : ℂ} (ht : t ∈ φ.target) : HolCurve X.j φ.symm t := by
  have hs : φ.symm t ∈ φ.source := φ.map_target ht
  have h1 := hφ.hasMFDerivAt_symm hs
  rw [φ.right_inv ht] at h1
  exact ⟨_, h1, fun v => (hφ.J_vec hs v).symm⟩

theorem HolCurve.comp_mul {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {κ : AlmostComplexStructure E2 M} {g : ℂ → M} (a t : ℂ) (h : HolCurve κ g (a * t)) : HolCurve κ (fun t => g (a * t)) t := by
  obtain ⟨T, h1, h2⟩ := h
  let A : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) a
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun t => a * t) t A := A.hasFDerivAt.hasMFDerivAt
  refine ⟨T ∘L A, h1.comp t h3, fun v => ?_⟩
  change T (a * (Complex.I * v)) = κ.J _ (T (a * v))
  rw [mul_left_comm]; exact h2 _

section Main

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ} {H : StableHamiltonian E₀ Q n}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {𝔅 : BuildingDisks B}

/-- **The coordinates at the punctures of the trivial cylinders are linear** in the coordinates `w = φ` and `w = φ' = 1/φ` of the cylinder. -/
def LinearCyls (𝔅 : BuildingDisks B) : Prop := ∀ q p, B.IsCylPair q p → ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d d' : ℂ), (NodedSurface.sigma Y).IsCylCoord p q φ φ' ∧ d ≠ 0 ∧ d' ≠ 0 ∧
  (∀ z : ℂ, ‖z‖ < 1 → (𝔅.chart p).symm z = φ.symm (z / d)) ∧ ∀ z : ℂ, ‖z‖ < 1 → (𝔅.chart q).symm z = φ'.symm (z / d')

/-- Without trivial cylinders there is no condition. -/
theorem linearCyls_of_empty (h : ∀ x, ¬ B.IsTrivialCyl x) (𝔅 : BuildingDisks B) : LinearCyls 𝔅 := fun q _ h1 => (h q h1.2.2.2).elim

/-- **One cylinder.** -/
theorem LinearCyls.isCyl (hL : LinearCyls 𝔅) (hB : B.IsBuilding k δ₀) {g : RawEnd B → ℂ → ℂ} {x y : RawEnd B} (h : B.IsCylPair x.pt y.pt) (hx : ∀ z, g x z = z) (hy : ∀ z, g y z = z) :
    ∃ (g₁ g₂ : ℂ → (NodedSurface.sigma Y).S) (s : ℂ), (discsAt 𝔅 RawEnd.pt g).IsCyl (connectedComponent x.pt) x y g₁ g₂ s ∧ (∀ t, HolCurve (NodedSurface.sigma Y).j g₁ t) ∧ ∀ t, HolCurve (NodedSurface.sigma Y).j g₂ t := by
  obtain ⟨φ, φ', d, d', C, hd, hd', h1, h2⟩ := hL _ _ h
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = d * d' := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have hs0 : s ≠ 0 := fun e => mul_ne_zero hd hd' (by rw [← hs, e]; ring)
  have hcc : connectedComponent y.pt = connectedComponent x.pt := (connectedComponent_eq h.2.2.1).symm
  have hne : x ≠ y := fun e => h.ne hB (congrArg RawEnd.pt e).symm
  have t1 : ∀ t, t ∈ φ.target := fun t => C.target ▸ mem_univ t
  have t2 : ∀ t, t ∈ φ'.target := fun t => C.target' ▸ mem_univ t
  have hsrc : φ.source = connectedComponent x.pt \ {x.pt} := by rw [C.source, hcc]
  have hp0 : φ.symm 0 = y.pt := by have := φ.left_inv C.pos.1; rwa [C.pos.2.1] at this
  have hq0 : φ'.symm 0 = x.pt := by have := φ'.left_inv C.neg.1; rwa [C.neg.2.1] at this
  have eq0 : ∀ a c, φ'.symm a = φ.symm c ↔ a * c = 1 := fun a c => by
    rcases eq_or_ne a 0 with rfl | ha
    · refine ⟨fun e => ?_, fun e => by simp at e⟩
      have h3 : φ.symm c ∈ φ.source := φ.map_target (t1 c)
      rw [hsrc, ← e, hq0] at h3
      exact absurd rfl h3.2
    · rw [C.inv a ha]
      refine ⟨fun e => ?_, fun e => by rw [eq_inv_of_mul_eq_one_right e]⟩
      rw [← φ.symm.injOn (t1 _) (t1 _) e, mul_inv_cancel₀ ha]
  have m1 : s / d' ≠ 0 := div_ne_zero hs0 hd'
  have m2 : s / d ≠ 0 := div_ne_zero hs0 hd
  have e1 : ∀ t, s * t / d' = s / d' * t := fun t => by ring
  have e2 : ∀ t, s * t / d = s / d * t := fun t => by ring
  have cov : ∀ w ∈ connectedComponent x.pt, w = φ'.symm 0 ∨ ∃ t, w = φ.symm t := fun w hw => by
    rcases eq_or_ne w x.pt with rfl | hw'
    · exact Or.inl hq0.symm
    · exact Or.inr ⟨φ w, (φ.left_inv (hsrc.symm ▸ ⟨hw, hw'⟩)).symm⟩
  have memφ : ∀ t, φ.symm t ∈ connectedComponent x.pt := fun t => (hsrc.subset (φ.map_target (t1 t))).1
  have memφ' : ∀ t, φ'.symm t ∈ connectedComponent x.pt := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [hq0]; exact mem_connectedComponent
    · rw [C.inv t ht]; exact memφ _
  have D1 : ∀ t, φ'.symm (s / d' * t) ∈ (discsAt 𝔅 RawEnd.pt g).D x ↔ ‖s * t‖ < 1 := fun t => by
    rw [mem_discsAt_iff RawEnd.pt_mem]
    constructor
    · rintro ⟨z, hz, h3⟩
      rw [h2 z hz] at h3
      have h4 := φ'.symm.injOn (t2 _) (t2 _) h3
      rw [← e1, div_left_inj' hd'] at h4
      rwa [← h4]
    · exact fun ht => ⟨s * t, ht, by rw [h2 _ ht, e1]⟩
  have D2 : ∀ t, φ.symm (s / d * t) ∈ (discsAt 𝔅 RawEnd.pt g).D y ↔ ‖s * t‖ < 1 := fun t => by
    rw [mem_discsAt_iff RawEnd.pt_mem]
    constructor
    · rintro ⟨z, hz, h3⟩
      rw [h1 z hz] at h3
      have h4 := φ.symm.injOn (t1 _) (t1 _) h3
      rw [← e2, div_left_inj' hd] at h4
      rwa [← h4]
    · exact fun ht => ⟨s * t, ht, by rw [h1 _ ht, e2]⟩
  have key : ∀ t u, φ'.symm (s / d' * t) = φ.symm (s / d * u) ↔ t * u = 1 := fun t u => by
    rw [eq0]
    have h4 : s / d' * t * (s / d * u) = t * u := by field_simp; rw [hs]; ring
    rw [h4]
  refine ⟨fun t => φ'.symm (s / d' * t), fun t => φ.symm (s / d * t), s, ⟨?_, ?_, ?_, fun t => memφ' _, fun t => memφ _, fun t u e => ?_, fun t u e => ?_, key, ?_, ?_, D1, D2, fun t ht => ?_, fun t ht => ?_⟩,
    fun t => (C.neg.holCurve_symm (t2 _)).comp_mul _ t, fun t => (C.pos.holCurve_symm (t1 _)).comp_mul _ t⟩
  · by_contra hlt
    have h3 : ‖s * 1‖ < 1 := by rw [mul_one]; exact not_le.1 hlt
    have h4 := (D1 1).2 h3
    have h5 := (D2 1).2 h3
    rw [← (key 1 1).2 (mul_one 1)] at h5
    obtain ⟨z, hz, e3⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 h4
    obtain ⟨z', hz', e4⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 h5
    exact Set.disjoint_left.1 (𝔅.disjoint_disc x.pt_mem y.pt_mem (h.ne hB).symm) ⟨z, mem_closedBall_zero_iff.2 hz.le, e3⟩ ⟨z', mem_closedBall_zero_iff.2 hz'.le, e4⟩
  · rintro w hw
    obtain ⟨z, hz, rfl⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 hw
    rw [h2 z hz]; exact memφ' _
  · rintro w hw
    obtain ⟨z, hz, rfl⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 hw
    rw [h1 z hz]; exact memφ _
  · exact mul_left_cancel₀ m1 (φ'.symm.injOn (t2 _) (t2 _) e)
  · exact mul_left_cancel₀ m2 (φ.symm.injOn (t1 _) (t1 _) e)
  · intro w hw
    rcases eq_or_ne w y.pt with rfl | hw'
    · exact Or.inl (by simp only [mul_zero]; exact hp0.symm)
    · rcases cov w hw with rfl | ⟨t, rfl⟩
      · exact Or.inr ⟨0, (congrArg φ'.symm (mul_zero _)).symm⟩
      · have ht : t ≠ 0 := by rintro rfl; exact hw' hp0
        exact Or.inr ⟨(s / d')⁻¹ * t⁻¹, by rw [mul_inv_cancel_left₀ m1]; exact ((eq0 _ _).2 (inv_mul_cancel₀ ht)).symm⟩
  · intro w hw
    rcases cov w hw with rfl | ⟨t, rfl⟩
    · exact Or.inl (congrArg φ'.symm (mul_zero _)).symm
    · exact Or.inr ⟨(s / d)⁻¹ * t, by rw [mul_inv_cancel_left₀ m2]⟩
  · have h3 := h2 (s * t) ht
    rw [e1] at h3
    change (discsAt 𝔅 RawEnd.pt g).h x (φ'.symm (s / d' * t)) = _
    rw [← h3, discsAt_h RawEnd.pt_mem ht.le, hx]
  · have h3 := h1 (s * t) ht
    rw [e2] at h3
    change (discsAt 𝔅 RawEnd.pt g).h y (φ.symm (s / d * t)) = _
    rw [← h3, discsAt_h RawEnd.pt_mem ht.le, hy]

variable {K : Type} [Finite K] {I' : K → Type} [∀ b, Finite (I' b)] {Y' : ∀ b, I' b → NodalSurface 0} {C : ∀ b, BuildingData H (NodedSurface.sigma (Y' b))} {k' : K → ℕ} {δ₁ : K → OrbitsStar H → ℝ}
  {e : ∀ b, (NodedSurface.sigma (Y' b)).S → (NodedSurface.sigma Y).S} (hC : ∀ b, (C b).IsBuilding (k' b) (δ₁ b)) (hR : ∀ b, (C b).IsRestr B (e b)) (hI : ∀ b, IsEmpty (IfacePair (C b)))

theorem mem_punct_of_free {X : NodedSurface} {D : BuildingData H X} {y : X.S} (hy : y ∈ D.neg ∪ D.pos) : y ∈ D.punct := hy.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)

/-- The special points of a trivial cylinder are its two punctures. -/
theorem IsTrivialCyl_punct {X : NodedSurface} {D : BuildingData H X} {x z : X.S} (hx : D.IsTrivialCyl x) (hz : z ∈ D.special) (h : z ∈ connectedComponent x) : z ∈ D.punct := by
  obtain ⟨-, w, hw, w', hw', -, hs, -⟩ := hx
  rcases hs.subset ⟨hz, h⟩ with rfl | rfl
  exacts [Or.inl hw, Or.inr hw']

/-- An end which is not an inner end is a puncture of `B`. -/
theorem mem_punct_of_notMem_inner (hB : B.IsBuilding k δ₀) (hcov : ∀ x, ¬ B.IsTrivialCyl x → x ∈ ⋃ b, range (e b)) {x : RawEnd B} (hx : x ∉ innerEnds hC hR hI) : x.pt ∈ B.punct := by
  by_cases ht : B.IsTrivialCyl x.pt
  · exact IsTrivialCyl_punct ht (x.pt_mem.elim (fun h => BuildingData.punct_subset_special h) Or.inr) mem_connectedComponent
  · obtain ⟨b, y, h⟩ := mem_iUnion.1 (hcov _ ht)
    rw [← h]
    exact ((hR b).punct y).2 (mem_punct_of_free (exists_free_of_pt hC hR hI hB hx h))

/-- The other point of the nodal pair of such an end. -/
theorem iface_of_notMem_inner (hB : B.IsBuilding k δ₀) (hcov : ∀ x, ¬ B.IsTrivialCyl x → x ∈ ⋃ b, range (e b)) {i : I} {x : nodalPts (Y i)} (hx : (.inl ⟨i, x⟩ : RawEnd B) ∉ innerEnds hC hR hI) :
    B.IsIface ⟨i, x.1⟩ ⟨i, (partner x).1⟩ ∨ B.IsIface ⟨i, (partner x).1⟩ ⟨i, x.1⟩ := by
  have hn : s((⟨i, x.1⟩ : (NodedSurface.sigma Y).S), ⟨i, (partner x).1⟩) ∈ (NodedSurface.sigma Y).nodes := mem_nodes_sigma.2 ⟨i, x, rfl, rfl⟩
  rcases hB.floor_node _ _ hn with h | h
  · exact absurd (mem_punct_of_notMem_inner hC hR hI hB hcov hx) (BuildingData.IsBuilding.notMem_punct hB (⟨hn, h⟩ : B.IsNode _ _))
  · exact h

/-- **The trivial cylinders of a building with linear coordinates**, as data for `exists_partGluing`. The pieces cover all points off the trivial cylinders, and contain no points of these. -/
theorem LinearCyls.exists_cylData (hL : LinearCyls 𝔅) (hB : B.IsBuilding k δ₀) (hcov : ∀ x, ¬ B.IsTrivialCyl x → x ∈ ⋃ b, range (e b)) (hnot : ∀ b y, ¬ B.IsTrivialCyl (e b y)) :
    ∃ (ι : Type) (l : List ι) (up : RawEnd B → Prop) (ℓ : RawEnd B → ℤ) (𝒵 : CylFamily (NodedSurface.sigma Y).S (RawEnd B) ι), (⋃ i ∈ l, 𝒵.C i) = {y | ∀ b, y ∉ range (e b)} ∧ (∀ i ∈ l, IsClopen (𝒵.C i)) ∧ (∀ i ∈ l, IsPreconnected (𝒵.C i)) ∧
      (∀ i ∈ l, ∀ t, B.IsTrivialCyl (𝒵.g₁ i t) ∧ HolCurve (NodedSurface.sigma Y).j (𝒵.g₁ i) t) ∧ (∀ i ∈ l, ∀ t, B.IsTrivialCyl (𝒵.g₂ i t) ∧ HolCurve (NodedSurface.sigma Y).j (𝒵.g₂ i) t) ∧
      ∀ (g : RawEnd B → ℂ → ℂ), (∀ x : RawEnd B, B.IsTrivialCyl x.pt → ∀ z, g x z = z) → ∀ (c : ∀ i, (Y i).nodes → ℂ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
        CylHypFree univ ((discsAt 𝔅 RawEnd.pt g).scale ρ) (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)) (range Sum.inr) ⟨𝒵.C, 𝒵.e₁, 𝒵.e₂, 𝒵.g₁, 𝒵.g₂, fun i => 𝒵.s i / ρ⟩ up ℓ l := by
  classical
  let ι : Type := {w : RawEnd B × RawEnd B // B.IsCylPair w.1.pt w.2.pt}
  have hfE : Finite (RawEnd B) := by
    have : Finite (FreePunct B) := (hB.finite_neg.union hB.finite_pos).to_subtype
    infer_instance
  let _ : Fintype ι := Fintype.ofFinite ι
  choose g₁ g₂ s h1 h2 h3 using fun i : ι => hL.isCyl hB (g := fun _ z => z) i.2 (fun _ => rfl) fun _ => rfl
  have cong : ∀ i : ι, ∀ w ∈ connectedComponent i.1.1.pt, B.IsTrivialCyl w := fun i w hw => (BuildingData.isTrivialCyl_congr (connectedComponent_eq hw)).1 i.2.2.2.2
  have hloc : LocallyConnectedSpace (NodedSurface.sigma Y).S := ChartedSpace.locallyConnectedSpace E2 _
  have hin : ∀ x : RawEnd B, B.IsTrivialCyl x.pt → x ∉ innerEnds hC hR hI := by
    rintro _ h ⟨b, x', rfl⟩
    rw [RawEnd.pt_map] at h; exact hnot b _ h
  have hAF : ∀ x : RawEnd B, x ∉ innerEnds hC hR hI → x ∈ (rawPairs B (fun _ _ => 0)).A \ innerEnds hC hR hI ∪ range Sum.inr := fun x hx => by
    rcases x with x | x
    exacts [Or.inl ⟨⟨x, rfl⟩, hx⟩, Or.inr ⟨x, rfl⟩]
  have hnode : ∀ i (x : nodalPts (Y i)), (.inl ⟨i, x⟩ : RawEnd B) ∉ innerEnds hC hR hI → B.IsIface ⟨i, x.1⟩ ⟨i, (partner x).1⟩ ∨ B.IsIface ⟨i, (partner x).1⟩ ⟨i, x.1⟩ := fun i x => iface_of_notMem_inner hC hR hI hB hcov
  refine ⟨ι, Finset.univ.toList, fun x => x.pt ∈ B.posAll, fun x => B.floor x.pt, ⟨fun i => connectedComponent i.1.1.pt, fun i => i.1.1, fun i => i.1.2, g₁, g₂, s⟩, ?_, fun i _ => ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩, fun i _ => isPreconnected_connectedComponent,
    fun i _ t => ⟨cong i _ ((h1 i).mem₁ t), h2 i t⟩, fun i _ t => ⟨cong i _ ((h1 i).mem₂ t), h3 i t⟩, fun g hg c ρ hρ hρ1 => ?_⟩
  · ext y
    constructor
    · intro hy b ⟨w, hw⟩
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hy
      exact hnot b w (hw ▸ cong i y hi)
    · intro hy
      have ht : B.IsTrivialCyl y := by
        by_contra h; exact (mem_iUnion.1 (hcov y h)).elim hy
      obtain ⟨z, hz, z', hz', m1, m2, -⟩ := BuildingData.IsTrivialCyl.exists_punct hB ht
      obtain ⟨x, hx⟩ := RawEnd.exists_pt (B := B) (Or.inl (Or.inl hz))
      obtain ⟨x', hx'⟩ := RawEnd.exists_pt (B := B) (Or.inl (Or.inr hz'))
      have hp : B.IsCylPair x'.pt x.pt := by
        rw [hx, hx']
        exact ⟨hz', hz, connectedComponent_eq m2 ▸ m1, (BuildingData.isTrivialCyl_congr (connectedComponent_eq m2)).1 ht⟩
      refine mem_iUnion₂.2 ⟨⟨(x', x), hp⟩, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
      change y ∈ connectedComponent x'.pt
      rw [hx', ← connectedComponent_eq m2]; exact mem_connectedComponent
  · have hh : ∀ i : ι, (discsAt 𝔅 RawEnd.pt g).IsCyl (connectedComponent i.1.1.pt) i.1.1 i.1.2 (g₁ i) (g₂ i) (s i) := fun i => by
      have a := h1 i
      have e1 : ∀ p, (discsAt 𝔅 RawEnd.pt g).h i.1.1 p = (discsAt 𝔅 RawEnd.pt (fun _ z => z)).h i.1.1 p := fun p => hg i.1.1 i.2.2.2.2 _
      have e2 : ∀ p, (discsAt 𝔅 RawEnd.pt g).h i.1.2 p = (discsAt 𝔅 RawEnd.pt (fun _ z => z)).h i.1.2 p := fun p => hg i.1.2 (cong i _ i.2.2.2.1) _
      exact ⟨a.one_le, a.sub₁, a.sub₂, a.mem₁, a.mem₂, a.inj₁, a.inj₂, a.eq_iff, a.cover₁, a.cover₂, a.disc₁, a.disc₂, fun t ht => (e1 _).trans (a.val₁ t ht), fun t ht => (e2 _).trans (a.val₂ t ht)⟩
    refine ⟨⟨?_, ?_⟩, Finset.nodup_toList _, fun i _ => (hh i).scale hρ hρ1, fun i _ => hAF _ (hin _ i.2.2.2.2), fun i _ => hAF _ (hin _ (cong i _ i.2.2.2.1)), fun i _ h => ?_, fun i _ => i.2.2.1, fun i _ => ?_, fun _ _ => subset_univ _, fun i _ j _ hij => ?_, fun i _ x _ h4 h5 => ?_⟩
    · rintro _ ⟨⟨⟨i, x⟩, rfl⟩, hx⟩
      change (⟨i, (partner x).1⟩ : (NodedSurface.sigma Y).S) ∈ B.posAll ↔ (⟨i, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.posAll
      rcases hnode i x hx with h | h
      · have a1 : (⟨i, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.posAll := Or.inr ⟨_, h⟩
        have a2 : (⟨i, (partner x).1⟩ : (NodedSurface.sigma Y).S) ∈ B.negAll := Or.inr ⟨_, h⟩
        exact ⟨fun h' => (Set.disjoint_left.1 hB.disjoint_punct h' a2).elim, fun h' => (h' a1).elim⟩
      · have a1 : (⟨i, (partner x).1⟩ : (NodedSurface.sigma Y).S) ∈ B.posAll := Or.inr ⟨_, h⟩
        have a2 : (⟨i, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.negAll := Or.inr ⟨_, h⟩
        exact ⟨fun _ h' => Set.disjoint_left.1 hB.disjoint_punct h' a2, fun _ => a1⟩
    · rintro _ ⟨⟨⟨i, x⟩, rfl⟩, hx⟩ hu
      change (⟨i, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.posAll at hu
      change (B.floor ⟨i, x.1⟩ : ℤ) < B.floor ⟨i, (partner x).1⟩
      rcases hnode i x hx with h | h
      · rw [h.2]; push_cast; exact lt_add_one _
      · exact (Set.disjoint_left.1 hB.disjoint_punct hu (Or.inr ⟨_, h⟩)).elim
    · exact Set.disjoint_left.1 hB.disjoint_punct h i.2.1
    · exact (congrArg (Nat.cast (R := ℤ)) (i.2.floor_eq hB)).ge
    · rw [Set.disjoint_left]
      intro w hw hw'
      have h6 : connectedComponent i.1.1.pt = connectedComponent j.1.1.pt := (connectedComponent_eq hw).trans (connectedComponent_eq hw').symm
      obtain ⟨-, -, z', -, -, -, -, -, -, h7⟩ := BuildingData.IsTrivialCyl.exists_punct hB i.2.2.2.2
      have h8 : j.1.1.pt = i.1.1.pt := (h7 _ j.2.1 (h6 ▸ mem_connectedComponent)).trans (h7 _ i.2.1 mem_connectedComponent).symm
      have h9 : B.IsCylPair i.1.1.pt j.1.2.pt := h8 ▸ j.2
      exact hij (Subtype.ext (Prod.ext (RawEnd.pt_injective hB h8.symm) (RawEnd.pt_injective hB (i.2.unique_right hB h9))))
    · rw [Set.disjoint_left]
      rintro w ⟨hw, -⟩ hw'
      obtain ⟨z, hz, rfl⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 hw
      have hP : IsPreconnected ((𝔅.chart x.pt).symm '' closedBall 0 1) := ((convex_closedBall (0 : ℂ) 1).isPreconnected).image _ ((𝔅.chart x.pt).continuousOn_symm.mono (𝔅.isHolChart x.pt_mem).2)
      have h6 := hP.subset_isClopen (⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ : IsClopen (connectedComponent i.1.1.pt)) ⟨_, ⟨z, mem_closedBall_zero_iff.2 hz.le, rfl⟩, hw'⟩
      have h7 : x.pt ∈ connectedComponent i.1.1.pt := h6 ⟨0, mem_closedBall_self zero_le_one, by
        have := (𝔅.chart x.pt).left_inv (𝔅.isHolChart x.pt_mem).1.1; rwa [(𝔅.isHolChart x.pt_mem).1.2.1] at this⟩
      obtain ⟨z₁, hz₁, z₂, hz₂, m1, m2, -, -, m3, m4⟩ := BuildingData.IsTrivialCyl.exists_punct hB i.2.2.2.2
      rcases IsTrivialCyl_punct i.2.2.2.2 (x.pt_mem.elim (fun h => BuildingData.punct_subset_special h) Or.inr) h7 with h8 | h8
      · exact h5 (RawEnd.pt_injective hB ((m3 _ h8 h7).trans (m3 _ i.2.2.1 i.2.2.2.1).symm))
      · exact h4 (RawEnd.pt_injective hB ((m4 _ h8 h7).trans (m4 _ i.2.1 mem_connectedComponent).symm))

end Main

end SFT
