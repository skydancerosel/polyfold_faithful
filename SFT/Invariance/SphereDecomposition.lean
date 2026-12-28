import SFT.Invariance.SpherePieces
import SFT.Invariance.SphereCompSet
import SFT.Perturbation.CollarExistsMove
import SFT.Perturbation.InductionInnerRatio

/-!
# Decompositions and the replacement of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 15.

* `Building.repl q α`: the building with the constant map `q` on the marked sphere; a building without a marked sphere does not change. The surface is the same.
* `Decomposition.IsExact.mem_sphere_iff`: the map `Θ` of an exact decomposition maps the marked sphere of a piece onto the marked sphere of `α`.
* `Decomposition.IsExact.sphereLevel_eq`: the levels of the two spheres differ by the shift of the piece.
* **`Decomposition.exists_replace`**: an exact decomposition of `α` into the buildings `β_b` is an exact decomposition of `repl q α` into the buildings `repl q β_b`, with the same map `Θ`, the same discs and the same pairs of ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-! ## 1. The replacement for all buildings -/

namespace Building

/-- The marked sphere, and the empty set for a building which has no marked sphere. -/
def replSet (α : Building H 3 (δ.δ 0).δ) : Set α.dom.S := {y | α.IsMarked ∧ y ∈ α.sphereSet}

open Classical in
/-- The level of the marked sphere, and `0` for a building which has no marked sphere. -/
def replLevel (α : Building H 3 (δ.δ 0).δ) : ℝ := if h : α.IsMarked then α.sphereLevel h else 0

variable {α : Building H 3 (δ.δ 0).δ} {q : Q}

theorem replSet_of_marked (h : α.IsMarked) : α.replSet = α.sphereSet := ext fun _ => and_iff_right h
theorem replSet_of_not (h : ¬ α.IsMarked) : α.replSet = ∅ := eq_empty_of_forall_notMem fun _ hy => h hy.1
theorem replLevel_of_marked (h : α.IsMarked) : α.replLevel = α.sphereLevel h := dif_pos h

theorem isClopen_replSet : IsClopen α.replSet := by
  by_cases h : α.IsMarked
  · rw [replSet_of_marked h]; exact h.isClopen_sphereSet
  · rw [replSet_of_not h]; exact isClopen_empty

theorem notMem_punct_of_replSet {y : α.dom.S} (hy : y ∈ α.replSet) : y ∉ α.data.punct := hy.1.notMem_punct hy.2

/-- **The building with the constant map `q` on the marked sphere**; a building without a marked sphere does not change. -/
def repl (q : Q) (α : Building H 3 (δ.δ 0).δ) : Building H 3 (δ.δ 0).δ where
  dom := α.dom
  data := α.data.constOn α.replSet α.replLevel q
  isBuilding := BuildingData.isBuilding_constOn α.isBuilding le_rfl (fun o => ((δ.δ 0).pos o).le) isClopen_replSet (fun _ => notMem_punct_of_replSet) (fun _ hy => hy.1.notMem_nodalPts hy.2) fun _ hy => hy.1.not_unstable hy.2

theorem repl_of_marked (h : α.IsMarked) : repl q α = α.setSphere h q := by
  refine ext_data rfl ?_
  change α.data.constOn α.replSet α.replLevel q = α.data.constOn α.sphereSet (α.sphereLevel h) q
  rw [replSet_of_marked h, replLevel_of_marked h]

theorem repl_of_not (h : ¬ α.IsMarked) : repl q α = α := ext_data rfl (BuildingData.constOn_of_empty (replSet_of_not h))

theorem repl_isTrivialCyl (x : α.dom.S) : (repl q α).data.IsTrivialCyl x ↔ α.data.IsTrivialCyl x := BuildingData.constOn_isTrivialCyl isClopen_replSet (fun _ => notMem_punct_of_replSet) x

/-- The data agree off the marked sphere. -/
theorem agreesAlong_repl : BuildingData.AgreesAlong (NodedSurface.Iso.refl α.dom) α.data (repl q α).data α.replSet where
  neg _ := Iff.rfl
  mark _ := Iff.rfl
  pos _ := Iff.rfl
  floor _ := rfl
  orbit _ := rfl
  angle z z' := by
    have e3 : ∀ z : α.dom.S, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NodedSurface.Iso.refl α.dom).φ z = ContinuousLinearMap.id ℝ E2 := fun z => mfderiv_id
    change _ = Prod.map (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NodedSurface.Iso.refl α.dom).φ z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NodedSurface.Iso.refl α.dom).φ z') '' _
    rw [e3, e3]
    exact (image_id _).symm
  comm_u _ _ hx := BuildingData.constOn_u_notMem hx
  comm_a := ⟨fun _ => 0, fun _ _ hx => (BuildingData.constOn_a_notMem hx).trans (add_zero _).symm⟩

end Building

/-! ## 2. The marked sphere and the map `Θ` -/

variable {K : Type} [Finite K] {ρ : EndStraightening H} {L : ℝ} {d d' : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)}

namespace Decomposition

variable {D : Decomposition ρ L d β α}

/-- **The discs at the free punctures do not meet an open and closed set without punctures.** -/
theorem notMem_disc {b : K} {C : Set (β b).dom.S} (hC : IsClopen C) (hP : ∀ y ∈ C, y ∉ (β b).data.punct) {y : (β b).dom.S} (hy : y ∈ C) {e : Σ b, (β b).dom.S} (he : e ∈ freeEnds β) : (⟨b, y⟩ : Σ b, (β b).dom.S) ∉ (endDiscs D.φ).D e := by
  intro h
  obtain ⟨c, z⟩ := e
  obtain ⟨y', h1, h2, h3⟩ := exists_of_mem_endDiscs h
  obtain rfl : b = c := congrArg Sigma.fst h1
  obtain rfl := eq_of_heq (Sigma.mk.inj h1).2
  obtain ⟨hφ, -⟩ := D.isDisc _ he
  have h4 : ball (0 : ℂ) 1 ⊆ (D.φ ⟨b, z⟩).target := fun w hw => mem_target_of_isDiscs D.discs he (mem_ball_zero_iff.1 hw)
  have h5 : IsPreconnected ((D.φ ⟨b, z⟩).symm '' ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image _ ((D.φ ⟨b, z⟩).continuousOn_symm.mono h4)
  have h6 : y ∈ (D.φ ⟨b, z⟩).symm '' ball (0 : ℂ) 1 := ⟨_, mem_ball_zero_iff.2 h3, (D.φ ⟨b, z⟩).left_inv h2⟩
  have h7 : z ∈ (D.φ ⟨b, z⟩).symm '' ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos, by rw [← hφ.2.1]; exact (D.φ ⟨b, z⟩).left_inv hφ.1⟩
  exact hP z (h5.subset_isClopen hC ⟨y, h6, hy⟩ h7) (he.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))

theorem shallow_of_clopen {b : K} {C : Set (β b).dom.S} (hC : IsClopen C) (hP : ∀ y ∈ C, y ∉ (β b).data.punct) {y : (β b).dom.S} (hy : y ∈ C) (M : ℝ) : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow M :=
  fun _ he h => absurd h (notMem_disc hC hP hy he)

namespace IsExact

variable (hD : D.IsExact N) (hL : 0 < L)
include hD hL

/-- **`Θ` maps the marked sphere of a piece onto the marked sphere of `α`.** -/
theorem image_sphereSet (hα : α.IsMarked) {b : K} (hb : (β b).IsMarked) : (fun y => D.Θ ⟨b, y⟩) '' (β b).sphereSet = α.sphereSet := by
  have hs : ∀ y ∈ (β b).sphereSet, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun y hy => shallow_of_clopen hb.isClopen_sphereSet (fun _ => hb.notMem_punct) hy _
  obtain ⟨x, hx⟩ := hb.nonempty_mark
  have hx' := mark_subset_sphereSet hx
  have h1 : D.Θ ⟨b, x⟩ ∈ α.data.mark := (hD.mark _).2 ⟨b, x, hx, rfl⟩
  have hc : ContinuousOn (fun y => D.Θ ⟨b, y⟩) (β b).sphereSet := fun y hy => (hD.isLocalHolIso hL (hs y hy)).mdifferentiableAt.continuousAt.continuousWithinAt
  have hp : IsPreconnected (β b).sphereSet := by rw [hb.sphereSet_eq hx]; exact isPreconnected_connectedComponent
  have ho : IsOpen ((fun y => D.Θ ⟨b, y⟩) '' (β b).sphereSet) := isOpen_iff_mem_nhds.2 (forall_mem_image.2 fun y hy => by
    obtain ⟨g, g1, g2, -⟩ := (hD.isLocalHolIso hL (hs y hy)).exists_local_homeo
    rw [← g2 y, ← g.map_nhds_eq g1]
    exact Filter.mem_map.2 (mem_of_superset (hb.isClopen_sphereSet.isOpen.mem_nhds hy) fun z hz => ⟨z, hz, (g2 z).symm⟩))
  have hk : IsClosed ((fun y => D.Θ ⟨b, y⟩) '' (β b).sphereSet) := (hb.isClopen_sphereSet.isClosed.isCompact.image_of_continuousOn hc).isClosed
  rw [hα.sphereSet_eq h1]
  exact Subset.antisymm ((hp.image _ hc).subset_connectedComponent (mem_image_of_mem _ hx')) (IsClopen.connectedComponent_subset ⟨hk, ho⟩ (mem_image_of_mem _ hx'))

/-- **The marked sphere of a piece consists of the points which `Θ` maps to the marked sphere of `α`.** -/
theorem mem_replSet_iff (hα : α.IsMarked) (hβ : ∀ b, (β b).IsMarked ∨ (β b).data.mark = ∅) {b : K} {y : (β b).dom.S} (hy : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4)) : D.Θ ⟨b, y⟩ ∈ α.replSet ↔ y ∈ (β b).replSet := by
  rw [replSet_of_marked hα]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := hα.nonempty_mark
    obtain ⟨c, z, hz, -⟩ := (hD.mark x).1 hx
    have hc : (β c).IsMarked := (hβ c).resolve_right fun h1 => by rw [h1] at hz; exact hz
    rw [← hD.image_sphereSet hL hα hc] at h
    obtain ⟨w, hw, h1⟩ := h
    have h2 := hD.shallow_injOn hL (shallow_of_clopen hc.isClopen_sphereSet (fun _ => hc.notMem_punct) hw _) hy h1
    obtain rfl : c = b := congrArg Sigma.fst h2
    obtain rfl := eq_of_heq (Sigma.mk.inj h2).2
    exact ⟨hc, hw⟩
  · rw [← hD.image_sphereSet hL hα h.1]; exact ⟨y, h.2, rfl⟩

/-- **The levels of the two spheres** differ by the shift of the piece. -/
theorem replLevel_eq (hρ : IsStraightening ρ) (hα : α.IsMarked) {b : K} (hb : (β b).IsMarked) : (β b).replLevel = α.replLevel + D.c b := by
  classical
  have hs : ∀ y ∈ (β b).sphereSet, ∀ M, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := fun y hy M => shallow_of_clopen hb.isClopen_sphereSet (fun _ => hb.notMem_punct) hy M
  obtain ⟨_, x, g, hx, hg, hM, hr⟩ := hb.exists_centrePar
  have hgs : ∀ s, g s ∈ (β b).sphereSet := fun s => hr ▸ mem_range_self s
  have hm : D.Θ ⟨b, x⟩ ∈ α.data.mark := (hD.mark _).2 ⟨b, x, hx, rfl⟩
  have : Nonempty α.dom.S := ⟨D.Θ ⟨b, x⟩⟩
  have hl : ∀ s, IsLocalHolIso (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) (g s) := fun s => hD.isLocalHolIso hL (hs _ (hgs s) _)
  have hch : ∀ s v, p1soDg α.dom.conn (fun s => D.Θ ⟨b, g s⟩) s v = tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) (g s) (p1soDg (β b).dom.conn g s v) := fun s v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (mfderiv_comp s (hl s).mdifferentiableAt ((hg.smooth s).mdifferentiableAt (by simp)))
  have hti : ∀ s, Injective (tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) (g s)) := fun s => by
    have h1 := (hl s).tm_surjective
    exact LinearMap.injective_iff_surjective (f := (tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) (g s) : E2 →ₗ[ℝ] E2)) |>.2 h1
  have hpar : P1soPar α.dom.conn (D.Θ ⟨b, x⟩) fun s => D.Θ ⟨b, g s⟩ := by
    refine ⟨fun s => (hl s).good.smooth.comp s (hg.smooth s), fun s s' h => ?_, ?_, fun s v w h1 => ?_, fun s v => ?_⟩
    · have h2 := hD.shallow_injOn hL (hs _ (hgs s) _) (hs _ (hgs s') _) h
      exact hg.inj (eq_of_heq (Sigma.mk.inj h2).2)
    · change range ((fun y => D.Θ ⟨b, y⟩) ∘ g) = connectedComponent (D.Θ ⟨b, x⟩)
      rw [range_comp, hr, hD.image_sphereSet hL hα hb, hα.sphereSet_eq hm]
    · rw [hch, hch] at h1
      exact hg.dinj s (hti s h1)
    · rw [hch, hch, hg.holo]
      obtain ⟨T, t1, t2⟩ := (hl s).good.holo
      have t3 : tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) (g s) = T := t1.mfderiv
      rw [t3]; exact t2 _
  have hmk : (fun s => D.Θ ⟨b, g s⟩) '' rootPts = α.data.mark := by
    have h1 : (fun s => D.Θ ⟨b, g s⟩) '' rootPts = (fun y => D.Θ ⟨b, y⟩) '' (β b).data.mark := by rw [← hM, ← image_comp]; rfl
    refine eq_of_subset_of_ncard_le (h1 ▸ forall_mem_image.2 fun y hy => (hD.mark _).2 ⟨b, y, hy, rfl⟩) ?_ α.isBuilding.finite_mark
    rw [hα.marks]
    exact ((ncard_image_of_injective rootPts hpar.inj).trans ncard_rootPts).ge
  have c1 : (α.sphereCentres hα : Set α.dom.S) = {D.Θ ⟨b, g zeroS⟩, D.Θ ⟨b, g inftyS⟩} := (coe_sphereCentres hα).trans (centres_eq hpar hmk)
  have c2 : ((β b).sphereCentres hb : Set (β b).dom.S) = {g zeroS, g inftyS} := (coe_sphereCentres hb).trans (centres_eq hg hM)
  have c3 : α.sphereCentres hα = ((β b).sphereCentres hb).image fun y => D.Θ ⟨b, y⟩ := Finset.coe_injective (by rw [Finset.coe_image, c1, c2, image_pair])
  have hi : Set.InjOn (fun y => D.Θ ⟨b, y⟩) ((β b).sphereCentres hb) := fun y hy y' hy' h =>
    eq_of_heq (Sigma.mk.inj (hD.shallow_injOn hL (hs _ (mem_sphereSet_of_centre hb hy) _) (hs _ (mem_sphereSet_of_centre hb hy') _) h)).2
  have h2 : (((β b).sphereCentres hb).card : ℝ) ≠ 0 := by rw [card_sphereCentres hb]; norm_num
  have h3 : ∑ y ∈ (β b).sphereCentres hb, (β b).data.a y = ∑ y ∈ (β b).sphereCentres hb, (α.data.a (D.Θ ⟨b, y⟩) + D.c b) :=
    Finset.sum_congr rfl fun y hy => (D.map_shallow hL hρ (hs _ (mem_sphereSet_of_centre hb hy) _) (hb.notMem_punct (mem_sphereSet_of_centre hb hy))).2
  rw [replLevel_of_marked hb, replLevel_of_marked hα, sphereLevel, sphereLevel, c3, Finset.card_image_of_injOn hi, Finset.sum_image hi, h3, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

end IsExact

/-! ## 3. The decomposition of the building with a constant marked sphere -/

/-- The data of `repl q` at a point of small depth of a piece. -/
theorem IsExact.repl_map (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hα : α.IsMarked) (hβ : ∀ b, (β b).IsMarked ∨ (β b).data.mark = ∅) (q : Q) {b : K} {y : (β b).dom.S} (hy : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4))
    (h : (β b).data.u y = α.data.u (D.Θ ⟨b, y⟩) ∧ (β b).data.a y = α.data.a (D.Θ ⟨b, y⟩) + D.c b) :
    (repl q (β b)).data.u y = (repl q α).data.u (D.Θ ⟨b, y⟩) ∧ (repl q (β b)).data.a y = (repl q α).data.a (D.Θ ⟨b, y⟩) + D.c b := by
  have h1 := hD.mem_replSet_iff hL hα hβ hy
  by_cases h2 : y ∈ (β b).replSet
  · refine ⟨(BuildingData.constOn_u_mem h2).trans (BuildingData.constOn_u_mem (h1.2 h2)).symm, ?_⟩
    exact (BuildingData.constOn_a_mem h2).trans ((hD.replLevel_eq hL hρ hα h2.1).trans (congrArg (· + D.c b) (BuildingData.constOn_a_mem (h1.2 h2)).symm))
  · have h3 : D.Θ ⟨b, y⟩ ∉ α.replSet := fun h4 => h2 (h1.1 h4)
    refine ⟨(BuildingData.constOn_u_notMem h2).trans (h.1.trans (BuildingData.constOn_u_notMem h3).symm), ?_⟩
    exact (BuildingData.constOn_a_notMem h2).trans (h.2.trans (congrArg (· + D.c b) (BuildingData.constOn_a_notMem h3).symm))

/-- The maps of `repl q` on the discs at the free punctures. -/
theorem IsExact.repl_map_end (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hα : α.IsMarked) (hβ : ∀ b, (β b).IsMarked ∨ (β b).data.mark = ∅) (q : Q) (e : Σ b, (β b).dom.S) (he : e ∈ freeEnds β) (s t : ℝ) (hs : 0 < s) :
    ((repl q (β e.1)).data.a ((β e.1).dom.polar (D.φ e) (s, t)), (repl q (β e.1)).data.u ((β e.1).dom.polar (D.φ e) (s, t))) =
      ρ ((β e.1).data.orbit e.2) (endSign (β e.1).data e.2) L (fun z => ((repl q α).data.a (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩) + D.c e.1, (repl q α).data.u (D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩))) (s, t) := by
  have h1 : ∀ z : ℝ × ℝ, 0 < z.1 → (β e.1).dom.polar (D.φ e) z ∉ (β e.1).replSet := fun z hz h2 => by
    have h3 : ‖expPolar z‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    exact notMem_disc (D := D) isClopen_replSet (fun _ => notMem_punct_of_replSet) h2 he (symm_mem_endDiscs D.discs he h3).1
  refine (Prod.ext (BuildingData.constOn_a_notMem (q := q) (h1 (s, t) hs)) (BuildingData.constOn_u_notMem (a₀ := (β e.1).replLevel) (h1 (s, t) hs))).trans ((D.map_end e he s t hs).trans (hρ.congr _ _ _ _ _ hL (fun z h0 hz => ?_) (s, t) hs))
  have h6 : D.Θ ⟨e.1, (β e.1).dom.polar (D.φ e) z⟩ ∉ α.replSet := fun h7 => h1 z h0 ((hD.mem_replSet_iff hL hα hβ (polar_shallow he h0 (by linarith))).1 h7)
  exact Prod.ext (congrArg (· + D.c e.1) (BuildingData.constOn_a_notMem (q := q) h6).symm) (BuildingData.constOn_u_notMem (a₀ := α.replLevel) h6).symm

/-- **An exact decomposition of `α` gives an exact decomposition of the building with the constant map `q` on the marked sphere**, with the same map `Θ`, the same discs and the same pairs of ends. -/
theorem exists_replace (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hα : α.IsMarked) (hβ : ∀ b, (β b).IsMarked ∨ (β b).data.mark = ∅) (q : Q)
    (hd : ∀ b, ∀ ζ ∈ (β b).data.neg ∪ (β b).data.pos, d' b (repl q (β b)) ζ = d b (β b) ζ) :
    ∃ D' : Decomposition ρ L d' (fun b => repl q (β b)) (repl q α), D'.IsExact N ∧ D'.Θ = D.Θ ∧ D'.φ = D.φ ∧ D'.𝔓 = D.𝔓 := by
  have hcyl : ∀ {x y : α.dom.S}, CylJoined α.data x y → CylJoined (repl q α).data x y := fun h => h.along (agreesAlong_repl (q := q)) (fun t => repl_isTrivialCyl t)
  let D' : Decomposition ρ L d' (fun b => repl q (β b)) (repl q α) :=
    { r := D.r
      r_pos := D.r_pos
      r_lt := D.r_lt
      φ := D.φ
      𝔓 := D.𝔓
      Θ := D.Θ
      R := D.R
      ends := D.ends
      discs := D.discs
      isDisc := fun e he => let ⟨h, h1⟩ := D.isDisc e he; ⟨h, (hd e.1 e.2 he).trans h1⟩
      gluing := D.gluing
      rest := fun x hx => (repl_isTrivialCyl (α := α) (q := q) x).2 (D.rest x hx)
      hol := D.hol
      free := D.free
      c := D.c
      map := fun b y hy h => hD.repl_map hL hρ hα hβ q (fun e he hp => absurd hp (h e he)) (D.map b y hy h)
      map_end := hD.repl_map_end hL hρ hα hβ q }
  refine ⟨D', ?_, rfl, rfl, rfl⟩
  exact
    { coord := hD.coord
      long := hD.long
      clean := hD.clean
      joined := fun e he h0 => hcyl (hD.joined e he h0)
      free := fun b ζ hζ h' => let ⟨x, hx, h1⟩ := hD.free b ζ hζ h'; ⟨x, hx, hcyl h1⟩
      exists_free := fun x hx => (hD.exists_free x hx).imp (fun ⟨b, ζ, h1, h2, h3⟩ => ⟨b, ζ, h1, h2, hcyl h3⟩) fun ⟨y, h1, h2, h3⟩ => ⟨y, h1, h2, hcyl h3⟩
      mark := hD.mark
      node := hD.node
      exists_node := hD.exists_node }

end Decomposition

end SFT
