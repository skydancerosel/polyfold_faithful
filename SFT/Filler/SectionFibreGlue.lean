import SFT.Filler.SectionMap
import SFT.Building.BundleFibreChange

/-!
# The glued maps as a family on the discs of the building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6.

* `MapFamily.exists_glued_disks`: the glued family of `MapFamily.exists_glued`, on the same discs.
* **`ChartData.exists_family`**: over a chart of the space of buildings, the components in `ℝᴺ` of the glued maps as a family of maps with the discs of the building; at the centre it is `Φ(u₀)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

section Glued

variable {X : NodedSurface} {W : EndSystem X} {I : Type} {Z : ScBanach} {U : Set (Z 0)}
  {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The glued family on the same discs.** -/
theorem EndSystem.MapFamily.exists_glued_disks [Fintype I] (𝓕 : W.MapFamily Z U V P) (N : W.Necks I) (hφ : ∀ q, 𝓕.φ (N.pt q) = N.φ q) {β : ℝ → ℝ} (hβ : IsCutoff β)
    (hU : IsScDomain Z U) {a : Z 0 → I → ℂ} (ha : IsScSmooth (E := Z) (F := ScBanach.const (I → ℂ)) U a) (haD : MapsTo a U (polydisc I)) (hr : ∀ i, N.NeckRead U 𝓕.w 𝓕.par a i) :
    ∃ 𝓖 : W.MapFamily Z U V P, 𝓖.φ = 𝓕.φ ∧ (∀ p ∈ U, ∀ y ∉ N.active (a p), 𝓖.w p y = 𝓕.w p y) ∧
      ∀ p ∈ U, ∀ i, a p i ≠ 0 → ∀ b, ∀ s t : ℝ, 0 ≤ s → s ≤ glLength (a p i) / 2 + 3 → 𝓖.w p (X.polar (N.φ (i, b)) (s, t)) =
        β (s - glLength (a p i) / 2) • 𝓕.w p (X.polar (N.φ (i, b)) (s, t)) +
          β (-(s - glLength (a p i) / 2)) • 𝓕.w p (X.polar (N.φ (i, !b)) (glLength (a p i) - s, glTwist (a p i) - t)) := by
  classical
  have hai : ∀ i, IsScSmooth (E := Z) (F := ScBanach.const ℂ) U fun p => a p i := fun i =>
    isScSmooth_contDiffOn_comp hU ha isOpen_univ (contDiff_apply ℝ ℂ i).contDiffOn fun _ _ => mem_univ _
  choose C hC c1 c2 c3 c4 c5 using fun i => (hr i).exists_change N hβ hU (hai i) fun p hp => haD hp i
  have one : ∀ p ∈ U, ∀ i b y, y ∈ N.disc (i, b) → ∑ j, W.ev V (Nat.le_succ 2) 0 y (C j p) = W.ev V (Nat.le_succ 2) 0 y (C i p) := fun p hp i b y hy =>
    Finset.sum_eq_single i (fun j _ hj => c1 j p hp y (fun h => Set.disjoint_left.1 (N.disj (i, b) (j, true) fun h => hj (congrArg Prod.fst h).symm) hy h)
      fun h => Set.disjoint_left.1 (N.disj (i, b) (j, false) fun h => hj (congrArg Prod.fst h).symm) hy h) fun h => absurd (Finset.mem_univ i) h
  refine ⟨{ 𝓕 with
    w := fun p y => 𝓕.w p y + ∑ i, W.ev V (Nat.le_succ 2) 0 y (C i p)
    core := fun p => 𝓕.core p + ∑ i, C i p
    core_smooth := 𝓕.core_smooth.add hU (IsScSmooth.finsetSum hU _ fun i _ => hC i)
    core_eq := fun p hp y hy h => by rw [map_add, map_sum, 𝓕.core_eq p hp y hy h]
    ends := fun x hx => ?_ }, rfl, fun p hp y hy => ?_, fun p hp i h0 b s t hs hs' => ?_⟩
  · by_cases h : ∃ q, N.pt q = x
    · obtain ⟨⟨i, b⟩, rfl⟩ := h
      have h1 := c5 i b
      rw [← hφ] at h1
      refine h1.congr fun p hp z hz => ?_
      rw [one p hp i b _ (by rw [hφ]; exact polar_mem_disc _ hz)]
    · refine (𝓕.ends x hx).congr fun p hp z hz => ?_
      have h1 : ∀ q, X.polar (𝓕.φ x) z ∉ N.disc q := fun q hq => by
        have h2 := 𝓕.disj x hx (N.pt q) (N.mem q) fun h' => h ⟨q, h'.symm⟩
        rw [hφ] at h2
        exact Set.disjoint_left.1 h2 (polar_mem_disc _ hz) hq
      rw [Finset.sum_eq_zero fun i _ => c1 i p hp _ (h1 _) (h1 _), add_zero]
  · change 𝓕.w p y + _ = _
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    by_cases h0 : a p i = 0
    · rw [c2 i p hp h0, map_zero]
    · exact c1 i p hp y (fun h => hy (mem_iUnion₂.2 ⟨i, h0, Or.inl h⟩)) fun h => hy (mem_iUnion₂.2 ⟨i, h0, Or.inr h⟩)
  · change 𝓕.w p _ + _ = _
    rw [one p hp i b _ (polar_mem_disc _ hs)]
    exact c4 i p hp h0 b s t hs hs'

end Glued

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

open ChartData

/-- **The glued maps over a chart as a family of maps**, with the discs of the building; at the centre the map is `Φ(u₀)`. -/
theorem ChartData.exists_family (X : ChartData δ) :
    ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P) (𝓖 : (endSystem δ X.hB).MapFamily (GSp δ X.hB X.N) (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).U (RN X.N) P),
      𝓖.φ = X.𝓕.𝔅.chart ∧ (∀ p ∈ X.O, ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → 𝓖.w p.1 y = wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y) ∧
        ∀ y ∉ (endSystem δ X.hB).pts, 𝓖.w X.center.1 y = X.L.emb (X.B.u y) := by
  have hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j := fun c => SmallDiskStructure.agreesOn_j
  have hr : (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).U ⊆ hatDom X.hB := (isBundleBase_tgt (hB := X.hB) X.hβ X.R hk).sub
  have hD := (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).isScDomain
  have hrd : (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).U ⊆ glueDom X.hB := hr.trans inter_subset_left
  obtain ⟨P, i1, i2, i3, 𝓕, h1, h2, h3⟩ := exists_mapFamily X.𝓕.𝔅 X.L X.hB hD hrd
  have hsm : IsScSmooth (E := GSp δ X.hB X.N) (F := ScBanach.const ((NodedSurface.sigma X.Y).nodes → ℂ)) (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).U hatPar :=
    IsScSmooth.of_subset hD (hr.trans fun _ hx => hx.1.1) isScSmooth_hatPar
  have hpt : ∀ y ∉ (endSystem δ X.hB).pts, y ∉ X.B.punct := fun y hy h => hy ((mem_pts_iff X.hB).2 (Or.inl h))
  have hφ : ∀ q, 𝓕.φ ((X.𝓕.𝔅.necks X.hB).pt q) = (X.𝓕.𝔅.necks X.hB).φ q := fun q => by rw [h2, necks_φ]
  obtain ⟨𝓖, e0, e1, e2⟩ := 𝓕.exists_glued_disks (X.𝓕.𝔅.necks X.hB) hφ X.hβ hD hsm (fun x hx => hatPar_mem (hr hx)) h3
  have val : ∀ x ∈ (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).U, ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar x) → 𝓖.w x y = wAt X.𝓕.𝔅 X.L X.hB hk x X.β y := fun x hx y hy hyk => by
    by_cases hya : y ∈ (X.𝓕.𝔅.necks X.hB).active (hatPar x)
    · obtain ⟨i, h0, h⟩ := mem_iUnion₂.1 hya
      obtain ⟨b, hb⟩ : ∃ b, y ∈ (X.𝓕.𝔅.necks X.hB).disc (i, b) := h.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
      obtain ⟨p, hp, rfl⟩ := (X.𝓕.𝔅.necks X.hB).exists_polar hb fun h => hy (h ▸ (X.𝓕.𝔅.necks X.hB).mem _)
      have h5 := hyk i h0 b p hp rfl
      have h6 := five_lt_glLength h0 (hatPar_mem (hr hx) i)
      refine (e2 x hx i h0 b p.1 p.2 hp h5.le).trans ?_
      rw [h1, h1]
      exact (glueMap_snd_neck X.𝓕.𝔅 X.L X.hβ hk (hrd hx) i h0 b hp (by linarith)).symm
    · rw [e1 x hx y hya, h1]
      exact (glueMap_snd_core X.𝓕.𝔅 X.L X.hβ hk (hrd hx) hya (hpt y hy)).symm
  refine ⟨P, i1, i2, i3, 𝓖, e0.trans h2, fun p hp y hy hyk => ?_, fun y hy => ?_⟩
  · rw [val p.1 (tgtDom_of_mem hp) y hy hyk]
    have h5 := mem_dom_of_kept (mem_hatDom hp) hy hyk
    exact congrArg Prod.snd ((glueMap_proj X.𝓕.𝔅 X.L hk X.hβ p.1 h5).trans (glueMap_proj X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) X.hβ p.1 h5).symm)
  · have h0 : ∀ i, hatPar X.center.1 i = 0 := fun i => BuildingFamily.glPar_zero X.v₀ i.1
    have hya : y ∉ (X.𝓕.𝔅.necks X.hB).active (hatPar X.center.1) := fun h => by
      obtain ⟨i, h', -⟩ := mem_iUnion₂.1 h
      exact h' (h0 i)
    rw [e1 _ (tgtDom_of_mem X.center_mem) y hya, h1]
    have h6 := Filler.emC_center X.h₀ (hpt y hy)
    exact ((crdN X.N).injective h6).symm

end SFT
