import SFT.Invariance.SphereBuilding
import SFT.Invariance.SphereChart

/-!
# The chart with another value on the marked sphere

Let `X` be data for a chart at a building with a marked sphere `C`, whose anchors on the floor `i` of the sphere are the two centres of the sphere, and which has no additional points on `C`. For a point `q` which is not a value of the map at an additional point with a constraint of the first kind, `X.setSphere q` are data for a chart at the building with the constant map `(h, q)` on `C`, with the same surfaces, discs, families and anchors. The map which replaces the values on `C` by `(ℓ_i(ũ), q)` maps the parameters of one chart to the parameters of the other.

* **`IsSphereChart`**: the properties of `X`.
* **`IsSphereChart.chart`**: the data for the chart with the value `q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q]

omit [T2Space Q] in
/-- The retraction onto the solutions of the constraints does not depend on the maps of the data. -/
theorem Constraints.kap_withMaps {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} (a' : (NodedSurface.sigma Y).S → ℝ) (u' : (NodedSurface.sigma Y).S → Q) {hB : B.IsBuilding 3 (δ.δ 0).δ}
    {hB' : (B.withMaps a' u').IsBuilding 3 (δ.δ 0).δ} {𝔅 : BuildingDisks B} {A : Anchors B} {L : BaseLoops B N} {ℛ : RN N → RN N} {K : Constraints (E := E) 𝔅 A L.emb ℛ} {v : (ZSp δ hB N) 0} (hv : v ∈ K.dom L hB) :
    (K.withMaps a' u').kap (L.withMaps a' u') hB' v = K.kap L hB v := by
  have hv' : v ∈ (K.withMaps a' u').dom (L.withMaps a' u') hB' := hv
  refine Constraints.ext_mapOf (hB := hB) (𝔅 := 𝔅) (L := L) rfl fun x _ => ?_
  by_cases hx : ∃ z ∈ K.pts, x ∈ tsupport (K.χ z)
  · obtain ⟨z, hz, hx⟩ := hx
    exact (Constraints.mapOf_kap hv' hz hx).trans (Constraints.mapOf_kap hv hz hx).symm
  · push Not at hx
    exact (Constraints.mapOf_kap_off hv' hx).trans (Constraints.mapOf_kap_off hv hx).symm

namespace ChartData

variable (X : ChartData δ)

/-- The marked sphere of the building at the centre. -/
abbrev sph : Set (NodedSurface.sigma X.Y).S := (bld X.hB).sphereSet

/-- **The chart is adapted to the marked sphere**: the anchors on the floor `i` are the centres of the sphere, and no additional point lies on the sphere. -/
structure IsSphereChart (i : Fin (X.B.top + 1)) : Prop where
  marked : (bld X.hB).IsMarked
  anchors : (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) = (bld X.hB).sphereCentres marked
  disj : ∀ z ∈ X.P, z ∉ X.sph
  split : ∀ c, IsSplit (X.𝓕.S.G c).𝔡

variable {X} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i)

namespace IsSphereChart

include hX

theorem anchors_eq : X.A.Υ i = (bld X.hB).sphereCentres hX.marked := Finset.coe_injective hX.anchors

theorem levelPart : IsLevelPart X.hB X.A X.sph i := by
  have h1 : ∀ x ∈ X.A.Υ i, x ∈ X.sph := fun x hx => mem_sphereSet_of_centre hX.marked (hX.anchors_eq ▸ hx)
  obtain ⟨y, hy⟩ := X.A.nonempty i
  exact ⟨⟨hX.marked.isClopen_sphereSet, fun _ => hX.marked.notMem_punct, fun _ => hX.marked.notMem_nodalPts⟩, fun x hx => Fin.ext ((hX.marked.floor_const hx (h1 y hy)).trans (X.A.floor i y hy)), h1⟩

theorem exists_piece : ∃ c, X.sph = {x | x.1 = c} := by
  obtain ⟨x, hx⟩ := hX.marked.nonempty_mark
  refine ⟨x.1, ?_⟩
  have h1 := hX.marked.connSet_eq hx
  ext y
  have h2 : y ∈ X.sph ↔ y ∈ (bld X.hB).connSet ((bld X.hB).dom.pieceOf x) := by rw [h1, sph, hX.marked.sphereSet_eq hx]
  exact h2.trans (NodedSurface.pieceOf_sigma y x)

theorem preconnected : IsPreconnected X.sph := by
  obtain ⟨x, hx⟩ := hX.marked.nonempty_mark
  rw [sph, hX.marked.sphereSet_eq hx]; exact isPreconnected_connectedComponent

theorem three_marks : 3 ≤ (X.B.mark ∩ X.sph).ncard := by
  refine le_trans ?_ (ncard_le_ncard (inter_subset_inter_left X.sph BuildingData.sphereMark_subset) (X.hB.finite_mark.inter_of_left _))
  rw [inter_eq_left.2 (mark_subset_sphereSet (α := bld X.hB))]; exact hX.marked.marks.ge

theorem pts_notMem : ∀ z ∈ X.K.pts, z ∉ X.sph := fun z hz => hX.disj z (X.pts_eq ▸ hz)

/-- The level of the sphere at the centre. -/
def lev : ℝ := (bld X.hB).sphereLevel hX.marked

/-- The function `a` of the building with the value `q`. -/
def aS (q : Q) : (NodedSurface.sigma X.Y).S → ℝ := (X.B.constOn X.sph hX.lev q).a
/-- The map `u` of the building with the value `q`. -/
def uS (q : Q) : (NodedSurface.sigma X.Y).S → Q := (X.B.constOn X.sph hX.lev q).u

theorem hBS (q : Q) : (X.B.withMaps (hX.aS q) (hX.uS q)).IsBuilding 3 (δ.δ 0).δ := ((bld X.hB).setSphere hX.marked q).isBuilding

variable {q : Q}

theorem aS_mem {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.sph) : hX.aS q y = hX.lev := BuildingData.constOn_a_mem hy
theorem uS_mem {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.sph) : hX.uS q y = q := BuildingData.constOn_u_mem hy
theorem aS_notMem {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.sph) : hX.aS q y = X.B.a y := BuildingData.constOn_a_notMem hy
theorem uS_notMem {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.sph) : hX.uS q y = X.B.u y := BuildingData.constOn_u_notMem hy

theorem anchorMean_eq : anchorMean X.A i i.2 = hX.lev := by
  rw [anchorMean, lev, Building.sphereLevel]
  exact congrArg (fun s : Finset (NodedSurface.sigma X.Y).S => ((s.card : ℝ)⁻¹ * ∑ x ∈ s, X.B.a x)) hX.anchors_eq

theorem lam_eq : anchorLevel X.𝓕.𝔅 X.L X.hB X.A X.v₀ i = hX.lev := (anchorLevel_center X.h₀ X.A i).trans hX.anchorMean_eq

theorem anchorMean_aS (j : Fin (X.B.top + 1)) : anchorMean (X.A.withMaps (hX.aS q) (hX.uS q)) j j.2 = anchorMean X.A j j.2 := by
  by_cases hj : j = i
  · subst hj
    have h1 : anchorMean (X.A.withMaps (hX.aS q) (hX.uS q)) j j.2 = ((X.A.Υ j).card : ℝ)⁻¹ * ∑ x ∈ X.A.Υ j, hX.aS q x := rfl
    have h2 : ((X.A.Υ j).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 (X.A.nonempty j)).ne'
    rw [h1, Finset.sum_congr rfl fun x hx => hX.aS_mem (hX.levelPart.anchor x hx), Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ h2, hX.anchorMean_eq]
  · exact congrArg (((X.A.Υ j).card : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x hx => hX.aS_notMem (hX.levelPart.notMem hj x hx))

variable (q)

/-- **The map which replaces the values on the sphere** by `(ℓ_i(ũ), q)`, on the parameters `(r, a, ũ)`, `v`. -/
def rep (p : X.Sp 0) : X.Sp 0 := ((p.1.1, p.1.2.1, replL hX.levelPart X.𝓕.𝔅 X.L q p.1.2.2), p.2)

/-- The map at the centre. -/
def vS : (ZSp δ X.hB X.N) 0 := replL hX.levelPart X.𝓕.𝔅 X.L q X.v₀

/-- The constraints. -/
def KS : Constraints (E := E) X.𝓕.𝔅 X.A X.L.emb X.R.toFun := X.K.cut hX.marked.isClopen_sphereSet hX.pts_notMem

/-- The constraints for the building with the value `q`. -/
def KW : Constraints (E := E) (X.𝓕.withMaps (hX.aS q) (hX.uS q)).𝔅 (X.A.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)).emb (X.R.withMaps (hX.aS q) (hX.uS q)).toFun := hX.KS.withMaps (hX.aS q) (hX.uS q)

theorem isCenter : IsCenter (hB := hX.hBS q) (X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)) (hX.vS q) := by
  refine ⟨fun x hx => ?_, fun z z' => ?_⟩
  · refine (congrFun (mapOf_withMaps (hX.aS q) (hX.uS q) X.hB (hX.hBS q) X.𝓕.𝔅 X.L (hX.vS q)) x).trans ?_
    by_cases hxC : x ∈ X.sph
    · refine (mapOf_replL_mem hX.levelPart X.𝓕.𝔅 X.L q _ hxC).trans ?_
      rw [hX.lam_eq]
      exact Prod.ext (hX.aS_mem (q := q) hxC).symm (congrArg X.L.emb (hX.uS_mem (q := q) hxC).symm)
    · refine (mapOf_replL_notMem hX.levelPart X.𝓕.𝔅 X.L q _ hxC).trans ((X.h₀.1 x hx).trans ?_)
      exact Prod.ext (hX.aS_notMem (q := q) hxC).symm (congrArg X.L.emb (hX.uS_notMem (q := q) hxC).symm)
  · exact X.h₀.2 z z'

/-- **The automorphisms** of the building with the value `q` agree off the sphere with automorphisms of the building of `X`. -/
theorem exists_aut (f : Building.Iso (bld (hX.hBS q)) (bld (hX.hBS q))) : (∀ x, f.φ.φ x ∈ X.sph ↔ x ∈ X.sph) ∧ ∃ g : X.Aut, ∀ x ∉ X.sph, g.φ.φ x = f.φ.φ x := by
  obtain ⟨g, -, h⟩ := setSphere_autPatch (α := bld X.hB) (q := q) hX.marked f
  have hs : (bld (hX.hBS q)).sphereSet = X.sph := sphereSet_setSphere (α := bld X.hB) (q := q) hX.marked
  have h2 : ∀ x, f.φ.φ x ∈ (bld (hX.hBS q)).sphereSet ↔ x ∈ (bld (hX.hBS q)).sphereSet := fun x => mem_sphereSet_iso (α := bld (hX.hBS q)) (β := bld (hX.hBS q)) f
  rw [hs] at h2
  exact ⟨h2, g, h⟩

theorem hPS (f : Building.Iso (bld (hX.hBS q)) (bld (hX.hBS q))) : f.φ.φ '' X.P = X.P := by
  obtain ⟨-, g, h⟩ := hX.exists_aut q f
  exact (image_congr fun x hx => (h x (hX.disj x hx)).symm).trans (X.hP g)

theorem hKS (f : Building.Iso (bld (hX.hBS q)) (bld (hX.hBS q))) : (hX.KW q).IsInv f.φ := by
  obtain ⟨h1, g, h⟩ := hX.exists_aut q f
  have hg := X.hK g
  refine ⟨fun z => ?_, fun z hz => ?_, fun z hz x => ?_, fun j => ?_⟩
  · by_cases hz : z ∈ X.sph
    · exact iff_of_false (fun h2 => hX.pts_notMem z h2 hz) fun h2 => hX.pts_notMem _ h2 ((h1 z).2 hz)
    · have h2 := hg.pts z
      rw [h z hz] at h2; exact h2
  · have h2 := hg.type z hz
    rw [h z (hX.pts_notMem z hz)] at h2; exact h2
  · by_cases hx : x ∈ X.sph
    · exact (Constraints.cut_χ_mem (hCo := hX.marked.isClopen_sphereSet) (hK := hX.pts_notMem) ((h1 x).2 hx)).trans (Constraints.cut_χ_mem (hCo := hX.marked.isClopen_sphereSet) (hK := hX.pts_notMem) hx).symm
    · have h2 := hg.χ z hz x
      rw [h z (hX.pts_notMem z hz), h x hx] at h2
      exact (Constraints.cut_χ (hCo := hX.marked.isClopen_sphereSet) (hK := hX.pts_notMem) fun h3 => hx ((h1 x).1 h3)).trans (h2.trans (Constraints.cut_χ (hCo := hX.marked.isClopen_sphereSet) (hK := hX.pts_notMem) hx).symm)
  · by_cases hj : j = i
    · have h2 := sphereCentres_iso (hX.marked.setSphere q) (hX.marked.setSphere q) f
      have h3 := sphereCentres_setSphere hX.marked (hX.marked.setSphere q)
      have h4 : (((bld X.hB).setSphere hX.marked q).sphereCentres (hX.marked.setSphere q) : Set ((bld X.hB).setSphere hX.marked q).dom.S) = (X.A.Υ i : Set (NodedSurface.sigma X.Y).S) := by rw [h3]; exact hX.anchors.symm
      rw [hj]
      exact (congrArg (f.φ.φ '' ·) h4.symm).trans (h2.trans h4)
    · exact (image_congr fun x hx => (h x (hX.levelPart.notMem hj x hx)).symm).trans (hg.Υ j)

theorem conS (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q) : ∀ z ∈ X.K.pts, z ∉ X.B.special ∧ (∀ j, z ∉ X.A.Υ j) ∧ ConstraintAt (X.A.withMaps (hX.aS q) (hX.uS q)) (hX.hBS q) (X.K.type z) z ∧
    ((X.K.type z).lev = none → hX.uS q z ∉ X.B.circles ∧ hX.uS q z ∉ hX.uS q '' X.B.special) := fun z hz => by
  obtain ⟨h1, h2, h3, h4⟩ := X.con z hz
  have hzC := hX.pts_notMem z hz
  have hn : X.sphᶜ ∈ 𝓝 z := hX.marked.isClopen_sphereSet.compl.isOpen.mem_nhds hzC
  have ht : (X.B.withMaps (hX.aS q) (hX.uS q)).IsTrivialCyl z ↔ X.B.IsTrivialCyl z := setSphere_isTrivialCyl (α := bld X.hB) hX.marked z
  refine ⟨h1, h2, ⟨h3.center.trans (hX.uS_notMem hzC).symm, fun h => ⟨fun h5 => (h3.first h).1 (ht.1 h5), ?_⟩, fun r hr => ⟨ht.2 (h3.second r hr).1, ?_, ?_⟩⟩, fun h => ?_⟩
  · have h5 : (fun x => (X.K.type z).H.h (hX.uS q x)) =ᶠ[𝓝 z] fun x => (X.K.type z).H.h (X.B.u x) := by filter_upwards [hn] with x hx; rw [hX.uS_notMem hx]
    have h6 := h5.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, RN (X.K.type z).d))
    have h7 := (h3.first h).2
    rw [← h6] at h7; exact h7
  · have h5 := (h3.second r hr).2.1
    rw [← hX.aS_notMem (q := q) hzC, ← hX.anchorMean_aS (q := q) (flo X.hB z)] at h5
    exact h5
  · have h5 : (fun x => (hX.aS q x, (X.K.type z).H.h (hX.uS q x))) =ᶠ[𝓝 z] fun x => (X.B.a x, (X.K.type z).H.h (X.B.u x)) := by filter_upwards [hn] with x hx; rw [hX.uS_notMem hx, hX.aS_notMem hx]
    have h6 := h5.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ × RN (X.K.type z).d))
    have h7 := (h3.second r hr).2.2
    rw [← h6] at h7; exact h7
  · rw [hX.uS_notMem hzC]
    refine ⟨(h4 h).1, ?_⟩
    rintro ⟨y, hy, hyz⟩
    by_cases hyC : y ∈ X.sph
    · rw [hX.uS_mem hyC] at hyz; exact hq z (X.pts_eq ▸ hz) h hyz.symm
    · rw [hX.uS_notMem hyC] at hyz; exact (h4 h).2 ⟨y, hy, hyz⟩

/-! ## The data are a building near the centre -/

/-- The centre of the chart with the value `q`. -/
def centerS : X.Sp 0 := X.𝓕.pZero X.N X.hB (hX.vS q)

theorem swapV_vS : swapV hX.levelPart.free X.hB X.v₀ (hX.vS q) = X.v₀ := by
  refine Constraints.ext_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) rfl fun y _ => ?_
  by_cases hy : y ∈ X.sph
  · exact mapOf_swapV_mem hX.levelPart.free X.hB _ _ hy
  · exact (mapOf_swapV_notMem hX.levelPart.free X.hB _ _ hy).trans (mapOf_replL_notMem hX.levelPart X.𝓕.𝔅 X.L q _ hy)

theorem vS_mem_tgtSet : hX.vS q ∈ SFT.tgtSet X.𝓕.𝔅 X.L X.hB (range X.L.emb) := fun y hy => by
  by_cases hyC : y ∈ X.sph
  · exact ⟨q, (congrArg Prod.snd (mapOf_replL_mem hX.levelPart X.𝓕.𝔅 X.L q X.v₀ hyC)).symm⟩
  · refine ⟨X.B.u y, ?_⟩
    exact ((congrArg Prod.snd (mapOf_replL_notMem hX.levelPart X.𝓕.𝔅 X.L q X.v₀ hyC)).trans (congrArg Prod.snd (X.h₀.1 y hy))).symm

theorem mapOf_v₀_mem : ∀ y ∈ X.sph, (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 ∈ range X.L.emb := fun y hy => ⟨X.B.u y, (congrArg Prod.snd (X.h₀.1 y (hX.marked.notMem_punct hy))).symm⟩

/-- Near the centre the values on the sphere are near `q`. -/
theorem eventually_values {V : Set Q} (hV : IsOpen V) (hq : q ∈ V) : ∀ᶠ v in 𝓝 (hX.vS q), ∀ y ∈ X.sph, ∀ q', (mapOf δ X.𝓕.𝔅 X.L X.hB v y).2 = X.L.emb q' → q' ∈ V := by
  obtain ⟨O, hO, rfl⟩ := X.L.embedding.isInducing.isOpen_iff.1 hV
  have hc : IsCompact X.sph := hX.marked.isClopen_sphereSet.isClosed.isCompact
  have h1 := hc.eventually_forall_of_forall_eventually (x₀ := hX.vS q) (P := fun v y => (mapOf δ X.𝓕.𝔅 X.L X.hB v y).2 ∈ O) fun y hy => by
    have h2 := continuousAt_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) X.hB (hX.marked.notMem_punct hy) (hX.vS q)
    refine h2.snd.eventually (hO.mem_nhds ?_)
    have h3 : (mapOf δ X.𝓕.𝔅 X.L X.hB (hX.vS q) y).2 = X.L.emb q := congrArg Prod.snd (mapOf_replL_mem hX.levelPart X.𝓕.𝔅 X.L q X.v₀ hy)
    change (mapOf δ X.𝓕.𝔅 X.L X.hB (hX.vS q) y).2 ∈ O
    rw [h3]; exact hq
  filter_upwards [h1] with v hv y hy q' hq'
  have h3 := hv y hy
  rw [hq'] at h3; exact h3

/-- **Near the centre the glued data are a building.** -/
theorem eventually_isBuilding [CompactSpace Q] : ∀ᶠ p in 𝓝 (hX.centerS q), (∀ m, 0 ≤ p.1.1 m) → tgt X.hβ X.𝓕.𝔅 X.R X.hB p.1 = p.1 →
    (glueBuilding (hB := hX.hBS q) X.β (X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)) (X.𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ := by
  obtain ⟨V, hV, hqV, hint⟩ := exists_integral_eq_zero_near H q
  obtain ⟨c, hc⟩ := hX.exists_piece
  have hfst : Continuous fun p : X.Sp 0 => p.1 := continuous_fst
  have h1 : Continuous fun p : X.Sp 0 => p.1.2.2 := continuous_snd.comp (continuous_snd.comp hfst)
  have e1 := (hfst.tendsto (hX.centerS q)).eventually (eventually_tgtDom (hβ := X.hβ) (R := X.R) (hX.vS_mem_tgtSet q) univ_mem)
  have e2 := (h1.tendsto (hX.centerS q)).eventually (hX.eventually_values q hV hqV)
  have hsw : Continuous fun p : X.Sp 0 => (((p.1.1, p.1.2.1, swapV hX.levelPart.free X.hB X.v₀ p.1.2.2), p.2) : X.Sp 0) :=
    ((continuous_fst.comp hfst).prodMk ((continuous_fst.comp (continuous_snd.comp hfst)).prodMk ((continuous_swapV hX.levelPart.free X.hB X.v₀).comp h1))).prodMk continuous_snd
  have e3 : ∀ᶠ p in 𝓝 (hX.centerS q), (((p.1.1, p.1.2.1, swapV hX.levelPart.free X.hB X.v₀ p.1.2.2), p.2) : X.Sp 0) ∈ X.U := by
    refine hsw.continuousAt.eventually (X.isOpen_U.mem_nhds ?_)
    have h2 : (((((hX.centerS q).1.1, (hX.centerS q).1.2.1, swapV hX.levelPart.free X.hB X.v₀ (hX.centerS q).1.2.2), (hX.centerS q).2) : X.Sp 0)) = X.𝓕.pZero X.N X.hB X.v₀ :=
      congrArg (X.𝓕.pZero X.N X.hB) (hX.swapV_vS q)
    have h3 := X.center_mem_U
    rw [← h2] at h3; exact h3
  filter_upwards [e1, e2, e3] with p a1 a2 a3 hr ht
  have h3 := tgt_swapV hX.levelPart.free X.hB (hβ := X.hβ) (R := X.R) (𝔅 := X.𝓕.𝔅) (v' := X.v₀) hX.mapOf_v₀_mem p.1
  rw [ht] at h3
  have hD := X.building _ a3 hr h3
  exact isBuilding_glue_of_swapV (X.𝓕.agrees_parO p) hX.levelPart.free hc hX.preconnected hX.three_marks (hX.hBS q) (fun y hy => hX.uS_notMem hy) (fun z hz => X.𝓕.agrees_free _ hz) (a1 hr).1 ht hD hint a2

theorem vS_dom : hX.vS q ∈ hX.KS.dom X.L X.hB := Constraints.mem_dom_replL hX.levelPart q X.center_dom

theorem vS_kap : hX.KS.kap X.L X.hB (hX.vS q) = hX.vS q := (Constraints.kap_replL hX.levelPart (hK := hX.pts_notMem) q X.center_dom).trans (congrArg _ X.center_kap)

/-- The family for the building with the value `q`. -/
abbrev FS : BuildingFamily (X.B.withMaps (hX.aS q) (hX.uS q)) X.P (⋃ j, (X.A.withMaps (hX.aS q) (hX.uS q)).Υ j) := X.𝓕.withMaps (hX.aS q) (hX.uS q)
abbrev LS : BaseLoops (X.B.withMaps (hX.aS q) (hX.uS q)) X.N := X.L.withMaps (hX.aS q) (hX.uS q)
abbrev RS : TargetProj (hX.LS q) := X.R.withMaps (hX.aS q) (hX.uS q)

theorem glPar_S (p : X.Sp 0) (e : Sym2 (NodedSurface.sigma X.Y).S) : glPar (hB := hX.hBS q) p.1 e = glPar (hB := X.hB) p.1 e := rfl

theorem famPar_S (p : X.Sp 0) : (hX.FS q).famPar (hB := hX.hBS q) p = X.𝓕.famPar p := funext fun _ => Prod.ext (funext fun _ => hX.glPar_S q p _) rfl

theorem parO_S (p : X.Sp 0) : (hX.FS q).parO (hB := hX.hBS q) p = X.𝓕.parO p := funext fun c => congrArg (optO (X.𝓕.T.F c)) (congrFun (hX.famPar_S q p) c)

theorem isBuilding_FS (p : X.Sp 0) (h : (glueBuilding (hB := hX.hBS q) X.β (X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)) (X.𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ) :
    (glueBuilding (hB := hX.hBS q) X.β (hX.FS q).𝔅 (hX.LS q) ((hX.FS q).agrees_parO (hB := hX.hBS q) p) p.1).IsBuilding 3 (δ.δ 0).δ := by
  have key : ∀ o o' : X.𝓕.T.Par, o = o' → (glueBuilding (hB := hX.hBS q) X.β (hX.FS q).𝔅 (hX.LS q) ((hX.FS q).agrees_nodal o) p.1).IsBuilding 3 (δ.δ 0).δ → (glueBuilding (hB := hX.hBS q) X.β (hX.FS q).𝔅 (hX.LS q) ((hX.FS q).agrees_nodal o') p.1).IsBuilding 3 (δ.δ 0).δ := by
    rintro o _ rfl h; exact h
  exact key _ _ (hX.parO_S q p).symm h

theorem vS_kapW : (hX.KW q).kap (hX.LS q) (hX.hBS q) (hX.vS q) = hX.vS q := (Constraints.kap_withMaps (hX.aS q) (hX.uS q) (hB := X.hB) (hB' := hX.hBS q) (hX.vS_dom q)).trans (hX.vS_kap q)

/-- The neighbourhood of the centre for the chart with the value `q`. -/
theorem exists_nhds [CompactSpace Q] (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q) : ∃ U : Set (((hX.FS q).PSp X.N (hX.hBS q)) 0), IsOpen U ∧ (hX.FS q).pZero X.N (hX.hBS q) (hX.vS q) ∈ U ∧
    (hX.FS q).IsInvariant (hX.isCenter q) (hX.hPS q) U ∧ (hX.FS q).IsNear X.hβ (hX.RS q) (hX.KW q) (hX.vS q) U ∧
    (∀ p ∈ U, (hX.FS q).GoodAt (hX.KW q) X.β X.g p) ∧
    ∀ p ∈ U, (∀ m, 0 ≤ p.1.1 m) → tgt X.hβ (hX.FS q).𝔅 (hX.RS q) (hX.hBS q) p.1 = p.1 →
      (glueBuilding (hB := hX.hBS q) X.β (hX.FS q).𝔅 (hX.LS q) ((hX.FS q).agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ := by
  have hPf : X.P.Finite := by rw [← X.pts_eq]; exact X.K.pts.finite_toSet
  have hPd : Disjoint X.P X.B.special := disjoint_left.2 fun z hz => (X.con z (by rw [← Finset.mem_coe, X.pts_eq]; exact hz)).1
  have hfin : ∀ c, Finite (markedPieces (X.B.withMaps (hX.aS q) (hX.uS q)) X.P c).marks := fun c =>
    (admissible_markedPieces (hX.hBS q) hPf hPd c).finite
  let _ : ∀ c, Fintype (markedPieces (X.B.withMaps (hX.aS q) (hX.uS q)) X.P c).marks := fun c => Fintype.ofFinite _
  have h1 := (hX.FS q).eventually_goodAt (hX.KW q) X.g X.hβ ((hX.FS q).anchor_notMem_union (hX.hBS q) fun j x hx => (X.anchor_spec j x hx).2) hX.split
    (fun z hz => (hX.conS q hq z hz).2.2.1) (fun j υ hυ => fun h => (X.anchor_spec j υ hυ).1 ((setSphere_isTrivialCyl (α := bld X.hB) hX.marked υ).1 h)) (hX.isCenter q)
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := (hX.FS q).exists_isNear X.hβ (hX.RS q) (K := hX.KW q) (hX.isCenter q) (hX.hPS q) (hX.vS_dom q) (inter_mem h1 (hX.eventually_isBuilding q))
  refine ⟨U, u2, u3, u4, u5, fun p hp => (u1 hp).1, fun p hp hr ht => ?_⟩
  have h2 := (u1 hp).2 hr ((tgt_withMaps (hX.aS q) (hX.uS q) X.hB (hX.hBS q) X.𝓕.𝔅 X.L X.hβ X.R p.1).symm.trans ht)
  exact hX.isBuilding_FS q p h2

/-- **The data for the chart with the value `q` on the sphere.** -/
def chart [CompactSpace Q] (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q) : ChartData δ where
  I := X.I
  fintypeI := X.fintypeI
  Y := X.Y
  B := X.B.withMaps (hX.aS q) (hX.uS q)
  hB := hX.hBS q
  N := X.N
  L := hX.LS q
  R := hX.RS q
  A := X.A.withMaps (hX.aS q) (hX.uS q)
  P := X.P
  𝓕 := hX.FS q
  K := hX.KW q
  v₀ := hX.vS q
  h₀ := hX.isCenter q
  pts_eq := X.pts_eq
  hP := hX.hPS q
  hL := X.hL
  anchor_spec := fun j x hx => ⟨fun h => (X.anchor_spec j x hx).1 ((setSphere_isTrivialCyl (α := bld X.hB) hX.marked x).1 h), (X.anchor_spec j x hx).2⟩
  stable := X.stable
  con := hX.conS q hq
  hK := hX.hKS q
  center_dom := hX.vS_dom q
  center_kap := hX.vS_kapW q
  β := X.β
  hβ := X.hβ
  g := X.g
  U := (hX.exists_nhds q hq).choose
  isOpen_U := (hX.exists_nhds q hq).choose_spec.1
  center_mem_U := (hX.exists_nhds q hq).choose_spec.2.1
  invariant_U := (hX.exists_nhds q hq).choose_spec.2.2.1
  near := (hX.exists_nhds q hq).choose_spec.2.2.2.1
  good := (hX.exists_nhds q hq).choose_spec.2.2.2.2.1
  building := (hX.exists_nhds q hq).choose_spec.2.2.2.2.2

end IsSphereChart

end ChartData

end SFT
