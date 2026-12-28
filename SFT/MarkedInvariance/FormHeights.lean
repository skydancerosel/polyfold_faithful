import SFT.MarkedInvariance.HasSphere
import SFT.Marked.EvaluationForms
import SFT.Perturbation.OneFloorNear
import SFT.Perturbation.PiecesNearPart
import SFT.Building.InterleaveScales
import SFT.Orientation.PointContinuous

/-!
# The heights of the marked points above the constant sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4: the comparison of the forms `Θ` and `Θ + dβ`.

Let `α` be a building with exactly one constant sphere `c` with three marked points (`Building.HasSphere`), and let `ρ : ℝ → ℝ` be smooth, `0` near `-∞` and `1` near `∞`. To each other marked point `z` we assign the number `s(z) ∈ [0, 1]`: it is `0` if `z` lies on a floor below `c`, `1` if `z` lies on a floor above `c`, and `ρ(a(z) - a(c))` if both lie on the same floor.

* **`Building.markHeight ρ α z`** `= s(z)`; `Iso.markHeight_eq`: it is invariant under isomorphisms, since these are shifts on each floor.
* `Building.sphereMultiset α`: the values `u(z)` at the three points of the sphere; **`Building.blockMultiset ρ α`**: the values `(s(z), u(z)) ∈ ℝ × Q` at the other marked points.
* **`eventually_le_gluedShift_sub`**: if floors `i < j` are glued to one floor by small parameters, then their distance is large.
* **`ChartData.exists_block_numbering`**: near the centre of a chart, also if the centre has several floors or nodes, the values `(s(z), u(z))` are finitely many sc-smooth maps to `ℝ × Q`. The marked points lie outside the discs and necks. If `z` and `c` lie on the same floor at the centre, then `a(z) - a(c)` is a bounded linear function of the parameters. If they lie on different floors at the centre, then near it either the floors remain different or the distance is large, and `s(z)` is constant.
* `sphereValues R`, `blockValues ρ R`: the values on the objects of a representative `R` of `∂̄_J̃`; **`isFiniteValued_sphereValues`**, **`isFiniteValued_blockValues`**: they are finitely many sc-smooth values near each object.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. The function of the height -/

/-- **A smooth function which is `0` near `-∞` and `1` near `∞`.** -/
structure IsRise (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  low : ∃ K, ∀ s ≤ K, ρ s = 0
  high : ∃ K, ∀ s, K ≤ s → ρ s = 1

theorem isRise_smoothTransition : IsRise Real.smoothTransition :=
  ⟨Real.smoothTransition.contDiff, ⟨0, fun _ h => Real.smoothTransition.zero_of_nonpos h⟩, ⟨1, fun _ h => Real.smoothTransition.one_of_one_le h⟩⟩

/-- **If floors `i < j` are glued to one floor by small parameters, then their distance is large.** -/
theorem eventually_le_gluedShift_sub {k : ℕ} {i j : Fin (k + 1)} (hij : (i : ℕ) < j) (C : ℝ) :
    ∀ᶠ r in 𝓝 (0 : Fin k → ℝ), (∀ m, 0 ≤ r m) → floorIndex r i = floorIndex r j → C ≤ gluedShift r j - gluedShift r i := by
  let m₀ : Fin k := ⟨i, by have := j.2; omega⟩
  obtain ⟨s, hs, hs1, hsC⟩ := exists_expProfile_eq (L := max C 1) (by positivity)
  have h1 : ∀ᶠ r in 𝓝 (0 : Fin k → ℝ), ∀ m, r m < 1 := eventually_all.2 fun m => (continuous_apply m).continuousAt.eventually_lt continuousAt_const (by simp)
  have h2 : ∀ᶠ r in 𝓝 (0 : Fin k → ℝ), r m₀ < s := (continuous_apply m₀).continuousAt.eventually_lt continuousAt_const (by simpa using hs)
  filter_upwards [h1, h2] with r hr1 hr2 hr0 he
  have h3 : ∀ m : Fin k, (i : ℕ) ≤ m → (m : ℕ) < j → r m ≠ 0 := fun m a b h0 => by
    have h4 := floorIndex_succ_of_eq h0
    have h5 := floorIndex_mono r a
    have h6 := floorIndex_mono r (show (m : ℕ) + 1 ≤ j from b)
    omega
  rw [gluedShift_sub r i j hij.le h3, show ((i : Fin (k + 1)) : ℕ) = (m₀ : ℕ) from rfl, profSum_first r m₀ hij]
  have h5 : 0 < r m₀ := lt_of_le_of_ne (hr0 _) (h3 m₀ le_rfl hij).symm
  have h6 := (expProfile_lt_iff hs h5).2 hr2
  have h7 : 0 ≤ profSum r (m₀ + 1) j := Finset.sum_nonneg fun m hm => by
    have h8 := (Finset.mem_filter.1 hm).2
    exact (expProfile_pos (lt_of_le_of_ne (hr0 m) (h3 m ((Nat.le_succ _).trans h8.1) h8.2).symm) (hr1 m)).le
  have := le_max_left C 1
  linarith

/-! ## 2. The values at the marked points -/

/-- The multiset of the values of `f` on a finite set, computed with a bijection. -/
theorem _root_.Set.Finite.map_val_eq {A B T : Type*} {S : Set A} (hS : S.Finite) (f : A → B) (s : Finset T) (z : T → A) (hz : InjOn z s) (hm : z '' s = S) :
    hS.toFinset.val.map f = s.val.map fun t => f (z t) := by
  classical
  have h : hS.toFinset = s.image z := Finset.coe_injective (by rw [Finite.coe_toFinset, Finset.coe_image, hm])
  rw [h, Finset.image_val_of_injOn hz, Multiset.map_map]; rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ} (ρ : ℝ → ℝ) (α : Building H k δ)

theorem finite_sphereMark : α.sphereMark.Finite := α.isBuilding.finite_mark.subset sphereMark_subset

/-- The marked points which do not lie on the sphere. -/
def restMark : Set α.dom.S := α.data.mark \ α.sphereMark

theorem finite_restMark : α.restMark.Finite := α.isBuilding.finite_mark.subset sdiff_subset

/-- The floor of the sphere. -/
def sphereMarkFloor : ℕ := sSup (α.data.floor '' α.sphereMark)

/-- The mean of the heights of the three points of the sphere. -/
def sphereMarkMean : ℝ := (3 : ℝ)⁻¹ * ∑ᶠ x ∈ α.sphereMark, α.data.a x

/-- **The number `s(z)`**: `0` below the floor of the sphere, `1` above it, and `ρ(a(z) - a(c))` on this floor. -/
def markHeight (z : α.dom.S) : ℝ := if α.data.floor z < α.sphereMarkFloor then 0 else if α.sphereMarkFloor < α.data.floor z then 1 else ρ (α.data.a z - α.sphereMarkMean)

/-- The values `u(z)` at the points of the sphere. -/
def sphereMultiset : Multiset Q := α.finite_sphereMark.toFinset.val.map α.data.u

/-- **The values `(s(z), u(z))`** at the other marked points. -/
def blockMultiset : Multiset (ℝ × Q) := α.finite_restMark.toFinset.val.map fun z => (α.markHeight ρ z, α.data.u z)

variable {ρ α} {β : Building H k δ}

theorem HasSphere.floor_sphereMark (h : α.HasSphere) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {x : α.dom.S} (hx : x ∈ α.sphereMark) : α.data.floor x = α.sphereMarkFloor := by
  obtain ⟨y, -, -, hsp, -⟩ := h.exists_sphere hk hδ
  have h1 : ∀ z ∈ α.sphereMark, α.data.floor z = α.data.floor y := fun z hz => α.isBuilding.floor_component (hsp.symm.subset hz).2
  have h2 : α.data.floor '' α.sphereMark = {α.data.floor y} := Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact h1 z hz) (by rintro _ rfl; exact ⟨x, hx, h1 x hx⟩)
  rw [sphereMarkFloor, h2, csSup_singleton, h1 x hx]

/-- If all heights on the sphere are shifted by `c`, then so is the mean. -/
theorem HasSphere.sphereMarkMean_eq (h : α.HasSphere) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {A : Type*} {S : Set A} (g : A → α.dom.S) (hg : InjOn g S) (hS : g '' S = α.sphereMark) (a : A → ℝ) (c : ℝ)
    (ha : ∀ x ∈ S, α.data.a (g x) = a x + c) : α.sphereMarkMean = (3 : ℝ)⁻¹ * (∑ᶠ x ∈ S, a x) + c := by
  have hf : S.Finite := Finite.of_finite_image (hS ▸ α.finite_sphereMark) hg
  have h3 : S.ncard = 3 := by rw [← hg.ncard_image, hS]; exact h.ncard_sphereMark hk hδ
  rw [sphereMarkMean, ← hS, finsum_mem_image hg, finsum_mem_congr rfl ha, finsum_mem_add_distrib hf, finsum_mem_eq_finite_toFinset_sum (fun _ => c) hf, Finset.sum_const, ← ncard_eq_toFinset_card _ hf, h3]
  simp only [nsmul_eq_mul]; push_cast; ring

theorem image_sphereMark (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) : f.φ.φ '' α.sphereMark = β.sphereMark := by
  ext y
  obtain ⟨x, rfl⟩ := f.φ.surjective y
  rw [mem_sphereMark_iso f hk hδ hδ' x]
  exact f.φ.φ.injective.mem_set_image

theorem image_restMark (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) : f.φ.φ '' α.restMark = β.restMark := by
  exact (image_sdiff (f := f.φ.φ) f.φ.φ.injective _ _).trans (congrArg₂ (· \ ·) f.mark (image_sphereMark f hk hδ hδ'))

/-- **The numbers `s(z)` are invariant under isomorphisms.** -/
theorem Iso.markHeight_eq (f : Iso α β) (h : α.HasSphere) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) {z : α.dom.S} (hz : z ∉ α.data.punct) : β.markHeight ρ (f.φ.φ z) = α.markHeight ρ z := by
  have h' := h.iso f hk hδ hδ'
  obtain ⟨c, hc⟩ := f.comm_a
  obtain ⟨x, hx, -⟩ := h.exists_sphere hk hδ
  have h1 : β.sphereMarkFloor = α.sphereMarkFloor := by
    rw [← h.floor_sphereMark hk hδ hx, ← f.floor x]
    exact (h'.floor_sphereMark hk hδ ((mem_sphereMark_iso f hk hδ hδ' x).2 hx)).symm
  have h2 : β.sphereMarkMean = α.sphereMarkMean + c α.sphereMarkFloor := h'.sphereMarkMean_eq hk hδ f.φ.φ f.φ.φ.injective.injOn (image_sphereMark f hk hδ hδ') α.data.a _ fun x hx => by
    rw [hc x (notMem_punct_of_mark hx.1), h.floor_sphereMark hk hδ hx]
  unfold markHeight
  rw [f.floor, h1, h2, hc z hz]
  split_ifs with h3 h4
  · rfl
  · rfl
  · rw [show α.data.floor z = α.sphereMarkFloor by omega]; congr 1; ring

theorem Iso.blockMultiset_eq (f : Iso α β) (h : α.HasSphere) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) : β.blockMultiset ρ = α.blockMultiset ρ := by
  refine (β.finite_restMark.map_val_eq _ α.finite_restMark.toFinset f.φ.φ f.φ.φ.injective.injOn (by rw [Finite.coe_toFinset, image_restMark f hk hδ hδ'])).trans (Multiset.map_congr rfl fun x hx => ?_)
  have h1 := notMem_punct_of_mark (α.finite_restMark.mem_toFinset.1 hx).1
  exact Prod.ext (f.markHeight_eq h hk hδ hδ' h1) (f.comm_u x h1)

theorem Iso.sphereMultiset_eq (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) : β.sphereMultiset = α.sphereMultiset := by
  refine (β.finite_sphereMark.map_val_eq _ α.finite_sphereMark.toFinset f.φ.φ f.φ.φ.injective.injOn (by rw [Finite.coe_toFinset, image_sphereMark f hk hδ hδ'])).trans (Multiset.map_congr rfl fun x hx => ?_)
  exact f.comm_u x (notMem_punct_of_mark (α.finite_sphereMark.mem_toFinset.1 hx).1)

end Building

/-! ## 3. In a chart -/

variable [CompactSpace Q]

namespace ChartData

variable {X : ChartData δ}

variable (X) in
/-- The part in `ℝ` of the map at a point `y`: a bounded linear map. -/
def levCLM (y : (NodedSurface.sigma X.Y).S) : X.Sp 0 →L[ℝ] ℝ where
  toFun p := ((endSystem δ X.hB).ev (ℝ × RN X.N) (by norm_num) 0 y (ZSp.rest p.1.2.2)).1
  map_add' p q := congrArg Prod.fst (map_add ((endSystem δ X.hB).ev (ℝ × RN X.N) _ 0 y) (ZSp.rest p.1.2.2) (ZSp.rest q.1.2.2))
  map_smul' r p := congrArg Prod.fst (map_smul ((endSystem δ X.hB).ev (ℝ × RN X.N) _ 0 y) r (ZSp.rest p.1.2.2))
  cont := continuous_fst.comp (((endSystem δ X.hB).ev (ℝ × RN X.N) (by norm_num) 0 y).continuous.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))

/-- **The height at a marked point of a glued building** is a bounded linear function of the parameters plus the shift of its floor. -/
theorem a_glued_mark {p : X.Sp 0} (hp : p ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.mark) : (glued p hp).data.a (pr p y) = levCLM X y p + gluedShift p.1.1 (flo X.hB y) := by
  have hpu : y ∉ X.B.punct := Building.notMem_punct_of_mark (α := bld X.hB) hy
  have hc := X.𝓕.𝔅.free_subset_core (gluePar p.1) (Or.inl (Or.inr hy))
  have h1 := glueAt_off X.hβ (X.𝓕.agrees_parO p) (mem_glueDom hp) (L := X.L) ((offGlued_iff (mem_glueDom hp)).2 hc) hpu
  refine (congrArg Prod.fst h1).trans ?_
  rw [mapOf_eq, stdMap_of_notMem _ (mark_notMem_disc hy), add_zero]
  rfl

theorem floor_glued_mark {p : X.Sp 0} (hp : p ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.mark) : (glued p hp).data.floor (pr p y) = floorIndex p.1.1 (X.B.floor y) :=
  floor_glued hp (MultiDisks.core_subset_dom (X.𝓕.𝔅.free_subset_core (gluePar p.1) (Or.inl (Or.inr hy))))

theorem injOn_pr_mark (p : X.Sp 0) : InjOn (pr p) X.B.mark :=
  (MultiDisks.injOn_core (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) (X.𝓕.agrees_parO p)).mono fun _ hy => X.𝓕.𝔅.free_subset_core (gluePar p.1) (Or.inl (Or.inr hy))

section Area

variable {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u)
include ha

theorem pr_mem_sphereMark {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.mark) : pr p y ∈ (glued p hp).sphereMark ↔ y ∈ (bld X.hB).sphereMark :=
  ⟨fun h => ⟨hy, (connInv_glued hp ha _ y rfl).symm.trans h.2⟩, mem_sphereMark_glued hp ha⟩

theorem image_pr_sphereMark : pr p '' (bld X.hB).sphereMark = (glued p hp).sphereMark := by
  refine Subset.antisymm (image_subset_iff.2 fun y hy => mem_sphereMark_glued hp ha hy) fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ : z ∈ pr p '' X.B.mark := hz.1
  exact ⟨y, (pr_mem_sphereMark hp ha hy).1 hz, rfl⟩

theorem image_pr_restMark : pr p '' (bld X.hB).restMark = (glued p hp).restMark := by
  refine Subset.antisymm (image_subset_iff.2 fun y hy => ⟨⟨y, hy.1, rfl⟩, fun h => hy.2 ((pr_mem_sphereMark hp ha hy.1).1 h)⟩) fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ : z ∈ pr p '' X.B.mark := hz.1
  exact ⟨y, ⟨hy, fun h => hz.2 ((pr_mem_sphereMark hp ha hy).2 h)⟩, rfl⟩

/-- **The number `s(z)` in a glued building**, where `i` is the floor of the sphere at the centre. -/
theorem markHeight_glued (ρ : ℝ → ℝ) (h : (bld X.hB).HasSphere) {i : Fin (X.B.top + 1)} (hi : (i : ℕ) = (bld X.hB).sphereMarkFloor) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.mark) :
    (glued p hp).markHeight ρ (pr p y) = if floorIndex p.1.1 (X.B.floor y) < floorIndex p.1.1 i then 0 else if floorIndex p.1.1 i < floorIndex p.1.1 (X.B.floor y) then 1 else
      ρ ((levCLM X y p - (3 : ℝ)⁻¹ * ∑ᶠ x ∈ (bld X.hB).sphereMark, levCLM X x p) + (gluedShift p.1.1 (flo X.hB y) - gluedShift p.1.1 i)) := by
  have hk := (δ.δ 0).pos
  have h' := (hasSphere_glued hp ha).2 h
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl hk
  have h0 : ∀ x ∈ (bld X.hB).sphereMark, flo X.hB x = i := fun x hx => Fin.ext ((h.floor_sphereMark le_rfl hk hx).trans hi.symm)
  have h1 : (glued p hp).sphereMarkFloor = floorIndex p.1.1 i := by
    rw [← h'.floor_sphereMark le_rfl hk (mem_sphereMark_glued hp ha hx), floor_glued_mark hp hx.1, ← h0 x hx]; rfl
  have h2 : (glued p hp).sphereMarkMean = (3 : ℝ)⁻¹ * (∑ᶠ x ∈ (bld X.hB).sphereMark, levCLM X x p) + gluedShift p.1.1 i :=
    h'.sphereMarkMean_eq le_rfl hk (pr p) ((injOn_pr_mark p).mono Building.sphereMark_subset) (image_pr_sphereMark hp ha) _ _ fun x hx => by rw [a_glued_mark hp hx.1, h0 x hx]
  unfold Building.markHeight
  rw [h1, h2, floor_glued_mark hp hy, a_glued_mark hp hy]
  split_ifs
  · rfl
  · rfl
  · congr 1; ring

end Area

/-- **Near the centre the number `s(z)` is a smooth function of a bounded linear map**: it is constant if `z` and the sphere lie on different floors at the centre. -/
theorem exists_markHeight {ρ : ℝ → ℝ} (hρ : IsRise ρ) (hA : X.AreaNear) (h : (bld X.hB).HasSphere) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.mark) :
    ∃ (T : X.Sp 0 →L[ℝ] ℝ) (g : ℝ → ℝ), ContDiff ℝ ∞ g ∧ ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, (glued p hp).markHeight ρ (pr p y) = g (T p) := by
  have hf := (bld X.hB).finite_sphereMark
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  let i := flo X.hB x
  have hi : (i : ℕ) = (bld X.hB).sphereMarkFloor := h.floor_sphereMark le_rfl (δ.δ 0).pos hx
  let T : X.Sp 0 →L[ℝ] ℝ := levCLM X y - (3 : ℝ)⁻¹ • ∑ x ∈ hf.toFinset, levCLM X x
  have hT : ∀ p, levCLM X y p - (3 : ℝ)⁻¹ * ∑ᶠ x ∈ (bld X.hB).sphereMark, levCLM X x p = T p := fun p => by
    rw [finsum_mem_eq_finite_toFinset_sum _ hf]
    simp only [T, sub_apply, smul_apply, sum_apply, smul_eq_mul]
  have hr : Tendsto (fun p : X.Sp 0 => p.1.1) (𝓝 X.center) (𝓝 0) := (continuous_fst.comp continuous_fst).tendsto' _ _ rfl
  have hT1 : ∀ᶠ p in 𝓝 X.center, |T p - T X.center| < 1 := by
    have := (T.continuous.tendsto X.center).eventually (Metric.ball_mem_nhds _ one_pos)
    simpa only [Metric.mem_ball, Real.dist_eq] using this
  rcases lt_trichotomy (flo X.hB y) i with hl | hl | hl
  · obtain ⟨K, hK⟩ := hρ.low
    refine ⟨T, fun _ => 0, contDiff_const, ?_⟩
    filter_upwards [hA, hr.eventually (eventually_le_gluedShift_sub (i := flo X.hB y) (j := i) hl (T X.center + 1 - K)), hT1] with p ha h1 h2 hp
    rw [markHeight_glued hp (ha hp) ρ h hi hy, hT]
    have h3 := floorIndex_mono p.1.1 (show (flo X.hB y : ℕ) ≤ i from hl.le)
    change floorIndex p.1.1 (X.B.floor y) ≤ _ at h3
    split_ifs with h4 h5
    · rfl
    · omega
    · have h6 := h1 (r_nonneg hp) (show floorIndex p.1.1 (X.B.floor y) = _ by omega)
      have h7 := (abs_lt.1 h2).2
      exact hK _ (by linarith)
  · refine ⟨T, ρ, hρ.smooth, ?_⟩
    filter_upwards [hA] with p ha hp
    rw [markHeight_glued hp (ha hp) ρ h hi hy, hT, hl, sub_self, add_zero, show X.B.floor y = i from congrArg Fin.val hl, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
  · obtain ⟨K, hK⟩ := hρ.high
    refine ⟨T, fun _ => 1, contDiff_const, ?_⟩
    filter_upwards [hA, hr.eventually (eventually_le_gluedShift_sub (i := i) (j := flo X.hB y) hl (K - T X.center + 1)), hT1] with p ha h1 h2 hp
    rw [markHeight_glued hp (ha hp) ρ h hi hy, hT]
    have h3 := floorIndex_mono p.1.1 (show (i : ℕ) ≤ flo X.hB y from hl.le)
    change _ ≤ floorIndex p.1.1 (X.B.floor y) at h3
    split_ifs with h4 h5
    · omega
    · rfl
    · have h6 := h1 (r_nonneg hp) (show _ = floorIndex p.1.1 (X.B.floor y) by omega)
      have h7 := (abs_lt.1 h2).1
      exact hK _ (by linarith)

end ChartData

/-! ## 4. The values near the centre of a chart -/

variable [HasProperEmbedding E Q]

/-- `ℝ × Q` as an M-polyfold. -/
abbrev RQPoly (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Q : Type) [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] :
    MPolyfold (ULift.{1} (ℝ × Q)) := manifoldMPolyfold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × Q) Homeomorph.ulift.{1}

namespace ChartData

variable (X : ChartData δ)

/-- **The value at a marked point in a chart is sc-smooth.** -/
theorem isScSmoothMap_markValue {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.mark) : X.polyfold.IsScSmoothMap (QPoly E Q) fun x => ULift.up ((glued x.down.1 x.down.2).data.u (pr x.down.1 y)) := by
  have : Nonempty Q := ⟨X.B.u y⟩
  obtain ⟨O, π, hO, h1, h2, h3⟩ := exists_open_retraction (IsProperEmbedding.of_compactSpace X.L.smooth X.L.embedding.injective X.L.immersion)
  have h4 := isScSmoothMap_of_clm (I := 𝓘(ℝ, E)) (M := Q) Homeomorph.ulift.{1} X.isScRetract ⟨_, X.center_mem⟩ (markCLM X y) hO h3 fun p hp => by
    rw [← emb_glued_mark hp hy]; exact h1 _
  refine h4.congr fun x _ => congrArg ULift.up ?_
  exact (congrArg π (emb_glued_mark x.down.2 hy)).symm.trans (h2 _)

/-- **The value `(g(T(p)), u(z))` in a chart is sc-smooth.** -/
theorem isScSmoothMap_pairValue {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.mark) (T : X.Sp 0 →L[ℝ] ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    X.polyfold.IsScSmoothMap (RQPoly E Q) fun x => ULift.up (g (T x.down.1), (glued x.down.1 x.down.2).data.u (pr x.down.1 y)) := by
  have : Nonempty Q := ⟨X.B.u y⟩
  obtain ⟨O, π, hO, h1, h2, h3⟩ := exists_open_retraction (IsProperEmbedding.of_compactSpace X.L.smooth X.L.embedding.injective X.L.immersion)
  have h5 : ContMDiffOn 𝓘(ℝ, ℝ × RN X.N) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun v : ℝ × RN X.N => (g v.1, π v.2)) (univ ×ˢ O) := by
    refine ContMDiffOn.prodMk ?_ ?_
    · exact (hg.comp contDiff_fst).contMDiff.contMDiffOn
    · exact h3.comp contDiff_snd.contMDiff.contMDiffOn fun v hv => hv.2
  have h4 := isScSmoothMap_of_clm (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (M := ℝ × Q) Homeomorph.ulift.{1} X.isScRetract ⟨_, X.center_mem⟩ (T.prod (markCLM X y)) (isOpen_univ.prod hO) h5 fun p hp => by
    refine ⟨mem_univ _, ?_⟩
    change markCLM X y p ∈ O
    rw [← emb_glued_mark hp hy]; exact h1 _
  refine h4.congr fun x _ => congrArg ULift.up (Prod.ext rfl ?_)
  exact (congrArg π (emb_glued_mark x.down.2 hy)).symm.trans (h2 _)

/-- **Near the centre of a chart the values `(s(z), u(z))` are finitely many sc-smooth maps to `ℝ × Q`.** The centre may have several floors and nodes. -/
theorem exists_block_numbering {ρ : ℝ → ℝ} (hρ : IsRise ρ) (hA : X.AreaNear) (h : (bld X.hB).HasSphere) : ∃ (r : ℕ) (e : Fin r → X.Space → ULift.{1} (ℝ × Q)), (∀ j, X.polyfold.IsScSmoothMap (RQPoly E Q) (e j)) ∧
    ∀ᶠ x in 𝓝 X.centerPt, ((glued x.down.1 x.down.2).blockMultiset ρ).map ULift.up = Finset.univ.val.map fun j => e j x := by
  have hfin := (bld X.hB).finite_restMark
  let ν := hfin.toFinset.equivFin.symm
  let z : Fin hfin.toFinset.card → (NodedSurface.sigma X.Y).S := fun j => (ν j).1
  have hz : ∀ j, z j ∈ (bld X.hB).restMark := fun j => hfin.mem_toFinset.1 (ν j).2
  choose T g hg hs using fun j => exists_markHeight hρ hA h (hz j).1
  refine ⟨_, fun j x => ULift.up (g j (T j x.down.1), (glued x.down.1 x.down.2).data.u (pr x.down.1 (z j))), fun j => X.isScSmoothMap_pairValue (hz j).1 (T j) (hg j), ?_⟩
  have hc : Tendsto (fun x : X.Space => x.down.1) (𝓝 X.centerPt) (𝓝 X.center) := (continuous_subtype_val.comp continuous_uliftDown).tendsto _
  filter_upwards [hc.eventually hA, hc.eventually (eventually_all.2 hs)] with x ha h1
  have hi := (injOn_pr_mark x.down.1).mono (sdiff_subset : (bld X.hB).restMark ⊆ X.B.mark)
  rw [Building.blockMultiset, (glued x.down.1 x.down.2).finite_restMark.map_val_eq _ Finset.univ (fun j => pr x.down.1 (z j)) (fun i _ j _ h => ν.injective (Subtype.ext (hi (hz i) (hz j) h))) ?_, Multiset.map_map]
  · exact Multiset.map_congr rfl fun j _ => congrArg ULift.up (Prod.ext (h1 j x.down.2) rfl)
  · rw [← image_pr_restMark x.down.2 (ha _)]
    ext y
    constructor
    · rintro ⟨j, -, rfl⟩; exact ⟨z j, hz j, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ν.symm ⟨y, hfin.mem_toFinset.2 hy⟩, Finset.mem_coe.2 (Finset.mem_univ _), congrArg (fun t => pr x.down.1 t.1) (ν.apply_symm_apply ⟨y, hfin.mem_toFinset.2 hy⟩)⟩

/-- **Near the centre of a chart the values at the three points of the sphere are three sc-smooth maps to `Q`.** -/
theorem exists_sphere_numbering (hA : X.AreaNear) (h : (bld X.hB).HasSphere) : ∃ e : Fin 3 → X.Space → ULift.{1} Q, (∀ j, X.polyfold.IsScSmoothMap (QPoly E Q) (e j)) ∧
    ∀ᶠ x in 𝓝 X.centerPt, (glued x.down.1 x.down.2).sphereMultiset.map ULift.up = Finset.univ.val.map fun j => e j x := by
  have hfin := (bld X.hB).finite_sphereMark
  have h3 : hfin.toFinset.card = 3 := by rw [← ncard_eq_toFinset_card _ hfin]; exact h.ncard_sphereMark le_rfl (δ.δ 0).pos
  let ν := (hfin.toFinset.equivFinOfCardEq h3).symm
  let z : Fin 3 → (NodedSurface.sigma X.Y).S := fun j => (ν j).1
  have hz : ∀ j, z j ∈ (bld X.hB).sphereMark := fun j => hfin.mem_toFinset.1 (ν j).2
  refine ⟨fun j x => ULift.up ((glued x.down.1 x.down.2).data.u (pr x.down.1 (z j))), fun j => X.isScSmoothMap_markValue (hz j).1, ?_⟩
  have hc : Tendsto (fun x : X.Space => x.down.1) (𝓝 X.centerPt) (𝓝 X.center) := (continuous_subtype_val.comp continuous_uliftDown).tendsto _
  filter_upwards [hc.eventually hA] with x ha
  have hi := (injOn_pr_mark x.down.1).mono (Building.sphereMark_subset : (bld X.hB).sphereMark ⊆ X.B.mark)
  rw [Building.sphereMultiset, (glued x.down.1 x.down.2).finite_sphereMark.map_val_eq _ Finset.univ (fun j => pr x.down.1 (z j)) (fun i _ j _ h => ν.injective (Subtype.ext (hi (hz i) (hz j) h))) ?_, Multiset.map_map]
  · rfl
  · rw [← image_pr_sphereMark x.down.2 (ha _)]
    ext y
    constructor
    · rintro ⟨j, -, rfl⟩; exact ⟨z j, hz j, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ν.symm ⟨y, hfin.mem_toFinset.2 hy⟩, Finset.mem_coe.2 (Finset.mem_univ _), congrArg (fun t => pr x.down.1 t.1) (ν.apply_symm_apply ⟨y, hfin.mem_toFinset.2 hy⟩)⟩

end ChartData

/-! ## 5. The values on a representative -/

section Rep

variable (ρ : ℝ → ℝ) (R : CRRep δ)

open Classical in
/-- The values at the points of the sphere on the space of the stable buildings; there are none at the buildings without a sphere. -/
def sphereMultisetC (z : BldSpace δ) : Multiset Q := if z ∈ hasSphereSet δ then z.out.1.sphereMultiset else 0

open Classical in
/-- The values `(s(z), u(z))` on the space of the stable buildings; there are none at the buildings without a sphere. -/
def blockMultisetC (z : BldSpace δ) : Multiset (ℝ × Q) := if z ∈ hasSphereSet δ then z.out.1.blockMultiset ρ else 0

theorem sphereMultisetC_buildingClass {α : Building H 3 (δ.δ 0).δ} (h : α.HasSphere) : sphereMultisetC (buildingClass δ α) = α.sphereMultiset := by
  obtain ⟨f⟩ := (buildingClass_eq_iff (buildingClass δ α).out.2).1 (Quotient.out_eq (buildingClass δ α)).symm
  exact (if_pos (mem_hasSphereSet.2 h)).trans (f.sphereMultiset_eq le_rfl (δ.δ 0).pos (δ.δ 0).lt)

theorem blockMultisetC_buildingClass {α : Building H 3 (δ.δ 0).δ} (h : α.HasSphere) : blockMultisetC ρ (buildingClass δ α) = α.blockMultiset ρ := by
  obtain ⟨f⟩ := (buildingClass_eq_iff (buildingClass δ α).out.2).1 (Quotient.out_eq (buildingClass δ α)).symm
  exact (if_pos (mem_hasSphereSet.2 h)).trans (f.blockMultiset_eq h le_rfl (δ.δ 0).pos (δ.δ 0).lt)

/-- **The values at the points of the sphere** on the objects of a representative of `∂̄_J̃`. -/
def sphereValues (x : R.S.A.Obj) : Multiset (ULift.{1} Q) := (sphereMultisetC (R.g x)).map ULift.up

/-- **The values `(s(z), u(z))`** on the objects of a representative of `∂̄_J̃`. -/
def blockValues (x : R.S.A.Obj) : Multiset (ULift.{1} (ℝ × Q)) := (blockMultisetC ρ (R.g x)).map ULift.up

theorem sphereValues_src_eq_tgt (φ : R.S.A.Mor) : sphereValues R (R.S.A.X.src φ) = sphereValues R (R.S.A.X.tgt φ) :=
  congrArg (fun z => (sphereMultisetC z).map ULift.up) ((g_eq_iff R).2 (R.S.A.X.π_eq_π_iff.2 ⟨φ, rfl, rfl⟩))

theorem blockValues_src_eq_tgt (φ : R.S.A.Mor) : blockValues ρ R (R.S.A.X.src φ) = blockValues ρ R (R.S.A.X.tgt φ) :=
  congrArg (fun z => (blockMultisetC ρ z).map ULift.up) ((g_eq_iff R).2 (R.S.A.X.π_eq_π_iff.2 ⟨φ, rfl, rfl⟩))

variable {R}

theorem sphereValues_eq {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ α) (h : α.HasSphere) : sphereValues R x = α.sphereMultiset.map ULift.up := by
  rw [sphereValues, hx, sphereMultisetC_buildingClass h]

theorem blockValues_eq {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ α) (h : α.HasSphere) : blockValues ρ R x = (α.blockMultiset ρ).map ULift.up := by
  rw [blockValues, hx, blockMultisetC_buildingClass ρ h]

theorem sphereValues_eq_zero {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ α) (h : ¬ α.HasSphere) : sphereValues R x = 0 :=
  (congrArg (fun z => (sphereMultisetC z).map ULift.up) hx).trans (congrArg (Multiset.map ULift.up) (if_neg fun h1 => h (mem_hasSphereSet.1 h1)))

theorem blockValues_eq_zero {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ α) (h : ¬ α.HasSphere) : blockValues ρ R x = 0 :=
  (congrArg (fun z => (blockMultisetC ρ z).map ULift.up) hx).trans (congrArg (Multiset.map ULift.up) (if_neg fun h1 => h (mem_hasSphereSet.1 h1)))

/-- A numbering near `x` from one which is given near the centre of a chart. -/
theorem nonempty_numbering_of_chart {N : Type 1} [TopologicalSpace N] [T2Space N] [ParacompactSpace N] {P : MPolyfold N} {m : R.S.A.Obj → Multiset N} {x : R.S.A.Obj} (T : ChartTriv R x) (hT : T.ψ x = T.i.X.centerPt) {r : ℕ}
    {e : Fin r → T.i.X.Space → N} (he : ∀ j, T.i.X.polyfold.IsScSmoothMap P (e j)) (h : ∀ᶠ y in 𝓝 T.i.X.centerPt, ∀ z ∈ T.V, T.ψ z = y → m z = Finset.univ.val.map fun j => e j y) :
    Nonempty (Numbering R.S.A.X.PObj P m x) := by
  obtain ⟨W, hW, hWo, hW0⟩ := _root_.eventually_nhds_iff.1 h
  have ho : IsOpen (T.V ∩ T.ψ ⁻¹' W) := T.iso.base.isScSmoothOn.continuousOn.isOpen_inter_preimage T.iso.base.isOpen_source hWo
  exact ⟨{ U := T.V ∩ T.ψ ⁻¹' W
           isOpen := ho
           mem := ⟨T.mem, by rw [mem_preimage, hT]; exact hW0⟩
           n := r
           e := fun j => e j ∘ T.ψ
           smooth := fun j => (MPolyfold.IsScSmoothOn.comp (he j) T.iso.base.isScSmoothOn (mapsTo_univ _ _)).mono ho inter_subset_left
           values := fun y hy => hW _ hy.2 y hy.1 rfl }⟩

variable (R)

/-- **The values at the points of the sphere are, near each object, finitely many sc-smooth maps to `Q`.** -/
theorem isFiniteValued_sphereValues : IsFiniteValued R.S.A.X.PObj (QPoly E Q) (sphereValues R) := fun x => by
  obtain ⟨T, hT, hA⟩ := exists_triv_area_at (a := R) x
  have hc : Tendsto (fun y : T.i.X.Space => y.down.1) (𝓝 T.i.X.centerPt) (𝓝 T.i.X.center) := (continuous_subtype_val.comp continuous_uliftDown).tendsto _
  by_cases h : (bld T.i.X.hB).HasSphere
  · obtain ⟨e, he, hv⟩ := T.i.X.exists_sphere_numbering hA h
    refine nonempty_numbering_of_chart T hT he ?_
    filter_upwards [hv, hc.eventually hA] with y h1 h2 z hz hzy
    subst hzy
    exact (sphereValues_eq (buildingClass_bld T hz).symm ((ChartData.hasSphere_glued _ (h2 _)).2 h)).trans h1
  · refine nonempty_numbering_of_chart T hT (e := fun j : Fin 0 => j.elim0) (fun j => j.elim0) ?_
    filter_upwards [hc.eventually hA] with y h2 z hz hzy
    subst hzy
    exact sphereValues_eq_zero (buildingClass_bld T hz).symm fun h3 => h ((ChartData.hasSphere_glued _ (h2 _)).1 h3)

variable {ρ}

/-- **The values `(s(z), u(z))` are, near each object, finitely many sc-smooth maps to `ℝ × Q`**, also near the buildings with several floors and nodes. -/
theorem isFiniteValued_blockValues (hρ : IsRise ρ) : IsFiniteValued R.S.A.X.PObj (RQPoly E Q) (blockValues ρ R) := fun x => by
  obtain ⟨T, hT, hA⟩ := exists_triv_area_at (a := R) x
  have hc : Tendsto (fun y : T.i.X.Space => y.down.1) (𝓝 T.i.X.centerPt) (𝓝 T.i.X.center) := (continuous_subtype_val.comp continuous_uliftDown).tendsto _
  by_cases h : (bld T.i.X.hB).HasSphere
  · obtain ⟨r, e, he, hv⟩ := T.i.X.exists_block_numbering hρ hA h
    refine nonempty_numbering_of_chart T hT he ?_
    filter_upwards [hv, hc.eventually hA] with y h1 h2 z hz hzy
    subst hzy
    exact (blockValues_eq ρ (buildingClass_bld T hz).symm ((ChartData.hasSphere_glued _ (h2 _)).2 h)).trans h1
  · refine nonempty_numbering_of_chart T hT (e := fun j : Fin 0 => j.elim0) (fun j => j.elim0) ?_
    filter_upwards [hc.eventually hA] with y h2 z hz hzy
    subst hzy
    exact blockValues_eq_zero ρ (buildingClass_bld T hz).symm fun h3 => h ((ChartData.hasSphere_glued _ (h2 _)).1 h3)

end Rep

end SFT
