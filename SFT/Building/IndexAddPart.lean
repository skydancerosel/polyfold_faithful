import SFT.Building.EndCylinderIndex
import SFT.Building.ComponentSurface

/-!
# Open and closed parts of a surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3 and §18.3. The floors of a building and the summands of a disjoint union are open and closed
subsets `U` of the surface.

* `NodedSurface.part U`: the surface `U`, with the nodal pairs in `U`; `down φ`: a coordinate of `X`, restricted to `U`.
* `hloc_part`, `vec_down`, `d_part`: the local notions agree.
* `EndSystem.restr U`: the points with weights in `U`, if no nodal pair has one point in `U` and one point outside.
* `EndSystem.Partition`: a partition into open and closed sets; **`mem_maps_iff`**, **`mem_secs_iff`**, **`mem_forms_iff`**: a map, a section, or a form, is of level `m` if and only if its restrictions to the sets of a partition into open and closed sets are.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

namespace NodedSurface

variable (X : NodedSurface) (U : Opens X.S) (hU : IsClosed (U : Set X.S))

/-- **The open and closed part `U` of the surface.** -/
def part : NodedSurface where
  S := U
  cpt := isCompact_iff_compactSpace.1 hU.isCompact
  j := opensACS X.j U
  nodes := {p | p.map Subtype.val ∈ X.nodes}
  finite_nodes := X.finite_nodes.preimage (Sym2.map.injective Subtype.val_injective).injOn
  not_diag _ hp h := X.not_diag _ hp ((Sym2.isDiag_map Subtype.val_injective).2 h)
  disjoint _ hp _ hq x hx hx' := Sym2.map.injective Subtype.val_injective
    (X.disjoint _ hp _ hq x.1 (Sym2.mem_map.2 ⟨x, hx, rfl⟩) (Sym2.mem_map.2 ⟨x, hx', rfl⟩))

variable {X U}

/-- The point of the surface. -/
def pval (y : (X.part U hU).S) : X.S := (show U from y).1

variable {hU}

lemma pval_injective : Injective (pval hU) := Subtype.val_injective

lemma pval_mem (y : (X.part U hU).S) : pval hU y ∈ U := (show U from y).2

lemma exists_pval {y : X.S} (hy : y ∈ U) : ∃ y' : (X.part U hU).S, pval hU y' = y := ⟨(⟨y, hy⟩ : U), rfl⟩

lemma contMDiff_pval : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (pval hU) := contMDiff_subtype_val

lemma continuous_pval : Continuous (pval hU) := continuous_subtype_val

lemma isOpenEmbedding_pval : IsOpenEmbedding (pval hU) := U.isOpen.isOpenEmbedding_subtypeVal

lemma hasMFDerivAt_pval (y : (X.part U hU).S) : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (pval hU) y (ContinuousLinearMap.id ℝ E2) := by
  have h1 := ((contMDiff_pval (hU := hU)) y).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) |>.hasMFDerivAt
  have h2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (pval hU) y : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 := mfderiv_opens_val (U := U) y
  rwa [h2] at h1

lemma contMDiffAt_pval_iff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X.S → F} {y : (X.part U hU).S} :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun y => f (pval hU y)) y ↔ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f (pval hU y) := contMDiffAt_subtype_iff

/-- The differential of the restriction. -/
theorem d_part {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : X.S → F} {y : (X.part U hU).S} (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h (pval hU y)) :
    (X.part U hU).d (fun y => h (pval hU y)) y = X.d h (pval hU y) := by
  have h1 := (hh.hasMFDerivAt.comp y (hasMFDerivAt_pval y)).mfderiv
  exact h1.trans (ContinuousLinearMap.comp_id _)

/-- **The class `H^k_loc` of the restriction.** -/
theorem hloc_part {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : X.S → F} {y : (X.part U hU).S} :
    SobInvHloc k (fun y => f (pval hU y)) y ↔ SobInvHloc k f (pval hU y) := by
  have h1 : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, E2) y y), pval hU ((extChartAt 𝓘(ℝ, E2) y).symm z) = (extChartAt 𝓘(ℝ, E2) (pval hU y)).symm z := extChartAt_opens_symm (mem_chart_source E2 (show U from y))
  have h2 : extChartAt 𝓘(ℝ, E2) y y = extChartAt 𝓘(ℝ, E2) (pval hU y) (pval hU y) := extChartAt_opens_apply (show U from y) (show U from y)
  have h3 : ((fun y => f (pval hU y)) ∘ (extChartAt 𝓘(ℝ, E2) y).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) y y)] f ∘ (extChartAt 𝓘(ℝ, E2) (pval hU y)).symm := h1.mono fun z hz => congrArg f hz
  unfold SobInvHloc
  constructor
  · intro h; rw [← h2]; exact h.congr h3
  · intro h; rw [← h2] at h; exact h.congr h3.symm

/-! ## 1. Coordinates -/

variable (hU) in
/-- The restriction of a coordinate. -/
def down (φ : OpenPartialHomeomorph X.S ℂ) (x : (X.part U hU).S) : OpenPartialHomeomorph (X.part U hU).S ℂ := (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans φ

variable {φ : OpenPartialHomeomorph X.S ℂ} {x : (X.part U hU).S}

lemma down_apply (y : (X.part U hU).S) : down hU φ x y = φ (pval hU y) := rfl

lemma mem_down_source {y : (X.part U hU).S} : y ∈ (down hU φ x).source ↔ pval hU y ∈ φ.source := by
  rw [down, OpenPartialHomeomorph.trans_source]; simp [pval]; rfl

lemma down_symm {z : ℂ} (hz : z ∈ (down hU φ x).target) : pval hU ((down hU φ x).symm z) = φ.symm z := by
  have h1 := (down hU φ x).map_target hz
  have h2 := (down hU φ x).right_inv hz
  rw [down_apply] at h2
  rw [← h2, φ.left_inv (mem_down_source.1 h1)]
  rw [h2]

theorem isHolChart_down (hφ : X.IsHolChart φ (pval hU x)) : (X.part U hU).IsHolChart (down hU φ x) x := by
  refine ⟨mem_down_source.2 hφ.1, hφ.2.1, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hφ.2.2 _ (mem_down_source.1 hy)
  have h3 := h1.hasMFDerivAt.comp y (hasMFDerivAt_pval y)
  refine ⟨h3.mdifferentiableAt, fun v => ?_⟩
  have h4 : ∀ v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (down hU φ x) y : E2 →L[ℝ] ℂ) v = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (pval hU y) : E2 →L[ℝ] ℂ) v := fun v => congrArg (fun L : E2 →L[ℝ] ℂ => L v) h3.mfderiv
  exact (h4 _).trans ((h2 v).trans (congrArg (Complex.I * ·) (h4 v).symm))

/-- The polar coordinates of the restriction. -/
theorem exists_polar_down (hφ : X.IsHolChart φ (pval hU x)) : ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ (down hU φ x).target ∧ pval hU ((X.part U hU).polar (down hU φ x) p) = X.polar φ p := by
  obtain ⟨s, hs⟩ := (isHolChart_down hφ).exists_polar_mem (U := univ) univ_mem
  exact ⟨s, fun p hp => ⟨(hs p hp).1, down_symm (hs p hp).1⟩⟩

lemma vec_down (hφ : X.IsHolChart φ (pval hU x)) {y : (X.part U hU).S} (hy : y ∈ (down hU φ x).source) : (X.part U hU).vec (down hU φ x) y = X.vec φ (pval hU y) := by
  have h1 := (hasMFDerivAt_pval ((down hU φ x).symm (down hU φ x y))).comp (down hU φ x y) ((isHolChart_down hφ).hasMFDerivAt_symm hy)
  have h2 : (pval hU ∘ (down hU φ x).symm) =ᶠ[𝓝 (down hU φ x y)] φ.symm :=
    ((down hU φ x).open_target.eventually_mem ((down hU φ x).map_source hy)).mono fun z hz => down_symm hz
  have h3 := (h1.congr_of_eventuallyEq h2.symm).mfderiv
  exact (ContinuousLinearMap.id_comp _).symm.trans h3.symm

lemma ds_down (hφ : X.IsHolChart φ (pval hU x)) {y : (X.part U hU).S} (hy : y ∈ (down hU φ x).source) : (X.part U hU).ds (down hU φ x) y = X.ds φ (pval hU y) := by
  rw [ds, ds, vec_down hφ hy, down_apply]

/-- A class at the end, in the restriction. -/
theorem end_down {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {δ : ℝ} (hφ : X.IsHolChart φ (pval hU x)) {g : X.S → V} {g' : (X.part U hU).S → V}
    (hg : ∀ y ∈ (down hU φ x).source, g' y = g (pval hU y)) :
    P1WiEnd k δ (fun p => g' ((X.part U hU).polar (down hU φ x) p)) ↔ P1WiEnd k δ fun p => g (X.polar φ p) := by
  obtain ⟨s, hs⟩ := exists_polar_down hφ
  have e : ∀ p : ℝ × ℝ, s ≤ p.1 → g' ((X.part U hU).polar (down hU φ x) p) = g (X.polar φ p) := fun p hp => by
    exact (hg _ ((down hU φ x).map_target (hs p hp).1)).trans (congrArg g (hs p hp).2)
  exact ⟨fun h => h.congr (s₁ := s) fun p hp => e p hp, fun h => h.congr (s₁ := s) fun p hp => (e p hp).symm⟩

end NodedSurface

/-! ## 2. The points with weights and the maps -/

namespace EndSystem

open NodedSurface

variable {X : NodedSurface} (W : EndSystem X) (U : Opens X.S) (hU : IsClosed (U : Set X.S))

/-- **The points with weights in `U`.** -/
def restr : EndSystem (X.part U hU) where
  Γ := pval hU ⁻¹' W.Γ
  D := {p | p.map (pval hU) ∈ W.D}
  finite := W.finite.preimage pval_injective.injOn
  sub _ hp := W.sub hp
  disj _ hp x hx := W.disj _ hp _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩)
  w m x := W.w m (pval hU x)
  pos _ := W.pos _
  mono _ := W.mono _
  lt m _ := W.lt m _

variable {W U hU}

/-- No nodal pair has one point in `U` and one point outside. -/
def IsSaturated (W : EndSystem X) (U : Set X.S) : Prop := ∀ x y, s(x, y) ∈ W.D → x ∈ U → y ∈ U

lemma pts_restr (hs : W.IsSaturated U) {y : (X.part U hU).S} : y ∈ (W.restr U hU).pts ↔ pval hU y ∈ W.pts := by
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨p, hp, hy⟩
    exact ⟨_, hp, Sym2.mem_map.2 ⟨y, hy, rfl⟩⟩
  · rintro ⟨p, hp, hy⟩
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hy
    obtain ⟨z', rfl⟩ := exists_pval (hU := hU) (hs _ _ hp (pval_mem y))
    exact ⟨s(y, z'), hp, Sym2.mem_mk_left _ _⟩

/-- **A partition of the surface into finitely many open and closed parts.** -/
structure Partition (W : EndSystem X) (I : Type) where
  U : I → Opens X.S
  closed : ∀ i, IsClosed (U i : Set X.S)
  sat : ∀ i, W.IsSaturated (U i)
  cover : ∀ x, ∃! i, x ∈ U i

namespace Partition

variable {I : Type} (𝒰 : W.Partition I)

/-- The part with the index `i`. -/
abbrev surf (i : I) : NodedSurface := X.part (𝒰.U i) (𝒰.closed i)

/-- The points with weights in the part with the index `i`. -/
abbrev sys (i : I) : EndSystem (𝒰.surf i) := W.restr (𝒰.U i) (𝒰.closed i)

/-- The point of the surface. -/
abbrev val (i : I) (y : (𝒰.surf i).S) : X.S := pval (𝒰.closed i) y

lemma exists_val (x : X.S) : ∃ (i : I) (y : (𝒰.surf i).S), 𝒰.val i y = x := by
  obtain ⟨i, hi, -⟩ := 𝒰.cover x
  exact ⟨i, exists_pval hi⟩

/-- A point lies in one part only. -/
lemma val_congr {V : Type} (f : ∀ i, (𝒰.surf i).S → V) {i i' : I} {y : (𝒰.surf i).S} {y' : (𝒰.surf i').S} (h : 𝒰.val i y = 𝒰.val i' y') : f i y = f i' y' := by
  obtain rfl : i = i' := (𝒰.cover (𝒰.val i y)).unique (pval_mem y) (h ▸ pval_mem y')
  rw [pval_injective h]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ m : ℕ}

/-- **The maps of level `m`** are the maps whose restrictions to all parts are of level `m`. -/
theorem mem_maps_iff {hℓ : 2 ≤ ℓ} {h : X.S → F} : h ∈ W.maps F ℓ hℓ m ↔ ∀ i, (fun y => h (𝒰.val i y)) ∈ (𝒰.sys i).maps F ℓ hℓ m := by
  constructor
  · intro hh i
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_maps.1 hh
    refine mem_maps.2 ⟨h1.comp continuous_pval, fun x hx => h2 _ hx, fun x y hxy => h3 _ _ hxy, fun x hx => ?_, fun x hx => hloc_part.2 (h5 _ fun hx' => hx ((pts_restr (𝒰.sat i)).2 hx'))⟩
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart (𝒰.val i x)
    exact ⟨_, isHolChart_down hφ, (end_down hφ (g := fun y => h y - h (𝒰.val i x)) fun y _ => rfl).2 (end_of_mem hh ((pts_restr (𝒰.sat i)).1 hx) hφ)⟩
  · intro hh
    refine mem_maps.2 ⟨continuous_iff_continuousAt.2 fun x => ?_, fun x hx => ?_, fun x y hxy => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨i, y, rfl⟩ := 𝒰.exists_val x
      exact isOpenEmbedding_pval.continuousAt_iff.1 (mem_maps.1 (hh i)).1.continuousAt
    · obtain ⟨i, y, rfl⟩ := 𝒰.exists_val x
      exact (mem_maps.1 (hh i)).2.1 y hx
    · obtain ⟨i, x, rfl⟩ := 𝒰.exists_val x
      obtain ⟨y, rfl⟩ := exists_pval (hU := 𝒰.closed i) (𝒰.sat i _ _ hxy (pval_mem x))
      exact (mem_maps.1 (hh i)).2.2.1 x y hxy
    · obtain ⟨i, x, rfl⟩ := 𝒰.exists_val x
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart (𝒰.val i x)
      exact ⟨φ, hφ, (end_down hφ (g := fun y => h y - h (𝒰.val i x)) fun y _ => rfl).1 (end_of_mem (hh i) ((pts_restr (𝒰.sat i)).2 hx) (isHolChart_down hφ))⟩
    · obtain ⟨i, x, rfl⟩ := 𝒰.exists_val x
      exact hloc_part.1 (hloc_of_mem (hh i) fun hx' => hx ((pts_restr (𝒰.sat i)).1 hx'))

/-! ## 3. The bundles and the forms -/

variable {B : W.EndBundle F} {B' : ∀ i, (𝒰.sys i).EndBundle F}

/-- **The sections of level `m`.** -/
theorem mem_secs_iff (hP : ∀ i y, (B' i).P y = B.P (𝒰.val i y)) {hℓ : 2 ≤ ℓ} {h : X.S → F} : h ∈ B.secs ℓ hℓ m ↔ ∀ i, (fun y => h (𝒰.val i y)) ∈ (B' i).secs ℓ hℓ m := by
  constructor
  · intro hh i
    refine ⟨𝒰.mem_maps_iff.1 hh.1 i, fun y hy => ?_⟩
    rw [hP]; exact hh.2 _ fun hy' => hy ((pts_restr (𝒰.sat i)).2 hy')
  · intro hh
    refine ⟨𝒰.mem_maps_iff.2 fun i => (hh i).1, fun y hy => ?_⟩
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
    rw [← hP]; exact (hh i).2 y fun hy' => hy ((pts_restr (𝒰.sat i)).1 hy')

/-- **The forms of level `m`.** -/
theorem mem_forms_iff (hK : ∀ i y, (B' i).K y = B.K (𝒰.val i y)) {ξ : X.S → E2 →L[ℝ] F} : ξ ∈ B.forms ℓ m ↔ ∀ i, (fun y => ξ (𝒰.val i y)) ∈ (B' i).forms ℓ m := by
  constructor
  · intro h i
    refine ⟨⟨fun y hy v => ?_, fun y hy => h.1.zero _ ((pts_restr (𝒰.sat i)).1 hy)⟩, fun x hx => ?_, fun y hy => ?_⟩
    · rw [hK]; exact h.1.anti _ (fun hy' => hy ((pts_restr (𝒰.sat i)).2 hy')) v
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart (𝒰.val i x)
      refine ⟨_, isHolChart_down hφ, (end_down hφ (g := fun y => ξ y (X.ds φ y)) (g' := fun y => ξ (𝒰.val i y) ((𝒰.surf i).ds (down (𝒰.closed i) φ x) y)) fun y hy => ?_).2
        (EndBundle.forms_end h ((pts_restr (𝒰.sat i)).1 hx) hφ)⟩
      rw [ds_down hφ hy]
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart (𝒰.val i y)
      refine ⟨_, isHolChart_down hφ, hloc_congr (hloc_part.2 (EndBundle.forms_hloc h (fun hy' => hy ((pts_restr (𝒰.sat i)).2 hy')) hφ hφ.1 (c := fun _ => 1) (Eventually.of_forall fun _ => contMDiffAt_const))) ?_⟩
      filter_upwards [(down (𝒰.closed i) φ y).open_source.mem_nhds (isHolChart_down hφ).1] with z hz
      rw [vec_down hφ hz]
  · intro h
    refine ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
      rw [← hK]; exact (h i).1.anti y (fun hy' => hy ((pts_restr (𝒰.sat i)).1 hy')) v
    · obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
      exact (h i).1.zero y ((pts_restr (𝒰.sat i)).2 hy)
    · obtain ⟨i, x, rfl⟩ := 𝒰.exists_val x
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart (𝒰.val i x)
      refine ⟨φ, hφ, (end_down hφ (g := fun y => ξ y (X.ds φ y)) (g' := fun y => ξ (𝒰.val i y) ((𝒰.surf i).ds (down (𝒰.closed i) φ x) y)) fun y hy => ?_).1
        (EndBundle.forms_end (h i) ((pts_restr (𝒰.sat i)).2 hx) (isHolChart_down hφ))⟩
      rw [ds_down hφ hy]
    · obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart (𝒰.val i y)
      refine ⟨φ, hφ, hloc_part.1 (hloc_congr (EndBundle.forms_hloc (h i) (fun hy' => hy ((pts_restr (𝒰.sat i)).1 hy')) (isHolChart_down hφ) (isHolChart_down hφ).1 (c := fun _ => 1)
        (Eventually.of_forall fun _ => contMDiffAt_const)) ?_)⟩
      filter_upwards [(down (𝒰.closed i) φ y).open_source.mem_nhds (isHolChart_down hφ).1] with z hz
      rw [vec_down hφ hz]

end Partition

end EndSystem

end SFT
