import SFT.Orientation.FloorCarry
import SFT.Orientation.EmbeddingChange
import SFT.Building.NaturalPull

/-!
# The data of a floor along an isomorphism of surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4 and Lecture 11.1.

Let `e : X ≅ Y` be an isomorphism of surfaces and `(a, u) = (a' + c, u') ∘ e` with a locally constant `c`. The map `(a, u)` is written with an embedding `Φ` of the target, `(a', u')` with an embedding `Φ'`. All data for the operator of a floor on `Y` are composed with `e`:

* `DomainVar.pull`: the variations of the complex structure, `(e^* A)_y = (T_y e)⁻¹ ∘ A_{e(y)} ∘ T_y e`; `DomainVar.rot_pull`: the complex structure of the space of variations is the same;
* `PunctChoice.pullL`: the coordinates at the punctures; `FloorLevels.pull`: floors, anchors, trivial cylinders; `PointCon.pull`: points with constraints; `PointCon.conOr_pull`: the orientation of the constraints is the same.
* `tanG`: the linear maps `(r, TΦ v) ↦ (r, TΦ' v)` along the map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

/-! ## 1. Variations of the complex structure -/

section Var

variable {X Y : NodedSurface} (e : X.Iso Y)

theorem HolEmb.pullΩ_of_id {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} (r : HolEmb k k) (h : ∀ y, r.f y = y) (A : Omega01 k) : r.pullΩ A = A := Omega01.ext fun y v => by
  have hf : r.f = id := funext h
  have t : ∀ y v, tf r.f y v = v := fun y v => by
    rw [hf]; exact congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_id (I := 𝓘(ℝ, E2)) (x := y))
  refine r.tf_inj y ?_
  rw [r.tf_pullΩ, t, t, h]

/-- An isomorphism of surfaces as a holomorphic embedding. -/
abbrev isoHol : HolEmb X.j Y.j := HolEmb.ofDiffeo (g := e.φ) e.holo

/-- `T e ∘ e^* A = A ∘ T e`. -/
theorem D_pullΩ (A : Omega01 Y.j) (y : X.S) (v : E2) : e.D y (((isoHol e).pullΩ A).val y v) = A.val (e.φ y) (e.D y v) := (isoHol e).tf_pullΩ A y v

variable {Z' : Set Y.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem pullH_iso_bijective [Nonempty X.S] [Nonempty Y.S] (h1 : MapsTo (isoHol e).f (e.φ ⁻¹' Z') Z') :
    Bijective ((isoHol e).pullH (X := Y.conn) (X' := X.conn) (Z := Z') (Z' := e.φ ⁻¹' Z') h1) := by
  have h2 : MapsTo (isoHol e.symm).f Z' (e.φ ⁻¹' Z') := fun y hy => by
    change e.φ (e.φ.symm y) ∈ Z'; rwa [e.φ.apply_symm_apply]
  refine bijective_iff_has_inverse.2 ⟨(isoHol e.symm).pullH (X := X.conn) (X' := Y.conn) (Z := e.φ ⁻¹' Z') (Z' := Z') h2, fun a => ?_, fun a => ?_⟩
  · obtain ⟨A, rfl⟩ : ∃ A : Omega01 Y.j, General.H1.mk Y.j Z' A = a := Submodule.mkQ_surjective (imDbar Y.j Z') a
    refine congrArg (General.H1.mk Y.j Z') (((isoHol e).pullΩ_comp (isoHol e.symm) A).symm.trans (HolEmb.pullΩ_of_id _ (fun y => ?_) A))
    exact e.φ.apply_symm_apply y
  · obtain ⟨A, rfl⟩ : ∃ A : Omega01 X.j, General.H1.mk X.j (e.φ ⁻¹' Z') A = a := Submodule.mkQ_surjective (imDbar X.j (e.φ ⁻¹' Z')) a
    refine congrArg (General.H1.mk X.j (e.φ ⁻¹' Z')) (((isoHol e.symm).pullΩ_comp (isoHol e) A).symm.trans (HolEmb.pullΩ_of_id _ (fun y => ?_) A))
    exact e.φ.symm_apply_apply y

/-- **The variations `e^* A_v`.** -/
def DomainVar.pull [Nonempty X.S] [Nonempty Y.S] (𝒱' : DomainVar Y.j Z' V) : DomainVar X.j (e.φ ⁻¹' Z') V where
  A := ((isoHol e).pullΩ.restrictScalars ℝ) ∘ₗ 𝒱'.A
  off v x hx := by
    filter_upwards [e.φ.continuous.continuousAt.eventually (𝒱'.off v _ hx)] with y hy
    exact (isoHol e).pullΩ_eq_zero hy
  bij := (pullH_iso_bijective e (Z' := Z') fun _ h => h).comp 𝒱'.bij

variable [Nonempty X.S] [Nonempty Y.S] (𝒱' : DomainVar Y.j Z' V)

theorem DomainVar.pull_A (v : V) : (𝒱'.pull e).A v = (isoHol e).pullΩ (𝒱'.A v) := rfl

/-- **The complex structure of the space of variations is the same.** -/
theorem DomainVar.rot_pull (v : V) : (𝒱'.pull e).rot v = 𝒱'.rot v := (𝒱'.pull e).cls.injective (by
  let π := (isoHol e).pullH (X := Y.conn) (X' := X.conn) (Z := Z') (Z' := e.φ ⁻¹' Z') fun _ h => h
  have h1 : ∀ w, (𝒱'.pull e).cls w = π (𝒱'.cls w) := fun _ => rfl
  rw [DomainVar.cls_rot, h1, h1, DomainVar.cls_rot]
  exact (map_smul π Complex.I (𝒱'.cls v)).symm)

end Var

/-! ## 2. Coordinates, floors, points -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X Y : NodedSurface} {e : X.Iso Y} {W : EndSystem X} {W' : EndSystem Y} (hc : CompatOn e W W') {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {Φ : Q → ι → ℝ} {Φ' : Q → ι' → ℝ} (𝒜 : Ambient J Φ) (𝒜' : Ambient J Φ')
  {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y))

include hc hl ha hu in
/-- An end composed with `e`, for a shift which is locally constant. -/
theorem CylEndAt.pull_loc {x : X.S} (hx : x ∈ W.pts) {φ : OpenPartialHomeomorph Y.S ℂ} {A c₁ : ℝ} {q : ℝ → Q} (h : CylEndAt W' J.Jtilde a' u' (e.φ x) φ A c₁ q) : CylEndAt W J.Jtilde a u x (e.chart φ) A (c₁ + c x) q := by
  have h1 := h.pull (a := fun z => a' (e.φ z) + c x) (c₀ := c x) hc (fun _ _ => rfl) hu hx
  obtain ⟨s, hs⟩ := h1.hol.exists_polar_nhds (hl.eventually_eq x)
  obtain ⟨s', hs'⟩ := h1.hol.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  refine ⟨h1.hol, h1.smooth, h1.per, h1.eq, fun k m => (h1.a_cls k m).congr (s₁ := max s s') fun p hp => ?_, h1.u_cls⟩
  rw [ha _ (hs' p ((le_max_right _ _).trans hp)).2, show c (X.polar (e.chart φ) p) = c x from (hs p ((le_max_left _ _).trans hp)).2]

/-- The punctures of `X` and of `Y`. -/
def punctE : W.Γ ≃ W'.Γ := e.φ.toEquiv.subtypeEquiv hc.Γ

theorem punctE_val (x : W.Γ) : (punctE hc x).1 = e.φ x.1 := rfl

/-- **The coordinates at the punctures, composed with `e`.** -/
def PunctChoice.pullL (D₁ : PunctChoice W' J a' u') : PunctChoice W J a u := fun x =>
  { φ := e.chart (D₁ (punctE hc x)).φ
    A := (D₁ (punctE hc x)).A
    c := (D₁ (punctE hc x)).c + c x.1
    q := (D₁ (punctE hc x)).q
    end_ := (D₁ (punctE hc x)).end_.pull_loc hc hl ha hu (Or.inl x.2)
    χ := fun y => (D₁ (punctE hc x)).χ (e.φ y)
    smooth := (D₁ (punctE hc x)).smooth.comp e.φ.contMDiff
    supp := fun y hy => by
      have h1 : tsupport (fun y => (D₁ (punctE hc x)).χ (e.φ y)) ⊆ e.φ ⁻¹' tsupport (D₁ (punctE hc x)).χ := closure_minimal (fun z hz => subset_tsupport _ hz) ((isClosed_tsupport _).preimage e.φ.continuous)
      rw [e.chart_source]; exact (D₁ (punctE hc x)).supp (h1 hy)
    near := e.φ.continuous.continuousAt.eventually (D₁ (punctE hc x)).near
    off := fun x' hx' hne => e.φ.continuous.continuousAt.eventually ((D₁ (punctE hc x)).off _ ((hc.pts x').1 hx') fun h' => hne (e.φ.injective h')) }

variable {I : Type} [Fintype I]

/-- **Floors, anchors and trivial cylinders, composed with `e`.** -/
def FloorLevels.pull (𝓁' : FloorLevels W' I) : FloorLevels W I where
  fl y := 𝓁'.fl (e.φ y)
  clopen i := (𝓁'.clopen i).preimage e.φ.continuous
  pair x y hxy := 𝓁'.pair _ _ ((hc.D x y).1 hxy)
  Υ i := (𝓁'.Υ i).map e.φ.symm.toEquiv.toEmbedding
  nonempty i := (𝓁'.nonempty i).map
  floor i x hx := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact (congrArg 𝓁'.fl (e.φ.apply_symm_apply y)).trans (𝓁'.floor i y hy)
  off i x hx h1 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    have h2 := (hc.pts _).1 h1
    exact 𝓁'.off i y hy (by rwa [show e.φ (e.φ.symm.toEquiv.toEmbedding y) = y from e.φ.apply_symm_apply y] at h2)
  cyl := e.φ ⁻¹' 𝓁'.cyl
  cyl_clopen := 𝓁'.cyl_clopen.preimage e.φ.continuous
  cyl_pair x y hxy := 𝓁'.cyl_pair _ _ ((hc.D x y).1 hxy)
  cyl_anchor i x hx h1 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact 𝓁'.cyl_anchor i y hy (by rwa [mem_preimage, show e.φ (e.φ.symm.toEquiv.toEmbedding y) = y from e.φ.apply_symm_apply y] at h1)

/-- The levels of two sections with the same `ℝ`-components. -/
theorem FloorLevels.lvl_pull (𝓁' : FloorLevels W' I) {ξ : X.S → ℝ × (ι → ℝ)} {ξ' : Y.S → ℝ × (ι' → ℝ)} (h : ∀ y ∉ W.pts, (ξ' (e.φ y)).1 = (ξ y).1) (i : I) : 𝓁'.lvl ξ' i = (𝓁'.pull hc).lvl ξ i := by
  change _ * _ = (((𝓁'.Υ i).map e.φ.symm.toEquiv.toEmbedding).card : ℝ)⁻¹ * ∑ x ∈ (𝓁'.Υ i).map e.φ.symm.toEquiv.toEmbedding, (ξ x).1
  rw [Finset.card_map, Finset.sum_map]
  refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
  have e1 : e.φ (e.φ.symm y) = y := e.φ.apply_symm_apply y
  have h1 := h (e.φ.symm y) fun h1 => 𝓁'.off i y hy (by rw [← e1]; exact (hc.pts _).1 h1)
  rw [e1] at h1
  exact h1

/-! ## 3. The change of the embedding -/

variable (e u') in
/-- **The linear maps `(r, TΦ v) ↦ (r, TΦ' v)`** along the map. -/
def tanG (y : X.S) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι' → ℝ) := tanChange 𝒜 𝒜' (Φ (u' (e.φ y))) ∘L 𝒜.aP (Φ (u' (e.φ y)))

theorem tanG_apply' (y : X.S) (r : ℝ) (v : E) : tanG e 𝒜 𝒜' u' y (r, tanMap E Φ (u' (e.φ y)) v) = (r, tanMap E Φ' (u' (e.φ y)) v) :=
  (congrArg (tanChange 𝒜 𝒜' (Φ (u' (e.φ y)))) (aP_tan 𝒜 _ r v)).trans (tanChange_apply 𝒜 𝒜' _ _ _)

include hu in
theorem tanG_apply {y : X.S} (hy : y ∉ W.pts) (r : ℝ) (v : E) : tanG e 𝒜 𝒜' u' y (r, tanMap E Φ (u y) v) = (r, tanMap E Φ' (u y) v) := by
  rw [hu y hy]; exact tanG_apply' 𝒜 𝒜' y r v

theorem tanG_one (y : X.S) (r : ℝ) : tanG e 𝒜 𝒜' u' y (r, 0) = (r, 0) := by
  have h2 := tanG_apply' (e := e) (u' := u') 𝒜 𝒜' y r 0
  rwa [map_zero, map_zero] at h2

include hu in
/-- On the fibres of the bundle it does not change the `ℝ`-component. -/
theorem tanG_fst {y : X.S} (hy : y ∉ W.pts) {w : ℝ × (ι → ℝ)} (hw : 𝒜.aP (Φ (u y)) w = w) : (tanG e 𝒜 𝒜' u' y w).1 = w.1 := by
  obtain ⟨v, hv⟩ := exists_aP 𝒜 (u y) w
  rw [hw] at hv
  rw [hv, tanG_apply 𝒜 𝒜' hu hy]

include 𝒜 in
/-- The differential of a map in the ambient space. -/
theorem d_ambMap_tan {y : X.S} (h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y) (h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y) (v : E2) :
    X.d (ambMap Φ a u) y v = ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y : E2 →L[ℝ] ℝ) v, tanMap E Φ (u y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v)) := by
  have k1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ι → ℝ) (fun y => Φ (u y)) y (tanMap E Φ (u y) ∘L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E)) := ((𝒜.emb.contMDiff (u y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y h2.hasMFDerivAt
  have k2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (ambMap Φ a u) y := h1.prodMk_space k1.mdifferentiableAt
  have k3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ) ∘L X.d (ambMap Φ a u) y) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × (ι → ℝ))) (g := Prod.fst) y (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).hasFDerivAt.hasMFDerivAt k2.hasMFDerivAt
  have k4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ι → ℝ) (fun y => Φ (u y)) y (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ) ∘L X.d (ambMap Φ a u) y) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × (ι → ℝ))) (g := Prod.snd) y (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).hasFDerivAt.hasMFDerivAt k2.hasMFDerivAt
  exact Prod.ext (congrArg (fun L : E2 →L[ℝ] ℝ => L v) (k3.mfderiv.symm.trans h1.hasMFDerivAt.mfderiv)) (congrArg (fun L : E2 →L[ℝ] ι → ℝ => L v) (k4.mfderiv.symm.trans k1.mfderiv))

include hl ha hu in
/-- **The differentials of the two maps**: `T(a', u') ∘ Te = g ∘ T(a, u)`. -/
theorem tanG_d (h' : W'.IsSmoothCylMap J.Jtilde a' u') {y : X.S} (hy : y ∉ W.pts) (hy' : e.φ y ∉ W'.pts) (v : E2) : tanG e 𝒜 𝒜' u' y (X.d (ambMap Φ a u) y v) = Y.d (ambMap Φ' a' u') (e.φ y) (e.D y v) := by
  have da := (h'.smooth _ hy').1.mdifferentiableAt (by simp)
  have du := (h'.smooth _ hy').2.mdifferentiableAt (by simp)
  have ea : a =ᶠ[𝓝 y] fun z => a' (e.φ z) + c y := by
    filter_upwards [EndSystem.eventually_notMem hy, hl.eventually_eq y] with z hz hz'
    rw [ha z hz, hz']
  have eu : u =ᶠ[𝓝 y] fun z => u' (e.φ z) := (EndSystem.eventually_notMem hy).mono fun z hz => hu z hz
  have k0 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun z => a' (e.φ z)) y ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a' (e.φ y) : E2 →L[ℝ] ℝ) ∘L e.D y) := da.hasMFDerivAt.comp y (e.mdiff y).hasMFDerivAt
  have k1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a' (e.φ y) : E2 →L[ℝ] ℝ) ∘L e.D y) := by
    have k3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun z => a' (e.φ z) + c y) y ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a' (e.φ y) : E2 →L[ℝ] ℝ) ∘L e.D y) := ⟨k0.1.add continuousAt_const, k0.2.add_const _⟩
    exact k3.congr_of_eventuallyEq ea
  have k2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u' (e.φ y) : E2 →L[ℝ] E) ∘L e.D y) := (du.hasMFDerivAt.comp y (e.mdiff y).hasMFDerivAt).congr_of_eventuallyEq eu
  refine (congrArg _ (d_ambMap_tan 𝒜 k1.mdifferentiableAt k2.mdifferentiableAt v)).trans ((tanG_apply 𝒜 𝒜' hu hy _ _).trans ?_)
  rw [d_ambMap_tan 𝒜' da du, k1.mfderiv, k2.mfderiv, hu y hy]
  rfl

/-! ## 4. Points with constraints -/

variable {𝓁' : FloorLevels W' I} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)]

include hc in
theorem symm_notMem {y : Y.S} (hy : y ∉ W'.pts) : e.φ.symm y ∉ W.pts := fun h1 => hy (by
  have h2 := (hc.pts _).1 h1
  rwa [e.φ.apply_symm_apply] at h2)

variable (u') in
/-- **The points with constraints, composed with `e`**, with the linear maps `L_p ∘ g`. -/
def PointCon.pull (𝒦' : PointCon 𝓁' ι' P N) : PointCon (𝓁'.pull hc) ι P N where
  pt p := e.φ.symm (𝒦'.pt p)
  inj := e.φ.symm.injective.comp 𝒦'.inj
  off p := symm_notMem hc (𝒦'.off p)
  anchor p i h1 := by
    obtain ⟨y, hy, h2⟩ := Finset.mem_map.1 h1
    exact 𝒦'.anchor p i (e.φ.symm.injective h2 ▸ hy)
  L p := 𝒦'.L p ∘L tanG e 𝒜 𝒜' u' (e.φ.symm (𝒦'.pt p))
  inv p hp := by
    change 𝒦'.L p (tanG e 𝒜 𝒜' u' (e.φ.symm (𝒦'.pt p)) (1, 0)) = 0
    rw [tanG_one]
    exact 𝒦'.inv p fun h1 => hp (by
      change e.φ (e.φ.symm (𝒦'.pt p)) ∈ 𝓁'.cyl
      rwa [e.φ.apply_symm_apply])

variable (e) in
/-- `T_y e` as an isomorphism. -/
def isoD (y : X.S) : E2 ≃L[ℝ] E2 := ContinuousLinearEquiv.equivOfInverse (e.D y) (e.symm.D (e.φ y)) (e.D_symm_apply y) (e.D_apply_symm y)

variable [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦' : PointCon 𝓁' ι' P N)

include hl ha hu in
theorem PointCon.tan_pull (h' : W'.IsSmoothCylMap J.Jtilde a' u') (p : P) (v : E2) : (𝒦'.pull hc 𝒜 𝒜' u').tan Φ a u p v = 𝒦'.tan Φ' a' u' p (e.D (e.φ.symm (𝒦'.pt p)) v) := by
  have e1 : e.φ (e.φ.symm (𝒦'.pt p)) = 𝒦'.pt p := e.φ.apply_symm_apply _
  have h1 := tanG_d 𝒜 𝒜' hl ha hu h' (symm_notMem hc (𝒦'.off p)) (by rw [e1]; exact 𝒦'.off p) v
  refine (congrArg (𝒦'.L p) h1).trans ?_
  change 𝒦'.L p (Y.d (ambMap Φ' a' u') (e.φ (e.φ.symm (𝒦'.pt p))) _) = 𝒦'.L p (Y.d (ambMap Φ' a' u') (𝒦'.pt p) _)
  rw [e1]

include hl ha hu in
theorem PointCon.isTransversal_pull (h' : W'.IsSmoothCylMap J.Jtilde a' u') (ht' : 𝒦'.IsTransversal Φ' a' u') : (𝒦'.pull hc 𝒜 𝒜' u').IsTransversal Φ a u := fun p => by
  have h1 : ⇑((𝒦'.pull hc 𝒜 𝒜' u').tan Φ a u p) = 𝒦'.tan Φ' a' u' p ∘ isoD e (e.φ.symm (𝒦'.pt p)) := funext fun v => 𝒦'.tan_pull hc 𝒜 𝒜' hl ha hu h' p v
  rw [h1]; exact (ht' p).comp (isoD e _).bijective

include hl ha hu in
/-- **The orientation of the constraints is the same.** -/
theorem PointCon.conOr_pull (h' : W'.IsSmoothCylMap J.Jtilde a' u') (ht' : 𝒦'.IsTransversal Φ' a' u') (ht : (𝒦'.pull hc 𝒜 𝒜' u').IsTransversal Φ a u) : (𝒦'.pull hc 𝒜 𝒜' u').conOr ht = 𝒦'.conOr ht' := by
  let T : (P → E2) ≃L[ℝ] (P → E2) := ContinuousLinearEquiv.piCongrRight fun p => isoD e (e.φ.symm (𝒦'.pt p))
  have hT : ∀ v, T (tanRot (𝒦'.pull hc 𝒜 𝒜' u').pt v) = tanRot 𝒦'.pt (T v) := fun v => funext fun p => by
    have e1 : e.φ (e.φ.symm (𝒦'.pt p)) = 𝒦'.pt p := e.φ.apply_symm_apply _
    refine (e.D_J (e.φ.symm (𝒦'.pt p)) (v p)).trans ?_
    rw [e1]; rfl
  rw [PointCon.conOr, PointCon.conOr, ← conjOr_vcx (tanRot_sq (𝒦'.pull hc 𝒜 𝒜' u').pt) (tanRot_sq 𝒦'.pt) T hT (zK_equiv T),
    conjOr_conjOr_congr (zK_equiv T) (zK_equiv (𝒦'.tanE ht')) (zK_equiv ((𝒦'.pull hc 𝒜 𝒜' u').tanE ht)) (fun v => funext fun p => ?_) (fun _ => rfl)]
  exact (𝒦'.tan_pull hc 𝒜 𝒜' hl ha hu h' p (v p)).symm

end SFT
