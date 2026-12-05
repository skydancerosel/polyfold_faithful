import GWMemoir.Skeleton
import GWMemoir.Witnesses

/-!
# The flat torus `Q = E / Λ` as a target of stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1 (p. 2): the target is
a closed symplectic manifold `(Q, ω)` of dimension `2n` with a compatible almost complex structure
`J`.  This file builds the flat torus `T^{2n} = E / Λ` as a manifold the memoir's target structures
(`SymplecticForm`, `AlmostComplexStructure`, `IsCompatible`, `GWMemoir.Skeleton`) accept: `E` a
finite-dimensional inner product space, `Λ` a subgroup whose nonzero vectors have norm at least
`1`, the constant structures `J₀` (`J₀² = -1`, skew-adjoint) and `ω₀(v, w) = ⟪J₀ v, w⟫`.

## What is formalized

* `TorusLattice E`, the quotient `TorusQ L = E ⧸ Λ`, the projection `torusPi`, its local inverses on
  balls of radius `1/4` (`torusSec`), the charts `torusChart` and the instances
  `ChartedSpace E (TorusQ L)` and `IsManifold 𝓘(ℝ, E) ∞ (TorusQ L)`: every transition map is a
  translation (`torus_trans_eq`), every tangent coordinate change is the identity (`torus_tcc`).
* `torusJ`: the constant almost complex structure; `torusOmega`: the constant symplectic form
  (smooth, antisymmetric, non-degenerate, closed); `torus_isCompatible`.
* The witness for every `n`: `E = ℝ^{Fin n × Fin 2}` with the integer lattice and
  `J₀(x, y) = (-y, x)` (`stdLattice`, `stdJ`), `finrank = 2n`, and the constant maps
  `S² → T^{2n}` as stable maps (`stdTorusConst`).

## Readings

* The maps `S² → T^{2n}` near the constants that are not constant (`π ∘ (c + ξ)`, `ξ` of class
  `H^{3,δ}`) are not built here as `StableMap`s: this needs the local `H³` class of `c + ξ` at the
  points of `sphere3` and the identification of the area of `π ∘ f` with that of `f : S² → E`
  (the charts of `T^{2n}` are translations, `torus_trans_eq`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A lattice-type subgroup of `E` whose nonzero vectors have norm at least `1`. -/
structure TorusLattice (E : Type) [NormedAddCommGroup E] where
  Λ : AddSubgroup E
  sep : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖

variable (L : TorusLattice E)

/-- **The torus `Q = E / Λ`.** -/
def TorusQ (L : TorusLattice E) : Type := E ⧸ L.Λ

instance : TopologicalSpace (TorusQ L) := inferInstanceAs (TopologicalSpace (E ⧸ L.Λ))
instance : AddCommGroup (TorusQ L) := inferInstanceAs (AddCommGroup (E ⧸ L.Λ))

/-- The projection `π : E → Q`. -/
def torusPi : E →+ TorusQ L := QuotientAddGroup.mk' L.Λ

lemma torus_continuous_pi : Continuous (torusPi L) := continuous_quot_mk

lemma torus_isOpenMap_pi : IsOpenMap (torusPi L) := QuotientAddGroup.isOpenMap_coe

lemma torus_pi_surjective : Surjective (torusPi L) := QuotientAddGroup.mk'_surjective _

lemma torus_pi_eq_zero_iff (v : E) : torusPi L v = 0 ↔ v ∈ L.Λ :=
  QuotientAddGroup.eq_zero_iff v

/-- Two lifts of the same point at distance less than one are equal. -/
lemma torus_eq_of_close {v w : E} (h : torusPi L v = torusPi L w) (hd : ‖v - w‖ < 1) : v = w := by
  by_contra hne
  have h0 : v - w ∈ L.Λ := by rw [← torus_pi_eq_zero_iff, map_sub, h, sub_self]
  exact absurd (L.sep _ h0 (sub_ne_zero.2 hne)) (not_le.2 hd)

/-- A chosen lift of a point of `Q`. -/
def torusLift (x : TorusQ L) : E := (torus_pi_surjective L x).choose

lemma torus_pi_lift (x : TorusQ L) : torusPi L (torusLift L x) = x :=
  (torus_pi_surjective L x).choose_spec

/-- The ball of radius `1/4` about the lift of `x`. -/
def torusB (x : TorusQ L) : Set E := Metric.ball (torusLift L x) (1 / 4)

lemma torus_close {x : TorusQ L} {v w : E} (hv : v ∈ torusB L x) (hw : w ∈ torusB L x) :
    ‖v - w‖ < 1 / 2 := by
  have h1 : dist v (torusLift L x) < 1 / 4 := hv
  have h2 : dist w (torusLift L x) < 1 / 4 := hw
  have := dist_triangle_right v w (torusLift L x)
  rw [← dist_eq_norm]
  linarith

lemma torus_injOn (x : TorusQ L) : InjOn (torusPi L) (torusB L x) :=
  fun _ hv _ hw h => torus_eq_of_close L h (by linarith [torus_close L hv hw])

/-- **The local inverse of `π`** on the ball about the lift of `x`. -/
def torusSec (x : TorusQ L) : OpenPartialHomeomorph E (TorusQ L) :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((torus_injOn L x).toPartialEquiv (torusPi L) (torusB L x))
    (torus_continuous_pi L).continuousOn (torus_isOpenMap_pi L) Metric.isOpen_ball

/-- **The chart at `x`**: the local inverse of `π`. -/
def torusChart (x : TorusQ L) : OpenPartialHomeomorph (TorusQ L) E := (torusSec L x).symm

lemma torus_lift_mem (x : TorusQ L) : torusLift L x ∈ torusB L x :=
  Metric.mem_ball_self (by norm_num)

lemma torus_mem_chart_source (x : TorusQ L) : x ∈ (torusChart L x).source :=
  ⟨_, torus_lift_mem L x, torus_pi_lift L x⟩

instance : ChartedSpace E (TorusQ L) where
  atlas := range (torusChart L)
  chartAt := torusChart L
  mem_chart_source := torus_mem_chart_source L
  chart_mem_atlas x := mem_range_self x

lemma torus_chartAt (x : TorusQ L) : chartAt E x = torusChart L x := rfl

lemma torus_chart_target (x : TorusQ L) : (torusChart L x).target = torusB L x := rfl

lemma torus_chart_symm_apply (x : TorusQ L) (w : E) : (torusChart L x).symm w = torusPi L w := rfl

/-- On the source of the chart at `x`, the chart is a lift in the ball. -/
lemma torus_chart_spec (x y : TorusQ L) (hy : y ∈ (torusChart L x).source) :
    torusChart L x y ∈ torusB L x ∧ torusPi L (torusChart L x y) = y :=
  ⟨(torusChart L x).map_source hy, (torusChart L x).left_inv hy⟩

/-- **Every transition map of `Q` is a translation** on its domain. -/
theorem torus_trans_eq (x y : TorusQ L) :
    ∃ k : E, ∀ w ∈ ((torusChart L x).symm ≫ₕ torusChart L y).source,
      ((torusChart L x).symm ≫ₕ torusChart L y) w = w + k := by
  by_cases hne : ∃ w₀ ∈ ((torusChart L x).symm ≫ₕ torusChart L y).source, True
  · obtain ⟨w₀, hw₀, -⟩ := hne
    refine ⟨torusChart L y (torusPi L w₀) - w₀, fun w hw => ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw hw₀
    change torusChart L y (torusPi L w) = w + (torusChart L y (torusPi L w₀) - w₀)
    obtain ⟨k1, e1⟩ := torus_chart_spec L y _ hw.2
    obtain ⟨k0, e0⟩ := torus_chart_spec L y _ hw₀.2
    simp only [torus_chart_symm_apply] at e1 e0 k1 k0
    have hz := torus_close L (x := x) hw.1 hw₀.1
    have hk := torus_close L k1 k0
    have key : torusChart L y (torusPi L w) - w = torusChart L y (torusPi L w₀) - w₀ := by
      refine torus_eq_of_close L ?_ ?_
      · rw [map_sub, map_sub, e1, e0, sub_self, sub_self]
      · have : torusChart L y (torusPi L w) - w - (torusChart L y (torusPi L w₀) - w₀) =
            (torusChart L y (torusPi L w) - torusChart L y (torusPi L w₀)) - (w - w₀) := by abel
        rw [this]
        calc _ ≤ ‖torusChart L y (torusPi L w) - torusChart L y (torusPi L w₀)‖ + ‖w - w₀‖ :=
              norm_sub_le _ _
          _ < 1 := by linarith
    rw [← key]; abel
  · exact ⟨0, fun w hw => absurd ⟨w, hw, trivial⟩ hne⟩

lemma torus_contDiffOn_trans (x y : TorusQ L) :
    ContDiffOn ℝ ∞ ((torusChart L x).symm ≫ₕ torusChart L y)
      ((torusChart L x).symm ≫ₕ torusChart L y).source := by
  obtain ⟨k, hk⟩ := torus_trans_eq L x y
  exact (contDiff_id.add contDiff_const).contDiffOn.congr fun w hw => hk w hw

/-- **`Q` is a smooth manifold.** -/
instance : IsManifold 𝓘(ℝ, E) ∞ (TorusQ L) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ (TorusQ L) ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, Function.id_comp, Function.comp_id]
  exact torus_contDiffOn_trans L x y

lemma torus_extChart (x : TorusQ L) : ⇑(extChartAt 𝓘(ℝ, E) x) = torusChart L x := by
  rw [extChartAt_coe]; rfl

lemma torus_extChart_symm (x : TorusQ L) :
    ⇑(extChartAt 𝓘(ℝ, E) x).symm = (torusChart L x).symm := by
  rw [extChartAt_coe_symm]; rfl

lemma torus_extChart_target (x : TorusQ L) :
    (extChartAt 𝓘(ℝ, E) x).target = torusB L x := by
  rw [extChartAt_target]; simp [torus_chartAt, torus_chart_target]

/-- **The tangent coordinate changes of `Q` are the identity.** -/
lemma torus_tcc {x y z : TorusQ L} (hx : z ∈ (chartAt E x).source)
    (hy : z ∈ (chartAt E y).source) :
    tangentCoordChange 𝓘(ℝ, E) x y z = ContinuousLinearMap.id ℝ E := by
  rw [tangentCoordChange_def, torus_extChart, torus_extChart, torus_extChart_symm]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [torus_chartAt] at hx hy
  obtain ⟨k, hk⟩ := torus_trans_eq L x y
  have hmem : torusChart L x z ∈ ((torusChart L x).symm ≫ₕ torusChart L y).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨(torusChart L x).map_source hx, ?_⟩
    rw [mem_preimage, (torusChart L x).left_inv hx]
    exact hy
  have hev : (⇑(torusChart L y) ∘ ⇑(torusChart L x).symm) =ᶠ[𝓝 (torusChart L x z)]
      fun w => w + k := by
    filter_upwards [((torusChart L x).symm ≫ₕ torusChart L y).open_source.mem_nhds hmem]
      with w hw
    exact hk w hw
  rw [((hasFDerivAt_id _).add_const k).congr_of_eventuallyEq hev |>.fderiv]

/-! ### The constant structures -/

variable {J₀ : E →L[ℝ] E}

/-- **The constant almost complex structure `J₀` of `Q`.** -/
def torusJ (J₀ : E →L[ℝ] E) (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) :
    AlmostComplexStructure E (TorusQ L) where
  J _ := J₀
  sq _ := hsq
  smooth x₀ := by
    refine (contMDiffAt_const (c := J₀)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with x hx
    rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) id id _ hx hx]
    change tangentCoordChange 𝓘(ℝ, E) x x₀ x ∘L J₀ ∘L tangentCoordChange 𝓘(ℝ, E) x₀ x x = J₀
    rw [torus_tcc L (mem_chart_source E x) hx, torus_tcc L hx (mem_chart_source E x)]
    rfl

/-- The constant form `ω₀(v, w) = ⟪J₀ v, w⟫`. -/
def omega0 (J₀ : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ (E := E)).comp J₀

lemma omega0_apply (v w : E) : omega0 J₀ v w = inner ℝ (J₀ v) w := rfl

/-- The constant form read in the chart at `x₀` is `ω₀` on the chart's target. -/
lemma torus_inChart (x₀ : TorusQ L) (J₀ : E →L[ℝ] E) :
    EqOn (inChart (fun _ : TorusQ L => omega0 J₀) x₀) (fun _ => omega0 J₀)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
  intro y hy
  have hs : (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source := by
    rw [← extChartAt_source 𝓘(ℝ, E)]; exact (extChartAt 𝓘(ℝ, E) x₀).map_target hy
  simp only [inChart]
  rw [torus_tcc L hs (mem_chart_source E _)]
  rfl

/-- **The constant symplectic form `ω₀` of `Q`** (flat: closed since constant in every chart). -/
def torusOmega (J₀ : E →L[ℝ] E) (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) : SymplecticForm E (TorusQ L) where
  form _ := omega0 J₀
  antisymm _ v w := by
    rw [omega0_apply, omega0_apply, hskew, real_inner_comm]
  nondeg _ v hv := by
    have h := hv (J₀ v)
    rw [omega0_apply, real_inner_self_eq_norm_sq] at h
    have hJ : J₀ v = 0 := by
      have : ‖J₀ v‖ = 0 := by nlinarith [norm_nonneg (J₀ v)]
      exact norm_eq_zero.1 this
    have := congrArg (fun f : E →L[ℝ] E => f v) hsq
    simp only [ContinuousLinearMap.comp_apply, hJ, map_zero] at this
    simpa using this.symm
  smooth x₀ := contDiffOn_const.congr (torus_inChart L x₀ J₀)
  closed x₀ y hy a b c := by
    have hev : inChart (fun _ : TorusQ L => omega0 J₀) x₀ =ᶠ[𝓝 y] fun _ => omega0 J₀ := by
      filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀).mem_nhds hy] with z hz
      exact torus_inChart L x₀ J₀ hz
    rw [hev.fderiv_eq]
    simp

/-- **`J₀` is `ω₀`-compatible** (memoir §1.1): `ω₀(J₀·, J₀·) = ω₀` and
`ω₀(v, J₀ v) = ‖J₀ v‖² > 0`. -/
theorem torus_isCompatible (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) :
    IsCompatible (torusOmega L J₀ hsq hskew) (torusJ L J₀ hsq) := by
  have hJJ : ∀ v, J₀ (J₀ v) = -v := fun v => by
    have := congrArg (fun f : E →L[ℝ] E => f v) hsq
    simpa using this
  refine ⟨fun _ v w => ?_, fun _ v hv => ?_⟩
  · change inner ℝ (J₀ (J₀ v)) (J₀ w) = inner ℝ (J₀ v) w
    rw [hJJ, inner_neg_left, hskew]
  · change 0 < inner ℝ (J₀ v) (J₀ v)
    rw [real_inner_self_eq_norm_sq]
    have hJ : J₀ v ≠ 0 := fun h => hv (by
      have := hJJ v; rw [h, map_zero] at this; exact neg_eq_zero.1 this.symm)
    have := norm_pos_iff.2 hJ
    positivity

/-! ### The witness: `ℝ^{2n}` with the integer lattice and `J₀(x, y) = (-y, x)` -/

section Std

variable (n : ℕ)

/-- `ℝ^{2n} = ℝ^{Fin n × Fin 2}`, the pairs `(x_k, y_k)`. -/
abbrev StdE := EuclideanSpace ℝ (Fin n × Fin 2)

/-- **The integer lattice of `ℝ^{2n}`**: nonzero vectors have a nonzero integer coordinate,
hence norm at least `1`. -/
def stdLattice : TorusLattice (StdE n) where
  Λ :=
    { carrier := {v | ∀ p, ∃ z : ℤ, v p = z}
      add_mem' := fun {a b} ha hb p => by
        obtain ⟨z, hz⟩ := ha p
        obtain ⟨z', hz'⟩ := hb p
        exact ⟨z + z', by simp [hz, hz']⟩
      zero_mem' := fun p => ⟨0, by simp⟩
      neg_mem' := fun {a} ha p => by
        obtain ⟨z, hz⟩ := ha p
        exact ⟨-z, by simp [hz]⟩ }
  sep v hv h0 := by
    obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
      by_contra h
      push Not at h
      exact h0 (PiLp.ext fun p => by simp [h p])
    obtain ⟨z, hz⟩ := hv p
    have hz0 : z ≠ 0 := by rintro rfl; exact hp (by simp [hz])
    have h1 : (1 : ℝ) ≤ ‖v p‖ := by
      rw [hz, Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hz0
    exact h1.trans (PiLp.norm_apply_le v p)

/-- The function `J₀(x, y) = (-y, x)` on coordinates. -/
def stdJfun (v : StdE n) : StdE n :=
  WithLp.toLp 2 fun p => if p.2 = 0 then -v (p.1, 1) else v (p.1, 0)

lemma stdJfun_apply (v : StdE n) (p : Fin n × Fin 2) :
    stdJfun n v p = if p.2 = 0 then -v (p.1, 1) else v (p.1, 0) := rfl

/-- **The standard complex structure `J₀(x, y) = (-y, x)` of `ℝ^{2n}`.** -/
def stdJ : StdE n →L[ℝ] StdE n :=
  LinearMap.toContinuousLinearMap
    { toFun := stdJfun n
      map_add' := fun v w => by
        ext p; simp only [stdJfun_apply, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun a v => by
        ext p; simp only [stdJfun_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

lemma stdJ_apply (v : StdE n) (p : Fin n × Fin 2) :
    stdJ n v p = if p.2 = 0 then -v (p.1, 1) else v (p.1, 0) := rfl

theorem stdJ_sq : (stdJ n).comp (stdJ n) = -ContinuousLinearMap.id ℝ (StdE n) := by
  ext v ⟨k, i⟩
  fin_cases i <;> simp [stdJ_apply]

theorem stdJ_skew (v w : StdE n) :
    inner ℝ (stdJ n v) w = -inner ℝ v (stdJ n w) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, stdJ_apply,
    RCLike.inner_apply, conj_trivial]
  simp only [Fin.isValue, if_true, one_ne_zero, if_false]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `ℝ^{Fin n × Fin 2}` has dimension `2n`. -/
theorem finrank_stdE : Module.finrank ℝ (StdE n) = 2 * n := by
  simp [mul_comm]

/-- **The flat torus `T^{2n}`.** -/
abbrev StdTorus := TorusQ (stdLattice n)

/-- The constant `J₀` on `T^{2n}`. -/
abbrev stdTorusJ : AlmostComplexStructure (StdE n) (StdTorus n) :=
  torusJ (stdLattice n) (stdJ n) (stdJ_sq n)

/-- The flat symplectic form on `T^{2n}`. -/
abbrev stdTorusOmega : SymplecticForm (StdE n) (StdTorus n) :=
  torusOmega (stdLattice n) (stdJ n) (stdJ_sq n) (stdJ_skew n)

/-- **`T^{2n}` with the flat `ω₀` and the constant compatible `J₀`** (memoir §1.1). -/
theorem stdTorus_isCompatible : IsCompatible (stdTorusOmega n) (stdTorusJ n) :=
  torus_isCompatible (stdLattice n) (stdJ_sq n) (stdJ_skew n)

/-- **The constant maps `S² → T^{2n}` with three marked points are stable maps** (memoir
Definition 1.4) for the flat `ω₀`: the target is accepted by `StableMap`. -/
def stdTorusConst (q : StdTorus n) (k : ℕ) (δ : ℝ) : StableMap (stdTorusOmega n) 3 k δ :=
  constStableMap (stdTorusOmega n) q k δ

end Std

end GWMemoir
