import GWMemoir.GwIsoPairShape

/-!
# The torus `ℂ / (iℤ + τℤ)` for every shape `τ` with `Re τ > 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.2, 1.3
(pp. 3–4) and §2.1 (pp. 13–14): the smooth stable noded Riemann surfaces of genus `1` with one
marked point.  `GWMemoir.GwIsoTorusModel` treats the lattices `iℤ + (L + iϑ)ℤ` with `L ≥ 1`; here
`τ = L + iϑ` is arbitrary with `L > 0`.

**Conventions.**  A shape is `τ ∈ ℂ` with `Re τ > 0` (`G1ybSh`); the lattice is
`Λ_τ = iℤ + τℤ`.  The torus `T_τ = ℂ / Λ_τ` is the set `S¹ × S¹` for every `τ` (`G1ybTor`), with
the projection `π_τ(x τ + y i) = ([x], [y])` (`g1yb_pi`, `g1yb_pi_xy`).

* **`g1yb_pi_eq_zero_iff`**: the kernel of `π_τ` is `Λ_τ`; `g1yb_le_norm`: its nonzero vectors
  have norm at least `m(τ) = min(1, Re τ)`.
* **Charts**: at `x ∈ T_τ`, the inverse of `π_τ` on the ball of radius `m(τ)/4` about a lift of
  `x`; all transition maps are translations (`g1yb_trans_eq`); the complex structure `g1yb_j` is
  multiplication by `i` in the charts.
* `G1ybCov M π`: `π : ℂ → M` is smooth and onto, has derivative `1` in the charts, and has smooth
  local sections.  It holds for `π_τ` (**`g1yb_cov`**) and for the model of
  `GWMemoir.GwIsoTorusModel` (`g1yb_covP`).  **`G1ybCov.contMDiff_of`**,
  **`G1ybCov.mfderiv_of`**: a map induced by `ζ ↦ c ζ` between two such surfaces is smooth, with
  derivative multiplication by `c`.
* **`g1yb_surf τ`**: `(T_τ, j, 0)` as a noded Riemann surface with one marked point and no nodal
  pairs; `g1yb_surf_not_unstable`: its component is stable.
* **`g1yb_isoP`**, `g1yb_isoP_apply`: for `L ≥ 1` the identity of `S¹ × S¹` is a biholomorphism
  between the existing model and `T_τ`; **`g1yb_isoSa`**: `Φ_a : S_a → T_{τ(a)}` is an isomorphism
  of noded Riemann surfaces, `τ(a) = R(a) + 2 + iϑ(a)`; **`g1yb_isoO`**: `Φ_a` is an isomorphism of
  `(S_a, j_P)` with `T_τ`, `τ` the shape of `P`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Shapes, the torus and its projection -/

/-- **The shapes**: `τ ∈ ℂ` with `Re τ > 0`. -/
@[ext] structure G1ybSh where
  /-- The complex number `τ`. -/
  val : ℂ
  re_pos : 0 < val.re

instance : TopologicalSpace G1ybSh := TopologicalSpace.induced G1ybSh.val inferInstance

lemma g1yb_val_injective : Injective G1ybSh.val := fun _ _ h => G1ybSh.ext h

lemma g1yb_isOpen_half : IsOpen {τ : ℂ | 0 < τ.re} :=
  isOpen_lt continuous_const Complex.continuous_re

lemma g1yb_isOpenEmbedding_val : Topology.IsOpenEmbedding G1ybSh.val where
  toIsEmbedding := g1yb_val_injective.isEmbedding_induced
  isOpen_range := by
    have : range G1ybSh.val = {τ : ℂ | 0 < τ.re} :=
      Set.ext fun z => ⟨fun ⟨τ, h⟩ => h ▸ τ.re_pos, fun h => ⟨⟨z, h⟩, rfl⟩⟩
    rw [this]
    exact g1yb_isOpen_half

@[fun_prop]
lemma g1yb_continuous_val : Continuous G1ybSh.val := g1yb_isOpenEmbedding_val.continuous

instance : T2Space G1ybSh := g1yb_isOpenEmbedding_val.isEmbedding.t2Space
instance : SecondCountableTopology G1ybSh :=
  g1yb_isOpenEmbedding_val.isEmbedding.secondCountableTopology
instance : LocallyCompactSpace G1ybSh := g1yb_isOpenEmbedding_val.locallyCompactSpace

/-- The shape of the model torus of parameters `(L, ϑ)`, `L ≥ 1`: `τ = L + iϑ`. -/
def g1yb_ofP (P : GwIsoTP) : G1ybSh := ⟨⟨P.L, P.ϑ⟩, gwIsoT_L_pos P⟩

/-- **The torus `T_τ = ℂ / (iℤ + τℤ)`**, as the type `S¹ × S¹`. -/
def G1ybTor (_τ : G1ybSh) : Type := UnitAddCircle × UnitAddCircle

variable (τ : G1ybSh)

instance : TopologicalSpace (G1ybTor τ) :=
  inferInstanceAs (TopologicalSpace (UnitAddCircle × UnitAddCircle))
instance : AddCommGroup (G1ybTor τ) :=
  inferInstanceAs (AddCommGroup (UnitAddCircle × UnitAddCircle))
instance : T2Space (G1ybTor τ) := inferInstanceAs (T2Space (UnitAddCircle × UnitAddCircle))
instance : CompactSpace (G1ybTor τ) :=
  inferInstanceAs (CompactSpace (UnitAddCircle × UnitAddCircle))
instance : IsTopologicalAddGroup (G1ybTor τ) :=
  inferInstanceAs (IsTopologicalAddGroup (UnitAddCircle × UnitAddCircle))

lemma g1yb_re_ne : τ.1.re ≠ 0 := τ.2.ne'

/-- The point `([u], [v])` of `T_τ`. -/
def g1yb_mk (u v : ℝ) : G1ybTor τ := show UnitAddCircle × UnitAddCircle from
  ((u : UnitAddCircle), (v : UnitAddCircle))

lemma g1yb_mk_add (u v u' v' : ℝ) :
    g1yb_mk τ (u + u') (v + v') = g1yb_mk τ u v + g1yb_mk τ u' v' := by
  change (((u + u' : ℝ) : UnitAddCircle), ((v + v' : ℝ) : UnitAddCircle)) =
    ((u : UnitAddCircle) + (u' : UnitAddCircle), (v : UnitAddCircle) + (v' : UnitAddCircle))
  rw [AddCircle.coe_add, AddCircle.coe_add]

lemma g1yb_mk_eq_iff (u v u' v' : ℝ) : g1yb_mk τ u v = g1yb_mk τ u' v' ↔
    (u : UnitAddCircle) = (u' : UnitAddCircle) ∧ (v : UnitAddCircle) = (v' : UnitAddCircle) :=
  Prod.ext_iff

lemma g1yb_mk_surjective (x : G1ybTor τ) : ∃ u v, g1yb_mk τ u v = x := by
  obtain ⟨x, y⟩ := x
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨u, v, rfl⟩

lemma g1yb_continuous_mk : Continuous fun p : ℝ × ℝ => g1yb_mk τ p.1 p.2 :=
  ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' 1).comp continuous_snd)

/-- The coordinates `(x, y)` of `ζ = x τ + y i`. -/
def g1yb_uv (ζ : ℂ) : ℝ × ℝ := (ζ.re / τ.1.re, ζ.im - τ.1.im * (ζ.re / τ.1.re))

/-- **The projection `π_τ : ℂ → T_τ`**, `π_τ(x τ + y i) = ([x], [y])`. -/
def g1yb_pi : ℂ →+ G1ybTor τ where
  toFun ζ := g1yb_mk τ (g1yb_uv τ ζ).1 (g1yb_uv τ ζ).2
  map_zero' := by
    simp only [g1yb_uv, Complex.zero_re, Complex.zero_im, zero_div, mul_zero, sub_zero]
    rfl
  map_add' ζ ζ' := by
    simp only [g1yb_uv, Complex.add_re, Complex.add_im]
    rw [← g1yb_mk_add]
    congr 1
    · rw [add_div]
    · ring

lemma g1yb_pi_apply (ζ : ℂ) :
    g1yb_pi τ ζ = g1yb_mk τ (ζ.re / τ.1.re) (ζ.im - τ.1.im * (ζ.re / τ.1.re)) := rfl

/-- **`π_τ(x τ + y i) = ([x], [y])`.** -/
lemma g1yb_pi_xy (x y : ℝ) : g1yb_pi τ (x * τ.1 + y * Complex.I) = g1yb_mk τ x y := by
  have := g1yb_re_ne τ
  rw [g1yb_pi_apply]
  congr 1
  · simp; field_simp
  · simp; field_simp; ring

lemma g1yb_continuous_pi : Continuous (g1yb_pi τ) :=
  (g1yb_continuous_mk τ).comp (f := g1yb_uv τ) (by unfold g1yb_uv; fun_prop)

/-- The real-linear homeomorphism `x τ + y i ↦ (x, y)`. -/
def g1yb_uvEquiv : ℂ ≃ₜ ℝ × ℝ where
  toFun := g1yb_uv τ
  invFun p := (p.1 : ℂ) * τ.1 + (p.2 : ℂ) * Complex.I
  left_inv ζ := by
    have := g1yb_re_ne τ
    apply Complex.ext <;> simp [g1yb_uv] <;> field_simp
    ring
  right_inv p := by
    have := g1yb_re_ne τ
    simp only [g1yb_uv]
    refine Prod.ext ?_ ?_ <;> simp <;> field_simp
    ring
  continuous_toFun := by
    unfold g1yb_uv
    fun_prop
  continuous_invFun := by fun_prop

lemma g1yb_isOpenMap_pi : IsOpenMap (g1yb_pi τ) := by
  change IsOpenMap ((Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) ∘
    g1yb_uvEquiv τ)
  exact ((QuotientAddGroup.isOpenMap_coe).prodMap QuotientAddGroup.isOpenMap_coe).comp
    (g1yb_uvEquiv τ).isOpenMap

lemma g1yb_pi_surjective : Surjective (g1yb_pi τ) := by
  intro x
  obtain ⟨u, v, rfl⟩ := g1yb_mk_surjective τ x
  exact ⟨_, g1yb_pi_xy τ u v⟩

instance : ConnectedSpace (G1ybTor τ) :=
  (g1yb_pi_surjective τ).connectedSpace (g1yb_continuous_pi τ)

/-- **The kernel of `π_τ` is the lattice `Λ_τ = iℤ + τℤ`.** -/
lemma g1yb_pi_eq_zero_iff (ζ : ℂ) :
    g1yb_pi τ ζ = 0 ↔ ∃ n m : ℤ, ζ = (n : ℂ) * τ.1 + (m : ℂ) * Complex.I := by
  have z : ((0 : ℝ) : UnitAddCircle) = 0 := rfl
  constructor
  · intro h
    have h' : g1yb_mk τ (ζ.re / τ.1.re) (ζ.im - τ.1.im * (ζ.re / τ.1.re)) = g1yb_mk τ 0 0 := h
    rw [g1yb_mk_eq_iff, z, gwIsoT_coe_eq_zero, gwIsoT_coe_eq_zero] at h'
    obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := h'
    refine ⟨n, m, ?_⟩
    have := (g1yb_uvEquiv τ).left_inv ζ
    refine this.symm.trans ?_
    change ((ζ.re / τ.1.re : ℝ) : ℂ) * τ.1 +
      ((ζ.im - τ.1.im * (ζ.re / τ.1.re) : ℝ) : ℂ) * Complex.I = _
    rw [← hm, ← hn, Complex.ofReal_intCast, Complex.ofReal_intCast]
  · rintro ⟨n, m, rfl⟩
    have := g1yb_pi_xy τ n m
    push_cast at this
    rw [this]
    change g1yb_mk τ n m = g1yb_mk τ 0 0
    rw [g1yb_mk_eq_iff, z, gwIsoT_coe_eq_zero, gwIsoT_coe_eq_zero]
    exact ⟨⟨n, rfl⟩, ⟨m, rfl⟩⟩

/-- The bound `m(τ) = min(1, Re τ)` for the shortest lattice vectors. -/
def g1yb_m : ℝ := min 1 τ.1.re

lemma g1yb_m_pos : 0 < g1yb_m τ := lt_min one_pos τ.2

/-- **Nonzero lattice vectors have norm at least `min(1, Re τ)`.** -/
lemma g1yb_le_norm {ζ : ℂ} (h : g1yb_pi τ ζ = 0) (h0 : ζ ≠ 0) : g1yb_m τ ≤ ‖ζ‖ := by
  obtain ⟨n, m, rfl⟩ := (g1yb_pi_eq_zero_iff τ ζ).1 h
  have key : ∀ k : ℤ, k ≠ 0 → (1 : ℝ) ≤ |(k : ℝ)| := fun k hk => by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  by_cases hn : n = 0
  · subst hn
    have hm : m ≠ 0 := by rintro rfl; simp at h0
    have him : |(((0 : ℤ) : ℂ) * τ.1 + (m : ℂ) * Complex.I).im| = |(m : ℝ)| := by simp
    exact (min_le_left _ _).trans ((key m hm).trans (him ▸ Complex.abs_im_le_norm _))
  · have hre : |((n : ℂ) * τ.1 + (m : ℂ) * Complex.I).re| = |(n : ℝ)| * τ.1.re := by
      simp [abs_mul, abs_of_pos τ.2]
    have h2 : τ.1.re ≤ |(n : ℝ)| * τ.1.re := le_mul_of_one_le_left τ.2.le (key n hn)
    exact (min_le_right _ _).trans (h2.trans (hre ▸ Complex.abs_re_le_norm _))

/-- Two lifts of the same point at distance less than `m(τ)` are equal. -/
lemma g1yb_eq_of_close {ζ ζ' : ℂ} (h : g1yb_pi τ ζ = g1yb_pi τ ζ') (hd : ‖ζ - ζ'‖ < g1yb_m τ) :
    ζ = ζ' := by
  by_contra hne
  have h0 : g1yb_pi τ (ζ - ζ') = 0 := by rw [map_sub, h, sub_self]
  exact absurd (g1yb_le_norm τ h0 (sub_ne_zero.2 hne)) (not_le.2 hd)

/-! ## 2. The charts -/

/-- A chosen lift of a point of `T_τ`. -/
def g1yb_lift (x : G1ybTor τ) : ℂ := (g1yb_pi_surjective τ x).choose

lemma g1yb_pi_lift (x : G1ybTor τ) : g1yb_pi τ (g1yb_lift τ x) = x :=
  (g1yb_pi_surjective τ x).choose_spec

/-- The ball of radius `m(τ)/4` about the lift of `x`. -/
def g1yb_B (x : G1ybTor τ) : Set ℂ := Metric.ball (g1yb_lift τ x) (g1yb_m τ / 4)

lemma g1yb_close {x : G1ybTor τ} {ζ ζ' : ℂ} (hζ : ζ ∈ g1yb_B τ x)
    (hζ' : ζ' ∈ g1yb_B τ x) : ‖ζ - ζ'‖ < g1yb_m τ / 2 := by
  have h1 : dist ζ (g1yb_lift τ x) < g1yb_m τ / 4 := hζ
  have h2 : dist ζ' (g1yb_lift τ x) < g1yb_m τ / 4 := hζ'
  have := dist_triangle_right ζ ζ' (g1yb_lift τ x)
  rw [← dist_eq_norm]
  linarith

lemma g1yb_injOn (x : G1ybTor τ) : InjOn (g1yb_pi τ) (g1yb_B τ x) :=
  fun _ hζ _ hζ' h => g1yb_eq_of_close τ h
    (by linarith [g1yb_close τ hζ hζ', g1yb_m_pos τ])

/-- **The local inverse of `π_τ`** on the ball about the lift of `x`. -/
def g1yb_sec (x : G1ybTor τ) : OpenPartialHomeomorph ℂ (G1ybTor τ) :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((g1yb_injOn τ x).toPartialEquiv (g1yb_pi τ) (g1yb_B τ x))
    (g1yb_continuous_pi τ).continuousOn (g1yb_isOpenMap_pi τ) Metric.isOpen_ball

/-- **The chart at `x`**: the local inverse of `π_τ`, read in `E2`. -/
def g1yb_chart (x : G1ybTor τ) : OpenPartialHomeomorph (G1ybTor τ) E2 :=
  (g1yb_sec τ x).symm ≫ₕ (gwIsoT_E).toHomeomorph.toOpenPartialHomeomorph

lemma g1yb_lift_mem (x : G1ybTor τ) : g1yb_lift τ x ∈ g1yb_B τ x :=
  Metric.mem_ball_self (by linarith [g1yb_m_pos τ])

lemma g1yb_chart_source (x : G1ybTor τ) :
    (g1yb_chart τ x).source = g1yb_pi τ '' g1yb_B τ x := by
  simp only [g1yb_chart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  rfl

lemma g1yb_mem_chart_source (x : G1ybTor τ) : x ∈ (g1yb_chart τ x).source := by
  rw [g1yb_chart_source]
  exact ⟨_, g1yb_lift_mem τ x, g1yb_pi_lift τ x⟩

instance : ChartedSpace E2 (G1ybTor τ) where
  atlas := range (g1yb_chart τ)
  chartAt := g1yb_chart τ
  mem_chart_source := g1yb_mem_chart_source τ
  chart_mem_atlas x := mem_range_self x

lemma g1yb_chartAt (x : G1ybTor τ) : chartAt E2 x = g1yb_chart τ x := rfl

/-- A point of the target of the chart at `x` is `E ζ` with `ζ` in the ball. -/
lemma g1yb_chart_target (x : G1ybTor τ) (w : E2) :
    w ∈ (g1yb_chart τ x).target ↔ gwIsoT_E.symm w ∈ g1yb_B τ x := by
  simp only [g1yb_chart, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, OpenPartialHomeomorph.symm_target,
    mem_inter_iff, mem_univ, true_and, mem_preimage]
  rfl

lemma g1yb_chart_symm_apply (x : G1ybTor τ) (w : E2) :
    (g1yb_chart τ x).symm w = g1yb_pi τ (gwIsoT_E.symm w) := rfl

/-- On the source of the chart at `x`, the chart is `E ζ` with `ζ` a lift in the ball. -/
lemma g1yb_chart_spec (x y : G1ybTor τ) (hy : y ∈ (g1yb_chart τ x).source) :
    gwIsoT_E.symm (g1yb_chart τ x y) ∈ g1yb_B τ x ∧
      g1yb_pi τ (gwIsoT_E.symm (g1yb_chart τ x y)) = y := by
  have h1 := (g1yb_chart τ x).map_source hy
  have h2 := (g1yb_chart τ x).left_inv hy
  rw [g1yb_chart_target] at h1
  rw [g1yb_chart_symm_apply] at h2
  exact ⟨h1, h2⟩

/-- **Every transition map of `T_τ` is a translation** on its domain. -/
theorem g1yb_trans_eq (x y : G1ybTor τ) :
    ∃ k : E2, ∀ w ∈ ((g1yb_chart τ x).symm ≫ₕ g1yb_chart τ y).source,
      ((g1yb_chart τ x).symm ≫ₕ g1yb_chart τ y) w = w + k := by
  by_cases hne : ∃ w₀, w₀ ∈ ((g1yb_chart τ x).symm ≫ₕ g1yb_chart τ y).source
  · obtain ⟨w₀, h₀⟩ := hne
    refine ⟨((g1yb_chart τ x).symm ≫ₕ g1yb_chart τ y) w₀ - w₀, fun w hw => ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw h₀
    obtain ⟨k1, e1⟩ := g1yb_chart_spec τ y _ hw.2
    obtain ⟨k0, e0⟩ := g1yb_chart_spec τ y _ h₀.2
    rw [g1yb_chart_symm_apply] at e1 e0
    have h1 := (g1yb_chart_target τ x w).1 hw.1
    have h0 := (g1yb_chart_target τ x w₀).1 h₀.1
    set ξ₁ := gwIsoT_E.symm (g1yb_chart τ y ((g1yb_chart τ x).symm w)) with hξ₁
    set ξ₀ := gwIsoT_E.symm (g1yb_chart τ y ((g1yb_chart τ x).symm w₀)) with hξ₀
    have key : ξ₁ - gwIsoT_E.symm w = ξ₀ - gwIsoT_E.symm w₀ := by
      refine g1yb_eq_of_close τ ?_ ?_
      · rw [map_sub, map_sub]
        refine (sub_eq_zero.2 e1).trans (sub_eq_zero.2 e0).symm
      · have hz := g1yb_close τ h1 h0
        have hx := g1yb_close τ k1 k0
        rw [show ξ₁ - gwIsoT_E.symm w - (ξ₀ - gwIsoT_E.symm w₀) =
            (ξ₁ - ξ₀) - (gwIsoT_E.symm w - gwIsoT_E.symm w₀) by ring]
        exact (norm_sub_le _ _).trans_lt (by linarith)
    apply gwIsoT_E.symm.injective
    rw [map_add, map_sub]
    change ξ₁ = gwIsoT_E.symm w + (ξ₀ - gwIsoT_E.symm w₀)
    rw [← key]
    ring
  · exact ⟨0, fun w hw => absurd ⟨w, hw⟩ hne⟩

/-- **`T_τ` is a smooth surface.** -/
instance : IsManifold 𝓘(ℝ, E2) ∞ (G1ybTor τ) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, E2) ∞ (G1ybTor τ) ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, Function.id_comp, Function.comp_id]
  obtain ⟨k, hk⟩ := g1yb_trans_eq τ x y
  exact (contDiff_id.add contDiff_const).contDiffOn.congr fun w hw => hk w hw

lemma g1yb_extChart (x : G1ybTor τ) : ⇑(extChartAt 𝓘(ℝ, E2) x) = g1yb_chart τ x := by
  rw [extChartAt_coe]; rfl

lemma g1yb_extChart_symm (x : G1ybTor τ) :
    ⇑(extChartAt 𝓘(ℝ, E2) x).symm = (g1yb_chart τ x).symm := by
  rw [extChartAt_coe_symm]; rfl

/-- **The tangent coordinate changes of `T_τ` are the identity.** -/
lemma g1yb_tcc {x y z : G1ybTor τ} (hx : z ∈ (chartAt E2 x).source)
    (hy : z ∈ (chartAt E2 y).source) :
    tangentCoordChange 𝓘(ℝ, E2) x y z = ContinuousLinearMap.id ℝ E2 := by
  rw [tangentCoordChange_def, g1yb_extChart, g1yb_extChart, g1yb_extChart_symm]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [g1yb_chartAt] at hx hy
  obtain ⟨k, hk⟩ := g1yb_trans_eq τ x y
  have hmem : g1yb_chart τ x z ∈ ((g1yb_chart τ x).symm ≫ₕ g1yb_chart τ y).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨(g1yb_chart τ x).map_source hx, ?_⟩
    rw [mem_preimage, (g1yb_chart τ x).left_inv hx]
    exact hy
  have hev : (⇑(g1yb_chart τ y) ∘ ⇑(g1yb_chart τ x).symm) =ᶠ[𝓝 (g1yb_chart τ x z)]
      fun w => w + k := by
    filter_upwards [((g1yb_chart τ x).symm ≫ₕ g1yb_chart τ y).open_source.mem_nhds hmem]
      with w hw
    exact hk w hw
  rw [hev.fderiv_eq]
  exact ((hasFDerivAt_id _).add_const k).fderiv

/-- **The complex structure of `T_τ`**: multiplication by `i` in every chart. -/
def g1yb_j : AlmostComplexStructure E2 (G1ybTor τ) where
  J _ := gwIsoT_Jc
  sq _ := gwIsoT_Jc_sq
  smooth x₀ := by
    refine (contMDiffAt_const (c := gwIsoT_Jc)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with x hx
    rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx hx]
    change tangentCoordChange 𝓘(ℝ, E2) x x₀ x ∘L gwIsoT_Jc ∘L tangentCoordChange 𝓘(ℝ, E2) x₀ x x
      = gwIsoT_Jc
    rw [g1yb_tcc τ (mem_chart_source E2 x) hx, g1yb_tcc τ hx (mem_chart_source E2 x)]
    rfl

lemma g1yb_j_apply (x : G1ybTor τ) : (g1yb_j τ).J x = gwIsoT_Jc := rfl

/-! ## 3. Coverings by `ℂ` with derivative `1` in the charts -/

/-- **`π : ℂ → M` is a smooth map onto `M` with derivative `1` in the charts and with smooth local
sections.** -/
structure G1ybCov (M : Type) [TopologicalSpace M] [ChartedSpace E2 M] (π : ℂ → M) : Prop where
  smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ π
  deriv : ∀ ζ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) π ζ =
    gwIsoT_E.toContinuousLinearEquiv.toContinuousLinearMap
  sec : ∀ x, ∃ s : M → ℂ, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ s U ∧
    ∀ y ∈ U, π (s y) = y

section Cov

variable {M N : Type} [TopologicalSpace M] [ChartedSpace E2 M] [TopologicalSpace N]
  [ChartedSpace E2 N] {π : ℂ → M} {π' : ℂ → N}

lemma G1ybCov.surj (h : G1ybCov M π) : Surjective π := fun x => by
  obtain ⟨s, U, -, hx, -, hs⟩ := h.sec x
  exact ⟨s x, hs x hx⟩

/-- **A map induced by `ζ ↦ c ζ` is smooth.** -/
theorem G1ybCov.contMDiff_of (h : G1ybCov M π) (h' : G1ybCov N π') {F : M → N} {c : ℂ}
    (hF : ∀ ζ, F (π ζ) = π' (c * ζ)) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ F := by
  intro x
  obtain ⟨s, U, hU, hx, hs, hπ⟩ := h.sec x
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ s x := hs.contMDiffAt (hU.mem_nhds hx)
  have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun ζ : ℂ => c * ζ :=
    (contDiff_const.mul contDiff_id).contMDiff
  refine ((h'.smooth _).comp x ((h2 _).comp x h1)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  change F y = π' (c * s y)
  rw [← hF, hπ y hy]

/-- **Its derivative is multiplication by `c`** in the charts. -/
theorem G1ybCov.mfderiv_of (h : G1ybCov M π) (h' : G1ybCov N π') {F : M → N} {c : ℂ}
    (hF : ∀ ζ, F (π ζ) = π' (c * ζ)) (x : M) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x = gwIsoT_mulL c := by
  obtain ⟨ζ, rfl⟩ := h.surj x
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F (π ζ) :=
    (h.contMDiff_of h' hF _).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) π ζ := (h.smooth ζ).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) π' (c * ζ) :=
    (h'.smooth _).mdifferentiableAt (by simp)
  have h4 : HasFDerivAt (fun ζ : ℂ => c * ζ) (c • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) ζ :=
    (hasFDerivAt_id ζ).const_mul c
  have e : F ∘ π = π' ∘ fun ζ => c * ζ := funext hF
  have e1 := mfderiv_comp ζ h1 h2
  rw [e, mfderiv_comp ζ h3 h4.differentiableAt.mdifferentiableAt, h.deriv, h'.deriv,
    mfderiv_eq_fderiv, h4.fderiv] at e1
  refine ContinuousLinearMap.ext fun (w : E2) => ?_
  have e2 := congrArg (fun L : ℂ →L[ℝ] E2 => L (gwIsoT_E.symm w)) e1
  change gwIsoT_E (c * gwIsoT_E.symm w) =
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F (π ζ) (gwIsoT_E (gwIsoT_E.symm w)) at e2
  have e3 : gwIsoT_E (gwIsoT_E.symm w) = w := gwIsoT_E.apply_symm_apply w
  exact (e2.trans (congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F (π ζ)) e3)).symm.trans
    (gwIsoT_mulL_apply c w).symm

/-- Two maps inverse to each other and induced by `ζ ↦ c ζ`, `ζ ↦ c' ζ`, as a diffeomorphism. -/
def G1ybCov.diffeo (h : G1ybCov M π) (h' : G1ybCov N π') (e : M ≃ N) {c c' : ℂ}
    (hF : ∀ ζ, e (π ζ) = π' (c * ζ)) (hF' : ∀ ζ, e.symm (π' ζ) = π (c' * ζ)) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M N ∞ where
  toEquiv := e
  contMDiff_toFun := h.contMDiff_of h' hF
  contMDiff_invFun := h'.contMDiff_of h hF'

end Cov

/-- Near every point, `π_τ` is `chart⁻¹ ∘ E` after a translation by a lattice vector. -/
lemma g1yb_pi_eq_chart (ζ₀ : ℂ) : ∃ k : ℂ,
    (∀ ζ, g1yb_pi τ ζ = (g1yb_chart τ (g1yb_pi τ ζ₀)).symm (gwIsoT_E (ζ + k))) ∧
      gwIsoT_E (ζ₀ + k) ∈ (g1yb_chart τ (g1yb_pi τ ζ₀)).target := by
  set x := g1yb_pi τ ζ₀
  refine ⟨g1yb_lift τ x - ζ₀, fun ζ => ?_, ?_⟩
  · have hk : g1yb_pi τ (g1yb_lift τ x - ζ₀) = 0 := by
      rw [map_sub, g1yb_pi_lift, sub_self]
    rw [g1yb_chart_symm_apply, LinearIsometryEquiv.symm_apply_apply, map_add, hk, add_zero]
  · rw [g1yb_chart_target, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
    exact g1yb_lift_mem τ x

/-- **`π_τ : ℂ → T_τ` is a local biholomorphism whose local inverses are the charts.** -/
theorem g1yb_cov : G1ybCov (G1ybTor τ) (g1yb_pi τ) where
  smooth ζ₀ := by
    obtain ⟨k, hk, hmem⟩ := g1yb_pi_eq_chart τ ζ₀
    set x := g1yb_pi τ ζ₀
    have h1 : ContDiff ℝ ∞ fun ζ : ℂ => gwIsoT_E (ζ + k) :=
      gwIsoT_E.toContinuousLinearEquiv.contDiff.comp (contDiff_id.add contDiff_const)
    have e : (g1yb_pi τ : ℂ → G1ybTor τ) = (chartAt E2 x).symm ∘ fun ζ => gwIsoT_E (ζ + k) :=
      funext hk
    rw [e]
    exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (n := ∞) (x := x)).contMDiffAt
      ((chartAt E2 x).open_target.mem_nhds hmem)).comp ζ₀ h1.contMDiff.contMDiffAt
  deriv ζ₀ := by
    obtain ⟨k, hk, hmem⟩ := g1yb_pi_eq_chart τ ζ₀
    set x := g1yb_pi τ ζ₀ with hx
    have h1 : Continuous fun ζ : ℂ => gwIsoT_E (ζ + k) :=
      gwIsoT_E.continuous.comp (continuous_id.add continuous_const)
    have hmem' : gwIsoT_E (ζ₀ + k) ∈ (chartAt E2 x).target := hmem
    have h2 : HasFDerivAt (fun ζ : ℂ => gwIsoT_E (ζ + k))
        gwIsoT_E.toContinuousLinearEquiv.toContinuousLinearMap ζ₀ := by
      have := (gwIsoT_E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
        (x := ζ₀ + k)).comp ζ₀ ((hasFDerivAt_id ζ₀).add_const k)
      rwa [ContinuousLinearMap.comp_id] at this
    have hc : ContinuousAt (g1yb_pi τ) ζ₀ := (g1yb_continuous_pi τ).continuousAt
    have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ζ₀ (g1yb_pi τ) =ᶠ[𝓝 ζ₀]
        fun ζ => gwIsoT_E (ζ + k) := by
      filter_upwards [h1.continuousAt.preimage_mem_nhds
        ((g1yb_chart τ x).open_target.mem_nhds hmem)] with ζ hζ
      change extChartAt 𝓘(ℝ, E2) x (g1yb_pi τ ((extChartAt 𝓘(ℝ, ℂ) ζ₀).symm ζ)) = _
      rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id,
        g1yb_extChart, hk]
      exact (g1yb_chart τ x).right_inv hζ
    refine HasMFDerivAt.mfderiv ⟨hc, ?_⟩
    simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id]
    exact (h2.congr_of_eventuallyEq hw).hasFDerivWithinAt
  sec x := by
    refine ⟨fun y => gwIsoT_E.symm (chartAt E2 x y), (chartAt E2 x).source,
      (chartAt E2 x).open_source, mem_chart_source E2 x, ?_, fun y hy =>
      (g1yb_chart_spec τ x y hy).2⟩
    exact gwIsoT_E.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (n := ∞) (x := x))

/-- **The same for the model of `GWMemoir.GwIsoTorusModel`.** -/
theorem g1yb_covP (P : GwIsoTP) : G1ybCov (GwIsoTor P) (gwIsoT_pi P) where
  smooth ζ := gwIsoT_contMDiffAt_pi P ζ
  deriv := gwIsoT_pi_mfderiv P
  sec x := by
    refine ⟨fun y => gwIsoT_E.symm (chartAt E2 x y), (chartAt E2 x).source,
      (chartAt E2 x).open_source, mem_chart_source E2 x, ?_, fun y hy =>
      (gwIsoT_chart_spec P x y hy).2⟩
    exact gwIsoT_E.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (n := ∞) (x := x))

/-! ## 4. `T_τ` as a noded Riemann surface with one marked point -/

/-- **`(T_τ, j, 0)`** as a noded Riemann surface with one marked point and no nodal pairs. -/
def g1yb_surf : NodalSurface 1 where
  S := G1ybTor τ
  j := g1yb_j τ
  marked := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := by simp
  disjoint := by simp
  marked_not_nodal := by simp
  connected := connectedSpace_quot _

lemma g1yb_surf_S : (g1yb_surf τ).S = (UnitAddCircle × UnitAddCircle) := rfl

lemma g1yb_surf_marked (i : Fin 1) : (g1yb_surf τ).marked i = (0 : G1ybTor τ) := rfl

lemma g1yb_surf_nodes : (g1yb_surf τ).nodes = ∅ := rfl

/-- **`T_τ` is not simply connected.** -/
theorem g1yb_not_simplyConnected : ¬ SimplyConnectedSpace (G1ybTor τ) :=
  gwIsoT_not_simplyConnected ⟨1, 0, le_refl 1⟩

/-- **The component of `T_τ` is stable** in the sense of `IsUnstableComponent`: it is not simply
connected and carries the marked point. -/
theorem g1yb_surf_not_unstable (x : (g1yb_surf τ).S) :
    ¬ (g1yb_surf τ).IsUnstableComponent x := by
  have : ConnectedSpace (g1yb_surf τ).S := inferInstanceAs (ConnectedSpace (G1ybTor τ))
  have hC : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  rintro (⟨h, -⟩ | ⟨-, h⟩)
  · rw [hC] at h
    exact g1yb_not_simplyConnected τ
      ((Homeomorph.Set.univ (g1yb_surf τ).S).symm.toHomotopyEquiv.simplyConnectedSpace)
  · have : (g1yb_surf τ).marked 0 ∈ (g1yb_surf τ).special ∩ connectedComponent x :=
      ⟨Or.inl ⟨0, rfl⟩, by rw [hC]; trivial⟩
    rw [h] at this
    exact this

/-! ## 5. The existing models -/

/-- `π_P = π_τ` for `τ = L + iϑ`, on the same set `S¹ × S¹`. -/
lemma g1yb_pi_ofP (P : GwIsoTP) (ζ : ℂ) :
    (gwIsoT_pi P ζ : UnitAddCircle × UnitAddCircle) = g1yb_pi (g1yb_ofP P) ζ := rfl

/-- **The identity of `S¹ × S¹` as a diffeomorphism from the existing model to `T_τ`**,
`τ = L + iϑ`, `L ≥ 1`. -/
def g1yb_isoP (P : GwIsoTP) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GwIsoTor P) (G1ybTor (g1yb_ofP P)) ∞ :=
  (g1yb_covP P).diffeo (g1yb_cov (g1yb_ofP P))
    (Equiv.refl (UnitAddCircle × UnitAddCircle)) (c := 1) (c' := 1)
    (fun ζ => by rw [one_mul]; rfl) (fun ζ => by rw [one_mul]; rfl)

lemma g1yb_isoP_apply (P : GwIsoTP) (x : GwIsoTor P) :
    g1yb_isoP P x = (x : UnitAddCircle × UnitAddCircle) := rfl

/-- In the charts its derivative is the identity; so it is biholomorphic. -/
theorem g1yb_isoP_mfderiv (P : GwIsoTP) (x : GwIsoTor P) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g1yb_isoP P) x = ContinuousLinearMap.id ℝ E2 := by
  rw [← gwIsoT_mulL_one]
  exact (g1yb_covP P).mfderiv_of (g1yb_cov (g1yb_ofP P)) (F := g1yb_isoP P) (c := 1)
    (fun ζ => by rw [one_mul]; rfl) x

section Sa

variable {X : Type} {P : GwIsoTP} (e : X ≃ GwIsoTor P)

/-- A set identified with the existing model by `e`: `e` as a diffeomorphism to `T_τ`. -/
def g1yb_ttDiffeo :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GwIsoTT e) (G1ybTor (g1yb_ofP P)) ∞ :=
  (gwIsoTT_diffeo e).trans (g1yb_isoP P)

lemma g1yb_ttDiffeo_mfderiv (x : GwIsoTT e) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g1yb_ttDiffeo e) x = ContinuousLinearMap.id ℝ E2 := by
  rw [g1yb_ttDiffeo, Diffeomorph.coe_trans,
    mfderiv_comp x ((g1yb_isoP P).contMDiff.mdifferentiableAt (by simp))
      ((gwIsoTT_diffeo e).contMDiff.mdifferentiableAt (by simp)),
    gwIsoTT_mfderiv, g1yb_isoP_mfderiv]
  rfl

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **`Φ_a : (S_a, j_P, e₀) → (T_τ, j, 0)`**, `τ` the shape of `P`, for the surface
`gwIsoO_surf`. -/
def g1yb_isoO (P : GwIsoTP) : (gwIsoO_surf ha0 ha P).Iso (g1yb_surf (g1yb_ofP P)) where
  φ := g1yb_ttDiffeo (gwIsoO_e ha0 ha P)
  holo x := by
    refine ContinuousLinearMap.ext fun (v : E2) => ?_
    have h := g1yb_ttDiffeo_mfderiv (gwIsoO_e ha0 ha P) x
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L (gwIsoT_Jc v)) h).trans
      (congrArg (fun L : E2 →L[ℝ] E2 => gwIsoT_Jc (L v)) h).symm
  marked _ := gwIsoT_Phi_mark (a := a)
  nodes := by
    change Sym2.map _ '' (∅ : Set (Sym2 (gwIsoT_Sa a))) = ∅
    exact image_empty _

lemma g1yb_isoO_apply (P : GwIsoTP) (x : gwIsoT_Sa a) :
    (g1yb_isoO ha0 ha P).φ x = (gwIsoT_e ha0 ha x : UnitAddCircle × UnitAddCircle) := rfl

/-- **The shape of the glued torus `S_a`**, `τ(a) = R(a) + 2 + iϑ(a)` for `0 < |a| < 1/2`. -/
def g1yb_sa (a : ℂ) : G1ybSh := g1yb_ofP (gwIsoT_P a)

lemma g1yb_sa_im (a : ℂ) : (g1yb_sa a).1.im = glTwist a := rfl

/-- **`Φ_a : S_a → T_{τ(a)}`** as an isomorphism of noded Riemann surfaces. -/
def g1yb_isoSa : (gwIsoT_surf ha0 ha).Iso (g1yb_surf (g1yb_sa a)) :=
  g1yb_isoO ha0 ha (gwIsoT_P a)

lemma g1yb_isoSa_apply (x : gwIsoT_Sa a) :
    (g1yb_isoSa ha0 ha).φ x = (gwIsoT_Phi a x : UnitAddCircle × UnitAddCircle) := rfl

include ha0 ha in
lemma g1yb_sa_re : (g1yb_sa a).1.re = glLength a + 2 := gwIsoT_P_L ha0 ha

end Sa

end GWMemoir
