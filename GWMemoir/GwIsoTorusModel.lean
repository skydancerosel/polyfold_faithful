import GWMemoir.Skeleton
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The model torus `ℂ / (iℤ + (L + iϑ)ℤ)` as a Riemann surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–14) at a nodal pair whose two points lie on the same sphere: the glued surface is
a torus.  This file builds the model torus that `GWMemoir.GwIsoTorusSurf` identifies with the
glued surface at the self-node of `sphereNode`.

For `L ≥ 1` and `ϑ ∈ ℝ` (`GwIsoTP`), the torus `T = ℂ / Λ`, `Λ = iℤ + (L + iϑ)ℤ`, is the type
`S¹ × S¹` (`GwIsoTor P`, compact, Hausdorff, connected) with the projection
`π(ζ) = ([Re ζ / L], [Im ζ - ϑ Re ζ / L])` (`gwIsoT_pi`, an additive map onto `T` with kernel
`Λ`, `gwIsoT_pi_eq_zero_iff`), whose nonzero kernel vectors have norm at least one
(`gwIsoT_one_le_norm`).

* **Charts**: at `x ∈ T`, the inverse of `π` on the ball of radius `1/4` about a lift of `x`,
  read in `E2 ≅ ℂ` (`gwIsoT_chart`).
* **`gwIsoT_trans_eq`**: every transition map is a translation `w ↦ w + k` on its whole
  domain, so it is holomorphic; `T` is a smooth surface (`IsManifold`).
* **`gwIsoT_j`**: the complex structure, multiplication by `i` in every chart, smooth because
  the tangent coordinate changes are the identity (`gwIsoT_tcc`).
* **`gwIsoT_neg_diffeo`**, **`gwIsoT_neg_holo`**: `x ↦ -x` (induced by `ζ ↦ -ζ`) is a
  holomorphic involution, with derivative `-1` in the charts.
* **`gwIsoT_not_simplyConnected`**: `T` is not simply connected (the loop `t ↦ ([t], 0)` lifts
  to the path `t ↦ t` of `ℝ`, which is not closed).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The torus and its projection -/

/-- The parameters of the torus `ℂ / (iℤ + (L + iϑ)ℤ)`, with `L ≥ 1`. -/
structure GwIsoTP where
  L : ℝ
  ϑ : ℝ
  one_le : 1 ≤ L

/-- **The model torus** `ℂ / (iℤ + (L + iϑ)ℤ)`, as the type `S¹ × S¹`. -/
def GwIsoTor (_P : GwIsoTP) : Type := UnitAddCircle × UnitAddCircle

variable (P : GwIsoTP)

instance : TopologicalSpace (GwIsoTor P) :=
  inferInstanceAs (TopologicalSpace (UnitAddCircle × UnitAddCircle))
instance : AddCommGroup (GwIsoTor P) :=
  inferInstanceAs (AddCommGroup (UnitAddCircle × UnitAddCircle))
instance : T2Space (GwIsoTor P) := inferInstanceAs (T2Space (UnitAddCircle × UnitAddCircle))
instance : CompactSpace (GwIsoTor P) :=
  inferInstanceAs (CompactSpace (UnitAddCircle × UnitAddCircle))
instance : IsTopologicalAddGroup (GwIsoTor P) :=
  inferInstanceAs (IsTopologicalAddGroup (UnitAddCircle × UnitAddCircle))

lemma gwIsoT_L_pos : 0 < P.L := lt_of_lt_of_le one_pos P.one_le

lemma gwIsoT_L_ne : P.L ≠ 0 := (gwIsoT_L_pos P).ne'

/-- The two real coordinates of `ζ` in the basis `L + iϑ`, `i`. -/
def gwIsoT_uv (ζ : ℂ) : ℝ × ℝ := (ζ.re / P.L, ζ.im - P.ϑ * (ζ.re / P.L))

/-- The point `([u], [v])` of `T`. -/
def gwIsoT_mk (u v : ℝ) : GwIsoTor P := show UnitAddCircle × UnitAddCircle from
  ((u : UnitAddCircle), (v : UnitAddCircle))

lemma gwIsoT_mk_add (u v u' v' : ℝ) :
    gwIsoT_mk P (u + u') (v + v') = gwIsoT_mk P u v + gwIsoT_mk P u' v' := by
  change (((u + u' : ℝ) : UnitAddCircle), ((v + v' : ℝ) : UnitAddCircle)) =
    ((u : UnitAddCircle) + (u' : UnitAddCircle), (v : UnitAddCircle) + (v' : UnitAddCircle))
  rw [AddCircle.coe_add, AddCircle.coe_add]

lemma gwIsoT_mk_neg (u v : ℝ) : gwIsoT_mk P (-u) (-v) = -gwIsoT_mk P u v := by
  change (((-u : ℝ) : UnitAddCircle), ((-v : ℝ) : UnitAddCircle)) =
    (-(u : UnitAddCircle), -(v : UnitAddCircle))
  rw [AddCircle.coe_neg, AddCircle.coe_neg]

lemma gwIsoT_mk_zero : gwIsoT_mk P 0 0 = 0 := rfl

lemma gwIsoT_mk_eq_iff (u v u' v' : ℝ) : gwIsoT_mk P u v = gwIsoT_mk P u' v' ↔
    (u : UnitAddCircle) = (u' : UnitAddCircle) ∧ (v : UnitAddCircle) = (v' : UnitAddCircle) :=
  Prod.ext_iff

lemma gwIsoT_mk_surjective (x : GwIsoTor P) : ∃ u v, gwIsoT_mk P u v = x := by
  obtain ⟨x, y⟩ := x
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨u, v, rfl⟩

lemma gwIsoT_continuous_mk : Continuous fun p : ℝ × ℝ => gwIsoT_mk P p.1 p.2 :=
  ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' 1).comp continuous_snd)

/-- **The projection `π : ℂ → T`**, `π(ζ) = ([Re ζ / L], [Im ζ - ϑ Re ζ / L])`. -/
def gwIsoT_pi : ℂ →+ GwIsoTor P where
  toFun ζ := gwIsoT_mk P (gwIsoT_uv P ζ).1 (gwIsoT_uv P ζ).2
  map_zero' := by
    simp only [gwIsoT_uv, Complex.zero_re, Complex.zero_im, zero_div, mul_zero, sub_zero]
    rfl
  map_add' ζ ζ' := by
    simp only [gwIsoT_uv, Complex.add_re, Complex.add_im]
    rw [← gwIsoT_mk_add]
    congr 1
    · rw [add_div]
    · ring

lemma gwIsoT_pi_apply (ζ : ℂ) :
    gwIsoT_pi P ζ = gwIsoT_mk P (ζ.re / P.L) (ζ.im - P.ϑ * (ζ.re / P.L)) := rfl

lemma gwIsoT_continuous_pi : Continuous (gwIsoT_pi P) :=
  (gwIsoT_continuous_mk P).comp (f := gwIsoT_uv P) (by unfold gwIsoT_uv; fun_prop)

/-- The real-linear isomorphism `ζ ↦ (Re ζ / L, Im ζ - ϑ Re ζ / L)`. -/
def gwIsoT_uvEquiv : ℂ ≃ₜ ℝ × ℝ where
  toFun := gwIsoT_uv P
  invFun p := ⟨p.1 * P.L, p.2 + P.ϑ * p.1⟩
  left_inv ζ := by
    apply Complex.ext <;> simp [gwIsoT_uv, div_mul_cancel₀ _ (gwIsoT_L_ne P)]
  right_inv p := by
    have := gwIsoT_L_ne P
    simp only [gwIsoT_uv]
    refine Prod.ext ?_ ?_ <;> field_simp; ring
  continuous_toFun := by
    unfold gwIsoT_uv
    fun_prop
  continuous_invFun := by
    refine Continuous.comp (f := fun p : ℝ × ℝ => (p.1 * P.L, p.2 + P.ϑ * p.1))
      (g := fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) ?_ (by fun_prop)
    exact Complex.equivRealProdCLM.symm.continuous

lemma gwIsoT_isOpenMap_pi : IsOpenMap (gwIsoT_pi P) := by
  change IsOpenMap ((Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) ∘
    gwIsoT_uvEquiv P)
  exact ((QuotientAddGroup.isOpenMap_coe).prodMap QuotientAddGroup.isOpenMap_coe).comp
    (gwIsoT_uvEquiv P).isOpenMap

lemma gwIsoT_pi_mk (u v : ℝ) : gwIsoT_pi P ⟨u * P.L, v + P.ϑ * u⟩ = gwIsoT_mk P u v := by
  have := gwIsoT_L_ne P
  rw [gwIsoT_pi_apply]
  simp only
  rw [mul_div_cancel_right₀ _ this, add_sub_cancel_right]

lemma gwIsoT_pi_surjective : Surjective (gwIsoT_pi P) := by
  intro x
  obtain ⟨u, v, rfl⟩ := gwIsoT_mk_surjective P x
  exact ⟨_, gwIsoT_pi_mk P u v⟩

instance : ConnectedSpace (GwIsoTor P) :=
  (gwIsoT_pi_surjective P).connectedSpace (gwIsoT_continuous_pi P)

lemma gwIsoT_coe_eq_zero {x : ℝ} : (x : UnitAddCircle) = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  rw [AddCircle.coe_eq_zero_iff]
  simp

/-- **The kernel of `π` is the lattice `iℤ + (L + iϑ)ℤ`.** -/
lemma gwIsoT_pi_eq_zero_iff (ζ : ℂ) :
    gwIsoT_pi P ζ = 0 ↔ ∃ m n : ℤ, ζ = (n : ℂ) * ⟨P.L, P.ϑ⟩ + (m : ℂ) * Complex.I := by
  have hL := gwIsoT_L_ne P
  have z : ((0 : ℝ) : UnitAddCircle) = 0 := rfl
  rw [gwIsoT_pi_apply, ← gwIsoT_mk_zero, gwIsoT_mk_eq_iff, z]
  rw [gwIsoT_coe_eq_zero, gwIsoT_coe_eq_zero]
  constructor
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    refine ⟨m, n, Complex.ext ?_ ?_⟩
    · simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im]
      rw [hn]; field_simp; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im]
      rw [← hn] at hm
      linarith
  · rintro ⟨m, n, rfl⟩
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    refine ⟨⟨n, by field_simp; ring⟩, ⟨m, ?_⟩⟩
    field_simp
    ring

/-- **Nonzero lattice vectors have norm at least one** (here `L ≥ 1` is used). -/
lemma gwIsoT_one_le_norm {ζ : ℂ} (h : gwIsoT_pi P ζ = 0) (h0 : ζ ≠ 0) : 1 ≤ ‖ζ‖ := by
  obtain ⟨m, n, rfl⟩ := (gwIsoT_pi_eq_zero_iff P ζ).1 h
  by_cases hn : n = 0
  · subst hn
    have hm : m ≠ 0 := by rintro rfl; simp at h0
    have him : |((((0 : ℤ) : ℂ) * ⟨P.L, P.ϑ⟩ + (m : ℂ) * Complex.I)).im| = |(m : ℝ)| := by
      simp
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hm
    exact h1.trans (him ▸ Complex.abs_im_le_norm _)
  · have hre : |((n : ℂ) * ⟨P.L, P.ϑ⟩ + (m : ℂ) * Complex.I).re| = |(n : ℝ)| * P.L := by
      simp [abs_mul, abs_of_pos (gwIsoT_L_pos P)]
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| * P.L := by nlinarith [P.one_le]
    exact h2.trans (hre ▸ Complex.abs_re_le_norm _)

/-- Two lifts of the same point at distance less than one are equal. -/
lemma gwIsoT_eq_of_close {ζ ζ' : ℂ} (h : gwIsoT_pi P ζ = gwIsoT_pi P ζ') (hd : ‖ζ - ζ'‖ < 1) :
    ζ = ζ' := by
  by_contra hne
  have h0 : gwIsoT_pi P (ζ - ζ') = 0 := by rw [map_sub, h, sub_self]
  exact absurd (gwIsoT_one_le_norm P h0 (sub_ne_zero.2 hne)) (not_le.2 hd)

/-! ## 2. The charts -/

/-- The identification `ℂ ≅ E2`, `1 ↦ e₀`, `i ↦ e₁`. -/
def gwIsoT_E : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

/-- A chosen lift of a point of `T`. -/
def gwIsoT_lift (x : GwIsoTor P) : ℂ := (gwIsoT_pi_surjective P x).choose

lemma gwIsoT_pi_lift (x : GwIsoTor P) : gwIsoT_pi P (gwIsoT_lift P x) = x :=
  (gwIsoT_pi_surjective P x).choose_spec

/-- The ball of radius `1/4` about the lift of `x`. -/
def gwIsoT_B (x : GwIsoTor P) : Set ℂ := Metric.ball (gwIsoT_lift P x) (1 / 4)

lemma gwIsoT_close {x : GwIsoTor P} {ζ ζ' : ℂ} (hζ : ζ ∈ gwIsoT_B P x)
    (hζ' : ζ' ∈ gwIsoT_B P x) : ‖ζ - ζ'‖ < 1 / 2 := by
  have h1 : dist ζ (gwIsoT_lift P x) < 1 / 4 := hζ
  have h2 : dist ζ' (gwIsoT_lift P x) < 1 / 4 := hζ'
  have := dist_triangle_right ζ ζ' (gwIsoT_lift P x)
  rw [← dist_eq_norm]
  linarith

lemma gwIsoT_injOn (x : GwIsoTor P) : InjOn (gwIsoT_pi P) (gwIsoT_B P x) :=
  fun _ hζ _ hζ' h => gwIsoT_eq_of_close P h (by linarith [gwIsoT_close P hζ hζ'])

/-- **The local inverse of `π`** on the ball about the lift of `x`. -/
def gwIsoT_sec (x : GwIsoTor P) : OpenPartialHomeomorph ℂ (GwIsoTor P) :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((gwIsoT_injOn P x).toPartialEquiv (gwIsoT_pi P) (gwIsoT_B P x))
    (gwIsoT_continuous_pi P).continuousOn (gwIsoT_isOpenMap_pi P) Metric.isOpen_ball

lemma gwIsoT_sec_apply (x : GwIsoTor P) (ζ : ℂ) : gwIsoT_sec P x ζ = gwIsoT_pi P ζ := rfl

lemma gwIsoT_sec_source (x : GwIsoTor P) : (gwIsoT_sec P x).source = gwIsoT_B P x := rfl

lemma gwIsoT_sec_target (x : GwIsoTor P) :
    (gwIsoT_sec P x).target = gwIsoT_pi P '' gwIsoT_B P x := rfl

/-- **The chart at `x`**: the local inverse of `π`, read in `E2`. -/
def gwIsoT_chart (x : GwIsoTor P) : OpenPartialHomeomorph (GwIsoTor P) E2 :=
  (gwIsoT_sec P x).symm ≫ₕ (gwIsoT_E).toHomeomorph.toOpenPartialHomeomorph

lemma gwIsoT_lift_mem (x : GwIsoTor P) : gwIsoT_lift P x ∈ gwIsoT_B P x :=
  Metric.mem_ball_self (by norm_num)

lemma gwIsoT_mem_chart_source (x : GwIsoTor P) : x ∈ (gwIsoT_chart P x).source := by
  simp only [gwIsoT_chart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, gwIsoT_sec_target]
  exact ⟨_, gwIsoT_lift_mem P x, gwIsoT_pi_lift P x⟩

instance : ChartedSpace E2 (GwIsoTor P) where
  atlas := range (gwIsoT_chart P)
  chartAt := gwIsoT_chart P
  mem_chart_source := gwIsoT_mem_chart_source P
  chart_mem_atlas x := mem_range_self x

lemma gwIsoT_chartAt (x : GwIsoTor P) : chartAt E2 x = gwIsoT_chart P x := rfl

/-- A point of the target of the chart at `x` is `E ζ` with `ζ` in the ball. -/
lemma gwIsoT_chart_target (x : GwIsoTor P) (w : E2) :
    w ∈ (gwIsoT_chart P x).target ↔ gwIsoT_E.symm w ∈ gwIsoT_B P x := by
  simp only [gwIsoT_chart, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, OpenPartialHomeomorph.symm_target,
    gwIsoT_sec_source, mem_inter_iff, mem_univ, true_and, mem_preimage]
  rfl

lemma gwIsoT_chart_symm_apply (x : GwIsoTor P) (w : E2) :
    (gwIsoT_chart P x).symm w = gwIsoT_pi P (gwIsoT_E.symm w) := rfl

lemma gwIsoT_chart_source (x : GwIsoTor P) :
    (gwIsoT_chart P x).source = gwIsoT_pi P '' gwIsoT_B P x := by
  simp only [gwIsoT_chart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, gwIsoT_sec_target]

/-- On the source of the chart at `x`, the chart is `E ∘ ζ` with `ζ` a lift in the ball. -/
lemma gwIsoT_chart_spec (x y : GwIsoTor P) (hy : y ∈ (gwIsoT_chart P x).source) :
    gwIsoT_E.symm (gwIsoT_chart P x y) ∈ gwIsoT_B P x ∧
      gwIsoT_pi P (gwIsoT_E.symm (gwIsoT_chart P x y)) = y := by
  have h1 := (gwIsoT_chart P x).map_source hy
  have h2 := (gwIsoT_chart P x).left_inv hy
  rw [gwIsoT_chart_target] at h1
  rw [gwIsoT_chart_symm_apply] at h2
  exact ⟨h1, h2⟩

/-- **The rigidity of lifts**: if `ξᵢ` lifts `π(α ζᵢ)` with `ζᵢ` in the ball at `x`, `ξᵢ` in the
ball at `y` and `‖α‖ ≤ 1`, then `ξ₁ - α ζ₁ = ξ₂ - α ζ₂`. -/
lemma gwIsoT_rigid {x y : GwIsoTor P} {α : ℂ} (hα : ‖α‖ ≤ 1) {ζ₁ ζ₂ ξ₁ ξ₂ : ℂ}
    (h1 : ζ₁ ∈ gwIsoT_B P x) (h2 : ζ₂ ∈ gwIsoT_B P x) (k1 : ξ₁ ∈ gwIsoT_B P y)
    (k2 : ξ₂ ∈ gwIsoT_B P y) (e1 : gwIsoT_pi P ξ₁ = gwIsoT_pi P (α * ζ₁))
    (e2 : gwIsoT_pi P ξ₂ = gwIsoT_pi P (α * ζ₂)) : ξ₁ - α * ζ₁ = ξ₂ - α * ζ₂ := by
  refine gwIsoT_eq_of_close P ?_ ?_
  · rw [map_sub, map_sub, e1, e2, sub_self, sub_self]
  · have hz := gwIsoT_close P h1 h2
    have hx := gwIsoT_close P k1 k2
    have : ξ₁ - α * ζ₁ - (ξ₂ - α * ζ₂) = (ξ₁ - ξ₂) - α * (ζ₁ - ζ₂) := by ring
    rw [this]
    calc ‖(ξ₁ - ξ₂) - α * (ζ₁ - ζ₂)‖ ≤ ‖ξ₁ - ξ₂‖ + ‖α‖ * ‖ζ₁ - ζ₂‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ ‖ξ₁ - ξ₂‖ + 1 * ‖ζ₁ - ζ₂‖ := by gcongr
      _ < 1 := by linarith

/-- **A map of `T` induced by `ζ ↦ α ζ` (`‖α‖ ≤ 1`) reads `w ↦ α w + k` in the charts**, on the
whole set where the chart expression is defined. -/
lemma gwIsoT_affine (x y : GwIsoTor P) (f : GwIsoTor P → GwIsoTor P) {α : ℂ} (hα : ‖α‖ ≤ 1)
    (hf : ∀ ζ, f (gwIsoT_pi P ζ) = gwIsoT_pi P (α * ζ)) :
    ∃ k : ℂ, ∀ w ∈ (gwIsoT_chart P x).target, f ((gwIsoT_chart P x).symm w) ∈
      (gwIsoT_chart P y).source → gwIsoT_chart P y (f ((gwIsoT_chart P x).symm w)) =
        gwIsoT_E (α * gwIsoT_E.symm w + k) := by
  by_cases hne : ∃ w₀ ∈ (gwIsoT_chart P x).target,
      f ((gwIsoT_chart P x).symm w₀) ∈ (gwIsoT_chart P y).source
  · obtain ⟨w₀, hw₀, hs₀⟩ := hne
    refine ⟨gwIsoT_E.symm (gwIsoT_chart P y (f ((gwIsoT_chart P x).symm w₀))) -
      α * gwIsoT_E.symm w₀, fun w hw hs => ?_⟩
    obtain ⟨k1, e1⟩ := gwIsoT_chart_spec P y _ hs
    obtain ⟨k0, e0⟩ := gwIsoT_chart_spec P y _ hs₀
    replace e1 := e1.trans (by rw [gwIsoT_chart_symm_apply, hf])
    replace e0 := e0.trans (by rw [gwIsoT_chart_symm_apply, hf])
    have h1 := (gwIsoT_chart_target P x w).1 hw
    have h0 := (gwIsoT_chart_target P x w₀).1 hw₀
    have := gwIsoT_rigid P hα h1 h0 k1 k0 e1 e0
    rw [← this]
    simp
  · exact ⟨0, fun w hw hs => absurd ⟨w, hw, hs⟩ hne⟩

/-- **Every transition map of `T` is a translation** on its domain. -/
theorem gwIsoT_trans_eq (x y : GwIsoTor P) :
    ∃ k : E2, ∀ w ∈ ((gwIsoT_chart P x).symm ≫ₕ gwIsoT_chart P y).source,
      ((gwIsoT_chart P x).symm ≫ₕ gwIsoT_chart P y) w = w + k := by
  obtain ⟨k, hk⟩ := gwIsoT_affine P x y id (α := 1) (by simp) (fun ζ => by simp)
  refine ⟨gwIsoT_E k, fun w hw => ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw
  have := hk w hw.1 hw.2
  simp only [id_eq, one_mul, map_add, LinearIsometryEquiv.apply_symm_apply] at this
  exact this

lemma gwIsoT_contDiffOn_trans (x y : GwIsoTor P) :
    ContDiffOn ℝ ∞ ((gwIsoT_chart P x).symm ≫ₕ gwIsoT_chart P y)
      ((gwIsoT_chart P x).symm ≫ₕ gwIsoT_chart P y).source := by
  obtain ⟨k, hk⟩ := gwIsoT_trans_eq P x y
  exact (contDiff_id.add contDiff_const).contDiffOn.congr fun w hw => hk w hw

/-- **`T` is a smooth surface.** -/
instance : IsManifold 𝓘(ℝ, E2) ∞ (GwIsoTor P) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, E2) ∞ (GwIsoTor P) ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, Function.id_comp, Function.comp_id]
  exact gwIsoT_contDiffOn_trans P x y

/-! ## 3. The complex structure -/

/-- Multiplication by `α ∈ ℂ`, read in `E2`. -/
def gwIsoT_mulL (α : ℂ) : E2 →L[ℝ] E2 :=
  (gwIsoT_E.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((α • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ))).comp
    gwIsoT_E.symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma gwIsoT_mulL_apply (α : ℂ) (w : E2) :
    gwIsoT_mulL α w = gwIsoT_E (α * gwIsoT_E.symm w) := by
  simp [gwIsoT_mulL]

lemma gwIsoT_mulL_one : gwIsoT_mulL 1 = ContinuousLinearMap.id ℝ E2 :=
  ContinuousLinearMap.ext fun w => by simp [gwIsoT_mulL_apply]

lemma gwIsoT_mulL_mul (α β : ℂ) : (gwIsoT_mulL α).comp (gwIsoT_mulL β) = gwIsoT_mulL (α * β) :=
  ContinuousLinearMap.ext fun w => by simp [gwIsoT_mulL_apply, mul_assoc]

/-- Multiplication by `i`, read in `E2`. -/
def gwIsoT_Jc : E2 →L[ℝ] E2 := gwIsoT_mulL Complex.I

lemma gwIsoT_Jc_apply (w : E2) : gwIsoT_Jc w = gwIsoT_E (Complex.I * gwIsoT_E.symm w) :=
  gwIsoT_mulL_apply _ _

lemma gwIsoT_Jc_sq : gwIsoT_Jc.comp gwIsoT_Jc = -ContinuousLinearMap.id ℝ E2 := by
  rw [gwIsoT_Jc, gwIsoT_mulL_mul, Complex.I_mul_I]
  exact ContinuousLinearMap.ext fun w => by simp [gwIsoT_mulL_apply]

/-- `α` commutes with `i`. -/
lemma gwIsoT_mulL_Jc (α : ℂ) : (gwIsoT_mulL α).comp gwIsoT_Jc = gwIsoT_Jc.comp (gwIsoT_mulL α) :=
  by rw [gwIsoT_Jc, gwIsoT_mulL_mul, gwIsoT_mulL_mul, mul_comm]

/-- A map whose chart expression is `w ↦ α w + k` near a point has derivative `α`. -/
lemma gwIsoT_hasFDerivAt_affine {g : E2 → E2} {w₀ : E2} {α k : ℂ}
    (h : g =ᶠ[𝓝 w₀] fun w => gwIsoT_E (α * gwIsoT_E.symm w + k)) :
    HasFDerivAt g (gwIsoT_mulL α) w₀ := by
  have h' : g =ᶠ[𝓝 w₀] fun w => gwIsoT_mulL α w + gwIsoT_E k := by
    filter_upwards [h] with w hw
    rw [hw, map_add, gwIsoT_mulL_apply]
  exact ((gwIsoT_mulL α).hasFDerivAt.add_const _).congr_of_eventuallyEq h'

lemma gwIsoT_extChart (x : GwIsoTor P) : ⇑(extChartAt 𝓘(ℝ, E2) x) = gwIsoT_chart P x := by
  rw [extChartAt_coe]; rfl

lemma gwIsoT_extChart_symm (x : GwIsoTor P) :
    ⇑(extChartAt 𝓘(ℝ, E2) x).symm = (gwIsoT_chart P x).symm := by
  rw [extChartAt_coe_symm]; rfl

/-- **The tangent coordinate changes of `T` are the identity.** -/
lemma gwIsoT_tcc {x y z : GwIsoTor P} (hx : z ∈ (chartAt E2 x).source)
    (hy : z ∈ (chartAt E2 y).source) :
    tangentCoordChange 𝓘(ℝ, E2) x y z = ContinuousLinearMap.id ℝ E2 := by
  rw [tangentCoordChange_def, gwIsoT_extChart, gwIsoT_extChart, gwIsoT_extChart_symm]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [gwIsoT_chartAt] at hx hy
  obtain ⟨k, hk⟩ := gwIsoT_affine P x y id (α := 1) (by simp) (fun ζ => by simp)
  have hmem : gwIsoT_chart P x z ∈ ((gwIsoT_chart P x).symm ≫ₕ gwIsoT_chart P y).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨(gwIsoT_chart P x).map_source hx, ?_⟩
    rw [mem_preimage, (gwIsoT_chart P x).left_inv hx]
    exact hy
  have hev : (⇑(gwIsoT_chart P y) ∘ ⇑(gwIsoT_chart P x).symm) =ᶠ[𝓝 (gwIsoT_chart P x z)]
      fun w => gwIsoT_E (1 * gwIsoT_E.symm w + k) := by
    filter_upwards [((gwIsoT_chart P x).symm ≫ₕ gwIsoT_chart P y).open_source.mem_nhds hmem]
      with w hw
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw
    exact hk w hw.1 hw.2
  rw [(gwIsoT_hasFDerivAt_affine hev).fderiv, gwIsoT_mulL_one]

/-- **The complex structure of `T`**: multiplication by `i` in every chart. -/
def gwIsoT_j : AlmostComplexStructure E2 (GwIsoTor P) where
  J _ := gwIsoT_Jc
  sq _ := gwIsoT_Jc_sq
  smooth x₀ := by
    refine (contMDiffAt_const (c := gwIsoT_Jc)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with x hx
    rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx hx]
    change tangentCoordChange 𝓘(ℝ, E2) x x₀ x ∘L gwIsoT_Jc ∘L tangentCoordChange 𝓘(ℝ, E2) x₀ x x
      = gwIsoT_Jc
    rw [gwIsoT_tcc P (mem_chart_source E2 x) hx, gwIsoT_tcc P hx (mem_chart_source E2 x)]
    rfl

lemma gwIsoT_j_apply (x : GwIsoTor P) : (gwIsoT_j P).J x = gwIsoT_Jc := rfl

/-! ## 4. Maps induced by `ζ ↦ α ζ` -/

section Lift

variable {P} {f : GwIsoTor P → GwIsoTor P} {α : ℂ}

/-- The chart expression at `x` of a continuous map induced by `ζ ↦ α ζ` (`‖α‖ ≤ 1`) is
`w ↦ α w + k` near `x`. -/
lemma gwIsoT_written_eventually (hc : Continuous f) (hα : ‖α‖ ≤ 1)
    (hf : ∀ ζ, f (gwIsoT_pi P ζ) = gwIsoT_pi P (α * ζ)) (x : GwIsoTor P) :
    ∃ k : ℂ, writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) x f =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) x x)]
      fun w => gwIsoT_E (α * gwIsoT_E.symm w + k) := by
  obtain ⟨k, hk⟩ := gwIsoT_affine P x (f x) f hα hf
  refine ⟨k, ?_⟩
  rw [gwIsoT_extChart]
  have hx := gwIsoT_mem_chart_source P x
  have ht : gwIsoT_chart P x x ∈ (gwIsoT_chart P x).target := (gwIsoT_chart P x).map_source hx
  have hcont : ContinuousAt (fun w => f ((gwIsoT_chart P x).symm w)) (gwIsoT_chart P x x) :=
    hc.continuousAt.comp ((gwIsoT_chart P x).continuousAt_symm ht)
  have hsrc : (fun w => f ((gwIsoT_chart P x).symm w)) ⁻¹' (gwIsoT_chart P (f x)).source ∈
      𝓝 (gwIsoT_chart P x x) := by
    refine hcont.preimage_mem_nhds ((gwIsoT_chart P (f x)).open_source.mem_nhds ?_)
    rw [(gwIsoT_chart P x).left_inv hx]
    exact gwIsoT_mem_chart_source P (f x)
  filter_upwards [(gwIsoT_chart P x).open_target.mem_nhds ht, hsrc] with w hw hs
  change extChartAt 𝓘(ℝ, E2) (f x) (f ((extChartAt 𝓘(ℝ, E2) x).symm w)) = _
  rw [gwIsoT_extChart, gwIsoT_extChart_symm]
  exact hk w hw hs

/-- **A continuous map induced by `ζ ↦ α ζ` (`‖α‖ ≤ 1`) is smooth.** -/
lemma gwIsoT_contMDiff_of (hc : Continuous f) (hα : ‖α‖ ≤ 1)
    (hf : ∀ ζ, f (gwIsoT_pi P ζ) = gwIsoT_pi P (α * ζ)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hc.continuousAt, ?_⟩
  obtain ⟨k, hk⟩ := gwIsoT_written_eventually hc hα hf x
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hk
  have : (fun w => gwIsoT_E (α * gwIsoT_E.symm w + k)) =
      fun w => gwIsoT_mulL α w + gwIsoT_E k := by
    funext w; rw [map_add, gwIsoT_mulL_apply]
  rw [this]
  exact ((gwIsoT_mulL α).contDiff.add contDiff_const).contDiffAt

/-- **Its derivative is multiplication by `α`** in the charts. -/
lemma gwIsoT_mfderiv_of (hc : Continuous f) (hα : ‖α‖ ≤ 1)
    (hf : ∀ ζ, f (gwIsoT_pi P ζ) = gwIsoT_pi P (α * ζ)) (x : GwIsoTor P) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x = gwIsoT_mulL α := by
  have hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x :=
    (gwIsoT_contMDiff_of hc hα hf x).mdifferentiableAt (by simp)
  obtain ⟨k, hk⟩ := gwIsoT_written_eventually hc hα hf x
  rw [hmd.mfderiv]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact (gwIsoT_hasFDerivAt_affine hk).fderiv

end Lift

/-- `π(-ζ) = -π(ζ)`. -/
lemma gwIsoT_neg_pi (ζ : ℂ) : -gwIsoT_pi P ζ = gwIsoT_pi P (-1 * ζ) := by
  rw [neg_one_mul, map_neg]

/-- **The involution `x ↦ -x` of `T`**, induced by `ζ ↦ -ζ`, as a diffeomorphism. -/
def gwIsoT_neg_diffeo : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GwIsoTor P) (GwIsoTor P) ∞ where
  toEquiv := Equiv.neg _
  contMDiff_toFun := gwIsoT_contMDiff_of continuous_neg (by simp) (gwIsoT_neg_pi P)
  contMDiff_invFun := gwIsoT_contMDiff_of continuous_neg (by simp) (gwIsoT_neg_pi P)

lemma gwIsoT_neg_diffeo_apply (x : GwIsoTor P) : gwIsoT_neg_diffeo P x = -x := rfl

lemma gwIsoT_neg_mfderiv (x : GwIsoTor P) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_neg_diffeo P) x = gwIsoT_mulL (-1) :=
  gwIsoT_mfderiv_of (f := fun y => -y) continuous_neg (by simp) (gwIsoT_neg_pi P) x

/-- **`x ↦ -x` is holomorphic**: its derivative commutes with `j`. -/
theorem gwIsoT_neg_holo (x : GwIsoTor P) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_neg_diffeo P) x).comp ((gwIsoT_j P).J x) =
      ((gwIsoT_j P).J (gwIsoT_neg_diffeo P x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_neg_diffeo P) x) := by
  rw [gwIsoT_neg_mfderiv, gwIsoT_j_apply, gwIsoT_j_apply]
  exact gwIsoT_mulL_Jc _

/-! ## 5. The torus is not simply connected -/

/-- A space with a continuous map to `S¹` and a loop going once around `S¹` under it is not
simply connected: the lift of the loop to `ℝ` is the path `t ↦ t`, from `0` to `1`. -/
theorem gwIsoT_not_simplyConnected_of {T : Type} [TopologicalSpace T] (g : C(T, UnitAddCircle))
    {x : T} (γ : Path x x) (hγ : ∀ t : unitInterval, g (γ t) = ((t : ℝ) : UnitAddCircle)) :
    ¬ SimplyConnectedSpace T := by
  intro hT
  have H := (SimplyConnectedSpace.paths_homotopic γ (Path.refl x)).map g
  have cov : IsCoveringMap ((↑) : ℝ → UnitAddCircle) := AddCircle.isCoveringMap_coe 1
  have hgx : g x = ((0 : ℝ) : UnitAddCircle) := by
    have := hγ 0
    rwa [γ.source] at this
  have h₀ : (γ.map g.continuous).toContinuousMap 0 = ((0 : ℝ) : UnitAddCircle) := by
    change g (γ 0) = _
    rw [γ.source, hgx]
  have h₁ : ((Path.refl x).map g.continuous).toContinuousMap 0 = ((0 : ℝ) : UnitAddCircle) := by
    change g x = _
    exact hgx
  have e := cov.liftPath_apply_one_eq_of_homotopicRel H 0 h₀ h₁
  have l0 : (fun t : unitInterval => (t : ℝ)) =
      cov.liftPath (γ.map g.continuous).toContinuousMap 0 h₀ :=
    (cov.eq_liftPath_iff _).2 ⟨continuous_subtype_val, funext fun t => (hγ t).symm, rfl⟩
  have l1 : (fun _ : unitInterval => (0 : ℝ)) =
      cov.liftPath ((Path.refl x).map g.continuous).toContinuousMap 0 h₁ :=
    (cov.eq_liftPath_iff _).2 ⟨continuous_const, funext fun t => hgx.symm, rfl⟩
  have e1 := congrFun l0 1
  have e2 := congrFun l1 1
  simp only [Set.Icc.coe_one] at e1
  rw [← e1, ← e2] at e
  exact one_ne_zero e

/-- The loop `t ↦ ([t], 0)` of `T`. -/
def gwIsoT_loop : Path (0 : GwIsoTor P) 0 where
  toFun t := gwIsoT_mk P t 0
  continuous_toFun := (gwIsoT_continuous_mk P).comp (continuous_subtype_val.prodMk continuous_const)
  source' := rfl
  target' := by
    change gwIsoT_mk P ((1 : unitInterval) : ℝ) 0 = gwIsoT_mk P 0 0
    rw [gwIsoT_mk_eq_iff]
    simp only [Set.Icc.coe_one, and_true]
    exact AddCircle.coe_period (p := (1 : ℝ))

/-- The first factor `T → S¹`. -/
def gwIsoT_fst : C(GwIsoTor P, UnitAddCircle) := ⟨fun x => (show UnitAddCircle × UnitAddCircle
  from x).1, continuous_fst⟩

lemma gwIsoT_fst_loop (t : unitInterval) :
    gwIsoT_fst P (gwIsoT_loop P t) = ((t : ℝ) : UnitAddCircle) := rfl

/-- **The torus is not simply connected.** -/
theorem gwIsoT_not_simplyConnected : ¬ SimplyConnectedSpace (GwIsoTor P) :=
  gwIsoT_not_simplyConnected_of (gwIsoT_fst P) (gwIsoT_loop P) (gwIsoT_fst_loop P)

end GWMemoir
