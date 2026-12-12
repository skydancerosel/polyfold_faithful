import GWMemoir.P1NCFTrans

/-!
# The operator along the centre of a ghost-bubble chart: index and transversality from the kernel

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and Theorem 1.12, for genus `0`, three marked points, `Q = ℙ¹ = S²`, at the centre `u₀` of the
chart of a stratum `D_{ij}`.

The Cauchy–Riemann section of the chart is `(a, v) ↦ ∂̄(⊕_a exp_{u₀} v)` on `ℂ ⊕ E_{u₀}`.  The
gluing profile is flat at `a = 0`, so its linearization at `0` is `(a, v) ↦ D_{u₀} v`, with
`D_{u₀}` the Cauchy–Riemann operator along `u₀` on `E_{u₀}`.  This file derives the Fredholm
statements of the linearization from two properties of an sc-operator `D` on `E_{u₀}`:

* its kernel is the space `p1ncK` of the holomorphic fields along `u₀` vanishing at the
  stabilization point;
* it is onto on every level.

## Main results

* **`p1ncl_isScFredholm_of_onto`**: an sc-operator which is onto on every level, with a
  finite-dimensional kernel of smooth points, is sc-Fredholm of index `dim ker`;
* `p1nclT V D`: the sc-operator `(a, v) ↦ D v` on `V ⊕ E`; **`p1nclT_isScFredholm`**: under the
  same hypotheses it is sc-Fredholm of index `dim V + dim ker D`;
* `P1NCLKer D`: the kernel of `D` is `p1ncK`; `P1NCLKer.of_factor`: the property passes to a
  restriction of the codomain;
* **`p1ncl_index`**: an sc-operator `D` on `E_{u₀}` with kernel `p1ncK`, onto on every level, is
  sc-Fredholm of index `4`;
* **`p1ncl_transversal`**: then `T(a, v) = D v` is sc-Fredholm of index `6`, satisfies
  `P1NCKerHol`, and has the conclusions of `GWMemoir.p1nc_transversal`;
* `p1ncl_transversal_witness`: the hypotheses can be met jointly.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Sc-operators onto on every level -/

section General

variable {E F : ScBanach}

/-- An sc-operator which is onto on every level, with a kernel of smooth points, is
regularizing. -/
theorem p1ncl_isRegularizing_of_onto (D : ScOperator E F) (hs : ∀ m, Surjective (D m))
    (hk : LinearMap.ker (D 0 : E 0 →ₗ[ℝ] F 0) ≤ E.smooth) : D.IsRegularizing := by
  rintro m e ⟨y, hy⟩
  obtain ⟨x, hx⟩ := hs m y
  have h1 : e - E.toBase m x ∈ LinearMap.ker (D 0 : E 0 →ₗ[ℝ] F 0) := by
    rw [LinearMap.mem_ker]
    change D 0 (e - E.toBase m x) = 0
    rw [map_sub, ← D.toBase_comm, hx]
    exact sub_eq_zero.2 hy.symm
  obtain ⟨z, hz⟩ := (ScScale.mem_smooth_iff _).1 (hk h1) m
  exact ⟨z + x, by rw [map_add, hz, sub_add_cancel]⟩

/-- A continuous linear map onto a Banach space with a finite-dimensional kernel is Fredholm of
index `dim ker`. -/
theorem p1ncl_isFredholm_of_onto {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : X →L[ℝ] Y)
    (hs : Surjective u) [FiniteDimensional ℝ (LinearMap.ker (u : X →ₗ[ℝ] Y))] :
    u.IsFredholm ∧ fredholmIndex u = finrank ℝ (LinearMap.ker (u : X →ₗ[ℝ] Y)) := by
  have hr : LinearMap.range (u : X →ₗ[ℝ] Y) = ⊤ := LinearMap.range_eq_top.2 hs
  have hsub : Subsingleton (Y ⧸ LinearMap.range (u : X →ₗ[ℝ] Y)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact (Submodule.Quotient.eq _).2 (hr ▸ Submodule.mem_top)
  refine ⟨isFredholm_of_banach _ inferInstance ?_ inferInstance, ?_⟩
  · have hc : IsClosed ((⊤ : Submodule ℝ Y) : Set Y) := isClosed_univ
    rw [← hr] at hc
    exact hc
  · have hc : finrank ℝ (Y ⧸ LinearMap.range (u : X →ₗ[ℝ] Y)) = 0 :=
      finrank_zero_of_subsingleton
    unfold fredholmIndex linIndex
    rw [hc]
    push_cast; ring

/-- **An sc-operator which is onto on every level, with a finite-dimensional kernel of smooth
points, is sc-Fredholm of index `dim ker`.** -/
theorem p1ncl_isScFredholm_of_onto (D : ScOperator E F) (hs : ∀ m, Surjective (D m))
    [FiniteDimensional ℝ (LinearMap.ker (D 0 : E 0 →ₗ[ℝ] F 0))]
    (hk : LinearMap.ker (D 0 : E 0 →ₗ[ℝ] F 0) ≤ E.smooth) :
    IsScFredholm D ∧ scIndex D = finrank ℝ (LinearMap.ker (D 0 : E 0 →ₗ[ℝ] F 0)) := by
  obtain ⟨hF, hi⟩ := p1ncl_isFredholm_of_onto (D 0) (hs 0)
  exact ⟨isScFredholm_iff.2 ⟨hF, p1ncl_isRegularizing_of_onto D hs hk⟩,
    (scIndex_eq_fredholmIndex D).trans hi⟩

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The sc-operator `V ⊕ E → F`, `(a, v) ↦ D v`.** -/
def p1nclT (D : ScOperator E F) : ScOperator ((ScBanach.const V).prod E) F where
  lvl m := (D m).comp (ContinuousLinearMap.snd ℝ V (E m))
  incl_comm m x := D.incl_comm m x.2

lemma p1nclT_apply (D : ScOperator E F) (m : ℕ) (e : ((ScBanach.const V).prod E) m) :
    p1nclT V D m e = D m e.2 := rfl

/-- The kernel of `(a, v) ↦ D v`, as `V × ker D`. -/
def p1nclTKer (D : ScOperator E F) :
    LinearMap.ker (p1nclT V D 0 : ((ScBanach.const V).prod E) 0 →ₗ[ℝ] F 0) ≃ₗ[ℝ]
      V × LinearMap.ker (D 0 : E 0 →ₗ[ℝ] F 0) where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun q := ⟨(q.1, (q.2 : E 0)), q.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`(a, v) ↦ D v` is sc-Fredholm of index `dim V + dim ker D`** and onto on every level, for
`D` onto on every level with a finite-dimensional kernel of smooth points. -/
theorem p1nclT_isScFredholm (D : ScOperator E F) (hs : ∀ m, Surjective (D m))
    [FiniteDimensional ℝ (LinearMap.ker (D 0 : E 0 →ₗ[ℝ] F 0))]
    (hk : LinearMap.ker (D 0 : E 0 →ₗ[ℝ] F 0) ≤ E.smooth) :
    IsScFredholm (p1nclT V D) ∧
      scIndex (p1nclT V D) =
        (finrank ℝ V : ℤ) + finrank ℝ (LinearMap.ker (D 0 : E 0 →ₗ[ℝ] F 0)) := by
  have hsT : ∀ m, Surjective (p1nclT V D m) := fun m y => by
    obtain ⟨x, hx⟩ := hs m y
    exact ⟨((0 : V), x), hx⟩
  have hfin : FiniteDimensional ℝ (LinearMap.ker
      (p1nclT V D 0 : ((ScBanach.const V).prod E) 0 →ₗ[ℝ] F 0)) :=
    (p1nclTKer V D).symm.finiteDimensional
  obtain ⟨hF, hi⟩ := p1ncl_isFredholm_of_onto (p1nclT V D 0) (hsT 0)
  refine ⟨isScFredholm_iff.2 ⟨hF, ?_⟩, ?_⟩
  · rintro m e ⟨y, hy⟩
    obtain ⟨x, hx⟩ := p1ncl_isRegularizing_of_onto D hs hk m e.2 ⟨y, hy⟩
    refine ⟨(e.1, x), ?_⟩
    rw [ScBanach.prod_toBase, ScBanach.const_toBase]
    exact Prod.ext rfl hx
  · rw [scIndex_eq_fredholmIndex, hi, (p1nclTKer V D).finrank_eq, finrank_prod]
    push_cast; ring

end General

/-! ## 2. The operator along `u₀` -/

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The kernel of `D` is the space of the holomorphic fields along `u₀` vanishing at the
stabilization point.** -/
def P1NCLKer {F : ScBanach} (D : ScOperator EU F) : Prop :=
  ∀ v : EU 0, D 0 v = 0 ↔ P1NCHol (p1NEta hA δ h0 hmono hD v)

variable {hA δ h0 hmono hD} in
lemma P1NCLKer.ker_eq {F : ScBanach} {D : ScOperator EU F} (hker : P1NCLKer hA δ h0 hmono hD D) :
    LinearMap.ker (D 0 : EU 0 →ₗ[ℝ] F 0) = p1ncK hA δ h0 hmono hD :=
  Submodule.ext fun v => hker v

variable {hA δ h0 hmono hD} in
/-- The kernel property passes to a factor: if `D = ι ∘ D'` on level `0` with `ι` injective,
and the kernel of `D` is the space of the holomorphic fields, then so is the kernel of `D'`.
(For an operator with values in the fibre blocks and its restriction of the codomain to a
subspace of the fibre blocks.) -/
theorem P1NCLKer.of_factor {F F' : ScBanach} {D : ScOperator EU F} {D' : ScOperator EU F'}
    (ι : F' 0 →ₗ[ℝ] F 0) (hι : Injective ι) (h : ∀ v, D 0 v = ι (D' 0 v))
    (hker : P1NCLKer hA δ h0 hmono hD D) : P1NCLKer hA δ h0 hmono hD D' := fun v => by
  rw [← hker v, h v]
  exact ⟨fun h' => by rw [h', map_zero], fun h' => hι (h'.trans (map_zero ι).symm)⟩

/-- **Index `4`**: an sc-operator on `E_{u₀}` whose kernel is the space of the holomorphic
fields and which is onto on every level is sc-Fredholm of index `4`, for weights below
`2π`. -/
theorem p1ncl_index (hδ : ∀ m, δ m < 2 * Real.pi) {F : ScBanach} (D : ScOperator EU F)
    (hker : P1NCLKer hA δ h0 hmono hD D) (hs : ∀ m, Surjective (D m)) :
    IsScFredholm D ∧ scIndex D = 4 := by
  have e := hker.ker_eq
  have hfin : FiniteDimensional ℝ (LinearMap.ker (D 0 : EU 0 →ₗ[ℝ] F 0)) := by
    rw [e]
    exact Module.finite_of_finrank_pos
      (by rw [p1ncK_finrank hA δ h0 hmono hD (hδ 0)]; norm_num)
  have hk : LinearMap.ker (D 0 : EU 0 →ₗ[ℝ] F 0) ≤ (EU).smooth := by
    rw [e]; exact p1ncK_le_smooth hA δ h0 hmono hD hδ
  obtain ⟨hF, hi⟩ := p1ncl_isScFredholm_of_onto D hs hk
  refine ⟨hF, ?_⟩
  rw [hi, e, p1ncK_finrank hA δ h0 hmono hD (hδ 0)]
  rfl

/-- **The linearization `T(a, v) = D v` at the centre of the chart**: for an sc-operator `D`
on `E_{u₀}` whose kernel is the space of the holomorphic fields and which is onto on every
level, `T` is sc-Fredholm of index `6` on `ℂ ⊕ E_{u₀}`, the elements `(0, v)` of its kernel are
holomorphic fields, and the conclusions of `GWMemoir.p1nc_transversal` hold: `T` is onto, its
kernel has dimension `6`, the holomorphic fields form a space of dimension `4` in the kernel,
and every `a ∈ ℂ` is the first component of an element of the kernel. -/
theorem p1ncl_transversal (hδ : ∀ m, δ m < 2 * Real.pi) {F : ScBanach} (D : ScOperator EU F)
    (hker : P1NCLKer hA δ h0 hmono hD D) (hs : ∀ m, Surjective (D m)) :
    IsScFredholm (p1nclT ℂ D) ∧ scIndex (p1nclT ℂ D) = 6 ∧
      P1NCKerHol hA δ h0 hmono hD (p1nclT ℂ D) ∧
      Surjective (p1nclT ℂ D 0) ∧
      finrank ℝ (LinearMap.ker
        (p1nclT ℂ D 0 : ((ScBanach.const ℂ).prod EU) 0 →ₗ[ℝ] F 0)) = 6 ∧
      finrank ℝ (p1ncK hA δ h0 hmono hD) = 4 ∧
      (∀ v ∈ p1ncK hA δ h0 hmono hD, p1nclT ℂ D 0 ((0 : ℂ), v) = 0) ∧
      ∀ a : ℂ, ∃ v : EU 0, p1nclT ℂ D 0 (a, v) = 0 := by
  have e := hker.ker_eq
  have hfin : FiniteDimensional ℝ (LinearMap.ker (D 0 : EU 0 →ₗ[ℝ] F 0)) := by
    rw [e]
    exact Module.finite_of_finrank_pos
      (by rw [p1ncK_finrank hA δ h0 hmono hD (hδ 0)]; norm_num)
  have hk : LinearMap.ker (D 0 : EU 0 →ₗ[ℝ] F 0) ≤ (EU).smooth := by
    rw [e]; exact p1ncK_le_smooth hA δ h0 hmono hD hδ
  obtain ⟨hF, hi⟩ := p1nclT_isScFredholm ℂ D hs hk
  have hi6 : scIndex (p1nclT ℂ D) = 6 := by
    rw [hi, e, p1ncK_finrank hA δ h0 hmono hD (hδ 0), Complex.finrank_real_complex]
    rfl
  have hhol : P1NCKerHol hA δ h0 hmono hD (p1nclT ℂ D) := fun v hv => (hker v).1 hv
  exact ⟨hF, hi6, hhol, p1nc_transversal hA δ h0 hmono hD _ hF hi6 hhol⟩

end Chart

/-! ## 3. The hypotheses can be met -/

/-- **The hypotheses of `p1ncl_index` and `p1ncl_transversal` can be met jointly**: an atlas
with the standard neck charts, the weights `δ_m = π - 1/(m+2)`, the density of the smooth
sections, and an sc-operator on `E_{u₀}` with kernel `p1ncK`, onto on every level: the
projection along `p1ncK` onto an sc-complement. -/
theorem p1ncl_transversal_witness :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
      (F : ScBanach) (D : ScOperator (p1NEuSc hA δ h0 hmono hD) F),
      (∀ m, δ m < 2 * Real.pi) ∧ P1NCLKer hA δ h0 hmono hD D ∧ ∀ m, Surjective (D m) := by
  obtain ⟨A, hA, -, -, hD, -⟩ := p1n_exists_chart
  have hδ : ∀ m, nodeWeights m < 2 * Real.pi := nodeWeights_spec.2.2
  obtain ⟨G, hG⟩ := (p1NEuSc hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    hD).proposition_1_1_7 (p1ncK hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD)
    (p1ncK_le_smooth hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD hδ)
  have h := hG.symm
  refine ⟨A, hA, nodeWeights, nodeWeights_spec.1.le, nodeWeights_spec.2.1, hD, h.left,
    p1ncfProj h, hδ, fun v => p1ncfProj_eq_zero_iff h v, fun m y => ?_⟩
  exact ⟨(y.1 : _), h.proj_apply_left m y.2⟩

end GWMemoir
