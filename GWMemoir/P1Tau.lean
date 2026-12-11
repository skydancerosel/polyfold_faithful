import GWMemoir.Torus4Final3
import GWMemoir.NodeQSphere

/-!
# The form `τ = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` on `(S²)³`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (pp. 9–10:
the invariant `∫_{S(∂̄_J, λ)} γ^*(PD τ) ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`), for `Q = ℙ¹ = S²`, genus `0`
and `m = 3`; the sc-forms of a manifold are those of the 2021 book, p. 720 (`toScForm`).
`M̄_{0,3}` is a point, so `γ^*(PD τ) = 1` and the integrand is `ev^*τ` with
`τ = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` on `(S²)³`, `αᵢ` a closed `2`-form of integral `1` supported
in a small disc `D̄ᵢ` (a representative of the Poincaré dual of a point).

All bumps are read in one chart `χ̂ = R ∘ χ` of `S²` (`t4fChi` of `GWMemoir.Torus4Final3`,
`χ = nodeU_chart` the stereographic chart on `S² \ {−e₂}`, onto `ℝ²`): `βᵢ` is a smooth function
on `ℝ²` supported in `B̄(cᵢ, r)`, with `∫ βᵢ = 1`, the discs `B̄(cᵢ, r)` pairwise disjoint;
`bᵢ = βᵢ ∘ χ̂` (extended by `0`), `D̄ᵢ = χ̂⁻¹(B̄(cᵢ, r))`, `αᵢ = χ̂^*(βᵢ dy¹ ∧ dy²)`.

## What is formalized

* `P1DiscData` (centres, radius, bumps) and **`p1DiscData_nonempty`** (normed `ContDiffBump`s at
  `(0, 0), (3, 0), (6, 0)` of radius `1`).
* `P1DiscData.pt`, `disc`, `disjoint_disc`, `isCompact_disc`; `bump`, **`contMDiff_bump`**,
  `bump_support`.
* `p1_chartChangeDeriv_pi`: the chart changes of `(S²)³` act factorwise.
* `P1DiscData.formD` (any constant `D` in place of `det_B`), **`formD_contMDiff`**,
  **`formD_extDeriv`** (closed: its degree is the dimension `6`); `P1DiscData.form`
  (`D = det_B`, `B` the product basis `p1Basis`).
* **`p1Tau D`**: the sc-form `τ` on the polyfold `(S²)³ = powClass E2 S2 3`, closed
  (**`p1Tau_d`**).
* `form_eq_zero_of_not_mem`, **`eventually_form_eq_zero_of_eq`**: `τ` vanishes off
  `D̄₁ × D̄₂ × D̄₃`, hence near the big diagonal.
* **`form_frame`**: in the coordinates `χ̂³` the form reads `β₁(y₁) β₂(y₂) β₃(y₃) · det_B`;
  `mass D = ∫_{(ℝ²)³} β₁(y₁) β₂(y₂) β₃(y₃) dy`, **`mass_eq_prod`** (`= ∏ ∫ βᵢ`, Fubini) and
  **`mass_eq_one`**.
* `alpha` (`αᵢ`), `alpha_contMDiff`, `alpha_extDeriv`, `alpha_frame`;
  **`form_block`**: `τ_w(ι₀u₀₀, ι₀u₀₁, ι₁u₁₀, ι₁u₁₁, ι₂u₂₀, ι₂u₂₁) = Πᵢ αᵢ(wᵢ)(uᵢ₀, uᵢ₁)`, i.e.
  `τ = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` (`p1Basis_det_block`).
* **`alpha_eq_smul_omS2`**: `αᵢ = fᵢ · ω` for a function `fᵢ` supported in `D̄ᵢ` (`ω = omS2`).

## Readings

* The library has no integration of top forms over `S²` or `(S²)³`.  The integral of a form
  supported in the domain of one chart is read as the integral of its coefficient in that chart:
  `∫_{S²} αᵢ = ∫_{ℝ²} βᵢ = 1` and `∫_{(S²)³} τ = mass D = 1`, for the orientations of `χ̂` and of
  `χ̂³`.  The memoir's normalisation `∫ αᵢ = 1` for the orientation of `ω` differs from this one at
  most by the sign of `fᵢ`, a sign absorbed in the sign `ε` of the value (`GWMemoir.P1Inputs`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Disc data -/

/-- **Disc data on `S²`** for the three point classes, in the chart `χ̂ = t4fChi`. -/
structure P1DiscData where
  /-- The centres `cᵢ = χ̂(pᵢ)`. -/
  c : Fin 3 → E2
  /-- The common radius of the discs. -/
  r : ℝ
  r_pos : 0 < r
  /-- The closed discs `B̄(cᵢ, r)` are pairwise disjoint. -/
  sep : Pairwise fun i j => r + r < dist (c i) (c j)
  /-- The bumps `βᵢ` on `ℝ²`. -/
  β : Fin 3 → E2 → ℝ
  β_contDiff : ∀ i, ContDiff ℝ ∞ (β i)
  β_support : ∀ i, support (β i) ⊆ Metric.closedBall (c i) r
  /-- `∫_{ℝ²} βᵢ = 1`. -/
  β_integral : ∀ i, ∫ y, β i y = 1

/-- The centres of the witness. -/
def p1WitC (i : Fin 3) : E2 := EuclideanSpace.single 0 (3 * (i : ℝ))

lemma dist_p1WitC (i j : Fin 3) : dist (p1WitC i) (p1WitC j) = 3 * |(i : ℝ) - j| := by
  have h : p1WitC i - p1WitC j = EuclideanSpace.single 0 (3 * ((i : ℝ) - j)) := by
    ext k; by_cases hk : k = 0 <;> simp [p1WitC, hk, mul_sub]
  rw [dist_eq_norm, h, PiLp.norm_single, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]

/-- The bump of the witness. -/
def p1WitBumpF (i : Fin 3) : ContDiffBump (p1WitC i) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- **The disc data are satisfiable.** -/
theorem p1DiscData_nonempty : Nonempty P1DiscData := by
  refine ⟨⟨p1WitC, 1, one_pos, fun i j hij => ?_, fun i => (p1WitBumpF i).normed volume,
    fun i => (p1WitBumpF i).contDiff_normed, fun i => ?_, fun i => (p1WitBumpF i).integral_normed⟩⟩
  · show (1 : ℝ) + 1 < dist (p1WitC i) (p1WitC j)
    rw [dist_p1WitC]
    have h : (i : ℝ) ≠ j := fun h => hij (Fin.ext (by exact_mod_cast h))
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have hz : ((i : ℤ) - j) ≠ 0 := by
        intro hz; exact h (by exact_mod_cast (sub_eq_zero.1 hz))
      have := Int.one_le_abs hz
      exact_mod_cast this
    linarith
  · rw [(p1WitBumpF i).support_normed_eq]
    exact Metric.ball_subset_closedBall


/-! ## 2. Points, discs and bumps on `S²` -/

lemma t4fChi_target : t4fChi.target = univ := by
  ext z
  simp only [mem_univ, iff_true]
  change Complex.orthonormalBasisOneI.repr.toHomeomorph.symm z ∈ nodeU_chart.target
  exact mem_univ _

lemma t4fChi_symm_injective : Injective t4fChi.symm := fun z z' h => by
  rw [← t4fChi.right_inv (t4fChi_target ▸ mem_univ z : z ∈ t4fChi.target),
    ← t4fChi.right_inv (t4fChi_target ▸ mem_univ z' : z' ∈ t4fChi.target), h]

lemma t4fChi_symm_mem_source (z : E2) : t4fChi.symm z ∈ t4fChi.source :=
  t4fChi.map_target (t4fChi_target ▸ mem_univ z)

lemma contMDiffOn_t4fChi : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ t4fChi t4fChi.source :=
  contMDiffOn_of_mem_maximalAtlas t4fChi_mem

lemma contMDiff_t4fChi_symm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ t4fChi.symm := by
  intro z
  have h := contMDiffOn_symm_of_mem_maximalAtlas t4fChi_mem z (t4fChi_target ▸ mem_univ z)
  exact h.contMDiffAt (t4fChi.open_target.mem_nhds (t4fChi_target ▸ mem_univ z))

namespace P1DiscData

variable (D : P1DiscData)

/-- The point `pᵢ = χ̂⁻¹(cᵢ)` of `S²`. -/
def pt (i : Fin 3) : S2 := t4fChi.symm (D.c i)

/-- The closed disc `D̄ᵢ = χ̂⁻¹(B̄(cᵢ, r))` of `S²`. -/
def disc (i : Fin 3) : Set S2 := t4fChi.symm '' Metric.closedBall (D.c i) D.r

lemma pt_mem_disc (i : Fin 3) : D.pt i ∈ D.disc i :=
  ⟨D.c i, Metric.mem_closedBall_self D.r_pos.le, rfl⟩

lemma isCompact_disc (i : Fin 3) : IsCompact (D.disc i) :=
  (isCompact_closedBall _ _).image contMDiff_t4fChi_symm.continuous

lemma disc_subset_source (i : Fin 3) : D.disc i ⊆ t4fChi.source := by
  rintro _ ⟨z, -, rfl⟩
  exact t4fChi_symm_mem_source z

/-- **The discs are pairwise disjoint.** -/
lemma disjoint_disc {i j : Fin 3} (hij : i ≠ j) : Disjoint (D.disc i) (D.disc j) := by
  rw [disc, disc, disjoint_image_iff t4fChi_symm_injective]
  exact Metric.closedBall_disjoint_closedBall (D.sep hij)

/-- **The bump `bᵢ = βᵢ ∘ χ̂` on `S²`**, extended by `0` off the domain of `χ̂`. -/
def bump (i : Fin 3) (w : S2) : ℝ := by
  classical
  exact if w ∈ t4fChi.source then D.β i (t4fChi w) else 0

lemma bump_of_mem {i : Fin 3} {w : S2} (hw : w ∈ t4fChi.source) :
    D.bump i w = D.β i (t4fChi w) := by
  classical
  unfold bump
  exact if_pos hw

lemma bump_of_not_mem {i : Fin 3} {w : S2} (hw : w ∉ t4fChi.source) : D.bump i w = 0 := by
  classical
  unfold bump
  exact if_neg hw

lemma bump_symm (i : Fin 3) (z : E2) : D.bump i (t4fChi.symm z) = D.β i z := by
  rw [D.bump_of_mem (t4fChi_symm_mem_source z), t4fChi.right_inv (t4fChi_target ▸ mem_univ z)]

lemma bump_support (i : Fin 3) : support (D.bump i) ⊆ D.disc i := by
  intro w hw
  by_cases hs : w ∈ t4fChi.source
  · refine ⟨t4fChi w, ?_, t4fChi.left_inv hs⟩
    rw [mem_support, D.bump_of_mem hs] at hw
    exact D.β_support i hw
  · exact absurd (D.bump_of_not_mem hs) hw

lemma bump_tsupport (i : Fin 3) : tsupport (D.bump i) ⊆ D.disc i :=
  closure_minimal (D.bump_support i) (D.isCompact_disc i).isClosed

lemma bump_tsupport_subset (i : Fin 3) : tsupport (D.bump i) ⊆ t4fChi.source :=
  (D.bump_tsupport i).trans (D.disc_subset_source i)

/-- `bᵢ` is smooth on the domain of `χ̂`. -/
lemma bump_contMDiffAt_of_mem (i : Fin 3) {w : S2} (hw : w ∈ t4fChi.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (D.bump i) w := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun w => D.β i (t4fChi w)) w :=
    (D.β_contDiff i).contMDiff.contMDiffAt.comp w
      (contMDiffOn_t4fChi.contMDiffAt (t4fChi.open_source.mem_nhds hw))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [t4fChi.open_source.mem_nhds hw] with w' hw'
  exact D.bump_of_mem hw'

/-- **`bᵢ` is smooth on `S²`.** -/
theorem contMDiff_bump (i : Fin 3) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (D.bump i) := by
  intro w
  by_cases hw : w ∈ t4fChi.source
  · exact D.bump_contMDiffAt_of_mem i hw
  · have hw' : w ∉ tsupport (D.bump i) := fun h => hw (D.bump_tsupport_subset i h)
    refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw'] with w' hw''
    exact image_eq_zero_of_notMem_tsupport hw''

end P1DiscData

/-! ## 3. Chart changes of `(S²)³` -/

/-- The chart of `(S²)³` at `x`. -/
local notation "chart3" x => chartAt (ModelPi fun _ : Fin 3 => E2) x

lemma p1_differentiableAt_extendCoordChange {e e' : OpenPartialHomeomorph S2 E2}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2) {x : S2} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) :
    DifferentiableAt ℝ (𝓘(ℝ, E2).extendCoordChange e e') (e.extend 𝓘(ℝ, E2) x) :=
  t4f_differentiableAt_extendCoordChange he he' hx hx'

/-- **The chart changes of `(S²)³` act factorwise.** -/
theorem p1_chartChangeDeriv_pi {x y z : Fin 3 → S2} (hx : z ∈ (chart3 x).source)
    (hy : z ∈ (chart3 y).source) :
    chartChangeDeriv (powModel E2 3) (chart3 x) (chart3 y) z =
      ContinuousLinearMap.piMap fun i =>
        chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 (x i)) (chartAt E2 (y i)) (z i) := by
  unfold chartChangeDeriv
  simp only [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  have hfun : ⇑((powModel E2 3).extendCoordChange (chart3 x) (chart3 y)) =
      fun u i => 𝓘(ℝ, E2).extendCoordChange (chartAt E2 (x i)) (chartAt E2 (y i)) (u i) := rfl
  have hpt : (chart3 x).extend (powModel E2 3) z =
      fun i => (chartAt E2 (x i)).extend 𝓘(ℝ, E2) (z i) := rfl
  rw [hfun, hpt]
  refine HasFDerivAt.fderiv ?_
  refine hasFDerivAt_pi.2 fun i => ?_
  exact (p1_differentiableAt_extendCoordChange (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas _) (hx i (mem_univ i)) (hy i (mem_univ i))).hasFDerivAt.comp
    (fun j => (chartAt E2 (x j)).extend 𝓘(ℝ, E2) (z j)) (hasFDerivAt_apply i _)

/-- `piMap A = Σᵢ ιᵢ ∘ Aᵢ ∘ prᵢ`. -/
lemma p1_piMap_eq_sum (A : Fin 3 → E2 →L[ℝ] E2) :
    ContinuousLinearMap.piMap A = ∑ i, (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => E2) i).comp
      ((A i).comp (ContinuousLinearMap.proj i)) := by
  ext u j : 2
  simp [Finset.sum_apply, Pi.single_apply]

/-- A smooth family of `piMap`s. -/
lemma p1_contDiffOn_piMap {S : Set (Fin 3 → E2)} {G : Fin 3 → E2 → E2 →L[ℝ] E2}
    (hG : ∀ i, ContDiffOn ℝ ∞ (fun y : Fin 3 → E2 => G i (y i)) S) :
    ContDiffOn ℝ ∞ (fun y : Fin 3 → E2 => ContinuousLinearMap.piMap fun i => G i (y i)) S := by
  simp_rw [p1_piMap_eq_sum]
  exact ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp ((hG i).clm_comp contDiffOn_const)

/-! ## 4. The form -/

/-- The derivative of `χ̂` at `w`, read in the chart at `w`. -/
abbrev p1Dchi (w : S2) : E2 →L[ℝ] E2 := chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 w) t4fChi w

/-- `Dχ̂ × Dχ̂ × Dχ̂` at `w ∈ (S²)³`. -/
abbrev p1A (w : Fin 3 → S2) : (Fin 3 → E2) →L[ℝ] (Fin 3 → E2) :=
  ContinuousLinearMap.piMap fun i => p1Dchi (w i)

namespace P1DiscData

variable (D : P1DiscData) {k : ℕ}

/-- **The form `(b₁ ⊗ b₂ ⊗ b₃) · D ∘ (Dχ̂)³` on `(S²)³`**, for any constant `D`. -/
def formD (Dt : (Fin 3 → E2) [⋀^Fin k]→L[ℝ] ℝ) : ManifoldForm (powModel E2 3) (Fin 3 → S2) k :=
  fun w => (∏ i, D.bump i (w i)) • Dt.compContinuousLinearMap (p1A w)

lemma formD_apply (Dt : (Fin 3 → E2) [⋀^Fin k]→L[ℝ] ℝ) (w : Fin 3 → S2)
    (v : Fin k → Fin 3 → E2) :
    D.formD Dt w v = (∏ i, D.bump i (w i)) * Dt (fun j => p1A w (v j)) := rfl

/-- **The expression of `formD` in the chart at `x₀`.** -/
theorem formD_chartForm (Dt : (Fin 3 → E2) [⋀^Fin k]→L[ℝ] ℝ) (x₀ : Fin 3 → S2)
    {y : Fin 3 → E2} (hy : y ∈ (extChartAt (powModel E2 3) x₀).target) :
    ManifoldForm.chartForm (powModel E2 3) (chart3 x₀) (D.formD Dt) y =
      (∏ i, D.bump i ((extChartAt 𝓘(ℝ, E2) (x₀ i)).symm (y i))) •
        Dt.compContinuousLinearMap (ContinuousLinearMap.piMap fun i =>
          chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 (x₀ i)) t4fChi
            ((extChartAt 𝓘(ℝ, E2) (x₀ i)).symm (y i))) := by
  set p := (extChartAt (powModel E2 3) x₀).symm y with hp
  have hps : p ∈ (chart3 x₀).source := by
    rw [← extChartAt_source (I := powModel E2 3)]
    exact (extChartAt (powModel E2 3) x₀).map_target hy
  have hpi : ∀ i, p i = (extChartAt 𝓘(ℝ, E2) (x₀ i)).symm (y i) := fun _ => rfl
  have hcc := p1_chartChangeDeriv_pi hps (mem_chart_source _ p)
  ext v
  rw [ManifoldForm.chartForm_apply]
  change D.formD Dt p (chartChangeDeriv (powModel E2 3) (chart3 x₀) (chart3 p) p ∘ v) = _
  rw [hcc]
  simp_rw [← hpi]
  by_cases hall : ∀ i, p i ∈ t4fChi.source
  · have key : ∀ u : Fin 3 → E2, p1A p (ContinuousLinearMap.piMap (fun i =>
        chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 (x₀ i)) (chartAt E2 (p i)) (p i)) u) =
        ContinuousLinearMap.piMap (fun i =>
          chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 (x₀ i)) t4fChi (p i)) u := fun u => by
      funext i
      exact chartChangeDeriv_comp_apply (n := ∞) (by simp)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) (x₀ i))
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) (p i)) t4fChi_mem (hps i (mem_univ i))
        (mem_chart_source E2 (p i)) (hall i) (u i)
    exact congrArg (fun t => (∏ i, D.bump i (p i)) • Dt t) (funext fun j => key (v j))
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have h0 : ∏ j, D.bump j (p j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
      (D.bump_of_not_mem hi)
    simp only [formD, h0, zero_smul]
    rfl

/-- **`formD` is `C^∞`.** -/
theorem formD_contMDiff (Dt : (Fin 3 → E2) [⋀^Fin k]→L[ℝ] ℝ) :
    ManifoldForm.ContMDiffForm (powModel E2 3) ∞ (D.formD Dt) := fun x₀ => by
  set e : Fin 3 → PartialEquiv S2 E2 := fun i => extChartAt 𝓘(ℝ, E2) (x₀ i) with he
  have hT : ∀ y ∈ (extChartAt (powModel E2 3) x₀).target, ∀ i, y i ∈ (e i).target := by
    intro y hy i
    simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_target] at hy
    exact ⟨by simp, hy.2 i (mem_univ i)⟩
  refine ContDiffOn.congr ?_ (fun y hy => D.formD_chartForm Dt x₀ hy)
  apply contDiffOn_of_locally_contDiffOn
  intro y hy
  have hy' := hT y hy
  by_cases hall : ∀ i, (e i).symm (y i) ∈ t4fChi.source
  · set S : Fin 3 → Set E2 := fun i => (e i).target ∩ (e i).symm ⁻¹' t4fChi.source
    have hSo : ∀ i, IsOpen (S i) := fun i =>
      (continuousOn_extChartAt_symm (x₀ i)).isOpen_inter_preimage
        (isOpen_extChartAt_target (x₀ i)) t4fChi.open_source
    refine ⟨⋂ i, (fun y : Fin 3 → E2 => y i) ⁻¹' S i,
      isOpen_iInter_of_finite fun i => (hSo i).preimage (continuous_apply i),
      mem_iInter.2 fun i => ⟨hy' i, hall i⟩, ?_⟩
    have hb : ∀ i, ContDiffOn ℝ ∞ (fun z => D.bump i ((e i).symm z)) (S i) := fun i => by
      rw [← contMDiffOn_iff_contDiffOn]
      intro z hz
      exact (D.bump_contMDiffAt_of_mem i hz.2).comp_contMDiffWithinAt z
        (((contMDiffOn_extChartAt_symm (n := ∞) (x₀ i)) z hz.1).mono inter_subset_left)
    have hb' : ContDiffOn ℝ ∞ (fun y : Fin 3 → E2 => ∏ i, D.bump i ((e i).symm (y i)))
        (⋂ i, (fun y : Fin 3 → E2 => y i) ⁻¹' S i) :=
      contDiffOn_prod fun i _ => (hb i).comp (contDiff_apply ℝ E2 i).contDiffOn
        fun _ h => mem_iInter.1 h i
    have hF' : ContDiffOn ℝ ∞ (fun y : Fin 3 → E2 => ContinuousLinearMap.piMap fun i =>
        chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 (x₀ i)) t4fChi ((e i).symm (y i)))
        (⋂ i, (fun y : Fin 3 → E2 => y i) ⁻¹' S i) :=
      p1_contDiffOn_piMap (G := fun i z =>
        chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 (x₀ i)) t4fChi ((e i).symm z)) fun i =>
        (t4f_ccd_contDiffOn (x₀ i)).comp (contDiff_apply ℝ E2 i).contDiffOn
          fun _ h => mem_iInter.1 h i
    exact (hb'.smul (contDiffOn_const.compContinuousLinearMap' hF')).mono inter_subset_right
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hq' : (e i).symm (y i) ∉ tsupport (D.bump i) := fun h => hi (D.bump_tsupport_subset i h)
    set V := (e i).target ∩ (e i).symm ⁻¹' (tsupport (D.bump i))ᶜ
    have hVo : IsOpen V :=
      (continuousOn_extChartAt_symm (x₀ i)).isOpen_inter_preimage
        (isOpen_extChartAt_target (x₀ i)) (isClosed_tsupport _).isOpen_compl
    refine ⟨(fun y : Fin 3 → E2 => y i) ⁻¹' V, hVo.preimage (continuous_apply i),
      ⟨hy' i, hq'⟩, ?_⟩
    refine (contDiffOn_const (c := (0 : (Fin 3 → E2) [⋀^Fin k]→L[ℝ] ℝ))).congr fun y' hy' => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show D.bump i ((e i).symm (y' i)) = 0 from
      image_eq_zero_of_notMem_tsupport hy'.2.2),
      zero_smul]

lemma finrank_p1 : Module.finrank ℝ (Fin 3 → E2) = 6 := by
  rw [Module.finrank_pi_fintype, finrank_euclideanSpace, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- An alternating map of degree `7` on `(ℝ²)³` vanishes. -/
lemma p1_alt_eq_zero (f : (Fin 3 → E2) [⋀^Fin (6 + 1)]→L[ℝ] ℝ) : f = 0 := by
  ext v
  refine f.toAlternatingMap.map_linearDependent v fun hli => ?_
  have h := hli.fintype_card_le_finrank
  rw [finrank_p1, Fintype.card_fin] at h
  omega

/-- **`formD` is closed** in degree `6 = dim (S²)³`. -/
theorem formD_extDeriv (Dt : (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ) :
    ManifoldForm.extDeriv (D.formD Dt) = 0 :=
  funext fun _ => p1_alt_eq_zero _

end P1DiscData

/-! ## 5. The basis, `τ` and its closedness -/

/-- The indexing `(i, a) ↦ 2i + a` of the coordinates of `(ℝ²)³`. -/
def p1Idx : (Σ _ : Fin 3, Fin 2) ≃ Fin 6 :=
  (Equiv.sigmaEquivProd (Fin 3) (Fin 2)).trans finProdFinEquiv

/-- **The basis `B` of `(ℝ²)³`**: `e_{(i, a)}` is the standard basis vector `e_a` of the `i`-th
factor, ordered as `e₀^{(0)}, e₁^{(0)}, e₀^{(1)}, …` (the product orientation). -/
def p1Basis : Module.Basis (Fin 6) ℝ (Fin 3 → E2) :=
  (Pi.basis fun _ : Fin 3 => (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex p1Idx

/-- `det` of a basis as a continuous alternating map. -/
def p1Det {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (b : Module.Basis ι ℝ F) : F [⋀^ι]→L[ℝ] ℝ :=
  { b.det with
    cont := by
      have h : (fun v => b.det v) = fun v => (b.toMatrix v).det := funext fun v => b.det_apply v
      change Continuous fun v => b.det v
      rw [h]
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      simp only [Module.Basis.toMatrix_apply]
      exact ((LinearMap.continuous_of_finiteDimensional (b.coord i)).comp (continuous_apply j)) }

@[simp] lemma p1Det_apply {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (b : Module.Basis ι ℝ F) (v : ι → F) :
    p1Det b v = b.det v := rfl

namespace P1DiscData

variable (D : P1DiscData)

/-- **The form `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃`** on `(S²)³`:
`w ↦ b₁(w₁) b₂(w₂) b₃(w₃) · det_B ∘ (Dχ̂(w₁) × Dχ̂(w₂) × Dχ̂(w₃))`. -/
abbrev form : ManifoldForm (powModel E2 3) (Fin 3 → S2) 6 := D.formD (p1Det p1Basis)

lemma form_apply (w : Fin 3 → S2) :
    D.form w = (∏ i, D.bump i (w i)) • (p1Det p1Basis).compContinuousLinearMap (p1A w) := rfl

end P1DiscData

/-- **The sc-form `τ = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃`** on the polyfold `(S²)³` (2021 p. 720). -/
abbrev p1Tau (D : P1DiscData) : PolyfoldClass.ScForm (powClass E2 S2 3) 6 :=
  toScForm (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift D.form (D.formD_contMDiff _)

/-- **`τ` is closed.** -/
theorem p1Tau_d (D : P1DiscData) : PolyfoldClass.ScForm.d (p1Tau D) = 0 :=
  d_toScForm_eq_zero Homeomorph.ulift (D.formD_contMDiff _)
    (extD_formFamily_eq_zero Homeomorph.ulift (D.formD_contMDiff _) (D.formD_extDeriv _))

/-! ## 6. Support and value -/

namespace P1DiscData

variable (D : P1DiscData)

/-- **`τ` vanishes off `D̄₁ × D̄₂ × D̄₃`.** -/
theorem form_eq_zero_of_not_mem {w : Fin 3 → S2} (hw : w ∉ Set.pi univ D.disc) : D.form w = 0 := by
  simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hw
  obtain ⟨i, hi⟩ := hw
  rw [form_apply, Finset.prod_eq_zero (Finset.mem_univ i)
    (notMem_support.1 fun h => hi (D.bump_support i h)), zero_smul]
  rfl

lemma isCompact_pi_disc : IsCompact (Set.pi univ D.disc) :=
  isCompact_univ_pi D.isCompact_disc

/-- **`τ` vanishes near the big diagonal**: near every `w` with `wᵢ = wⱼ`, `i ≠ j`. -/
theorem eventually_form_eq_zero_of_eq {w : Fin 3 → S2} {i j : Fin 3} (hij : i ≠ j)
    (hw : w i = w j) : ∀ᶠ w' in 𝓝 w, D.form w' = 0 := by
  have hnot : w ∉ Set.pi univ D.disc := fun h =>
    Set.disjoint_left.1 (D.disjoint_disc hij) (h i (mem_univ i)) (hw ▸ h j (mem_univ j))
  filter_upwards [D.isCompact_pi_disc.isClosed.isOpen_compl.mem_nhds hnot] with w' hw'
  exact D.form_eq_zero_of_not_mem hw'

/-- The inverse of `Dχ̂(w)`: the derivative of `χ̂⁻¹`, read in the chart at `w`. -/
abbrev dchiInv (w : S2) : E2 →L[ℝ] E2 := chartChangeDeriv 𝓘(ℝ, E2) t4fChi (chartAt E2 w) w

/-- **`τ` on the coordinate frame of `χ̂ × χ̂ × χ̂`**: at `w ∈ (dom χ̂)³`, `τ_w` takes the value
`β₁(χ̂ w₁) β₂(χ̂ w₂) β₃(χ̂ w₃)` on the frame `(Dχ̂(w)³)⁻¹ B`; in the coordinates
`y = χ̂³(w)` of `(S²)³` the form reads `β₁(y₁) β₂(y₂) β₃(y₃) · det_B`. -/
theorem form_frame {w : Fin 3 → S2} (hw : ∀ i, w i ∈ t4fChi.source) :
    D.form w (fun j => ContinuousLinearMap.piMap (fun i => dchiInv (w i)) (p1Basis j)) =
      ∏ i, D.β i (t4fChi (w i)) := by
  have key : ∀ u : Fin 3 → E2,
      p1A w (ContinuousLinearMap.piMap (fun i => dchiInv (w i)) u) = u := fun u => by
    funext i
    change chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 (w i)) t4fChi (w i)
      (chartChangeDeriv 𝓘(ℝ, E2) t4fChi (chartAt E2 (w i)) (w i) (u i)) = u i
    rw [chartChangeDeriv_comp_apply (n := ∞) (by simp) t4fChi_mem
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) (w i)) t4fChi_mem (hw i)
      (mem_chart_source E2 (w i)) (hw i), chartChangeDeriv_self (hw i)]
    rfl
  rw [formD_apply]
  have hk : (fun j => p1A w (ContinuousLinearMap.piMap (fun i => dchiInv (w i)) (p1Basis j))) =
      ⇑p1Basis := funext fun j => key _
  rw [hk, p1Det_apply, Module.Basis.det_self, mul_one]
  exact Finset.prod_congr rfl fun i _ => D.bump_of_mem (hw i)

/-- **The integral of `τ` in the coordinates `χ̂³`**: `∫_{(ℝ²)³} β₁(y₁) β₂(y₂) β₃(y₃) dy`. -/
def mass : ℝ := ∫ y : Fin 3 → E2, ∏ i, D.β i (y i)

/-- **`∫ τ = ∏ ∫ αᵢ`** (Fubini). -/
theorem mass_eq_prod : D.mass = ∏ i, ∫ y, D.β i y :=
  integral_fintype_prod_volume_eq_prod _

/-- **`∫ τ = 1`.** -/
theorem mass_eq_one : D.mass = 1 := by
  rw [mass_eq_prod]
  simp [D.β_integral]

end P1DiscData

/-! ## 7. The forms `αᵢ` on `S²` and `τ = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` -/

/-- The standard basis `e₀, e₁` of `ℝ²`. -/
abbrev p1Basis2 : Module.Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- **`det_B` on a block frame is the product of the `2 × 2` determinants**: for
`x : Fin 3 → Fin 2 → ℝ²`, `det_B(ι₀ x₀₀, ι₀ x₀₁, ι₁ x₁₀, …, ι₂ x₂₁) = Πᵢ det(xᵢ₀, xᵢ₁)`
(`ιᵢ` the inclusion of the `i`-th factor). -/
theorem p1Basis_det_block (x : Fin 3 → Fin 2 → E2) :
    p1Basis.det (fun j => Pi.single (p1Idx.symm j).1 (x (p1Idx.symm j).1 (p1Idx.symm j).2)) =
      ∏ i, p1Basis2.det (x i) := by
  rw [p1Basis, Module.Basis.det_reindex, Module.Basis.det_apply]
  set e : Fin 2 × Fin 3 ≃ Σ _ : Fin 3, Fin 2 :=
    (Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm with he
  rw [← Matrix.det_submatrix_equiv_self e]
  have hM : ((Pi.basis fun _ : Fin 3 => p1Basis2).toMatrix
      ((fun j => Pi.single (p1Idx.symm j).1 (x (p1Idx.symm j).1 (p1Idx.symm j).2)) ∘
        p1Idx)).submatrix e e = Matrix.blockDiagonal fun i => p1Basis2.toMatrix (x i) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.submatrix_apply, Module.Basis.toMatrix_apply, Function.comp_apply,
      Equiv.symm_apply_apply, Pi.basis_repr, Matrix.blockDiagonal_apply, he, Equiv.trans_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.sigmaEquivProd_symm_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hM, Matrix.det_blockDiagonal]
  simp [Module.Basis.det_apply]

namespace P1DiscData

variable (D : P1DiscData)

/-- **The `2`-form `αᵢ = bᵢ · det ∘ Dχ̂` on `S²`**, the pull-back `χ̂^*(βᵢ dy¹ ∧ dy²)` (extended
by `0` off the domain of `χ̂`). -/
def alpha (i : Fin 3) : ManifoldForm 𝓘(ℝ, E2) S2 2 :=
  fun w => D.bump i w • (p1Det p1Basis2).compContinuousLinearMap (p1Dchi w)

lemma alpha_apply (i : Fin 3) (w : S2) (v : Fin 2 → E2) :
    D.alpha i w v = D.bump i w * p1Basis2.det (fun a => p1Dchi w (v a)) := rfl

lemma piMap_single (A : Fin 3 → E2 →L[ℝ] E2) (i : Fin 3) (v : E2) :
    ContinuousLinearMap.piMap A (Pi.single i v) = Pi.single i (A i v) := by
  funext l
  by_cases h : l = i
  · subst h; simp
  · simp [h]

/-- **`τ = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃`**: on the block frame
`(ι₀ u₀₀, ι₀ u₀₁, ι₁ u₁₀, ι₁ u₁₁, ι₂ u₂₀, ι₂ u₂₁)` of `T_w(S²)³`, `τ_w` is
`α₁(u₀₀, u₀₁) α₂(u₁₀, u₁₁) α₃(u₂₀, u₂₁)`. -/
theorem form_block (w : Fin 3 → S2) (u : Fin 3 → Fin 2 → E2) :
    D.form w (fun j => Pi.single (p1Idx.symm j).1 (u (p1Idx.symm j).1 (p1Idx.symm j).2)) =
      ∏ i, D.alpha i (w i) (u i) := by
  rw [formD_apply]
  simp only [p1A, piMap_single]
  rw [p1Det_apply, p1Basis_det_block (fun i a => p1Dchi (w i) (u i a))]
  simp only [alpha_apply]
  rw [Finset.prod_mul_distrib]

/-- The expression of `αᵢ` in the chart at `x₀`. -/
theorem alpha_chartForm (i : Fin 3) (x₀ : S2) {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target) :
    ManifoldForm.chartForm 𝓘(ℝ, E2) (chartAt E2 x₀) (D.alpha i) y =
      D.bump i ((extChartAt 𝓘(ℝ, E2) x₀).symm y) •
        (p1Det p1Basis2).compContinuousLinearMap (chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 x₀)
          t4fChi ((extChartAt 𝓘(ℝ, E2) x₀).symm y)) := by
  set p := (extChartAt 𝓘(ℝ, E2) x₀).symm y with hp
  have hps : p ∈ (chartAt E2 x₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E2))]
    exact (extChartAt 𝓘(ℝ, E2) x₀).map_target hy
  ext v
  rw [ManifoldForm.chartForm_apply]
  change D.alpha i p (chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 x₀) (chartAt E2 p) p ∘ v) = _
  have hval : ∀ A : E2 →L[ℝ] E2, D.alpha i p (A ∘ v) =
      D.bump i p * p1Basis2.det (fun a => p1Dchi p (A (v a))) := fun _ => rfl
  rw [hval]
  change _ = D.bump i p * p1Basis2.det
    (fun a => chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 x₀) t4fChi p (v a))
  by_cases hχ : p ∈ t4fChi.source
  · refine congrArg (fun t => D.bump i p * p1Basis2.det t) (funext fun a => ?_)
    exact chartChangeDeriv_comp_apply (n := ∞) (by simp)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) x₀)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) p) t4fChi_mem hps
      (mem_chart_source E2 p) hχ (v a)
  · rw [D.bump_of_not_mem hχ, zero_mul, zero_mul]

/-- **`αᵢ` is `C^∞`.** -/
theorem alpha_contMDiff (i : Fin 3) : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (D.alpha i) :=
  fun x₀ => by
  set e2 := extChartAt 𝓘(ℝ, E2) x₀
  refine ContDiffOn.congr ?_ (fun y hy => D.alpha_chartForm i x₀ hy)
  apply contDiffOn_of_locally_contDiffOn
  intro y hy
  by_cases hq : e2.symm y ∈ t4fChi.source
  · set S := e2.target ∩ e2.symm ⁻¹' t4fChi.source
    have hSo : IsOpen S :=
      (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
        t4fChi.open_source
    refine ⟨S, hSo, ⟨hy, hq⟩, ?_⟩
    have hb : ContDiffOn ℝ ∞ (fun z => D.bump i (e2.symm z)) S := by
      rw [← contMDiffOn_iff_contDiffOn]
      intro z hz
      exact (D.bump_contMDiffAt_of_mem i hz.2).comp_contMDiffWithinAt z
        (((contMDiffOn_extChartAt_symm (n := ∞) x₀) z hz.1).mono inter_subset_left)
    exact (hb.smul (contDiffOn_const.compContinuousLinearMap' (t4f_ccd_contDiffOn x₀))).mono
      inter_subset_right
  · have hq' : e2.symm y ∉ tsupport (D.bump i) := fun h => hq (D.bump_tsupport_subset i h)
    set V := e2.target ∩ e2.symm ⁻¹' (tsupport (D.bump i))ᶜ
    have hVo : IsOpen V :=
      (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
        (isClosed_tsupport _).isOpen_compl
    refine ⟨V, hVo, ⟨hy, hq'⟩, ?_⟩
    refine (contDiffOn_const (c := (0 : E2 [⋀^Fin 2]→L[ℝ] ℝ))).congr fun y' hy' => ?_
    rw [image_eq_zero_of_notMem_tsupport hy'.2.2, zero_smul]

/-- An alternating map of degree `3` on `ℝ²` vanishes. -/
lemma p1_alt2_eq_zero (f : E2 [⋀^Fin (2 + 1)]→L[ℝ] ℝ) : f = 0 := by
  ext v
  refine f.toAlternatingMap.map_linearDependent v fun hli => ?_
  have h := hli.fintype_card_le_finrank
  rw [finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- **`αᵢ` is closed.** -/
theorem alpha_extDeriv (i : Fin 3) : ManifoldForm.extDeriv (D.alpha i) = 0 :=
  funext fun _ => p1_alt2_eq_zero _

/-- **`αᵢ` on the coordinate frame of `χ̂`**: `αᵢ(w)((Dχ̂ w)⁻¹ e₀, (Dχ̂ w)⁻¹ e₁) = βᵢ(χ̂ w)`, so
`αᵢ = χ̂^*(βᵢ dy¹ ∧ dy²)` and `∫_{S²} αᵢ = ∫_{ℝ²} βᵢ = 1` (`β_integral`). -/
theorem alpha_frame (i : Fin 3) {w : S2} (hw : w ∈ t4fChi.source) :
    D.alpha i w (fun a => dchiInv w (p1Basis2 a)) = D.β i (t4fChi w) := by
  have key : ∀ u : E2, p1Dchi w (dchiInv w u) = u := fun u => by
    rw [chartChangeDeriv_comp_apply (n := ∞) (by simp) t4fChi_mem
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) w) t4fChi_mem hw
      (mem_chart_source E2 w) hw, chartChangeDeriv_self hw]
    rfl
  rw [alpha_apply]
  simp only [key]
  rw [show (fun a => p1Basis2 a) = ⇑p1Basis2 from rfl, Module.Basis.det_self, mul_one,
    D.bump_of_mem hw]

end P1DiscData

/-! ## 8. `αᵢ = fᵢ · ω` -/

lemma p1Basis2_apply (a : Fin 2) : p1Basis2 a = EuclideanSpace.single a 1 := by
  simp [p1Basis2]

lemma p1Basis2_det_apply (v : Fin 2 → E2) : p1Basis2.det v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, p1Basis2]

/-- An antisymmetric bilinear form on `ℝ²` is `det · ω(e₀, e₁)`. -/
lemma p1_bilin_eq (B : E2 →L[ℝ] E2 →L[ℝ] ℝ) (hB : ∀ a b, B a b = -B b a) (v₀ v₁ : E2) :
    B v₀ v₁ = (v₀ 0 * v₁ 1 - v₁ 0 * v₀ 1) * B (p1Basis2 0) (p1Basis2 1) := by
  set e : Fin 2 → E2 := fun a => p1Basis2 a
  have hd : ∀ v : E2, v = v 0 • e 0 + v 1 • e 1 := fun v => by
    ext a; fin_cases a <;> simp [e]
  have h0 : ∀ a, B a a = 0 := fun a => by have := hB a a; linarith
  rw [hd v₀, hd v₁]
  simp only [map_add, map_smul, add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, h0, hB (e 1) (e 0)]
  simp [e, p1Basis2_apply]
  ring

lemma omS2_basis_ne (w : S2) : omS2.form w (p1Basis2 0) (p1Basis2 1) ≠ 0 := by
  intro h
  have hz := omS2.nondeg w (p1Basis2 0) fun v => by
    rw [p1_bilin_eq _ (omS2.antisymm w), h, mul_zero]
  exact p1Basis2.ne_zero 0 hz

namespace P1DiscData

variable (D : P1DiscData)

/-- **`αᵢ = fᵢ · ω`** with `fᵢ = αᵢ(e₀, e₁) / ω(e₀, e₁)` supported in `D̄ᵢ`: `αᵢ` is a multiple of
the area form `omS2`, by a function supported in the disc. -/
theorem alpha_eq_smul_omS2 (i : Fin 3) :
    ∃ f : S2 → ℝ, support f ⊆ D.disc i ∧
      ∀ (w : S2) (v : Fin 2 → E2), D.alpha i w v = f w * omS2.form w (v 0) (v 1) := by
  refine ⟨fun w => D.alpha i w p1Basis2 / omS2.form w (p1Basis2 0) (p1Basis2 1), ?_, ?_⟩
  · intro w hw
    by_contra hd
    have hb : D.bump i w = 0 := notMem_support.1 fun h => hd (D.bump_support i h)
    apply hw
    simp only
    rw [alpha_apply, hb, zero_mul, zero_div]
  · intro w v
    have h1 := congrArg (fun f => f v)
      ((D.alpha i w).toAlternatingMap.eq_smul_basis_det p1Basis2)
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at h1
    have h2 : D.alpha i w v = D.alpha i w p1Basis2 * p1Basis2.det v := h1
    rw [h2, p1_bilin_eq _ (omS2.antisymm w), p1Basis2_det_apply]
    have hc := omS2_basis_ne w
    set c := omS2.form w (p1Basis2 0) (p1Basis2 1)
    change _ = D.alpha i w p1Basis2 / c * (_ * c)
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hc]

end P1DiscData

end GWMemoir
