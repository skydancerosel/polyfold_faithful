import GWMemoir.General.DomainFamilyMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The solutions of the nonlinear Cauchy–Riemann equation near the identity

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19.

## Main results

* **`exists_solution_map`**: the implicit function theorem, with a neighbourhood on which the solution is unique
  and a smooth function of the parameter.
* `CRModel.eqn`: the map `(κ, c, V, v) ↦ F(κ, v, V) + R(c, V)` into the space of forms, for a smooth
  perturbation `R` with `R(c₀, ·) = 0`.
* **`CRModel.exists_solution`**: if `-½ i DJ(0)` represents `H¹` then for `(κ, c)` near `(J(0), c₀)` there is
  exactly one small solution `(V, v)`, and it is a smooth function of `(κ, c)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. The implicit function theorem -/

/-- **The implicit function theorem.**  Near `(p₀, q₀)` the equation `G(p, q) = 0` has for every `p` exactly one
solution `q = σ(p)`, and `σ` is smooth at every point of a neighbourhood. -/
theorem exists_solution_map {P Q Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {G : P × Q → Y} {p₀ : P} {q₀ : Q} (hG : ∀ᶠ a in 𝓝 (p₀, q₀), ContDiffAt ℝ ∞ G a)
    (h0 : G (p₀, q₀) = 0) (T : Q ≃L[ℝ] Y) (hT : ∀ q, fderiv ℝ G (p₀, q₀) (0, q) = T q) :
    ∃ U ∈ 𝓝 p₀, ∃ W ∈ 𝓝 q₀, ∃ σ : P → Q, σ p₀ = q₀ ∧ ∀ p ∈ U, σ p ∈ W ∧ G (p, σ p) = 0 ∧
      (∀ q ∈ W, G (p, q) = 0 → q = σ p) ∧ ContDiffAt ℝ ∞ σ p := by
  let Φ : P × Q → P × Y := fun a => (a.1, G a)
  have hΦ : ∀ᶠ a in 𝓝 (p₀, q₀), ContDiffAt ℝ ∞ Φ a := hG.mono fun a ha => contDiffAt_fst.prodMk ha
  have hΦ0 := hΦ.self_of_nhds
  let A : (P × Q) ≃L[ℝ] P × Y := (ContinuousLinearEquiv.refl ℝ P).skewProd T
    ((fderiv ℝ G (p₀, q₀)).comp (ContinuousLinearMap.inl ℝ P Q))
  have hA : HasFDerivAt Φ (A : P × Q →L[ℝ] P × Y) (p₀, q₀) := by
    have h1 := hasFDerivAt_fst.prodMk (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun ⟨p, q⟩ => Prod.ext rfl ?_)
    change fderiv ℝ G (p₀, q₀) (p, q) = T q + fderiv ℝ G (p₀, q₀) (p, 0)
    rw [← hT, ← map_add]; simp
  let e := hΦ0.toOpenPartialHomeomorph Φ hA (by simp)
  have he : ∀ a, e a = Φ a := fun a => rfl
  have hs : (p₀, q₀) ∈ e.source := hΦ0.mem_toOpenPartialHomeomorph_source hA (by simp)
  -- the derivative is invertible near the point
  have hinv : ∀ᶠ a in 𝓝 (p₀, q₀), ∃ B : (P × Q) ≃L[ℝ] P × Y,
      HasFDerivAt Φ (B : P × Q →L[ℝ] P × Y) a := by
    have h1 : ContinuousAt (fderiv ℝ Φ) (p₀, q₀) :=
      (hΦ0.fderiv_right (m := ∞) (by simp)).continuousAt
    have h2 := h1.preimage_mem_nhds (by rw [hA.fderiv]; exact A.nhds)
    filter_upwards [h2, hΦ] with a ⟨B, hB⟩ ha
    exact ⟨B, by rw [hB]; exact (ha.differentiableAt (by simp)).hasFDerivAt⟩
  obtain ⟨U₀, hU₀, W, hW, hUW⟩ := mem_nhds_prod_iff.1
    (inter_mem (e.open_source.mem_nhds hs) (inter_mem hinv hΦ))
  have hline : Continuous fun p : P => ((p, 0) : P × Y) := by fun_prop
  have he0 : e (p₀, q₀) = (p₀, 0) := by rw [he]; exact Prod.ext rfl h0
  have ht : (p₀, 0) ∈ e.target := he0 ▸ e.map_source hs
  have hs0 : e.symm (p₀, 0) = (p₀, q₀) := by rw [← he0, e.left_inv hs]
  have hcont : ContinuousAt (fun p : P => e.symm (p, 0)) p₀ :=
    ContinuousAt.comp (g := e.symm) (e.continuousAt_symm ht) hline.continuousAt
  have hU : {p | p ∈ U₀ ∧ (p, (0 : Y)) ∈ e.target ∧ e.symm (p, 0) ∈ U₀ ×ˢ W} ∈ 𝓝 p₀ := by
    filter_upwards [hU₀, hline.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht),
      hcont.preimage_mem_nhds (by rw [hs0]; exact prod_mem_nhds hU₀ hW)] with p h1 h2 h3
      using ⟨h1, h2, h3⟩
  refine ⟨_, hU, W, hW, fun p => (e.symm (p, 0)).2, congrArg Prod.snd hs0, fun p ⟨hp, hpt, hpm⟩ => ?_⟩
  have h1 : Φ (e.symm (p, 0)) = (p, 0) := e.right_inv hpt
  have h2 : e.symm (p, 0) = (p, (e.symm (p, 0)).2) := Prod.ext (show (e.symm (p, 0)).1 = p from congrArg Prod.fst h1) rfl
  refine ⟨hpm.2, ?_, fun q hq hGq => ?_, ?_⟩
  · rw [← h2]; exact congrArg Prod.snd h1
  · have h3 := (hUW (mk_mem_prod hp hq)).1
    have h4 : e (p, q) = (p, 0) := Prod.ext rfl hGq
    have h5 := e.left_inv h3
    rw [h4] at h5
    exact (congrArg Prod.snd h5).symm
  · obtain ⟨-, ⟨B, hB⟩, hc⟩ := hUW hpm
    have h3 : ContDiffAt ℝ ∞ e.symm (p, 0) := e.contDiffAt_symm hpt hB hc
    exact contDiffAt_snd.comp p (ContDiffAt.comp p (g := e.symm) h3 (by fun_prop))

/-! ## 2. The equation -/

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : LocalAddition E2 X.S}
  {J : E → AlmostComplexStructure E2 X.S} {𝒜 : DiscAtlas (J 0) Z}

namespace CRModel

variable (𝓜 : CRModel L 𝒜) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
  (R : C × 𝒜.FieldSpace → 𝒜.FormSpace)

open Classical in
/-- An element of the space of forms, and `0` if the tuple is not in the space. -/
def toSpace (𝒜 : DiscAtlas (J 0) Z) (y : 𝒜.FormAmb) : 𝒜.FormSpace :=
  if h : y ∈ 𝒜.FormSpace then ⟨y, h⟩ else 0

lemma toSpace_val {y : 𝒜.FormAmb} (h : y ∈ 𝒜.FormSpace) : (toSpace 𝒜 y).1 = y := by
  rw [toSpace, dif_pos h]

/-- The point of the ambient space for `((κ, c), (V, v))`. -/
def ambOf (a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E)) : Amb 𝒜 := (a.1.1.1, a.2.2, a.2.1.1)

/-- `ambOf` as a bounded linear map. -/
def ambL : ((𝒜.EndSpace × C) × (𝒜.FieldSpace × E)) →L[ℝ] Amb 𝒜 :=
  ((𝒜.EndSpace.subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((𝒜.FieldSpace.subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)).comp (ContinuousLinearMap.snd ℝ _ _)))

lemma ambL_apply (a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E)) : ambL a = ambOf a := rfl

/-- **The equation** `F(κ, v, V) + R(c, V) = 0`. -/
def eqn (a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E)) : 𝒜.FormSpace :=
  toSpace 𝒜 (𝓜.map (ambOf a)) + R (a.1.2, a.2.1)

/-- The point `((J(0), c₀), (0, 0))`. -/
def basePt (𝒜 : DiscAtlas (J 0) Z) (c₀ : C) : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) :=
  ((𝒜.toEndJ (J 0), c₀), 0)

lemma ambOf_basePt (c₀ : C) : ambOf (basePt 𝒜 c₀) = base 𝒜 := rfl

lemma eventually_small (c₀ : C) : ∀ᶠ a in 𝓝 (basePt 𝒜 c₀), 𝓜.Small (ambOf a) :=
  (ambL (𝒜 := 𝒜) (C := C)).continuous.continuousAt.eventually_mem
    (𝓜.isOpen_small.mem_nhds (by rw [ambL_apply, ambOf_basePt]; exact 𝓜.small_base))

/-- `F` is smooth as a map into the space of forms. -/
theorem contDiffAt_toSpace {a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E)} (ha : 𝓜.Small (ambOf a)) :
    ContDiffAt ℝ ∞ (fun a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) => toSpace 𝒜 (𝓜.map (ambOf a))) a := by
  refine contDiffAt_infty.2 fun n => ?_
  refine contDiffAt_of_isometry n 𝒜.FormSpace.subtypeL (fun _ => rfl) _ a ?_
  have h1 : ContDiffAt ℝ n (fun a : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) => 𝓜.map (ambL a)) a :=
    ((𝓜.contDiff_map.comp (ambL (𝒜 := 𝒜) (C := C)).contDiff).contDiffAt).of_le
      (WithTop.coe_le_coe.2 le_top)
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ b in 𝓝 a, 𝓜.Small (ambL (𝒜 := 𝒜) (C := C) b) :=
    (ambL (𝒜 := 𝒜) (C := C)).continuous.continuousAt.eventually_mem (𝓜.isOpen_small.mem_nhds ha)
  filter_upwards [h2] with b hb
  exact toSpace_val (𝓜.map_mem b.1.1 b.2.2 b.2.1 hb)

variable {R}

/-- The projection `((κ, c), (V, v)) ↦ (c, V)`. -/
def projR : ((𝒜.EndSpace × C) × (𝒜.FieldSpace × E)) →L[ℝ] C × 𝒜.FieldSpace :=
  ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The line through the base point. -/
def lineAt (𝒜 : DiscAtlas (J 0) Z) (c₀ : C) (V : 𝒜.FieldSpace) (e : E) (t : ℝ) :
    (𝒜.EndSpace × C) × (𝒜.FieldSpace × E) := ((𝒜.toEndJ (J 0), c₀), (t • V, t • e))

lemma hasDerivAt_lineAt (c₀ : C) (V : 𝒜.FieldSpace) (e : E) :
    HasDerivAt (lineAt 𝒜 c₀ V e) ((0, (V, e)) : (𝒜.EndSpace × C) × (𝒜.FieldSpace × E)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • V) V 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const V
  have h2 : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  exact (hasDerivAt_const (0 : ℝ) (𝒜.toEndJ (J 0), c₀)).prodMk (h1.prodMk h2)

lemma lineAt_zero (c₀ : C) (V : 𝒜.FieldSpace) (e : E) : lineAt 𝒜 c₀ V e 0 = basePt 𝒜 c₀ := by
  rw [lineAt, zero_smul, zero_smul]; rfl

lemma eventually_contDiffAt_eqn {c₀ : C}
    (hR : ∀ᶠ a in 𝓝 ((c₀, 0) : C × 𝒜.FieldSpace), ContDiffAt ℝ ∞ R a) :
    ∀ᶠ a in 𝓝 (basePt 𝒜 c₀), ContDiffAt ℝ ∞ (𝓜.eqn R) a := by
  have h1 : ∀ᶠ a in 𝓝 (basePt 𝒜 c₀), ContDiffAt ℝ ∞ R (projR a) :=
    (projR (𝒜 := 𝒜) (C := C)).continuous.continuousAt.eventually hR
  filter_upwards [𝓜.eventually_small c₀, h1] with a h2 h3
  exact (𝓜.contDiffAt_toSpace h2).add (ContDiffAt.comp a (g := R) h3
    (projR (𝒜 := 𝒜) (C := C)).contDiff.contDiffAt)

lemma eqn_base {c₀ : C} (hR0 : ∀ᶠ V in 𝓝 (0 : 𝒜.FieldSpace), R (c₀, V) = 0) :
    𝓜.eqn R (basePt 𝒜 c₀) = 0 := by
  have h1 : toSpace 𝒜 (𝓜.map (ambOf (basePt 𝒜 c₀))) = 0 := by
    refine Subtype.ext ?_
    rw [ambOf_basePt, 𝓜.map_base]
    exact toSpace_val (zero_mem _)
  rw [eqn, h1, zero_add]
  exact hR0.self_of_nhds

/-- **The derivative of the equation** in the direction `(V, e)`. -/
theorem fderiv_eqn (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v) {c₀ : C}
    (hR : ∀ᶠ a in 𝓝 ((c₀, 0) : C × 𝒜.FieldSpace), ContDiffAt ℝ ∞ R a)
    (hR0 : ∀ᶠ V in 𝓝 (0 : 𝒜.FieldSpace), R (c₀, V) = 0) (V : 𝒜.FieldSpace) (e : E) :
    (fderiv ℝ (𝓜.eqn R) (basePt 𝒜 c₀) (0, (V, e))).1 =
      𝒜.crAmb (ksHalf J hJ.self_of_nhds) (V.1, e) := by
  have hline := hasDerivAt_lineAt (𝒜 := 𝒜) c₀ V e
  have hl0 := lineAt_zero (𝒜 := 𝒜) c₀ V e
  have hcont : Tendsto (lineAt 𝒜 c₀ V e) (𝓝 0) (𝓝 (basePt 𝒜 c₀)) := by
    have := hline.continuousAt.tendsto
    rwa [hl0] at this
  have hd : HasFDerivAt (𝓜.eqn R) (fderiv ℝ (𝓜.eqn R) (basePt 𝒜 c₀)) (lineAt 𝒜 c₀ V e 0) := by
    rw [hl0]
    exact ((𝓜.eventually_contDiffAt_eqn hR).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => 𝒜.FormSpace.subtypeL (𝓜.eqn R (lineAt 𝒜 c₀ V e t)))
      (𝒜.FormSpace.subtypeL (fderiv ℝ (𝓜.eqn R) (basePt 𝒜 c₀) (0, (V, e)))) 0 :=
    𝒜.FormSpace.subtypeL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd.comp_hasDerivAt (0 : ℝ) hline)
  have hm : HasFDerivAt 𝓜.map (fderiv ℝ 𝓜.map (base 𝒜)) (ambL (𝒜 := 𝒜) (lineAt 𝒜 c₀ V e 0)) := by
    rw [hl0]
    exact (𝓜.contDiff_map.differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => 𝓜.map (ambL (lineAt 𝒜 c₀ V e t)))
      (fderiv ℝ 𝓜.map (base 𝒜) (ambL (𝒜 := 𝒜) (C := C) (0, (V, e)))) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := 𝓜.map)
      (f := fun t => ambL (𝒜 := 𝒜) (lineAt 𝒜 c₀ V e t)) hm
      ((ambL (𝒜 := 𝒜) (C := C)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline)
  have h6 : ∀ᶠ t in 𝓝 (0 : ℝ), R (c₀, t • V) = 0 := by
    have h7 : Tendsto (fun t : ℝ => t • V) (𝓝 0) (𝓝 0) := by
      have h5 : ContinuousAt (fun t : ℝ => t • V) 0 := by fun_prop
      have := h5.tendsto
      rwa [zero_smul] at this
    exact h7.eventually hR0
  have h3 : HasDerivAt (fun t : ℝ => 𝒜.FormSpace.subtypeL (𝓜.eqn R (lineAt 𝒜 c₀ V e t)))
      (fderiv ℝ 𝓜.map (base 𝒜) (ambL (𝒜 := 𝒜) (C := C) (0, (V, e)))) 0 := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually (𝓜.eventually_small c₀), h6] with t h7 h8
    have h9 : 𝓜.eqn R (lineAt 𝒜 c₀ V e t) = toSpace 𝒜 (𝓜.map (ambOf (lineAt 𝒜 c₀ V e t))) := by
      have h10 : 𝓜.eqn R (lineAt 𝒜 c₀ V e t) =
        toSpace 𝒜 (𝓜.map (ambOf (lineAt 𝒜 c₀ V e t))) + R (c₀, t • V) := rfl
      rw [h10, h8, add_zero]
    rw [h9]
    exact toSpace_val (𝓜.map_mem _ _ _ h7)
  exact (h1.unique h3).trans (𝓜.fderiv_map hJ e V.1)

/-- **The existence, uniqueness and smooth dependence of the solutions.** -/
theorem exists_solution [Nonempty X.S] [CompleteSpace C] (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v)
    (hrep : Represents Z (ksHalf J hJ.self_of_nhds)) {c₀ : C}
    (hR : ∀ᶠ a in 𝓝 ((c₀, 0) : C × 𝒜.FieldSpace), ContDiffAt ℝ ∞ R a)
    (hR0 : ∀ᶠ V in 𝓝 (0 : 𝒜.FieldSpace), R (c₀, V) = 0) :
    ∃ U ∈ 𝓝 ((𝒜.toEndJ (J 0), c₀) : 𝒜.EndSpace × C), ∃ W ∈ 𝓝 (0 : 𝒜.FieldSpace × E),
      ∃ σ : 𝒜.EndSpace × C → 𝒜.FieldSpace × E, σ (𝒜.toEndJ (J 0), c₀) = 0 ∧
        ∀ p ∈ U, σ p ∈ W ∧ 𝓜.eqn R (p, σ p) = 0 ∧ (∀ q ∈ W, 𝓜.eqn R (p, q) = 0 → q = σ p) ∧
          ContDiffAt ℝ ∞ σ p := by
  have := FiniteDimensional.complete ℝ E
  refine exists_solution_map (G := 𝓜.eqn R) (𝓜.eventually_contDiffAt_eqn hR) (𝓜.eqn_base hR0)
    (𝒜.linearCR hrep) fun ⟨V, e⟩ => Subtype.ext ?_
  exact (𝓜.fderiv_eqn hJ hR hR0 V e).trans (𝒜.linearCR_read hrep (V, e)).symm

end CRModel

end GWMemoir.General
