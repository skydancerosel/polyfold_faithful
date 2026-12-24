import GWMemoir.General.CoreParametrix
import GWMemoir.General.ContractionFormLevels
import GWMemoir.General.ContractionFormBase
import GWMemoir.General.ContractionFormShift

/-!
# The derivative of the filled section on the core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, formulas (4.4), (4.5) and §4.5, pp. 113–121.

On the part of `S` which is not touched by the gluing the filled section `f̂(a, v, k)` is the Cauchy–Riemann section over `S`, and
so its derivative `D₃ f̂(a, v, k) ζ` is there the derivative of the Cauchy–Riemann section.  On the far part of the necks the
values of `D₃ f̂(a, v, k) ζ` depend only on the values of `ζ` on the far parts.  These are the conditions `IsCentre.IsCoreFamily`,
for an atlas with small discs at the nodal points.

* `HolAtlas.filledCR_eq_crSection`: `f̂` is the Cauchy–Riemann section at the points off the middle of the glued necks.
* `neckFill_congr_far`: the values on the necks for `s > c` depend only on the values for `s > c`.
* `FillData.linForm_core`, `FillData.linForm_far`: the two properties of the derivative `FillData.lin`.
* **`FillData.isCoreFamily`**: the family `(a, v) ↦ D₃ f̂(a, v, k₀)`, over an atlas with smaller discs, satisfies
  `IsCentre.IsCoreFamily`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa glLength glTwist)

noncomputable section

namespace GWMemoir.General

/-! ## 1. The values on the necks -/

section Neck

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eventually_far {c : ℝ} {p : ℝ × ℝ} (hp : c < p.1) : ∀ᶠ q : ℝ × ℝ in 𝓝 p, c < q.1 :=
  continuousAt_const.eventually_lt continuousAt_fst hp

/-- **The values on a neck for `s > c` depend only on the values for `s > c`** on the two sides, if the neck is long. -/
theorem neckFill_congr_far {β : ℝ → ℝ} (hβ : IsCutoff β) (Φ₁ Φ₂ : V → V →L[ℝ] E) (P₁ P₂ : V →L[ℝ] E) {a : ℂ} {c : ℝ}
    (ha : a ≠ 0 → 2 * c + 2 < glLength a) {Fx Fy Gx Gy : ℝ × ℝ → V} (hx : ∀ p : ℝ × ℝ, c < p.1 → Fx p = Gx p)
    (hy : ∀ p : ℝ × ℝ, c < p.1 → Fy p = Gy p) {p : ℝ × ℝ} (hp : c < p.1) :
    neckFill β Φ₁ Φ₂ P₁ P₂ a Fx Fy p = neckFill β Φ₁ Φ₂ P₁ P₂ a Gx Gy p := by
  have ex : Fx =ᶠ[𝓝 p] Gx := (eventually_far hp).mono fun q hq => hx q hq
  by_cases h0 : a = 0
  · simp only [neckFill, if_pos h0, ex.fderiv_eq, ex.eq_of_nhds]
  have hR := ha h0
  have hM : midMean (glLength a) Fx Fy = midMean (glLength a) Gx Gy := by
    have h1 : ∀ t : ℝ, c < ((glLength a / 2, t) : ℝ × ℝ).1 := fun t => by simp only; linarith
    simp only [midMean, hx _ (h1 _), hy _ (h1 _)]
  simp only [neckFill, if_neg h0, hM]
  set R := glLength a
  set M := midMean R Gx Gy
  have hR1 : ContinuousAt (fun q : ℝ × ℝ => R - q.1) p := by fun_prop
  rcases lt_or_ge p.1 (R - c) with h | h
  · have ev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, c < q.1 ∧ c < R - q.1 :=
      (eventually_far hp).and (continuousAt_const.eventually_lt hR1 (by linarith))
    have e1 : glueVal β R (glTwist a) Fx Fy =ᶠ[𝓝 p] glueVal β R (glTwist a) Gx Gy := by
      filter_upwards [ev] with q hq
      rw [glueVal, glueVal, hx q hq.1, hy (R - q.1, glTwist a - q.2) hq.2]
    have e2 : antiVal β R (glTwist a) M Fx Fy =ᶠ[𝓝 p] antiVal β R (glTwist a) M Gx Gy := by
      filter_upwards [ev] with q hq
      rw [antiVal, antiVal, hx q hq.1, hy (R - q.1, glTwist a - q.2) hq.2]
    rw [e1.fderiv_eq, e1.eq_of_nhds, e2.fderiv_eq]
  · have hz : βa β R p.1 = 0 := Neck.βa_zero hβ (by linarith)
    have ev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, c < q.1 ∧ R / 2 + 1 < q.1 :=
      (eventually_far hp).and (eventually_far (by linarith))
    have e2 : antiVal β R (glTwist a) M Fx Fy =ᶠ[𝓝 p] antiVal β R (glTwist a) M Gx Gy := by
      filter_upwards [ev] with q hq
      rw [antiVal, antiVal, hx q hq.1, Neck.βa_zero hβ hq.2.le, zero_smul, zero_smul]
    rw [hz, Neck.F3_zero, zero_smul, zero_smul, e2.fderiv_eq]

end Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A A' : HolAtlas (E := E) X u} {δ : ℕ → ℝ}

open HolAtlas

/-! ## 2. The filled section off the middle of the necks -/

namespace HolAtlas

private lemma fst_eq_of_neckPt {x : nodalPts X} {p q : ℝ × ℝ} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1)
    (h : A.neckPt x p = A.neckPt x q) : p.1 = q.1 := by
  have h1 := (A.neck x).symm.injOn (A.mem_neck_target hp) (A.mem_neck_target hq) h
  have h2 := congrArg norm h1
  rw [norm_expPolar, norm_expPolar, Real.exp_eq_exp] at h2
  have : (2 * Real.pi) ≠ 0 := by positivity
  exact mul_left_cancel₀ this (by linarith)

/-- **Off the middle of the glued necks the filled section is the Cauchy–Riemann section over `S`.** -/
theorem filledCR_eq_crSection {J : AlmostComplexStructure E Q} {L : LocalAddition E Q} {β : ℝ → ℝ} {a : X.nodes → ℂ}
    {j' : AlmostComplexStructure E2 X.S} {η : Section E X} {d : ℝ} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) (hη : SecClass 3 d u η) (hS : A.IsSeparated) (hA : A.DisjointNecks)
    (hβ : IsCutoff β) (ha : ∀ n, ‖a n‖ < 1 / 2) (h : A.CRAdmissible J L β a j' η) {y : X.S} (hy : y ∉ nodalPts X)
    (hlt : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, 0 < p.1 → y = A.neckPt x p → p.1 < lenAt a x / 2 - 1) :
    A.filledCR J L β a (ComplexAlong.of J hu) j' η y = crSection u J L j' η y := by
  by_cases hz : y ∈ A.glueCore a
  · exact filledCR_core hz
  simp only [glueCore, mem_ofPred_eq, not_forall, not_not] at hz
  obtain ⟨x, hx, hzx⟩ := hz
  have hne : y ≠ x.1 := fun e => hy (e ▸ x.2)
  obtain ⟨hw, h0, hpt⟩ := polar_of_mem_deep (openDisc_subset x hzx) hne
  have hs0 : 0 < (logE (A.neck x y)).1 := by
    refine lt_of_le_of_ne h0 fun e => ?_
    have h1 := norm_expPolar (logE (A.neck x y))
    rw [expPolar_logE hw, ← e] at h1
    have := hzx.2
    rw [h1] at this
    simp at this
  have hl := hlt x hx _ hs0 hpt.symm
  refine eq_of_nval (JJ := ComplexAlong.of J hu) hzx.1 hne (isAnti_filledCR hA hu hy)
    (fun v => crSection_anti j' η _ v) ?_
  rw [nval_eq (openDisc_subset x hzx) hne, nval_eq (openDisc_subset x hzx) hne,
    formVal_filledCR hA ha hβ hx hs0, fillVal, Neck.βa_one hβ hl.le,
    crNeck_eq_formVal hu hd hd' hη hS hβ h hx h0 hl]
  simp [Neck.F3, F4]

end HolAtlas

/-! ## 3. The derivative of the filled section -/

namespace FillData

variable {h : IsCentre A δ} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {D : FillData h J L W}

private lemma sec_line' (p : D.par 0) (ζ : h.sections 0) (t : ℝ) :
    h.sec (D.kOf (D.line p ζ t)) = h.sec (D.kOf p) + t • h.sec ζ := by
  rw [kOf_line, map_add, map_smul]

/-- **Off the middle of the glued necks the derivative is that of the Cauchy–Riemann section.** -/
theorem linForm_core {p : D.par 0} (hp : p ∈ D.dom) (ζ : h.sections 0) {y : X.S} (hy : y ∉ nodalPts X)
    (hlt : ∀ x, D.aOf p (nodeOf x) ≠ 0 → ∀ q : ℝ × ℝ, 0 < q.1 → y = A.neckPt x q →
      q.1 < lenAt (D.aOf p) x / 2 - 1) :
    D.lin p ζ y = crDer u J L (D.j (D.vOf p)) (h.sec (D.kOf p)) (h.sec ζ) y := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [eventually_line hp ζ] with t ht
  have := filledCR_eq_crSection h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec (D.kOf (D.line p ζ t))) h.sep
    D.disjoint D.isCutoff (norm_a ht) (crAdmissible ht) hy hlt
  refine this.trans ?_
  rw [sec_line', vOf_line]

/-- **The derivative on the far parts of the necks** vanishes if the section vanishes there. -/
theorem linForm_far {p : D.par 0} (hp : p ∈ D.dom) {ζ : h.sections 0} {c : ℝ} (hc : 0 ≤ c)
    (hR : ∀ x, D.aOf p (nodeOf x) ≠ 0 → 2 * c + 2 < lenAt (D.aOf p) x)
    (hζ : ∀ x q, c < q.1 → h.sec ζ (A.neckPt x q) = 0) (x : nodalPts X) {q : ℝ × ℝ} (hq : c < q.1) :
    D.lin p ζ (A.neckPt x q) = 0 := by
  have hq0 : 0 < q.1 := hc.trans_lt hq
  have hn : ∀ x (r : ℝ × ℝ), c < r.1 → ∀ t, A.neckPair (h.sec (D.kOf (D.line p ζ t))) x r =
      A.neckPair (h.sec (D.kOf p)) x r := fun x r hr t => by
    refine Prod.ext rfl ?_
    change A.nv _ x r = A.nv _ x r
    have h0 : A.nv (h.sec ζ) x r = 0 := by
      change rd _ _ (h.sec ζ (A.neckPt x r)) = 0
      rw [hζ x r hr]; exact map_zero _
    rw [nv_line, h0, smul_zero, add_zero]
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), D.base (D.line p ζ t) (A.neckPt x q) = D.base p (A.neckPt x q) := by
    filter_upwards [eventually_line hp ζ] with t ht
    refine eq_of_nval (JJ := D.JJ) (A.neckPt_mem hq0.le) (A.neckPt_ne hq0.le)
      (isAnti_filledCR D.disjoint h.smooth (neckPt_off h.sep hq0.le))
      (isAnti_filledCR D.disjoint h.smooth (neckPt_off h.sep hq0.le)) ?_
    rw [nval_neckPt _ x hq0.le, nval_neckPt _ x hq0.le]
    refine (formVal_filledCR_eq_neckFill h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec _) h.sep D.disjoint
      D.isCutoff D.JJ (norm_a ht) (crAdmissible ht) x hq0).trans (Eq.trans ?_
      (formVal_filledCR_eq_neckFill h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec _) h.sep D.disjoint
        D.isCutoff D.JJ (norm_a hp) (crAdmissible hp) x hq0).symm)
    exact neckFill_congr_far D.isCutoff _ _ _ _ (hR x) (fun r hr => hn x r hr t)
      (fun r hr => hn (partner x) r hr t) hq
  refine (Filter.EventuallyEq.deriv_eq key).trans ?_
  exact deriv_const _ _

/-! ## 4. The family over an atlas with small discs -/

variable (D) in
/-- The point `(a, v, k₀)`. -/
def frozen (k₀ : h.sections 0) (b : (X.nodes → ℂ) × W) : D.par 0 := (b.1, b.2, k₀)

lemma continuous_frozen (k₀ : h.sections 0) : Continuous (D.frozen k₀) :=
  continuous_fst.prodMk (continuous_snd.prodMk continuous_const)

/-- **The family `(a, v) ↦ D₃ f̂(a, v, k₀)` satisfies the conditions of the parametrix on the core**, over an atlas `A'`
whose necks are those of `A` from `s₀` on, if the glued necks are long compared with `s₀`. -/
theorem isCoreFamily {h' : IsCentre A' δ} {s₀ : ℝ} (hs : A.IsShift A' s₀) {k₀ : h.sections 0}
    {b₀ : (X.nodes → ℂ) × W} (hb : D.frozen k₀ b₀ ∈ D.dom) (hr : ‖b₀.1‖ < glSmall (2 * s₀ + 16))
    {T : (X.nodes → ℂ) × W → ScOperator h'.sections (h'.forms (ComplexAlong.of J h'.smooth))}
    (hT : ∀ b, D.frozen k₀ b ∈ D.dom → ∀ (ζ' : h'.sections 0) (ζ : h.sections 0), h.sec ζ = h'.sec ζ' →
      h'.form (ComplexAlong.of J h'.smooth) (T b 0 ζ') = D.lin (D.frozen k₀ b) ζ)
    {n : ℕ} {k : h'.sections n} (hk : h'.secL n k = h.sec k₀) :
    h'.IsCoreFamily n J L b₀ D.j Prod.snd (fun _ => k) T := by
  obtain ⟨-, T', -, hT'⟩ := h.exists_sectionsIso h'
  have ev : ∀ᶠ b : (X.nodes → ℂ) × W in 𝓝 b₀, D.frozen k₀ b ∈ D.dom ∧ ‖b.1‖ < glSmall (2 * s₀ + 16) :=
    Filter.Eventually.and ((continuous_frozen k₀).continuousAt.preimage_mem_nhds (isOpen_dom.mem_nhds hb))
      ((continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hr)
  have hlen : ∀ b : (X.nodes → ℂ) × W, ‖b.1‖ < glSmall (2 * s₀ + 16) → ∀ x : nodalPts X,
      b.1 (nodeOf x) ≠ 0 → 2 * s₀ + 16 < lenAt b.1 x := fun b hb x hx =>
    lt_glLength hx ((norm_le_pi_norm b.1 _).trans_lt hb)
  have h0 := hs.nonneg
  constructor
  · filter_upwards [ev] with b hb ζ' y hy
    rw [hT b hb.1 ζ' (T' 0 ζ') (hT' ζ'), hk, ← hT' ζ']
    have hyn : y ∉ nodalPts X := by
      rcases hy with hy | ⟨x, q, h1, -, rfl⟩
      · exact hy.1
      · exact neckPt_off h'.sep h1.le
    refine linForm_core hb.1 _ hyn fun x hx p hp he => ?_
    have hl : 2 * s₀ + 16 < lenAt b.1 x := hlen b hb.2 x hx
    change p.1 < lenAt b.1 x / 2 - 1
    suffices p.1 ≤ s₀ + 7 by linarith
    rcases hy with hy | ⟨x', q, h1, h2, h3⟩
    · by_contra hlt
      exact ((hs.offNecks y).1 hy).2 x p (by linarith) he
    · rw [hs.neckPt] at h3
      have hq : 0 ≤ (shiftPt s₀ q).1 := by simp only [shiftPt]; linarith
      have hx' : x = x' := D.disjoint.eq_of_mem (z := y)
        (he ▸ (neckPt_mem_deep hp.le).2 hp.le) (h3 ▸ (neckPt_mem_deep hq).2 hq)
      subst hx'
      have := fst_eq_of_neckPt hp.le hq (he.symm.trans h3)
      simp only [shiftPt] at this; linarith
  · filter_upwards [ev] with b hb ζ' _ hζ x q hq
    rw [hT b hb.1 ζ' (T' 0 ζ') (hT' ζ'), hs.neckPt]
    refine linForm_far hb.1 (c := s₀ + 6) (by linarith) (fun x hx => ?_) (fun x r hr => ?_) x
      (by simp only [shiftPt]; linarith)
    · have hl : 2 * s₀ + 16 < lenAt b.1 x := hlen b hb.2 x hx
      change _ < lenAt b.1 x; linarith
    · have := hζ x (r.1 - s₀, r.2) (by simp only; linarith)
      rw [hs.neckPt] at this
      rw [hT']
      convert this using 2 <;> simp [shiftPt]

end FillData

end GWMemoir.General
