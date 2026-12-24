import GWMemoir.General.ContractionFormJets
import GWMemoir.General.ContractionFormCalculus

/-!
# The derivative of the filled section on every level, without loss of level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §§4.4–4.5: Propositions 4.23 (2) and 4.25.

Let `B(p)`, `p = (a, v, k)`, be a family of forms which is given by coefficients in the blocks of the atlas
(`FillData.IsJet`), for all sections `k` in an open set.  Its derivatives in the direction of `k` are again such
families, so that they are sc-smooth in `(p, ζ)`, with `k` and `ζ` on the level `n` and values on the level `n`.

* `FillData.IsJet.fam`: the sc-smooth family of points of `h.forms`; `FillData.IsJet.form_fam`.
* `FillData.secInc n`: the inclusion `ζ ↦ (0, 0, ζ)` on the level `n`.
* `FillData.IsJet.hasDerivAt_levelMap`: the derivative along a line, in the norm of the level `n`.
* **`FillData.IsJet.dirJet`**: on every level the family has two continuous derivatives in the directions of the sections.
* `FillData.IsJet.levelOp n p`: the derivative as an operator on the level `n`, for `p` on the level `n`;
  **`stronglyContAt_levelOp`**, **`bddNear_levelOp`**, **`exists_levelOp_lipschitz`**, **`contDiffOn_levelMap_line`**.
* **`FillData.IsJet.linOp p`**: for a smooth point `p`, the derivative as an sc-operator; `linOp_level`: its levels;
  **`stronglyContAt_linOp`**, **`bddNear_linOp`**: families of smooth points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ}

open HolAtlas

/-! ## 1. Evaluation at a point -/

/-- The value of a form at a point, on the level `n`. -/
def IsCentre.formEval (h : IsCentre A δ) (JJ : ComplexAlong (E := E) u) (n : ℕ) (z : X.S) :
    h.forms JJ n →L[ℝ] (E2 →L[ℝ] E) :=
  (⟨(LinearMap.proj z : Form E X →ₗ[ℝ] _).comp (h.form JJ), h.continuous_form z⟩ :
    h.forms JJ 0 →L[ℝ] (E2 →L[ℝ] E)).comp ((h.forms JJ).toBase n)

lemma IsCentre.formEval_apply (h : IsCentre A δ) (JJ : ComplexAlong (E := E) u) (n : ℕ) (z : X.S)
    (v : h.forms JJ n) : h.formEval JJ n z v = h.form JJ ((h.forms JJ).toBase n v) z := rfl

/-- The values at the points separate the forms. -/
lemma IsCentre.eq_zero_of_formEval (h : IsCentre A δ) (JJ : ComplexAlong (E := E) u) (n : ℕ)
    (v : h.forms JJ n) (hv : ∀ ℓ ∈ range (h.formEval JJ n), ℓ v = 0) : v = 0 := by
  refine (h.forms JJ).toBase_injective n (h.form_injective (JJ := JJ) (funext fun z => ?_))
  rw [map_zero, map_zero]
  exact hv _ ⟨z, rfl⟩

namespace FillData

variable {h : IsCentre A δ} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {D : FillData h J L W}

/-! ## 2. The family on the levels -/

variable (D) in
/-- **The inclusion `ζ ↦ (0, 0, ζ)`** of the sections, on the level `n`. -/
def secInc (n : ℕ) : h.sections n →L[ℝ] D.par n :=
  (ContinuousLinearMap.inr ℝ (X.nodes → ℂ) (W × h.sections n)).comp
    (ContinuousLinearMap.inr ℝ W (h.sections n))

lemma norm_secInc (n : ℕ) (ζ : h.sections n) : ‖D.secInc n ζ‖ = ‖ζ‖ := by
  change ‖((0 : X.nodes → ℂ), ((0 : W), ζ))‖ = _
  rw [Prod.norm_def, Prod.norm_def]; simp

lemma toBase_line (n : ℕ) (p : D.par n) (ζ : h.sections n) (t : ℝ) :
    D.par.toBase n (p + t • D.secInc n ζ) = D.line (D.par.toBase n p) (h.sections.toBase n ζ) t := by
  have h1 : D.par.toBase n (D.secInc n ζ) = ((0, (0, h.sections.toBase n ζ)) : D.par 0) := by
    change D.par.toBase n ((0, (0, ζ)) : D.par n) = _
    rw [ScBanach.prod_toBase, ScBanach.prod_toBase]
    exact Prod.ext (map_zero _) (Prod.ext (map_zero _) rfl)
  rw [map_add, map_smul, h1]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change _ + t • (0 : X.nodes → ℂ) = _; rw [smul_zero, add_zero]; rfl
  · change _ + t • (0 : W) = _; rw [smul_zero, add_zero]; rfl

lemma isOpen_lvl_dom (n : ℕ) : IsOpen (D.par.lvlSet D.dom n) :=
  isOpen_dom.preimage (D.par.toBase n).continuous

variable {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {Ξ : D.par 0 → h.sections 0 → Form E X} {O : A.ι → Set (W × ℂ × V₁)}
  {Λ : A.ι → W × ℂ × V₁ → ℝ × V₁ × V₁ →L[ℝ] E} {r : E × E →L[ℝ] V₁}
  {Φ₁ Φ₂ : nodalPts X → V₂ → V₂ →L[ℝ] E} {P₁ P₂ : nodalPts X → V₂ →L[ℝ] E}
  {R : (E × E) × (E × E) →L[ℝ] V₂}

namespace IsJet

/-- **The sc-smooth family of the forms `Ξ(p, ζ)`.** -/
def fam (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) : D.parTwo 0 → h.forms D.JJ 0 := H.exists_family.choose

theorem isScSmooth_fam (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) : IsScSmooth (D.dom ×ˢ univ) H.fam :=
  H.exists_family.choose_spec.1

theorem form_fam (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) {p : D.par 0} (hp : p ∈ D.dom)
    (ζ : h.sections 0) : h.form D.JJ (H.fam (p, ζ)) = Ξ p ζ :=
  H.exists_family.choose_spec.2 (p, ζ) ⟨hp, mem_univ _⟩

/-- The family on the level `n`. -/
def lvl (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) (n : ℕ) (p : D.par n) (ζ : h.sections n) :
    h.forms D.JJ n := levelMap (E := D.parTwo) H.fam n (p, ζ)

lemma mem_lvl {n : ℕ} {p : D.par n} (hp : p ∈ D.par.lvlSet D.dom n) (ζ : h.sections n) :
    ((p, ζ) : D.parTwo n) ∈ D.parTwo.lvlSet (D.dom ×ˢ univ) n := by
  rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase]; exact ⟨hp, mem_univ _⟩

lemma toBase_lvl (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) {n : ℕ} {p : D.par n}
    (hp : p ∈ D.par.lvlSet D.dom n) (ζ : h.sections n) : (h.forms D.JJ).toBase n (H.lvl n p ζ) =
      H.fam (D.par.toBase n p, h.sections.toBase n ζ) := by
  rw [lvl, (H.isScSmooth_fam 0).toBase_levelMap (mem_lvl hp ζ), ScBanach.prod_toBase]

lemma formEval_lvl (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) {n : ℕ} {p : D.par n}
    (hp : p ∈ D.par.lvlSet D.dom n) (ζ : h.sections n) (z : X.S) :
    h.formEval D.JJ n z (H.lvl n p ζ) = Ξ (D.par.toBase n p) (h.sections.toBase n ζ) z := by
  rw [IsCentre.formEval_apply, H.toBase_lvl hp, H.form_fam hp]

/-- **The family is continuous on the level `n`**, for `p` and `ζ` on this level. -/
lemma continuousOn_lvl (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) (n : ℕ) :
    ContinuousOn (fun q : D.par n × h.sections n => H.lvl n q.1 q.2) (D.par.lvlSet D.dom n ×ˢ univ) :=
  ((H.isScSmooth_fam 0).continuousOn n).mono fun q hq => mem_lvl hq.1 q.2

/-- **The derivative along a line, in the norm of the level `n`.** -/
theorem hasDerivAt_levelMap (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) {n : ℕ} {p : D.par n}
    (hp : p ∈ D.par.lvlSet D.dom n) (ζ : h.sections n) :
    HasDerivAt (fun t : ℝ => H.lvl n (p + t • D.secInc n ζ) ζ) (H.step.lvl n p ζ) 0 := by
  have hc : Continuous fun t : ℝ => p + t • D.secInc n ζ := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0, p + t • D.secInc n ζ ∈ D.par.lvlSet D.dom n :=
    hc.continuousAt.preimage_mem_nhds ((isOpen_lvl_dom n).mem_nhds (by rwa [zero_smul, add_zero]))
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hin : ∀ t ∈ Ioo (-s) s, p + t • D.secInc n ζ ∈ D.par.lvlSet D.dom n := fun t ht =>
    hball t (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact ht)
  have := hasDerivAt_of_separating (h.eq_zero_of_formEval D.JJ n)
    (g := fun t : ℝ => H.lvl n (p + t • D.secInc n ζ) ζ)
    (c := fun t : ℝ => H.step.lvl n (p + t • D.secInc n ζ) ζ) hs
    ((H.step.continuousOn_lvl n).comp (f := fun t : ℝ => (p + t • D.secInc n ζ, ζ))
      (hc.prodMk continuous_const).continuousOn fun t ht => ⟨hin t ht, mem_univ _⟩) ?_
  · simpa only [zero_smul, add_zero] using this
  rintro _ ⟨z, rfl⟩ t ht
  rw [H.step.formEval_lvl (hin t ht)]
  have hp' := hin t ht
  rw [ScBanach.mem_lvlSet, toBase_line] at hp'
  rw [toBase_line]
  refine (H.hasDerivAt_line hp' z).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
  rw [H.formEval_lvl (hin τ hτ), toBase_line]

/-! ## 3. The operators on the levels -/

variable {B : D.par 0 → Form E X}

/-- The value of a family which does not depend on `ζ`. -/
lemma lvl_eq_zero (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) {n : ℕ} {p : D.par n}
    (hp : p ∈ D.par.lvlSet D.dom n) (ζ : h.sections n) : H.lvl n p ζ = H.lvl n p 0 := by
  refine (h.forms D.JJ).toBase_injective n (h.form_injective (JJ := D.JJ) ?_)
  rw [H.toBase_lvl hp, H.toBase_lvl hp, H.form_fam hp, H.form_fam hp]

/-- **On every level the family has two continuous derivatives in the directions of the sections**; `p` and `ζ` are on the
level `n`, and so are the values. -/
theorem dirJet (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) (n : ℕ) :
    DirJet (D.par.lvlSet D.dom n) (D.secInc n) (fun p => H.lvl n p 0) (H.step.lvl n)
      (H.step.step.lvl n) where
  isOpen := isOpen_lvl_dom n
  cont₁ := H.step.continuousOn_lvl n
  cont₂ := H.step.step.continuousOn_lvl n
  der₁ p hp ζ := by
    refine (H.hasDerivAt_levelMap hp ζ).congr_of_eventuallyEq ?_
    have hc : Continuous fun t : ℝ => p + t • D.secInc n ζ := by fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝 0, p + t • D.secInc n ζ ∈ D.par.lvlSet D.dom n :=
      hc.continuousAt.preimage_mem_nhds ((isOpen_lvl_dom n).mem_nhds (by rwa [zero_smul, add_zero]))
    filter_upwards [hev] with t ht using (H.lvl_eq_zero ht ζ).symm
  der₂ p hp ζ := H.step.hasDerivAt_levelMap hp ζ

/-- **The derivative in the directions of the sections, as an operator on the level `n`**. -/
def levelOp (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) (n : ℕ) (p : D.par n) :
    h.sections n →L[ℝ] h.forms D.JJ n := (H.dirJet n).op p

/-- The form of the derivative. -/
theorem form_levelOp (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) {n : ℕ} {p : D.par n}
    (hp : p ∈ D.par.lvlSet D.dom n) (ζ : h.sections n) :
    h.form D.JJ ((h.forms D.JJ).toBase n (H.levelOp n p ζ)) =
      D.jetDer (fun p _ => B p) (D.par.toBase n p) (h.sections.toBase n ζ) := by
  rw [levelOp, (H.dirJet n).op_apply hp, H.step.toBase_lvl hp, H.step.form_fam hp]

/-- **The derivatives are strongly continuous on the level `n`.** -/
theorem stronglyContAt_levelOp (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) {n : ℕ} {p : D.par n}
    (hp : p ∈ D.par.lvlSet D.dom n) : StronglyContAt (H.levelOp n) p := (H.dirJet n).stronglyContAt_op hp

/-- **The derivatives are bounded on the level `n`** near every point of this level. -/
theorem bddNear_levelOp (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) {n : ℕ} {p : D.par n}
    (hp : p ∈ D.par.lvlSet D.dom n) : BddNear (H.levelOp n) p := (H.dirJet n).bddNear_op hp

/-- **`|D₃f̂(a, v, k + η) ζ - D₃f̂(a, v, k) ζ|_n ≤ C |η|_n |ζ|_n`** near every point of the level `n`. -/
theorem exists_levelOp_lipschitz (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) {n : ℕ} {p₀ : D.par n}
    (hp : p₀ ∈ D.par.lvlSet D.dom n) : ∃ C > 0, ∃ r > 0, ball p₀ r ⊆ D.par.lvlSet D.dom n ∧
      ∀ p ∈ ball p₀ r, ∀ η : h.sections n, ‖η‖ < r → p + D.secInc n η ∈ D.par.lvlSet D.dom n ∧
        ‖H.levelOp n (p + D.secInc n η) - H.levelOp n p‖ ≤ C * ‖η‖ := (H.dirJet n).exists_lipschitz hp

/-- **The family is of class `C¹` in the section on the level `n`.** -/
theorem contDiffOn_levelMap_line (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) (n : ℕ) (p : D.par n) :
    ContDiffOn ℝ 1 (fun η => H.lvl n (p + D.secInc n η) 0) {η | p + D.secInc n η ∈ D.par.lvlSet D.dom n} :=
  (H.dirJet n).contDiffOn_line p

/-- The operators on the levels are compatible. -/
lemma toBase_levelOp (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) {n : ℕ} {p : D.par n}
    (hp : p ∈ D.par.lvlSet D.dom n) (ζ : h.sections n) : (h.forms D.JJ).toBase n (H.levelOp n p ζ) =
      H.levelOp 0 (D.par.toBase n p) (h.sections.toBase n ζ) := by
  refine h.form_injective (JJ := D.JJ) ?_
  rw [H.form_levelOp hp]
  have := H.form_levelOp (n := 0) (p := D.par.toBase n p) hp (h.sections.toBase n ζ)
  exact this.symm

/-! ## 4. The sc-operators at the smooth points -/

theorem isScOperator_levelOp (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) {p : D.par 0}
    (hp : p ∈ D.dom) (hs : p ∈ D.par.smooth) : IsScOperator (E := h.sections) (F := h.forms D.JJ) (H.levelOp 0 p) := fun n => by
  obtain ⟨q, rfl⟩ := D.par.mem_smooth_iff.1 hs n
  have hq : q ∈ D.par.lvlSet D.dom n := hp
  exact ⟨H.levelOp n q, fun ζ => H.toBase_levelOp hq ζ⟩

open scoped Classical in
/-- **The derivative `D₃f̂(p)` at a smooth point as an sc-operator** from the sections to the forms. -/
def linOp (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) (p : D.par 0) :
    ScOperator h.sections (h.forms D.JJ) :=
  if hp : p ∈ D.dom ∧ p ∈ D.par.smooth then (H.isScOperator_levelOp hp.1 hp.2).toScOperator
  else ⟨fun _ => 0, fun _ _ => map_zero _⟩

/-- The levels of the sc-operator. -/
theorem linOp_level (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) {n : ℕ} {q : D.par n}
    (hq : q ∈ D.par.lvlSet D.dom n) (hs : D.par.toBase n q ∈ D.par.smooth) :
    H.linOp (D.par.toBase n q) n = H.levelOp n q := by
  ext1 ζ
  refine (h.forms D.JJ).toBase_injective n ?_
  rw [H.toBase_levelOp hq, ScOperator.toBase_comm, linOp, dif_pos ⟨hq, hs⟩, IsScOperator.toScOperator_zero]

/-- **The form of the sc-operator is the derivative along the line.** -/
theorem form_linOp (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) {p : D.par 0} (hp : p ∈ D.dom)
    (hs : p ∈ D.par.smooth) (ζ : h.sections 0) :
    h.form D.JJ (H.linOp p 0 ζ) = D.jetDer (fun p _ => B p) p ζ := by
  have h1 := H.linOp_level (n := 0) (q := p) hp hs
  have h2 := H.form_levelOp (n := 0) (p := p) hp ζ
  rw [← h1] at h2
  exact h2

section Families

variable {Y : Type*} [TopologicalSpace Y] {p : Y → D.par 0} {y₀ : Y}

/-- **Families of smooth points are strongly continuous on the level `n`** if the points depend continuously on the parameter
on this level. -/
theorem stronglyContAt_linOp (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) {n : ℕ} {q : Y → D.par n}
    (hq : ∀ y, D.par.toBase n (q y) = p y) (hc : ContinuousAt q y₀) (hp : ∀ᶠ y in 𝓝 y₀, p y ∈ D.dom)
    (hs : ∀ y, p y ∈ D.par.smooth) : StronglyContAt (fun y => H.linOp (p y) n) y₀ := by
  intro ζ
  have e : ∀ y, p y ∈ D.dom → H.linOp (p y) n = H.levelOp n (q y) := fun y hy => by
    have h1 := H.linOp_level (n := n) (q := q y) (by rw [ScBanach.mem_lvlSet, hq]; exact hy)
      (by rw [hq]; exact hs y)
    rwa [hq] at h1
  have h1 := H.stronglyContAt_levelOp (n := n) (p := q y₀)
    (by rw [ScBanach.mem_lvlSet, hq]; exact hp.self_of_nhds) ζ
  have h2 : Tendsto (fun x : Y × h.sections n => (q x.1, x.2)) (𝓝 (y₀, ζ)) (𝓝 (q y₀, ζ)) :=
    (hc.comp (f := Prod.fst) (x := (y₀, ζ)) continuousAt_fst).prodMk continuousAt_snd
  simp only
  rw [e y₀ hp.self_of_nhds]
  refine (h1.comp h2).congr' ?_
  have h3 : ∀ᶠ x : Y × h.sections n in 𝓝 (y₀, ζ), p x.1 ∈ D.dom :=
    (show ContinuousAt (Prod.fst : Y × h.sections n → Y) (y₀, ζ) from continuousAt_fst).eventually hp
  filter_upwards [h3] with x hx
  rw [e _ hx]; rfl

/-- **Families of smooth points are bounded on the level `n`** near every parameter. -/
theorem bddNear_linOp (H : D.IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R) {n : ℕ} {q : Y → D.par n}
    (hq : ∀ y, D.par.toBase n (q y) = p y) (hc : ContinuousAt q y₀) (hp : ∀ᶠ y in 𝓝 y₀, p y ∈ D.dom)
    (hs : ∀ y, p y ∈ D.par.smooth) : BddNear (fun y => H.linOp (p y) n) y₀ := by
  obtain ⟨C, -, hC⟩ := (H.stronglyContAt_linOp hq hc hp hs).exists_bound
  exact ⟨C, hC⟩

end Families

end IsJet

end FillData

end GWMemoir.General
