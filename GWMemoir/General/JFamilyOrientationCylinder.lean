import GWMemoir.General.JFamilyOrientationComplex
import Polyfold.Chapter15.CylinderOrientationInvariance

/-!
# An orientation of a section over `[0,1] × X` from its restrictions to the lines

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, the paragraph after Remark 1.13 and Appendix 5.11;
2021 book, Remark 6.6.19, Definitions 6.6.16 and 12.5.4, Theorem 12.5.3.

Let `F` be an sc-Fredholm section functor over `[0,1] × X` which is `f₀` for `t < 1/3` and `f₁` for `t > 2/3`, and let `o₀`, `o₁` be
invariant orientations of `f₀`, `f₁`.  The orientation `e ∧ o₀` extends from `{t < 1/3}` to `[0,1] × X` along the lines `t ↦ (t, x)`.
If for the smooth points `x` of a dense open set `R` the orientations `o₀`, `o₁` at `x` are the complex ones for a continuous family of
complex structures `(J_t, I_t)` for which the linearization of `F_t` at `x` is complex linear up to an sc⁺-operator, then the extension
is `e ∧ o₁` for `t > 2/3`.  It is an orientation of `F` and it is preserved by the morphisms.

## Main results

* `HasComplexLine`: the hypothesis at a point `x`.
* `exists_isContOrOn_of_lines`: the continuous orientation of `F` with the two given ends.
* `isOrInvariant_of_line_start`: a continuous orientation of a section functor over `[0,1] × X` which is preserved by the morphisms
  `(0, φ)` is invariant.
* **`exists_orientation_of_lines`**: the orientation of `F` in the sense of Definition 12.5.4.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint Polyfold.UnitCube Polyfold.MPolyfold
open Polyfold.SBLocalization Polyfold.SEP

noncomputable section

namespace GWMemoir.General

open GWMemoir

open ComplexLine

universe u v

/-! ## 1. Values along a line -/

section Read

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-- An orientation is determined by its value at `L_s`. -/
theorem OperatorLine.eq_of_read_eq {f : X → Y} {c : StrongBundleChart PX P} {y : ℝ → X} (M : OperatorLine c f y) (hc : B.IsChart c)
    (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) {o o' : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf x hx} {s : ℝ}
    (h : M.read hc hf hsec o s = M.read hc hf hsec o' s) : o (y s) (M.smoothSet s) = o' (y s) (M.smoothSet s) := by
  have h1 := (Module.Ray.map (conjDet (fullT (M.pt hc s) M.full) (fullK (M.pt hc s) M.full) fun _ => rfl)).injective h
  exact (toChartOr hf (M.smoothSet s) c hc (M.source s)).injective
    (((M.pt hc s).orEquivRay hf (M.op_mem hc hf hsec s (M.A s) (M.L_eq s))).injective h1)

end Read

section Bundle

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-- **The hypothesis at the point `x`**: complex structures along the line `t ↦ (t, x)`, for which `o₀` at `x` is the complex
orientation at some `t < 1/3` and `o₁` at `x` is the complex orientation at some `t ∈ (2/3, 1)`. -/
def HasComplexLine (B : StrongBundle PX P) (F : (Fin 1 → unitInterval) × X → pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X))
    {f₀ f₁ : X → Y} (hf₀ : B.IsScFredholmSection f₀) (hf₁ : B.IsScFredholmSection f₁)
    (o₀ : ∀ y (hy : y ∈ PX.smoothSet), Orx f₀ hf₀ y hy) (o₁ : ∀ y (hy : y ∈ PX.smoothSet), Orx f₁ hf₁ y hy) (x : X) : Prop :=
  ∃ (c : StrongBundleChart PX P) (hc : B.IsChart c) (D : ComplexLine c F x) (t₀ t₁ : unitInterval),
    (t₀ : ℝ) < 1 / 3 ∧ 2 / 3 < (t₁ : ℝ) ∧ (t₁ : ℝ) < 1 ∧ D.IsComplexAt hc hf₀ o₀ t₀.2 ∧ D.IsComplexAt hc hf₁ o₁ t₁.2

/-- `{t < 1/3}`. -/
abbrev lowerEnd (X : Type u) : Set ((Fin 1 → unitInterval) × X) := {z | (z.1 0 : ℝ) < 1 / 3}

/-- `{t > 2/3}`. -/
abbrev upperEnd (X : Type u) : Set ((Fin 1 → unitInterval) × X) := {z | 2 / 3 < (z.1 0 : ℝ)}

lemma continuous_time : Continuous fun z : (Fin 1 → unitInterval) × X => (z.1 0 : ℝ) :=
  continuous_subtype_val.comp ((continuous_apply 0).comp continuous_fst)

lemma isOpen_lowerEnd : IsOpen (lowerEnd X) := isOpen_lt continuous_time continuous_const

lemma isOpen_upperEnd : IsOpen (upperEnd X) := isOpen_lt continuous_const continuous_time

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × ((Fin 1 → unitInterval) × X))]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin 1 → unitInterval) × X → X))
    (Prod.snd : (Fin n → ℝ) × ((Fin 1 → unitInterval) × X) → (Fin 1 → unitInterval) × X))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × ((Fin 1 → unitInterval) × X)))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj (pullbackProj P (Prod.snd : (Fin 1 → unitInterval) × X → X))
      (Prod.snd : (Fin n → ℝ) × ((Fin 1 → unitInterval) × X) → (Fin 1 → unitInterval) × X))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × ((Fin 1 → unitInterval) × X)) → (Fin n → ℝ) × ((Fin 1 → unitInterval) × X)))]
  [ParacompactSpace ((Fin 1 → unitInterval) × X)]
  [ParacompactSpace (pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X))]
  {F : (Fin 1 → unitInterval) × X → pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X)}

/-- **The orientation of `F` with the ends `e ∧ o₀` and `e ∧ o₁`.** -/
theorem exists_isContOrOn_of_lines (hX : ((cubePolyfold 1).prod PX).IsTame) (hbump : ((cubePolyfold 1).prod PX).AdmitsBumpFunctions)
    (hsec : B.HasScPlusSectionsThrough) (hsec' : (ivBundle B).HasScPlusSectionsThrough)
    (hFt : (ivBundle B).IsScFredholmSectionTame F) {f₀ f₁ : X → Y} (hf₀ : B.IsScFredholmSection f₀) (hf₁ : B.IsScFredholmSection f₁)
    (hfc₀ : (ivBundle B).IsScFredholmSectionTame (cubeLift (n := 1) f₀ hf₀.isScSmooth.1))
    (hfc₁ : (ivBundle B).IsScFredholmSectionTame (cubeLift (n := 1) f₁ hf₁.isScSmooth.1))
    (hF₀ : EqOn (cubeLift (n := 1) f₀ hf₀.isScSmooth.1) F (lowerEnd X))
    (hF₁ : EqOn (cubeLift (n := 1) f₁ hf₁.isScSmooth.1) F (upperEnd X))
    {o₀ : ∀ y (hy : y ∈ PX.smoothSet), Orx f₀ hf₀ y hy} {o₁ : ∀ y (hy : y ∈ PX.smoothSet), Orx f₁ hf₁ y hy}
    (h₀ : IsContOrOn (orLocalTransport hX hbump hfc₀ hsec') univ (ivFirstFun hf₀ hfc₀.toIsScFredholmSection hsec o₀))
    (h₁ : IsContOrOn (orLocalTransport hX hbump hfc₁ hsec') univ (ivFirstFun hf₁ hfc₁.toIsScFredholmSection hsec o₁))
    {R : Set X} (hR : IsOpen R) (hRd : Dense R) (hline : ∀ x ∈ R, x ∈ PX.smoothSet → HasComplexLine B F hf₀ hf₁ o₀ o₁ x) :
    ∃ o : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx (B := ivBundle B) F hFt.toIsScFredholmSection z hz,
      IsContOrOn (orLocalTransport hX hbump hFt hsec') univ o ∧
      (∀ z hz, z ∈ lowerEnd X → o z hz = germOr (B := ivBundle B) hfc₀.toIsScFredholmSection hFt.toIsScFredholmSection hsec'
        isOpen_lowerEnd hF₀ (ivFirstFun hf₀ hfc₀.toIsScFredholmSection hsec o₀) z hz) ∧
      ∀ z hz, z ∈ upperEnd X → o z hz = germOr (B := ivBundle B) hfc₁.toIsScFredholmSection hFt.toIsScFredholmSection hsec'
        isOpen_upperEnd hF₁ (ivFirstFun hf₁ hfc₁.toIsScFredholmSection hsec o₁) z hz := by
  have g₀ := isContOrOn_germOr hX hbump hfc₀ hFt hsec' isOpen_lowerEnd hF₀ (h₀.mono_or isOpen_lowerEnd (subset_univ _))
  have g₁ := isContOrOn_germOr hX hbump hfc₁ hFt hsec' isOpen_upperEnd hF₁ (h₁.mono_or isOpen_upperEnd (subset_univ _))
  obtain ⟨o, ho, hoe⟩ := exists_extension_of_lines (by norm_num : (0 : ℝ) < 1 / 3) g₀
  refine ⟨o, ho, hoe, fun z hz hzV => ?_⟩
  refine eq_of_dense_lines (ho.mono_or isOpen_upperEnd (subset_univ _)) g₁ hR hRd (fun z hz hzV hzR => ?_) hz hzV
  obtain ⟨q, x⟩ := z
  have hxs : x ∈ PX.smoothSet := (prod_cube_mem_smoothSet_iff (z := (q, x))).1 hz
  obtain ⟨c, hc, D, t₀, t₁, ht₀, ht₁, ht₁', c₀, c₁⟩ := hline x hzR hxs
  have ht₀' : (t₀ : ℝ) < 1 := ht₀.trans (by norm_num)
  let q₀ := F (q, x)
  have e₀ : (timeAt t₀ t₁ 0 0 : unitInterval) = t₀ := congrFun (timeAt_zero t₀ t₁) 0
  have e₁ : (timeAt t₀ t₁ 1 0 : unitInterval) = t₁ := congrFun (timeAt_one t₀ t₁) 0
  have m₀ : ∀ y : X, (timeAt t₀ t₁ 0, y) ∈ lowerEnd X := fun y => by
    change ((timeAt t₀ t₁ 0 0 : unitInterval) : ℝ) < 1 / 3; rw [e₀]; exact ht₀
  have m₁ : ∀ y : X, (timeAt t₀ t₁ 1, y) ∈ upperEnd X := fun y => by
    change 2 / 3 < ((timeAt t₀ t₁ 1 0 : unitInterval) : ℝ); rw [e₁]; exact ht₁
  -- the two orientations agree at `(t₁, x)`
  have k₀ : D.IsLineComplex q₀ hc hFt hsec' ht₀' ht₁' o 0 := by
    refine (D.isLineComplex_iff_isComplexAt q₀ hc hFt hsec' ht₀' ht₁' hf₀ hfc₀.toIsScFredholmSection hsec isOpen_lowerEnd hF₀ o₀ 0 m₀
      fun hz => hoe _ hz (m₀ x)).2 ?_
    have : ∀ t : unitInterval, t = t₀ → D.IsComplexAt hc hf₀ o₀ t.2 := by rintro _ rfl; exact c₀
    exact this _ e₀
  have k₁ : D.IsLineComplex q₀ hc hFt hsec' ht₀' ht₁' o 1 :=
    (D.isLineComplex_iff q₀ hc hX hbump hFt hsec' ht₀' ht₁' ho (fun _ => mem_univ _) 0 1).1 k₀
  have k₂ : D.IsLineComplex q₀ hc hFt hsec' ht₀' ht₁' (germOr (B := ivBundle B) hfc₁.toIsScFredholmSection hFt.toIsScFredholmSection
      hsec' isOpen_upperEnd hF₁ (ivFirstFun hf₁ hfc₁.toIsScFredholmSection hsec o₁)) 1 := by
    refine (D.isLineComplex_iff_isComplexAt q₀ hc hFt hsec' ht₀' ht₁' hf₁ hfc₁.toIsScFredholmSection hsec isOpen_upperEnd hF₁ o₁ 1 m₁
      fun hz => rfl).2 ?_
    have : ∀ t : unitInterval, t = t₁ → D.IsComplexAt hc hf₁ o₁ t.2 := by rintro _ rfl; exact c₁
    exact this _ e₁
  have k := (D.operatorLine q₀ hc hFt.isScSmooth ht₀' ht₁').eq_of_read_eq (isChart_ivChart timeChart hc q₀)
    hFt.toIsScFredholmSection hsec' (k₁.trans k₂.symm)
  -- and hence on the segment from `(t₁, x)` to `(q, x)`
  let γ : (Fin 1 → ℝ) → (Fin 1 → unitInterval) × X := fun a => (timeAt t₁ (q 0) (a 0), x)
  have hγ : (rnPolyfold 1).IsScSmoothMap ((cubePolyfold 1).prod PX) γ := by
    refine IsScSmoothOn.prodMk (isScSmoothMap_toCube (contDiff_pi.2 fun i => ?_)) (isScSmoothMap_const hxs)
    exact (contDiff_timeAt t₁ (q 0)).comp (contDiff_apply ℝ ℝ (0 : Fin 1))
  have hγV : ∀ s ∈ Icc (0 : ℝ) 1, γ (pt1 s) ∈ upperEnd X := fun s _ =>
    (convex_Ioi (2 / 3 : ℝ)) ht₁ hzV (sub_nonneg.2 (Real.smoothTransition.le_one s)) (Real.smoothTransition.nonneg s)
      (sub_add_cancel _ _)
  have a₀ : γ (pt1 0) = (timeAt t₀ t₁ 1, x) := by
    change (timeAt t₁ (q 0) 0, x) = _
    rw [timeAt_zero, timeAt_one]
  have a₁ : γ (pt1 1) = (q, x) := by
    change (timeAt t₁ (q 0) 1, x) = _
    rw [timeAt_one]
    exact Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]) rfl
  have hs₁ := (D.operatorLine q₀ hc hFt.isScSmooth ht₀' ht₁').smoothSet 1
  exact ((ho.mono_or isOpen_upperEnd (subset_univ _)).2 γ hγ hγV a₀ a₁ hs₁ hz).symm.trans
    ((congrArg _ k).trans (g₁.2 γ hγ hγV a₀ a₁ hs₁ hz))

end Bundle

/-! ## 2. The morphisms -/

section Morphisms

variable {A : SEP.{u}}

/-- **Invariance along the lines**: a continuous orientation of a section functor over `[0,1] × X` which is preserved by the morphisms
`(0, φ)` is preserved by all morphisms. -/
theorem isOrInvariant_of_line_start {F : (A.cubeSEP 1).Obj → (A.cubeSEP 1).W}
    [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × (A.cubeSEP 1).Obj)]
    [∀ n : ℕ, ParacompactSpace (pullbackSpace (A.cubeSEP 1).P (Prod.snd : (Fin n → ℝ) × (A.cubeSEP 1).Obj → (A.cubeSEP 1).Obj))]
    [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × (A.cubeSEP 1).Obj))]
    [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj (A.cubeSEP 1).P
        (Prod.snd : (Fin n → ℝ) × (A.cubeSEP 1).Obj → (A.cubeSEP 1).Obj))
      (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × (A.cubeSEP 1).Obj) → (Fin n → ℝ) × (A.cubeSEP 1).Obj))]
    (hX : (A.cubeSEP 1).X.PObj.IsTame) (hbump : (A.cubeSEP 1).X.PObj.AdmitsBumpFunctions)
    (hF : (A.cubeSEP 1).E.IsScFredholmSectionFunctor F) (hFt : (A.cubeSEP 1).B.IsScFredholmSectionTame F)
    (hsec' : (A.cubeSEP 1).B.HasScPlusSectionsThrough) {o : ∀ z (hz : z ∈ (A.cubeSEP 1).X.PObj.smoothSet), Orx F hF.2 z hz}
    (ho : IsContOrOn (orLocalTransport hX hbump hFt hsec') univ o)
    (h0 : ∀ (φ : A.Mor) (hs : ((0, A.X.src φ) : (Fin 1 → unitInterval) × A.Obj) ∈ (A.cubeSEP 1).X.PObj.smoothSet)
      (hs' : ((0, A.X.tgt φ) : (Fin 1 → unitInterval) × A.Obj) ∈ (A.cubeSEP 1).X.PObj.smoothSet),
      (A.cubeSEP 1).E.orMor hF hsec' ((0, φ) : (Fin 1 → unitInterval) × A.Mor) rfl rfl hs hs' (o _ hs) = o _ hs') :
    (A.cubeSEP 1).E.IsOrInvariant hF hsec' o := by
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PObj
  have := A.B.paracompactSpace_pullback ((cubePolyfold 1).prod A.X.PObj) (Prod.snd : (Fin 1 → unitInterval) × A.Obj → A.Obj)
  intro σ z z' hz hz' hs hs'
  obtain ⟨q, φ⟩ := σ
  subst hz hz'
  have hxs : A.X.src φ ∈ A.X.PObj.smoothSet := (prod_cube_mem_smoothSet_iff (PX := A.X.PObj) (z := (q, A.X.src φ))).1 hs
  have hxs' : A.X.tgt φ ∈ A.X.PObj.smoothSet := (prod_cube_mem_smoothSet_iff (PX := A.X.PObj) (z := (q, A.X.tgt φ))).1 hs'
  have m : ∀ p : Fin 1 → unitInterval, ((p, A.X.src φ) : (Fin 1 → unitInterval) × A.Obj) ∈ (A.cubeSEP 1).X.PObj.smoothSet :=
    fun p => (prod_cube_mem_smoothSet_iff (PX := A.X.PObj) (z := (p, A.X.src φ))).2 hxs
  have m' : ∀ p : Fin 1 → unitInterval, ((p, A.X.tgt φ) : (Fin 1 → unitInterval) × A.Obj) ∈ (A.cubeSEP 1).X.PObj.smoothSet :=
    fun p => (prod_cube_mem_smoothSet_iff (PX := A.X.PObj) (z := (p, A.X.tgt φ))).2 hxs'
  let Q : (Fin 1 → unitInterval) → Prop := fun p =>
    (A.cubeSEP 1).E.orMor hF hsec' ((p, φ) : (Fin 1 → unitInterval) × A.Mor) rfl rfl (m p) (m' p) (o _ (m p)) = o _ (m' p)
  have hQ : IsLocallyConstant Q := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p₀ => ?_
    let σ₀ : (A.cubeSEP 1).Mor := ((p₀, φ) : (Fin 1 → unitInterval) × A.Mor)
    obtain ⟨hC, hmem, -⟩ := (A.cubeSEP 1).E.theorem_12_5_3_push_hyp hF hsec' hX hbump hFt σ₀ rfl rfl (m p₀) (m' p₀) ho
    obtain ⟨N, hN, hpN, hNt, -, hNe⟩ := A.X.cubeProd_tgtInv_eq_near (n := 1) (p₀, φ)
    have hval : ∀ p, ((p, A.X.tgt φ) : (Fin 1 → unitInterval) × A.Obj) ∈ N →
        ((A.cubeSEP 1).E.morIso σ₀).pullOrx hF.2 hF.2 ((A.cubeSEP 1).E.eqOn_morIso_of_functor hF σ₀) hsec' hsec' o _ (m' p) =
          (A.cubeSEP 1).E.orMor hF hsec' ((p, φ) : (Fin 1 → unitInterval) × A.Mor) rfl rfl (m p) (m' p) (o _ (m p)) := fun p hp => by
      have e : ((A.cubeSEP 1).X.sheetAt σ₀).tgtInv ((p, A.X.tgt φ) : (Fin 1 → unitInterval) × A.Obj) =
          ((p, φ) : (Fin 1 → unitInterval) × A.Mor) :=
        (hNe _ hp).trans (Prod.ext rfl ((A.X.sheetAt φ).isScDiffeoOn_tgt.left_inv φ (A.X.mem_sheetAt φ)))
      have h1 := (A.cubeSEP 1).E.orMor_tgtInv_eq_pullOrx hF hsec' σ₀ (y' := ((p, A.X.tgt φ) : (Fin 1 → unitInterval) × A.Obj))
        (hNt hp) (z := ((p, A.X.src φ) : (Fin 1 → unitInterval) × A.Obj)) (by rw [e]; rfl) (m p) (m' p) o
      refine h1.symm.trans ?_
      have h2 : ∀ (τ : (A.cubeSEP 1).Mor) (_ : τ = ((p, φ) : (Fin 1 → unitInterval) × A.Mor)) (a) (b),
          (A.cubeSEP 1).E.orMor hF hsec' τ a b (m p) (m' p) (o _ (m p)) =
            (A.cubeSEP 1).E.orMor hF hsec' ((p, φ) : (Fin 1 → unitInterval) × A.Mor) rfl rfl (m p) (m' p) (o _ (m p)) := by
        rintro _ rfl _ _; rfl
      exact h2 _ e _ _
    have hev : ∀ᶠ p in 𝓝 p₀, ((p, A.X.tgt φ) : (Fin 1 → unitInterval) × A.Obj) ∈ N :=
      (Continuous.prodMk continuous_id continuous_const).continuousAt.preimage_mem_nhds (hN.mem_nhds hpN)
    have h3 := eventually_eq_iff (PX := A.X.PObj) (P := pullbackProj A.P (Prod.snd : (Fin 1 → unitInterval) × A.Obj → A.Obj))
      (B := ivBundle A.B) hC ho (q₀ := p₀) (x := A.X.tgt φ) (hmem (mem_univ _))
      (mem_univ _) m'
    filter_upwards [hev, h3] with p hp h
    refine propext ?_
    change _ = _ ↔ _ = _
    rw [← hval p hp, ← hval p₀ hpN]
    exact h
  have h : Q q = Q 0 := hQ.apply_eq_of_preconnectedSpace q 0
  exact (iff_of_eq h).2 (h0 φ (m 0) (m' 0))

/-! ## 3. The theorem -/

set_option maxHeartbeats 1600000 in -- the bundle of `A.cubeSEP 1` is unfolded to `ivBundle A.B`
/-- **An orientation of `F` over `[0,1] × X` with the ends `e ∧ o₀` and `e ∧ o₁`** (Definition 12.5.4): `F` is `f₀` for `t < 1/3` and
`f₁` for `t > 2/3`, and at the smooth points `x` of a dense open set `R` the orientations `o₀`, `o₁` are the complex ones for a
continuous family of complex structures along the line `t ↦ (t, x)`. -/
theorem exists_orientation_of_lines (hd : ∀ x, A.X.PObj.degIndex x = 0) (hbump : A.X.PObj.AdmitsBumpFunctions)
    (hsec : A.B.HasScPlusSectionsThrough) (hsec' : (A.cubeSEP 1).B.HasScPlusSectionsThrough) {f₀ f₁ : A.Obj → A.W}
    (hf₀ : A.E.IsScFredholmSectionFunctor f₀) (hft₀ : A.B.IsScFredholmSectionTame f₀) (hf₁ : A.E.IsScFredholmSectionFunctor f₁)
    (hft₁ : A.B.IsScFredholmSectionTame f₁) {F : (A.cubeSEP 1).Obj → (A.cubeSEP 1).W}
    (hF : (A.cubeSEP 1).E.IsScFredholmSectionFunctor F) (hFt : (A.cubeSEP 1).B.IsScFredholmSectionTame F)
    (hF₀ : EqOn (cubeLiftEp (n := 1) f₀ hf₀.1.1.1) F (lowerEnd A.Obj)) (hF₁ : EqOn (cubeLiftEp (n := 1) f₁ hf₁.1.1.1) F (upperEnd A.Obj))
    {o₀ : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f₀ hf₀.2 y hy} {o₁ : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f₁ hf₁.2 y hy}
    (ho₀ : haveI := paracompactSpace_rn_prod A.X.PObj
      haveI := paracompactSpace_rn_pullback A.B
      IsSectionOrientation f₀ hf₀.2 o₀)
    (ho₁ : haveI := paracompactSpace_rn_prod A.X.PObj
      haveI := paracompactSpace_rn_pullback A.B
      IsSectionOrientation f₁ hf₁.2 o₁)
    (hinv₀ : A.E.IsOrInvariant hf₀ hsec o₀) {R : Set A.Obj} (hR : IsOpen R) (hRd : Dense R)
    (hline : ∀ x ∈ R, x ∈ A.X.PObj.smoothSet → HasComplexLine A.B F hf₀.2 hf₁.2 o₀ o₁ x) :
    ∃ o : ∀ z (hz : z ∈ (A.cubeSEP 1).X.PObj.smoothSet), Orx F hF.2 z hz,
      (A.cubeSEP 1).E.IsOrInvariant hF hsec' o ∧
      (haveI := paracompactSpace_rn_prod (A.cubeSEP 1).X.PObj
       haveI := paracompactSpace_rn_pullback (A.cubeSEP 1).B
       IsSectionOrientation F hF.2 o) ∧
      OrientationsAgreeOn (A := A.cubeSEP 1) (lowerEnd A.Obj) (isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf₀ hft₀).2 hF.2
        (cubeOrientation hf₀ hft₀ hsec o₀) o ∧
      OrientationsAgreeOn (A := A.cubeSEP 1) (upperEnd A.Obj) (isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf₁ hft₁).2 hF.2
        (cubeOrientation hf₁ hft₁ hsec o₁) o := by
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PObj
  have := A.B.paracompactSpace_pullback ((cubePolyfold 1).prod A.X.PObj) (Prod.snd : (Fin 1 → unitInterval) × A.Obj → A.Obj)
  have i1 := paracompactSpace_rn_prod ((cubePolyfold 1).prod A.X.PObj)
  have i2 := paracompactSpace_rn_pullback (ivBundle A.B)
  have i3 := paracompactSpace_rn_rn_prod ((cubePolyfold 1).prod A.X.PObj)
  have i4 := paracompactSpace_rn_rn_pullback (ivBundle A.B)
  have j1 := paracompactSpace_rn_prod (A.cubeSEP 1).X.PObj
  have j2 := paracompactSpace_rn_pullback (A.cubeSEP 1).B
  have j3 := paracompactSpace_rn_rn_prod (A.cubeSEP 1).X.PObj
  have j4 := paracompactSpace_rn_rn_pullback (A.cubeSEP 1).B
  have hX : A.X.PObj.IsTame := A.X.isTame_of_degIndex_eq_zero hd
  have hXC : ((cubePolyfold 1).prod A.X.PObj).IsTame := prod_cube_isTame hX
  have hbumpC : ((cubePolyfold 1).prod A.X.PObj).AdmitsBumpFunctions := admitsBumpFunctions_prod_cube hbump
  have hc₀ : (ivBundle A.B).IsScFredholmSectionTame (cubeLift (n := 1) f₀ hf₀.2.isScSmooth.1) := hft₀.paramCube (n := 1)
  have hc₁ : (ivBundle A.B).IsScFredholmSectionTame (cubeLift (n := 1) f₁ hf₁.2.isScSmooth.1) := hft₁.paramCube (n := 1)
  have crit : ∀ {G : (Fin 1 → unitInterval) × A.Obj → pullbackSpace A.P (Prod.snd : (Fin 1 → unitInterval) × A.Obj → A.Obj)}
      (hG : (ivBundle A.B).IsScFredholmSectionTame G)
      (o : ∀ z (hz : z ∈ ((cubePolyfold 1).prod A.X.PObj).smoothSet), Orx (B := ivBundle A.B) G hG.toIsScFredholmSection z hz),
      IsSectionOrientation (B := ivBundle A.B) G hG.toIsScFredholmSection o ↔
        IsContOrOn (orLocalTransport hXC hbumpC hG hsec') univ o := fun hG o =>
    (isSectionOrientation_iff_continuous hXC hbumpC hG hsec' o).trans
      (continuous_orSec_iff _ (isTwoPointed_of_hasScPlusSectionsThrough hG hsec') o)
  obtain ⟨o, ho, hl, hu⟩ := exists_isContOrOn_of_lines hXC hbumpC hsec hsec' (F := F) hFt hf₀.2 hf₁.2 hc₀ hc₁ hF₀ hF₁
    ((crit hc₀ _).1 (isSectionOrientation_cubeOrientation hX hbump hf₀ hft₀ ho₀))
    ((crit hc₁ _).1 (isSectionOrientation_cubeOrientation hX hbump hf₁ hft₁ ho₁)) hR hRd hline
  have hinvC := isOrInvariant_cubeOrientation hf₀ hft₀ hsec hsec' o₀ hinv₀
  have m0 : ∀ y : A.Obj, ((0, y) : (Fin 1 → unitInterval) × A.Obj) ∈ lowerEnd A.Obj := fun y => by
    change ((0 : unitInterval) : ℝ) < 1 / 3; norm_num
  refine ⟨o, isOrInvariant_of_line_start hXC hbumpC hF hFt hsec' ho fun φ hs hs' => ?_, (crit hFt o).2 ho, ?_, ?_⟩
  · have h1 := orMor_germOr (A := A.cubeSEP 1) (isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf₀ hft₀) hF hsec' isOpen_lowerEnd hF₀
      ((0, φ) : (Fin 1 → unitInterval) × A.Mor) rfl rfl hs hs' (m0 _) (m0 _) (hinvC ((0, φ) : (Fin 1 → unitInterval) × A.Mor) rfl rfl hs hs')
    exact (congrArg _ (hl _ hs (m0 _))).trans (h1.trans (hl _ hs' (m0 _)).symm)
  · intro y hy c hc hyc hcV L h h'
    refine Eq.trans ?_ (congrArg (fun ô => toChartOr hF.2 hy c hc hyc ô ⟨L, h'⟩) (hl y hy (hcV hyc))).symm
    exact (germOr_apply _ _ hsec' isOpen_lowerEnd hF₀ _ hy (hcV hyc) c hc hyc h h').symm
  · intro y hy c hc hyc hcV L h h'
    refine Eq.trans ?_ (congrArg (fun ô => toChartOr hF.2 hy c hc hyc ô ⟨L, h'⟩) (hu y hy (hcV hyc))).symm
    exact (germOr_apply _ _ hsec' isOpen_upperEnd hF₁ _ hy (hcV hyc) c hc hyc h h').symm

end Morphisms

end GWMemoir.General
