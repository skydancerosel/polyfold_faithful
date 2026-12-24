import GWMemoir.General.JFamilyOrientationCylinder

/-!
# An orientation of a section over `[0,1] × X` from its restrictions to lines, up to morphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, the paragraph after Remark 1.13 and Appendix 5.11;
2021 book, Remark 6.6.19, Definitions 6.6.16 and 12.5.4, Theorem 12.5.3.

Let `F` be an sc-Fredholm section functor over `[0,1] × X` which is `f₀` for `t < 1/3` and `f₁` for `t > 2/3`, and let `o₀`, `o₁` be
invariant orientations of `f₀`, `f₁`.  In `exists_orientation_of_lines` the complex structures along the lines `t ↦ (t, x)` are given
for the smooth points `x` of a dense open set `R`.  Since all orientations are preserved by the morphisms, it is enough that every
smooth point of `R` is the target of a morphism whose source has such a line.  In the application `X` is a disjoint union of
uniformizing families, `R` is the set of the maps on surfaces without nodes, and the lines are given in the families centred at such maps.

## Main results

* `eq_upperEnd_of_hasComplexLine`: on the line of one point `x` the extension of `e ∧ o₀` is `e ∧ o₁` for `t > 2/3`.
* **`exists_orientation_of_lines_mor`**: the orientation of `F` in the sense of Definition 12.5.4.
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

/-! ## 1. The upper end on a line -/

section Bundle

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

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

/-- **The upper end on the line of one point `x`.**  A continuous orientation `o` of `F` which is `e ∧ o₀` for `t < 1/3` is `e ∧ o₁` at
the points `(q, x)` with `q > 2/3`, if `o₀` and `o₁` at `x` are the complex orientations for complex structures along the line. -/
theorem eq_upperEnd_of_hasComplexLine (hX : ((cubePolyfold 1).prod PX).IsTame) (hbump : ((cubePolyfold 1).prod PX).AdmitsBumpFunctions)
    (hsec : B.HasScPlusSectionsThrough) (hsec' : (ivBundle B).HasScPlusSectionsThrough)
    (hFt : (ivBundle B).IsScFredholmSectionTame F) {f₀ f₁ : X → Y} (hf₀ : B.IsScFredholmSection f₀) (hf₁ : B.IsScFredholmSection f₁)
    (hfc₀ : (ivBundle B).IsScFredholmSectionTame (cubeLift (n := 1) f₀ hf₀.isScSmooth.1))
    (hfc₁ : (ivBundle B).IsScFredholmSectionTame (cubeLift (n := 1) f₁ hf₁.isScSmooth.1))
    (hF₀ : EqOn (cubeLift (n := 1) f₀ hf₀.isScSmooth.1) F (lowerEnd X))
    (hF₁ : EqOn (cubeLift (n := 1) f₁ hf₁.isScSmooth.1) F (upperEnd X))
    {o₀ : ∀ y (hy : y ∈ PX.smoothSet), Orx f₀ hf₀ y hy} {o₁ : ∀ y (hy : y ∈ PX.smoothSet), Orx f₁ hf₁ y hy}
    (h₁ : IsContOrOn (orLocalTransport hX hbump hfc₁ hsec') univ (ivFirstFun hf₁ hfc₁.toIsScFredholmSection hsec o₁))
    {o : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx (B := ivBundle B) F hFt.toIsScFredholmSection z hz}
    (ho : IsContOrOn (orLocalTransport hX hbump hFt hsec') univ o)
    (hoe : ∀ z hz, z ∈ lowerEnd X → o z hz = germOr (B := ivBundle B) hfc₀.toIsScFredholmSection hFt.toIsScFredholmSection hsec'
        isOpen_lowerEnd hF₀ (ivFirstFun hf₀ hfc₀.toIsScFredholmSection hsec o₀) z hz)
    {x : X} (hline : HasComplexLine B F hf₀ hf₁ o₀ o₁ x) {q : Fin 1 → unitInterval}
    (hz : (q, x) ∈ ((cubePolyfold 1).prod PX).smoothSet) (hzV : (q, x) ∈ upperEnd X) :
    o (q, x) hz = germOr (B := ivBundle B) hfc₁.toIsScFredholmSection hFt.toIsScFredholmSection hsec'
        isOpen_upperEnd hF₁ (ivFirstFun hf₁ hfc₁.toIsScFredholmSection hsec o₁) (q, x) hz := by
  have g₁ := isContOrOn_germOr hX hbump hfc₁ hFt hsec' isOpen_upperEnd hF₁ (h₁.mono_or isOpen_upperEnd (subset_univ _))
  have hxs : x ∈ PX.smoothSet := (prod_cube_mem_smoothSet_iff (z := (q, x))).1 hz
  obtain ⟨c, hc, D, t₀, t₁, ht₀, ht₁, ht₁', c₀, c₁⟩ := hline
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

/-! ## 2. The theorem -/

section Morphisms

variable {A : SEP.{u}}

set_option maxHeartbeats 1600000 in -- the bundle of `A.cubeSEP 1` is unfolded to `ivBundle A.B`
/-- **An orientation of `F` over `[0,1] × X` with the ends `e ∧ o₀` and `e ∧ o₁`** (Definition 12.5.4): `F` is `f₀` for `t < 1/3` and
`f₁` for `t > 2/3`, `o₀`, `o₁` are invariant, and every smooth point of a dense open set `R` is the target of a morphism from a point `x` at which
`o₀`, `o₁` are the complex orientations for a continuous family of complex structures along the line `t ↦ (t, x)`. -/
theorem exists_orientation_of_lines_mor (hd : ∀ x, A.X.PObj.degIndex x = 0) (hbump : A.X.PObj.AdmitsBumpFunctions)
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
    (hinv₀ : A.E.IsOrInvariant hf₀ hsec o₀) (hinv₁ : A.E.IsOrInvariant hf₁ hsec o₁) {R : Set A.Obj} (hR : IsOpen R) (hRd : Dense R)
    (hline : ∀ x ∈ R, x ∈ A.X.PObj.smoothSet →
      ∃ φ : A.Mor, A.X.tgt φ = x ∧ HasComplexLine A.B F hf₀.2 hf₁.2 o₀ o₁ (A.X.src φ)) :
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
  have k₀ := (crit hc₀ _).1 (isSectionOrientation_cubeOrientation hX hbump hf₀ hft₀ ho₀)
  have k₁ := (crit hc₁ _).1 (isSectionOrientation_cubeOrientation hX hbump hf₁ hft₁ ho₁)
  have g₀ := isContOrOn_germOr hXC hbumpC hc₀ hFt hsec' isOpen_lowerEnd hF₀ (k₀.mono_or isOpen_lowerEnd (subset_univ _))
  have g₁ := isContOrOn_germOr hXC hbumpC hc₁ hFt hsec' isOpen_upperEnd hF₁ (k₁.mono_or isOpen_upperEnd (subset_univ _))
  obtain ⟨o, ho, hl⟩ := exists_extension_of_lines (by norm_num : (0 : ℝ) < 1 / 3) g₀
  have hinvC := isOrInvariant_cubeOrientation hf₀ hft₀ hsec hsec' o₀ hinv₀
  have hinvC₁ := isOrInvariant_cubeOrientation hf₁ hft₁ hsec hsec' o₁ hinv₁
  have m0 : ∀ y : A.Obj, ((0, y) : (Fin 1 → unitInterval) × A.Obj) ∈ lowerEnd A.Obj := fun y => by
    change ((0 : unitInterval) : ℝ) < 1 / 3; norm_num
  have hinv : (A.cubeSEP 1).E.IsOrInvariant hF hsec' o := isOrInvariant_of_line_start hXC hbumpC hF hFt hsec' ho fun φ hs hs' => by
    have h1 := orMor_germOr (A := A.cubeSEP 1) (isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf₀ hft₀) hF hsec' isOpen_lowerEnd hF₀
      ((0, φ) : (Fin 1 → unitInterval) × A.Mor) rfl rfl hs hs' (m0 _) (m0 _) (hinvC ((0, φ) : (Fin 1 → unitInterval) × A.Mor) rfl rfl hs hs')
    exact (congrArg _ (hl _ hs (m0 _))).trans (h1.trans (hl _ hs' (m0 _)).symm)
  have hu : ∀ z hz, z ∈ upperEnd A.Obj → o z hz = germOr (B := ivBundle A.B) hc₁.toIsScFredholmSection hFt.toIsScFredholmSection hsec'
      isOpen_upperEnd hF₁ (ivFirstFun hf₁.2 hc₁.toIsScFredholmSection hsec o₁) z hz := fun z hz hzV => by
    refine eq_of_dense_lines (ho.mono_or isOpen_upperEnd (subset_univ _)) g₁ hR hRd (fun z hz hzV hzR => ?_) hz hzV
    obtain ⟨q, x⟩ := z
    have hxs : x ∈ A.X.PObj.smoothSet := (prod_cube_mem_smoothSet_iff (PX := A.X.PObj) (z := (q, x))).1 hz
    obtain ⟨φ, rfl, hφ⟩ := hline x hzR hxs
    have hys : A.X.src φ ∈ A.X.PObj.smoothSet := (A.X.src_mem_smoothSet_iff φ).2 hxs
    have hs : ((q, A.X.src φ) : (Fin 1 → unitInterval) × A.Obj) ∈ (A.cubeSEP 1).X.PObj.smoothSet :=
      (prod_cube_mem_smoothSet_iff (PX := A.X.PObj) (z := (q, A.X.src φ))).2 hys
    have h1 := eq_upperEnd_of_hasComplexLine hXC hbumpC hsec hsec' hFt hf₀.2 hf₁.2 hc₀ hc₁ hF₀ hF₁ k₁ ho hl hφ hs hzV
    have h2 := orMor_germOr (A := A.cubeSEP 1) (isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf₁ hft₁) hF hsec' isOpen_upperEnd hF₁
      ((q, φ) : (Fin 1 → unitInterval) × A.Mor) rfl rfl hs hz hzV hzV (hinvC₁ ((q, φ) : (Fin 1 → unitInterval) × A.Mor) rfl rfl hs hz)
    exact (hinv ((q, φ) : (Fin 1 → unitInterval) × A.Mor) rfl rfl hs hz).symm.trans ((congrArg _ h1).trans h2)
  refine ⟨o, hinv, (crit hFt o).2 ho, ?_, ?_⟩
  · intro y hy c hc hyc hcV L h h'
    refine Eq.trans ?_ (congrArg (fun ô => toChartOr hF.2 hy c hc hyc ô ⟨L, h'⟩) (hl y hy (hcV hyc))).symm
    exact (germOr_apply _ _ hsec' isOpen_lowerEnd hF₀ _ hy (hcV hyc) c hc hyc h h').symm
  · intro y hy c hc hyc hcV L h h'
    refine Eq.trans ?_ (congrArg (fun ô => toChartOr hF.2 hy c hc hyc ô ⟨L, h'⟩) (hu y hy (hcV hyc))).symm
    exact (germOr_apply _ _ hsec' isOpen_upperEnd hF₁ _ hy (hcV hyc) c hc hyc h h').symm

end Morphisms

end GWMemoir.General
