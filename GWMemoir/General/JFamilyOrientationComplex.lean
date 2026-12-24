import GWMemoir.General.JFamilyOperatorPath
import GWMemoir.General.JFamilyOrientationLines
import GWMemoir.General.JFamilyOrientationGerms
import GWMemoir.General.FilledCRSectionLinearization

/-!
# The complex orientations along a line `t ↦ (t, x)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, the paragraph after Remark 1.13 and Appendix 5.11;
2021 book, Remark 6.6.19, Definitions 6.6.12 and 12.5.4.

Let `F` be an sc-Fredholm section over `[0,1] × X`, and `F_t = F(t, ·)`.  At a smooth point `x`, in a chart with full fibres, suppose
that there are complex structures `J_t` of `E₀` and `I_t` of `F₀`, continuous in `t ∈ [0,1]` in the operator norm, such that
`DF_t(x) + I_t DF_t(x) J_t` is an sc⁺-operator.  Then the complex linear operators `L_t = ½(DF_t(x) - I_t DF_t(x) J_t)` give the
operators `(σ, v) ↦ L_t v` in `Lin(F, (t, x))`, and `e ∧` the complex orientation of `L_t`, `e` the standard direction of `[0,1]`, is
continuous along the line.

## Main results

* `ComplexLine`: the complex structures along the line.
* `ComplexLine.operatorLine`: the operators `(σ, v) ↦ L_t v` as members of `Lin(F, (t, x))`.
* **`ComplexLine.isLineComplex_iff`**: along the line a continuous orientation of `F` is `e ∧` the complex one everywhere or nowhere.
* `ComplexLine.IsComplexAt`, `ComplexLine.exists_complexLinear`: an orientation at `x` of a section `f = F_t` is the complex one.
* **`ComplexLine.isLineComplex_iff_isComplexAt`**: where `F` does not depend on `t`, `e ∧ o` is `e ∧` the complex orientation if and
  only if `o` is the complex orientation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint Polyfold.UnitCube Polyfold.MPolyfold

noncomputable section

namespace GWMemoir.General

open GWMemoir

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-- **Complex structures along the line `t ↦ (t, x)`**, in a chart of `X` with full fibres. -/
structure ComplexLine (c : StrongBundleChart PX P)
    (F : (Fin 1 → unitInterval) × X → pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X)) (x : X) where
  full : P1olFull c
  source : x ∈ c.φ.source
  smooth : x ∈ PX.smoothSet
  /-- The sc-derivative of the principal part of `F_t` at `x`. -/
  Bf : ℝ → c.φ.model.E 0 →L[ℝ] c.F 0
  deriv : ∀ (q : Fin 1 → unitInterval) z, c.φ.model.E.toBase 1 z = c.φ x →
    scDeriv c.U (c.principal (prodSlice F q) ∘ r c.R) z = Bf (q 0)
  Bf_cont : ContinuousOn Bf (Icc 0 1)
  /-- The complex structures of `E₀`. -/
  J : ℝ → c.φ.model.E 0 →L[ℝ] c.φ.model.E 0
  J_cont : ContinuousOn J (Icc 0 1)
  J_sq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, J t (J t v) = -v
  /-- The complex structures of `F₀`. -/
  I : ℝ → c.F 0 →L[ℝ] c.F 0
  I_cont : ContinuousOn I (Icc 0 1)
  I_sq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, I t (I t v) = -v
  plus : ∀ t ∈ Icc (0 : ℝ) 1, ∃ A : ScOperator c.φ.model.E c.F.shift, ∀ v,
    c.F.toBase 1 (A 0 v) = Bf t v + I t (Bf t (J t v))

/-- The chart `t ↦ t` of `[0,1]` on `[0, 1)`. -/
abbrev timeChart : Fin 1 → Bool := fun _ => true

lemma timeChart_apply (q : Fin 1 → unitInterval) : @Eq (Fin 1 → ℝ) (chart timeChart q) fun i => (q i : ℝ) := by
  rw [chart_apply]; funext i; simp [fl]

lemma mem_timeChart_source {q : Fin 1 → unitInterval} (h : (q 0 : ℝ) < 1) : q ∈ (chart timeChart).source := by
  rw [chart_source]
  intro i
  rw [Subsingleton.elim i 0]
  simpa [fl] using h

lemma ivSign_timeChart : ivSign timeChart = 1 := by simp [ivSign]

/-- An orientation transferred from `f` to `g`, read along a line of operators for `g`, has the values of the orientation of `f`. -/
theorem OperatorLine.read_germOr {f g : X → Y} {c : StrongBundleChart PX P} {y : ℝ → X} (M : OperatorLine c g y) (hc : B.IsChart c)
    (hf : B.IsScFredholmSection f) (hg : B.IsScFredholmSection g) (hsec : B.HasScPlusSectionsThrough) {V : Set X} (hV : IsOpen V)
    (hfg : EqOn f g V) (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy) {o' : ∀ y (hy : y ∈ PX.smoothSet), Orx g hg y hy} (s : ℝ)
    (hsV : y s ∈ V) (ho : o' (y s) (M.smoothSet s) = germOr hf hg hsec hV hfg o (y s) (M.smoothSet s)) :
    ∃ hm : M.op hc s (M.L s) ∈ (M.pt hc s).linSet f, M.read hc hg hsec o' s =
      fullRead (M.pt hc s) M.full (toChartOr hf (M.smoothSet s) c hc (M.source s) (o (y s) (M.smoothSet s))) hm (M := M.L s)
        fun _ => rfl := by
  have hm' := M.op_mem hc hg hsec s (M.A s) (M.L_eq s)
  have hm : M.op hc s (M.L s) ∈ (M.pt hc s).linSet f := by
    rw [linSet_eq_of_eqOn hf.isScSmooth hg.isScSmooth hV hfg hsV]; exact hm'
  refine ⟨hm, congrArg (Module.Ray.map (conjDet (fullT (M.pt hc s) M.full) (fullK (M.pt hc s) M.full) fun _ => rfl)) ?_⟩
  exact (congrArg (fun ô => toChartOr hg (M.smoothSet s) c hc (M.source s) ô ⟨M.op hc s (M.L s), hm'⟩) ho).trans
    (germOr_apply hf hg hsec hV hfg o (M.smoothSet s) hsV c hc (M.source s) hm hm')

namespace ComplexLine

variable {c : StrongBundleChart PX P}
  {F : (Fin 1 → unitInterval) × X → pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X)} {x : X} (D : ComplexLine c F x)

/-- The complex linear part `L_t` of `DF_t(x)`. -/
def L (t : ℝ) : c.φ.model.E 0 →L[ℝ] c.F 0 := (1 / 2 : ℝ) • (D.Bf t - (D.I t).comp ((D.Bf t).comp (D.J t)))

theorem L_J {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : c.φ.model.E 0) : D.L t (D.J t v) = D.I t (D.L t v) := by
  simp only [L, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, map_smul,
    map_sub, D.J_sq t ht, D.I_sq t ht, map_neg]
  congr 1; abel

theorem L_cont : ContinuousOn D.L (Icc 0 1) :=
  ContinuousOn.const_smul (D.Bf_cont.sub (D.I_cont.clm_comp (D.Bf_cont.clm_comp D.J_cont))) (1 / 2 : ℝ)

/-- `L_t - DF_t(x)` as an sc⁺-operator. -/
theorem exists_L_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ A : c.φ.model.E 0 →L[ℝ] c.F.shift 0,
    IsScOperator (E := c.φ.model.E) (F := c.F.shift) A ∧ ∀ v, D.L t v = D.Bf t v + c.F.toBase 1 (A v) := by
  obtain ⟨A, hA⟩ := D.plus t ht
  refine ⟨(-(1 / 2 : ℝ)) • A 0, fun m => ?_, fun v => ?_⟩
  · obtain ⟨T, hT⟩ := A.isScOperator m
    refine ⟨(-(1 / 2 : ℝ)) • T, fun v => ?_⟩
    rw [smul_apply, smul_apply, map_smul, hT]
  · change _ = _ + c.F.toBase 1 ((-(1 / 2 : ℝ)) • A 0 v)
    rw [map_smul, hA]
    simp only [L, smul_apply, sub_apply, ContinuousLinearMap.comp_apply]
    module

/-! ## 1. The product chart -/

section Chart

variable [ParacompactSpace (pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X))]

omit [ParacompactSpace (pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X))] in
/-- The product chart has full fibres. -/
theorem full_ivChart (hc : P1olFull c) (b : Fin 1 → Bool)
    (q₀ : pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X)) : P1olFull (ivChart b c q₀) := by
  rintro ⟨a, z⟩ hz k
  have hzU : z ∈ c.U := hz.2
  have h1 : r c.R z = z := p1ol_full_r hc hzU
  have h2 : c.φ (c.φ.symm z) = z := c.φ.apply_symm_apply (by rw [p1ol_full_O hc]; exact hzU)
  change (((a, r c.R z) : (Fin 1 → ℝ) × c.φ.model.E 0), (c.R (c.φ (c.φ.symm (r c.R z)), k)).2) = ((a, z), k)
  rw [h1, h2, hc z hzU k]
  rfl

private lemma prod_mem_smooth {E : ScBanach} (a : Fin 1 → ℝ) {u : E 0} (hu : u ∈ E.smooth) :
    ((a, u) : (Fin 1 → ℝ) × E 0) ∈ ((rnSc 1).prod E).smooth := by
  refine (((rnSc 1).prod E).mem_smooth_iff).2 fun m => ?_
  obtain ⟨w, hw⟩ := E.mem_smooth_iff.1 hu m
  refine ⟨((a, w) : (Fin 1 → ℝ) × E m), ?_⟩
  rw [ScBanach.prod_toBase]
  exact Prod.ext (ScBanach.const_toBase _ _ _) hw

/-- The derivative of `u ↦ (a, u)`. -/
private lemma scDeriv_incl {E : ScBanach} {C U : Set (E 0)} (hU : IsRelOpenInQuadrant E C U) (a : Fin 1 → ℝ) :
    IsSc1 (F := (rnSc 1).prod E) U (fun u => ((a, u) : (Fin 1 → ℝ) × E 0)) ∧
      ∀ z ∈ E.lvlSet U 1, ∀ v : E 0,
        scDeriv (F := (rnSc 1).prod E) U (fun u => ((a, u) : (Fin 1 → ℝ) × E 0)) z v = ((0, v) : (Fin 1 → ℝ) × E 0) := by
  have h1 : IsSc1 (F := (rnSc 1).prod E) U (fun u => ((a, u) : (Fin 1 → ℝ) × E 0)) :=
    ((isScSmooth_const_of_mem_smooth (F := rnSc 1) hU.isScDomain (k := a)
      ((rnSc 1).mem_smooth_iff.2 fun m => ⟨a, by rw [ScBanach.const_toBase]⟩)).scPair hU.isScDomain
      (isScSmooth_id hU.isScDomain)).isSc1
  refine ⟨h1, fun z hz v => ?_⟩
  have hfd := h1.isSc1With_scDeriv.hasFDerivWithinAt z hz
  have hfd' : HasFDerivWithinAt ((fun u : E 0 => ((a, u) : (Fin 1 → ℝ) × E 0)) ∘ E.toBase 1)
      ((ContinuousLinearMap.inr ℝ (Fin 1 → ℝ) (E 0)).comp (E.toBase 1)) (E.lvlSet U 1) z :=
    ((hasFDerivAt_const a z).prodMk (E.toBase 1).hasFDerivAt).hasFDerivWithinAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have e := ContinuousLinearMap.ext_of_comp_toBase_one (E := E)
    ((hU.isScDomain.uniqueDiffWithinAt 1 z hz).eq hfd hfd')
  exact congrArg (fun T : E 0 →L[ℝ] (Fin 1 → ℝ) × E 0 => T v) e

variable (q₀ : pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X))

/-- **The partial derivative in the direction of `X`** of the principal part of `F` is that of `F_t`. -/
theorem scDeriv_slice {b : Fin 1 → Bool} (hc : B.IsChart c) (hF : (ivBundle B).IsScSmoothSection F)
    {q : Fin 1 → unitInterval} (hq : q ∈ (chart b).source) {z : c.φ.model.E 1} (hz : c.φ.model.E.toBase 1 z = c.φ x)
    (hx : x ∈ c.φ.source) (v : c.φ.model.E 0) :
    scDeriv (ivChart b c q₀).U ((ivChart b c q₀).principal F ∘ r (ivChart b c q₀).R)
        (((chart b q : Fin 1 → ℝ), z) : (ivChart b c q₀).φ.model.E 1) ((0, v) : (Fin 1 → ℝ) × c.φ.model.E 0) =
      scDeriv c.U (c.principal (prodSlice F q) ∘ r c.R) z v := by
  set pc := ivChart b c q₀ with hpc
  have hG : IsSc1 pc.U (pc.principal F ∘ r pc.R) := hF.isSc1_principal_comp_r (isChart_ivChart b hc q₀)
  set a : Fin 1 → ℝ := chart b q with ha
  have hzU : c.φ.model.E.toBase 1 z ∈ c.U := by
    rw [hz]
    exact mem_U_of_mem_O c.isRetraction (by rw [c.r_image]; exact c.φ.mapsTo_model x hx)
  obtain ⟨h1, h2⟩ := scDeriv_incl c.relOpen a
  have hmaps : MapsTo (fun u => ((a, u) : (Fin 1 → ℝ) × c.φ.model.E 0)) c.U pc.U := fun u hu => ⟨chart_mem_modelO hq, hu⟩
  have hchain := scDeriv_comp_apply' (F := pc.φ.model.E) c.relOpen pc.relOpen h1 hG hmaps hzU v
  have hlvl : levelMap (E := c.φ.model.E) (F := pc.φ.model.E) (fun u => ((a, u) : (Fin 1 → ℝ) × c.φ.model.E 0)) 1 z =
      ((a, z) : pc.φ.model.E 1) := by
    apply pc.φ.model.E.toBase_injective 1
    refine (IsSc0.toBase_levelMap (m := 1) h1.isSc0 hzU).trans ?_
    exact Prod.ext rfl rfl
  have hfun : (pc.principal F ∘ r pc.R) ∘ (fun u => ((a, u) : (Fin 1 → ℝ) × c.φ.model.E 0)) =
      c.principal (prodSlice F q) ∘ r c.R := by
    funext u
    have e : (chart b).symm a = q := (chart b).symm_apply_apply hq
    change (c (F ((chart b).symm a, c.φ.symm (r c.R u))).1.2).2 = _
    rw [e]
    rfl
  rw [hlvl, hfun] at hchain
  exact (congrArg (fun w : pc.φ.model.E 0 => scDeriv pc.U (pc.principal F ∘ r pc.R) ((a, z) : pc.φ.model.E 1) w)
    (h2 z hzU v)).symm.trans hchain

end Chart

/-! ## 2. The operators `(σ, v) ↦ L_t v` -/

/-- The line `s ↦ (τ_s, x)`, with `τ` running from `t₀` to `t₁`. -/
def timeAt (t₀ t₁ : unitInterval) (s : ℝ) : Fin 1 → unitInterval := fun _ =>
  ⟨(1 - Real.smoothTransition s) * t₀ + Real.smoothTransition s * t₁,
    (convex_Icc (0 : ℝ) 1) t₀.2 t₁.2 (sub_nonneg.2 (Real.smoothTransition.le_one s)) (Real.smoothTransition.nonneg s)
      (sub_add_cancel _ _)⟩

lemma timeAt_zero (t₀ t₁ : unitInterval) : timeAt t₀ t₁ 0 = fun _ => t₀ :=
  funext fun _ => Subtype.ext (by simp [timeAt])

lemma timeAt_one (t₀ t₁ : unitInterval) : timeAt t₀ t₁ 1 = fun _ => t₁ :=
  funext fun _ => Subtype.ext (by simp [timeAt])

lemma contDiff_timeAt (t₀ t₁ : unitInterval) : ContDiff ℝ ∞ fun s => (timeAt t₀ t₁ s 0 : ℝ) :=
  ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    (Real.smoothTransition.contDiff.mul contDiff_const)

lemma timeAt_lt_one {t₀ t₁ : unitInterval} (h₀ : (t₀ : ℝ) < 1) (h₁ : (t₁ : ℝ) < 1) (s : ℝ) : (timeAt t₀ t₁ s 0 : ℝ) < 1 :=
  (convex_Iio (1 : ℝ)) h₀ h₁ (sub_nonneg.2 (Real.smoothTransition.le_one s)) (Real.smoothTransition.nonneg s)
    (sub_add_cancel _ _)

/-- `(σ, v) ↦ (v, σ)`. -/
abbrev swapE (c : StrongBundleChart PX P) : ((Fin 1 → ℝ) × c.φ.model.E 0) ≃L[ℝ] c.φ.model.E 0 × (Fin 1 → ℝ) :=
  ContinuousLinearEquiv.prodComm ℝ (Fin 1 → ℝ) (c.φ.model.E 0)

/-- **The operator `(σ, v) ↦ L v`.** -/
abbrev hatOp (L : c.φ.model.E 0 →L[ℝ] c.F 0) : ((Fin 1 → ℝ) × c.φ.model.E 0) →L[ℝ] c.F 0 :=
  extConjOp (swapE c) (ContinuousLinearEquiv.refl ℝ (c.F 0)) L

lemma hatOp_apply (L : c.φ.model.E 0 →L[ℝ] c.F 0) (w : (Fin 1 → ℝ) × c.φ.model.E 0) : hatOp L w = L w.2 := by
  change extOp L (w.2, w.1) = _
  rw [extOp_apply]

lemma continuous_hatOp : Continuous (hatOp (c := c)) := by
  have h : (hatOp (c := c)) = fun L : c.φ.model.E 0 →L[ℝ] c.F 0 =>
      L.comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (c.φ.model.E 0)) :=
    funext fun L => ContinuousLinearMap.ext fun w => hatOp_apply L w
  rw [h]
  exact continuous_id.clm_comp continuous_const

section Operators

variable [ParacompactSpace ((Fin 1 → unitInterval) × X)]
  [ParacompactSpace (pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X))]
  (q₀ : pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X)) (hc : B.IsChart c)
  (hF : (ivBundle B).IsScSmoothSection F) {t₀ t₁ : unitInterval} (h₀ : (t₀ : ℝ) < 1) (h₁ : (t₁ : ℝ) < 1)

include D in
/-- The point of `E₁` over `x`. -/
theorem exists_z : ∃ z : c.φ.model.E 1, c.φ.model.E.toBase 1 z = c.φ x := exists_lift_of_smooth c D.source D.smooth

/-- The point of `E₁` over `x`. -/
def z : c.φ.model.E 1 := D.exists_z.choose

theorem z_spec : c.φ.model.E.toBase 1 D.z = c.φ x := D.exists_z.choose_spec

/-- The derivative of the principal part of `F` at `(t, x)` in the direction of `[0,1]`. -/
def timeDeriv (q : Fin 1 → unitInterval) : c.F 0 :=
  scDeriv (ivChart timeChart c q₀).U ((ivChart timeChart c q₀).principal F ∘ r (ivChart timeChart c q₀).R)
    (((chart timeChart q : Fin 1 → ℝ), D.z) : (ivChart timeChart c q₀).φ.model.E 1)
    ((fun _ => 1, 0) : (Fin 1 → ℝ) × c.φ.model.E 0)

lemma hat_mem_U {q : Fin 1 → unitInterval} (hq : (q 0 : ℝ) < 1) :
    (((chart timeChart q : Fin 1 → ℝ), D.z) : (ivChart timeChart c q₀).φ.model.E 1) ∈
      (ivChart timeChart c q₀).φ.model.E.lvlSet (ivChart timeChart c q₀).U 1 := by
  have h1 : c.φ.model.E.toBase 1 D.z ∈ c.U := by
    rw [D.z_spec, ← p1ol_full_O D.full]; exact c.φ.mapsTo_model x D.source
  exact ⟨chart_mem_modelO (mem_timeChart_source hq), h1⟩

include hc hF in
/-- **The derivative of the principal part of `F`** at `(t, x)`. -/
theorem scDeriv_eq {q : Fin 1 → unitInterval} (hq : (q 0 : ℝ) < 1) (w : (Fin 1 → ℝ) × c.φ.model.E 0) :
    scDeriv (ivChart timeChart c q₀).U ((ivChart timeChart c q₀).principal F ∘ r (ivChart timeChart c q₀).R)
        (((chart timeChart q : Fin 1 → ℝ), D.z) : (ivChart timeChart c q₀).φ.model.E 1) w =
      D.Bf (q 0) w.2 + w.1 0 • D.timeDeriv q₀ q := by
  have h1 := scDeriv_slice q₀ hc hF (mem_timeChart_source hq) D.z_spec D.source w.2
  rw [D.deriv q D.z D.z_spec] at h1
  have e : w = ((0, w.2) : (Fin 1 → ℝ) × c.φ.model.E 0) + w.1 0 • ((fun _ => 1, 0) : (Fin 1 → ℝ) × c.φ.model.E 0) := by
    refine Prod.ext (funext fun i => ?_) ?_
    · rw [Subsingleton.elim i 0]; simp
    · simp
  rw [← h1, timeDeriv]
  conv_lhs => rw [e]
  exact (map_add _ _ _).trans (congrArg _ (map_smul _ _ _))

include hc hF in
theorem timeDeriv_mem_smooth {q : Fin 1 → unitInterval} (hq : (q 0 : ℝ) < 1) : D.timeDeriv q₀ q ∈ c.F.smooth := by
  have hG := hF.isSc1_principal_comp_r (isChart_ivChart timeChart hc q₀)
  have h1 : c.φ.model.E.toBase 1 D.z ∈ c.φ.model.E.smooth := by
    rw [D.z_spec]; exact (MPolyfold.mem_smoothSet_iff c.isChart D.source).1 D.smooth
  have hs : ((rnSc 1).prod c.φ.model.E).toBase 1 ((chart timeChart q : Fin 1 → ℝ), D.z) ∈ ((rnSc 1).prod c.φ.model.E).smooth := by
    rw [ScBanach.prod_toBase]; exact prod_mem_smooth _ h1
  have hop : IsScOperator (E := (rnSc 1).prod c.φ.model.E) (F := c.F) _ :=
    isScOperator_scDeriv_of_smooth hG (D.hat_mem_U q₀ hq) hs
  refine c.F.mem_smooth_iff.2 fun m => ?_
  obtain ⟨T, hT⟩ := hop m
  obtain ⟨y, hy⟩ := (((rnSc 1).prod c.φ.model.E).mem_smooth_iff).1
    (prod_mem_smooth (fun _ => (1 : ℝ)) (Submodule.zero_mem c.φ.model.E.smooth)) m
  exact ⟨T y, (hT y).trans (by rw [hy]; rfl)⟩

include hc hF in
theorem continuous_timeDeriv {q : ℝ → Fin 1 → unitInterval} (hq : Continuous q) (hq1 : ∀ s, (q s 0 : ℝ) < 1) :
    Continuous fun s => D.timeDeriv q₀ (q s) := by
  set pc := ivChart timeChart c q₀ with hpc
  have hG : IsSc1 pc.U (pc.principal F ∘ r pc.R) := hF.isSc1_principal_comp_r (isChart_ivChart timeChart hc q₀)
  have h1 := hG.isSc1With_scDeriv.tangent_isSc0.continuousOn_base
  have h2 : Continuous fun s => ((((chart timeChart (q s) : Fin 1 → ℝ), D.z), (fun _ => 1, 0)) :
      ((Fin 1 → ℝ) × c.φ.model.E 1) × ((Fin 1 → ℝ) × c.φ.model.E 0)) := by
    refine Continuous.prodMk (Continuous.prodMk ?_ continuous_const) continuous_const
    simp_rw [timeChart_apply]
    exact continuous_pi fun i => continuous_subtype_val.comp ((continuous_apply i).comp hq)
  exact continuous_snd.comp (h1.comp_continuous (f := fun s => ((((chart timeChart (q s) : Fin 1 → ℝ), D.z), (fun _ => 1, 0)) :
    pc.φ.model.E.tangent 0)) h2 fun s => D.hat_mem_U q₀ (hq1 s))

include hc hF in
/-- `(σ, v) ↦ L_t v` differs from `DF(t, x)` by an sc⁺-operator. -/
theorem exists_hat_eq {q : Fin 1 → unitInterval} (hq : (q 0 : ℝ) < 1) :
    ∃ A : ScOperator (ivChart timeChart c q₀).φ.model.E (ivChart timeChart c q₀).F.shift, ∀ w : (Fin 1 → ℝ) × c.φ.model.E 0,
      hatOp (D.L (q 0)) w = D.Bf (q 0) w.2 + w.1 0 • D.timeDeriv q₀ q + c.F.toBase 1 (A 0 w) := by
  obtain ⟨A, hA, hAL⟩ := D.exists_L_eq (q 0).2
  have hw := D.timeDeriv_mem_smooth q₀ hc hF hq
  obtain ⟨w₁, hw₁⟩ := c.F.mem_smooth_iff.1 hw 1
  let T : ((Fin 1 → ℝ) × c.φ.model.E 0) →L[ℝ] c.F.shift 0 :=
    A.comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (c.φ.model.E 0)) -
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (c.φ.model.E 0))).smulRight (w₁ : c.F.shift 0)
  have hT : IsScOperator (E := (rnSc 1).prod c.φ.model.E) (F := c.F.shift) T := by
    refine isScOperator_of_mapsTo fun m w => ?_
    obtain ⟨Am, hAm⟩ := hA m
    obtain ⟨wm, hwm⟩ := c.F.mem_smooth_iff.1 hw (m + 1)
    have e : c.F.shift.toBase m wm = w₁ := by
      apply c.F.toBase_injective 1
      rw [hw₁, ← hwm]
      exact (c.F.shift_toBase m wm).symm
    refine ⟨Am w.2 - (w.1 : Fin 1 → ℝ) 0 • wm, ?_⟩
    rw [map_sub, map_smul, hAm, e, ScBanach.prod_toBase]
    change _ = A (c.φ.model.E.toBase m w.2) - ((rnSc 1).toBase m w.1 : Fin 1 → ℝ) 0 • w₁
    rw [ScBanach.const_toBase]
  refine ⟨IsScOperator.toScOperator (E := (rnSc 1).prod c.φ.model.E) hT, fun w => ?_⟩
  have e0 : IsScOperator.toScOperator (E := (rnSc 1).prod c.φ.model.E) hT 0 = T := IsScOperator.toScOperator_zero hT
  refine Eq.trans ?_ (congrArg (fun S : ((Fin 1 → ℝ) × c.φ.model.E 0) →L[ℝ] c.F.shift 0 =>
    D.Bf (q 0) w.2 + w.1 0 • D.timeDeriv q₀ q + c.F.toBase 1 (S w)) e0).symm
  change _ = _ + c.F.toBase 1 (A w.2 - w.1 0 • w₁)
  rw [hatOp_apply, hAL, map_sub, map_smul, hw₁]
  abel

/-- **The line `s ↦ (τ_s, x)` with the operators `(σ, v) ↦ L_{τ_s} v`.** -/
def operatorLine : OperatorLine (ivChart timeChart c q₀) F (fun s => (timeAt t₀ t₁ s, x)) where
  full := full_ivChart D.full timeChart q₀
  smooth g hg := by
    refine IsScSmoothOn.prodMk (isScSmoothMap_toCube (contDiff_pi.2 fun i => ?_)) (isScSmoothMap_const D.smooth)
    exact (contDiff_timeAt t₀ t₁).comp (hg.comp (contDiff_apply ℝ ℝ (0 : Fin 1)))
  cont := (continuous_pi fun _ => Continuous.subtype_mk (contDiff_timeAt t₀ t₁).continuous _).prodMk continuous_const
  source s := mem_ivChart_source q₀ D.source (mem_timeChart_source (timeAt_lt_one h₀ h₁ s))
  Bf s := (D.Bf (timeAt t₀ t₁ s 0)).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (c.φ.model.E 0)) +
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (c.φ.model.E 0))).smulRight (D.timeDeriv q₀ (timeAt t₀ t₁ s))
  deriv s z hz := by
    have e : z = (((chart timeChart (timeAt t₀ t₁ s) : Fin 1 → ℝ), D.z) : (ivChart timeChart c q₀).φ.model.E 1) := by
      apply (ivChart timeChart c q₀).φ.model.E.toBase_injective 1
      refine hz.trans (Eq.symm ?_)
      refine (ScBanach.prod_toBase (rnSc 1) c.φ.model.E 1 _).trans ?_
      exact Prod.ext (ScBanach.const_toBase _ _ _) D.z_spec
    rw [e]
    exact ContinuousLinearMap.ext fun w => D.scDeriv_eq q₀ hc hF (timeAt_lt_one h₀ h₁ s) w
  Bf_cont := by
    have h1 : Continuous fun s => (timeAt t₀ t₁ s 0 : ℝ) := (contDiff_timeAt t₀ t₁).continuous
    have h2 : Continuous fun s => timeAt t₀ t₁ s := continuous_pi fun _ => Continuous.subtype_mk h1 _
    refine Continuous.add ((D.Bf_cont.comp_continuous h1 fun s => (timeAt t₀ t₁ s 0).2).clm_comp continuous_const) ?_
    exact (ContinuousLinearMap.smulRightL ℝ ((Fin 1 → ℝ) × c.φ.model.E 0) (c.F 0) _).continuous.comp
      (D.continuous_timeDeriv q₀ hc hF h2 (timeAt_lt_one h₀ h₁))
  L s := hatOp (D.L (timeAt t₀ t₁ s 0))
  L_cont := continuous_hatOp.comp
    (D.L_cont.comp_continuous (contDiff_timeAt t₀ t₁).continuous fun s => (timeAt t₀ t₁ s 0).2)
  A s := (D.exists_hat_eq q₀ hc hF (timeAt_lt_one h₀ h₁ s)).choose
  L_eq s w := (D.exists_hat_eq q₀ hc hF (timeAt_lt_one h₀ h₁ s)).choose_spec w

end Operators

/-! ## 3. The complex orientations along the line -/

/-- `L` is Fredholm if `(σ, v) ↦ L v` is. -/
theorem isFredholm_of_hatOp {L : c.φ.model.E 0 →L[ℝ] c.F 0} (h : (hatOp L).IsFredholm) : L.IsFredholm := by
  have hk := h.finite_ker
  have hr : (hatOp L).range = L.range := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨w.2, (hatOp_apply L w).symm⟩
    · rintro ⟨v, rfl⟩; exact ⟨((0, v) : (Fin 1 → ℝ) × c.φ.model.E 0), hatOp_apply L _⟩
  refine isFredholm_of_banach _ ?_ ?_ ?_
  · let j : L.ker →ₗ[ℝ] (hatOp L).ker :=
      LinearMap.codRestrict _ ((LinearMap.inr ℝ (Fin 1 → ℝ) (c.φ.model.E 0)).comp L.ker.subtype) fun v =>
        (hatOp_apply L _).trans v.2
    exact FiniteDimensional.of_injective j fun v w hvw => Subtype.ext (congrArg (fun u => (u.1).2) hvw)
  · rw [← hr]; exact h.isClosed_range
  · rw [← hr]; exact h.finite_coker

/-- **`e ∧ r`**, an orientation of `det((σ, v) ↦ L v)`, for an orientation `r` of `det L`. -/
def wedgeRay {L : c.φ.model.E 0 →L[ℝ] c.F 0} (h : (hatOp L).IsFredholm) (r : Module.Ray ℝ (fredholmDet L)) :
    Module.Ray ℝ (fredholmDet (hatOp L)) :=
  Module.Ray.map (extConjDetFirst (swapE c) (ContinuousLinearEquiv.refl ℝ (c.F 0)) (isFredholm_of_hatOp h) h) r

section Continuity

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × ((Fin 1 → unitInterval) × X))]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin 1 → unitInterval) × X → X))
    (Prod.snd : (Fin n → ℝ) × ((Fin 1 → unitInterval) × X) → (Fin 1 → unitInterval) × X))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × ((Fin 1 → unitInterval) × X)))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj (pullbackProj P (Prod.snd : (Fin 1 → unitInterval) × X → X))
      (Prod.snd : (Fin n → ℝ) × ((Fin 1 → unitInterval) × X) → (Fin 1 → unitInterval) × X))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × ((Fin 1 → unitInterval) × X)) → (Fin n → ℝ) × ((Fin 1 → unitInterval) × X)))]
  [ParacompactSpace ((Fin 1 → unitInterval) × X)]
  [ParacompactSpace (pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X))]
  (q₀ : pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X)) (hc : B.IsChart c)
  (hX : ((cubePolyfold 1).prod PX).IsTame) (hbump : ((cubePolyfold 1).prod PX).AdmitsBumpFunctions)
  (hFt : (ivBundle B).IsScFredholmSectionTame F) (hsec : (ivBundle B).HasScPlusSectionsThrough)
  {t₀ t₁ : unitInterval} (h₀ : (t₀ : ℝ) < 1) (h₁ : (t₁ : ℝ) < 1)

/-- The orientation `o` of `F` at `(τ_s, x)` is `e ∧` the complex orientation of `L_{τ_s}`. -/
def IsLineComplex (o : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx (B := ivBundle B) F hFt.toIsScFredholmSection z hz)
    (s : ℝ) : Prop :=
  (D.operatorLine q₀ hc hFt.isScSmooth h₀ h₁).read (isChart_ivChart timeChart hc q₀) hFt.toIsScFredholmSection hsec o s =
    wedgeRay ((D.operatorLine q₀ hc hFt.isScSmooth h₀ h₁).isFredholm (isChart_ivChart timeChart hc q₀)
        hFt.toIsScFredholmSection hsec s)
      (p1ohDet (D.J_sq _ (timeAt t₀ t₁ s 0).2) (D.I_sq _ (timeAt t₀ t₁ s 0).2)
        (isFredholm_of_hatOp ((D.operatorLine q₀ hc hFt.isScSmooth h₀ h₁).isFredholm (isChart_ivChart timeChart hc q₀)
          hFt.toIsScFredholmSection hsec s)) (D.L_J (timeAt t₀ t₁ s 0).2))

/-- The property is locally constant along the line. -/
theorem eventually_isLineComplex_iff {U : Set ((Fin 1 → unitInterval) × X)}
    {o : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx (B := ivBundle B) F hFt.toIsScFredholmSection z hz}
    (ho : IsContOrOn (orLocalTransport hX hbump hFt hsec) U o) (hU : ∀ s, (timeAt t₀ t₁ s, x) ∈ U) (s₀ : ℝ) :
    ∀ᶠ s in 𝓝 s₀, (D.IsLineComplex q₀ hc hFt hsec h₀ h₁ o s₀ ↔ D.IsLineComplex q₀ hc hFt hsec h₀ h₁ o s) := by
  set M := D.operatorLine q₀ hc hFt.isScSmooth h₀ h₁ with hM
  have hc' := isChart_ivChart (P := P) timeChart hc q₀
  have hMF := M.isFredholm hc' hFt.toIsScFredholmSection hsec
  obtain ⟨ε, hε, hC', key⟩ := M.eventually_read_iff hc' hsec hX hbump hFt s₀
  let τ : ℝ → ℝ := fun s => timeAt t₀ t₁ s 0
  have hτ : Continuous τ := (contDiff_timeAt t₀ t₁).continuous
  have hτm : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s => (timeAt t₀ t₁ s 0).2
  have hLc : Continuous fun s => D.L (τ s) := D.L_cont.comp_continuous hτ hτm
  -- a ball of operators around `L_{τ_{s₀}}`
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((continuous_hatOp (c := c)).continuousAt.preimage_mem_nhds (ball_mem_nhds (hatOp (D.L (τ s₀))) hε))
  let C : Set (c.φ.model.E 0 →L[ℝ] c.F 0) := ball (D.L (τ s₀)) δ
  let C' : Set (((Fin 1 → ℝ) × c.φ.model.E 0) →L[ℝ] c.F 0) := ball (hatOp (D.L (τ s₀))) ε
  have hC'' : ∀ L ∈ C', L.IsFredholm := hC'
  have hmem : ∀ L ∈ C, hatOp L ∈ C' := fun L hL => hball L hL
  have hC : ∀ L ∈ C, L.IsFredholm := fun L hL => isFredholm_of_hatOp (hC' _ (hmem L hL))
  have hL₀ : D.L (τ s₀) ∈ C := mem_ball_self hδ
  have hCc : Convex ℝ C := convex_ball _ _
  have hCc' : Convex ℝ C' := convex_ball _ _
  have : ContractibleSpace C := hCc.contractibleSpace ⟨_, hL₀⟩
  have : LocallyPathConnectedSpace C := hCc.locallyPathConnectedSpace
  have : ContractibleSpace C' := hCc'.contractibleSpace ⟨_, mem_ball_self hε⟩
  have : LocallyPathConnectedSpace C' := hCc'.locallyPathConnectedSpace
  obtain ⟨θ', hθ'⟩ := exists_lineOrientation_apply_eq (L := DetOn C hC) ⟨D.L (τ s₀), hL₀⟩
    (p1ohDet (D.J_sq _ (hτm s₀)) (D.I_sq _ (hτm s₀)) (hC _ hL₀) (D.L_J (hτm s₀)))
  obtain ⟨θ, hθ, -⟩ := existsUnique_extConjOrFirst (swapE c) (ContinuousLinearEquiv.refl ℝ (c.F 0)) hC hC'' hmem ⟨_, hL₀⟩ θ'
  have hq : Continuous fun s => (D.L (τ s), D.J (τ s), D.I (τ s)) :=
    hLc.prodMk ((D.J_cont.comp_continuous hτ hτm).prodMk (D.I_cont.comp_continuous hτ hτm))
  have e1 := hq.continuousAt.eventually (eventually_complexValue_iff θ' hL₀ (ball_mem_nhds _ hδ) (D.J_sq _ (hτm s₀))
    (D.I_sq _ (hτm s₀)) (D.L_J (hτm s₀)))
  have e2 : ∀ᶠ s in 𝓝 s₀, D.L (τ s) ∈ C := hLc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ)
  filter_upwards [key θ ho hU, e1, e2] with s hs1 hs2 hs3
  obtain ⟨k₀, k, hk⟩ := hs1
  have hv := (hs2 hs3 (D.J_sq _ (hτm s)) (D.I_sq _ (hτm s)) (D.L_J (hτm s))).1 hθ'
  have w0 := (hθ _ hL₀).trans (congrArg (Module.Ray.map (extConjDetFirst (swapE c) (ContinuousLinearEquiv.refl ℝ (c.F 0))
    (hC _ hL₀) (hC'' _ (hmem _ hL₀)))) hθ')
  have w1 := (hθ _ hs3).trans (congrArg (Module.Ray.map (extConjDetFirst (swapE c) (ContinuousLinearEquiv.refl ℝ (c.F 0))
    (hC _ hs3) (hC'' _ (hmem _ hs3)))) hv)
  exact (Eq.congr_right w0).symm.trans (hk.trans (Eq.congr_right w1))

/-- **`e ∧` the complex orientation is continuous along the line**: a continuous orientation of `F` near the line which is
`e ∧` the complex one at one end is so at the other. -/
theorem isLineComplex_iff {U : Set ((Fin 1 → unitInterval) × X)}
    {o : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx (B := ivBundle B) F hFt.toIsScFredholmSection z hz}
    (ho : IsContOrOn (orLocalTransport hX hbump hFt hsec) U o) (hU : ∀ s, (timeAt t₀ t₁ s, x) ∈ U) (s s' : ℝ) :
    D.IsLineComplex q₀ hc hFt hsec h₀ h₁ o s ↔ D.IsLineComplex q₀ hc hFt hsec h₀ h₁ o s' := by
  have h : IsLocallyConstant fun s => D.IsLineComplex q₀ hc hFt hsec h₀ h₁ o s :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ =>
      (D.eventually_isLineComplex_iff q₀ hc hX hbump hFt hsec h₀ h₁ ho hU s₀).mono fun s hs => propext hs.symm
  exact iff_of_eq (h.apply_eq_of_preconnectedSpace s s')

end Continuity

/-! ## 4. The orientations `e ∧ o` of a section which does not depend on `t` -/

section Ends

variable [ParacompactSpace (pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X))]

private lemma rayOfNeZero_congr {M : Type*} [AddCommGroup M] [Module ℝ M] {v w : M} {hv : v ≠ 0} {hw : w ≠ 0} (h : v = w) :
    rayOfNeZero ℝ v hv = rayOfNeZero ℝ w hw := by subst h; rfl

/-- `h ↦ e ∧ h` commutes with the conjugations. -/
private lemma map_wedge_conj {T K E F T' K' E' F' : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup T'] [NormedSpace ℝ T'] [CompleteSpace T']
    [NormedAddCommGroup K'] [NormedSpace ℝ K'] [CompleteSpace K'] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] (A₁ : T' ≃L[ℝ] T × (Fin 1 → ℝ)) (Γ₁ : K' ≃L[ℝ] K)
    (A₂ : E' ≃L[ℝ] E × (Fin 1 → ℝ)) (Γ₂ : F' ≃L[ℝ] F)
    (A : T ≃L[ℝ] E) (Γ : K ≃L[ℝ] F) (A' : T' ≃L[ℝ] E') (Γ' : K' ≃L[ℝ] F')
    (hA : ∀ v, A₂ (A' v) = (A.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin 1 → ℝ))) (A₁ v))
    (hΓ : ∀ k, Γ₂ (Γ' k) = Γ (Γ₁ k)) {S : T →L[ℝ] K} {L : E →L[ℝ] F} (h : ∀ v, L (A v) = Γ (S v))
    (h' : ∀ v, extConjOp A₂ Γ₂ L (A' v) = Γ' (extConjOp A₁ Γ₁ S v)) (hS : S.IsFredholm) (hL : L.IsFredholm)
    (hS' : (extConjOp A₁ Γ₁ S).IsFredholm) (hL' : (extConjOp A₂ Γ₂ L).IsFredholm) (r : Module.Ray ℝ (fredholmDet S)) :
    Module.Ray.map (conjDet A' Γ' h') (Module.Ray.map (extConjDetFirst A₁ Γ₁ hS hS') r) =
      Module.Ray.map (extConjDetFirst A₂ Γ₂ hL hL') (Module.Ray.map (conjDet A Γ h) r) := by
  induction r using Module.Ray.ind with
  | h w hw =>
    have k := conjDet_extConjDetFirst_of_conj A₁ Γ₁ A₂ Γ₂ A Γ A' Γ' hA hΓ h h' hS hL hS' hL' w
    refine (Module.Ray.map_apply _ _ _).trans (Eq.trans ?_ (Module.Ray.map_apply _ _ _).symm)
    exact rayOfNeZero_congr k

set_option maxHeartbeats 1600000 in -- the product chart point is unfolded
/-- `e ∧ o` at a product chart point, read at `(σ, v) ↦ L v`. -/
theorem fullRead_ivOrFirst₀ {f : X → Y} {x : X} (p : ChartPoint B x) (hfull : P1olFull p.c) {t : Fin 1 → unitInterval}
    (ht : t ∈ (chart timeChart).source) (q₀ : pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X))
    (hf : B.IsScFredholmSection f) (hfc : (ivBundle B).IsScFredholmSection (cubeLift (n := 1) f hf.isScSmooth.1))
    (hxs : x ∈ PX.smoothSet) (hne : (p.linSet f).Nonempty) (o : p.Or f hf) {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet f)
    {L : p.c.φ.model.E 0 →L[ℝ] p.c.F 0} (hTL : ∀ v, (T v).1 = L v.1)
    {T' : ↥(p.ivPt timeChart ht q₀).T →L[ℝ] ↥(p.ivPt timeChart ht q₀).K}
    (hT' : T' ∈ (p.ivPt timeChart ht q₀).linSet (cubeLift (n := 1) f hf.isScSmooth.1))
    (hTL' : ∀ w, (T' w).1 = hatOp L w.1) (h : (hatOp L).IsFredholm) :
    fullRead (p.ivPt timeChart ht q₀) (full_ivChart hfull timeChart q₀) (p.ivOrFirst₀ timeChart ht q₀ hf hfc hxs hne o) hT'
        (M := hatOp L) hTL' = wedgeRay h (fullRead p hfull o hT hTL) := by
  have hTT : T' = p.ivLin timeChart ht q₀ T := by
    refine ContinuousLinearMap.ext fun w => Subtype.ext ((hTL' w).trans ?_)
    exact (hatOp_apply L _).trans ((hTL (p.ivT timeChart ht q₀ w).1).symm.trans (p.coe_ivLin_apply timeChart ht q₀ T w).symm)
  subst hTT
  have hTF : T.IsFredholm := p.isFredholm_of_mem_linSet hf T hT
  have hTF' := (p.ivPt timeChart ht q₀).isFredholm_of_mem_linSet hfc _ hT'
  have h1 := p.ivOrFirst₀_apply timeChart ht q₀ hf hfc hxs hne o T hT
  refine (congrArg (Module.Ray.map (conjDet (fullT (p.ivPt timeChart ht q₀) (full_ivChart hfull timeChart q₀))
    (fullK (p.ivPt timeChart ht q₀) (full_ivChart hfull timeChart q₀)) fun v => (hTL' v).symm)) h1).trans ?_
  exact map_wedge_conj (p.ivT timeChart ht q₀) (p.ivK timeChart ht q₀) (swapE p.c)
    (ContinuousLinearEquiv.refl ℝ (p.c.F 0)) (fullT p hfull) (fullK p hfull)
    (fullT (p.ivPt timeChart ht q₀) (full_ivChart hfull timeChart q₀))
    (fullK (p.ivPt timeChart ht q₀) (full_ivChart hfull timeChart q₀))
    (fun v => Prod.ext rfl (by
      change (v.1 : (Fin 1 → ℝ) × p.c.φ.model.E 0).1 = (p.ivT timeChart ht q₀ v).2
      rw [p.ivT_snd, ivSign_timeChart, one_smul])) (fun _ => rfl)
    (fun v => (hTL v).symm) (fun v => (hTL' v).symm) hTF (isFredholm_of_hatOp h) hTF' h (o ⟨T, hT⟩)

set_option maxHeartbeats 1600000 in -- the chart points of the product are unfolded
/-- **`e ∧ o`, read at `(σ, v) ↦ L v`, is `e ∧` the value of `o` at `L`.** -/
theorem fullRead_ivOrLift {f : X → Y} (hfull : P1olFull c) (hc : B.IsChart c) {x : X} (hx : x ∈ c.φ.source) (z : c.φ.model.E 1)
    (hz : c.φ.model.E.toBase 1 z = c.φ x) {t : Fin 1 → unitInterval} (ht : t ∈ (chart timeChart).source)
    (q₀ : pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X))
    (hxc : ((t, x) : (Fin 1 → unitInterval) × X) ∈ (ivChart timeChart c q₀).φ.source)
    (z' : (ivChart timeChart c q₀).φ.model.E 1)
    (hz' : (ivChart timeChart c q₀).φ.model.E.toBase 1 z' = (ivChart timeChart c q₀).φ (t, x))
    (hzz : z' = ((chart timeChart t : Fin 1 → ℝ), z)) (hf : B.IsScFredholmSection f)
    (hfc : (ivBundle B).IsScFredholmSection (cubeLift (n := 1) f hf.isScSmooth.1)) (hxs : x ∈ PX.smoothSet)
    (hne : ((chartPt c hc hx z hz).linSet f).Nonempty) (o : (chartPt c hc hx z hz).Or f hf)
    {T : ↥(chartPt c hc hx z hz).T →L[ℝ] ↥(chartPt c hc hx z hz).K} (hT : T ∈ (chartPt c hc hx z hz).linSet f)
    {L : c.φ.model.E 0 →L[ℝ] c.F 0} (hTL : ∀ v, (T v).1 = L v.1)
    {T' : ↥(chartPt (B := ivBundle B) (ivChart timeChart c q₀) (isChart_ivChart timeChart hc q₀) hxc z' hz').T →L[ℝ]
      ↥(chartPt (B := ivBundle B) (ivChart timeChart c q₀) (isChart_ivChart timeChart hc q₀) hxc z' hz').K}
    (hT' : T' ∈ (chartPt (B := ivBundle B) (ivChart timeChart c q₀) (isChart_ivChart timeChart hc q₀) hxc z' hz').linSet
      (cubeLift (n := 1) f hf.isScSmooth.1))
    (hTL' : ∀ w, (T' w).1 = hatOp L w.1) (h : (hatOp L).IsFredholm) :
    fullRead (chartPt (B := ivBundle B) (ivChart timeChart c q₀) (isChart_ivChart timeChart hc q₀) hxc z' hz')
        (full_ivChart hfull timeChart q₀) (ivOrLift timeChart hc hx z hz ht q₀ hxc z' hz' hzz hf hfc hxs hne o) hT'
        (M := hatOp L) hTL' =
      wedgeRay h (fullRead (chartPt c hc hx z hz) hfull o hT hTL) := by
  subst hzz
  exact fullRead_ivOrFirst₀ (chartPt c hc hx z hz) hfull ht q₀ hf hfc hxs hne o hT hTL hT' hTL' h

/-- **The orientation `o` of `f` at `x` is the complex one** for `J_t`, `I_t`. -/
def IsComplexAt {f : X → Y} (hc : B.IsChart c) (hf : B.IsScFredholmSection f)
    (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Prop :=
  ∃ h, toChartOr hf D.smooth c hc D.source (o x D.smooth) =
    p1ohOr (chartPtOf c hc D.source D.smooth) hf (p1okRT_sq _ (p1ol_full_pT _ D.full) (D.J_sq t ht))
      (p1okRK_sq _ (p1ol_full_pK _ D.full) (D.I_sq t ht)) h

/-- `L_t` belongs to `Lin(f, x)` when `F_t = f`. -/
theorem L_mem_linSet {f : X → Y} (hc : B.IsChart c) (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
    {q : Fin 1 → unitInterval} (hq : prodSlice F q = f) :
    p1okRD (chartPtOf c hc D.source D.smooth) (p1ol_full_pK _ D.full) (D.L (q 0)) ∈
      (chartPtOf c hc D.source D.smooth).linSet f := by
  obtain ⟨A, hA, hAL⟩ := D.exists_L_eq (q 0).2
  refine p1ok_mem_linSet (chartPtOf c hc D.source D.smooth) hf D.smooth hsec (D := A) hA fun v => ?_
  refine (hAL v.1).trans (congrArg (fun T : c.φ.model.E 0 →L[ℝ] c.F 0 => T v.1 + c.F.toBase 1 (A v.1)) ?_)
  rw [← hq]
  exact (D.deriv q _ (chartPtOf c hc D.source D.smooth).toBase_z).symm

/-- The complex linear member of `Lin(f, x)`. -/
theorem exists_complexLinear {f : X → Y} (hc : B.IsChart c) (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
    {q : Fin 1 → unitInterval} (hq : prodSlice F q = f) :
    ∃ T ∈ (chartPtOf c hc D.source D.smooth).linSet f, ∀ v,
      T (p1okRT _ (p1ol_full_pT _ D.full) (D.J (q 0)) v) = p1okRK _ (p1ol_full_pK _ D.full) (D.I (q 0)) (T v) :=
  ⟨_, D.L_mem_linSet hc hf hsec hq, fun v => Subtype.ext (D.L_J (q 0).2 v.1)⟩

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × ((Fin 1 → unitInterval) × X))]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin 1 → unitInterval) × X → X))
    (Prod.snd : (Fin n → ℝ) × ((Fin 1 → unitInterval) × X) → (Fin 1 → unitInterval) × X))]
  [ParacompactSpace ((Fin 1 → unitInterval) × X)]

set_option maxHeartbeats 1600000 in -- the chart points of the product are unfolded
/-- **At an end of the cylinder, where `F = f̃`, the orientation `e ∧ o` of `F` is `e ∧` the complex one if and only if `o` is the
complex one.** -/
theorem isLineComplex_iff_isComplexAt (q₀ : pullbackSpace P (Prod.snd : (Fin 1 → unitInterval) × X → X)) (hc : B.IsChart c)
    (hFt : (ivBundle B).IsScFredholmSectionTame F) (hsec' : (ivBundle B).HasScPlusSectionsThrough)
    {t₀ t₁ : unitInterval} (h₀ : (t₀ : ℝ) < 1) (h₁ : (t₁ : ℝ) < 1) {f : X → Y} (hf : B.IsScFredholmSection f)
    (hfc : (ivBundle B).IsScFredholmSection (cubeLift (n := 1) f hf.isScSmooth.1)) (hsec : B.HasScPlusSectionsThrough)
    {V : Set ((Fin 1 → unitInterval) × X)} (hV : IsOpen V) (hfg : EqOn (cubeLift (n := 1) f hf.isScSmooth.1) F V)
    (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy)
    {o' : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx (B := ivBundle B) F hFt.toIsScFredholmSection z hz} (s : ℝ)
    (hsV : ∀ y, (timeAt t₀ t₁ s, y) ∈ V)
    (ho : ∀ hz, o' (timeAt t₀ t₁ s, x) hz = germOr (B := ivBundle B) hfc hFt.toIsScFredholmSection hsec' hV hfg
      (ivFirstFun hf hfc hsec o) _ hz) :
    D.IsLineComplex q₀ hc hFt hsec' h₀ h₁ o' s ↔ D.IsComplexAt hc hf o (timeAt t₀ t₁ s 0).2 := by
  set q := timeAt t₀ t₁ s with hq
  have hq1 : (q 0 : ℝ) < 1 := timeAt_lt_one h₀ h₁ s
  have hslice : prodSlice F q = f := funext fun y => congrArg (fun w => w.1.2) (hfg (hsV y)).symm
  let M := D.operatorLine q₀ hc hFt.isScSmooth h₀ h₁
  have hc' := isChart_ivChart (P := P) timeChart hc q₀
  have hLm := D.L_mem_linSet hc hf hsec hslice
  have hne : ((chartPtOf c hc D.source D.smooth).linSet f).Nonempty := ⟨_, hLm⟩
  have hz : (q, x) ∈ ((cubePolyfold 1).prod PX).smoothSet := prod_cube_mem_smoothSet_iff.2 D.smooth
  have hF := M.isFredholm hc' hFt.toIsScFredholmSection hsec' s
  obtain ⟨hm, e1⟩ := M.read_germOr hc' hfc hFt.toIsScFredholmSection hsec' hV hfg (ivFirstFun hf hfc hsec o) s (hsV x) (ho _)
  have e2 := (toChartOr_ivFirstFun hf hfc hsec o (q, x) hz timeChart (mem_timeChart_source hq1) hc D.source q₀ hc'
    (M.source s) hne).trans (DFunLike.congr_fun (ChartPoint.orTransfer_self _ hfc hz) _)
  have e3 : M.read hc' hFt.toIsScFredholmSection hsec' o' s = wedgeRay hF (fullRead (chartPtOf c hc D.source D.smooth) D.full
      (toChartOr hf D.smooth c hc D.source (o x D.smooth)) hLm (M := D.L (q 0)) fun _ => rfl) := by
    refine e1.trans ((congrArg (fun ô => fullRead (M.pt hc' s) M.full ô hm (M := M.L s) fun _ => rfl) e2).trans ?_)
    exact fullRead_ivOrLift D.full hc D.source _ _ _ q₀ _ _ _
      (ivChart_lift_eq timeChart _ (exists_lift_of_smooth c D.source D.smooth).choose_spec _ q₀ _
        (exists_lift_of_smooth (ivChart timeChart c q₀) (M.source s) hz).choose_spec) hf hfc D.smooth hne _ hLm (fun _ => rfl) hm (fun _ => rfl) hF
  have e4 : D.IsLineComplex q₀ hc hFt hsec' h₀ h₁ o' s ↔
      fullRead (chartPtOf c hc D.source D.smooth) D.full (toChartOr hf D.smooth c hc D.source (o x D.smooth)) hLm
        (M := D.L (q 0)) (fun _ => rfl) = p1ohDet (D.J_sq _ (q 0).2) (D.I_sq _ (q 0).2) (isFredholm_of_hatOp hF) (D.L_J (q 0).2) :=
    (Eq.congr_left e3).trans (Module.Ray.map (extConjDetFirst (swapE c) (ContinuousLinearEquiv.refl ℝ (c.F 0))
      (isFredholm_of_hatOp hF) hF)).injective.eq_iff
  have e5 := fun h => eq_p1ohOr_iff_fullRead (chartPtOf c hc D.source D.smooth) D.full (hf := hf)
    (toChartOr hf D.smooth c hc D.source (o x D.smooth)) (p1okRT_sq _ (p1ol_full_pT _ D.full) (D.J_sq _ (q 0).2))
    (p1okRK_sq _ (p1ol_full_pK _ D.full) (D.I_sq _ (q 0).2)) h hLm (fun v => Subtype.ext (D.L_J (q 0).2 v.1))
    (M := D.L (q 0)) (fun _ => rfl) (D.J_sq _ (q 0).2) (D.I_sq _ (q 0).2) (fun _ => rfl) (fun _ => rfl)
    (isFredholm_of_hatOp hF) (D.L_J (q 0).2)
  exact e4.trans ⟨fun h => ⟨D.exists_complexLinear hc hf hsec hslice, (e5 _).2 h⟩, fun ⟨h, h'⟩ => (e5 h).1 h'⟩

end Ends

end ComplexLine

end GWMemoir.General
