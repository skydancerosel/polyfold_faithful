import GWMemoir.P1OrNGen
import GWMemoir.P1OrSmCov

/-!
# The two-stage contraction of a nodal chart, and orientations of a section over it

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 6.6.12, Definition 6.6.16,
Theorem 6.6.17 and the remarks after it (p. 275), Theorem 12.5.3 (p. 594); for the orientation of
the Cauchy–Riemann section on the nodal charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (Theorem 1.12 of the
memoir; option (B), B1 and B3).

The nodal charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` are M-polyfolds `saUPolyR` of retracts
`O ⊆ V ⊕ W` (`V` the finite-dimensional space of gluing parameters, `W` the sections), with the
centre `0`.  These retracts are stable under `(a, x) ↦ (a, u x)` (the projection `π_a` is linear)
and under `(a, 0) ↦ (s a, 0)`, `s, u ∈ [0, 1]` (`P1onScaleStable`).  Then
`(a, x) → (a, u x) → (s a, 0)` is a contraction of `O_∞` to `0`.

## Generic part

* `P1onScaleStable O`; `p1onSig t = min 1 (2t)`, `p1onUps t = max 0 (2t − 1)`;
  `p1onScale s u (a, x) = (s a, u x)` on every level.
* **`p1onHtpy`**: `(t, (a, x)) ↦ (σ(t) a, υ(t) x)` as a continuous map `[0, 1] × O_∞ → O_∞`
  (continuity read in the single chart, level by level, `continuousAt_of_levelLift`);
  **`p1onContr`**: it is a contraction of `O_∞` to the centre (`P1onContr`).

## Orientations of a section in the sense of Definition 6.6.16 (generic)

For a strong bundle over a tame M-polyfold with sc-smooth bump functions and an sc-Fredholm
section with tame germs:

* `P1onIsSectionOr`: Definition 6.6.16; `p1onL`: the transport `Γ_f` (Theorem 6.6.13);
  `p1on_isSectionOr_iff`: an orientation of the section is a continuous orientation over `X`.
* **`p1on_exists_sectionOr`**: over a contractible `X` every `a ∈ Or_{x₀}^f` is the value at
  `x₀` of an orientation of the section; **`p1on_sectionOr_eq_of_eq`**: two orientations of the
  section which agree at one smooth point agree at every smooth point.
* **`p1on_exists_sectionOr_eq_pullOrx`**: for a local strong bundle isomorphism
  `L : Y|U ≅ Y'|U'` with `f = Ψ ∘ f' ∘ ϕ` on `U`, `U_∞` preconnected, and an orientation `o'`
  of the section `f'`, there is an orientation `o` of `f` equal on `U_∞` to the orientation
  carried from `o'` by `L` (`StrongBundle.LocalIso.pullOrx`, continuous by
  `isContOrOn_pullOrx`, the last sentence of Theorem 12.5.3).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology

noncomputable section

namespace GWMemoir

open Polyfold

/-! ## 1. The scalings of `V ⊕ W` -/

section Scale

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach}

/-- `(a, x) ↦ (s a, u x)` on the level `m` of `V ⊕ W`. -/
def p1onScale (m : ℕ) (s u : ℝ) (y : (parDom V W) m) : (parDom V W) m :=
  ((s • y.1, u • y.2) : (ScBanach.const V) m × W m)

lemma p1onScale_toBase (m : ℕ) (s u : ℝ) (y : (parDom V W) m) :
    (parDom V W).toBase m (p1onScale m s u y) =
      p1onScale 0 s u ((parDom V W).toBase m y) := by
  have h1 := ScBanach.prod_toBase (ScBanach.const V) W m (p1onScale m s u y)
  have h2 := ScBanach.prod_toBase (ScBanach.const V) W m y
  refine h1.trans ((Prod.ext ?_ ?_).trans (congrArg (p1onScale 0 s u) h2.symm))
  · change (ScBanach.const V).toBase m (s • y.1) = s • (ScBanach.const V).toBase m y.1
    exact map_smul _ _ _
  · change W.toBase m (u • y.2) = u • W.toBase m y.2
    exact map_smul _ _ _

lemma p1onScale_one (m : ℕ) (y : (parDom V W) m) : p1onScale m 1 1 y = y := by
  simp [p1onScale]

lemma p1onScale_zero (m : ℕ) (y : (parDom V W) m) : p1onScale m 0 0 y = 0 := by
  simp only [p1onScale, zero_smul]
  rfl

lemma p1onScale_zero_right (m : ℕ) (s u : ℝ) : p1onScale m s u (0 : (parDom V W) m) = 0 := by
  simp only [p1onScale]
  erw [Prod.fst_zero, Prod.snd_zero, smul_zero, smul_zero]
  rfl

lemma continuous_p1onScale (m : ℕ) :
    Continuous fun q : ℝ × ℝ × (parDom V W) m => p1onScale m q.1 q.2.1 q.2.2 :=
  (continuous_fst.smul (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
    ((continuous_fst.comp continuous_snd).smul (continuous_snd.comp (continuous_snd.comp
      continuous_snd)))

/-- **`O` is stable under the scalings of the two-stage contraction**: `(a, x) ↦ (s a, u x)` maps
`O` into `O` for `s, u ∈ [0, 1]` with `u = 0` or `s = 1`. -/
def P1onScaleStable (O : Set ((parDom V W) 0)) : Prop :=
  ∀ q ∈ O, ∀ s u : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ u → u ≤ 1 → (u = 0 ∨ s = 1) → p1onScale 0 s u q ∈ O

/-- `σ(t) = min 1 (2t)`. -/
def p1onSig (t : unitInterval) : ℝ := min 1 (2 * (t : ℝ))

/-- `υ(t) = max 0 (2t − 1)`. -/
def p1onUps (t : unitInterval) : ℝ := max 0 (2 * (t : ℝ) - 1)

lemma p1onSig_nonneg (t : unitInterval) : 0 ≤ p1onSig t :=
  le_min zero_le_one (by have := t.2.1; linarith)

lemma p1onSig_le (t : unitInterval) : p1onSig t ≤ 1 := min_le_left _ _

lemma p1onUps_nonneg (t : unitInterval) : 0 ≤ p1onUps t := le_max_left _ _

lemma p1onUps_le (t : unitInterval) : p1onUps t ≤ 1 :=
  max_le zero_le_one (by have := t.2.2; linarith)

lemma p1onUps_or (t : unitInterval) : p1onUps t = 0 ∨ p1onSig t = 1 := by
  by_cases h : 2 * (t : ℝ) - 1 ≤ 0
  · exact Or.inl (max_eq_left h)
  · exact Or.inr (min_eq_left (by linarith))

@[simp] lemma p1onSig_one : p1onSig 1 = 1 := by simp [p1onSig]

@[simp] lemma p1onUps_one : p1onUps 1 = 1 := by norm_num [p1onUps]

@[simp] lemma p1onSig_zero : p1onSig 0 = 0 := by simp [p1onSig]

@[simp] lemma p1onUps_zero : p1onUps 0 = 0 := by simp [p1onUps]

lemma continuous_p1onSig : Continuous p1onSig :=
  continuous_const.min (continuous_const.mul continuous_subtype_val)

lemma continuous_p1onUps : Continuous p1onUps :=
  continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)

end Scale

/-! ## 2. The contraction of `O_∞` -/

section Contr

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {C O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) C O) (o₀ : O)

local notation "PO" => saUPolyR hO o₀

/-- The single chart of `saUPolyR` is a chart. -/
lemma p1on_isChart : (PO).IsChart (saURetractChart hO o₀) := by
  intro ψ hψ
  rw [mem_singleton_iff.1 hψ]
  exact MChart.compatible_self _

lemma p1on_mem_levelSet_iff {m : ℕ} (x : ULift.{1} O) :
    x ∈ (PO).levelSet m ↔ (x.down : (parDom V W) 0) ∈ range ((parDom V W).toBase m) :=
  (PO).mem_levelSet_iff (p1on_isChart hO o₀) (mem_univ x)

variable {hO o₀}

/-- The scaled point `(s a, u x)` of `O`. -/
def p1onPt (hS : P1onScaleStable O) (t : unitInterval) (x : ULift.{1} O) : ULift.{1} O :=
  ULift.up ⟨p1onScale 0 (p1onSig t) (p1onUps t) x.down, hS _ x.down.2 _ _ (p1onSig_nonneg t)
    (p1onSig_le t) (p1onUps_nonneg t) (p1onUps_le t) (p1onUps_or t)⟩

lemma p1onPt_mem_levelSet (hS : P1onScaleStable O) (t : unitInterval) {m : ℕ}
    {x : ULift.{1} O} (hx : x ∈ (PO).levelSet m) : p1onPt hS t x ∈ (PO).levelSet m := by
  obtain ⟨y, hy⟩ := (p1on_mem_levelSet_iff hO o₀ x).1 hx
  refine (p1on_mem_levelSet_iff hO o₀ _).2 ⟨p1onScale m (p1onSig t) (p1onUps t) y, ?_⟩
  rw [p1onScale_toBase, hy]
  rfl

lemma p1onPt_mem_smoothSet (hS : P1onScaleStable O) (t : unitInterval) {x : ULift.{1} O}
    (hx : x ∈ (PO).smoothSet) : p1onPt hS t x ∈ (PO).smoothSet :=
  mem_iInter.2 fun m => p1onPt_mem_levelSet hS t (mem_iInter.1 hx m)

lemma p1on_levelLift_pt (hS : P1onScaleStable O) (t : unitInterval) {m : ℕ} {x : ULift.{1} O}
    (hx : x ∈ (PO).levelSet m) :
    MPolyfold.levelLift (saURetractChart hO o₀) m (p1onPt hS t x) =
      p1onScale m (p1onSig t) (p1onUps t)
        (MPolyfold.levelLift (saURetractChart hO o₀) m x) := by
  have hφ := p1on_isChart hO o₀
  apply (saURetractChart hO o₀).model.E.toBase_injective m
  rw [(PO).toBase_levelLift hφ (mem_univ _) (p1onPt_mem_levelSet hS t hx)]
  erw [p1onScale_toBase m (p1onSig t) (p1onUps t)
    (MPolyfold.levelLift (saURetractChart hO o₀) m x : (parDom V W) m)]
  erw [(PO).toBase_levelLift hφ (mem_univ _) hx]
  rfl

/-- **The two-stage contraction of `O_∞`**: `(t, (a, x)) ↦ (σ(t) a, υ(t) x)`, which is
`(a, (2t − 1) x)` for `t ≥ 1/2` and `(2t a, 0)` for `t ≤ 1/2`. -/
def p1onHtpy (hS : P1onScaleStable O) :
    C(unitInterval × (PO).SmoothLevel, (PO).SmoothLevel) where
  toFun q := (PO).smoothMk (p1onPt hS q.1 ((PO).smoothVal q.2))
    (p1onPt_mem_smoothSet hS q.1 ((PO).smoothVal_mem q.2))
  continuous_toFun := by
    refine continuous_induced_rng.2 (continuous_pi fun m => ?_)
    refine continuous_iff_continuousAt.2 fun q₀ => ?_
    have hφ := p1on_isChart hO o₀
    refine continuousAt_of_levelLift hφ (Filter.Eventually.of_forall fun _ => mem_univ _) ?_
    have hL : ContinuousAt (fun x : (PO).SmoothLevel =>
        MPolyfold.levelLift (saURetractChart hO o₀) m
          ((PO).levelVal m ((PO).smoothIncl x m))) q₀.2 :=
      continuousAt_levelLift_comp hφ ((PO).continuous_smoothIncl m).continuousAt (mem_univ _)
    have hL2 := hL.comp (f := Prod.snd) continuous_snd.continuousAt
    have hpair : ContinuousAt (fun q : unitInterval × (PO).SmoothLevel =>
        p1onScale m (p1onSig q.1) (p1onUps q.1)
          (MPolyfold.levelLift (saURetractChart hO o₀) m ((PO).smoothVal q.2))) q₀ :=
      (continuous_p1onScale m).continuousAt.comp
        ((continuous_p1onSig.comp continuous_fst).continuousAt.prodMk
          ((continuous_p1onUps.comp continuous_fst).continuousAt.prodMk hL2))
    refine hpair.congr (Filter.Eventually.of_forall fun q => ?_)
    exact (p1on_levelLift_pt hS q.1 (mem_iInter.1 ((PO).smoothVal_mem q.2) m)).symm

lemma p1onHtpy_val (hS : P1onScaleStable O) (q : unitInterval × (PO).SmoothLevel) :
    (PO).smoothVal (p1onHtpy hS q) = p1onPt hS q.1 ((PO).smoothVal q.2) := rfl

variable (hO o₀)

lemma p1on_up_mem_smoothSet (h00 : (o₀ : (parDom V W) 0) = 0) :
    (ULift.up o₀ : ULift.{1} O) ∈ (PO).smoothSet :=
  mem_iInter.2 fun m => (p1on_mem_levelSet_iff hO o₀ _).2 ⟨0, by rw [map_zero]; exact h00.symm⟩

/-- **The centre `0` of `O` as a smooth point.** -/
def p1onCentre (h00 : (o₀ : (parDom V W) 0) = 0) : (PO).SmoothLevel :=
  (PO).smoothMk (ULift.up o₀) (p1on_up_mem_smoothSet hO o₀ h00)

/-- **The two-stage contraction is a contraction of `O_∞` to the centre.** -/
def p1onContr (hS : P1onScaleStable O) (h00 : (o₀ : (parDom V W) 0) = 0) : P1onContr PO where
  H := p1onHtpy hS
  x₀ := p1onCentre hO o₀ h00
  one x := by
    apply Subtype.ext
    change p1onPt hS 1 ((PO).smoothVal x) = (PO).smoothVal x
    simp only [p1onPt, p1onSig_one, p1onUps_one, p1onScale_one]
  zero x := by
    apply Subtype.ext
    change p1onPt hS 0 ((PO).smoothVal x) = ULift.up o₀
    simp only [p1onPt, p1onSig_zero, p1onUps_zero, p1onScale_zero]
    exact congrArg ULift.up (Subtype.ext h00.symm)
  stat t := by
    apply Subtype.ext
    change p1onPt hS t (ULift.up o₀) = ULift.up o₀
    have e : (p1onScale 0 (p1onSig t) (p1onUps t) (o₀ : (parDom V W) 0)) = o₀ := by
      rw [h00, p1onScale_zero_right]
    exact congrArg ULift.up (Subtype.ext e)

lemma p1onContr_x₀ (hS : P1onScaleStable O) (h00 : (o₀ : (parDom V W) 0) = 0) :
    (PO).smoothVal (p1onContr hO o₀ hS h00).x₀ = ULift.up o₀ := rfl

end Contr

/-! ## 3. Orientations of a section in the sense of Definition 6.6.16 -/

section SecOr

universe u v u' v'

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- `o` is an orientation of the section `f` in the sense of Definition 6.6.16. -/
abbrev P1onIsSectionOr (hf : B.IsScFredholmSectionTame f)
    (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy) : Prop :=
  haveI := paracompactSpace_rn_prod PX
  haveI := paracompactSpace_rn_pullback B
  IsSectionOrientation f hf.toIsScFredholmSection o

/-- **The local transport `Γ_f`** of the section (Theorem 6.6.13). -/
abbrev p1onL (hX : PX.IsTame) (hb : PX.AdmitsBumpFunctions) (hf : B.IsScFredholmSectionTame f) :
    LocalTransport PX fun x hs => Orx f hf.toIsScFredholmSection x hs :=
  haveI := paracompactSpace_rn_prod PX
  haveI := paracompactSpace_rn_pullback B
  haveI := paracompactSpace_rn_rn_prod PX
  haveI := paracompactSpace_rn_rn_pullback B
  orLocalTransport hX hb hf hb.hasScPlusSectionsThrough

/-- Every `Or_x^f` has two elements. -/
theorem p1on_twoPointed (hb : PX.AdmitsBumpFunctions) (hf : B.IsScFredholmSectionTame f) :
    IsTwoPointed f hf.toIsScFredholmSection :=
  isTwoPointed_of_hasScPlusSectionsThrough hf hb.hasScPlusSectionsThrough

/-- **An orientation of the section is a continuous orientation over `X`** (the remarks after
Theorem 6.6.17). -/
theorem p1on_isSectionOr_iff (hX : PX.IsTame) (hb : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f)
    (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy) :
    P1onIsSectionOr hf o ↔ IsContOrOn (p1onL hX hb hf) univ o := by
  have := paracompactSpace_rn_prod PX
  have := paracompactSpace_rn_pullback B
  have := paracompactSpace_rn_rn_prod PX
  have := paracompactSpace_rn_rn_pullback B
  exact (isSectionOrientation_iff_continuous hX hb hf hb.hasScPlusSectionsThrough o).trans
    (continuous_orSec_iff _ (p1on_twoPointed hb hf) o)

/-- **Existence over a contractible `X`**: every `a ∈ Or_{x₀}^f` is the value at `x₀` of an
orientation of the section (Definition 6.6.16). -/
theorem p1on_exists_sectionOr (hX : PX.IsTame) (hb : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f) (K : P1onContr PX)
    (a : Orx f hf.toIsScFredholmSection (PX.smoothVal K.x₀) (PX.smoothVal_mem K.x₀)) :
    ∃ o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy,
      P1onIsSectionOr hf o ∧ o (PX.smoothVal K.x₀) (PX.smoothVal_mem K.x₀) = a := by
  obtain ⟨o, ho, h⟩ := p1on_exists_contOr (p1onL hX hb hf) K (p1on_twoPointed hb hf) a
  exact ⟨o, (p1on_isSectionOr_iff hX hb hf o).2 ho, h⟩

/-- **Uniqueness over a contractible `X`**: two orientations of the section which agree at one
smooth point agree at every smooth point. -/
theorem p1on_sectionOr_eq_of_eq (hX : PX.IsTame) (hb : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f) (K : P1onContr PX)
    {o o' : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy}
    (ho : P1onIsSectionOr hf o) (ho' : P1onIsSectionOr hf o') {x₁ : PX.SmoothLevel}
    (h₁ : o (PX.smoothVal x₁) (PX.smoothVal_mem x₁) = o' (PX.smoothVal x₁) (PX.smoothVal_mem x₁))
    (x : PX.SmoothLevel) :
    o (PX.smoothVal x) (PX.smoothVal_mem x) = o' (PX.smoothVal x) (PX.smoothVal_mem x) :=
  p1on_contOr_eq_of_eq (p1onL hX hb hf) K ((p1on_isSectionOr_iff hX hb hf o).1 ho)
    ((p1on_isSectionOr_iff hX hb hf o').1 ho') h₁ x

/-- **Existence with prescribed values on a preconnected open set**: over a contractible `X`, a
continuous orientation `o'` over an open `U` with `U_∞` preconnected is the restriction to `U_∞`
of an orientation of the section. -/
theorem p1on_exists_sectionOr_eqOn (hX : PX.IsTame) (hb : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f) (K : P1onContr PX) {U : Set X}
    {o' : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy}
    (ho' : IsContOrOn (p1onL hX hb hf) U o') (hU : IsPreconnected (PX.smoothVal ⁻¹' U)) :
    ∃ o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy,
      P1onIsSectionOr hf o ∧ ∀ x : PX.SmoothLevel, PX.smoothVal x ∈ U →
        o (PX.smoothVal x) (PX.smoothVal_mem x) = o' (PX.smoothVal x) (PX.smoothVal_mem x) := by
  obtain ⟨o, ho, h⟩ := p1on_exists_contOr_eqOn (p1onL hX hb hf) K (p1on_twoPointed hb hf) ho' hU
  exact ⟨o, (p1on_isSectionOr_iff hX hb hf o).2 ho, h⟩

variable {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X']
  {PX' : MPolyfold X'} {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y']
  {P' : Y' → X'} [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {B' : StrongBundle PX' P'} {f' : X' → Y'}

/-- **The orientation carried by a local strong bundle isomorphism is continuous** (the last
sentence of Theorem 12.5.3): for `L : Y|U ≅ Y'|U'` with `f = Ψ ∘ f' ∘ ϕ` on `U` and an
orientation `o'` of `f'`, `a ↦ L⁻¹(o'_{ϕ(a)})` is a continuous orientation over `U`. -/
theorem p1on_isContOrOn_pullOrx (hX : PX.IsTame) (hb : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f) (hX' : PX'.IsTame) (hb' : PX'.AdmitsBumpFunctions)
    (hf' : B'.IsScFredholmSectionTame f') {U : Set X} {U' : Set X'} (L : B.LocalIso B' U U')
    (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U)
    {o' : ∀ y (hy : y ∈ PX'.smoothSet), Orx f' hf'.toIsScFredholmSection y hy}
    (ho' : P1onIsSectionOr hf' o') :
    IsContOrOn (p1onL hX hb hf) U
      (L.pullOrx hf.toIsScFredholmSection hf'.toIsScFredholmSection hfL
        hb.hasScPlusSectionsThrough hb'.hasScPlusSectionsThrough o') := by
  have := paracompactSpace_rn_prod PX
  have := paracompactSpace_rn_pullback B
  have := paracompactSpace_rn_rn_prod PX
  have := paracompactSpace_rn_rn_pullback B
  have := paracompactSpace_rn_prod PX'
  have := paracompactSpace_rn_pullback B'
  have := paracompactSpace_rn_rn_prod PX'
  have := paracompactSpace_rn_rn_pullback B'
  have h := L.isContOrOn_pullOrx hX hb hf hb.hasScPlusSectionsThrough hX' hb' hf'
    hb'.hasScPlusSectionsThrough hfL ((p1on_isSectionOr_iff hX' hb' hf' o').1 ho')
  rwa [preimage_univ, inter_univ] at h

/-- **Agreement with a carried orientation on a preconnected overlap**: over a contractible `X`,
for a local strong bundle isomorphism `L : Y|U ≅ Y'|U'` with `f = Ψ ∘ f' ∘ ϕ` on `U` and `U_∞`
preconnected, and an orientation `o'` of `f'` (Definition 6.6.16), there is an orientation `o`
of `f` equal on `U_∞` to the orientation `L⁻¹(o')` carried from `o'`. -/
theorem p1on_exists_sectionOr_eq_pullOrx (hX : PX.IsTame) (hb : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f) (hX' : PX'.IsTame) (hb' : PX'.AdmitsBumpFunctions)
    (hf' : B'.IsScFredholmSectionTame f') (K : P1onContr PX) {U : Set X} {U' : Set X'}
    (L : B.LocalIso B' U U') (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U)
    {o' : ∀ y (hy : y ∈ PX'.smoothSet), Orx f' hf'.toIsScFredholmSection y hy}
    (ho' : P1onIsSectionOr hf' o') (hU : IsPreconnected (PX.smoothVal ⁻¹' U)) :
    ∃ o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy,
      P1onIsSectionOr hf o ∧ ∀ x : PX.SmoothLevel, PX.smoothVal x ∈ U →
        o (PX.smoothVal x) (PX.smoothVal_mem x) =
          L.pullOrx hf.toIsScFredholmSection hf'.toIsScFredholmSection hfL
            hb.hasScPlusSectionsThrough hb'.hasScPlusSectionsThrough o' (PX.smoothVal x)
            (PX.smoothVal_mem x) :=
  p1on_exists_sectionOr_eqOn hX hb hf K (p1on_isContOrOn_pullOrx hX hb hf hX' hb' hf' L hfL ho')
    hU

end SecOr

end GWMemoir
