import GWMemoir.P1Ori27

/-!
# Complex structures over the smooth chart, in the model

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101), read through the 2021 book, §12.5 (`Lin(f, x)` and the action of the morphisms), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`P1Ori26` and `P1Ori27` give, at every smooth point `y = (p, ξ)` of `O_sm`, the complex structures
`e (j ⊕ C_ξ⁻¹ j C_ξ)` on `T_yO_sm` and `ζ ↦ -e ζ ∘ j` on `F₀` (`e² = 1`), and a complex linear
member `D_ξ` of `Lin(f, y)`.  Here they are carried to the model `W_Ψ̄ → X_Ψ` of a family of charts.

* `p1okLT`, `p1okLK`, `p1okL_mem`, **`p1okL_or`**: operators of `T_{ϕ(a)}X'` and of the fibre over
  `ϕ(a)` carried along a local isomorphism `L` of two strong bundles; the complex orientation is
  carried to the complex orientation by `morVia` (the map of `orxVia`);
* `p1okCxStr`, `p1okCxStr_or`: complex structures `P1ohCxStr` over the domain of `L`, when the
  morphisms between its points are units;
* **`p1okCxSm`**: **`P1ohCxStr` holds over the summand of the smooth chart** in the model of every
  family, with `J_T` as above and `J_K = p1ohJK J` for `J_sm ζ = -e ζ ∘ j`;
* `P1okMzVal`, **`p1okCxSm_mz`**: for `e = 1` its complex orientation at `(p, 0)` is `p1OrMz p`, carried by
  `p1oriL` (the last clause of `P1ohGlued`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u v u' v'

/-! ## 1. Changing the chart point -/

section Gen

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {x : X} (p p' : ChartPoint B x)

theorem p1ohCj_sq {A A' : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    [AddCommGroup A'] [Module ℝ A'] [TopologicalSpace A'] (e : A ≃L[ℝ] A') {J : A →L[ℝ] A}
    (h : ∀ v, J (J v) = -v) (w : A') : p1ohCj e J (p1ohCj e J w) = -w := by
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [p1ohCj_apply, p1ohCj_apply, h, map_neg]

/-- A complex linear member of `Lin(f, x)` read in another chart point. -/
theorem p1ok_transfer_mem (hf : B.IsScFredholmSection f) (hx : x ∈ PX.smoothSet)
    {JT : ↥p.T →L[ℝ] ↥p.T} {JK : ↥p.K →L[ℝ] ↥p.K} {D : ↥p.T →L[ℝ] ↥p.K}
    (hD : D ∈ p.linSet f) (hJ : ∀ v, D (JT v) = JK (D v)) :
    ∃ D' ∈ p'.linSet f, ∀ v, D' (p1ohCj (p.transferT p') JT v) =
      p1ohCj (p.transferK p') JK (D' v) := by
  refine ⟨_, (p.mem_linSet_transfer_iff p' hf hx D).1 hD, fun w => ?_⟩
  obtain ⟨v, rfl⟩ := (p.transferT p').surjective w
  rw [p1ohCj_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [p1ohCj_apply, hJ]

/-- **The complex orientation in another chart point** is the complex orientation for the
structures carried over. -/
theorem p1ok_or_transfer (hf : B.IsScFredholmSection f) (hx : x ∈ PX.smoothSet)
    {JT : ↥p.T →L[ℝ] ↥p.T} {JK : ↥p.K →L[ℝ] ↥p.K} (hJT : ∀ v, JT (JT v) = -v)
    (hJK : ∀ k, JK (JK k) = -k) (h : ∃ D ∈ p.linSet f, ∀ v, D (JT v) = JK (D v))
    (h' : ∃ D ∈ p'.linSet f, ∀ v, D (p1ohCj (p.transferT p') JT v) =
      p1ohCj (p.transferK p') JK (D v)) :
    p.orTransfer p' hf hx (p1ohOr p hf hJT hJK h) =
      p1ohOr p' hf (p1ohCj_sq _ hJT) (p1ohCj_sq _ hJK) h' :=
  p1ohOr_conj p hf hJT hJK p' _ _ (fun v => (p1ohCj_apply _ _ v).symm)
    (fun v => (p1ohCj_apply _ _ v).symm) (p.transfer_mem_linSet p' hf hx) h h'

end Gen

section Mixed

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {U : Set X} {U' : Set X'} (L : StrongBundle.LocalIso B B' U U')

/-- **The chart point carried along a local bundle isomorphism `L`** of two bundles reads `v'` as
the original one reads `Φ_L(v')`. -/
theorem p1ohFK_mpullPt {x : X'} {a : X} (p : ChartPoint B' x) (hsub : p.c.φ.source ⊆ U')
    (ha : a ∈ U) (hϕ : L.ϕ a = x) (v' : P ⁻¹' {a}) (v : P' ⁻¹' {x}) (h : L.Φ v' = v) :
    (p1ohFK (L.mpullPt p hsub ha hϕ) v').1 = (p1ohFK p v).1 := by
  change (p.c.toPartialEquiv (L.Φ v')).2 = (p.c.toPartialEquiv v).2
  rw [h]

variable {f : X → Y} {f' : X' → Y'} {x : X'} {a : X} (p : ChartPoint B' x)
  (hsub : p.c.φ.source ⊆ U') (ha : a ∈ U) (hϕ : L.ϕ a = x) (p₂ : ChartPoint B a)

/-- **An operator of `T_{ϕ(a)}X'` carried to `T_aX`** along a local bundle isomorphism, in the
chart point `p₂` at `a`. -/
def p1okLT (JT : ↥p.T →L[ℝ] ↥p.T) : ↥p₂.T →L[ℝ] ↥p₂.T :=
  p1ohCj ((L.mpullPt p hsub ha hϕ).transferT p₂) JT

/-- **An operator of the fibre over `ϕ(a)` carried to the fibre over `a`**. -/
def p1okLK (JK : ↥p.K →L[ℝ] ↥p.K) : ↥p₂.K →L[ℝ] ↥p₂.K :=
  p1ohCj ((L.mpullPt p hsub ha hϕ).transferK p₂) JK

variable {JT : ↥p.T →L[ℝ] ↥p.T} {JK : ↥p.K →L[ℝ] ↥p.K}

theorem p1okLT_sq (h : ∀ v, JT (JT v) = -v) (v) :
    p1okLT L p hsub ha hϕ p₂ JT (p1okLT L p hsub ha hϕ p₂ JT v) = -v := p1ohCj_sq _ h v

theorem p1okLK_sq (h : ∀ v, JK (JK v) = -v) (v) :
    p1okLK L p hsub ha hϕ p₂ JK (p1okLK L p hsub ha hϕ p₂ JK v) = -v := p1ohCj_sq _ h v

variable (hf : B.IsScFredholmSection f) (hf' : B'.IsScFredholmSection f')
  (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hsec : B.HasScPlusSectionsThrough)
  (hsec' : B'.HasScPlusSectionsThrough) (hs : a ∈ PX.smoothSet)
  (hxs : x ∈ PX'.smoothSet)

include hf hf' hfL hsec hsec' hs hxs in
/-- **A complex linear member of `Lin(f', ϕ(a))` gives one of `Lin(f, a)`** for the structures
carried over. -/
theorem p1okL_mem (h : ∃ D ∈ p.linSet f', ∀ v, D (JT v) = JK (D v)) :
    ∃ D ∈ p₂.linSet f, ∀ v, D (p1okLT L p hsub ha hϕ p₂ JT v) =
      p1okLK L p hsub ha hϕ p₂ JK (D v) := by
  obtain ⟨D, hD, hJ⟩ := h
  have hD' : (D : ↥(L.mpullPt p hsub ha hϕ).T →L[ℝ] ↥(L.mpullPt p hsub ha hϕ).K) ∈
      (L.mpullPt p hsub ha hϕ).linSet f := by
    rw [LocalIso.linSet_mpullPt hf hf' hfL hsec hsec' hs hxs]
    exact hD
  exact p1ok_transfer_mem (L.mpullPt p hsub ha hϕ) p₂ hf hs (JT := JT) (JK := JK)
    hD' hJ

/-- **`morPull`** carries the complex orientation to the complex orientation. -/
theorem p1okL_pull (hlin : (L.mpullPt p hsub ha hϕ).linSet f = p.linSet f')
    (hJT : ∀ v, JT (JT v) = -v) (hJK : ∀ v, JK (JK v) = -v)
    (h : ∃ D ∈ p.linSet f', ∀ v, D (JT v) = JK (D v))
    {JT₁ : ↥(L.mpullPt p hsub ha hϕ).T →L[ℝ] ↥(L.mpullPt p hsub ha hϕ).T}
    {JK₁ : ↥(L.mpullPt p hsub ha hϕ).K →L[ℝ] ↥(L.mpullPt p hsub ha hϕ).K}
    (hT : ∀ v, L.mcastT p hsub ha hϕ (JT v) = JT₁ (L.mcastT p hsub ha hϕ v))
    (hK : ∀ v, L.mcastK p hsub ha hϕ (JK v) = JK₁ (L.mcastK p hsub ha hϕ v))
    (hJT₁ : ∀ v, JT₁ (JT₁ v) = -v) (hJK₁ : ∀ v, JK₁ (JK₁ v) = -v)
    (h₁ : ∃ D ∈ (L.mpullPt p hsub ha hϕ).linSet f, ∀ v, D (JT₁ v) = JK₁ (D v)) :
    L.morPull hf hf' p hsub ha hϕ hlin (p1ohOr p hf' hJT hJK h) =
      p1ohOr (L.mpullPt p hsub ha hϕ) hf hJT₁ hJK₁ h₁ := by
  obtain ⟨D₁, hD₁, hDJ₁⟩ := id h₁
  have hD := LocalIso.mcastT_mem hlin D₁ hD₁
  have hDJ : ∀ v, (((L.mcastK p hsub ha hϕ).symm :
      ↥(L.mpullPt p hsub ha hϕ).K →L[ℝ] ↥p.K) ∘L D₁ ∘L
        (L.mcastT p hsub ha hϕ : ↥p.T →L[ℝ] _)) (JT v) =
      JK ((((L.mcastK p hsub ha hϕ).symm :
      ↥(L.mpullPt p hsub ha hϕ).K →L[ℝ] ↥p.K) ∘L D₁ ∘L
        (L.mcastT p hsub ha hϕ : ↥p.T →L[ℝ] _)) v) := fun v => by
    apply (L.mcastK p hsub ha hϕ).injective
    rw [hK]
    exact (congrArg D₁ (hT v)).trans (hDJ₁ _)
  exact (p1ohOr_eq_iff _ hf hJT₁ hJK₁ h₁ hD₁ hDJ₁ _).2
    (p1oh_conj_value hJT hJK hJT₁ hJK₁ (LocalIso.mcastT_mem hlin) _ hD hD₁ hDJ hDJ₁ hT hK
      (fun _ => rfl) (p1ohOr_apply p hf' hJT hJK h hD hDJ))

include hsec hsec' hfL in
/-- **The complex orientation carried along `L`** (`morVia`, the map of `orxVia`) is the complex
orientation for the structures carried over. -/
theorem p1okL_or (hJT : ∀ v, JT (JT v) = -v) (hJK : ∀ v, JK (JK v) = -v)
    (h : ∃ D ∈ p.linSet f', ∀ v, D (JT v) = JK (D v))
    (h' : ∃ D ∈ p₂.linSet f, ∀ v, D (p1okLT L p hsub ha hϕ p₂ JT v) =
      p1okLK L p hsub ha hϕ p₂ JK (D v))
    (q' : ChartPoint B' x) (o' : q'.Or f' hf')
    (ho : q'.orTransfer p hf' hxs o' = p1ohOr p hf' hJT hJK h) :
    L.morVia hf hf' q' p₂ p hsub ha hϕ
      (LocalIso.linSet_mpullPt hf hf' hfL hsec hsec' hs hxs) hxs hs o' =
    p1ohOr p₂ hf (p1okLT_sq L p hsub ha hϕ p₂ hJT) (p1okLK_sq L p hsub ha hϕ p₂ hJK) h' := by
  have hlin := LocalIso.linSet_mpullPt (hsub := hsub) (ha := ha) (hϕ := hϕ) hf hf' hfL hsec hsec'
    hs hxs
  let JT₁ : ↥(L.mpullPt p hsub ha hϕ).T →L[ℝ] ↥(L.mpullPt p hsub ha hϕ).T := JT
  let JK₁ : ↥(L.mpullPt p hsub ha hϕ).K →L[ℝ] ↥(L.mpullPt p hsub ha hϕ).K := JK
  have h₁ : ∃ D ∈ (L.mpullPt p hsub ha hϕ).linSet f, ∀ v, D (JT₁ v) = JK₁ (D v) := by
    obtain ⟨D, hD, hDJ⟩ := h
    refine ⟨(D : ↥(L.mpullPt p hsub ha hϕ).T →L[ℝ] ↥(L.mpullPt p hsub ha hϕ).K), ?_, hDJ⟩
    rw [hlin]
    exact hD
  have key := p1okL_pull L p hsub ha hϕ hf hf' hlin hJT hJK h (JT₁ := JT₁) (JK₁ := JK₁)
    (fun _ => rfl) (fun _ => rfl) hJT hJK h₁
  have e := (congrArg (fun o => L.morPull hf hf' p hsub ha hϕ hlin o) ho).trans key
  exact (congrArg ((L.mpullPt p hsub ha hϕ).orTransfer p₂ hf hs) e).trans
    (p1ok_or_transfer (L.mpullPt p hsub ha hϕ) p₂ hf hs hJT hJK h₁ h')

/-- **The operators `J_x` of the fibres read as the carried operator**: if the fibre map `Φ_L`
intertwines `J_a` with `J_K` read in `p`, the operator `J_a` in the chart point `p₂` is
`p1okLK J_K`. -/
theorem p1okLK_eq (Ja : (P ⁻¹' {a}) →L[ℝ] (P ⁻¹' {a}))
    (h : ∀ v : P ⁻¹' {a}, ∃ w w' : P' ⁻¹' {x}, L.Φ v = w ∧ L.Φ (Ja v) = w' ∧
      p1ohFK p w' = JK (p1ohFK p w)) :
    p1ohCj (p1ohFK p₂) Ja = p1okLK L p hsub ha hϕ p₂ JK := by
  refine ContinuousLinearMap.ext fun k => ?_
  obtain ⟨v, rfl⟩ := (p1ohFK p₂).surjective k
  obtain ⟨w, w', h1, h2, h3⟩ := h v
  rw [p1ohCj_apply, ← p1ohFK_transfer (L.mpullPt p hsub ha hϕ) p₂ v,
    ← p1ohFK_transfer (L.mpullPt p hsub ha hϕ) p₂ (Ja v)]
  refine Eq.trans ?_ (p1ohCj_apply ((L.mpullPt p hsub ha hϕ).transferK p₂)
    (JK : ↥(L.mpullPt p hsub ha hϕ).K →L[ℝ] ↥(L.mpullPt p hsub ha hϕ).K) _).symm
  refine congrArg _ (Subtype.ext ?_)
  have e1 := p1ohFK_mpullPt L p hsub ha hϕ v w h1
  have e2 := p1ohFK_mpullPt L p hsub ha hϕ (Ja v) w' h2
  rw [e2, h3]
  exact congrArg (fun z : ↥p.K => (JK z).1) (Subtype.ext e1.symm)

end Mixed

/-! ## 2. Complex structures carried to an ep-groupoid -/

section Ep

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}
  (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
  {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {f' : X' → Y'} (hf' : B'.IsScFredholmSection f') (hsec' : B'.HasScPlusSectionsThrough)
  {U : Set Obj} (L : StrongBundle.LocalIso B B' U univ) (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U)
  (p : ∀ y (_ : y ∈ PX'.smoothSet), ChartPoint B' y)
  (JT : ∀ y hy, ↥(p y hy).T →L[ℝ] ↥(p y hy).T) (JK : ∀ y hy, ↥(p y hy).K →L[ℝ] ↥(p y hy).K)

open Classical in
/-- **The complex structures `J_T` carried to the tangent spaces `T_xX`, `x ∈ U`**, along the local
bundle isomorphism `L`, in the chosen chart points (and `0` outside `U`). -/
def p1okJTg (x : Obj) (hs : x ∈ X.PObj.smoothSet) :
    ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).T :=
  if hx : x ∈ U then p1okLT L (p (L.ϕ x) ((L.mem_smoothSet_iff hx).1 hs)) (subset_univ _) hx rfl
    (orPt B x hs) (JT _ _) else 0

theorem p1okJTg_of {x : Obj} (hx : x ∈ U) (hs : x ∈ X.PObj.smoothSet) :
    p1okJTg L p JT x hs = p1okLT L (p (L.ϕ x) ((L.mem_smoothSet_iff hx).1 hs)) (subset_univ _) hx
      rfl (orPt B x hs) (JT _ _) := dif_pos hx

/-- **Complex structures over `U`** (`P1ohCxStr`) from complex structures on the tangent spaces and
fibres of `B'`, for which `Lin(f', y)` has complex linear members, when the morphisms between
points of `U` are units and `J_K` is the structure carried along `L`. -/
def p1okCxStr (hJT : ∀ y hy v, JT y hy (JT y hy v) = -v) (hJK : ∀ y hy k, JK y hy (JK y hy k) = -k)
    (hlin : ∀ y hy, ∃ D ∈ (p y hy).linSet f', ∀ v, D (JT y hy v) = JK y hy (D v))
    (hunit : ∀ σ : Mor, X.src σ ∈ U → X.tgt σ ∈ U → σ = X.unit (X.src σ))
    (JKx : ∀ x (hs : x ∈ X.PObj.smoothSet), ↥(orPt B x hs).K →L[ℝ] ↥(orPt B x hs).K)
    (hJKx : ∀ x (hx : x ∈ U) hs, JKx x hs = p1okLK L (p (L.ϕ x) ((L.mem_smoothSet_iff hx).1 hs))
      (subset_univ _) hx rfl (orPt B x hs) (JK _ _)) : P1ohCxStr E f U where
  JT := p1okJTg L p JT
  JK := JKx
  JT_sq x hs hx v := by
    rw [p1okJTg_of L p JT hx hs]
    exact p1okLT_sq _ _ _ _ _ _ (hJT _ _) v
  JK_sq x hs hx k := by
    rw [hJKx x hx hs]
    exact p1okLK_sq _ _ _ _ _ _ (hJK _ _) k
  lin x hs hx := by
    have hys := (L.mem_smoothSet_iff hx).1 hs
    obtain ⟨D, hD, hJ⟩ := p1okL_mem L (p (L.ϕ x) hys) (subset_univ _) hx rfl (orPt B x hs) hf hf'
      hfL hsec hsec' hs hys (hlin _ hys)
    refine ⟨D, hD, ?_⟩
    rw [p1okJTg_of L p JT hx hs, hJKx x hx hs]
    exact p1oh_scPlus_of_cx (orPt B x hs) hs (p1okLK_sq _ _ _ _ _ _ (hJK _ hys)) hJ
  morT σ x x' hx hx' hs hs' hxU hx'U v := by
    subst hx
    have hσ := hunit σ hxU (hx' ▸ hx'U)
    have ht : X.tgt σ = X.src σ := by
      conv_lhs => rw [hσ]
      exact X.tgt_unit _
    obtain rfl : X.src σ = x' := ht.symm.trans hx'
    rw [E.morTx_unit hσ, E.morTx_unit hσ]
  morK σ x x' hx hx' hs hs' hxU hx'U v := by
    subst hx
    have hσ := hunit σ hxU (hx' ▸ hx'U)
    have ht : X.tgt σ = X.src σ := by
      conv_lhs => rw [hσ]
      exact X.tgt_unit _
    obtain rfl : X.src σ = x' := ht.symm.trans hx'
    rw [E.morKx_unit hσ, E.morKx_unit hσ]

set_option maxHeartbeats 1000000 in -- operators between spaces of two chart points
/-- **The complex orientation over `U` for the carried structures** is the orientation carried by
`orxVia` from the complex orientation at `ϕ(x)`. -/
theorem p1okCxStr_or (hJT : ∀ y hy v, JT y hy (JT y hy v) = -v)
    (hJK : ∀ y hy k, JK y hy (JK y hy k) = -k)
    (hlin : ∀ y hy, ∃ D ∈ (p y hy).linSet f', ∀ v, D (JT y hy v) = JK y hy (D v))
    {x : Obj} (hx : x ∈ U) (hs : x ∈ X.PObj.smoothSet)
    {Tx : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).T} {Kx : ↥(orPt B x hs).K →L[ℝ] ↥(orPt B x hs).K}
    (hTx : Tx = p1okJTg L p JT x hs)
    (hKx : Kx = p1okLK L (p (L.ϕ x) ((L.mem_smoothSet_iff hx).1 hs))
      (subset_univ _) hx rfl (orPt B x hs) (JK _ _))
    (hT2 : ∀ v, Tx (Tx v) = -v) (hK2 : ∀ v, Kx (Kx v) = -v)
    (h : ∃ D ∈ (orPt B x hs).linSet f, ∀ v, D (Tx v) = Kx (D v))
    (o' : Orx f' hf' (L.ϕ x) ((L.mem_smoothSet_iff hx).1 hs))
    (ho : (chartPtOf (orChart B' (L.ϕ x)) (isChart_orChart _) (mem_orChart _)
        ((L.mem_smoothSet_iff hx).1 hs)).orTransfer (p _ _) hf'
      ((L.mem_smoothSet_iff hx).1 hs) o' =
        p1ohOr (p (L.ϕ x) ((L.mem_smoothSet_iff hx).1 hs)) hf' (hJT _ _) (hJK _ _) (hlin _ _)) :
    p1ohOr (orPt B x hs) hf hT2 hK2 h = L.orxVia hf hf' hfL hsec hsec' hx hs o' := by
  rw [p1okJTg_of L p JT hx hs] at hTx
  subst hTx hKx
  rw [LocalIso.orxVia_eq_morVia L hf hf' hfL hsec hsec' hx hs (p _ _) (subset_univ _)]
  exact (p1okL_or L (p _ _) (subset_univ _) hx rfl (orPt B x hs) hf hf' hfL hsec hsec' hs _
    (hJT _ _) (hJK _ _) (hlin _ _) h _ o' ho).symm

end Ep

/-! ## 3. The fibres of the smooth chart -/

section Sm

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- The chart point of `p1OrC y₁` at a smooth point `y = (y₁, ξ)` of `O_sm`. -/
abbrev p1okPy (y : p1SmO D.hAs D.δs D.h0s D.hmonos D.rSm)
    (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet) :=
  p1okPt D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d y.1
    (mem_p1SmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos y) hy

/-- **The fibre over `y` read in `p1OrC y₁`** is its vector in `F₀`. -/
theorem p1ok_fiber_sm (y : (p1gbΨ D In h322 .sm).O)
    (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet)
    (w : (p1gbBsm D In h322).p ⁻¹' {y}) :
    (p1ohFK (p1okPy D y hy) w).1 = ((p1gbBsm D In h322).fiber y w).1.down := by
  obtain ⟨w, rfl⟩ := w
  rfl

end Sm

/-! ## 4. The model -/

section Model

open Polyfold.GroupoidalCategory
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
  (J : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB N i).rep.L x →L[ℝ] (p1gbAllB N i).rep.L x)
  (e : ℝ) (he : e * e = 1)

local notation "MX" => p1ohMX D In h322 N hT

theorem p1ok_Phi_mk (y : (p1gbBsm D In h322).K) :
    (p1oriL D In h322 N hT).Φ (⟨ULift.up P1GIdx.sm, y⟩ : (MX).W) = y :=
  StrongBundle.sigmaMkLocalIso_Ψ_mk (fun i => ((p1gbCover D In h322 hT).Ψ i).1.B)
    (ULift.up P1GIdx.sm) (p1gbPt D .sm) y

/-- The fibre of the model over `(sm, y)`. -/
theorem p1ok_fib_sm (y : (p1gbΨ D In h322 .sm).O)
    (v : (MX).P ⁻¹' {(⟨ULift.up P1GIdx.sm, y⟩ : (MX).Obj)}) :
    ∃ w : (p1gbBsm D In h322).p ⁻¹' {y}, v.1 = (⟨ULift.up P1GIdx.sm, w.1⟩ : (MX).W) := by
  obtain ⟨⟨i, k⟩, hv⟩ := v
  change (⟨i, (p1gbAllB N i.down).p k⟩ : Σ i : ULift.{1} (P1GIdx nN nT nC),
    (p1gbΨ D In h322 i.down).O) = ⟨ULift.up P1GIdx.sm, y⟩ at hv
  obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hv
  exact ⟨⟨k, eq_of_heq hk⟩, rfl⟩

set_option quotPrecheck false in
local notation "FLx" => p1ohFL (p1gb_hcov D In h322) hT.choose (p1gb_hG D In h322)
  (p1g2SZ D In h322) (p1gb_memS D In h322) hT.choose_spec.1

/-- `v = (sm, w)` has the vector of `w` in `L_sm(y)`. -/
theorem p1ok_FL_sm (y : (p1gbΨ D In h322 .sm).O)
    (v : (MX).P ⁻¹' {(⟨ULift.up P1GIdx.sm, y⟩ : (MX).Obj)}) (w : (p1gbBsm D In h322).p ⁻¹' {y})
    (h : v.1 = (⟨ULift.up P1GIdx.sm, w.1⟩ : (MX).W)) :
    FLx ⟨ULift.up P1GIdx.sm, y⟩ v = (p1gbBsm D In h322).fiber y w := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, hw⟩ := w
  change v = _ at h
  subst h
  rfl

/-- The points of the smooth chart in the model. -/
abbrev p1okSm : Set (MX).Obj := range (Sigma.mk (ULift.up P1GIdx.sm))

/-- **The complex structures on `O_sm`**: `e (j ⊕ C_ξ⁻¹ j C_ξ)` on `T_yO_sm`, `y = (y₁, ξ)`, in the
chart `p1OrC y₁`. -/
def p1okJTy (y : p1SmO D.hAs D.δs D.h0s D.hmonos D.rSm)
    (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet) :
    ↥(p1okPy D y hy).T →L[ℝ] ↥(p1okPy D y hy).T :=
  p1okTe D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.rSm_le_reg y.1
    (mem_p1SmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos y) hy e

/-- **The complex structures on the fibres of `O_sm × F₀`**: `ζ ↦ -e ζ ∘ j`. -/
def p1okJKy (y : p1SmO D.hAs D.δs D.h0s D.hmonos D.rSm)
    (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet) :
    ↥(p1okPy D y hy).K →L[ℝ] ↥(p1okPy D y hy).K :=
  p1okKe D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d y.1
    (mem_p1SmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos y) hy e

/-- **`J_K` on the fibres of the smooth chart**: `p1ohFK` intertwines `-e ζ ∘ j` on `L_sm(y)` with
`p1okJKy`. -/
theorem p1okJKy_fiber (y : (p1gbΨ D In h322 .sm).O)
    (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet)
    (w w' : (p1gbBsm D In h322).p ⁻¹' {y})
    (h : (p1gbBsm D In h322).fiber y w' =
      -(e • p1ordJL D In h322 y ((p1gbBsm D In h322).fiber y w))) :
    p1ohFK (p1okPy D y hy) w' = p1okJKy D e y hy (p1ohFK (p1okPy D y hy) w) := by
  refine Subtype.ext ?_
  refine (p1ok_fiber_sm D In h322 y hy w').trans ?_
  rw [h]
  change -(e • p1ordJF D.δs D.h0s D.hmonos D.hAs ((p1gbBsm D In h322).fiber y w).1.down) =
    e • -(p1ordJF D.δs D.h0s D.hmonos D.hAs (p1ohFK (p1okPy D y hy) w).1)
  rw [p1ok_fiber_sm D In h322 y hy w, smul_neg]

theorem p1ok_unit (σ : (MX).Mor) (h : (MX).X.src σ ∈ p1okSm D In h322 N hT)
    (h' : (MX).X.tgt σ ∈ p1okSm D In h322 N hT) : σ = (MX).X.unit ((MX).X.src σ) := by
  refine p1inp_mor_eq_unit D In h322 N hT σ ?_
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', hy'⟩ := h'
  have e1 : (ULift.up P1GIdx.sm : ULift.{1} (P1GIdx nN nT nC)) = ((MX).X.src σ).1 :=
    congrArg Sigma.fst hy
  have e2 : (ULift.up P1GIdx.sm : ULift.{1} (P1GIdx nN nT nC)) = ((MX).X.tgt σ).1 :=
    congrArg Sigma.fst hy'
  exact e1.symm.trans e2

set_option quotPrecheck false in
local notation "JWx" => p1ohJW (p1gb_hcov D In h322) hT.choose (p1gb_hG D In h322)
  (p1g2SZ D In h322) (p1gb_memS D In h322) hT.choose_spec.1 J

set_option maxHeartbeats 2000000 in -- the model bundle over all charts is large
/-- `Φ_L` intertwines `J_x` on the fibre over `x = (sm, y)` with `p1okJKy`. -/
theorem p1okJK_aux (hJ : ∀ y v, J .sm y v = -(e • p1ordJL D In h322 y v))
    (y : (p1gbΨ D In h322 .sm).O) (v : (MX).P ⁻¹' {(⟨ULift.up P1GIdx.sm, y⟩ : (MX).Obj)})
    (y' : (p1gbΨ D In h322 .sm).O) (hyy : y' = y)
    (hy' : y' ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet) :
    ∃ w w' : (p1gbBsm D In h322).p ⁻¹' {y'}, (p1oriL D In h322 N hT).Φ v = w.1 ∧
      (p1oriL D In h322 N hT).Φ (JWx ⟨ULift.up P1GIdx.sm, y⟩ v) = w'.1 ∧
      p1ohFK (p1okPy D y' hy') w' = p1okJKy D e y' hy' (p1ohFK (p1okPy D y' hy') w) := by
  subst hyy
  obtain ⟨w, hw⟩ := p1ok_fib_sm D In h322 N hT y' v
  obtain ⟨w', hw'⟩ := p1ok_fib_sm D In h322 N hT y' (JWx ⟨ULift.up P1GIdx.sm, y'⟩ v)
  refine ⟨w, w', ?_, ?_, p1okJKy_fiber D In h322 e y' hy' w w' ?_⟩
  · rw [hw]
    exact p1ok_Phi_mk D In h322 N hT w.1
  · rw [hw']
    exact p1ok_Phi_mk D In h322 N hT w'.1
  · have e1 := p1ok_FL_sm D In h322 N hT y' v w hw
    have e2 := p1ok_FL_sm D In h322 N hT y' (JWx ⟨ULift.up P1GIdx.sm, y'⟩ v) w' hw'
    have e3 := p1ohFL_JW (p1gb_hcov D In h322) hT.choose (p1gb_hG D In h322)
      (p1g2SZ D In h322) (p1gb_memS D In h322) hT.choose_spec.1 J ⟨ULift.up P1GIdx.sm, y'⟩ v
    refine e2.symm.trans (e3.trans ((hJ y' _).trans ?_))
    exact congrArg (fun u => -(e • p1ordJL D In h322 y' u)) e1

local notation "FF" => dbarFunctor (p1gbFb D In h322 hT) (p1gb_proposition_3_39 D In h322 hT)
  (p1gbFibRep D In h322 hT (p1gbAll_chartCR N) k' δ')
  (p1gbFibRep_dbarInDom D In h322 hT (p1gbAll_chartCR N) k' δ') (p1gbCover D In h322 hT)
local notation "OT" => p1Or_fredholmTame D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
  D.hδs D.rSm_le_reg
local notation "OBu" => p1Or_bump D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d

include he in
theorem p1okTy_sq (y hy v) : p1okJTy D e y hy (p1okJTy D e y hy v) = -v :=
  p1okTe_sq D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.rSm_le_reg y.1
    (mem_p1SmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos y) hy e he v

include he in
theorem p1okKy_sq (y hy v) : p1okJKy D e y hy (p1okJKy D e y hy v) = -v :=
  p1okKe_sq D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d y.1
    (mem_p1SmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos y) hy e he v

/-- **The linearization `D_ξ` is a complex linear member of `Lin`** at every smooth `y ∈ O_sm`. -/
theorem p1okLy (y hy) : ∃ L ∈ (p1okPy D y hy).linSet
      (p1OrSec D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d),
    ∀ v, L (p1okJTy D e y hy v) = p1okJKy D e y hy (L v) :=
  ⟨_, p1okDp_mem D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg y.1
      (mem_p1SmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos y) hy,
    p1okDp_Je D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.rSm_le_reg y.1
      (mem_p1SmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos y) hy e⟩

/-- **`J_K` of the model over the smooth chart** is the structure carried from `p1okJKy`. -/
def P1okJKeq : Prop :=
  ∀ (x : (MX).Obj) (hx : x ∈ p1okSm D In h322 N hT) (hs : x ∈ (MX).X.PObj.smoothSet),
    p1ohJK D In h322 N hT J x hs = p1okLK (p1oriL D In h322 N hT)
      (p1okPy D ((p1oriL D In h322 N hT).ϕ x)
        (((p1oriL D In h322 N hT).mem_smoothSet_iff hx).1 hs))
      (subset_univ _) hx rfl (orPt (MX).B x hs) (p1okJKy D e _ _)

theorem p1okJK_eq (hJ : ∀ y v, J .sm y v = -(e • p1ordJL D In h322 y v)) :
    P1okJKeq D In h322 N hT J e := by
  intro x hx hs
  refine p1okLK_eq (p1oriL D In h322 N hT) _ (subset_univ _) hx rfl (orPt (MX).B x hs) _
    fun v => ?_
  obtain ⟨y, rfl⟩ := hx
  exact p1okJK_aux D In h322 N hT J e hJ y v _ (p1oriL_ϕ D In h322 N hT y) _

/-- Complex structures for `∂̄_J` over the summand of the smooth chart (`P1ohCxStr`). -/
abbrev P1okCxT : Type 1 := P1ohCxStr (MX).E (FF) (p1okSm D In h322 N hT)

/-- **Complex structures over the smooth chart in the model** (`P1ohCxStr` on the summand of
`Ψ_sm`, for any family of charts): on `T_xX`, `x = (sm, (p, ξ))`, the structure
`e (j ⊕ C_ξ⁻¹ j C_ξ)`; on `Y_x` the structure `p1ohJK` of a family `J` with
`J_sm ζ = -e ζ ∘ j`; here `e² = 1`. -/
def p1okCxSm (hJ : ∀ y v, J .sm y v = -(e • p1ordJL D In h322 y v)) :
    P1okCxT D In h322 N hT k' δ' :=
  p1okCxStr (MX).E (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection
    (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough
    (OT).toIsScFredholmSection (OBu).hasScPlusSectionsThrough (p1oriL D In h322 N hT)
    (p1ori_hfL D In h322 N hT k' δ') (p1okPy D) (p1okJTy D e) (p1okJKy D e)
    (p1okTy_sq D e he) (p1okKy_sq D e he) (p1okLy D e) (p1ok_unit D In h322 N hT)
    (p1ohJK D In h322 N hT J) (p1okJK_eq D In h322 N hT J e hJ)

/-- **`p1OrMz p` read in the chart `p1OrC p` is the complex orientation** for `e = 1`. -/
theorem p1okMz_chart (p : p1Conf3) :
    ∀ y (_ : y = p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p)
      (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet)
      (osm : ∀ y (hy : y ∈
          (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet),
        Orx (p1OrSec D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d)
          (OT).toIsScFredholmSection y hy)
      (_ : osm (p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p)
          (p1Mz_mem_smoothSet D.hAs D.δs D.h0s D.hmonos D.rSm_pos p) =
        p1OrMz D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg p),
      toChartOr (OT).toIsScFredholmSection hy (p1OrC D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le
          D.d y.1) (p1OrC_isChart D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d y.1)
          (mem_p1SmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos y) (osm y hy) =
        p1ohOr (p1okPy D y hy) (OT).toIsScFredholmSection (p1okTy_sq D 1 (one_mul 1) y hy)
          (p1okKy_sq D 1 (one_mul 1) y hy) (p1okLy D 1 y hy) := by
  rintro _ rfl hy osm ho
  have h := p1okCx_mz D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg p
    _ (Equiv.apply_symm_apply _ _)
  refine (congrArg _ (ho.trans h.symm)).trans (Equiv.apply_symm_apply _ _)

/-- **The value at `(p, 0)`**: the complex orientation of `Lin` at `(p, 0) ∈ O_sm` in the model, for
the structures `𝒥`, is `p1OrMz p`, carried by `p1oriL` as in `P1ohGlued`. -/
def P1okMzVal (𝒥 : P1okCxT D In h322 N hT k' δ') : Prop :=
  ∀ (p : p1Conf3) (hs : p1ohMz D In h322 N hT p ∈ (MX).X.PObj.smoothSet)
    (osm : ∀ y (hy : y ∈
        (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet),
      Orx (p1OrSec D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d)
        (OT).toIsScFredholmSection y hy)
    (_ : osm (p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p)
        (p1Mz_mem_smoothSet D.hAs D.δs D.h0s D.hmonos D.rSm_pos p) =
      p1OrMz D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg p)
    (h : ∃ L ∈ (orPt (MX).B _ hs).linSet (FF), ∀ v, L (𝒥.JT _ hs v) = 𝒥.JK _ hs (L v)),
    p1ohOr (orPt (MX).B _ hs) (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection
      (𝒥.JT_sq _ hs (p1ohMz_mem D In h322 N hT p))
      (𝒥.JK_sq _ hs (p1ohMz_mem D In h322 N hT p)) h =
    (p1oriL D In h322 N hT).orxVia
      (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection
      (OT).toIsScFredholmSection (p1ori_hfL D In h322 N hT k' δ')
      (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough (OBu).hasScPlusSectionsThrough
      (p1ohMz_mem D In h322 N hT p) hs (osm ((p1oriL D In h322 N hT).ϕ _)
        (((p1oriL D In h322 N hT).mem_smoothSet_iff (p1ohMz_mem D In h322 N hT p)).1 hs))

/-- **The complex orientation at `(p, 0)` in the model is `p1OrMz p`** for `J_K ζ = -ζ ∘ j` on the
smooth chart (`e = 1`) and the structures `p1okCxSm`. -/
theorem p1okCxSm_mz (hJ : ∀ y v, J .sm y v = -((1 : ℝ) • p1ordJL D In h322 y v)) :
    P1okMzVal D In h322 N hT k' δ' (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) :=
  fun p hs osm ho h =>
  p1okCxStr_or (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection
    (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough
    (OT).toIsScFredholmSection (OBu).hasScPlusSectionsThrough (p1oriL D In h322 N hT)
    (p1ori_hfL D In h322 N hT k' δ') (p1okPy D) (p1okJTy D 1) (p1okJKy D 1)
    (p1okTy_sq D 1 (one_mul 1)) (p1okKy_sq D 1 (one_mul 1)) (p1okLy D 1)
    (p1ohMz_mem D In h322 N hT p) hs rfl
    (p1okJK_eq D In h322 N hT J 1 hJ _ (p1ohMz_mem D In h322 N hT p) hs) _ _ h _
    (p1okMz_chart D p _ (p1oriL_ϕ D In h322 N hT _) _ osm ho)

end Model

end GWMemoir
