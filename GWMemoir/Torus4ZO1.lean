import Polyfold.Chapter12.OrientationOrbitHomeo
import Polyfold.Chapter12.OrientationMorphismContinuity
import Polyfold.Chapter12.ContinuousOrientationSection
import Polyfold.Chapter6.OrientationBundle

/-!
# Extending an invariant orientation from an open set of objects

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 6.6.16 (p. 225), Theorem 12.5.3
(p. 594, last sentence) and Definition 12.5.4 (p. 594), for an sc-Fredholm section functor `f` of
a strong bundle `W → X` over an ep-groupoid with Part I's hypotheses (tame `X`, bump functions,
tame germ data).

Let `S ⊆ X` be open and `o_S` a continuous orientation of `f` over `S` (Part I's `IsContOrOn`)
with `φ_* o_S(s φ) = o_S(t φ)` for every morphism between points of `S`.  A point is **good**
when it is isomorphic to a point of `S`.

* `oG`: at a good `x`, `φ_* o_S(s φ)` for any `φ : s φ → x` with `s φ ∈ S`; this does not depend
  on `φ` (`orMor_eq_of_tgt`), is invariant (`oG_orMor`) and is continuous near every good point
  (`exists_isContOrOn_oG`, by Theorem 12.5.3, last sentence).
* `ExtCond S`: every point `x₀` which is not good has arbitrarily small open neighbourhoods `V`
  containing a preconnected set `D` of good smooth points whose closure contains every smooth
  point of `V`.
* **`exists_isContOrOn_isOrInvariant`**: under `ExtCond S` there is an orientation `o` of `f`
  over all of `X` (`IsContOrOn` over `univ`) with `φ_* o_{s φ} = o_{t φ}` for every morphism;
  at a point which is not good, `o` is the value of the continuous orientation near it which
  agrees with `oG` at the good points (unique since the good points accumulate there).
* **`exists_isSectionOrientation_isOrInvariant`**: the same with `o` an orientation in the sense
  of Definition 6.6.16 (`isSectionOrientation_iff_continuous`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace GWMemoir

open Polyfold

namespace OrExt

/-! ### Locally constant predicates on preconnected sets -/

section Top

variable {α : Type*} [TopologicalSpace α]

/-- A predicate which is locally constant at every point of a preconnected set `D` and holds at
one point of `D` holds on `D`. -/
theorem prop_of_preconnected {D : Set α} (hD : IsPreconnected D) (p : α → Prop)
    (hloc : ∀ y ∈ D, ∀ᶠ z in 𝓝 y, (p z ↔ p y)) {y₀ y₁ : α} (h₀ : y₀ ∈ D) (h₁ : y₁ ∈ D)
    (hp : p y₀) : p y₁ := by
  classical
  have hc : ContinuousOn (fun z => decide (p z)) D := fun y hy => by
    have he : (fun _ : α => decide (p y)) =ᶠ[𝓝 y] fun z => decide (p z) := by
      filter_upwards [hloc y hy] with z hz
      exact (decide_eq_decide.2 hz).symm
    exact ((continuousAt_const (y := decide (p y))).congr he).continuousWithinAt
  have h := hD.constant hc h₀ h₁
  simp only [decide_eq_decide] at h
  exact h.1 hp

/-- A predicate which holds on `D` and is locally constant at a point of the closure of `D`
holds there. -/
theorem prop_of_mem_closure {D : Set α} (p : α → Prop) {y : α} (hy : y ∈ closure D)
    (hloc : ∀ᶠ z in 𝓝 y, (p z ↔ p y)) (hD : ∀ z ∈ D, p z) : p y := by
  obtain ⟨z, hz, hzD⟩ := mem_closure_iff_nhds.1 hy _ hloc
  exact (show p z ↔ p y from hz).1 (hD z hzD)

end Top

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}

/-! ### Good points -/

variable (X) in
/-- **`x` is good for `S`**: it is the target of a morphism with source in `S`. -/
def Good (S : Set Obj) (x : Obj) : Prop := ∃ φ : Mor, X.src φ ∈ S ∧ X.tgt φ = x

theorem src_smooth {φ : Mor} {x : Obj} (h : X.tgt φ = x) (hs : x ∈ X.PObj.smoothSet) :
    X.src φ ∈ X.PObj.smoothSet :=
  (X.mem_smoothSet_src_iff φ).2 ((X.mem_smoothSet_tgt_iff φ).1 (by rw [h]; exact hs))

theorem tgt_smooth {φ : Mor} {x : Obj} (h : X.src φ = x) (hs : x ∈ X.PObj.smoothSet) :
    X.tgt φ ∈ X.PObj.smoothSet :=
  (X.mem_smoothSet_tgt_iff φ).2 ((X.mem_smoothSet_src_iff φ).1 (by rw [h]; exact hs))

/-- The target of a morphism from a good point is good. -/
theorem Good.tgt {S : Set Obj} {χ : Mor} {x x' : Obj} (hx : X.src χ = x) (hx' : X.tgt χ = x')
    (hG : Good X S x) : Good X S x' := by
  obtain ⟨φ, hφS, hφx⟩ := hG
  exact ⟨X.comp χ φ, (EpStrongBundle.src_comp_eq rfl hφx hx).symm ▸ hφS,
    EpStrongBundle.tgt_comp_eq hφx hx hx'⟩

/-- The source of a morphism to a good point is good. -/
theorem Good.src {S : Set Obj} {χ : Mor} {x x' : Obj} (hx : X.src χ = x) (hx' : X.tgt χ = x')
    (hG : Good X S x') : Good X S x :=
  Good.tgt ((X.src_inv χ).trans hx') ((X.tgt_inv χ).trans hx) hG

/-- A point of `S` is good. -/
theorem good_of_mem {S : Set Obj} {x : Obj} (hx : x ∈ S) : Good X S x :=
  ⟨X.unit x, (X.src_unit x).symm ▸ hx, X.tgt_unit x⟩

/-! ### The orientation carried from `S` -/

variable [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}
  (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)

/-- The invariance of `o_S` under the morphisms between points of `S`. -/
def InvOn (S : Set Obj) (oS : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hF.2 y hy) : Prop :=
  ∀ (φ : Mor) {x x' : Obj} (hx : X.src φ = x) (hx' : X.tgt φ = x') (hs : x ∈ X.PObj.smoothSet)
    (hs' : x' ∈ X.PObj.smoothSet), x ∈ S → x' ∈ S →
      E.orMor hF hsec φ hx hx' hs hs' (oS x hs) = oS x' hs'

variable {E hF hsec} {S : Set Obj} {oS : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hF.2 y hy}

/-- **`φ_* o_S(s φ)` does not depend on `φ : s φ → x` with `s φ ∈ S`.** -/
theorem orMor_eq_of_tgt (hinv : InvOn E hF hsec S oS) {φ φ' : Mor} {w w' x : Obj}
    (hw : X.src φ = w) (hw' : X.src φ' = w') (hx : X.tgt φ = x) (hx' : X.tgt φ' = x)
    (hwS : w ∈ S) (hw'S : w' ∈ S) (hws : w ∈ X.PObj.smoothSet) (hw's : w' ∈ X.PObj.smoothSet)
    (hs : x ∈ X.PObj.smoothSet) :
    E.orMor hF hsec φ hw hx hws hs (oS w hws) = E.orMor hF hsec φ' hw' hx' hw's hs (oS w' hw's) := by
  have key : E.orMor hF hsec (X.inv φ') ((X.src_inv φ').trans hx') ((X.tgt_inv φ').trans hw') hs
      hw's (E.orMor hF hsec φ hw hx hws hs (oS w hws)) = oS w' hw's := by
    have h1 := congrArg (fun e => e (oS w hws)) (E.orMor_comp hF hsec hw hx
      ((X.src_inv φ').trans hx') ((X.tgt_inv φ').trans hw') hws hs hw's)
    exact h1.trans (hinv _ _ _ hws hw's hwS hw'S)
  rw [E.orMor_inv hF hsec hw' hx' hw's hs] at key
  exact (Equiv.symm_apply_eq _).1 key

variable (E hF hsec S oS) in
open Classical in
/-- **The orientation at a good point carried from `S`**: `φ_* o_S(s φ)` for a chosen
`φ : s φ → x` with `s φ ∈ S` (any orientation at the other points). -/
def oG (x : Obj) (hs : x ∈ X.PObj.smoothSet) : Orx f hF.2 x hs :=
  if h : Good X S x then
    E.orMor hF hsec h.choose rfl h.choose_spec.2 (src_smooth h.choose_spec.2 hs) hs
      (oS _ (src_smooth h.choose_spec.2 hs))
  else (exists_two_orx hF.2 hs hsec).choose

/-- `oG` is `φ_* o_S(s φ)` for every `φ : s φ → x` with `s φ ∈ S`. -/
theorem oG_eq (hinv : InvOn E hF hsec S oS) {φ : Mor} {w x : Obj} (hw : X.src φ = w)
    (hx : X.tgt φ = x) (hwS : w ∈ S) (hws : w ∈ X.PObj.smoothSet) (hs : x ∈ X.PObj.smoothSet) :
    oG E hF hsec S oS x hs = E.orMor hF hsec φ hw hx hws hs (oS w hws) := by
  have hG : Good X S x := ⟨φ, hw.symm ▸ hwS, hx⟩
  rw [oG, dif_pos hG]
  exact orMor_eq_of_tgt hinv rfl hw hG.choose_spec.2 hx hG.choose_spec.1 hwS _ hws hs

/-- **`oG` is invariant under the morphisms from good points.** -/
theorem oG_orMor (hinv : InvOn E hF hsec S oS) {χ : Mor} {x x' : Obj} (hx : X.src χ = x)
    (hx' : X.tgt χ = x') (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet)
    (hG : Good X S x) :
    E.orMor hF hsec χ hx hx' hs hs' (oG E hF hsec S oS x hs) = oG E hF hsec S oS x' hs' := by
  obtain ⟨φ, hφS, hφx⟩ := hG
  have hws := src_smooth hφx hs
  rw [oG_eq hinv (φ := φ) rfl hφx hφS hws hs,
    oG_eq hinv (φ := X.comp χ φ) (EpStrongBundle.src_comp_eq rfl hφx hx)
      (EpStrongBundle.tgt_comp_eq hφx hx hx') hφS hws hs']
  exact congrArg (fun e => e (oS _ hws)) (E.orMor_comp hF hsec rfl hφx hx hx' hws hs hs')

/-! ### The other orientation -/

variable (hF hsec) in
/-- The other orientation at every point. -/
def flipOr (o : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hF.2 y hy) (y : Obj)
    (hy : y ∈ X.PObj.smoothSet) : Orx f hF.2 y hy :=
  (exists_other_or hF.2 hsec hy (o y hy)).choose

theorem flipOr_ne (o : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hF.2 y hy) (y : Obj)
    (hy : y ∈ X.PObj.smoothSet) : flipOr hF hsec o y hy ≠ o y hy :=
  (exists_other_or hF.2 hsec hy (o y hy)).choose_spec.1

theorem eq_or_eq_flipOr (o : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hF.2 y hy) {y : Obj}
    (hy : y ∈ X.PObj.smoothSet) (c : Orx f hF.2 y hy) : c = o y hy ∨ c = flipOr hF hsec o y hy :=
  (exists_other_or hF.2 hsec hy (o y hy)).choose_spec.2 c

theorem eq_flipOr_of_ne (o : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hF.2 y hy) {y : Obj}
    (hy : y ∈ X.PObj.smoothSet) {c : Orx f hF.2 y hy} (hc : c ≠ o y hy) :
    c = flipOr hF hsec o y hy :=
  (eq_or_eq_flipOr o hy c).resolve_left hc

/-- The other orientation of a continuous orientation is continuous. -/
theorem IsContOrOn.flipOr {L : LocalTransport X.PObj fun x hs => Orx f hF.2 x hs} {V : Set Obj}
    {o : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hF.2 y hy} (h : IsContOrOn L V o) :
    IsContOrOn L V (flipOr hF hsec o) :=
  ⟨h.1, fun γ hγ hγV x₀ _ h₀ h₁ hs₀ hs₁ => eq_flipOr_of_ne o hs₁ fun e =>
    flipOr_ne o x₀ hs₀ ((L.transport γ hγ h₀ h₁ hs₀ hs₁).injective
      (e.trans (h.2 γ hγ hγV h₀ h₁ hs₀ hs₁).symm))⟩

/-! ### Continuity near the good points and the extension -/

section Push

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × Obj)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × Obj → Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace
    (pullbackProj P (Prod.snd : (Fin n → ℝ) × Obj → Obj))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × Obj) → (Fin n → ℝ) × Obj))]
  {hX : X.PObj.IsTame} {hbump : X.PObj.AdmitsBumpFunctions} {hfT : B.IsScFredholmSectionTame f}

/-- **`oG` is a continuous orientation near every good point** (Theorem 12.5.3, last sentence,
for a morphism `φ : w → x` with `w ∈ S`): on `t(sheet φ) ∩ ϕ⁻¹(S)` it is the section carried
from `o_S` by the isomorphism of `φ`. -/
theorem exists_isContOrOn_oG (hoS : IsContOrOn (orLocalTransport hX hbump hfT hsec) S oS)
    (hinv : InvOn E hF hsec S oS) {x : Obj} (hs : x ∈ X.PObj.smoothSet) (hG : Good X S x) :
    ∃ V : Set Obj, x ∈ V ∧ (∀ y ∈ V, Good X S y) ∧
      IsContOrOn (orLocalTransport hX hbump hfT hsec) V (oG E hF hsec S oS) := by
  obtain ⟨φ, hφS, hφx⟩ := hG
  have hws := src_smooth hφx hs
  obtain ⟨h1, h2, -⟩ := E.theorem_12_5_3_push_hyp hF hsec hX hbump hfT φ rfl hφx hws hs hoS
  have hgood : ∀ y ∈ (X.sheetAt φ).tgtSet ∩ (E.morIso φ).ϕ ⁻¹' S, Good X S y := fun y hy =>
    ⟨(X.sheetAt φ).tgtInv y, hy.2, (X.sheetAt φ).isScDiffeoOn_tgt.right_inv y hy.1⟩
  refine ⟨_, h2 hφS, hgood, h1.congr_or fun y hy hys => ?_⟩
  have hzs : X.src ((X.sheetAt φ).tgtInv y) ∈ X.PObj.smoothSet :=
    src_smooth ((X.sheetAt φ).isScDiffeoOn_tgt.right_inv y hy.1) hys
  refine (E.orMor_tgtInv_eq_pullOrx hF hsec φ hy.1 rfl hzs hys oS).symm.trans ?_
  exact (oG_eq hinv rfl ((X.sheetAt φ).isScDiffeoOn_tgt.right_inv y hy.1) hy.2 hzs hys).symm

variable (X) in
/-- **The extension condition**: every smooth point `x₀` which is not good has arbitrarily small
open neighbourhoods `V` containing a preconnected set `D` of good smooth points such that every
smooth point of `V` lies in the closure of `D`. -/
def ExtCond (S : Set Obj) : Prop :=
  ∀ x₀ ∈ X.PObj.smoothSet, ¬ Good X S x₀ → ∀ U : Set Obj, IsOpen U → x₀ ∈ U →
    ∃ V : Set Obj, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ∃ D : Set X.PObj.SmoothLevel, IsPreconnected D ∧
      (∀ y ∈ D, X.PObj.smoothVal y ∈ V ∧ Good X S (X.PObj.smoothVal y)) ∧
      ∀ y : X.PObj.SmoothLevel, X.PObj.smoothVal y ∈ V → y ∈ closure D

variable (hX hbump hfT E hF hsec S oS) in
/-- `ω` is the value at `x` of a continuous orientation near `x` which agrees with `oG` at the
good points. -/
def Wit (x : Obj) (hs : x ∈ X.PObj.smoothSet) (ω : Orx f hF.2 x hs) : Prop :=
  ∃ (V : Set Obj) (ô : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hF.2 y hy), x ∈ V ∧
    IsContOrOn (orLocalTransport hX hbump hfT hsec) V ô ∧ ô x hs = ω ∧
    ∀ y ∈ V, ∀ hy : y ∈ X.PObj.smoothSet, Good X S y → ô y hy = oG E hF hsec S oS y hy

/-- Agreement with `oG` is locally constant at the good points. -/
theorem eventually_iff_oG (hoS : IsContOrOn (orLocalTransport hX hbump hfT hsec) S oS)
    (hinv : InvOn E hF hsec S oS) {V : Set Obj}
    {ô : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hF.2 y hy}
    (hô : IsContOrOn (orLocalTransport hX hbump hfT hsec) V ô) {y : X.PObj.SmoothLevel}
    (hyV : X.PObj.smoothVal y ∈ V) (hG : Good X S (X.PObj.smoothVal y)) :
    ∀ᶠ z in 𝓝 y, (ô (X.PObj.smoothVal z) (X.PObj.smoothVal_mem z) =
        oG E hF hsec S oS (X.PObj.smoothVal z) (X.PObj.smoothVal_mem z) ↔
      ô (X.PObj.smoothVal y) (X.PObj.smoothVal_mem y) =
        oG E hF hsec S oS (X.PObj.smoothVal y) (X.PObj.smoothVal_mem y)) := by
  obtain ⟨N, hyN, -, hN⟩ := exists_isContOrOn_oG hoS hinv (X.PObj.smoothVal_mem y) hG
  filter_upwards [hô.eventually_iff hN hyV hyN] with z hz
  exact hz.2.2

/-- **Uniqueness of the witnessed value** at a point which is not good. -/
theorem wit_unique (hext : ExtCond X S) {x : Obj} (hs : x ∈ X.PObj.smoothSet)
    (hbad : ¬ Good X S x) {ω₁ ω₂ : Orx f hF.2 x hs}
    (h₁ : Wit E hF hsec S oS hX hbump hfT x hs ω₁) (h₂ : Wit E hF hsec S oS hX hbump hfT x hs ω₂) :
    ω₁ = ω₂ := by
  obtain ⟨V₁, ô₁, hx₁, hô₁, rfl, hg₁⟩ := h₁
  obtain ⟨V₂, ô₂, hx₂, hô₂, rfl, hg₂⟩ := h₂
  obtain ⟨V, -, hxV, hVU, D, -, hD, hcl⟩ := hext x hs hbad _ (hô₁.1.inter hô₂.1) ⟨hx₁, hx₂⟩
  let xs : X.PObj.SmoothLevel := ⟨x, hs⟩
  exact prop_of_mem_closure (fun z : X.PObj.SmoothLevel =>
      ô₁ (X.PObj.smoothVal z) (X.PObj.smoothVal_mem z) =
        ô₂ (X.PObj.smoothVal z) (X.PObj.smoothVal_mem z)) (hcl xs hxV)
    ((hô₁.eventually_iff hô₂ (x := xs) hx₁ hx₂).mono fun _ h => h.2.2)
    fun z hz => ((hg₁ _ (hVU (hD z hz).1).1 _ (hD z hz).2).trans
      (hg₂ _ (hVU (hD z hz).1).2 _ (hD z hz).2).symm)

/-- **Existence of a witnessed value** at a point which is not good: a continuous orientation
near the point (`exists_isContOrOn`), turned to agree with `oG` at one good point of `D`, agrees
with `oG` on `D` (preconnected) and on its closure. -/
theorem wit_exists (hoS : IsContOrOn (orLocalTransport hX hbump hfT hsec) S oS)
    (hinv : InvOn E hF hsec S oS) (hext : ExtCond X S) {x : Obj} (hs : x ∈ X.PObj.smoothSet)
    (hbad : ¬ Good X S x) : ∃ ω, Wit E hF hsec S oS hX hbump hfT x hs ω := by
  classical
  let xs : X.PObj.SmoothLevel := ⟨x, hs⟩
  obtain ⟨U₀, ô₀, hô₀, -, hmem⟩ := exists_isContOrOn (orLocalTransport hX hbump hfT hsec)
    (⟨xs, (exists_two_orx hF.2 hs hsec).choose⟩ : OrSpace f hF.2)
  obtain ⟨V, hVo, hxV, hVU, D, hDc, hD, hcl⟩ := hext x hs hbad U₀ hô₀.1 hmem.1
  have hDne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hcl xs hxV
    rw [h, closure_empty] at this
    exact this
  obtain ⟨y₁, hy₁⟩ := hDne
  let ô : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hF.2 y hy :=
    if ô₀ (X.PObj.smoothVal y₁) (X.PObj.smoothVal_mem y₁) =
        oG E hF hsec S oS (X.PObj.smoothVal y₁) (X.PObj.smoothVal_mem y₁) then ô₀
    else flipOr hF hsec ô₀
  have hô : IsContOrOn (orLocalTransport hX hbump hfT hsec) V ô := by
    by_cases h : ô₀ (X.PObj.smoothVal y₁) (X.PObj.smoothVal_mem y₁) =
        oG E hF hsec S oS (X.PObj.smoothVal y₁) (X.PObj.smoothVal_mem y₁)
    · simp only [ô, if_pos h]; exact hô₀.mono_or hVo hVU
    · simp only [ô, if_neg h]; exact (IsContOrOn.flipOr hô₀).mono_or hVo hVU
  have hy₁' : ô (X.PObj.smoothVal y₁) (X.PObj.smoothVal_mem y₁) =
      oG E hF hsec S oS (X.PObj.smoothVal y₁) (X.PObj.smoothVal_mem y₁) := by
    by_cases h : ô₀ (X.PObj.smoothVal y₁) (X.PObj.smoothVal_mem y₁) =
        oG E hF hsec S oS (X.PObj.smoothVal y₁) (X.PObj.smoothVal_mem y₁)
    · simp only [ô, if_pos h]; exact h
    · simp only [ô, if_neg h]; exact (eq_flipOr_of_ne ô₀ _ (Ne.symm h)).symm
  let p : X.PObj.SmoothLevel → Prop := fun z =>
    ô (X.PObj.smoothVal z) (X.PObj.smoothVal_mem z) =
      oG E hF hsec S oS (X.PObj.smoothVal z) (X.PObj.smoothVal_mem z)
  have hpD : ∀ z ∈ D, p z := fun z hz =>
    prop_of_preconnected hDc p (fun y hy => eventually_iff_oG hoS hinv hô (hD y hy).1 (hD y hy).2)
      hy₁ hz hy₁'
  refine ⟨ô x hs, V, ô, hxV, hô, rfl, fun y hyV hys hG => ?_⟩
  let ys : X.PObj.SmoothLevel := ⟨y, hys⟩
  exact prop_of_mem_closure p (hcl ys hyV) (eventually_iff_oG hoS hinv hô (y := ys) hyV hG) hpD

variable (hX hbump hfT E hF hsec S oS) in
open Classical in
/-- **The extended orientation**: `oG` at the good points, the witnessed value at the others. -/
def oExt (x : Obj) (hs : x ∈ X.PObj.smoothSet) : Orx f hF.2 x hs :=
  if Good X S x then oG E hF hsec S oS x hs
  else if h : ∃ ω, Wit E hF hsec S oS hX hbump hfT x hs ω then h.choose
  else oG E hF hsec S oS x hs

theorem oExt_good {x : Obj} (hs : x ∈ X.PObj.smoothSet) (hG : Good X S x) :
    oExt E hF hsec S oS hX hbump hfT x hs = oG E hF hsec S oS x hs := by
  rw [oExt, if_pos hG]

theorem oExt_bad (hoS : IsContOrOn (orLocalTransport hX hbump hfT hsec) S oS)
    (hinv : InvOn E hF hsec S oS) (hext : ExtCond X S) {x : Obj} (hs : x ∈ X.PObj.smoothSet)
    (hbad : ¬ Good X S x) :
    Wit E hF hsec S oS hX hbump hfT x hs (oExt E hF hsec S oS hX hbump hfT x hs) := by
  have h := wit_exists hoS hinv hext hs hbad
  rw [oExt, if_neg hbad, dif_pos h]
  exact h.choose_spec

theorem oExt_eq_of_wit (hoS : IsContOrOn (orLocalTransport hX hbump hfT hsec) S oS)
    (hinv : InvOn E hF hsec S oS) (hext : ExtCond X S) {x : Obj} (hs : x ∈ X.PObj.smoothSet)
    (hbad : ¬ Good X S x) {ω : Orx f hF.2 x hs} (hω : Wit E hF hsec S oS hX hbump hfT x hs ω) :
    oExt E hF hsec S oS hX hbump hfT x hs = ω :=
  wit_unique hext hs hbad (oExt_bad hoS hinv hext hs hbad) hω

/-- On the open set of a witness, `oExt` is the witnessing orientation. -/
theorem oExt_eq_on_wit (hoS : IsContOrOn (orLocalTransport hX hbump hfT hsec) S oS)
    (hinv : InvOn E hF hsec S oS) (hext : ExtCond X S) {V : Set Obj}
    {ô : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hF.2 y hy}
    (hô : IsContOrOn (orLocalTransport hX hbump hfT hsec) V ô)
    (hg : ∀ y ∈ V, ∀ hy : y ∈ X.PObj.smoothSet, Good X S y → ô y hy = oG E hF hsec S oS y hy)
    {y : Obj} (hyV : y ∈ V) (hys : y ∈ X.PObj.smoothSet) :
    ô y hys = oExt E hF hsec S oS hX hbump hfT y hys := by
  by_cases hG : Good X S y
  · rw [oExt_good hys hG]; exact hg y hyV hys hG
  · exact (oExt_eq_of_wit hoS hinv hext hys hG ⟨V, ô, hyV, hô, rfl, hg⟩).symm

/-- **`oExt` is a continuous orientation over `X`.** -/
theorem isContOrOn_oExt (hoS : IsContOrOn (orLocalTransport hX hbump hfT hsec) S oS)
    (hinv : InvOn E hF hsec S oS) (hext : ExtCond X S) :
    IsContOrOn (orLocalTransport hX hbump hfT hsec) univ (oExt E hF hsec S oS hX hbump hfT) := by
  refine isContOrOn_of_local_or isOpen_univ fun x _ hs => ?_
  by_cases hG : Good X S x
  · obtain ⟨V, hxV, hVg, hV⟩ := exists_isContOrOn_oG hoS hinv hs hG
    exact ⟨V, hxV, hV.congr_or fun y hy hys => (oExt_good hys (hVg y hy)).symm⟩
  · obtain ⟨V, ô, hxV, hô, -, hg⟩ := oExt_bad hoS hinv hext hs hG
    exact ⟨V, hxV, hô.congr_or fun y hy hys => oExt_eq_on_wit hoS hinv hext hô hg hy hys⟩

/-- **`oExt` is invariant under the morphisms.** -/
theorem isOrInvariant_oExt (hoS : IsContOrOn (orLocalTransport hX hbump hfT hsec) S oS)
    (hinv : InvOn E hF hsec S oS) (hext : ExtCond X S) :
    E.IsOrInvariant hF hsec (oExt E hF hsec S oS hX hbump hfT) := by
  intro χ x x' hx hx' hs hs'
  by_cases hG : Good X S x
  · rw [oExt_good hs hG, oExt_good hs' (hG.tgt hx hx')]
    exact oG_orMor hinv hx hx' hs hs' hG
  · have hG' : ¬ Good X S x' := fun h => hG (h.src hx hx')
    obtain ⟨V, ô, hxV, hô, hωx, hg⟩ := oExt_bad hoS hinv hext hs hG
    obtain ⟨h1, h2, h3⟩ := E.theorem_12_5_3_push_hyp hF hsec hX hbump hfT χ hx hx' hs hs' hô
    refine (oExt_eq_of_wit hoS hinv hext hs' hG' ⟨_, _, h2 hxV, h1, h3.trans (by rw [hωx]),
      fun y hy hys hGy => ?_⟩).symm
    have hyT := (X.sheetAt χ).isScDiffeoOn_tgt.right_inv y hy.1
    have hzs : X.src ((X.sheetAt χ).tgtInv y) ∈ X.PObj.smoothSet := src_smooth hyT hys
    have hGz : Good X S (X.src ((X.sheetAt χ).tgtInv y)) := hGy.src rfl hyT
    refine (E.orMor_tgtInv_eq_pullOrx hF hsec χ hy.1 rfl hzs hys ô).symm.trans ?_
    rw [hg _ (show X.src ((X.sheetAt χ).tgtInv y) ∈ V from hy.2) hzs hGz]
    exact oG_orMor hinv rfl hyT hzs hys hGz

/-- **An invariant orientation over `X` extending `o_S`** (Definition 6.6.16 through Part I's
`IsContOrOn` over `univ`, and the invariance clause of Definition 12.5.4). -/
theorem exists_isContOrOn_isOrInvariant
    (hoS : IsContOrOn (orLocalTransport hX hbump hfT hsec) S oS)
    (hinv : InvOn E hF hsec S oS) (hext : ExtCond X S) :
    ∃ o : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hF.2 y hy,
      IsContOrOn (orLocalTransport hX hbump hfT hsec) univ o ∧ E.IsOrInvariant hF hsec o :=
  ⟨_, isContOrOn_oExt hoS hinv hext, isOrInvariant_oExt hoS hinv hext⟩

/-- **An invariant orientation in the sense of Definition 6.6.16 extending `o_S`.** -/
theorem exists_isSectionOrientation_isOrInvariant
    (hoS : IsContOrOn (orLocalTransport hX hbump hfT hsec) S oS)
    (hinv : InvOn E hF hsec S oS) (hext : ExtCond X S) :
    ∃ o : ∀ y (hy : y ∈ X.PObj.smoothSet), Orx f hfT.toIsScFredholmSection y hy,
      IsSectionOrientation f hfT.toIsScFredholmSection o ∧ E.IsOrInvariant hF hsec o := by
  obtain ⟨o, ho, hinv'⟩ := exists_isContOrOn_isOrInvariant hoS hinv hext
  refine ⟨o, (isSectionOrientation_iff_continuous hX hbump hfT hsec o).2 ?_, hinv'⟩
  let _ := orTopology (orLocalTransport hX hbump hfT hsec)
  have h := continuousOn_orSec ho
  rw [preimage_univ] at h
  exact continuousOn_univ.1 h

end Push

end OrExt

end GWMemoir
