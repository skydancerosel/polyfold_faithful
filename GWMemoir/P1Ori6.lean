import Polyfold.Chapter12.OrientationOrbitHomeo
import GWMemoir.P1OrChartCov

/-!
# Invariance of an orientation of a section functor from a dense set of good points

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 12.5.4 (p. 594: an orientation of
a section functor is continuous and invariant, `φ_* o_{s(φ)} = o_{t(φ)}`) and the last sentence of
Theorem 12.5.3 (p. 594: the isomorphism of a morphism carries continuous orientations to
continuous orientations); for the orientation of the Cauchy–Riemann section on the model of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` (Theorem 1.12 of the memoir).  Nothing here is special to `ℙ¹`.

For a strong bundle over an ep-groupoid `X`, an sc-Fredholm section functor `f` and a continuous
orientation `o` over `X` (Part I's `IsContOrOn`, for the transport of Theorem 6.6.13):

* `P1Ori6Good E hF hsec A o y`: every morphism `ψ : z → y` with `z ∈ A` carries `o_z` to `o_y`.
* **`p1ori6_inv_of_good`**: if `x` is the target of a morphism from `A` and `x`, `x'` are good,
  then `φ_* o_x = o_{x'}` for every `φ : x → x'` (`(φ ∘ ψ)_* = φ_* ∘ ψ_*`).
* `p1ori6_good_of_one`: under uniqueness, one morphism from `A` carrying `o` makes `y` good;
  **`p1ori6_good_of_preconnected`**: goodness propagates over a preconnected set of targets.
* `p1ori6_uniq`: if every morphism between two points of `A` is a unit, a morphism from `A` is
  determined by its target.
* **`p1ori6_good_iff`**, **`p1ori6_good_eventually`**: near a point `y` which is the target of a
  morphism `ψ` from an open `A` over which `o` is continuous, the targets of morphisms from `A`
  form a neighbourhood of `y` on which goodness is locally constant (on the target of the sheet
  of `ψ`, goodness is the agreement of `o` with the section carried by the isomorphism of `ψ`,
  `orMor_tgtInv_eq_pullOrx`; both are continuous, `theorem_12_5_3_push_hyp`).
* **`p1ori6_isOrInvariant`**: if `o` is continuous over `X` and `φ_* o_x = o_{x'}` for the
  morphisms whose source lies in a set `S` closed under isomorphism with `S ∩ X_∞` dense in `X_∞`,
  then `o` is invariant (the second clause of Definition 12.5.4): near `t(φ)` the carried section
  of `φ` and `o` agree at a point of `S`, hence at `t(φ)` (`IsContOrOn.eventually_iff`).
-/

set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold

universe u

section Good

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}
  (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)

/-- **`y` is good for `A`**: every morphism `ψ : z → y` between smooth objects with `z ∈ A`
carries `o_z` to `o_y`. -/
def P1Ori6Good (A : Set Obj) (o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs) (y : Obj) :
    Prop :=
  ∀ (ψ : Mor) {z : Obj} (hz : X.src ψ = z) (hy : X.tgt ψ = y) (hs : z ∈ X.PObj.smoothSet)
    (hs' : y ∈ X.PObj.smoothSet), z ∈ A → E.orMor hF hsec ψ hz hy hs hs' (o z hs) = o y hs'

omit [ParacompactSpace (pullbackSpace P X.src)] in
/-- The source of a morphism with smooth target is smooth. -/
theorem p1ori6_src_smooth {ψ : Mor} {y : Obj} (hy : X.tgt ψ = y) (hs : y ∈ X.PObj.smoothSet) :
    X.src ψ ∈ X.PObj.smoothSet :=
  (X.mem_smoothSet_src_iff ψ).2 ((X.mem_smoothSet_tgt_iff ψ).1 (hy ▸ hs))

/-- **Invariance between good points reached from `A`**: for `ψ : z → x` with `z ∈ A` and
`x`, `x'` good, `φ_* o_x = o_{x'}` for every `φ : x → x'`. -/
theorem p1ori6_inv_of_good {A : Set Obj} {o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs}
    (φ : Mor) {x x' : Obj} (hx : X.src φ = x) (hx' : X.tgt φ = x') (hs : x ∈ X.PObj.smoothSet)
    (hs' : x' ∈ X.PObj.smoothSet) (ψ : Mor) (hψA : X.src ψ ∈ A) (hψ : X.tgt ψ = x)
    (hgx : P1Ori6Good E hF hsec A o x) (hgx' : P1Ori6Good E hF hsec A o x') :
    E.orMor hF hsec φ hx hx' hs hs' (o x hs) = o x' hs' := by
  have hzs := p1ori6_src_smooth hψ hs
  have h1 := hgx ψ rfl hψ hzs hs hψA
  have h2 := hgx' (X.comp φ ψ) (EpStrongBundle.src_comp_eq rfl hψ hx)
    (EpStrongBundle.tgt_comp_eq hψ hx hx') hzs hs' hψA
  rw [← h1, ← h2, ← E.orMor_comp hF hsec rfl hψ hx hx' hzs hs hs']
  rfl

/-- **Goodness from one morphism**: when a morphism from `A` is determined by its target, `y` is
good as soon as one morphism `ψ : z → y` with `z ∈ A` carries `o_z` to `o_y`. -/
theorem p1ori6_good_of_one {A : Set Obj}
    (huniq : ∀ φ φ' : Mor, X.src φ ∈ A → X.src φ' ∈ A → X.tgt φ = X.tgt φ' → φ = φ')
    {o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs} (ψ : Mor) {y : Obj}
    (hψA : X.src ψ ∈ A) (hy : X.tgt ψ = y) (hs : X.src ψ ∈ X.PObj.smoothSet)
    (hs' : y ∈ X.PObj.smoothSet)
    (h : E.orMor hF hsec ψ rfl hy hs hs' (o (X.src ψ) hs) = o y hs') :
    P1Ori6Good E hF hsec A o y := by
  intro ψ' z hz hy' hzs _ hzA
  have e : ψ' = ψ := huniq ψ' ψ (hz ▸ hzA) hψA (hy'.trans hy.symm)
  subst e
  subst hz
  exact h

omit [ParacompactSpace (pullbackSpace P X.src)] in
/-- **A morphism from `A` is determined by its target** when every morphism between two points
of `A` is a unit. -/
theorem p1ori6_uniq {A : Set Obj}
    (hAA : ∀ σ : Mor, X.src σ ∈ A → X.tgt σ ∈ A → σ = X.unit (X.src σ))
    (φ φ' : Mor) (hφ : X.src φ ∈ A) (hφ' : X.src φ' ∈ A) (h : X.tgt φ = X.tgt φ') : φ = φ' := by
  have hc : X.src (X.inv φ') = X.tgt φ := (X.src_inv φ').trans h.symm
  have hsχ : X.src (X.comp (X.inv φ') φ) = X.src φ := X.src_comp _ _ hc
  have htχ : X.tgt (X.comp (X.inv φ') φ) = X.src φ' := (X.tgt_comp _ _ hc).trans (X.tgt_inv φ')
  have hu := hAA _ (hsχ ▸ hφ) (htχ ▸ hφ')
  rw [hsχ] at hu
  have he : X.src φ' = X.src φ := by
    rw [← htχ, hu, X.tgt_unit]
  have e1 : X.comp φ' (X.comp (X.inv φ') φ) = φ := by
    rw [← X.comp_assoc _ _ _ (X.tgt_inv φ').symm hc, X.comp_inv,
      GroupoidStr.unit_comp_of_eq (G := X.toGroupoidStr) h]
  rw [← e1, hu, GroupoidStr.comp_unit_of_eq (G := X.toGroupoidStr) he]

end Good

section Dense

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}
  (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)
  [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × Obj)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × Obj → Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace
    (pullbackProj P (Prod.snd : (Fin n → ℝ) × Obj → Obj))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × Obj) → (Fin n → ℝ) × Obj))]
  (hX : X.PObj.IsTame) (hbump : X.PObj.AdmitsBumpFunctions) (hfT : B.IsScFredholmSectionTame f)

/-- **Goodness on the target of a sheet**: for `y'` in the target of the sheet of `ψ` with
`ϕ(y') ∈ A`, `y'` is good iff `o_{y'}` is the value at `y'` of the section carried by the
isomorphism of `ψ` (the morphism from `A` to `y'` is `(t|sheet)⁻¹(y')`). -/
theorem p1ori6_good_iff {A : Set Obj}
    (huniq : ∀ φ φ' : Mor, X.src φ ∈ A → X.src φ' ∈ A → X.tgt φ = X.tgt φ' → φ = φ')
    (ψ : Mor) {y' : Obj} (hy' : y' ∈ (X.sheetAt ψ).tgtSet) (hA : (E.morIso ψ).ϕ y' ∈ A)
    (hs' : y' ∈ X.PObj.smoothSet) (o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs) :
    P1Ori6Good E hF hsec A o y' ↔
      (E.morIso ψ).pullOrx hF.2 hF.2 (E.eqOn_morIso_of_functor hF ψ) hsec hsec o y' hs' =
        o y' hs' := by
  have htτ : X.tgt ((X.sheetAt ψ).tgtInv y') = y' :=
    (X.sheetAt ψ).isScDiffeoOn_tgt.right_inv y' hy'
  have hzs := p1ori6_src_smooth htτ hs'
  rw [← E.orMor_tgtInv_eq_pullOrx hF hsec ψ hy' rfl hzs hs' o]
  constructor
  · intro h
    exact h _ rfl htτ hzs hs' hA
  · intro h ψ' z hz hy hs _ hzA
    have e : ψ' = (X.sheetAt ψ).tgtInv y' := huniq ψ' _ (hz ▸ hzA) hA (hy.trans htτ.symm)
    subst e
    subst hz
    exact h

/-- **Goodness is locally constant near a target of a morphism from `A`**: if `A` is open, `o`
is continuous over `A` and over an open `V ∋ y`, and `ψ : z → y` with `z ∈ A`, then near `y`
every point is in `V`, is the target of a morphism from `A`, and is good iff `y` is. -/
theorem p1ori6_good_eventually {A V : Set Obj}
    (huniq : ∀ φ φ' : Mor, X.src φ ∈ A → X.src φ' ∈ A → X.tgt φ = X.tgt φ' → φ = φ')
    {o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs}
    (hoA : IsContOrOn (orLocalTransport hX hbump hfT hsec) A o)
    (hoV : IsContOrOn (orLocalTransport hX hbump hfT hsec) V o)
    (ψ : Mor) (hψA : X.src ψ ∈ A) {y : X.PObj.SmoothLevel} (hψy : X.tgt ψ = X.PObj.smoothVal y)
    (hyV : X.PObj.smoothVal y ∈ V) :
    ∀ᶠ y' in 𝓝 y, X.PObj.smoothVal y' ∈ V ∧
      (∃ ψ' : Mor, X.src ψ' ∈ A ∧ X.tgt ψ' = X.PObj.smoothVal y') ∧
      (P1Ori6Good E hF hsec A o (X.PObj.smoothVal y') ↔
        P1Ori6Good E hF hsec A o (X.PObj.smoothVal y)) := by
  have hzs := p1ori6_src_smooth hψy (X.PObj.smoothVal_mem y)
  obtain ⟨hC, hmem, -⟩ := E.theorem_12_5_3_push_hyp hF hsec hX hbump hfT ψ rfl hψy hzs
    (X.PObj.smoothVal_mem y) hoA
  have hyC := hmem hψA
  filter_upwards [hC.eventually_iff hoV hyC hyV] with y' hy'
  obtain ⟨hy'C, hy'V, hiff⟩ := hy'
  refine ⟨hy'V, ⟨(X.sheetAt ψ).tgtInv (X.PObj.smoothVal y'), hy'C.2,
    (X.sheetAt ψ).isScDiffeoOn_tgt.right_inv _ hy'C.1⟩, ?_⟩
  rw [p1ori6_good_iff E hF hsec huniq ψ hy'C.1 hy'C.2 (X.PObj.smoothVal_mem y') o,
    p1ori6_good_iff E hF hsec huniq ψ hyC.1 hyC.2 (X.PObj.smoothVal_mem y) o]
  exact hiff

/-- **Invariance from a dense set** (the second clause of Definition 12.5.4): a continuous
orientation `o` over `X` with `φ_* o_x = o_{x'}` for the morphisms `φ : x → x'` with `x ∈ S`,
for a set `S` with `t(φ) ∈ S → s(φ) ∈ S` and `S ∩ X_∞` dense in `X_∞`, is invariant under every
morphism. -/
theorem p1ori6_isOrInvariant {o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs}
    (ho : IsContOrOn (orLocalTransport hX hbump hfT hsec) univ o) (S : Set Obj)
    (hsat : ∀ φ : Mor, X.tgt φ ∈ S → X.src φ ∈ S)
    (hS : Dense {y : X.PObj.SmoothLevel | X.PObj.smoothVal y ∈ S})
    (hinv : ∀ (φ : Mor) {x x' : Obj} (hx : X.src φ = x) (hx' : X.tgt φ = x')
      (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet), x ∈ S →
        E.orMor hF hsec φ hx hx' hs hs' (o x hs) = o x' hs') :
    E.IsOrInvariant hF hsec o := by
  intro φ x x' hx hx' hs hs'
  obtain ⟨hC, hmem, hval⟩ := E.theorem_12_5_3_push_hyp hF hsec hX hbump hfT φ hx hx' hs hs' ho
  have hev := hC.eventually_iff ho (x := X.PObj.smoothMk x' hs') (hmem (mem_univ x)) (mem_univ _)
  obtain ⟨y, ⟨hyC, -, hiff⟩, hyS⟩ :=
    (hev.and_frequently (mem_closure_iff_frequently.1 (hS (X.PObj.smoothMk x' hs')))).exists
  have htτ : X.tgt ((X.sheetAt φ).tgtInv (X.PObj.smoothVal y)) = X.PObj.smoothVal y :=
    (X.sheetAt φ).isScDiffeoOn_tgt.right_inv _ hyC.1
  have hzs := p1ori6_src_smooth htτ (X.PObj.smoothVal_mem y)
  have hy : (E.morIso φ).pullOrx hF.2 hF.2 (E.eqOn_morIso_of_functor hF φ) hsec hsec o
      (X.PObj.smoothVal y) (X.PObj.smoothVal_mem y) = o _ (X.PObj.smoothVal_mem y) := by
    rw [← E.orMor_tgtInv_eq_pullOrx hF hsec φ hyC.1 rfl hzs (X.PObj.smoothVal_mem y) o]
    exact hinv _ rfl htτ hzs _ (hsat _ (by rw [htτ]; exact hyS))
  rw [← hval]
  exact hiff.1 hy

/-- **Goodness propagates over a preconnected set** of targets of morphisms from `A` inside an
open `V` over which `o` is continuous. -/
theorem p1ori6_good_of_preconnected {A V : Set Obj}
    (huniq : ∀ φ φ' : Mor, X.src φ ∈ A → X.src φ' ∈ A → X.tgt φ = X.tgt φ' → φ = φ')
    {o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs}
    (hoA : IsContOrOn (orLocalTransport hX hbump hfT hsec) A o)
    (hoV : IsContOrOn (orLocalTransport hX hbump hfT hsec) V o) {Q : Set X.PObj.SmoothLevel}
    (hQ : IsPreconnected Q) (hQV : ∀ y ∈ Q, X.PObj.smoothVal y ∈ V)
    (hQA : ∀ y ∈ Q, ∃ ψ : Mor, X.src ψ ∈ A ∧ X.tgt ψ = X.PObj.smoothVal y)
    {y₀ y₁ : X.PObj.SmoothLevel} (h₀ : y₀ ∈ Q) (h₁ : y₁ ∈ Q)
    (hg : P1Ori6Good E hF hsec A o (X.PObj.smoothVal y₀)) :
    P1Ori6Good E hF hsec A o (X.PObj.smoothVal y₁) :=
  OrCov.prop_of_preconnected' hQ (fun y => P1Ori6Good E hF hsec A o (X.PObj.smoothVal y))
    (fun y hy => by
      obtain ⟨ψ, hψA, hψ⟩ := hQA y hy
      exact (p1ori6_good_eventually E hF hsec hX hbump hfT huniq hoA hoV ψ hψA hψ
        (hQV y hy)).mono fun _ h => h.2.2) h₀ h₁ hg

end Dense

end GWMemoir
