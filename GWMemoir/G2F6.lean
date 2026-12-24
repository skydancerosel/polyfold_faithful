import GWMemoir.P1Zb18
import GWMemoir.P1Hp1

/-!
# Orientations defined by readings in a standard chart

2021 book, Definitions 6.6.16, 12.5.4, Theorem 12.5.3.

Let `f₀` be a tame sc-Fredholm section of a strong bundle `B₀` with an orientation `o₀`.  A section
`f` of `B → X` is read through a family `RR` of local bundle isomorphisms `R : B|U ≅ B₀|U'` which
carry `f` to `f₀`.

* `G2fAt`: `o(q) = R^* o₀(R q)` for all readings `R` at `q`.
* **`g2f_abs_exists`**: if all readings at a point give the same orientation and there are readings
  at the points of a set with thin complement, there is exactly one orientation of `f` with this
  property on that set.
* **`g2f_abs_at`**: it then has the property at every point at which there is a reading.
* **`g2f_abs_nat`**: a local isomorphism `L` between two such bundles which carries readings to
  readings carries the orientations to each other.
* `g2f_abs_agree`: two readings `R₁`, `R₂` agree when `R₂ ∘ R₁⁻¹` preserves `o₀`.
-/

set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongBundle Polyfold.StrongBundle.LocalIso

universe u v u' v' u₀ v₀

section Abs

variable {X₀ : Type u₀} [TopologicalSpace X₀] [T2Space X₀] [ParacompactSpace X₀] {P₀ : MPolyfold X₀}
  {Y₀ : Type v₀} [TopologicalSpace Y₀] [T2Space Y₀] [ParacompactSpace Y₀] {p₀ : Y₀ → X₀}
  [∀ x, AddCommGroup (p₀ ⁻¹' {x})] [∀ x, Module ℝ (p₀ ⁻¹' {x})] {B₀ : StrongBundle P₀ p₀}
  {f₀ : X₀ → Y₀}
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}
  {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {f' : X' → Y'}

/-! ## 1. Two readings -/

/-- **Two readings `R₁`, `R₂` give the same orientation at `q`** when `R₂ ∘ R₁⁻¹` preserves `o₀`
at `R₁(q)`. -/
theorem g2f_abs_agree (hf₀ : B₀.IsScFredholmSection f₀) (hf : B.IsScFredholmSection f)
    (hs₀ : B₀.HasScPlusSectionsThrough) (hs : B.HasScPlusSectionsThrough)
    (hS₀ : IsSection p₀ f₀)
    {o₀ : ∀ x (hx : x ∈ P₀.smoothSet), Orx f₀ hf₀ x hx} {U V : Set X} {U' V' : Set X₀}
    {R₁ : LocalIso B B₀ U U'} {R₂ : LocalIso B B₀ V V'} (h₁ : EqOn f (R₁.Ψ ∘ f₀ ∘ R₁.ϕ) U)
    (h₂ : EqOn f (R₂.Ψ ∘ f₀ ∘ R₂.ϕ) V) {q : X} (hq : q ∈ U) (hq' : q ∈ V) (hqs : q ∈ PX.smoothSet)
    (hN : ∀ (he : EqOn f₀ ((R₁.symm.trans R₂).Ψ ∘ f₀ ∘ (R₁.symm.trans R₂).ϕ)
        (U' ∩ R₁.symm.ϕ ⁻¹' V)) (a : X₀) (ha : a ∈ U' ∩ R₁.symm.ϕ ⁻¹' V)
        (has : a ∈ P₀.smoothSet), (R₁.symm.trans R₂).orxVia hf₀ hf₀ he hs₀ hs₀ ha has
          (o₀ _ (((R₁.symm.trans R₂).mem_smoothSet_iff ha).1 has)) = o₀ a has) :
    R₁.orxVia hf hf₀ h₁ hs hs₀ hq hqs (o₀ _ ((R₁.mem_smoothSet_iff hq).1 hqs)) =
      R₂.orxVia hf hf₀ h₂ hs hs₀ hq' hqs (o₀ _ ((R₂.mem_smoothSet_iff hq').1 hqs)) := by
  have he : EqOn f₀ ((R₁.symm.trans R₂).Ψ ∘ f₀ ∘ (R₁.symm.trans R₂).ϕ)
      (U' ∩ R₁.symm.ϕ ⁻¹' V) := fun a ha => by
    refine (R₁.eqOn_symm hS₀ h₁ ha.1).trans ?_
    exact congrArg R₁.Φ (h₂ ha.2)
  have hg : R₁.g (R₁.ϕ q) = q := R₁.base.left_inv q hq
  have ha : R₁.ϕ q ∈ U' ∩ R₁.symm.ϕ ⁻¹' V := ⟨R₁.base.mapsTo hq, by
    change R₁.g (R₁.ϕ q) ∈ V
    rw [hg]; exact hq'⟩
  have hx : (R₁.symm.trans R₂).ϕ (R₁.ϕ q) = R₂.ϕ q := congrArg R₂.ϕ hg
  have has := (R₁.mem_smoothSet_iff hq).1 hqs
  have key : ∀ (x : X₀) (hxs : x ∈ P₀.smoothSet) (h : (R₁.symm.trans R₂).ϕ (R₁.ϕ q) = x),
      (R₁.symm.trans R₂).orxViaAt hf₀ hf₀ he hs₀ hs₀ ha has h (o₀ x hxs) = o₀ _ has := by
    intro x hxs h
    subst h
    exact hN he _ ha has
  have ht := orxViaAt_triangle (L := R₁.symm.trans R₂) (L₂ := R₁) (N := R₂) hf hf₀ hf₀ he h₁ h₂
    hs hs₀ hs₀ hq hq' hqs rfl ha hx rfl ⟨U, R₁.isOpen_U, hq,
      fun y hy => congrArg R₂.ϕ (R₁.base.left_inv y hy),
      fun w hw => congrArg R₂.Φ (R₁.zero.left_inv w hw)⟩
  have h3 := DFunLike.congr_fun ht (o₀ _ ((R₂.mem_smoothSet_iff hq').1 hqs))
  rw [← orxViaAt_rfl, ← orxViaAt_rfl, ← h3]
  refine (congrArg (R₁.orxViaAt hf hf₀ h₁ hs hs₀ hq hqs rfl) ?_).symm
  exact key _ _ hx

/-! ## 2. The orientation -/

variable (hX : PX.IsTame) (hb : PX.AdmitsBumpFunctions) (hf : B.IsScFredholmSectionTame f)
  (hX' : PX'.IsTame) (hb' : PX'.AdmitsBumpFunctions) (hf' : B'.IsScFredholmSectionTame f')
  (hX₀ : P₀.IsTame) (hb₀ : P₀.AdmitsBumpFunctions) (hf₀ : B₀.IsScFredholmSectionTame f₀)
  (o₀ : ∀ x (hx : x ∈ P₀.smoothSet), Orx f₀ hf₀.toIsScFredholmSection x hx)
  (RR : ∀ (U : Set X) (U' : Set X₀), LocalIso B B₀ U U' → Prop)
  (RR' : ∀ (U : Set X') (U' : Set X₀), LocalIso B' B₀ U U' → Prop)

/-- The orientation of `f` at `q` through the reading `R`: `R^* o₀(R q)`. -/
def g2fPull {U : Set X} {U' : Set X₀} (R : LocalIso B B₀ U U') (h : EqOn f (R.Ψ ∘ f₀ ∘ R.ϕ) U)
    {q : X} (hq : q ∈ U) (hs : q ∈ PX.smoothSet) : Orx f hf.toIsScFredholmSection q hs :=
  R.orxVia hf.toIsScFredholmSection hf₀.toIsScFredholmSection h hb.hasScPlusSectionsThrough
    hb₀.hasScPlusSectionsThrough hq hs (o₀ _ ((R.mem_smoothSet_iff hq).1 hs))

/-- **`o(q) = R^* o₀(R q)`** for every reading `R` at `q`. -/
def G2fAt (o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection x hx) (q : X) : Prop :=
  ∀ (hs : q ∈ PX.smoothSet) (U : Set X) (U' : Set X₀) (R : LocalIso B B₀ U U') (_ : RR U U' R)
    (h : EqOn f (R.Ψ ∘ f₀ ∘ R.ϕ) U) (hq : q ∈ U), o q hs = g2fPull hb hf hb₀ hf₀ o₀ R h hq hs

/-- All readings at a point give the same orientation. -/
def G2fIndep : Prop :=
  ∀ (q : X) (hs : q ∈ PX.smoothSet) (U : Set X) (U' : Set X₀) (R : LocalIso B B₀ U U')
    (V : Set X) (V' : Set X₀) (Q : LocalIso B B₀ V V'), RR U U' R → RR V V' Q →
    ∀ (h : EqOn f (R.Ψ ∘ f₀ ∘ R.ϕ) U) (h' : EqOn f (Q.Ψ ∘ f₀ ∘ Q.ϕ) V) (hq : q ∈ U) (hq' : q ∈ V),
      g2fPull hb hf hb₀ hf₀ o₀ R h hq hs = g2fPull hb hf hb₀ hf₀ o₀ Q h' hq' hs

variable {hX hb hf hX' hb' hf' hX₀ hb₀ hf₀ o₀ RR RR'}

include hX hX₀ in
theorem g2fPull_cont (ho₀ : P1onIsSectionOr hf₀ o₀) {U : Set X} {U' : Set X₀}
    (R : LocalIso B B₀ U U') (h : EqOn f (R.Ψ ∘ f₀ ∘ R.ϕ) U) :
    ∃ o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection x hx,
      IsContOrOn (p1onL hX hb hf) U o ∧ ∀ q (hq : q ∈ U) (hs : q ∈ PX.smoothSet),
        o q hs = g2fPull hb hf hb₀ hf₀ o₀ R h hq hs :=
  ⟨_, p1on_isContOrOn_pullOrx hX hb hf hX₀ hb₀ hf₀ R h ho₀, fun _ hq _ => dif_pos hq⟩

include hX hX₀ in
/-- **`o = R^* o₀` at every point with a reading**, if this holds on a set with thin
complement. -/
theorem g2f_abs_at (ho₀ : P1onIsSectionOr hf₀ o₀) {T : Set X} (hT : P1ohThin T)
    {o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection x hx}
    (ho : P1onIsSectionOr hf o) (hoT : ∀ q ∈ T, G2fAt hb hf hb₀ hf₀ o₀ RR o q) (q : X) :
    G2fAt hb hf hb₀ hf₀ o₀ RR o q := by
  intro hs U U' R hR h hq
  obtain ⟨o', c', e'⟩ := g2fPull_cont (hX := hX) (hb := hb) (hf := hf) (hX₀ := hX₀) (hb₀ := hb₀)
    ho₀ R h
  have c := (p1on_isSectionOr_iff hX hb hf o).1 ho
  obtain ⟨C, hCo, hqC, hCU, hCc⟩ := (p1ohThin_univ PX).conn q U R.isOpen_U hq
  rw [inter_univ] at hCc
  obtain ⟨z, hz⟩ := p1oh_exists_smooth (PX := PX) (hCo.inter hT.isOpen)
    (hT.dense.inter_open_nonempty C hCo ⟨q, hqC⟩)
  rw [← e' q hq hs]
  refine p1oh_or_eq_of_eq _ c c' hCo hCc (subset_univ _) hCU hz.1 hqC (PX.smoothVal_mem z) hs ?_
  rw [e' _ (hCU hz.1)]
  exact hoT _ hz.2 _ _ _ R hR h _

include hX hX₀ in
/-- **The orientation defined by the readings.** -/
theorem g2f_abs_exists (ho₀ : P1onIsSectionOr hf₀ o₀) {T : Set X} (hT : P1ohThin T)
    (hE : ∀ U U' (R : LocalIso B B₀ U U'), RR U U' R → EqOn f (R.Ψ ∘ f₀ ∘ R.ϕ) U)
    (hI : G2fIndep hb hf hb₀ hf₀ o₀ RR)
    (hTe : ∀ q ∈ T, ∃ (U : Set X) (U' : Set X₀) (R : LocalIso B B₀ U U'), q ∈ U ∧ RR U U' R) :
    ∃! o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection x hx,
      P1onIsSectionOr hf o ∧ ∀ q ∈ T, G2fAt hb hf hb₀ hf₀ o₀ RR o q := by
  classical
  let oT : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection x hx := fun q hs =>
    if h : ∃ (U : Set X) (U' : Set X₀) (R : LocalIso B B₀ U U'), q ∈ U ∧ RR U U' R then
      g2fPull hb hf hb₀ hf₀ o₀ h.choose_spec.choose_spec.choose
        (hE _ _ _ h.choose_spec.choose_spec.choose_spec.2)
        h.choose_spec.choose_spec.choose_spec.1 hs
    else (exists_two_orx hf.toIsScFredholmSection hs hb.hasScPlusSectionsThrough).choose
  have hoT : ∀ q, G2fAt hb hf hb₀ hf₀ o₀ RR oT q := fun q hs U U' R hR h hq => by
    have hex : ∃ (U : Set X) (U' : Set X₀) (R : LocalIso B B₀ U U'), q ∈ U ∧ RR U U' R :=
      ⟨U, U', R, hq, hR⟩
    refine (dif_pos hex).trans ?_
    exact hI q hs _ _ _ _ _ _ hex.choose_spec.choose_spec.choose_spec.2 hR _ _ _ _
  have cT : IsContOrOn (p1onL hX hb hf) T oT := isContOrOn_of_local_or hT.isOpen fun x hx _ => by
    obtain ⟨U, U', R, hxU, hR⟩ := hTe x hx
    obtain ⟨o', c', e'⟩ := g2fPull_cont (hX := hX) (hb := hb) (hf := hf) (hX₀ := hX₀) (hb₀ := hb₀)
      ho₀ R (hE _ _ _ hR)
    exact ⟨U, hxU, c'.congr_or fun y hy hs => (e' y hy hs).trans
      (hoT y hs _ _ R hR (hE _ _ _ hR) hy).symm⟩
  obtain ⟨o, co, eo⟩ := p1oh_extend (p1onL hX hb hf) hT (p1on_twoPointed hb hf) cT
  refine ⟨o, ⟨(p1on_isSectionOr_iff hX hb hf o).2 co, fun q hq hs U U' R hR h hqU => ?_⟩,
    fun o' ho' => ?_⟩
  · rw [eo q hq hs]
    exact hoT q hs U U' R hR h hqU
  · refine p1zb_or_eq_of_thin hX hb hf hT ho'.1 ((p1on_isSectionOr_iff hX hb hf o).2 co)
      fun q hq hs => ?_
    obtain ⟨U, U', R, hqU, hR⟩ := hTe q hq
    rw [eo q hq hs, hoT q hs _ _ R hR (hE _ _ _ hR) hqU, ho'.2 q hq hs _ _ R hR (hE _ _ _ hR) hqU]

/-! ## 3. Naturality -/

include hX hX' hX₀ in
/-- **A local isomorphism which carries readings to readings carries the orientations to each
other.** -/
theorem g2f_abs_nat {T : Set X} (hT : P1ohThin T)
    (hE : ∀ U U' (R : LocalIso B B₀ U U'), RR U U' R → EqOn f (R.Ψ ∘ f₀ ∘ R.ϕ) U)
    (hE' : ∀ U U' (R : LocalIso B' B₀ U U'), RR' U U' R → EqOn f' (R.Ψ ∘ f₀ ∘ R.ϕ) U)
    (hTe : ∀ q ∈ T, ∃ (U : Set X) (U' : Set X₀) (R : LocalIso B B₀ U U'), q ∈ U ∧ RR U U' R)
    {o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection x hx}
    {o' : ∀ x (hx : x ∈ PX'.smoothSet), Orx f' hf'.toIsScFredholmSection x hx}
    (ho : P1onIsSectionOr hf o) (hoT : ∀ q ∈ T, G2fAt hb hf hb₀ hf₀ o₀ RR o q)
    (ho' : P1onIsSectionOr hf' o') (hoA : ∀ q, G2fAt hb' hf' hb₀ hf₀ o₀ RR' o' q) {V : Set X}
    {V' : Set X'} (L : LocalIso B B' V V') (hL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) V)
    (hLR : ∀ U U' (R : LocalIso B B₀ U U'), RR U U' R → RR' _ _ (L.symm.trans R))
    (q : X) (hq : q ∈ V) (hs : q ∈ PX.smoothSet) (q' : X') (hs' : q' ∈ PX'.smoothSet)
    (h : L.ϕ q = q') :
    o q hs = L.orxViaAt hf.toIsScFredholmSection hf'.toIsScFredholmSection hL
      hb.hasScPlusSectionsThrough hb'.hasScPlusSectionsThrough hq hs h (o' q' hs') := by
  subst h
  have c := (p1on_isSectionOr_iff hX hb hf o).1 ho
  have c' := p1on_isContOrOn_pullOrx hX hb hf hX' hb' hf' L hL ho'
  have e' : ∀ x (hx : x ∈ V) hxs, L.pullOrx hf.toIsScFredholmSection hf'.toIsScFredholmSection hL
      hb.hasScPlusSectionsThrough hb'.hasScPlusSectionsThrough o' x hxs =
      L.orxVia hf.toIsScFredholmSection hf'.toIsScFredholmSection hL hb.hasScPlusSectionsThrough
        hb'.hasScPlusSectionsThrough hx hxs (o' (L.ϕ x) ((L.mem_smoothSet_iff hx).1 hxs)) :=
    fun x hx hxs => dif_pos hx
  rw [orxViaAt_rfl, ← e' q hq hs]
  obtain ⟨C, hCo, hqC, hCV, hCc⟩ := (p1ohThin_univ PX).conn q V L.isOpen_U hq
  rw [inter_univ] at hCc
  obtain ⟨z₁, hz⟩ := p1oh_exists_smooth (PX := PX) (hCo.inter hT.isOpen)
    (hT.dense.inter_open_nonempty C hCo ⟨q, hqC⟩)
  have hzs := PX.smoothVal_mem z₁
  revert hz hzs
  generalize PX.smoothVal z₁ = z
  intro hz hzs
  refine p1oh_or_eq_of_eq _ c c' hCo hCc (subset_univ _) hCV hz.1 hqC hzs hs ?_
  have hzV := hCV hz.1
  obtain ⟨U, U', R, hzU, hR⟩ := hTe z hz.2
  have hR' := hLR _ _ R hR
  have hg : L.g (L.ϕ z) = z := L.base.left_inv z hzV
  have hz' : L.ϕ z ∈ V' ∩ L.symm.ϕ ⁻¹' U := ⟨L.base.mapsTo hzV, by
    change L.g (L.ϕ z) ∈ U
    rw [hg]; exact hzU⟩
  have hzs' := (L.mem_smoothSet_iff hzV).1 hzs
  rw [e' z hzV hzs, hoT z hz.2 hzs _ _ R hR (hE _ _ _ hR) hzU,
    hoA (L.ϕ z) hzs' _ _ (L.symm.trans R) hR' (hE' _ _ _ hR') hz']
  have hx : (L.symm.trans R).ϕ (L.ϕ z) = R.ϕ z := congrArg R.ϕ hg
  have ht := orxViaAt_triangle (L := L.symm.trans R) (L₂ := L) (N := R) hf.toIsScFredholmSection
    hf'.toIsScFredholmSection hf₀.toIsScFredholmSection (hE' _ _ _ hR') hL (hE _ _ _ hR)
    hb.hasScPlusSectionsThrough hb'.hasScPlusSectionsThrough hb₀.hasScPlusSectionsThrough
    hzV hzU hzs rfl hz' hx rfl ⟨V, L.isOpen_U, hzV,
      fun y hy => congrArg R.ϕ (L.base.left_inv y hy),
      fun w hw => congrArg R.Φ (L.zero.left_inv w hw)⟩
  have h3 := DFunLike.congr_fun ht (o₀ _ ((R.mem_smoothSet_iff hzU).1 hzs))
  refine h3.symm.trans (congrArg (L.orxVia hf.toIsScFredholmSection hf'.toIsScFredholmSection hL
    hb.hasScPlusSectionsThrough hb'.hasScPlusSectionsThrough hzV hzs) ?_)
  have key : ∀ (x : X₀) (hxs : x ∈ P₀.smoothSet) (h : (L.symm.trans R).ϕ (L.ϕ z) = x),
      (L.symm.trans R).orxViaAt hf'.toIsScFredholmSection hf₀.toIsScFredholmSection
        (hE' _ _ _ hR') hb'.hasScPlusSectionsThrough hb₀.hasScPlusSectionsThrough hz' hzs' h
          (o₀ x hxs) = g2fPull hb' hf' hb₀ hf₀ o₀ (L.symm.trans R) (hE' _ _ _ hR') hz' hzs' := by
    intro x hxs h
    subst h
    rfl
  exact key _ _ hx

end Abs

end GWMemoir
