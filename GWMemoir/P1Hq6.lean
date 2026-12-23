import GWMemoir.P1Hq5
import GWMemoir.P1Hp9

/-!
# Two models over charts with forms agree near the solutions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `p1hq_local_match`: two oriented sections with charts which are comparable, near a point of the
  charts;
* `P1hqCh`: a model with charts which are bundle charts with forms, with the natural orientation;
* **`p1hq_match`**: two such models agree near the solutions (`P1hqMatch`) if each solution of one
  is isomorphic to an object of the other and the charts are comparable at isomorphic solutions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. Comparable charts of two oriented sections -/

section Local

universe u v u' v' u₁ v₁ u₂ v₂

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}
  {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {f' : X' → Y'}
  {X₁ : Type u₁} [TopologicalSpace X₁] [T2Space X₁] [ParacompactSpace X₁] {PX₁ : MPolyfold X₁}
  {Y₁ : Type v₁} [TopologicalSpace Y₁] [T2Space Y₁] [ParacompactSpace Y₁] {P₁ : Y₁ → X₁}
  [∀ x, AddCommGroup (P₁ ⁻¹' {x})] [∀ x, Module ℝ (P₁ ⁻¹' {x})] {B₁ : StrongBundle PX₁ P₁}
  {f₁ : X₁ → Y₁} {U₁ : Set X₁}
  {X₂ : Type u₂} [TopologicalSpace X₂] [T2Space X₂] [ParacompactSpace X₂] {PX₂ : MPolyfold X₂}
  {Y₂ : Type v₂} [TopologicalSpace Y₂] [T2Space Y₂] [ParacompactSpace Y₂] {P₂ : Y₂ → X₂}
  [∀ x, AddCommGroup (P₂ ⁻¹' {x})] [∀ x, Module ℝ (P₂ ⁻¹' {x})] {B₂ : StrongBundle PX₂ P₂}
  {f₂ : X₂ → Y₂} {U₂ : Set X₂}

/-- The composite of two local isomorphisms carries the section to the section. -/
theorem p1hq_trans_eqOn {V : Set X} {V' : Set X'} {Λ : StrongBundle.LocalIso B B' V V'}
    {W : Set X'} {Λ₂ : StrongBundle.LocalIso B' B₂ W U₂} (h : EqOn f (Λ.Ψ ∘ f' ∘ Λ.ϕ) V)
    (h₂ : EqOn f' (Λ₂.Ψ ∘ f₂ ∘ Λ₂.ϕ) W) :
    EqOn f ((Λ.trans Λ₂).Ψ ∘ f₂ ∘ (Λ.trans Λ₂).ϕ) (V ∩ Λ.ϕ ⁻¹' W) := fun _ hx =>
  (h hx.1).trans (congrArg Λ.Ψ (h₂ hx.2))

/-- **The composite of a comparison of two charts with their embeddings** near a point of the
charts: it carries the section to the section and the orientation to the orientation. -/
theorem p1hq_local_match (Λ₁ : StrongBundle.LocalIso B B₁ univ U₁)
    (Λ₂ : StrongBundle.LocalIso B' B₂ univ U₂) {V : Set X} {V' : Set X'}
    (Λ : StrongBundle.LocalIso B B' V V')
    (hf : B.IsScFredholmSection f) (hf' : B'.IsScFredholmSection f')
    (hf₁ : B₁.IsScFredholmSection f₁) (hf₂ : B₂.IsScFredholmSection f₂)
    (h₁ : EqOn f (Λ₁.Ψ ∘ f₁ ∘ Λ₁.ϕ) univ) (h₁' : EqOn f₁ (Λ₁.symm.Ψ ∘ f ∘ Λ₁.symm.ϕ) U₁)
    (h₂ : EqOn f' (Λ₂.Ψ ∘ f₂ ∘ Λ₂.ϕ) univ) (h : EqOn f (Λ.Ψ ∘ f' ∘ Λ.ϕ) V)
    (hsec : B.HasScPlusSectionsThrough) (hsec' : B'.HasScPlusSectionsThrough)
    (hsec₁ : B₁.HasScPlusSectionsThrough) (hsec₂ : B₂.HasScPlusSectionsThrough)
    {o : ∀ x (hs : x ∈ PX.smoothSet), Orx f hf x hs}
    {o' : ∀ x (hs : x ∈ PX'.smoothSet), Orx f' hf' x hs}
    {o₁ : ∀ x (hs : x ∈ PX₁.smoothSet), Orx f₁ hf₁ x hs}
    {o₂ : ∀ x (hs : x ∈ PX₂.smoothSet), Orx f₂ hf₂ x hs}
    (c₁ : ∀ x hx, p1zbRes Λ₁ hf hf₁ h₁ hsec hsec₁ o₁ x hx = o x hx)
    (c₂ : ∀ x hx, p1zbRes Λ₂ hf' hf₂ h₂ hsec' hsec₂ o₂ x hx = o' x hx) {x : X} (hx : x ∈ V)
    (hc : ∀ hs, o x hs = Λ.orxVia hf hf' h hsec hsec' hx hs
      (o' (Λ.ϕ x) ((Λ.mem_smoothSet_iff hx).1 hs))) :
    ∃ (U : Set X₁) (U' : Set X₂) (M : StrongBundle.LocalIso B₁ B₂ U U') (hy : Λ₁.ϕ x ∈ U)
      (hM : EqOn f₁ (M.Ψ ∘ f₂ ∘ M.ϕ) U), M.ϕ (Λ₁.ϕ x) = Λ₂.ϕ (Λ.ϕ x) ∧
      (∀ z ∈ U, ∃ w ∈ V, Λ₁.ϕ w = z ∧ M.ϕ z = Λ₂.ϕ (Λ.ϕ w)) ∧
      ∀ hs : Λ₁.ϕ x ∈ PX₁.smoothSet, o₁ (Λ₁.ϕ x) hs = M.orxVia hf₁ hf₂ hM hsec₁ hsec₂ hy hs
        (o₂ (M.ϕ (Λ₁.ϕ x)) ((M.mem_smoothSet_iff hy).1 hs)) := by
  have hg : Λ₁.symm.ϕ (Λ₁.ϕ x) = x := Λ₁.base.left_inv x (mem_univ x)
  set Q := Λ.trans Λ₂ with hQ
  have hhQ : EqOn f (Q.Ψ ∘ f₂ ∘ Q.ϕ) (V ∩ Λ.ϕ ⁻¹' univ) := p1hq_trans_eqOn h h₂
  have hxQ : x ∈ V ∩ Λ.ϕ ⁻¹' univ := ⟨hx, mem_univ _⟩
  have hhM : EqOn f₁ ((Λ₁.symm.trans Q).Ψ ∘ f₂ ∘ (Λ₁.symm.trans Q).ϕ)
      (U₁ ∩ Λ₁.symm.ϕ ⁻¹' (V ∩ Λ.ϕ ⁻¹' univ)) := p1hq_trans_eqOn h₁' hhQ
  have hyU : Λ₁.ϕ x ∈ U₁ := Λ₁.base.mapsTo (mem_univ x)
  have hy : Λ₁.ϕ x ∈ U₁ ∩ Λ₁.symm.ϕ ⁻¹' (V ∩ Λ.ϕ ⁻¹' univ) :=
    ⟨hyU, (congrArg (· ∈ V ∩ Λ.ϕ ⁻¹' univ) hg).mpr hxQ⟩
  have hx2 : (Λ₁.symm.trans Q).ϕ (Λ₁.ϕ x) = Λ₂.ϕ (Λ.ϕ x) := congrArg Q.ϕ hg
  refine ⟨_, _, Λ₁.symm.trans Q, hy, hhM, hx2, fun z hz => ⟨Λ₁.symm.ϕ z, hz.2.1,
    Λ₁.base.right_inv z hz.1, rfl⟩, fun hs => ?_⟩
  have hxs : x ∈ PX.smoothSet := (Λ₁.mem_smoothSet_iff (mem_univ x)).2 hs
  have hxs' : Λ.ϕ x ∈ PX'.smoothSet := (Λ.mem_smoothSet_iff hx).1 hxs
  have hys' : Λ₂.ϕ (Λ.ϕ x) ∈ PX₂.smoothSet := (Λ₂.mem_smoothSet_iff (mem_univ _)).1 hxs'
  -- the comparison followed by the second embedding
  have t1 := StrongBundle.LocalIso.orxViaAt_triangle (L := Λ₂) (L₂ := Λ) (N := Q) hf hf' hf₂ h₂ h
    hhQ hsec hsec' hsec₂ hx hxQ hxs rfl (mem_univ (Λ.ϕ x)) rfl rfl
    ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl, fun _ _ => rfl⟩
  have e1 : o x hxs = Q.orxViaAt hf hf₂ hhQ hsec hsec₂ hxQ hxs rfl (o₂ _ hys') := by
    refine Eq.trans ?_ (congrArg (fun e => e (o₂ _ hys')) t1)
    refine (hc hxs).trans ?_
    exact congrArg (Λ.orxVia hf hf' h hsec hsec' hx hxs) (c₂ _ hxs').symm
  -- the inverse of the first embedding followed by it
  have t2 := StrongBundle.LocalIso.orxViaAt_triangle (L := Q) (L₂ := Λ₁.symm)
    (N := Λ₁.symm.trans Q) hf₁ hf hf₂ hhQ h₁' hhM hsec₁ hsec hsec₂ hyU hy hs hg hxQ rfl hx2
    ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl, fun _ _ => rfl⟩
  have k4 := StrongBundle.LocalIso.orxViaAt_symm (L := Λ₁) hf hf₁ h₁ h₁' hsec hsec₁ (mem_univ x)
    hxs rfl hg
  have k5 : o₁ (Λ₁.ϕ x) hs = Λ₁.symm.orxViaAt hf₁ hf h₁' hsec₁ hsec hyU hs hg (o x hxs) := by
    rw [← c₁ x hxs]
    refine Eq.trans ?_ (congrArg (fun e => e (p1zbRes Λ₁ hf hf₁ h₁ hsec hsec₁ o₁ x hxs)) k4).symm
    exact ((Equiv.symm_apply_eq _).2 rfl).symm
  have k2 : ∀ (z : X₂) (hz : (Λ₁.symm.trans Q).ϕ (Λ₁.ϕ x) = z) (hzs : z ∈ PX₂.smoothSet),
      (Λ₁.symm.trans Q).orxViaAt hf₁ hf₂ hhM hsec₁ hsec₂ hy hs hz (o₂ z hzs) =
        (Λ₁.symm.trans Q).orxVia hf₁ hf₂ hhM hsec₁ hsec₂ hy hs
          (o₂ _ (((Λ₁.symm.trans Q).mem_smoothSet_iff hy).1 hs)) := by
    rintro _ rfl hzs
    rfl
  rw [← k2 _ hx2 hys', k5, e1]
  exact congrArg (fun e => e (o₂ _ hys')) t2

end Local

/-! ## 2. Models over bundle charts with forms -/

section Charts

variable {d : ℝ}

/-- The values of a stable map at the marked points. -/
abbrev p1hqEv (α : StableMap omS2 3 3 d) : Fin 3 → S2 := fun k => α.u (α.dom.marked k)

/-- `∂̄_J u = 0` is invariant under isomorphisms. -/
theorem p1hq_dbar_iso {α β : StableMap omS2 3 3 d} (g : α.Iso β) (h : α.dbar jStd = 0) :
    β.dbar jStd = 0 := by
  have e := g.symm.pullbackForm_dbar jStd
  rw [h] at e
  rw [← e]
  funext y
  exact ContinuousLinearMap.zero_comp _

variable {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {pr : Y → Z}

/-- **A model over bundle charts with forms.**  The objects of the model are the points `e_i(z)` of
the charts; two of them are in one orbit exactly when the stable maps are isomorphic; the maps `f`
are the evaluations; the zeros of the section are the maps with `∂̄_J u = 0`; every chart is
embedded as an open part of the bundle, with its section, and the orientation read over it is
`oA i`. -/
structure P1hqCh (S : StrongPolyfoldBundleStructure pr)
    (f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)) {fS : S.A.Obj → S.A.W}
    (hfF : S.A.B.IsScFredholmSection fS) (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy) {ι : Type}
    (A : ι → P1zbB d) {s : ∀ i, (A i).O → (A i).K}
    (hs : ∀ i, (A i).B.IsScFredholmSectionTame (s i)) (hb : ∀ i, (A i).P.AdmitsBumpFunctions)
    (oA : ∀ i, P1hpFam (A := A i) (hs i)) (e : ∀ i, (A i).O → S.A.Obj) : Prop where
  surj : ∀ x, ∃ i z, e i z = x
  rel : ∀ i z j w, S.A.X.π (e i z) = S.A.X.π (e j w) ↔ Nonempty (((A i).ob z).Iso ((A j).ob w))
  ev : ∀ i z, f (e i z) = ULift.up (p1hqEv ((A i).ob z))
  zero : ∀ i z, fS (e i z) = fiberZero S.A.P (e i z) ↔ ((A i).ob z).dbar jStd = 0
  chart : ∀ i, ∃ (U : Set S.A.Obj) (Λ : StrongBundle.LocalIso (A i).B S.A.B univ U)
    (h : EqOn (s i) (Λ.Ψ ∘ fS ∘ Λ.ϕ) univ) (_ : EqOn fS (Λ.symm.Ψ ∘ s i ∘ Λ.symm.ϕ) U),
    (∀ z, Λ.ϕ z = e i z) ∧ ∀ x hx, p1zbRes Λ (hs i).toIsScFredholmSection hfF h
      (hb i).hasScPlusSectionsThrough hsec o x hx = oA i x hx

/-- `P1hqCh` for the orientation `w`, given as a family `o_x ∈ Or_x`. -/
def P1hqChFor (S : StrongPolyfoldBundleStructure pr)
    (f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)) (fS : S.A.Obj → S.A.W) {T : Type 1}
    (w : T) {ι : Type} (A : ι → P1zbB d) {s : ∀ i, (A i).O → (A i).K}
    (hs : ∀ i, (A i).B.IsScFredholmSectionTame (s i)) (hb : ∀ i, (A i).P.AdmitsBumpFunctions)
    (oA : ∀ i, P1hpFam (A := A i) (hs i)) (e : ∀ i, (A i).O → S.A.Obj) : Prop :=
  ∀ (hfF : S.A.B.IsScFredholmSection fS) (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy), HEq o w →
    P1hqCh S f hfF hsec o A hs hb oA e

variable {Y' Z' : Type 1} [TopologicalSpace Y'] [TopologicalSpace Z'] {pr' : Y' → Z'}
  {S : StrongPolyfoldBundleStructure pr} {S' : StrongPolyfoldBundleStructure pr'}
  {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
  {f' : S'.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
  {fS : S.A.Obj → S.A.W} {fS' : S'.A.Obj → S'.A.W} {hfF : S.A.B.IsScFredholmSection fS}
  {hfF' : S'.A.B.IsScFredholmSection fS'} {hsec : S.A.B.HasScPlusSectionsThrough}
  {hsec' : S'.A.B.HasScPlusSectionsThrough}
  {o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy}
  {o' : ∀ y (hy : y ∈ S'.A.X.PObj.smoothSet), Orx fS' hfF' y hy} {ι ι' : Type}
  {A : ι → P1zbB d} {s : ∀ i, (A i).O → (A i).K}
  {hs : ∀ i, (A i).B.IsScFredholmSectionTame (s i)} {hb : ∀ i, (A i).P.AdmitsBumpFunctions}
  {oA : ∀ i, P1hpFam (A := A i) (hs i)} {e : ∀ i, (A i).O → S.A.Obj}
  {A' : ι' → P1zbB d} {s' : ∀ i, (A' i).O → (A' i).K}
  {hs' : ∀ i, (A' i).B.IsScFredholmSectionTame (s' i)} {hb' : ∀ i, (A' i).P.AdmitsBumpFunctions}
  {oA' : ∀ i, P1hpFam (A := A' i) (hs' i)} {e' : ∀ i, (A' i).O → S'.A.Obj}

/-- **The relation of the match**: `x` and `y` are given by isomorphic stable maps. -/
def P1hqR (A : ι → P1zbB d) (e : ∀ i, (A i).O → S.A.Obj) (A' : ι' → P1zbB d)
    (e' : ∀ i, (A' i).O → S'.A.Obj) (x : S.A.Obj) (y : S'.A.Obj) : Prop :=
  ∃ i z j w, e i z = x ∧ e' j w = y ∧ Nonempty (((A i).ob z).Iso ((A' j).ob w))

/-- **Two models over charts with forms agree near the solutions.** -/
theorem p1hq_match (c : P1hqCh S f hfF hsec o A hs hb oA e)
    (c' : P1hqCh S' f' hfF' hsec' o' A' hs' hb' oA' e')
    (hg : ∀ i, (A i).Good) (hg' : ∀ j, (A' j).Good) (hP : ∀ i, (A i).P.IsTame)
    (hP' : ∀ j, (A' j).P.IsTame) (hO : ∀ i, P1ohThin (p1hpGl (A i)))
    (rf : ∀ i x, (A i).Rep (s i x) (((A i).ob ((A i).p (s i x))).dbar jStd))
    (rf' : ∀ i x, (A' i).Rep (s' i x) (((A' i).ob ((A' i).p (s' i x))).dbar jStd))
    (hn : ∀ i, P1hpNat (A := A i) (hs i) (oA i)) (hn' : ∀ j, P1hpNat (A := A' j) (hs' j) (oA' j))
    (left : ∀ i z, ((A i).ob z).dbar jStd = 0 → ∃ j w, Nonempty (((A i).ob z).Iso ((A' j).ob w)))
    (right : ∀ j w, ((A' j).ob w).dbar jStd = 0 →
      ∃ i z, Nonempty (((A i).ob z).Iso ((A' j).ob w)))
    (hloc : ∀ i z j w, ((A i).ob z).dbar jStd = 0 → Nonempty (((A i).ob z).Iso ((A' j).ob w)) →
      P1zbLocAt (A i) (A' j) z w) :
    P1hqMatch S S' f f' hfF hfF' hsec hsec' o o' (P1hqR A e A' e') where
  orbit := by
    rintro _ _ _ _ ⟨i, z, j, w, rfl, rfl, ⟨g⟩⟩ ⟨i', z', j', w', rfl, rfl, ⟨g'⟩⟩
    rw [c.rel, c'.rel]
    exact ⟨fun ⟨k⟩ => ⟨(g.symm.trans k).trans g'⟩, fun ⟨k⟩ => ⟨(g.trans k).trans g'.symm⟩⟩
  ev := by
    rintro _ _ ⟨i, z, j, w, rfl, rfl, ⟨g⟩⟩
    rw [c.ev, c'.ev]
    refine congrArg ULift.up (funext fun k => ?_)
    have h2 := g.comm (((A i).ob z).dom.marked k)
    rw [g.φ.marked k] at h2
    exact h2.symm
  left := by
    intro x hx
    obtain ⟨i, z, rfl⟩ := c.surj x
    obtain ⟨j, w, hw⟩ := left i z ((c.zero i z).1 hx)
    exact ⟨e' j w, i, z, j, w, rfl, rfl, hw⟩
  right := by
    intro y hy
    obtain ⟨j, w, rfl⟩ := c'.surj y
    obtain ⟨i, z, hw⟩ := right j w ((c'.zero j w).1 hy)
    exact ⟨e i z, i, z, j, w, rfl, rfl, hw⟩
  near := by
    rintro _ _ ⟨i, z, j, w, rfl, rfl, ⟨g⟩⟩ hor
    have hz : ((A i).ob z).dbar jStd = 0 := hor.elim (c.zero i z).1 fun h =>
      p1hq_dbar_iso g.symm ((c'.zero j w).1 h)
    obtain ⟨V, V', Λ, hzV, hΛ, C⟩ := (hloc i z j w hz ⟨g⟩).exists_cmp
    obtain ⟨U₁, Λ₁, h₁, h₁', q₁, r₁⟩ := c.chart i
    obtain ⟨U₂, Λ₂, h₂, h₂', q₂, r₂⟩ := c'.chart j
    have hsc := C.sec (hg' j) (hs i).1.1.1 (hs' j).1.1.1 (rf i) (rf' j)
    obtain ⟨U, U', M, hy, hM, m1, m2, m3⟩ := p1hq_local_match Λ₁ Λ₂ Λ (hs i).toIsScFredholmSection
      (hs' j).toIsScFredholmSection hfF hfF' h₁ h₁' h₂ hsc (hb i).hasScPlusSectionsThrough
      (hb' j).hasScPlusSectionsThrough hsec hsec' r₁ r₂ hzV fun hx =>
        p1hp_agree C (hg i) (hg' j) (hs i) (hs' j) hsc (hP i) (hb i) (hP' j) (hb' j) (hO i) (hn i)
          (hn' j) hzV hx
    rw [q₂, hΛ] at m1
    revert hy m1 m3
    rw [q₁ z]
    intro hy m1 m3
    refine ⟨U, U', M, hy, hM, m1, fun y hyU => ?_, m3⟩
    obtain ⟨v, hv, hv1, hv2⟩ := m2 y hyU
    exact ⟨i, v, j, Λ.ϕ v, (q₁ v).symm.trans hv1, (q₂ _).symm.trans hv2.symm, C.iso hv⟩

/-- `P1hqMatch` for the orientation `w` of the first model, given as a family `o_x ∈ Or_x`. -/
def P1hqMatchFor (S : StrongPolyfoldBundleStructure pr) (S' : StrongPolyfoldBundleStructure pr')
    (f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2))
    (f' : S'.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)) (fS : S.A.Obj → S.A.W)
    {fS' : S'.A.Obj → S'.A.W} {T : Type 1} (w : T) (hfF' : S'.A.B.IsScFredholmSection fS')
    (hsec' : S'.A.B.HasScPlusSectionsThrough)
    (o' : ∀ y (hy : y ∈ S'.A.X.PObj.smoothSet), Orx fS' hfF' y hy)
    (R : S.A.Obj → S'.A.Obj → Prop) : Prop :=
  ∀ (hfF : S.A.B.IsScFredholmSection fS) (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy), HEq o w →
    P1hqMatch S S' f f' hfF hfF' hsec hsec' o o' R

end Charts

end GWMemoir
