import GWMemoir.P1Zb14
import GWMemoir.P1OrjL9

/-!
# Orientations which are complex for given functions and fibre structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: `∂̄_J` has a natural orientation); read through the 2021 book, Definitions 6.6.16 and
12.5.4.

Let `f` be an sc-Fredholm section of a strong bundle over `X`, `T_z : X → V` a family of functions
and `J_x` operators on the fibres.

* `P1zbCx f j T J x o`: the orientation `o ∈ Or_x^f` is the complex one for the structure of
  `T_xX` with `dT_z(x)(J v) = j_{T_z(x)}(dT_z(x) v)` and the structure `J_x` of the fibre; there is
  at most one such orientation (`P1zbCx.unique`);
* **`P1zbCx.via`**: the property is natural for local strong bundle isomorphisms which carry the
  section, the functions and the fibre structures;
* **`p1zb_or_eq_of_thin`**: two continuous orientations which agree at the smooth points of a set
  with thin complement agree;
* `p1zbRes`: an orientation read over a chart through a local strong bundle isomorphism
  `L : B|univ ≅ B'|U`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u v u' v'

section Cx

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} (hf : B.IsScFredholmSection f)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Type}
  (j : V → V → V) (T : S → X → V) (J : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x}))

/-- **`JT` is the structure of the functions `T_z` at `x`**, in the chart point `p`: the derivatives
`dT_z(x)` exist, separate the points of `T_xX`, and `dT_z(x)(J v) = j_{T_z(x)}(dT_z(x) v)`. -/
structure P1zbEvJ {x : X} (p : ChartPoint B x) (JT : ↥p.T →L[ℝ] ↥p.T) : Prop where
  ex : ∀ z, ∃ L : ↥p.T → V, P1olEv p (T z) L
  sep : ∀ w w', (∀ (z : S) (L : ↥p.T → V), P1olEv p (T z) L → L w = L w') → w = w'
  isJ : ∀ z (L : ↥p.T → V), P1olEv p (T z) L → ∀ v, L (JT v) = j (T z x) (L v)

variable {j T} in
theorem P1zbEvJ.unique {x : X} {p : ChartPoint B x} {JT JT' : ↥p.T →L[ℝ] ↥p.T}
    (h : P1zbEvJ j T p JT) (h' : P1zbEvJ j T p JT') : JT = JT' :=
  ContinuousLinearMap.ext fun v => h.sep _ _ fun z L hL => (h.isJ z L hL v).trans
    (h'.isJ z L hL v).symm

variable {j T} in
theorem P1zbEvJ.transfer {x : X} {p : ChartPoint B x} {JT : ↥p.T →L[ℝ] ↥p.T}
    (h : P1zbEvJ j T p JT) (q : ChartPoint B x) :
    P1zbEvJ j T q (p1ohCj (p.transferT q) JT) := by
  have key : ∀ z (L : ↥p.T → V), P1olEv p (T z) L →
      P1olEv q (T z) fun w => L ((p.transferT q).symm w) := fun z L hL => hL.transfer q
  refine ⟨fun z => ?_, fun w w' hw => ?_, fun z L hL v => ?_⟩
  · obtain ⟨L, hL⟩ := h.ex z
    exact ⟨_, key z L hL⟩
  · exact (p.transferT q).symm.injective (h.sep _ _ fun z L hL => hw z _ (key z L hL))
  · obtain ⟨L₀, hL₀⟩ := h.ex z
    rw [hL.unique (key z L₀ hL₀)]
    exact (congrArg L₀ ((p.transferT q).symm_apply_apply (JT ((p.transferT q).symm v)))).trans
      (h.isJ z L₀ hL₀ _)

/-- **The orientation `o ∈ Or_x^f` is the complex one** for the structure of the functions `T_z`
on `T_xX` and the structure `J_x` on the fibre. -/
def P1zbCx (x : X) (hs : x ∈ PX.smoothSet) (o : Orx f hf x hs) : Prop :=
  ∃ (JT : ↥(p1olPt B x hs).T →L[ℝ] ↥(p1olPt B x hs).T) (_ : P1zbEvJ j T (p1olPt B x hs) JT)
    (hJT : ∀ v, JT (JT v) = -v)
    (hJK : ∀ k, p1ohCj (p1ohFK (p1olPt B x hs)) (J x) (p1ohCj (p1ohFK (p1olPt B x hs)) (J x) k) =
      -k)
    (h : ∃ D ∈ (p1olPt B x hs).linSet f, ∀ v,
      D (JT v) = p1ohCj (p1ohFK (p1olPt B x hs)) (J x) (D v)),
    o = p1ohOr (p1olPt B x hs) hf hJT hJK h

variable {hf j T J} in
/-- **There is at most one complex orientation.** -/
theorem P1zbCx.unique {x : X} {hs : x ∈ PX.smoothSet} {o o' : Orx f hf x hs}
    (h : P1zbCx hf j T J x hs o) (h' : P1zbCx hf j T J x hs o') : o = o' := by
  obtain ⟨JT, hE, hJT, hJK, hD, rfl⟩ := h
  obtain ⟨JT', hE', hJT', hJK', hD', rfl⟩ := h'
  obtain rfl := hE.unique hE'
  rfl

variable {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X']
  {PX' : MPolyfold X'} {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y']
  {P' : Y' → X'} [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {B' : StrongBundle PX' P'} {f' : X' → Y'} (hf' : B'.IsScFredholmSection f')
  {T' : S → X' → V} {J' : ∀ x, (P' ⁻¹' {x}) →L[ℝ] (P' ⁻¹' {x})}
  {U : Set X} {U' : Set X'} (Λ : StrongBundle.LocalIso B B' U U')

variable {j} in
/-- The structure of the functions is natural. -/
theorem P1zbEvJ.pull (hT : ∀ z, ∀ b ∈ U, T z b = T' z (Λ.ϕ b)) {x' : X'} {a : X}
    {p : ChartPoint B' x'} {JT : ↥p.T →L[ℝ] ↥p.T} (h : P1zbEvJ j T' p JT)
    (hsub : p.c.φ.source ⊆ U') (ha : a ∈ U) (hϕ : Λ.ϕ a = x') (q : ChartPoint B a) :
    P1zbEvJ j T q (p1okLT Λ p hsub ha hϕ q JT) := by
  set τ := (Λ.mpullPt p hsub ha hϕ).transferT q with hτ
  have key : ∀ z (L : ↥p.T → V), P1olEv p (T' z) L →
      P1olEv q (T z) fun w => L (τ.symm w) := fun z L hL => by
    have h1 := (hL.pull Λ hsub ha hϕ).congr_of Λ.isOpen_U ha (hT z)
    exact h1.transfer q
  refine ⟨fun z => ?_, fun w w' hw => ?_, fun z L hL v => ?_⟩
  · obtain ⟨L, hL⟩ := h.ex z
    exact ⟨_, key z L hL⟩
  · exact τ.symm.injective (h.sep _ _ fun z L hL => hw z _ (key z L hL))
  · obtain ⟨L₀, hL₀⟩ := h.ex z
    rw [hL.unique (key z L₀ hL₀), hT z a ha, hϕ]
    exact (congrArg L₀ (τ.symm_apply_apply (JT (τ.symm v)))).trans (h.isJ z L₀ hL₀ (τ.symm v))

variable {j T J hf'} in
/-- **Complex orientations are carried to complex orientations** by a local strong bundle
isomorphism `Λ` with `f = Ψ ∘ f' ∘ ϕ`, `T_z = T'_z ∘ ϕ` and `Φ(J_a v) = J'_{ϕ(a)} Φ(v)`. -/
theorem P1zbCx.via (hfΛ : EqOn f (Λ.Ψ ∘ f' ∘ Λ.ϕ) U) (hsec : B.HasScPlusSectionsThrough)
    (hsec' : B'.HasScPlusSectionsThrough) (hT : ∀ z, ∀ b ∈ U, T z b = T' z (Λ.ϕ b))
    (hJ : ∀ a ∈ U, ∀ (v : P ⁻¹' {a}) (w : P' ⁻¹' {Λ.ϕ a}), Λ.Φ v = w → Λ.Φ (J a v) = J' _ w)
    {a : X} (ha : a ∈ U) (hs : a ∈ PX.smoothSet)
    {o' : Orx f' hf' (Λ.ϕ a) ((Λ.mem_smoothSet_iff ha).1 hs)}
    (h : P1zbCx hf' j T' J' (Λ.ϕ a) ((Λ.mem_smoothSet_iff ha).1 hs) o') :
    P1zbCx hf j T J a hs (Λ.orxVia hf hf' hfΛ hsec hsec' ha hs o') := by
  have hs' := (Λ.mem_smoothSet_iff ha).1 hs
  obtain ⟨JT, hE, hJT, hJK, hD, ho⟩ := h
  let q := p1olPt B' (Λ.ϕ a) hs'
  let p := Λ.innerPt (Λ.ϕ a) (Λ.base.mapsTo ha) hs'
  have hsub : p.c.φ.source ⊆ U' := Λ.innerPt_sub _ _ _
  let JTp := p1ohCj (q.transferT p) JT
  let JKp := p1ohCj (q.transferK p) (p1ohCj (p1ohFK q) (J' (Λ.ϕ a)))
  have hJTp : ∀ v, JTp (JTp v) = -v := p1ohCj_sq _ hJT
  have hJKp : ∀ v, JKp (JKp v) = -v := p1ohCj_sq _ hJK
  obtain ⟨D, hDm, hDJ⟩ := id hD
  have hDp : ∃ D ∈ p.linSet f', ∀ v, D (JTp v) = JKp (D v) :=
    p1ok_transfer_mem q p hf' hs' hDm hDJ
  have hop : q.orTransfer p hf' hs' o' = p1ohOr p hf' hJTp hJKp hDp := by
    rw [ho]
    exact p1ok_or_transfer q p hf' hs' hJT hJK hD hDp
  have hEp : P1zbEvJ j T' p JTp := hE.transfer p
  have hKeq : p1ohCj (p1ohFK (p1olPt B a hs)) (J a) =
      p1okLK Λ p hsub ha rfl (p1olPt B a hs) JKp := by
    refine p1okLK_eq Λ p hsub ha rfl (p1olPt B a hs) (J a) fun v => ?_
    have hv : P' (Λ.Φ v) = Λ.ϕ a := by
      rw [Λ.covers _ (by rw [show P v = a from v.2]; exact ha), show P v = a from v.2]
    refine ⟨⟨Λ.Φ v, hv⟩, J' _ ⟨Λ.Φ v, hv⟩, rfl, hJ a ha v _ rfl, ?_⟩
    have h1 := p1ohFK_transfer q p ⟨Λ.Φ v, hv⟩
    have h2 := p1ohFK_transfer q p (J' _ ⟨Λ.Φ v, hv⟩)
    rw [← h1, ← h2, p1ohCj_apply, p1ohCj_apply]
  have h' := p1okL_mem Λ p hsub ha rfl (p1olPt B a hs) hf hf' hfΛ hsec hsec' hs hs' hDp
  have key := p1okL_or Λ p hsub ha rfl (p1olPt B a hs) hf hf' hfΛ hsec hsec' hs hs' hJTp hJKp hDp
    h' q o' hop
  have hK2 : ∀ k, p1ohCj (p1ohFK (p1olPt B a hs)) (J a)
      (p1ohCj (p1ohFK (p1olPt B a hs)) (J a) k) = -k := by
    rw [hKeq]; exact p1okLK_sq Λ p hsub ha rfl _ hJKp
  have h'' : ∃ D ∈ (p1olPt B a hs).linSet f, ∀ v,
      D (p1okLT Λ p hsub ha rfl (p1olPt B a hs) JTp v) =
        p1ohCj (p1ohFK (p1olPt B a hs)) (J a) (D v) := by
    rw [hKeq]; exact h'
  refine ⟨p1okLT Λ p hsub ha rfl (p1olPt B a hs) JTp, hEp.pull Λ (T := T) hT hsub ha rfl _,
    p1okLT_sq Λ p hsub ha rfl _ hJTp, hK2, h'', ?_⟩
  rw [Λ.orxVia_eq_morVia hf hf' hfΛ hsec hsec' ha hs p hsub]
  refine key.trans ?_
  congr 1
  exact hKeq.symm

end Cx

/-! ## 2. Agreement off a thin set -/

section Thin

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **Two orientations which agree at the smooth points of a set with thin complement agree.** -/
theorem p1zb_or_eq_of_thin (hX : PX.IsTame) (hb : PX.AdmitsBumpFunctions)
    (hft : B.IsScFredholmSectionTame f) {R : Set X} (hR : P1ohThin R)
    {o o' : ∀ x (hs : x ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection x hs}
    (ho : P1onIsSectionOr hft o) (ho' : P1onIsSectionOr hft o')
    (h : ∀ x ∈ R, ∀ hs, o x hs = o' x hs) : o = o' := by
  have c := (p1on_isSectionOr_iff hX hb hft o).1 ho
  have c' := (p1on_isSectionOr_iff hX hb hft o').1 ho'
  funext x hs
  obtain ⟨C, hCo, hxC, -, hCc⟩ := (p1ohThin_univ PX).conn x univ isOpen_univ (mem_univ x)
  rw [inter_univ] at hCc
  obtain ⟨z, hz⟩ := p1oh_exists_smooth (PX := PX) (hCo.inter hR.isOpen)
    (hR.dense.inter_open_nonempty C hCo ⟨x, hxC⟩)
  exact p1oh_or_eq_of_eq _ c c' hCo hCc (subset_univ _) (subset_univ _) hz.1 hxC
    (PX.smoothVal_mem z) hs (h _ hz.2 _)

end Thin

/-! ## 3. Reading an orientation over a chart -/

section Res

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X']
  {PX' : MPolyfold X'} {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y']
  {P' : Y' → X'} [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {B' : StrongBundle PX' P'} {f' : X' → Y'} {U' : Set X'}
  (Λ : StrongBundle.LocalIso B B' univ U') (hf : B.IsScFredholmSection f)
  (hf' : B'.IsScFredholmSection f') (hfΛ : EqOn f (Λ.Ψ ∘ f' ∘ Λ.ϕ) univ)
  (hsec : B.HasScPlusSectionsThrough) (hsec' : B'.HasScPlusSectionsThrough)

/-- **The orientation `o'` read over `X` through `Λ : B ≅ B'|U'`.** -/
def p1zbRes (o' : ∀ y (hy : y ∈ PX'.smoothSet), Orx f' hf' y hy) :
    ∀ x (hs : x ∈ PX.smoothSet), Orx f hf x hs := fun x hs =>
  Λ.orxVia hf hf' hfΛ hsec hsec' (mem_univ x) hs (o' _ ((Λ.mem_smoothSet_iff (mem_univ x)).1 hs))

theorem p1zbRes_eq_pullOrx (o' : ∀ y (hy : y ∈ PX'.smoothSet), Orx f' hf' y hy) :
    p1zbRes Λ hf hf' hfΛ hsec hsec' o' = Λ.pullOrx hf hf' hfΛ hsec hsec' o' := by
  funext x hs
  exact (Λ.pullOrx_apply_univ hf hf' hfΛ hsec hsec' o' x hs).symm

end Res

end GWMemoir
