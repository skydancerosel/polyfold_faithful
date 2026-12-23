import GWMemoir.P1Zb15
import GWMemoir.P1Ori44

/-!
# The orientation which is complex off a thin set, over one M-polyfold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: `∂̄_J` has a natural orientation); read through the 2021 book, Definition 6.6.16.

Let `f` be an sc-Fredholm section, with tame germs, of a strong bundle over a tame M-polyfold `X`
with sc-smooth bump functions, `T_z : X → V` functions, `J_x` operators on the fibres, and `R ⊆ X`
open with thin complement.

* `P1olMd.exists_cx`: local data `P1olMd` at `x₀` give a complex orientation (`P1zbCx`) at the
  smooth points near `x₀`; `P1olMd.exists_cont`: they give a continuous one near `x₀`;
* **`p1hp_exists`**: if there are local data at every smooth point of `R`, there is an
  orientation of `f` which is complex at every smooth point of `R`; **`p1hp_unique`**: it is the
  only one.
* `P1olMd.pull`: local data are carried along local strong bundle isomorphisms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u v u' v'

section Abs

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Type} {j : V → V → V} {T : S → X → V} {J : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x})}

/-! ## 1. The complex orientation near a point with local data -/

/-- **Local data give complex structures at the smooth points of the ball**, which are those of the
functions `T_z` and of the fibres, and are read as `J_y`, `I_y` in the chart. -/
theorem P1olMd.exists_str {x₀ : X} (M : P1olMd B f j T (fun x v => J x v) x₀)
    (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) {y : X}
    (hy : y ∈ M.c.φ.source) (hs : y ∈ PX.smoothSet) (hb : M.c.φ y ∈ ball (M.c.φ x₀) M.ρ) :
    ∃ JT : ↥(p1olPt B y hs).T →L[ℝ] ↥(p1olPt B y hs).T,
      P1zbEvJ j T (p1olPt B y hs) JT ∧ (∀ v, JT (JT v) = -v) ∧
      (∀ k, p1ohCj (p1ohFK (p1olPt B y hs)) (J y)
        (p1ohCj (p1ohFK (p1olPt B y hs)) (J y) k) = -k) ∧
      (∃ D ∈ (p1olPt B y hs).linSet f, ∀ v,
        D (JT v) = p1ohCj (p1ohFK (p1olPt B y hs)) (J y) (D v)) ∧
      P1olRead M.hc M.D hy hs (p1olPt B y hs) JT (p1ohCj (p1ohFK (p1olPt B y hs)) (J y)) := by
  have hsm : M.c.φ y ∈ M.c.φ.model.E.smooth := (MPolyfold.mem_smoothSet_iff M.c.isChart hy).1 hs
  let q := chartPtOf M.c M.hc hy hs
  let p := p1olPt B y hs
  let JT₀ := p1okRT q (p1ol_full_pT q M.D.full) (M.D.J (M.c.φ y))
  let JK₀ := p1okRK q (p1ol_full_pK q M.D.full) (M.D.I (M.c.φ y))
  have sT : ∀ v, JT₀ (JT₀ v) = -v := p1okRT_sq _ _ (M.D.J_sq _ hb hsm)
  have sK : ∀ v, JK₀ (JK₀ v) = -v := p1okRK_sq _ _ (M.D.I_sq _ hb hsm)
  obtain ⟨L, hL, hLJ⟩ := M.D.ex_at M.hc hf hsec hy hs hb (JT := JT₀) (JK := JK₀)
    (fun _ => rfl) fun _ => rfl
  have eK : p1ohCj (q.transferK p) JK₀ = p1ohCj (p1ohFK p) (J y) :=
    ContinuousLinearMap.ext fun k => by
      obtain ⟨v, rfl⟩ := (p1ohFK p).surjective k
      have h1 : p1ohFK p v = q.transferK p (p1ohFK q v) := (p1ohFK_transfer q p v).symm
      have h2 : JK₀ (p1ohFK q v) = p1ohFK q (J y v) :=
        Subtype.ext (M.hK y hy hs hb v).symm
      rw [p1ohCj_apply, h1, p1ohCj_apply, h2, p1ohFK_transfer]
  have hE : P1zbEvJ j T q JT₀ := by
    refine ⟨fun z => ⟨_, M.ev z y hy hs hb⟩, fun w w' h => ?_, fun z L hL v => ?_⟩
    · exact Subtype.ext (M.inj y hy hs hb _ _ fun z => h z _ (M.ev z y hy hs hb))
    · rw [hL.unique (M.ev z y hy hs hb)]
      exact M.dJ z y hy hs hb v.1
  refine ⟨p1ohCj (q.transferT p) JT₀, hE.transfer p, p1ohCj_sq _ sT, ?_, ?_, ?_, ?_⟩
  · rw [← eK]; exact p1ohCj_sq _ sK
  · rw [← eK]; exact p1ok_transfer_mem q p hf hs hL hLJ
  · exact fun v v' h => (p1ohCj_apply _ _ v).trans (congrArg _ (Subtype.ext h.symm))
  · rw [← eK]
    exact fun v v' h => (p1ohCj_apply _ _ v).trans (congrArg _ (Subtype.ext h.symm))

/-- **There is a complex orientation at the smooth points of the ball.** -/
theorem P1olMd.exists_cx {x₀ : X} (M : P1olMd B f j T (fun x v => J x v) x₀)
    (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) (hs : x₀ ∈ PX.smoothSet) :
    ∃ o : Orx f hf x₀ hs, P1zbCx hf j T J x₀ hs o := by
  obtain ⟨JT, hE, hJT, hJK, h, -⟩ := M.exists_str hf hsec M.mem hs (mem_ball_self M.ρ_pos)
  exact ⟨_, JT, hE, hJT, hJK, h, rfl⟩

/-- **The complex orientation is continuous near a point with local data.** -/
theorem P1olMd.exists_cont (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions)
    (hft : B.IsScFredholmSectionTame f) {x₀ : X} (M : P1olMd B f j T (fun x v => J x v) x₀)
    (hs₀ : x₀ ∈ PX.smoothSet) :
    ∃ U : Set X, x₀ ∈ U ∧ ∃ o : ∀ y (hs : y ∈ PX.smoothSet),
      Orx f hft.toIsScFredholmSection y hs, IsContOrOn (p1onL hX hbump hft) U o ∧
        ∀ y ∈ U, ∀ hs : y ∈ PX.smoothSet,
          P1zbCx (B := B) hft.toIsScFredholmSection j T J y hs (o y hs) := by
  have := paracompactSpace_rn_prod PX
  have := paracompactSpace_rn_pullback B
  have := paracompactSpace_rn_rn_prod PX
  have := paracompactSpace_rn_rn_pullback B
  obtain ⟨U, hxU, hUs, o, ho, he⟩ := p1ol_local hX hbump hft hbump.hasScPlusSectionsThrough M.hc
    M.mem hs₀ M.ρ_pos M.D
  refine ⟨U, hxU, o, ho, fun y hyU hs => ?_⟩
  obtain ⟨JT, hE, hJT, hJK, h, hr⟩ := M.exists_str hft.toIsScFredholmSection
    hbump.hasScPlusSectionsThrough (hUs hyU).1 hs (hUs hyU).2
  exact ⟨JT, hE, hJT, hJK, h, he y hyU (hUs hyU).1 hs JT _ hJT hJK h hr⟩

/-! ## 2. Existence and uniqueness -/

/-- **The orientation which is complex off a thin set exists**, when there are local data at every
smooth point of `R`. -/
theorem p1hp_exists (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions)
    (hft : B.IsScFredholmSectionTame f) {R : Set X} (hR : P1ohThin R)
    (hM : ∀ x ∈ R, x ∈ PX.smoothSet → Nonempty (P1olMd B f j T (fun x v => J x v) x)) :
    ∃ o : ∀ x (hs : x ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection x hs,
      P1onIsSectionOr hft o ∧
        ∀ x ∈ R, ∀ hs, P1zbCx (B := B) hft.toIsScFredholmSection j T J x hs (o x hs) := by
  classical
  have hsec : B.HasScPlusSectionsThrough := hbump.hasScPlusSectionsThrough
  have hex : ∀ x (hx : x ∈ R) (hs : x ∈ PX.smoothSet),
      ∃ o : Orx f hft.toIsScFredholmSection x hs,
        P1zbCx (B := B) hft.toIsScFredholmSection j T J x hs o := fun x hx hs =>
    (hM x hx hs).some.exists_cx _ hsec hs
  let oR : ∀ x (hs : x ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection x hs := fun x hs =>
    if hx : x ∈ R then (hex x hx hs).choose else (p1on_twoPointed hbump hft x hs).choose
  have hoR : ∀ x (_ : x ∈ R) hs, P1zbCx (B := B) hft.toIsScFredholmSection j T J x hs (oR x hs) :=
    fun x hx hs => by
      have e : oR x hs = (hex x hx hs).choose := dif_pos hx
      rw [e]
      exact (hex x hx hs).choose_spec
  have hc : IsContOrOn (p1onL hX hbump hft) R oR := by
    refine isContOrOn_of_local_or hR.isOpen fun x hx hs => ?_
    obtain ⟨U, hxU, o', ho', he⟩ := (hM x hx hs).some.exists_cont hX hbump hft hs
    exact ⟨U ∩ R, ⟨hxU, hx⟩, (ho'.mono_or (ho'.1.inter hR.isOpen) inter_subset_left).congr_or
      fun y hy hys => (he y hy.1 hys).unique (hoR y hy.2 hys)⟩
  obtain ⟨o, ho, hoo⟩ := p1oh_extend (p1onL hX hbump hft) hR (p1on_twoPointed hbump hft) hc
  exact ⟨o, (p1on_isSectionOr_iff hX hbump hft o).2 ho, fun x hx hs => hoo x hx hs ▸ hoR x hx hs⟩

/-- **There is at most one orientation which is complex off a thin set.** -/
theorem p1hp_unique (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions)
    (hft : B.IsScFredholmSectionTame f) {R : Set X} (hR : P1ohThin R)
    {o o' : ∀ x (hs : x ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection x hs}
    (ho : P1onIsSectionOr hft o) (ho' : P1onIsSectionOr hft o')
    (h : ∀ x ∈ R, ∀ hs, P1zbCx (B := B) hft.toIsScFredholmSection j T J x hs (o x hs))
    (h' : ∀ x ∈ R, ∀ hs, P1zbCx (B := B) hft.toIsScFredholmSection j T J x hs (o' x hs)) : o = o' :=
  p1zb_or_eq_of_thin hX hbump hft hR ho ho' fun x hx hs => (h x hx hs).unique (h' x hx hs)

end Abs

/-! ## 3. Local data along a local bundle isomorphism -/

section Pull

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Type}
  {U : Set X} {U' : Set X'} (Λ : StrongBundle.LocalIso B B' U U')

/-- **Local data carried along a local strong bundle isomorphism.** -/
theorem P1olMd.pull {f : X → Y} {f' : X' → Y'} {j : V → V → V} {T : S → X → V}
    {T' : S → X' → V} {JF : ∀ x, P' ⁻¹' {x} → P' ⁻¹' {x}} {J : ∀ x, P ⁻¹' {x} → P ⁻¹' {x}}
    (hf : EqOn f (Λ.Ψ ∘ f' ∘ Λ.ϕ) U) (hf' : IsSection P' f')
    (hT : ∀ z, ∀ b ∈ U, T z b = T' z (Λ.ϕ b))
    (hJ : ∀ a ∈ U, ∀ (v : P ⁻¹' {a}) (w : P' ⁻¹' {Λ.ϕ a}), Λ.Φ v = w → Λ.Φ (J a v) = JF _ w)
    {x₀ : X} (hx₀ : x₀ ∈ U) (M : P1olMd B' f' j T' JF (Λ.ϕ x₀)) (hsub : M.c.φ.source ⊆ U') :
    Nonempty (P1olMd B f j T J x₀) := by
  have hd := Λ.isChart_transportChart M.c hsub M.hc
  refine ⟨⟨Λ.transportChart M.c hsub, hd, ⟨hx₀, M.mem⟩, M.ρ, M.ρ_pos,
    M.D.pull Λ hsub hf hf', M.de, ?_, ?_, ?_, ?_⟩⟩
  · intro z y hy hs hb
    have h := ((M.ev z (Λ.ϕ y) hy.2 ((Λ.mem_smoothSet_iff hy.1).1 hs) hb).pull Λ hsub hy.1
      rfl).congr_of Λ.isOpen_U hy.1 (hT z)
    exact p1olEv_same hs (Λ.mpullPt (chartPtOf M.c M.hc hy.2 ((Λ.mem_smoothSet_iff hy.1).1 hs))
      hsub hy.1 rfl) h hd hy
  · exact fun y hy hs hb => M.inj (Λ.ϕ y) hy.2 ((Λ.mem_smoothSet_iff hy.1).1 hs) hb
  · intro z y hy hs hb v
    rw [hT z y hy.1]
    exact M.dJ z (Λ.ϕ y) hy.2 ((Λ.mem_smoothSet_iff hy.1).1 hs) hb v
  · intro y hy hs hb v
    have hw : P' (Λ.Φ v) = Λ.ϕ y := by
      rw [Λ.covers _ (by rw [show P v = y from v.2]; exact hy.1), show P v = y from v.2]
    have h := M.hK (Λ.ϕ y) hy.2 ((Λ.mem_smoothSet_iff hy.1).1 hs) hb ⟨Λ.Φ v, hw⟩
    rw [← hJ y hy.1 v ⟨Λ.Φ v, hw⟩ rfl] at h
    exact h

end Pull

end GWMemoir
