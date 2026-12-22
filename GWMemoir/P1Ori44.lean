import GWMemoir.P1Ori43

/-!
# Local data for the evaluations carried along a local bundle isomorphism

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The local data `P1olAt` at a glued point of a nodal chart can be given on any strong bundle which
is locally isomorphic to the bundle of the chart, for instance on the bundle over
`Conf₃(S²) × H³(TS²)` near a smooth section of any size.

* `P1olMd`: the local data for a section `f'` of a strong bundle `B'` and functions `T'_z` on its
  base: complex linear operators over a ball of a chart with full fibres, the derivatives of `T'_z`
  and the complex structures of the fibres;
* **`P1olMd.toAt`**: along a local bundle isomorphism `Λ` with `f = Ψ_Λ ∘ f' ∘ ϕ_Λ`,
  `T_z = T'_z ∘ ϕ_Λ` and complex linear fibre maps they give `P1olAt` at the corresponding point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u u' v'

section Md

variable {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X']
  {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] (B' : StrongBundle PX' P')
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Type}

/-- **Local data at `x₀` for a section `f'` and functions `T'_z`** on the base of a strong bundle:
complex linear operators over a ball of a chart with full fibres at `x₀` such that at the smooth
points `y` of the ball the derivatives `dT'_z(y)` separate the points of `T_yX'` and satisfy
`dT'_z(y)(J_y v) = j_{T'_z(y)}(dT'_z(y) v)`, and `I_y` is the structure `JF_y` of the fibre. -/
structure P1olMd (f' : X' → Y') (j : V → V → V) (T' : S → X' → V)
    (JF : ∀ x, P' ⁻¹' {x} → P' ⁻¹' {x}) (x₀ : X') where
  c : StrongBundleChart PX' P'
  hc : B'.IsChart c
  mem : x₀ ∈ c.φ.source
  ρ : ℝ
  ρ_pos : 0 < ρ
  D : P1olLocal c f' (c.φ x₀) ρ
  /-- The derivatives of the functions `T'_z`. -/
  de : S → c.φ.model.E 0 → c.φ.model.E 0 → V
  ev : ∀ (z : S) (y : X') (hy : y ∈ c.φ.source) (hs : y ∈ PX'.smoothSet),
    c.φ y ∈ ball (c.φ x₀) ρ → P1olEv (chartPtOf c hc hy hs) (T' z) fun v => de z (c.φ y) v.1
  inj : ∀ (y : X'), y ∈ c.φ.source → y ∈ PX'.smoothSet → c.φ y ∈ ball (c.φ x₀) ρ →
    ∀ v v', (∀ z, de z (c.φ y) v = de z (c.φ y) v') → v = v'
  dJ : ∀ (z : S) (y : X'), y ∈ c.φ.source → y ∈ PX'.smoothSet → c.φ y ∈ ball (c.φ x₀) ρ →
    ∀ v, de z (c.φ y) (D.J (c.φ y) v) = j (T' z y) (de z (c.φ y) v)
  hK : ∀ y, y ∈ c.φ.source → y ∈ PX'.smoothSet → c.φ y ∈ ball (c.φ x₀) ρ →
    ∀ v : P' ⁻¹' {y}, (c.toPartialEquiv (JF y v)).2 = D.I (c.φ y) (c.toPartialEquiv v).2

variable {B'} {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {U : Set X} {U' : Set X'} (Λ : StrongBundle.LocalIso B B' U U')

theorem p1olEv_same_aux {x : X} {c : StrongBundleChart PX P} {g : X → V}
    {L : c.φ.model.E 0 → V} {z z' : c.φ.model.E 1} (e : z' = z) (hc hc' : B.IsChart c)
    (hx hx' : x ∈ c.φ.source) (hz : c.φ.model.E.toBase 1 z = c.φ x)
    (hz' : c.φ.model.E.toBase 1 z' = c.φ x)
    (h : P1olEv (⟨c, hc, hx, z, hz⟩ : ChartPoint B x) g fun v => L v.1) :
    P1olEv (⟨c, hc', hx', z', hz'⟩ : ChartPoint B x) g fun v => L v.1 := by
  subst e
  exact h

/-- The derivative of `g` at `x` depends on the chart point only through its chart. -/
theorem p1olEv_same {x : X} (hs : x ∈ PX.smoothSet) (q : ChartPoint B x) {g : X → V}
    {L : q.c.φ.model.E 0 → V} (h : P1olEv q g fun v => L v.1) (hc : B.IsChart q.c)
    (hx : x ∈ q.c.φ.source) : P1olEv (chartPtOf q.c hc hx hs) g fun v => L v.1 :=
  p1olEv_same_aux (c := q.c) (z := q.z) (z' := (chartPtOf q.c hc hx hs).z)
    (q.c.φ.model.E.toBase_injective 1
      ((chartPtOf q.c hc hx hs).toBase_z.trans q.toBase_z.symm))
    q.isChart hc q.mem_source hx q.toBase_z (chartPtOf q.c hc hx hs).toBase_z h

/-- **The operators over a ball carried along `Λ`.** -/
def P1olLocal.pull {f : X → Y} {f' : X' → Y'} {c : StrongBundleChart PX' P'}
    (hsub : c.φ.source ⊆ U') (hf : EqOn f (Λ.Ψ ∘ f' ∘ Λ.ϕ) U) (hf' : IsSection P' f')
    {u₀ : c.φ.model.E 0} {ρ : ℝ} (D : P1olLocal c f' u₀ ρ) :
    P1olLocal (Λ.transportChart c hsub) f u₀ ρ where
  full := D.full
  ball_sub := D.ball_sub
  G := D.G
  principal u hu := (Λ.principal_transportChart c hsub hf hf'
    (by rw [p1ol_full_O D.full]; exact D.ball_sub hu)).trans (D.principal u hu)
  G' := D.G'
  deriv := D.deriv
  deriv_cont := D.deriv_cont
  L := D.L
  L_surj := D.L_surj
  L_eq := D.L_eq
  J := D.J
  J_sq := D.J_sq
  I := D.I
  I_sq := D.I_sq
  lin := D.lin
  L_seg := D.L_seg
  J_seg := D.J_seg

end Md

section At

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Type}
  {U : Set Obj} {U' : Set X'} (Λ : StrongBundle.LocalIso B B' U U')

/-- **Local data carried along a local bundle isomorphism.** -/
theorem P1olMd.toAt {f : Obj → W} {f' : X' → Y'} {j : V → V → V} {T : S → Obj → V}
    {T' : S → X' → V} {JF : ∀ x, P' ⁻¹' {x} → P' ⁻¹' {x}}
    (J : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x})) (hU : IsOpen U)
    (hf : EqOn f (Λ.Ψ ∘ f' ∘ Λ.ϕ) U) (hf' : IsSection P' f')
    (hT : ∀ z, ∀ b ∈ U, T z b = T' z (Λ.ϕ b))
    (hJ : ∀ a ∈ U, ∀ (v : P ⁻¹' {a}) (w : P' ⁻¹' {Λ.ϕ a}), Λ.Φ v = w → Λ.Φ (J a v) = JF _ w)
    {x₀ : Obj} (hx₀ : x₀ ∈ U) (M : P1olMd B' f' j T' JF (Λ.ϕ x₀)) (hsub : M.c.φ.source ⊆ U') :
    Nonempty (P1olAt (B := B) (f := f) j T (p1ohJKg B J) x₀) := by
  have hd := Λ.isChart_transportChart M.c hsub M.hc
  refine ⟨⟨Λ.transportChart M.c hsub, hd, ⟨hx₀, M.mem⟩, M.ρ, M.ρ_pos,
    M.D.pull Λ hsub hf hf', M.de, ?_, ?_, ?_, ?_⟩⟩
  · intro z y hy hs hb
    have h := ((M.ev z (Λ.ϕ y) hy.2 ((Λ.mem_smoothSet_iff hy.1).1 hs) hb).pull Λ hsub hy.1
      rfl).congr_of hU hy.1 (hT z)
    exact p1olEv_same hs (Λ.mpullPt (chartPtOf M.c M.hc hy.2 ((Λ.mem_smoothSet_iff hy.1).1 hs))
      hsub hy.1 rfl) h hd hy
  · exact fun y hy hs hb => M.inj (Λ.ϕ y) hy.2 ((Λ.mem_smoothSet_iff hy.1).1 hs) hb
  · intro z y hy hs hb v
    rw [hT z y hy.1]
    exact M.dJ z (Λ.ϕ y) hy.2 ((Λ.mem_smoothSet_iff hy.1).1 hs) hb v
  · intro y hy hs hb k k' hk
    obtain ⟨v, rfl⟩ := (p1ohFK (chartPtOf (Λ.transportChart M.c hsub) hd hy hs)).surjective k
    have hw : P' (Λ.Φ v) = Λ.ϕ y := by
      rw [Λ.covers _ (by rw [show P v = y from v.2]; exact hy.1), show P v = y from v.2]
    have e1 := hJ y hy.1 v ⟨Λ.Φ v, hw⟩ rfl
    have e2 : k' = p1ohFK (chartPtOf (Λ.transportChart M.c hsub) hd hy hs) (J y v) :=
        Subtype.ext (by
      refine hk.trans ?_
      refine (M.hK (Λ.ϕ y) hy.2 ((Λ.mem_smoothSet_iff hy.1).1 hs) hb ⟨Λ.Φ v, hw⟩).symm.trans ?_
      rw [← e1]
      rfl)
    rw [e2, p1ohFK_transfer, p1ohFK_transfer]
    exact p1ohCj_apply _ _ _

end At

end GWMemoir
