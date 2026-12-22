import GWMemoir.P1OrjL6
import GWMemoir.P1OrjB6

/-!
# The bundle over a chart near a smooth glued point: section, evaluations, complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (pp. 14–15),
Theorem 1.11, Lemma 3.17, for the target `S²`; the book, §2.6, §6.6.

* `p1oll_ex_smooth`: a smooth point of the model at a centre is a smooth map `S² → S²`;
* **`p1oll_smooth_centre`**: at a smooth glued point which has a local chart into the model at some
  centre there is a local chart into the model at the map of the point itself, with the conditions
  of `P1olbMain`;
* `P1ollIso`: a local isomorphism with the model bundle at a smooth centre under which the section,
  the evaluations and the complex structures of the fibres correspond;
  `P1ollIso.pull`: along local bundle isomorphisms; **`P1ollIso.toAt`**: it gives the local data
  `P1olAt` from `P1olbMain`;
* **`p1oll_chart`**: `P1ollIso` for the bundle of a nodal chart near a glued point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. A smooth centre at a smooth glued point -/

section Cen

/-- **A smooth point of the model is a smooth map.** -/
theorem p1oll_ex_smooth (C : P1ggCentre) {z : C.W 0} (hz : z ∈ C.W.smooth) :
    ∃ η : Section E2 sphere3, IsContSection C.u η ∧ IsRep η z.1 ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun y : S2 => ncM_localAddition.ex ⟨C.u y, η y⟩ := by
  obtain ⟨ζ, hζ, hr⟩ := S2DegLin.s2_smooth_rep C.hu C.hA C.δ C.h0 C.hmono z hz
  refine ⟨_, S2DegLin.isContSection_psi C.hu hζ, hr, fun y₀ => ?_⟩
  set η : Section E2 sphere3 := fun y => s2PsiInv (C.u y) (ζ y) with hη
  have hc := S2DegLin.contDiffOn_s2C_psi C.hu hζ y₀
  have hU := S2DegLin.contDiffOn_s2U C.hu y₀
  have ho := S2DegLin.isOpen_s2UDom C.hu.continuous y₀
  set ψ := extChartAt 𝓘(ℝ, E2) y₀ with hψ
  have h0 : ψ y₀ ∈ S2DegLin.s2UDom C.u y₀ := by
    change C.u (ψ.symm (ψ y₀)) ∈ (extChartAt 𝓘(ℝ, E2) (C.u y₀)).source
    rw [ψ.left_inv (mem_extChartAt_source y₀)]
    exact mem_extChartAt_source _
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 × E2) ∞
      (fun x => (S2DegLin.s2U C.u y₀ x, S2DegLin.s2C C.u y₀ η x)) (ψ y₀) :=
    ((hU.prodMk hc).contDiffAt (ho.mem_nhds h0)).contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ y₀ :=
    contMDiffAt_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞) (x := y₀)
  have h12 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 × E2) ∞
      (fun y => (S2DegLin.s2U C.u y₀ (ψ y), S2DegLin.s2C C.u y₀ η (ψ y))) y₀ :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) y₀ h1 h2
  have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      (fun y => s2Ex (C.u y₀) (S2DegLin.s2U C.u y₀ (ψ y), S2DegLin.s2C C.u y₀ η (ψ y))) y₀ :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2 × E2)) (g := s2Ex (C.u y₀)) y₀ ((contMDiff_s2Ex (C.u y₀)) _) h12
  refine h3.congr_of_eventuallyEq ?_
  have h4 : ∀ᶠ y in 𝓝 y₀, ψ y ∈ S2DegLin.s2UDom C.u y₀ :=
    (continuousAt_extChartAt y₀).eventually (ho.mem_nhds h0)
  filter_upwards [h4, (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) y₀).mem_nhds
    (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y₀)] with y h5 h6
  have h7 := S2DegLin.s2Ex_s2C η h5
  rw [← hψ, ψ.left_inv h6] at h7
  exact h7.symm

variable {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **A smooth point near `M_p ∘ χ` with a local chart into the model at some centre has a local
chart into the model at its own map.** -/
theorem p1oll_smooth_centre {Φ : (t4gCat Ob haut).Uniformizer} {q : Φ.O}
    (H : ∃ C : P1ggCentre, P1gcChartAt C Φ q) (hq : q ∈ Φ.P.smoothSet)
    (hn : P1bvgNearAt (Φ.obj q).1) {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hδ : 0 < δ 0) :
    ∃ (C : P1ggCentre) (R : ℝ) (hR : 0 < R), 0 < C.δ 0 ∧ P1olbHemi C ∧ R ≤ p1olbRad C ∧
      P1ggLocChart Φ (p1ggcPoly C.W hR) (p1ggcRep C R) q := by
  obtain ⟨C, R, hR, hch⟩ := H
  obtain ⟨W, τ₀, g₀, hqW, hd, hr⟩ := id hch
  have hz : (τ₀ q).down.1 ∈ C.W.smooth := by
    have h1 : τ₀ q ∈ (p1ggcPoly C.W hR).smoothSet :=
      mem_iInter.2 fun m => (hd.mem_levelSet_iff hqW m).2 (mem_iInter.1 hq m)
    exact p1olbBc_smooth C hR h1
  obtain ⟨η, hc, hrep, hs⟩ := p1oll_ex_smooth C hz
  obtain ⟨-, φ, hφ⟩ := hr q hqW
  set C' : P1ggCentre := p1ggcAt hs δ h0 hmono with hC'
  have hR' := p1olbRad_pos C'
  have hrep' : p1ggcRep C' (p1olbRad C') (Φ.obj q).1 (ULift.up ⟨0, Metric.mem_ball_self hR'⟩) := by
    have hb : C'.blk (ULift.up ⟨0, Metric.mem_ball_self hR'⟩ : p1ggcO C'.W (p1olbRad C')) = 0 := rfl
    refine ⟨⟨0, isContSection_zero, by rw [hb]; exact isRep_zero⟩, φ, fun η' hc' hr' x => ?_⟩
    rw [hb] at hr'
    have e : η' = 0 := p1olb_rep_eq C' hc' hr' isContSection_zero isRep_zero
    subst e
    exact (p1sm_ex_zero _).trans (hφ η hc hrep x)
  exact ⟨C', p1olbRad C', hR', hδ, p1olb_hemi_of_rep hn hR' hrep', le_rfl,
    p1g10_locChart_chg hR hR' hch hrep'⟩

end Cen

/-! ## 2. Local isomorphisms with the model bundle -/

universe u u' v'

section Iso

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v'} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]

/-- **The bundle near `x₀` is the model bundle at a smooth centre**: a local strong bundle
isomorphism `Λ` from a neighbourhood of `x₀` under which the section `f`, the functions `T_z` and
the structures `JF` of the fibres correspond to the Cauchy–Riemann section, the evaluations and
`ζ ↦ j ζ` of the model. -/
def P1ollIso (B : StrongBundle PX P) (f : X → Y) (T : S2 → X → E3)
    (JF : ∀ x, P ⁻¹' {x} → P ⁻¹' {x}) (x₀ : X) : Prop :=
  ∃ (C : P1ggCentre) (G : GlueData C.A) (R : ℝ) (hR : 0 < R) (U : Set X)
    (U' : Set (p1ggcO C.W R)) (Λ : StrongBundle.LocalIso B (p1olbBun C hR) U U'),
    0 < C.δ 0 ∧ P1olbHemi C ∧ R ≤ p1olbRad C ∧ IsOpen U ∧ x₀ ∈ U ∧
      (∀ a ∈ U, Λ.Φ (f a) = p1olbSec C G (Λ.ϕ a)) ∧
      (∀ z, ∀ a ∈ U, T z a = p1olbT C z (Λ.ϕ a)) ∧
      ∀ a ∈ U, ∀ (v : P ⁻¹' {a}) (w : p1olbP C.W (p1olbFb C) R ⁻¹' {Λ.ϕ a}),
        Λ.Φ v = w → Λ.Φ (JF a v) = p1olbJF C _ w

variable {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X']
  {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]

/-- **`P1ollIso` along a local bundle isomorphism.** -/
theorem P1ollIso.pull {B : StrongBundle PX P} {B' : StrongBundle PX' P'} {V : Set X} {V' : Set X'}
    (L : StrongBundle.LocalIso B B' V V') {f : X → Y} {f' : X' → Y'} {T : S2 → X → E3}
    {T' : S2 → X' → E3} {JF : ∀ x, P ⁻¹' {x} → P ⁻¹' {x}} {JF' : ∀ x, P' ⁻¹' {x} → P' ⁻¹' {x}}
    (hf : ∀ a ∈ V, L.Φ (f a) = f' (L.ϕ a)) (hT : ∀ z, ∀ a ∈ V, T z a = T' z (L.ϕ a))
    (hJ : ∀ a ∈ V, ∀ (v : P ⁻¹' {a}) (w : P' ⁻¹' {L.ϕ a}), L.Φ v = w → L.Φ (JF a v) = JF' _ w)
    {x₀ : X} (hx₀ : x₀ ∈ V) (h : P1ollIso B' f' T' JF' (L.ϕ x₀)) : P1ollIso B f T JF x₀ := by
  obtain ⟨C, G, R, hR, U, U', Λ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hLm := L.trans Λ
  refine ⟨C, G, R, hR, _, _, L.trans Λ, h1, h2, h3, (L.trans Λ).isOpen_U, ⟨hx₀, h5⟩, ?_, ?_, ?_⟩
  · rintro a ⟨ha, hb⟩
    change Λ.Φ (L.Φ (f a)) = _
    rw [hf a ha]
    exact h6 _ hb
  · rintro z a ⟨ha, hb⟩
    exact (hT z a ha).trans (h7 z _ hb)
  · rintro a ⟨ha, hb⟩ v w hw
    have hv : P' (L.Φ v) = L.ϕ a := by
      rw [L.covers _ (by rw [show P v = a from v.2]; exact ha), show P v = a from v.2]
    change Λ.Φ (L.Φ (JF a v)) = _
    rw [hJ a ha v ⟨L.Φ v, hv⟩ rfl]
    exact h8 _ hb ⟨L.Φ v, hv⟩ w hw

end Iso

section At

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}

/-- **The local data at `x₀` from the local data on the model bundle.** -/
theorem P1ollIso.toAt (hM : P1olbMain) {f : Obj → W} {T : S2 → Obj → E3}
    (J : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x})) (hf : IsSection P f) {x₀ : Obj}
    (hs : x₀ ∈ X.PObj.smoothSet) (h : P1ollIso B f T (fun x v => J x v) x₀) :
    Nonempty (P1olAt (B := B) (f := f) (fun w v => crossL w v) T (p1ohJKg B J) x₀) := by
  obtain ⟨C, G, R, hR, U, U', Λ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨M, hsub⟩ := hM C G h1 h2 hR h3 (Λ.ϕ x₀) ((Λ.mem_smoothSet_iff h5).1 hs) U' Λ.isOpen_U'
    (Λ.base.mapsTo h5)
  refine P1olMd.toAt Λ J h4 (fun a ha => ?_) (p1olbSec_isSection C G) h7 h8 h5 M hsub
  change f a = Λ.Ψ (p1olbSec C G (Λ.ϕ a))
  rw [← h6 a ha]
  exact (Λ.zero.left_inv (f a) (by rw [mem_preimage, hf a]; exact ha)).symm

end At

/-! ## 3. The bundle of a nodal chart -/

section Chart

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) {Φ : P1FibFam V} (DB : P1BgBase O Φ) {d : ℝ}
  {ob : ULift.{1} O → StableMap omS2 3 3 d}
  {Rp : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob y).dom → Prop}
  {χ : S2D} {p : p1Conf3} {A' : SectionAtlas (E := E2) sphere3 ncMU}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- **The bundle of a nodal chart near a glued point is the model bundle**: the vectors of the
fibres represent `(0,1)`-forms along the maps `ob y`, the section represents `∂̄_J(ob y)`, and `J_y`
represents `ζ ↦ ζ ∘ j`. -/
theorem p1oll_chart (hχ : P1BvgHol χ) {hA' : DiscsInCharts A'} {C : P1ggCentre} {R : ℝ}
    (hR : 0 < R) (hδ : 0 < C.δ 0) (hC : P1olbHemi C) (hRr : R ≤ p1olbRad C) {x : ULift.{1} O}
    {τ : ULift.{1} O → p1ggcO C.W R} {σ : p1ggcO C.W R → ULift.{1} O} {Wb : Set (ULift.{1} O)}
    (hxW : x ∈ Wb) (hτ : (saUPolyR hO o₀).IsScDiffeoOn (p1ggcPoly C.W hR) τ σ Wb (τ '' Wb))
    (hrep : ∀ y ∈ Wb, p1ggcRep C R (ob y) (τ y))
    (hex : ∀ y v, ∃ ζ, Rp y v ζ) (huq : ∀ y v w ζ, Rp y v ζ → Rp y w ζ → v = w)
    (hS : P1ollSec ob χ p A' δs h0s hmonos x)
    (h1 : P1bvgOut Φ ob Rp χ p hA' δs h0s hmonos x)
    (h2 : P1bvgIn Φ ob Rp χ p hA' δs h0s hmonos x)
    {g : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1} (hg : ∀ y, Rp y (g y) ((ob y).dbar jStd))
    {J : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → p1fLU Φ y.down.1.1}
    (hJ : ∀ y v ζ, Rp y v ζ → Rp y (J y v) fun q => (ζ q).comp ((ob y).dom.j.J q))
    {f : ULift.{1} O → P1bgY (O := O) Φ} (hf : ∀ y, p1bgP Φ (f y) = y)
    (hfg : ∀ y, (f y).down.1.2 = (g y).1.down)
    {JF : ∀ y : ULift.{1} O, p1bgP (O := O) Φ ⁻¹' {y} → p1bgP (O := O) Φ ⁻¹' {y}}
    (hJF : ∀ y (k : p1bgP (O := O) Φ ⁻¹' {y}) (v : p1fLU Φ y.down.1.1),
      v.1.down = k.1.down.1.2 → (JF y k).1.down.1.2 = (-(J y v)).1.down) :
    P1ollIso (p1bgBundle hO o₀ DB) f (fun z y => p1olEvS (ob y) z) JF x := by
  obtain ⟨U, Λ, hUo, hxU, hUW, hΛ, H⟩ := p1oll_locIso hO o₀ DB hχ hR hxW hτ hrep hex huq hS h1 h2
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto C.A rfl
  have H' : ∀ y ∈ U, ∀ k : P1bgY (O := O) Φ, p1bgP Φ k = y → ∀ (v : p1fLU Φ y.down.1.1) ζ,
      v.1.down = k.down.1.2 → Rp y v ζ → P1ollMod C (τ y).down.1 (p1olbCo (Λ.Φ k)) (ob y) ζ := by
    rintro _ hy k rfl v ζ hv hR'
    exact H k hy v ζ hv hR'
  have hP : ∀ y ∈ U, ∀ k : P1bgY (O := O) Φ, p1bgP Φ k = y →
      p1olbP C.W (p1olbFb C) R (Λ.Φ k) = τ y := by
    rintro _ hy k rfl
    exact (Λ.covers k hy).trans (congrFun hΛ _)
  refine ⟨C, G, R, hR, U, _, Λ, hδ, hC, hRr, hUo, hxU, fun a ha => ?_, fun z a ha => ?_,
    fun a ha k w hw => ?_⟩
  · rw [hΛ]
    refine p1olbK_ext (hP a ha _ (hf a)) ?_
    exact (H' a ha _ (hf a) (g a) _ (hfg a).symm (hg a)).uniq
      (p1oll_mod_section G (hrep a (hUW ha)) hRr)
  · rw [hΛ]
    exact p1olbT_rep C (hrep a (hUW ha)) z
  · let v : p1fLU Φ a.down.1.1 := ⟨⟨k.1.down.1.2⟩, (p1f_mem_LU Φ).2 (by
      have h := k.1.down.2
      have e : k.1.down.1.1 = a.down.1 := congrArg (fun z : ULift.{1} O => z.down.1) k.2
      rw [← e]
      exact h.2)⟩
    obtain ⟨ζ, hζ⟩ := hex a v
    have e1 := H' a ha k.1 k.2 v ζ rfl hζ
    have e2 := hJ a v ζ hζ
    have e4 : (JF a k).1.down.1.2 = (-(J a v)).1.down := hJF a k v rfl
    have e5 : (-(JF a k)).1.down.1.2 = (J a v).1.down := by
      have h := (isLinearMap_p1bgFib Φ a).map_neg (JF a k)
      refine h.trans ((congrArg Neg.neg e4).trans ?_)
      exact neg_neg (J a v).1.down
    have e6 := (H' a ha (-(JF a k)).1 (-(JF a k)).2 (J a v) _ e5.symm e2).uniq e1.cx
    have e7 : p1olbCo (Λ.Φ (-(JF a k)).1) = -p1olbCo (Λ.Φ (JF a k).1) := by
      have h := (Λ.fiber_linear a (Λ.ϕ a) ha rfl).map_neg (JF a k)
      exact congrArg (fun q : p1olbP C.W (p1olbFb C) R ⁻¹' {Λ.ϕ a} => p1olbCo q.1) h
    refine p1olbK_ext ((hP a ha _ (JF a k).2).trans (congrFun hΛ a).symm) ?_
    rw [p1olbJF_co, ← hw]
    exact neg_injective (e7.symm.trans e6)

end Chart

end GWMemoir
