import GWMemoir.P1Hp3
import GWMemoir.P1Hm9
import GWMemoir.P1Zb23

/-!
# The natural orientation over the charts of a family, and shrinkings

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101), for stable maps of genus `0` with three marked points and class `[ℙ¹]`.

Let `A` be bundle data over a chart `Φ` with the conditions `P1hmBd.Ok` (`GWMemoir.P1Hm8`).

* `P1hmBd.Ok.tame`, `.bump`, `.fr`, `p1hpBd_isSec`: the chart is tame, has sc-smooth bump
  functions, and `∂̄_J` over it is an sc-Fredholm section with tame germs;
* **`p1hpBd_exists`**, **`p1hpBd_unique`**: the natural orientation over the chart;
* **`P1hpOr.restr`**: the condition `P1hpOr` passes to nonempty open parts of the chart;
* **`p1hpBd_agree`**: the natural orientations over two charts correspond under every comparison;
* `p1hpGJ A x`: the structure `ξ ↦ -ξ ∘ j` on the space `L(x)`; **`p1hpGJ_geo`**: the pull-back of
  forms between two charts commutes with it.  There is no further condition on pairs of charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {d : ℝ}

/-! ## 1. Open parts of a chart -/

/-- Thin complements restrict to open sets. -/
theorem P1ohThin.sub {X : Type*} [TopologicalSpace X] {R : Set X} (h : P1ohThin R) {V : Set X}
    (hV : IsOpen V) : P1ohThin {v : V | v.1 ∈ R} where
  isOpen := h.isOpen.preimage continuous_subtype_val
  conn := by
    intro x W hW hxW
    obtain ⟨U, hU, hxU, hUW, hc⟩ := h.conn x.1 _ (hV.isOpenMap_subtype_val W hW) ⟨x, hxW, rfl⟩
    refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hxU, fun y hy => ?_, ?_⟩
    · obtain ⟨z, hz, e⟩ := hUW hy
      rwa [Subtype.ext e] at hz
    · have e : (Subtype.val ⁻¹' U ∩ {v : V | v.1 ∈ R} : Set V) = Subtype.val ⁻¹' (U ∩ R) := rfl
      rw [e]
      have hr : U ∩ R ⊆ range (Subtype.val : V → X) := fun y hy => by
        obtain ⟨z, -, e⟩ := hUW hy.1
        exact ⟨z, e⟩
      exact ⟨hc.nonempty.preimage' hr,
        hc.isPreconnected.preimage_of_isOpenMap Subtype.val_injective hV.isOpenMap_subtype_val hr⟩

section Restr

variable {B : P1zbB d} (V : Set B.O) [Nonempty V] (hV : IsOpen V)

/-- **The condition for the natural orientation passes to open parts of the chart.** -/
theorem P1hpOr.restr (hB : B.Good) (h : P1hpOr B) : P1hpOr (p1hmBR B V hV) where
  thin := h.thin.sub hV
  loc v hv hs := by
    have hp : ParacompactSpace V := B.P.paracompactSpace_subtype V
    have hs' : v.1 ∈ B.P.smoothSet := by
      obtain ⟨W, W', Λ, hq, e, -⟩ := (p1hmBR_locAt (A := B) V hV hB v).exists_cmp
      rw [← e]
      exact (Λ.mem_smoothSet_iff hq).1 hs
    obtain ⟨K, R, hR, y, hδ, hl⟩ := h.loc v.1 hv hs'
    exact ⟨K, R, hR, y, hδ, (p1hmBR_locAt (A := B) V hV hB v).trans hl⟩

end Restr

/-! ## 2. The natural orientation over one chart -/

section One

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ : (t4gCat Ob haut).Uniformizer} {A : P1hmBd Φ} {n : ℤ}

namespace P1hmBd.Ok

variable (h : A.Ok n)
include h

theorem tame : Φ.P.IsTame := MPolyfold.isTame_of_degIndex_eq_zero _ fun x => (h.chart x).1

theorem bump : Φ.P.AdmitsBumpFunctions :=
  MPolyfold.admitsBumpFunctions_of_quadDominated fun x => (h.chart x).2

/-- `∂̄_J` over the chart is an sc-Fredholm section with tame germs. -/
theorem fr : A.D.B.IsScFredholmSectionTame A.sec :=
  (isScFredholmSection_of_chartProps h.h47 h.hch).2

end P1hmBd.Ok

theorem p1hpBd_isSec (A : P1hmBd Φ) : IsSection A.D.p A.sec := fun x => A.D.p_lift x (A.g x)

/-- **The natural orientation of `∂̄_J` over a chart exists.** -/
theorem p1hpBd_exists (h : A.Ok n) (hO : P1hpOr A.toB) :
    ∃ o : P1hpFam (A := A.toB) h.fr, P1hpNat (A := A.toB) h.fr o :=
  p1hpNat_exists (A := A.toB) h.fr h.tame h.bump h.good (p1hpBd_isSec A) h.rep hO

/-- **It is unique.** -/
theorem p1hpBd_unique (h : A.Ok n) (hO : P1hpOr A.toB) {o o' : P1hpFam (A := A.toB) h.fr}
    (ho : P1hpNat (A := A.toB) h.fr o) (ho' : P1hpNat (A := A.toB) h.fr o') : o = o' :=
  p1hpNat_unique (A := A.toB) h.fr h.tame h.bump hO.thin ho ho'

/-- **The natural orientations over two charts correspond under every comparison** with forms. -/
theorem p1hpBd_agree {ι' : Type} {Ob' : ι' → Set (StableMap omS2 3 3 d)}
    {haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {Φ' : (t4gCat Ob' haut').Uniformizer} {A' : P1hmBd Φ'} {n' : ℤ} (h : A.Ok n) (h' : A'.Ok n')
    (hO : P1hpOr A.toB) {V : Set Φ.O} {V' : Set Φ'.O}
    {Λ : StrongBundle.LocalIso A.D.B A'.D.B V V'} (C : P1hpCmp (A := A.toB) (A' := A'.toB) Λ)
    {o : P1hpFam (A := A.toB) h.fr} {o' : P1hpFam (A := A'.toB) h'.fr}
    (ho : P1hpNat (A := A.toB) h.fr o) (ho' : P1hpNat (A := A'.toB) h'.fr o') {a : Φ.O}
    (ha : a ∈ V) (hs : a ∈ Φ.P.smoothSet) :
    o a hs = Λ.orxVia h.fr.toIsScFredholmSection h'.fr.toIsScFredholmSection
      (C.sec h'.good (p1hpBd_isSec A) (p1hpBd_isSec A') h.rep h'.rep)
      h.bump.hasScPlusSectionsThrough h'.bump.hasScPlusSectionsThrough ha hs
      (o' (Λ.ϕ a) ((Λ.mem_smoothSet_iff ha).1 hs)) :=
  p1hp_agree (A := A.toB) (A' := A'.toB) C h.good h'.good h.fr h'.fr _ h.tame h.bump h'.tame
    h'.bump hO.thin ho ho' ha hs

end One

/-! ## 3. The structure on `L(x)` and the transitions -/

section Geo

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The structure `ξ ↦ -ξ ∘ j`** on `L(x)`. -/
def p1hpGJ {Φ : (t4gCat Ob haut).Uniformizer} (A : P1hmBd Φ) (x : Φ.O) :
    A.D.rep.L x →L[ℝ] A.D.rep.L x := p1ohCj (A.D.fiber x) (p1hpJ A.toB x)

/-- Read on the fibre of the bundle it is `p1hpJ`. -/
theorem p1hpGJ_cj {Φ : (t4gCat Ob haut).Uniformizer} (A : P1hmBd Φ) (x : Φ.O) :
    p1ohCj (A.D.fiber x).symm (p1hpGJ A x) = p1hpJ A.toB x := by
  ext1 v
  obtain ⟨w, rfl⟩ := (A.D.fiber x).symm.surjective v
  rw [p1ohCj_apply]
  apply (A.D.fiber x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨v, rfl⟩ := (A.D.fiber x).surjective w
  rw [p1hpGJ, p1ohCj_apply, ContinuousLinearEquiv.symm_apply_apply]

variable {Φ Φ' : (t4gCat Ob haut).Uniformizer} {A : P1hmBd Φ} {A' : P1hmBd Φ'}

/-- **The map `t : L(x) → L'(y)` is the pull-back of forms** (`GWMemoir.P1zbGeo` for two charts). -/
def P1hpGeo (A : P1hmBd Φ) (A' : P1hmBd Φ') {x : Φ.O} {y : Φ'.O}
    (t : A.D.rep.L x →L[ℝ] A'.D.rep.L y) : Prop :=
  ∀ (k : A.D.K) (hk : A.D.p k = x) (k' : A'.D.K) (hk' : A'.D.p k' = y),
    A'.D.fiber y ⟨k', hk'⟩ = t (A.D.fiber x ⟨k, hk⟩) →
      ∀ (f : (Φ.obj (A.D.p k)).1.Iso (Φ'.obj (A'.D.p k')).1) (ξ), A.Rep k ξ →
        A'.Rep k' (f.symm.φ.pullbackForm ξ)

/-- A map of the spaces `L(x) → L'(y)` which is the pull-back of forms, read on the fibres. -/
theorem p1hp_geo_rep (hA : A.toB.Good) {x : Φ.O} {y : Φ'.O}
    {t : A.D.rep.L x →L[ℝ] A'.D.rep.L y} (ht : P1hpGeo A A' t)
    (f : (Φ.obj x).1.Iso (Φ'.obj y).1) (v) (ξ) (h : P1hpRep A.toB x v ξ) :
    P1hpRep A'.toB y ((((A'.D.fiber y).symm : _ →L[ℝ] _).comp
      (t.comp (A.D.fiber x : _ →L[ℝ] _))) v) (f.symm.φ.pullbackForm ξ) := by
  obtain ⟨k, rfl⟩ := v
  let w : A'.D.p ⁻¹' {y} := (A'.D.fiber y).symm (t (A.D.fiber (A.D.p k) ⟨k, rfl⟩))
  change P1hpRep A'.toB y w _
  intro g
  have e : A'.D.fiber y ⟨w.1, w.2⟩ = t (A.D.fiber _ ⟨k, rfl⟩) :=
    (A'.D.fiber y).apply_symm_apply _
  have h1 := ht k rfl w.1 w.2 e (f.trans g) ξ ((p1hpRep_iff hA k ξ).1 h)
  rw [p1zb_pull_via f (f.trans g) ξ] at h1
  have e2 : (f.symm.trans (f.trans g)).symm.φ.pullbackForm (f.symm.φ.pullbackForm ξ) =
      g.symm.φ.pullbackForm (f.symm.φ.pullbackForm ξ) :=
    p1zb_pull_congr _ _ (fun y => f.φ.φ.apply_symm_apply (g.φ.φ.symm y)) _
  rwa [e2] at h1

/-- **Maps which are the pull-back of forms, in both directions, commute with `ξ ↦ -ξ ∘ j`.** -/
theorem p1hpGJ_geo (hA : A.toB.Good) (hA' : A'.toB.Good) {x : Φ.O} {y : Φ'.O}
    (h : Nonempty ((Φ.obj x).1.Iso (Φ'.obj y).1))
    {t : A.D.rep.L x →L[ℝ] A'.D.rep.L y} {s : A'.D.rep.L y →L[ℝ] A.D.rep.L x}
    (ht : P1hpGeo A A' t) (hs : P1hpGeo A' A s) (v) :
    t (p1hpGJ A x v) = p1hpGJ A' y (t v) := by
  obtain ⟨f⟩ := h
  obtain ⟨v, rfl⟩ := (A.D.fiber x).surjective v
  have h1 := p1hpJ_comm (A := A.toB) (A' := A'.toB) hA hA' f _ _
    (fun v ξ => p1hp_geo_rep hA ht f v ξ) (fun w ξ hw => p1hp_geo_rep hA' hs f.symm w ξ hw) v
  have h2 := congrArg (A'.D.fiber y) h1
  have e1 : p1hpGJ A x (A.D.fiber x v) = A.D.fiber x (p1hpJ A.toB x v) := p1ohCj_apply _ _ _
  have e2 := p1ohCj_apply (A'.D.fiber y) (p1hpJ A'.toB y)
    ((A'.D.fiber y).symm (t (A.D.fiber x v)))
  rw [ContinuousLinearEquiv.apply_symm_apply] at e2
  rw [e1]
  exact (((A'.D.fiber y).apply_symm_apply _).symm.trans h2).trans e2.symm

end Geo

end GWMemoir
