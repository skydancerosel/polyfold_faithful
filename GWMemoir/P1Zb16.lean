import GWMemoir.P1Zb15

/-!
# Orientations over a disjoint union of charts

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 6.6.16 (p. 225) and the last
sentence of Theorem 12.5.3 (p. 594), for the strong bundle `⊔ K_i → ⊔ O_i` over a family of charts
and the section `(i, x) ↦ (i, g_i(x))`.

* `p1zbRs`: an orientation over the disjoint union read over the chart `O_i`; it is an orientation
  (`p1zbRs_isSectionOr`), complex where the given one is (`p1zbRs_cx`), and an orientation over the
  union is determined by its readings (`p1zbRs_ext`);
* `p1zbGlu`: the orientation over the disjoint union of given orientations over the charts, with
  **`p1zbGlu_isSectionOr`**, **`p1zbRs_glu`** (its readings are the given ones) and
  **`p1zbGlu_cx`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u v

section Sigma

variable {ι : Type*} {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, ParacompactSpace (X i)] {PX : ∀ i, MPolyfold (X i)}
  {Y : ι → Type v} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
  [∀ i, ParacompactSpace (Y i)] {p : ∀ i, Y i → X i}
  [∀ i x, AddCommGroup (p i ⁻¹' {x})] [∀ i x, Module ℝ (p i ⁻¹' {x})]
  (B : ∀ i, StrongBundle (PX i) (p i)) (pt : ∀ i, X i)

/-- The chart `O_i` as an open part of the disjoint union. -/
abbrev p1zbSg (i : ι) : StrongBundle.LocalIso (B i) (StrongBundle.sigma B) univ
    (range (Sigma.mk i)) := sigmaMkLocalIso B i (pt i)

variable {g : ∀ i, X i → Y i} {f : (Σ i, X i) → Σ i, Y i} (hfg : f = sigmaSection g)

include hfg in
theorem p1zbSg_eqOn (i : ι) :
    EqOn (g i) ((p1zbSg B pt i).Ψ ∘ f ∘ (p1zbSg B pt i).ϕ) univ := by
  subst hfg
  exact eqOn_piece B g i (pt i)

include hfg in
theorem p1zbSg_eqOn' (i : ι) :
    EqOn f ((p1zbSg B pt i).symm.Ψ ∘ g i ∘ (p1zbSg B pt i).symm.ϕ) (range (Sigma.mk i)) := by
  subst hfg
  exact eqOn_sigmaSection B g i (pt i)

variable (hf : (StrongBundle.sigma B).IsScFredholmSectionTame f)
  (hg : ∀ i, (B i).IsScFredholmSectionTame (g i)) (hX : (MPolyfold.sigma PX).IsTame)
  (hb : (MPolyfold.sigma PX).AdmitsBumpFunctions) (hXi : ∀ i, (PX i).IsTame)
  (hbi : ∀ i, (PX i).AdmitsBumpFunctions)

/-- **An orientation over the disjoint union, read over the chart `O_i`.** -/
def p1zbRs (i : ι) (o : ∀ x (hs : x ∈ (MPolyfold.sigma PX).smoothSet),
      Orx f hf.toIsScFredholmSection x hs) :
    ∀ x (hs : x ∈ (PX i).smoothSet), Orx (g i) (hg i).toIsScFredholmSection x hs :=
  p1zbRes (p1zbSg B pt i) (hg i).toIsScFredholmSection hf.toIsScFredholmSection
    (p1zbSg_eqOn B pt hfg i) (hbi i).hasScPlusSectionsThrough hb.hasScPlusSectionsThrough o

include hX hXi in
theorem p1zbRs_isSectionOr (i : ι) {o : ∀ x (hs : x ∈ (MPolyfold.sigma PX).smoothSet),
      Orx f hf.toIsScFredholmSection x hs} (ho : P1onIsSectionOr hf o) :
    P1onIsSectionOr (hg i) (p1zbRs B pt hfg hf hg hb hbi i o) := by
  refine (p1on_isSectionOr_iff (hXi i) (hbi i) (hg i) _).2 ?_
  rw [p1zbRs, p1zbRes_eq_pullOrx]
  exact p1on_isContOrOn_pullOrx (hXi i) (hbi i) (hg i) hX hb hf (p1zbSg B pt i)
    (p1zbSg_eqOn B pt hfg i) ho

/-- **An orientation over the disjoint union is determined by its readings.** -/
theorem p1zbRs_ext {o o' : ∀ x (hs : x ∈ (MPolyfold.sigma PX).smoothSet),
      Orx f hf.toIsScFredholmSection x hs}
    (h : ∀ i, p1zbRs B pt hfg hf hg hb hbi i o = p1zbRs B pt hfg hf hg hb hbi i o') : o = o' := by
  funext ⟨i, x⟩ hs
  have hs' : x ∈ (PX i).smoothSet :=
    ((p1zbSg B pt i).mem_smoothSet_iff (mem_univ x)).2 hs
  exact ((p1zbSg B pt i).orxVia _ _ _ _ _ (mem_univ x) hs').injective
    (congrFun (congrFun (h i) x) hs')

/-- **The orientation over the disjoint union of given orientations over the charts.** -/
def p1zbGlu (o : ∀ i x (hs : x ∈ (PX i).smoothSet), Orx (g i) (hg i).toIsScFredholmSection x hs) :
    ∀ x (hs : x ∈ (MPolyfold.sigma PX).smoothSet), Orx f hf.toIsScFredholmSection x hs :=
  fun x hs => (p1zbSg B pt x.1).symm.pullOrx hf.toIsScFredholmSection
    (hg x.1).toIsScFredholmSection (p1zbSg_eqOn' B pt hfg x.1) hb.hasScPlusSectionsThrough
    (hbi x.1).hasScPlusSectionsThrough (o x.1) x hs

theorem p1zbGlu_eq (o : ∀ i x (hs : x ∈ (PX i).smoothSet),
      Orx (g i) (hg i).toIsScFredholmSection x hs) (i : ι) (x : Σ i, X i)
    (hx : x ∈ range (Sigma.mk i)) (hs : x ∈ (MPolyfold.sigma PX).smoothSet) :
    p1zbGlu B pt hfg hf hg hb hbi o x hs = (p1zbSg B pt i).symm.orxVia hf.toIsScFredholmSection
      (hg i).toIsScFredholmSection (p1zbSg_eqOn' B pt hfg i) hb.hasScPlusSectionsThrough
      (hbi i).hasScPlusSectionsThrough hx hs
      (o i _ (((p1zbSg B pt i).symm.mem_smoothSet_iff hx).1 hs)) := by
  obtain ⟨z, rfl⟩ := hx
  exact dif_pos (mem_range_self z)

include hX hXi in
/-- **It is an orientation of the section.** -/
theorem p1zbGlu_isSectionOr {o : ∀ i x (hs : x ∈ (PX i).smoothSet),
      Orx (g i) (hg i).toIsScFredholmSection x hs} (ho : ∀ i, P1onIsSectionOr (hg i) (o i)) :
    P1onIsSectionOr hf (p1zbGlu B pt hfg hf hg hb hbi o) := by
  refine (p1on_isSectionOr_iff hX hb hf _).2 (isContOrOn_of_local_or isOpen_univ ?_)
  rintro ⟨i, z⟩ - -
  have h := p1on_isContOrOn_pullOrx hX hb hf (hXi i) (hbi i) (hg i) (p1zbSg B pt i).symm
    (p1zbSg_eqOn' B pt hfg i) (ho i)
  refine ⟨range (Sigma.mk i), mem_range_self z, h.congr_or fun x hx hs => ?_⟩
  refine Eq.trans (dif_pos hx) ?_
  exact (p1zbGlu_eq B pt hfg hf hg hb hbi o i x hx hs).symm

/-- **Its readings are the given orientations.** -/
theorem p1zbRs_glu (o : ∀ i x (hs : x ∈ (PX i).smoothSet),
      Orx (g i) (hg i).toIsScFredholmSection x hs) (i : ι) :
    p1zbRs B pt hfg hf hg hb hbi i (p1zbGlu B pt hfg hf hg hb hbi o) = o i := by
  funext x hs
  have hs' : (⟨i, x⟩ : Σ i, X i) ∈ (MPolyfold.sigma PX).smoothSet :=
    ((p1zbSg B pt i).mem_smoothSet_iff (mem_univ x)).1 hs
  have hg' : (p1zbSg B pt i).symm.ϕ ⟨i, x⟩ = x := sigmaMkLocalIso_g_mk B i (pt i) x
  have h1 := (p1zbSg B pt i).orxViaAt_symm (a := x) (x := ⟨i, x⟩) (hg i).toIsScFredholmSection
    hf.toIsScFredholmSection (p1zbSg_eqOn B pt hfg i) (p1zbSg_eqOn' B pt hfg i)
    (hbi i).hasScPlusSectionsThrough hb.hasScPlusSectionsThrough (mem_univ x) hs rfl hg'
  have h2 : p1zbGlu B pt hfg hf hg hb hbi o ⟨i, x⟩ hs' =
      (p1zbSg B pt i).symm.orxViaAt hf.toIsScFredholmSection (hg i).toIsScFredholmSection
        (p1zbSg_eqOn' B pt hfg i) hb.hasScPlusSectionsThrough (hbi i).hasScPlusSectionsThrough
        (mem_range_self x) hs' hg' (o i x hs) := by
    refine (p1zbGlu_eq B pt hfg hf hg hb hbi o i ⟨i, x⟩ (mem_range_self x) hs').trans ?_
    have key : ∀ (y : X i) (hy : y ∈ (PX i).smoothSet) (e : (p1zbSg B pt i).symm.ϕ ⟨i, x⟩ = y),
        (p1zbSg B pt i).symm.orxVia hf.toIsScFredholmSection (hg i).toIsScFredholmSection
          (p1zbSg_eqOn' B pt hfg i) hb.hasScPlusSectionsThrough (hbi i).hasScPlusSectionsThrough
          (mem_range_self x) hs'
          (o i _ (((p1zbSg B pt i).symm.mem_smoothSet_iff (mem_range_self x)).1 hs')) =
        (p1zbSg B pt i).symm.orxViaAt hf.toIsScFredholmSection (hg i).toIsScFredholmSection
          (p1zbSg_eqOn' B pt hfg i) hb.hasScPlusSectionsThrough (hbi i).hasScPlusSectionsThrough
          (mem_range_self x) hs' e (o i y hy) := by
      rintro _ _ rfl
      rfl
    exact key x hs hg'
  change (p1zbSg B pt i).orxViaAt (hg i).toIsScFredholmSection hf.toIsScFredholmSection
    (p1zbSg_eqOn B pt hfg i) (hbi i).hasScPlusSectionsThrough hb.hasScPlusSectionsThrough
    (mem_univ x) hs rfl (p1zbGlu B pt hfg hf hg hb hbi o ⟨i, x⟩ hs') = _
  rw [h2, h1]
  exact Equiv.apply_symm_apply _ _

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Type}
  {j : V → V → V} {T : S → (Σ i, X i) → V} {Ti : ∀ i, S → X i → V}
  {J : ∀ x, (sigmaBundleProj p ⁻¹' {x}) →L[ℝ] (sigmaBundleProj p ⁻¹' {x})}
  {Ji : ∀ i x, (p i ⁻¹' {x}) →L[ℝ] (p i ⁻¹' {x})}
  (hT : ∀ i z x, T z ⟨i, x⟩ = Ti i z x)
  (hJ : ∀ i x (v : p i ⁻¹' {x}) (w : sigmaBundleProj p ⁻¹' {(⟨i, x⟩ : Σ i, X i)}),
    w.1 = ⟨i, v.1⟩ → (J ⟨i, x⟩ w).1 = ⟨i, (Ji i x v).1⟩)

include hT hJ in
/-- **The readings of an orientation which is complex at `(i, x)`** are complex at `x`. -/
theorem p1zbRs_cx (i : ι) {o : ∀ x (hs : x ∈ (MPolyfold.sigma PX).smoothSet),
      Orx f hf.toIsScFredholmSection x hs} {x : X i} (hs : x ∈ (PX i).smoothSet)
    (h : ∀ hs', P1zbCx hf.toIsScFredholmSection j T J ⟨i, x⟩ hs' (o ⟨i, x⟩ hs')) :
    P1zbCx (hg i).toIsScFredholmSection j (Ti i) (Ji i) x hs
      (p1zbRs B pt hfg hf hg hb hbi i o x hs) :=
  P1zbCx.via (hf := (hg i).toIsScFredholmSection) (hf' := hf.toIsScFredholmSection)
    (p1zbSg B pt i) (p1zbSg_eqOn B pt hfg i) (hbi i).hasScPlusSectionsThrough
    hb.hasScPlusSectionsThrough (fun z b _ => (hT i z b).symm)
    (fun a _ v w hw => (hJ i a v w hw.symm).symm) (mem_univ x) hs (h _)

include hJ in
/-- The fibre structures in the summand `O_i`. -/
theorem p1zbSg_J (i : ι) (y y' : X i) (v : sigmaBundleProj p ⁻¹' {(⟨i, y⟩ : Σ i, X i)})
    (w : p i ⁻¹' {y'}) (e : y' = y) (hw : (p1zbSg B pt i).symm.Φ v = w.1) :
    (p1zbSg B pt i).symm.Φ (J ⟨i, y⟩ v) = (Ji i y' w).1 := by
  subst e
  obtain ⟨⟨i', k⟩, hv⟩ := v
  obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hv
  have h1 : (p1zbSg B pt i').symm.Φ ⟨i', k⟩ = k := sigmaMkLocalIso_Ψ_mk B i' (pt i') k
  have h2 : k = w.1 := h1.symm.trans hw
  have h3 := hJ i' y' w ⟨⟨i', k⟩, hv⟩ (congrArg (Sigma.mk i') h2)
  exact (congrArg (p1zbSg B pt i').symm.Φ h3).trans (sigmaMkLocalIso_Ψ_mk B i' (pt i') _)

include hT hJ in
/-- **The orientation over the disjoint union is complex at `(i, x)`** if the given one is at
`x`. -/
theorem p1zbGlu_cx (i : ι) {o : ∀ i x (hs : x ∈ (PX i).smoothSet),
      Orx (g i) (hg i).toIsScFredholmSection x hs} {x : X i}
    (h : ∀ hs, P1zbCx (hg i).toIsScFredholmSection j (Ti i) (Ji i) x hs (o i x hs))
    (hs' : (⟨i, x⟩ : Σ i, X i) ∈ (MPolyfold.sigma PX).smoothSet) :
    P1zbCx hf.toIsScFredholmSection j T J ⟨i, x⟩ hs'
      (p1zbGlu B pt hfg hf hg hb hbi o ⟨i, x⟩ hs') := by
  have hg' : (p1zbSg B pt i).symm.ϕ ⟨i, x⟩ = x := sigmaMkLocalIso_g_mk B i (pt i) x
  rw [p1zbGlu_eq B pt hfg hf hg hb hbi o i ⟨i, x⟩ (mem_range_self x) hs']
  refine P1zbCx.via (hf := hf.toIsScFredholmSection) (hf' := (hg i).toIsScFredholmSection)
    (T' := Ti i) (J' := Ji i) (p1zbSg B pt i).symm (p1zbSg_eqOn' B pt hfg i)
    hb.hasScPlusSectionsThrough (hbi i).hasScPlusSectionsThrough ?_ ?_ (mem_range_self x) hs' ?_
  · rintro z _ ⟨y, rfl⟩
    have e : (p1zbSg B pt i).symm.ϕ ⟨i, y⟩ = y := sigmaMkLocalIso_g_mk B i (pt i) y
    rw [e]
    exact hT i z y
  · rintro _ ⟨y, rfl⟩ v w hw
    have e : (p1zbSg B pt i).symm.ϕ ⟨i, y⟩ = y := sigmaMkLocalIso_g_mk B i (pt i) y
    exact p1zbSg_J B pt hJ i y _ v w e hw
  · have key : ∀ (y : X i) (hy : y ∈ (PX i).smoothSet), y = x →
        P1zbCx (hg i).toIsScFredholmSection j (Ti i) (Ji i) y hy (o i y hy) := by
      rintro y hy rfl
      exact h hy
    exact key _ _ hg'

end Sigma

end GWMemoir
