import GWMemoir.General.AnafunctorRestriction
import GWMemoir.General.StabilizationLabels
import GWMemoir.General.StableCurvesType
import GWMemoir.General.LiftedCocycle

/-!
# The stabilized domains of stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8: for `2g + m ≥ 3` the map
`γ : Z_{g,m,A} → M̄_{g,m}` assigns to the class of a stable map `(S, j, M, D, u)` the class of the stable noded surface
which is obtained from `(S, j, M, D)` by contracting the unstable components.

* `MarkedSurface.orderedIso`: an isomorphism of noded surfaces, with ordered marked points as labelled points.
* `StabilizationChoice`: a stable map with a stabilization `E : γ → S` of its domain.
* **`stabilizationFunctor`**: the functor to the category of stable noded surfaces, which depends on these choices; the
  value on an isomorphism `f` of stable maps is the unique isomorphism `ψ` with `E' ∘ ψ = f ∘ E`.
* `exists_stabilizationChoice`: every stable map with `2g + m ≥ 3` has a stabilization.
* `StabilizationChoice.mem_moduliBar`: the class of the stabilization lies in `M̄_{g,m}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

open NodalSurface MarkedSurface

/-! ## 1. Ordered marked points -/

/-- **An isomorphism of noded surfaces with ordered marked points**, as an isomorphism of labelled surfaces. -/
def MarkedSurface.orderedIso {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) :
    MarkedSurface.Iso (ofOrdered X) (ofOrdered Y) :=
  ⟨⟨f.φ, f.holo, fun i => i.elim0, f.nodes⟩, fun l => (image_singleton (f := f.φ)).trans (congrArg _ (f.marked l))⟩

lemma MarkedSurface.orderedIso_φ {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) (x : X.S) :
    (orderedIso f).φ x = f.φ x := rfl

lemma ncard_marks_ofOrdered {m : ℕ} (X : NodalSurface m) : (ofOrdered X).marks.ncard = m := by
  have e : (ofOrdered X).marks = range X.marked := by
    ext x
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact ⟨i, (mem_singleton_iff.1 hi).symm⟩
    · rintro ⟨i, rfl⟩
      exact mem_iUnion.2 ⟨i, mem_singleton (X.marked i)⟩
  have h1 : (range X.marked).ncard = m := by
    rw [← image_univ, ncard_image_of_injective _ X.marked.injective, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact (congrArg ncard e).trans h1

/-- **The type of the stabilization**: `M̄_{g,m}`. -/
theorem MarkedSurface.StabilizesTo.mk_mem_moduliBar {m : ℕ} {X : NodalSurface m} {γ : MarkedSurface (Fin m)} {E : γ.X.S → X.S}
    (h : StabilizesTo (ofOrdered X) γ E) (h1 : γ.Admissible) (h2 : γ.IsStable) :
    Moduli.mk γ h1 h2 ∈ typeSet (L := Fin m) X.arithGenus fun _ => 1 :=
  ⟨γ, h1, h2, rfl, h.arithGenus_eq (admissible_ofOrdered X), fun l =>
    (h.ncard_eq (admissible_ofOrdered X) l).trans (ncard_singleton (X.marked l))⟩

/-! ## 2. The functor -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

variable (om m δ) in
/-- **A stable map with a stabilization of its domain**, a stable noded surface with a name. -/
structure StabilizationChoice : Type 1 where
  /-- The stable map. -/
  map : (stableMaps om m δ).Obj
  /-- The stable noded surface. -/
  curve : StableCurveObj (Fin m)
  /-- The inclusion of the stable components. -/
  incl : curve.1.surf.X.S → map.1.dom.S
  stab : StabilizesTo (ofOrdered map.1.dom) curve.1.surf incl

namespace StabilizationChoice

variable (s t r : StabilizationChoice om m δ)

variable {s t r} in
/-- **The isomorphism of the stabilizations** of an isomorphism of stable maps. -/
def iso (f : StableMap.Iso s.map.1 t.map.1) : MarkedSurface.Iso s.curve.1.surf t.curve.1.surf :=
  (s.stab.existsUnique_iso t.stab (admissible_ofOrdered _) s.curve.1.stable t.curve.1.stable (orderedIso f.φ)).choose

variable {s t r}

lemma incl_iso (f : StableMap.Iso s.map.1 t.map.1) (y : s.curve.1.surf.X.S) :
    t.incl ((iso f).φ y) = f.φ.φ (s.incl y) :=
  (s.stab.existsUnique_iso t.stab (admissible_ofOrdered _) s.curve.1.stable t.curve.1.stable
    (orderedIso f.φ)).choose_spec.1 y

lemma iso_unique (f : StableMap.Iso s.map.1 t.map.1) (ψ : MarkedSurface.Iso s.curve.1.surf t.curve.1.surf)
    (h : ∀ y, t.incl (ψ.φ y) = f.φ.φ (s.incl y)) : iso f = ψ :=
  (s.stab.existsUnique_iso t.stab (admissible_ofOrdered _) s.curve.1.stable t.curve.1.stable (orderedIso f.φ)).unique
    (incl_iso f) h

/-- The morphism of the stabilizations of a morphism of stable maps (the unit if the source and the target are not the
stable maps of `s`, `t`). -/
def mor (φ : (stableMaps om m δ).Mor) (s t : StabilizationChoice om m δ) : (stableCurves (Fin m)).Mor := by
  classical
  exact if h : s.map = (stableMaps om m δ).toGroupoidStr.src φ ∧ t.map = (stableMaps om m δ).toGroupoidStr.tgt φ then
    stableCurveMor (iso (morIso φ h.1.symm h.2.symm)) else (stableCurves (Fin m)).toGroupoidStr.unit s.curve

lemma mor_eq {φ : (stableMaps om m δ).Mor} (hs : (stableMaps om m δ).toGroupoidStr.src φ = s.map)
    (ht : (stableMaps om m δ).toGroupoidStr.tgt φ = t.map) : mor φ s t = stableCurveMor (iso (morIso φ hs ht)) := by
  unfold mor
  rw [dif_pos ⟨hs.symm, ht.symm⟩]

end StabilizationChoice

open StabilizationChoice

variable (om m δ) in
/-- **The stabilization of the domains of stable maps**, as a functor which depends on the choice of the stabilizations. -/
def stabilizationFunctor : Anafunctor.{1, 1} (stableMaps om m δ).toGroupoidStr (stableCurves (Fin m)).toGroupoidStr where
  St := StabilizationChoice om m δ
  base s := s.map
  obj s := s.curve
  mor := StabilizationChoice.mor
  src_mor φ s t hs ht := by rw [mor_eq hs.symm ht.symm]; rfl
  tgt_mor φ s t hs ht := by rw [mor_eq hs.symm ht.symm]; rfl
  mor_comp φ ψ s t r hc hs ht hr := by
    have hs' := ((stableMaps om m δ).toGroupoidStr.src_comp φ ψ hc).trans hs.symm
    have hr' := ((stableMaps om m δ).toGroupoidStr.tgt_comp φ ψ hc).trans hr.symm
    rw [mor_eq hs' hr', mor_eq (hc.trans ht.symm) hr.symm, mor_eq hs.symm ht.symm]
    refine Eq.trans (congrArg stableCurveMor ?_) (stableCurveComp_mk _ _).symm
    rw [morIso_comp hs.symm ht.symm (hc.trans ht.symm) hr.symm]
    refine iso_unique _ _ fun y => ?_
    exact (incl_iso _ _).trans (congrArg _ (incl_iso _ _))
  mor_unit s := by
    rw [mor_eq ((stableMaps om m δ).toGroupoidStr.src_unit _) ((stableMaps om m δ).toGroupoidStr.tgt_unit _)]
    exact congrArg stableCurveMor (iso_unique _ (MarkedSurface.Iso.refl _) fun y => rfl)

/-- **Every stable map with `2g + m ≥ 3` has a stabilization of its domain.** -/
theorem exists_stabilizationChoice (a : (stableMaps om m δ).Obj) (h : 3 ≤ 2 * a.1.dom.arithGenus + m) :
    ∃ s : StabilizationChoice om m δ, s.map = a := by
  have h1 : 3 ≤ 2 * (ofOrdered a.1.dom).X.arithGenus + (ofOrdered a.1.dom).marks.ncard := by
    rw [ncard_marks_ofOrdered]; exact h
  obtain ⟨γ, E, h2, h3, h4⟩ := exists_stabilizesTo (admissible_ofOrdered a.1.dom) h1
  exact ⟨⟨a, (⟨γ, h3, h4⟩, none), E, h2⟩, rfl⟩

/-- **The class of the stabilization** lies in `M̄_{g,m}`. -/
theorem StabilizationChoice.mem_moduliBar (s : StabilizationChoice om m δ) {g : ℤ} (h : s.map.1.dom.arithGenus = g) :
    s.curve ∈ curvesIn (typeSet (L := Fin m) g fun _ => 1) := by
  subst h
  exact s.stab.mk_mem_moduliBar s.curve.1.adm s.curve.1.stable

/-- Two stabilizations of isomorphic stable maps are isomorphic. -/
theorem StabilizationChoice.π_curve_eq {s t : StabilizationChoice om m δ}
    (h : (stableMaps om m δ).toGroupoidStr.π s.map = (stableMaps om m δ).toGroupoidStr.π t.map) :
    (stableCurves (Fin m)).π s.curve = (stableCurves (Fin m)).π t.curve := by
  obtain ⟨f⟩ := (namedCategory_π_eq_iff le_rfl _ _).1 h
  exact (stableCurves_π_eq_iff _ _).2 ⟨iso f⟩

end GWMemoir.General
