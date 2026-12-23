import GWMemoir.P1Hq1
import GWMemoir.Torus4ZM3
import Polyfold.Chapter15.LinearizationLocalIso
import Polyfold.Chapter12.OrientationGermSquare
import Polyfold.Chapter11.GraphChartsDiffeo

/-!
# Transfer of the inputs of Theorem 1.12 between two models near the solutions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); read
through the 2021 book, Definitions 15.2.1, 15.3.5 (pp. 688, 693) and 16.6.2 (p. 736).

Two models with sections `f`, `f'` and a relation `R` between their objects ("isomorphic stable
maps") which near every pair of related zeros is given by a local strong bundle isomorphism that
carries `f` to `f'`.  Then

* `P1hqMatch`: the data;
* **`P1hqMatch.generalPosition`**, **`P1hqMatch.transversal_of_gp`**: general position and transversality
  of the unperturbed section pass from the second model to the first;
* **`P1hqMatch.compact`**: so does compactness of the solution set.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.EpGroupoid MPolyfold StrongRetr StrongBundle

/-! ## 1. One local strong bundle isomorphism -/

section Local

variable {A A' : SEP.{1}} {f : A.Obj → A.W} {f' : A'.Obj → A'.W} {U : Set A.Obj}
  {U' : Set A'.Obj} (Λ : StrongBundle.LocalIso A.B A'.B U U')

/-- `Λ` maps zero vectors to zero vectors. -/
theorem p1hq_Φ_zero {x : A.Obj} (hx : x ∈ U) :
    Λ.Φ (fiberZero A.P x) = fiberZero A'.P (Λ.ϕ x) :=
  congrArg Subtype.val (Λ.fiber_linear x (Λ.ϕ x) hx rfl).map_zero

/-- `Λ⁻¹` maps zero vectors to zero vectors. -/
theorem p1hq_Ψ_zero {x : A.Obj} (hx : x ∈ U) :
    Λ.Ψ (fiberZero A'.P (Λ.ϕ x)) = fiberZero A.P x := by
  rw [← p1hq_Φ_zero Λ hx]
  exact Λ.zero.left_inv _ (by exact (congrArg (· ∈ U) (isSection_fiberZero (P := A.P) x)).mpr hx)

/-- A vector over `U` is zero iff its image is. -/
theorem p1hq_zeroMultisection (w : A.W) (hw : A.P w ∈ U) :
    zeroMultisection A w = zeroMultisection A' (Λ.Φ w) := by
  have e : w = fiberZero A.P (A.P w) ↔ Λ.Φ w = fiberZero A'.P (A'.P (Λ.Φ w)) := by
    rw [Λ.covers w hw, ← p1hq_Φ_zero Λ hw]
    refine ⟨fun h => congrArg Λ.Φ h, fun h => ?_⟩
    exact Λ.zero.injOn hw
      ((congrArg (· ∈ U) (isSection_fiberZero (P := A.P) (A.P w))).mpr hw) h
  unfold zeroMultisection
  by_cases h : w = fiberZero A.P (A.P w)
  · rw [if_pos h, if_pos (e.1 h)]
  · rw [if_neg h, if_neg (mt e.2 h)]

variable {Λ}

/-- The zeros of `f` in `U` are the points with `Λ(x)` a zero of `f'`. -/
theorem p1hq_zero_iff (h : EqOn f (Λ.Ψ ∘ f' ∘ Λ.ϕ) U) (hf' : IsSection A'.P f') {x : A.Obj}
    (hx : x ∈ U) : f x = fiberZero A.P x ↔ f' (Λ.ϕ x) = fiberZero A'.P (Λ.ϕ x) := by
  have e : f x = Λ.Ψ (f' (Λ.ϕ x)) := h hx
  have hm : A'.P (f' (Λ.ϕ x)) ∈ U' := by rw [hf' _]; exact Λ.base.mapsTo hx
  constructor
  · intro h0
    have h1 := congrArg Λ.Φ (e.symm.trans h0)
    rwa [Λ.zero.right_inv _ hm, p1hq_Φ_zero Λ hx] at h1
  · intro h0
    rw [e, h0, p1hq_Ψ_zero Λ hx]

/-- **General position at a point along a local strong bundle isomorphism.** -/
theorem p1hq_gp_at (hf : A.E.IsScFredholmSectionFunctor f)
    (hf' : A'.E.IsScFredholmSectionFunctor f') (h : EqOn f (Λ.Ψ ∘ f' ∘ Λ.ϕ) U) {x : A.Obj}
    (hx : x ∈ U) (hz : f x = fiberZero A.P x)
    (H : IsInGeneralPositionAt f' (zeroMultisection A') (Λ.ϕ x)) :
    IsInGeneralPositionAt f (zeroMultisection A) x := by
  have hpos : 0 < zeroMultisection A (f x) := by
    rw [zeroMultisection_pos_iff, hf.1.1.1 x]; exact hz
  obtain ⟨hy, H⟩ := H
  have hx1 := mem_levelSet_one_of_pos hf (isScPlusMultisection_zeroMultisection A) hpos
  exact ⟨hx1, (isReducedOntoAtLevel_localIso_iff Λ hf hf'
    (isScPlusMultisection_zeroMultisection A') h (p1hq_zeroMultisection Λ)
    (by rw [A.X.PObj.levelVal_levelMk]; exact hx)
    (by rw [A.X.PObj.levelVal_levelMk, A'.X.PObj.levelVal_levelMk])).2 H⟩

end Local

/-! ## 2. Matched models -/

section Match

variable {Y Z Y' Z' : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y']
  [TopologicalSpace Z'] {pr : Y → Z} {pr' : Y' → Z'}

/-- **Two models which agree near the solutions.**  `R x y` is a relation between the objects of the
two models (isomorphic stable maps).  It is compatible with the orbit spaces and with the
evaluations; every solution of one model is related to an object of the other; and near a related
pair of solutions it is given by a local strong bundle isomorphism which carries the section to the
section and the orientation to the orientation. -/
structure P1hqMatch (S : StrongPolyfoldBundleStructure pr) (S' : StrongPolyfoldBundleStructure pr')
    (f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2))
    (f' : S'.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2))
    {fS : S.A.Obj → S.A.W} {fS' : S'.A.Obj → S'.A.W} (hfF : S.A.B.IsScFredholmSection fS)
    (hfF' : S'.A.B.IsScFredholmSection fS') (hsec : S.A.B.HasScPlusSectionsThrough)
    (hsec' : S'.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy)
    (o' : ∀ y (hy : y ∈ S'.A.X.PObj.smoothSet), Orx fS' hfF' y hy)
    (R : S.A.Obj → S'.A.Obj → Prop) : Prop where
  orbit : ∀ x y x' y', R x y → R x' y' → (S.A.X.π x = S.A.X.π x' ↔ S'.A.X.π y = S'.A.X.π y')
  ev : ∀ x y, R x y → f x = f' y
  left : ∀ x, fS x = fiberZero S.A.P x → ∃ y, R x y
  right : ∀ y, fS' y = fiberZero S'.A.P y → ∃ x, R x y
  near : ∀ x y, R x y → (fS x = fiberZero S.A.P x ∨ fS' y = fiberZero S'.A.P y) →
    ∃ (U : Set S.A.Obj) (U' : Set S'.A.Obj) (Λ : StrongBundle.LocalIso S.A.B S'.A.B U U')
      (hx : x ∈ U) (h : EqOn fS (Λ.Ψ ∘ fS' ∘ Λ.ϕ) U), Λ.ϕ x = y ∧ (∀ z ∈ U, R z (Λ.ϕ z)) ∧
      ∀ hs : x ∈ S.A.X.PObj.smoothSet, o x hs = Λ.orxVia hfF hfF' h hsec hsec' hx hs
        (o' (Λ.ϕ x) ((Λ.mem_smoothSet_iff hx).1 hs))

variable {S : StrongPolyfoldBundleStructure pr} {S' : StrongPolyfoldBundleStructure pr'}
  {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
  {f' : S'.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
  {fS : S.A.Obj → S.A.W} {fS' : S'.A.Obj → S'.A.W} {hfF : S.A.B.IsScFredholmSection fS}
  {hfF' : S'.A.B.IsScFredholmSection fS'} {hsec : S.A.B.HasScPlusSectionsThrough}
  {hsec' : S'.A.B.HasScPlusSectionsThrough}
  {o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy}
  {o' : ∀ y (hy : y ∈ S'.A.X.PObj.smoothSet), Orx fS' hfF' y hy}
  {R : S.A.Obj → S'.A.Obj → Prop}

namespace P1hqMatch

variable (m : P1hqMatch S S' f f' hfF hfF' hsec hsec' o o' R)
include m

/-- Related objects are zeros simultaneously. -/
theorem zero_iff {x : S.A.Obj} {y : S'.A.Obj} (h : R x y) :
    fS x = fiberZero S.A.P x ↔ fS' y = fiberZero S'.A.P y := by
  constructor
  · intro hz
    obtain ⟨U, U', Λ, hx, he, rfl, -⟩ := m.near x y h (Or.inl hz)
    exact (p1hq_zero_iff he hfF'.1.1 hx).1 hz
  · intro hz
    obtain ⟨U, U', Λ, hx, he, rfl, -⟩ := m.near x y h (Or.inr hz)
    exact (p1hq_zero_iff he hfF'.1.1 hx).2 hz

/-- **General position passes from the second model to the first.** -/
theorem generalPosition (hF : S.A.E.IsScFredholmSectionFunctor fS)
    (hF' : S'.A.E.IsScFredholmSectionFunctor fS')
    (H : IsInGeneralPosition S'.A fS' (zeroMultisection S'.A)) :
    IsInGeneralPosition S.A fS (zeroMultisection S.A) := by
  refine (isInGeneralPosition_iff_forall_at hF (isScPlusMultisection_zeroMultisection _)).2
    fun x hpos => ?_
  have hz := t4zm_zero_of_pos hF.1.1.1 hpos
  obtain ⟨y, hxy⟩ := m.left x hz
  have hz' := (m.zero_iff hxy).1 hz
  obtain ⟨U, U', Λ, hx, he, rfl, -⟩ := m.near x y hxy (Or.inl hz)
  refine p1hq_gp_at hF hF' he hx hz
    ((isInGeneralPosition_iff_forall_at hF' (isScPlusMultisection_zeroMultisection _)).1 H _ ?_)
  rw [zeroMultisection_pos_iff, hF'.1.1.1 _]
  exact hz'

omit m in
/-- Transversality from general position (2021 Remark 15.3.6). -/
theorem transversal_of_gp (hF : S.A.E.IsScFredholmSectionFunctor fS)
    (H : IsInGeneralPosition S.A fS (zeroMultisection S.A)) :
    IsTransversal fS (zeroMultisection S.A) := fun x hpos =>
  have h1 := mem_levelSet_one_of_pos hF (isScPlusMultisection_zeroMultisection S.A) hpos
  ⟨hpos, h1, fun _ hL => H.surjective (x := S.A.X.PObj.levelMk 1 x h1) hpos hL⟩

/-- **The map of the solution sets** `|{f' = 0}| → |{f = 0}|` is continuous. -/
theorem exists_map : ∃ h : (S'.A.X.π '' {y | fS' y = fiberZero S'.A.P y}) → S.A.X.OrbitSpace,
    Continuous h ∧ ∀ x y (_ : R x y) (hy : fS' y = fiberZero S'.A.P y),
      h ⟨S'.A.X.π y, y, hy, rfl⟩ = S.A.X.π x := by
  have hex : ∀ ζ : (S'.A.X.π '' {y | fS' y = fiberZero S'.A.P y}), ∃ x y, R x y ∧
      S'.A.X.π y = ζ.1 := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨x, hx⟩ := m.right y hy
    exact ⟨x, y, hx, rfl⟩
  choose a b hab hb using hex
  have key : ∀ x y (hxy : R x y) (hy : fS' y = fiberZero S'.A.P y),
      S.A.X.π (a ⟨S'.A.X.π y, y, hy, rfl⟩) = S.A.X.π x := fun x y hxy hy =>
    (m.orbit _ _ _ _ (hab _) hxy).2 (hb _)
  refine ⟨fun ζ => S.A.X.π (a ζ), continuous_iff_continuousAt.2 ?_, key⟩
  rintro ⟨_, y, hy, rfl⟩
  obtain ⟨x, hxy⟩ := m.right y hy
  obtain ⟨U, U', Λ, hx, he, rfl, hR, -⟩ := m.near x y hxy (Or.inr hy)
  intro W hW
  have hW : W ∈ 𝓝 (S.A.X.π x) := (congrArg (fun z => W ∈ 𝓝 z) (key x _ hxy hy)).mp hW
  obtain ⟨W', hWW, hWo, hxW⟩ := mem_nhds_iff.1 hW
  have hO : IsOpen (U' ∩ Λ.g ⁻¹' (S.A.X.π ⁻¹' W')) :=
    Λ.base.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage Λ.isOpen_U'
      (hWo.preimage S.A.X.continuous_π)
  have hyO : Λ.ϕ x ∈ U' ∩ Λ.g ⁻¹' (S.A.X.π ⁻¹' W') :=
    ⟨Λ.base.mapsTo hx, by rw [mem_preimage, Λ.base.left_inv x hx]; exact hxW⟩
  rw [mem_map]
  refine mem_of_superset (((S'.A.X.proposition_7_1_8 _ hO).preimage
    continuous_subtype_val).mem_nhds ⟨_, hyO, rfl⟩) ?_
  rintro ⟨_, z, hz, rfl⟩ ⟨z', ⟨hz'U, hz'W⟩, e⟩
  refine hWW ?_
  have h1 : R (Λ.g z') z' := by
    have := hR _ (Λ.base.mapsTo_inv hz'U)
    rwa [Λ.base.right_inv z' hz'U] at this
  have h2 : S.A.X.π (a ⟨S'.A.X.π z, z, hz, rfl⟩) = S.A.X.π (Λ.g z') :=
    (m.orbit _ _ _ _ (hab _) h1).2 ((hb _).trans e.symm)
  change S.A.X.π (a ⟨S'.A.X.π z, z, hz, rfl⟩) ∈ W'
  rw [h2]
  exact hz'W

/-- **Compactness of the solution set passes from the second model to the first.** -/
theorem compact (H : IsCompact (S'.A.X.π '' {y | fS' y = fiberZero S'.A.P y})) :
    IsCompact (S.A.X.π '' {x | fS x = fiberZero S.A.P x}) := by
  obtain ⟨h, hc, hh⟩ := m.exists_map
  have := isCompact_iff_compactSpace.1 H
  have e : S.A.X.π '' {x | fS x = fiberZero S.A.P x} = range h := by
    ext ζ
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hxy⟩ := m.left x hx
      exact ⟨_, hh x y hxy ((m.zero_iff hxy).1 hx)⟩
    · rintro ⟨⟨_, y, hy, rfl⟩, rfl⟩
      obtain ⟨x, hxy⟩ := m.right y hy
      exact ⟨x, (m.zero_iff hxy).2 hy, (hh x y hxy hy).symm⟩
  rw [e]
  exact isCompact_range hc

end P1hqMatch

end Match

end GWMemoir
