import SFT.Marked.FloorOrientation
import SFT.Invariance.GermShift
import SFT.Invariance.FacePathDeco

/-!
# The orientation for a decoration which is continued in a chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11.1 and Sections 15.1–15.5; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §12.5.

Let `T` be a chart, `x` an object in it, and `d` a decoration of the building over `x`. In the chart `d` is continued to the buildings over all objects `y` of the chart, so there is an orientation of the linearizations of `∂̄_J̃` at every smooth `y`. It is continuous. It is in general not invariant under the morphisms, if an end lies over a bad orbit or if
an odd orbit occurs twice at the ends of one sign. No condition on the ends is needed here.

* `chartOr`: this orientation;
* **`isContOn_chartOr`**: it is continuous on the domain of the chart;
* **`chartOr_eq`**, `chartOr_eq_decoOrx`: at `y` it is the orientation of every decoration over `y` which belongs to `d` in the chart; `chartOr_self`: at `x` it is the one of `d`;
* `chartOr_eq_of_isListOrientation`: it agrees with an orientation which belongs to the lists of the orbits at the ends of `d`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The continued orientation -/

section General

variable {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞} {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hX : a.S.A.X.PObj.IsTame) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)

/-- **The orientation for the decoration `e` over `x`, continued in the chart `T`.** Outside of the chart the values play no role. -/
def contOrx {x₀ x : a.S.A.Obj} (T : ChartTriv a x₀) (hx : x ∈ T.V) (e : NumDeco bp (T.bld x)) (y : a.S.A.Obj) (hy : y ∈ a.S.A.X.PObj.smoothSet) : Orx a.F hF.2 y hy :=
  (orxLocEquiv hft hsec y hy).symm (triSec hF hft hsec (limOrx hX hF hft hsec (floorOrx hd hF hft hsec hn hb)) T hx ((ModelDeco.inTriv T hx).symm e.cls) y hy)

variable {hd hX hF hft hsec hn hb}

theorem orxLocEquiv_contOrx {x₀ x : a.S.A.Obj} (T : ChartTriv a x₀) (hx : x ∈ T.V) (e : NumDeco bp (T.bld x)) (y : a.S.A.Obj) (hy : y ∈ a.S.A.X.PObj.smoothSet) :
    orxLocEquiv hft hsec y hy (contOrx hd hX hF hft hsec hn hb T hx e y hy) = triSec hF hft hsec (limOrx hX hF hft hsec (floorOrx hd hF hft hsec hn hb)) T hx ((ModelDeco.inTriv T hx).symm e.cls) y hy := by
  rw [contOrx, Equiv.apply_symm_apply]

variable (hC : CentreContinuous hd hX hF hft hsec hn hb) {x₀ x y : a.S.A.Obj} {T : ChartTriv a x₀}
include hC

theorem isContOn_contOrx (hx : x ∈ T.V) (e : NumDeco bp (T.bld x)) : (orLocalTransportLoc hX hft).IsContOn T.V fun y hy => orxLocEquiv hft hsec y hy (contOrx hd hX hF hft hsec hn hb T hx e y hy) :=
  ((isFloorOrientation_floorOrx hC).isLimitOn_limOrx T hx ((ModelDeco.inTriv T hx).symm e.cls)).cont.congr fun y _ hy => (orxLocEquiv_contOrx T hx e y hy).symm

theorem contOrx_eq (hx : x ∈ T.V) (hy : y ∈ T.V) (hs : y ∈ a.S.A.X.PObj.smoothSet) {d : Deco bp (T.bld x)} {d₁ : Deco bp (T.bld y)} (h : T.Par d d₁) : contOrx hd hX hF hft hsec hn hb T hx d.num y hs = decoOrx hd hX hF hft hsec hn hb T hy hs d₁.num := by
  obtain ⟨e₀, e, e', rfl, rfl, h3, h4⟩ := h
  obtain ⟨m₀, r₀⟩ := (decoMap bp (T.pt x).2).exists_rel' e.toDeco.num
  obtain ⟨m₁, r₁⟩ := (decoMap bp (T.pt y).2).exists_rel m₀
  have h0 : e.toDeco.num = e.withM e.toDeco.num := NumDeco.eq_withM rfl
  have h5 : (decoMap bp (T.pt x).2).Rel (e₀.withM m₀) e.toDeco.num := h0 ▸ h3.withM r₀
  have h6 := h4.withM r₁
  rw [contOrx, triSec_of_mem _ hy, Equiv.symm_apply_apply, loc_symm_cls hx hy h5 h6]
  exact (decoOrx_numbering hC hy hs (rfl : (e'.withM m₁).toDeco = e'.toDeco.num.toDeco))

end General

/-! ## 2. The continued orientation for a representative of `∂̄_J̃` -/

variable {R : CRRep δ} (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))

theorem centreContinuous_rep : CentreContinuous hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint := centreContinuous_all _ _ _ _ _ _ _

/-- **The orientation for the decoration `d` over `x`, continued in the chart `T`.** -/
def chartOr {x₀ x : R.S.A.Obj} (T : ChartTriv R x₀) (hx : x ∈ T.V) (d : Deco 𝔉.basePoint (T.bld x)) (y : R.S.A.Obj) (hy : y ∈ R.S.A.X.PObj.smoothSet) : Orx R.F (isTameFredholm_rep hn hR).1.2 y hy :=
  contOrx hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint T hx d.num y hy

variable {𝔉} {x₀ x : R.S.A.Obj} (T : ChartTriv R x₀) (hx : x ∈ T.V) (d : Deco 𝔉.basePoint (T.bld x))

/-- **It is continuous on the domain of the chart.** -/
theorem isContOn_chartOr : (orLocalTransportLoc (isTame_rep R) (isTameFredholm_rep hn hR).2).IsContOn T.V fun y hy => orxLocEquiv (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) y hy (chartOr hn hR 𝔉 T hx d y hy) :=
  isContOn_contOrx (a := R) (bp := 𝔉.basePoint) (T := T) (hd := hR) (hX := isTame_rep R) (hF := (isTameFredholm_rep hn hR).1) (hft := (isTameFredholm_rep hn hR).2) (hsec := hasScPlusSectionsThrough_rep R) (hn := hn) (hb := 𝔉.isBased_basePoint) (centreContinuous_rep hn hR 𝔉) hx d.num

variable {T hx d}

/-- **At `y` it is the orientation for every decoration over `y` which belongs to `d`.** -/
theorem chartOr_eq_decoOrx {y : R.S.A.Obj} (hy : y ∈ T.V) (hs : y ∈ R.S.A.X.PObj.smoothSet) {d₁ : Deco 𝔉.basePoint (T.bld y)} (h : T.Par d d₁) :
    chartOr hn hR 𝔉 T hx d y hs = decoOrx hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint T hy hs d₁.num :=
  contOrx_eq (a := R) (bp := 𝔉.basePoint) (T := T) (hd := hR) (hX := isTame_rep R) (hF := (isTameFredholm_rep hn hR).1) (hft := (isTameFredholm_rep hn hR).2) (hsec := hasScPlusSectionsThrough_rep R) (hn := hn) (hb := 𝔉.isBased_basePoint) (centreContinuous_rep hn hR 𝔉) hx hy hs h

/-- The same statement for `repOr`, with the chart `T` around `y`. -/
theorem chartOr_eq {y : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ T.V) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) {d₁ : Deco 𝔉.basePoint (T.bld (R.S.A.X.PObj.levelVal 1 y))} (h : T.Par d d₁) :
    chartOr hn hR 𝔉 T hx d _ hs = repOr hn hR 𝔉 y (T.move hy) d₁ hs :=
  (chartOr_eq_decoOrx hn hR hy hs h).trans (decoOrx_move (a := R) (bp := 𝔉.basePoint) (T := T) (hd := hR) (hX := isTame_rep R) (hF := (isTameFredholm_rep hn hR).1) (hft := (isTameFredholm_rep hn hR).2) (hsec := hasScPlusSectionsThrough_rep R) (hn := hn) (hb := 𝔉.isBased_basePoint) hy hy hs d₁.num).symm

theorem _root_.SFT.ChartTriv.Par.refl (d : Deco 𝔉.basePoint (T.bld x)) : T.Par d d := by
  obtain ⟨e₀, h⟩ := (decoMap 𝔉.basePoint (T.pt x).2).exists_rel' d.num
  exact ⟨e₀, d.num, d.num, rfl, rfl, h, h⟩

/-- At `x` it is the orientation for `d`. -/
theorem chartOr_self {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (d : Deco 𝔉.basePoint (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    chartOr hn hR 𝔉 T T.mem d _ hs = repOr hn hR 𝔉 x T d hs := chartOr_eq hn hR T.mem hs (ChartTriv.Par.refl d)

/-- **It agrees with an orientation which belongs to the lists of the orbits at the ends of `d`.** -/
theorem chartOr_eq_of_isListOrientation {V : Set R.S.A.Obj} {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy} (ho : IsListOrientation R hn hR 𝔉 V (d.N.map (T.bld x).data.orbit) (d.P.map (T.bld x).data.orbit) o)
    {y : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ T.V) (hV : R.S.A.X.PObj.levelVal 1 y ∈ V) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) : chartOr hn hR 𝔉 T hx d _ hs = o _ hs := by
  obtain ⟨d₁, h⟩ := ChartTriv.exists_par (T := T) (R.S.A.X.PObj.levelVal 1 y) d
  exact (chartOr_eq_decoOrx hn hR hy hs h).trans (ho T hy hV hs d₁.num h.orbits)

end SFT
