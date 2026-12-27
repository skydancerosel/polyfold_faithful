import SFT.Perturbation.EndDepth
import SFT.Building.BundlePolyfold
import Polyfold.Chapter9.LocalPartitionsBump
import Polyfold.Chapter10.StrongBundleLocalIso
import Polyfold.Chapter15.RestrictedClassCollarWitness
import Polyfold.Chapter16.PolyfoldSections

/-!
# End-blind multisections as a class given by germs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.3, §18.1; HWZ, *Polyfold and Fredholm Theory*, Definitions 13.2.1, 13.2.9, 13.2.10.

Let `a` be a representative of an sc-smooth section of the strong bundle `ℰ_J → 𝒮` over the stable buildings, with the strong bundle `A` over an ep-groupoid. A multisection is *end-blind near `x`* if in a chart at the building of `x` it has a local section structure `(s_i)` such that the forms `s_i(α)`
vanish at depth `> L - 1` in the discs at the free punctures, and near the nodes and the interface pairs of `x`, and such that `s_i(α) = s_i(α')` whenever `α`, `α'` have the same domain and agree to depth `L`.

* **`ChartTriv a x`**: a trivialization of `A` near `x` by a chart of `ℰ_J`: a local strong bundle isomorphism `Φ` onto an open part of the bundle `K → O` of a full chart, compatible with the classes of the pairs `(α, e)`; `ChartTriv.pt`: the point of `O`, `ChartTriv.form`: the vectors of `A` over `y` as forms along the
  building.
* `SameForm`: two forms agree along `[y] ↦ [y]`; `ChartTriv.IsBlind`: the condition on a section; `ChartTriv.IsBlindFn`: the condition `β(y) = β(y')` on a function.
* **`ebClass a : MultisectionGermClass a.S.A`**: `Λ` belongs to the class at `x` if for all trivializations and all discs there is such a section structure; the class of the trivial multisection, closed under `⊕` and `β ⊙ ·`.
* **`ChartTriv.isBlindRep_change`**: for one trivialization, the condition for one system of discs implies that for every other one (D1.1).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor

/-! ## 1. Products with functions which are sc-smooth on an open set -/

namespace Polyfold.SBLocalization

open StrongBundle MPolyfold

universe u

variable {A : SEP.{u}}

/-- **The product of a function sc-smooth on `U` and an sc⁺-section on `U`.** -/
theorem IsScPlusSectionOn.sectionSmul_on {s : A.Obj → A.W} {U : Set A.Obj} (hU : IsOpen U) (h : IsScPlusSectionOn A s U) (hs : IsSection A.P s) {f : A.Obj → ℝ}
    (hf : A.X.PObj.IsScSmoothOn realPolyfold f U) : IsScPlusSectionOn A (Polyfold.sectionSmul A.P f s) U := by
  have hval : ∀ (c : StrongBundleChart A.X.PObj A.P) {y : A.Obj}, y ∈ c.φ.source → (c (Polyfold.sectionSmul A.P f s y)).2 = f y • (c (s y)).2 := fun c y hy => by
    rw [sectionSmul_apply hs]
    exact (c.fiber_linear y hy).map_smul (f y) ⟨s y, hs y⟩
  refine isScPlusSectionOn_of_localRepOne hU (fun y _ => hs.sectionSmul y) fun x hx => ?_
  obtain ⟨c, hc, hxc⟩ := exists_chart_mem_source A x
  refine ⟨c, hc, hxc, fun y hy => ?_, ?_⟩
  · rw [hval c hy.2]
    obtain ⟨a, ha⟩ := h.mem_range hc hy
    exact ⟨f y • a, by rw [map_smul, ha]⟩
  have hL := h.isScSmoothRetractMap_localRepOne hU hc x
  have hrep : EqOn (fun z => ((localRepOne c s z).1, f (c.φ.symm z) • (localRepOne c s z).2)) (localRepOne c (Polyfold.sectionSmul A.P f s)) (c.φ '' (U ∩ c.φ.source)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hz : c.φ y ∈ c.φ.model.O := c.φ.mapsTo_model y hy.2
    have hzs : c.φ.symm (c.φ y) = y := c.φ.symm_apply_apply hy.2
    have hy' : c.φ.symm (c.φ y) ∈ U ∩ c.φ.source := by rw [hzs]; exact hy
    refine Prod.ext ?_ (c.F.toBase_injective 1 ?_)
    · change (localRepOne c s (c.φ y)).1 = (c (Polyfold.sectionSmul A.P f s (c.φ.symm (c.φ y)))).1
      rw [localRepOne_fst hs hz, c.fst_apply (by rw [hs.sectionSmul]; exact hy'.2), hs.sectionSmul, hzs]
    · change c.F.toBase 1 (f (c.φ.symm (c.φ y)) • (localRepOne c s (c.φ y)).2) = c.F.toBase 1 (Function.invFun (c.F.toBase 1) (c (Polyfold.sectionSmul A.P f s (c.φ.symm (c.φ y)))).2)
      rw [map_smul, toBase_localRepOne_snd_of_mem c (h.mem_range hc hy'), hval c hy'.2]
      obtain ⟨a, ha⟩ := h.mem_range hc hy'
      exact (Function.invFun_eq ⟨f (c.φ.symm (c.φ y)) • a, by rw [map_smul, ha]⟩).symm
  have hf1 := LocalPart.real_chart_on hf c.isChart (hU.inter c.φ.isOpen_source) subset_rfl
  refine IsScSmoothRetractMap.congr ⟨fun z hz => ?_, fun R hR => ?_⟩ hrep
  · exact c.smul_mem_strongShiftOne (hL.mapsTo hz) _
  · have hUR := R.isScDomain
    have h1 := hL.comp_isScSmooth R hR
    have h2 := (hf1.comp_isScSmooth R hR).smul hUR (h1.snd hUR)
    exact ((h1.fst hUR).scPair hUR h2).congr hUR fun _ _ => rfl

end Polyfold.SBLocalization

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

/-! ## 2. Forms in a chart -/

namespace ChartData

variable {X : ChartData δ}

/-- The free punctures of the centre. -/
abbrev freePts (X : ChartData δ) : Set X.Srf.S := X.B.neg ∪ X.B.pos

/-- **A system of discs at the free punctures**: holomorphic coordinates `z` with `z = 0` at the puncture. -/
def IsDiscs (X : ChartData δ) (d : X.Srf.S → OpenPartialHomeomorph X.Srf.S ℂ) : Prop := ∀ z ∈ X.freePts, X.Srf.IsHolChart (d z) z

/-- The discs of the chart. -/
theorem isDiscs_chart (X : ChartData δ) : X.IsDiscs X.𝓕.𝔅.chart := fun z _ => X.isHolChart_discs z

/-- **The nodes and the interface pairs of `Ψ(p)`**: the nodal points of the central surface at which `p` is not glued. -/
def openNodes (p : X.Sp 0) : Set X.Srf.S := X.Srf.nodalPts ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)

/-- The form vanishes at the points of `Ψ(p)` all representatives of which lie in `S`. -/
def VanishesOn {p : X.O} (S : Set X.Srf.S) (η : (glued p.1 p.2).mu δ 0) : Prop := ∀ ζ ∈ deep p.1 S, η.1 ζ = 0

/-- **The forms agree along `[y] ↦ [y]`.** -/
def SameForm {p p' : X.O} (η : (glued p.1 p.2).mu δ 0) (η' : (glued p'.1 p'.2).mu δ 0) : Prop :=
  ∀ e : (glued p.1 p.2).dom.Iso (glued p'.1 p'.2).dom, (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1), e.φ (pr p.1 y) = pr p'.1 y) → ∀ ζ v, η'.1 (e.φ ζ) (e.D ζ v) = η.1 ζ v

theorem VanishesOn.mono {p : X.O} {S S' : Set X.Srf.S} (h : S' ⊆ S) {η : (glued p.1 p.2).mu δ 0} (hη : VanishesOn S η) : VanishesOn S' η := fun ζ hζ => hη ζ (deep_mono _ h hζ)

theorem VanishesOn.zero {p : X.O} (S : Set X.Srf.S) : VanishesOn S (0 : (glued p.1 p.2).mu δ 0) := fun _ _ => rfl

theorem VanishesOn.add {p : X.O} {S : Set X.Srf.S} {η η' : (glued p.1 p.2).mu δ 0} (h : VanishesOn S η) (h' : VanishesOn S η') : VanishesOn S (η + η') := fun ζ hζ =>
  (congrArg₂ (· + ·) (h ζ hζ) (h' ζ hζ)).trans (add_zero _)

theorem VanishesOn.smul {p : X.O} {S : Set X.Srf.S} {η : (glued p.1 p.2).mu δ 0} (h : VanishesOn S η) (r : ℝ) : VanishesOn S (r • η) := fun ζ hζ =>
  (congrArg (r • ·) (h ζ hζ)).trans (smul_zero _)

theorem SameForm.zero {p p' : X.O} : SameForm (0 : (glued p.1 p.2).mu δ 0) (0 : (glued p'.1 p'.2).mu δ 0) := fun _ _ _ _ => rfl

theorem SameForm.add {p p' : X.O} {η η₁ : (glued p.1 p.2).mu δ 0} {η' η₁' : (glued p'.1 p'.2).mu δ 0} (h : SameForm η η') (h₁ : SameForm η₁ η₁') : SameForm (η + η₁) (η' + η₁') := fun e he ζ v =>
  congrArg₂ (· + ·) (h e he ζ v) (h₁ e he ζ v)

theorem SameForm.smul {p p' : X.O} {η : (glued p.1 p.2).mu δ 0} {η' : (glued p'.1 p'.2).mu δ 0} (h : SameForm η η') (r : ℝ) : SameForm (r • η) (r • η') := fun e he ζ v => congrArg (r • ·) (h e he ζ v)

end ChartData

open ChartData

/-! ## 3. Trivializations -/

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃))

/-- **A trivialization of the bundle `A` near `x` by a chart of `ℰ_J`**: a full chart `i` with the bundle `K → O`, and a strong bundle isomorphism `Φ : A|V → K|V'` over `ψ`, `x ∈ V`, such that `Γ([w])` is the class of the pair (building, form) of `Φ(w)`. -/
structure ChartTriv (x : a.S.A.Obj) where
  i : CRChart δ 𝒞
  ψ : a.S.A.Obj → i.X.Space
  ψinv : i.X.Space → a.S.A.Obj
  Φ : a.S.A.W → i.D.Total
  Φinv : i.D.Total → a.S.A.W
  V : Set a.S.A.Obj
  V' : Set i.X.Space
  iso : a.S.A.B.IsLocalIso₂ i.D.bundle ψ ψinv Φ Φinv V V'
  mem : x ∈ V
  orbit : ∀ w, a.S.A.P w ∈ V → a.S.Γ (a.S.A.E.toEpGroupoid.π w) = (formsFunctor δ).groupoid.π ((i.bundleChart 𝒬).obj (show (i.bundleChart 𝒬).K from Φ w))

namespace ChartTriv

variable {a} {x : a.S.A.Obj} (T : ChartTriv a x)

/-- The point of the chart. -/
abbrev pt (y : a.S.A.Obj) : T.i.X.O := (T.ψ y).down

open Classical in
/-- **The vectors of `A` over `y` as forms along the building `Ψ(ψ(y))`** (`0` if `y ∉ V`). -/
def form (y : a.S.A.Obj) : a.S.A.P ⁻¹' {y} →ₗ[ℝ] (glued (T.pt y).1 (T.pt y).2).mu δ 0 :=
  if hy : y ∈ T.V then (T.i.D.toForms (T.ψ y)).toLinearMap.comp (T.iso.fiber_linear y hy).choose else 0

theorem form_apply {y : a.S.A.Obj} (hy : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) (h : T.i.D.proj (T.Φ w) = T.ψ y) : T.form y w = T.i.D.toForms (T.ψ y) ⟨T.Φ w, h⟩ := by
  unfold form
  rw [dif_pos hy]
  exact congrArg (T.i.D.toForms (T.ψ y)) (Subtype.ext ((T.iso.fiber_linear y hy).choose_spec w))

/-- **The section `s` is end-blind on `V`**, for the discs `d` and the depth `L`: the forms vanish at depth `> L - 1` in the discs at the free punctures and near the nodes and the interface pairs of `x`, and they agree at two points of `V` with the same domain which agree to depth `L`. -/
structure IsBlind (d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ) (L : ℝ) (V : Set a.S.A.Obj) (s : a.S.A.Obj → a.S.A.W) : Prop where
  vanish : ∀ y ∈ V, ∀ w : a.S.A.P ⁻¹' {y}, w.1 = s y → VanishesOn (discPart d T.i.X.freePts (L - 1)) (T.form y w)
  same : ∀ y ∈ V, ∀ y' ∈ V, AgreesToDepth d L (T.pt y) (T.pt y') → ∀ (w : a.S.A.P ⁻¹' {y}) (w' : a.S.A.P ⁻¹' {y'}), w.1 = s y → w'.1 = s y' → SameForm (T.form y w) (T.form y' w')
  nodes : ∃ W : Set T.i.X.Srf.S, IsOpen W ∧ openNodes (T.pt x).1 ⊆ W ∧ ∀ y ∈ V, ∀ w : a.S.A.P ⁻¹' {y}, w.1 = s y → VanishesOn W (T.form y w)

/-- **The function `β` does not see the depth `> L`**: it is sc-smooth on `V`, and `β(y) = β(y')` for two points of `V` with the same domain which agree to depth `L`. -/
structure IsBlindFn (d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ) (L : ℝ) (V : Set a.S.A.Obj) (β : a.S.A.Obj → ℝ) : Prop where
  smooth : a.S.A.X.PObj.IsScSmoothOn realPolyfold β V
  same : ∀ y ∈ V, ∀ y' ∈ V, AgreesToDepth d L (T.pt y) (T.pt y') → β y = β y'

/-- `Λ` has an end-blind local section structure near `x`, for the trivialization `T` and the discs `d`. -/
def IsBlindRep (d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ) (Λ : a.S.A.W → ℚ≥0) : Prop :=
  ∃ (L : ℝ) (V : Set a.S.A.Obj) (k : ℕ) (s : Fin k → a.S.A.Obj → a.S.A.W) (σ : Fin k → ℚ≥0), IsOpen V ∧ x ∈ V ∧ V ⊆ T.V ∧ IsLocalRepOn a.S.A Λ V s σ ∧ ∀ j, T.IsBlind d L V (s j)

variable {T} {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} {L L' : ℝ} {V V' : Set a.S.A.Obj} {s s' : a.S.A.Obj → a.S.A.W}

theorem IsBlind.mono (h : T.IsBlind d L V s) (hL : L ≤ L') (hV : V' ⊆ V) : T.IsBlind d L' V' s where
  vanish y hy w hw := (h.vanish y (hV hy) w hw).mono (discPart_anti d _ (by linarith))
  same y hy y' hy' ha := h.same y (hV hy) y' (hV hy') (ha.anti hL)
  nodes := let ⟨W, h1, h2, h3⟩ := h.nodes; ⟨W, h1, h2, fun y hy => h3 y (hV hy)⟩

theorem IsBlindFn.mono {β : a.S.A.Obj → ℝ} (h : T.IsBlindFn d L V β) (hL : L ≤ L') (hVo : IsOpen V') (hV : V' ⊆ V) : T.IsBlindFn d L' V' β where
  smooth := h.smooth.mono hVo hV
  same y hy y' hy' ha := h.same y (hV hy) y' (hV hy') (ha.anti hL)

theorem IsBlind.congr (h : T.IsBlind d L V s) (he : EqOn s' s V) : T.IsBlind d L V s' where
  vanish y hy w hw := h.vanish y hy w (hw.trans (he hy))
  same y hy y' hy' ha w w' hw hw' := h.same y hy y' hy' ha w w' (hw.trans (he hy)) (hw'.trans (he hy'))
  nodes := let ⟨W, h1, h2, h3⟩ := h.nodes; ⟨W, h1, h2, fun y hy w hw => h3 y hy w (hw.trans (he hy))⟩

theorem isBlind_fiberZero : T.IsBlind d L V (fiberZero a.S.A.P) := by
  have key : ∀ (y) (w : a.S.A.P ⁻¹' {y}), w.1 = fiberZero a.S.A.P y → T.form y w = 0 := fun y w hw => by
    rw [show w = 0 from Subtype.ext hw, map_zero]
  refine ⟨fun y _ w hw => ?_, fun y _ y' _ _ w w' hw hw' => ?_, univ, isOpen_univ, subset_univ _, fun y _ w hw => ?_⟩
  · rw [key y w hw]; exact .zero _
  · rw [key y w hw, key y' w' hw']; exact .zero
  · rw [key y w hw]; exact .zero _

theorem IsBlind.add (h : T.IsBlind d L V s) (h' : T.IsBlind d L V s') (hs : IsSection a.S.A.P s) (hs' : IsSection a.S.A.P s') : T.IsBlind d L V (sectionAdd a.S.A.P s s') := by
  have key : ∀ (y) (w : a.S.A.P ⁻¹' {y}), w.1 = sectionAdd a.S.A.P s s' y → T.form y w = T.form y ⟨s y, hs y⟩ + T.form y ⟨s' y, hs' y⟩ := fun y w hw => by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (hw.trans (sectionAdd_apply hs hs' y)))
  obtain ⟨W, h1, h2, h3⟩ := h.nodes
  obtain ⟨W', h1', h2', h3'⟩ := h'.nodes
  refine ⟨fun y hy w hw => ?_, fun y hy y' hy' ha w w' hw hw' => ?_, W ∩ W', h1.inter h1', subset_inter h2 h2', fun y hy w hw => ?_⟩
  · rw [key y w hw]; exact (h.vanish y hy _ rfl).add (h'.vanish y hy _ rfl)
  · rw [key y w hw, key y' w' hw']; exact (h.same y hy y' hy' ha _ _ rfl rfl).add (h'.same y hy y' hy' ha _ _ rfl rfl)
  · rw [key y w hw]; exact ((h3 y hy _ rfl).mono inter_subset_left).add ((h3' y hy _ rfl).mono inter_subset_right)

theorem IsBlind.smul {β : a.S.A.Obj → ℝ} (h : T.IsBlind d L V s) (hβ : T.IsBlindFn d L V β) (hs : IsSection a.S.A.P s) : T.IsBlind d L V (sectionSmul a.S.A.P β s) := by
  have key : ∀ (y) (w : a.S.A.P ⁻¹' {y}), w.1 = sectionSmul a.S.A.P β s y → T.form y w = β y • T.form y ⟨s y, hs y⟩ := fun y w hw => by
    rw [← map_smul]
    exact congrArg _ (Subtype.ext (hw.trans (sectionSmul_apply hs y)))
  obtain ⟨W, h1, h2, h3⟩ := h.nodes
  refine ⟨fun y hy w hw => ?_, fun y hy y' hy' ha w w' hw hw' => ?_, W, h1, h2, fun y hy w hw => ?_⟩
  · rw [key y w hw]; exact (h.vanish y hy _ rfl).smul _
  · rw [key y w hw, key y' w' hw', hβ.same y hy y' hy' ha]; exact (h.same y hy y' hy' ha _ _ rfl rfl).smul _
  · rw [key y w hw]; exact (h3 y hy _ rfl).smul _

/-! ## 4. The rules for section structures -/

theorem IsBlindRep.congr {Λ Λ' : a.S.A.W → ℚ≥0} (h : T.IsBlindRep d Λ) (he : EqNear Λ' Λ x) : T.IsBlindRep d Λ' := by
  obtain ⟨L, V, k, s, σ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨O, e1, e2, e3⟩ := he
  have h6 := h4.mono (h1.inter e1) inter_subset_left
  exact ⟨L, V ∩ O, k, s, σ, h1.inter e1, ⟨h2, e2⟩, inter_subset_left.trans h3, ⟨h6.1, h6.2.1, h6.2.2.1, fun w hw => (e3 w hw.2).trans (h6.2.2.2 w hw)⟩, fun j => (h5 j).mono le_rfl inter_subset_left⟩

theorem isBlindRep_zero : T.IsBlindRep d (zeroMultisection a.S.A) := by
  classical
  refine ⟨0, T.V, 1, fun _ => fiberZero a.S.A.P, fun _ => 1, T.iso.base.isOpen_source, T.mem, subset_rfl, ⟨fun _ => one_pos, fun _ => isScPlusSectionOn_fiberZero T.iso.base.isOpen_source, by simp, fun w _ => ?_⟩, fun _ => isBlind_fiberZero⟩
  simp only [Finset.univ_unique, Finset.sum_singleton]
  unfold zeroMultisection
  congr 1

theorem IsBlindRep.add {Λ Λ' : a.S.A.W → ℚ≥0} (h : T.IsBlindRep d Λ) (h' : T.IsBlindRep d Λ') : T.IsBlindRep d (multisectionAdd Λ Λ') := by
  obtain ⟨L, V, k, s, σ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨L', V', k', s', σ', h1', h2', h3', h4', h5'⟩ := h'
  have hVV := h1.inter h1'
  have e : ∀ j, EqOn (extendZero V (s j)) (s j) V := fun j => (extendZero_eqOn (h4.2.1 j).1).symm
  have e' : ∀ j, EqOn (extendZero V' (s' j)) (s' j) V' := fun j => (extendZero_eqOn (h4'.2.1 j).1).symm
  refine ⟨max L L', V ∩ V', _, _, _, hVV, ⟨h2, h2'⟩, inter_subset_left.trans h3, isLocalRepOn_multisectionAdd hVV (fun j => isSection_extendZero V (s j)) (fun j => isSection_extendZero V' (s' j))
    (h4.extendZero.mono hVV inter_subset_left) (h4'.extendZero.mono hVV inter_subset_right), fun j => ?_⟩
  exact IsBlind.add (((h5 _).congr (e _)).mono (le_max_left _ _) inter_subset_left) (((h5' _).congr (e' _)).mono (le_max_right _ _) inter_subset_right) (isSection_extendZero V _) (isSection_extendZero V' _)

theorem IsBlindRep.smul {β : a.S.A.Obj → ℝ} {Λ : a.S.A.W → ℚ≥0} (hβ : ∃ (L : ℝ) (V : Set a.S.A.Obj), IsOpen V ∧ x ∈ V ∧ T.IsBlindFn d L V β) (h : T.IsBlindRep d Λ) : T.IsBlindRep d (multisectionSmulFun β Λ) := by
  obtain ⟨L, V, k, s, σ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨L', V', h1', h2', hβ⟩ := hβ
  have hVV := h1.inter h1'
  have e : ∀ j, EqOn (extendZero V (s j)) (s j) V := fun j => (extendZero_eqOn (h4.2.1 j).1).symm
  have h6 := h4.extendZero.mono hVV inter_subset_left
  have hs : ∀ j, IsSection a.S.A.P (extendZero V (s j)) := fun j => isSection_extendZero V _
  have hβ' := hβ.mono (le_max_right L L') hVV inter_subset_right
  exact ⟨max L L', V ∩ V', k, fun j => sectionSmul a.S.A.P β (extendZero V (s j)), σ, hVV, ⟨h2, h2'⟩, inter_subset_left.trans h3,
    ⟨h6.1, fun j => (h6.2.1 j).sectionSmul_on hVV (hs j) hβ'.smooth, h6.2.2.1, fun w hw => multisectionSmul_eq_sum_of_isLocalRepOn h6 hs (β (a.S.A.P w)) hw⟩,
    fun j => IsBlind.smul (((h5 j).congr (e j)).mono (le_max_left _ _) inter_subset_left) hβ' (hs j)⟩

theorem IsBlindRep.hasRepNear {Λ : a.S.A.W → ℚ≥0} (h : T.IsBlindRep d Λ) : HasRepNear Λ x := let ⟨_, V, k, s, σ, h1, h2, _, h4, _⟩ := h; ⟨V, k, s, σ, h1, h2, h4⟩

/-! ## 5. Independence of the discs -/

/-- **The condition does not depend on the discs.** -/
theorem isBlindRep_change {d' : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} (hd : T.i.X.IsDiscs d) (hd' : T.i.X.IsDiscs d') {Λ : a.S.A.W → ℚ≥0} (h : T.IsBlindRep d Λ) : T.IsBlindRep d' Λ := by
  obtain ⟨L, V, k, s, σ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨C, hC, hc⟩ := AgreesToDepth.change hd hd'
  have hL : 0 ≤ max L 1 - 1 := by linarith [le_max_right L 1]
  refine ⟨max L 1 + C, V, k, s, σ, h1, h2, h3, h4, fun j => ?_⟩
  have h6 := (h5 j).mono (le_max_left L 1) subset_rfl
  refine ⟨fun y hy w hw => (h6.vanish y hy w hw).mono ?_, fun y hy y' hy' ha => h6.same y hy y' hy' (((hc (max L 1) (by linarith)).2.2 _ _).2 ha), h6.nodes⟩
  have h7 := (hc _ hL).2.1
  rwa [show max L 1 - 1 + C = max L 1 + C - 1 by ring] at h7

/-- The same for functions. -/
theorem isBlindFn_change {d' : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} (hd : T.i.X.IsDiscs d) (hd' : T.i.X.IsDiscs d') {β : a.S.A.Obj → ℝ} (h : T.IsBlindFn d L V β) : ∃ L', T.IsBlindFn d' L' V β := by
  obtain ⟨C, hC, hc⟩ := AgreesToDepth.change hd hd'
  exact ⟨max L 0 + C, h.smooth, fun y hy y' hy' ha => h.same y hy y' hy' ((((hc (max L 0) (le_max_right _ _)).2.2 _ _).2 ha).anti (le_max_left _ _))⟩

end ChartTriv

/-! ## 6. The class -/

/-- **The class of the end-blind multisections**, given by germs: `Λ` belongs to the class at `x` if, for every trivialization of the bundle near `x` by a chart of `ℰ_J` and all discs at the free punctures, it has near `x` a local section structure whose sections vanish at large depth and near the nodes and interface
pairs of `x`, and agree at points with the same domain which agree to depth `L`. The functions of the class are those sc-smooth functions near `x` which do not see the depth `> L`. -/
def ebClass : MultisectionGermClass a.S.A where
  mem Λ x := HasRepNear Λ x ∧ ∀ (T : ChartTriv a x) (d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ), T.i.X.IsDiscs d → T.IsBlindRep d Λ
  fn β x := (∃ V, IsOpen V ∧ x ∈ V ∧ a.S.A.X.PObj.IsScSmoothOn realPolyfold β V) ∧
    ∀ (T : ChartTriv a x) (d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ), T.i.X.IsDiscs d → ∃ (L : ℝ) (V : Set a.S.A.Obj), IsOpen V ∧ x ∈ V ∧ T.IsBlindFn d L V β
  congr _ _ _ h he := ⟨h.1.congr he, fun T d hd => (h.2 T d hd).congr he⟩
  hasRepNear _ _ h := h.1
  zero x := ⟨(isScPlusMultisection_zeroMultisection a.S.A).hasRepNear x, fun _ _ _ => ChartTriv.isBlindRep_zero⟩
  add _ _ _ h h' := ⟨(scPlusGermClass a.S.A).add h.1 h'.1, fun T d hd => (h.2 T d hd).add (h'.2 T d hd)⟩
  smul := by
    rintro β Λ x ⟨⟨V', h1', h2', hβ⟩, hβT⟩ ⟨⟨V, k, s, σ, h1, h2, h4⟩, h⟩
    refine ⟨?_, fun T d hd => (h T d hd).smul (hβT T d hd)⟩
    have hVV := h1.inter h1'
    have h6 := h4.extendZero.mono hVV inter_subset_left
    have hs : ∀ j, IsSection a.S.A.P (extendZero V (s j)) := fun j => isSection_extendZero V _
    exact ⟨V ∩ V', k, fun j => sectionSmul a.S.A.P β (extendZero V (s j)), σ, hVV, ⟨h2, h2'⟩, h6.1, fun j => (h6.2.1 j).sectionSmul_on hVV (hs j) (hβ.mono hVV inter_subset_right), h6.2.2.1,
      fun w hw => multisectionSmul_eq_sum_of_isLocalRepOn h6 hs (β (a.S.A.P w)) hw⟩

/-- The trivial multisection is end-blind over every set, and constant functions are functions of the class. -/
theorem ebClass_witness (V : Set a.S.A.Obj) : (ebClass a).IsOver V (zeroMultisection a.S.A) ∧ ∀ (c : ℝ) (x : a.S.A.Obj), (ebClass a).fn (fun _ => c) x :=
  ⟨⟨(isWFunctor_zeroMultisection a.S.A).isWFunctorOn V, fun x _ => (ebClass a).zero x⟩, fun c x => ⟨⟨univ, isOpen_univ, mem_univ x, LocalPart.real_const isOpen_univ c⟩, fun _ _ _ =>
    ⟨0, univ, isOpen_univ, mem_univ x, LocalPart.real_const isOpen_univ c, fun _ _ _ _ _ => rfl⟩⟩⟩

end SFT
