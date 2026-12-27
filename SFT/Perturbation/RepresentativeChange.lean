import SFT.Perturbation.InductionZero
import SFT.Lift.PerturbationOriented
import SFT.SectionIndex.IndexSummary

/-!
# Change of the representative of the Cauchy–Riemann section

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 16.3.3, 16.3.18 and 15.3.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14 and 18.

Let `R`, `R'` be two representatives of the section `∂̄_J̃` of the bundle over the space of stable buildings. Near every object `x` of `R` there is a local strong bundle isomorphism `Φ` into the bundle of `R'` which respects the classes of the forms, and the section functors correspond to each other under `Φ`.

* `SBLocalization.isReducedOntoAtLevel_localIso_iff_of_data`: general position at one point is carried by a local strong bundle isomorphism, if `Λ'` has a local section structure near this point only;
* `exists_localIso_rep`: the local isomorphisms between two representatives;
* `isOver_pullΛ_of_rep`, `isInGeneralPositionAt_pullΛ_of_rep`: local section structures and general position at the solutions are carried from one representative to the other;
* `hasInd_rep_iff`: the index of a building does not depend on the representative;
* **`consistentPerturbationIndep`**: the notion of a consistent perturbation does not depend on the representative (`n ≥ 2`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology

noncomputable section

/-! ## 1. General position along a local isomorphism -/

namespace Polyfold

universe u

namespace SBLocalization

open StrongRetr MPolyfold Linearization15 StrongBundle

variable {A A' : SEP.{u}} {U : Set A.Obj} {U' : Set A'.Obj}
  (L : StrongBundle.LocalIso A.B A'.B U U')

open scoped Classical in
/-- **General position at a point along a local strong bundle isomorphism** (Definition 15.3.5 at one point), for a function `Λ'` which has a local section structure near the point `ϕ(x)`. -/
theorem isReducedOntoAtLevel_localIso_iff_of_data {f : A.Obj → A.W} {f' : A'.Obj → A'.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hf' : A'.E.IsScFredholmSectionFunctor f')
    {Λ : A.W → ℚ≥0} {Λ' : A'.W → ℚ≥0}
    (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hΛL : ∀ w, A.P w ∈ U → Λ w = Λ' (L.Φ w))
    {x : A.X.PObj.Level 1} {x' : A'.X.PObj.Level 1} (d : LocalLinData A' Λ' x') (hxU : A.X.PObj.levelVal 1 x ∈ U)
    (hϕ : L.ϕ (A.X.PObj.levelVal 1 x) = A'.X.PObj.levelVal 1 x') :
    IsReducedOntoAtLevel f Λ x ↔ IsReducedOntoAtLevel f' Λ' x' := by
  set y := A.X.PObj.levelVal 1 x with hy
  set y' := A'.X.PObj.levelVal 1 x' with hy'
  have hy'U : y' ∈ U' := hϕ ▸ L.base.mapsTo hxU
  have hso : IsOpen (d.c.φ.source ∩ U') := d.c.φ.isOpen_source.inter L.isOpen_U'
  set c' := d.c.restrict inter_subset_left hso with hc'def
  have hc' : A'.B.IsChart c' := d.isChart.restrict inter_subset_left hso
  have hsub : c'.φ.source ⊆ U' := fun z hz => hz.2
  have hx' : y' ∈ c'.φ.source := ⟨d.mem, hy'U⟩
  set O' := d.O ∩ U' with hO'def
  have hO' : IsOpen O' := d.isOpen.inter L.isOpen_U'
  have hrep' : IsLocalRepOn A' Λ' O' d.s d.σ := d.rep.mono hO' inter_subset_left
  have hsubO : c'.φ.source ⊆ O' := fun z hz => ⟨d.sub hz.1, hz.2⟩
  set c := L.transportChart c' hsub with hcdef
  have hx : y ∈ c.φ.source := ⟨hxU, by rw [mem_preimage, hϕ]; exact hx'⟩
  have hrep : IsLocalRepOn A Λ (isoSet L O') (fun i => isoSec L (d.s i)) d.σ :=
    isLocalRepOn_isoSec L hΛL hO' inter_subset_right hrep'
  have hcsub : c.φ.source ⊆ isoSet L O' := fun z hz => ⟨hz.1, hsubO hz.2⟩
  let dx' : LocalLinData A' Λ' x' := ⟨O', hO', d.k, d.s, d.σ, hrep', c', hc', hsubO, hx'⟩
  let dx : LocalLinData A Λ x :=
    ⟨isoSet L O', isOpen_isoSet L hO', d.k, fun i => isoSec L (d.s i), d.σ, hrep, c,
      L.isChart_transportChart c' hsub hc', hcsub, hx⟩
  have hsec : IsSection A.P f := hf.1.1.1
  have hsec' : IsSection A'.P f' := hf'.1.1.1
  -- the branches through `f(x)` and through `f'(x')`
  have hbr : ∀ i, isoSec L (d.s i) y = f y ↔ d.s i y' = f' y' := fun i => by
    have e1 : isoSec L (d.s i) y = L.Ψ (d.s i y') := by rw [isoSec, hϕ]
    have e2 : f y = L.Ψ (f' y') := by rw [hfL hxU]; simp only [Function.comp_apply, hϕ]
    rw [e1, e2]
    constructor
    · intro h
      have h1 : d.s i y' ∈ A'.P ⁻¹' U' := by
        change A'.P (d.s i y') ∈ U'
        rw [(hrep'.2.1 i).1 _ (hsubO hx')]; exact hy'U
      have h2 : f' y' ∈ A'.P ⁻¹' U' := by
        change A'.P (f' y') ∈ U'
        rw [hsec' y']; exact hy'U
      rw [← L.zero.right_inv _ h1, ← L.zero.right_inv _ h2, h]
    · intro h; rw [h]
  -- the chart operators
  have hl : levelLift c.φ 1 y = levelLift c'.φ 1 y' := levelLift_transportChart L hsub hϕ
  have hzU : c'.φ.model.E.toBase 1 (levelLift c'.φ 1 y') ∈ c'.U := by
    rw [A'.X.PObj.toBase_levelLift c'.isChart hx' (levelVal_mem x')]
    exact mem_U_of_mem_O c'.isRetraction (c'.r_image ▸ c'.φ.mapsTo_model _ hx')
  have hD : ∀ i, subDeriv c f (isoSec L (d.s i)) (levelLift c.φ 1 y) =
      subDeriv c' f' (d.s i) (levelLift c'.φ 1 y') := fun i => by
    rw [hl]
    exact subDeriv_transportChart L hsub hf'.1.1 hfL (hrep'.2.1 i) hc' hsubO hzU
  obtain ⟨k, V, T, hT⟩ := c'.φ.model.isPartialQuadrant
  constructor
  · intro H L' hL' ψ hψ hyψ m V' T' hT'
    rw [linearization_eq hf' dx'] at hL'
    obtain ⟨i, hi, rfl⟩ := (mem_support_linSumIntr_iff hsec' hrep'.1
      (fun j => (hrep'.2.1 j).1) hsubO hx' _).1 hL'
    have hL : toIntr c hx (subDeriv c f (isoSec L (d.s i)) (levelLift c.φ 1 y)) ∈
        (linearization f Λ x).support := by
      rw [linearization_eq hf dx]
      exact (mem_support_linSumIntr_iff hsec hrep.1 (fun j => (hrep.2.1 j).1) hcsub hx _).2
        ⟨i, (hbr i).2 hi, rfl⟩
    have hs := H _ hL c.φ c.isChart hx k V T hT
    rw [hD i] at hs
    rw [reducedTangentFiber_eq hψ hyψ T' c'.isChart hx' T hT' hT]
    exact (surjective_toIntr_transportChart_iff L hsub hϕ hx hx' _ T).1 hs
  · intro H L₀ hL₀ ψ hψ hyψ m V' T' hT'
    rw [linearization_eq hf dx] at hL₀
    obtain ⟨i, hi, rfl⟩ := (mem_support_linSumIntr_iff hsec hrep.1
      (fun j => (hrep.2.1 j).1) hcsub hx _).1 hL₀
    have hL : toIntr c' hx' (subDeriv c' f' (d.s i) (levelLift c'.φ 1 y')) ∈
        (linearization f' Λ' x').support := by
      rw [linearization_eq hf' dx']
      exact (mem_support_linSumIntr_iff hsec' hrep'.1 (fun j => (hrep'.2.1 j).1) hsubO hx'
        _).2 ⟨i, (hbr i).1 hi, rfl⟩
    have hs := H _ hL c'.φ c'.isChart hx' k V T hT
    rw [reducedTangentFiber_eq hψ hyψ T' c.isChart hx T hT' hT, hD i]
    exact (surjective_toIntr_transportChart_iff L hsub hϕ hx hx' _ T).2 hs

/-- A local section structure near `x` gives the data for the linearization at `x`. -/
theorem HasRepNear.nonempty_localLinData {Λ : A.W → ℚ≥0} {x : A.X.PObj.Level 1} (h : HasRepNear Λ (A.X.PObj.levelVal 1 x)) : Nonempty (LocalLinData A Λ x) := by
  obtain ⟨O, k, s, σ, hO, hxO, hrep⟩ := h
  obtain ⟨c, hc, hxc⟩ := StrongBundle.exists_chart_mem A.B (A.X.PObj.levelVal 1 x)
  exact ⟨⟨O, hO, k, s, σ, hrep, c.restrict (s := c.φ.source ∩ O) inter_subset_left (c.φ.isOpen_source.inter hO), (A.B.isChart_of_mem hc).restrict _ _, fun _ hy => hy.2, ⟨hxc, hxO⟩⟩⟩

end SBLocalization

/-! ## 2. The local isomorphisms between two representatives -/

namespace StrongPolyfoldBundle

open SBLocalization StrongPolyfoldBundleStructure

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z} {c : StrongPolyfoldBundle p}

/-- **Two representatives `a`, `b` of one section are locally isomorphic**: near every object `x` of `a` there is a local strong bundle isomorphism `Φ` into the bundle of `b` with `Γ_b([Φ(w)]) = Γ_a([w])`, and `F_a = Φ⁻¹ ∘ F_b ∘ ϕ`. -/
theorem SectionRep.exists_localIso_rep {a b : SectionRep c} (h : (⟦a⟧ : ScSection c) = ⟦b⟧) (x : a.S.A.Obj) :
    ∃ (f : a.S.A.Obj → b.S.A.Obj) (g : b.S.A.Obj → a.S.A.Obj) (Φ : a.S.A.W → b.S.A.W) (Ψ : b.S.A.W → a.S.A.W) (U : Set a.S.A.Obj) (U' : Set b.S.A.Obj), a.S.A.B.IsLocalIso₂ b.S.A.B f g Φ Ψ U U' ∧ x ∈ U ∧
      (∀ w, a.S.A.P w ∈ U → b.S.Γ (b.S.A.E.toEpGroupoid.π (Φ w)) = a.S.Γ (a.S.A.E.toEpGroupoid.π w)) ∧ EqOn a.F (Ψ ∘ b.F ∘ f) U ∧ ∀ y ∈ U, b.g (f y) = a.g y := by
  obtain ⟨hf, -⟩ : SectionRep.Rel a b := Quotient.exact h
  obtain ⟨f, g, Φ, Ψ, U, U', h1, hx, h2⟩ := (Quotient.exact (a.hS.trans b.hS.symm) : Equiv a.S b.S).exists_isLocalIso₂ x
  have ha := a.hF.1.1
  have hb := b.hF.1.1
  have hg : ∀ y ∈ U, b.g (f y) = a.g y := fun y hy => by
    have e1 := b.S.p_Γ_π (Φ (a.F y))
    rw [h2 _ (by rw [ha y]; exact hy), a.S.p_Γ_π, ha y, h1.covers (show a.S.A.P (a.F y) ∈ U by rw [ha y]; exact hy), ha y] at e1
    exact e1.symm
  refine ⟨f, g, Φ, Ψ, U, U', h1, hx, h2, fun y hy => ?_, hg⟩
  have hy' : a.S.A.P (a.F y) ∈ U := by rw [ha y]; exact hy
  have e2 : b.S.A.P (Φ (a.F y)) = f y := (h1.covers hy').trans (congrArg f (ha y))
  have e3 : b.S.A.E.toEpGroupoid.π (b.F (f y)) = b.S.A.E.toEpGroupoid.π (Φ (a.F y)) := by
    apply b.S.Γ.injective
    rw [h2 _ hy', ← a.comm y, ← b.comm (f y), ← hf]
    exact congrArg a.f (hg y hy)
  have e4 : b.F (f y) = Φ (a.F y) := by
    obtain ⟨q, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 e3
    have hs' : q.1.2 = b.F (f y) := hs
    have ht' : b.S.A.E.μ q = Φ (a.F y) := ht
    have hsσ : b.S.A.X.src q.1.1 = f y := by rw [← (q.2 : b.S.A.P q.1.2 = b.S.A.X.src q.1.1), hs', hb (f y)]
    have htσ : b.S.A.X.tgt q.1.1 = f y := by rw [← b.S.A.E.P_μ q, ht', e2]
    calc b.F (f y) = b.F (b.S.A.X.tgt q.1.1) := by rw [htσ]
      _ = b.S.A.E.μ (EpStrongBundle.sectionPair hb q.1.1) := b.hF.2 _
      _ = b.S.A.E.μ q := b.S.A.E.μ_congr (Prod.ext rfl (by
            change b.F (b.S.A.X.src q.1.1) = q.1.2
            rw [hsσ, hs']))
      _ = Φ (a.F y) := ht'
  change a.F y = Ψ (b.F (f y))
  rw [e4]
  exact (h1.left_inv hy').symm

end StrongPolyfoldBundle

end Polyfold

/-! ## 3. Consistent perturbations -/

namespace SFT

open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization Polyfold.StrongBundle
open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R R' : CRRep δ}

/-- **Local section structures over an open set** in one representative give local section structures in the other: the first condition on a consistent perturbation does not depend on the representative. -/
theorem isOver_pullΛ_of_rep (h : (⟦R⟧ : ScSection (crBundle (buildingsData δ) holdsForSmall_true fibreTransitions)) = ⟦R'⟧) {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (hr : (scPlusGermClass R.S.A).IsOver (R.over 𝒰) (pullΛ R Λ)) : (scPlusGermClass R'.S.A).IsOver (R'.over 𝒰) (pullΛ R' Λ) := by
  refine ⟨isWFunctorOn_pullΛ R' Λ _, fun x' hx' => ?_⟩
  obtain ⟨f, g, Φ, Ψ, U, U', h1, hU, h2, -, h4⟩ := SectionRep.exists_localIso_rep h.symm x'
  obtain ⟨O, k, s, σ, hO, hxO, hrep⟩ := (scPlusGermClass R.S.A).hasRepNear (hr.2 (f x') (show R.g (f x') ∈ 𝒰 from (h4 x' hU).symm ▸ hx'))
  let L := h1.toLocalIso
  have hO' := hO.inter L.isOpen_U'
  exact ⟨isoSet L (O ∩ U'), k, _, σ, isOpen_isoSet L hO', ⟨hU, hxO, L.base.mapsTo hU⟩,
    isLocalRepOn_isoSec L (fun w hw => (congrArg Λ (h2 w hw)).symm) hO' inter_subset_right (hrep.mono hO' inter_subset_left)⟩

/-- **General position at the solutions does not depend on the representative.** -/
theorem isInGeneralPositionAt_pullΛ_of_rep (h : (⟦R⟧ : ScSection (crBundle (buildingsData δ) holdsForSmall_true fibreTransitions)) = ⟦R'⟧) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hF' : R'.S.A.E.IsScFredholmSectionFunctor R'.F) {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}
    (hr : (scPlusGermClass R.S.A).IsOver (R.over 𝒰) (pullΛ R Λ)) (hp : ∀ x, R.g x ∈ 𝒰 → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x) {x' : R'.S.A.Obj} (hx' : R'.g x' ∈ 𝒰) (hpos : 0 < pullΛ R' Λ (R'.F x')) :
    IsInGeneralPositionAt R'.F (pullΛ R' Λ) x' := by
  obtain ⟨f, g, Φ, Ψ, U, U', h1, hU, h2, h3, h4⟩ := SectionRep.exists_localIso_rep h.symm x'
  let L := h1.toLocalIso
  have hfx : R.g (f x') ∈ 𝒰 := (h4 x' hU).symm ▸ hx'
  have hval : pullΛ R Λ (R.F (f x')) = pullΛ R' Λ (R'.F x') := by
    rw [pullΛ, pullΛ, ← R.comm, ← R'.comm, (Quotient.exact h : SectionRep.Rel R R').1]
    exact congrArg (fun z => Λ (R'.f z)) (h4 x' hU)
  obtain ⟨hl, hred⟩ := hp (f x') hfx (hval ▸ hpos)
  have hl' : x' ∈ R'.S.A.X.PObj.levelSet 1 := (h1.base.mem_levelSet_iff hU 1).1 hl
  obtain ⟨d⟩ := HasRepNear.nonempty_localLinData (x := R.S.A.X.PObj.levelMk 1 (f x') hl) ((scPlusGermClass R.S.A).hasRepNear (hr.2 (f x') hfx))
  exact ⟨hl', (isReducedOntoAtLevel_localIso_iff_of_data (x := R'.S.A.X.PObj.levelMk 1 x' hl') L hF' hF h3 (fun w hw => (congrArg Λ (h2 w hw)).symm) d hU rfl).2 hred⟩

/-- **The index of a building does not depend on the representative.** -/
theorem hasInd_rep_iff (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hR' : ⟦R'⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building H 3 (δ.δ 0).δ} {i : ℤ} : HasInd R α i ↔ HasInd R' α i :=
  (index_formula hn hR).trans (index_formula hn hR').symm

/-- **The notion of a consistent perturbation does not depend on the representative of `∂̄_J̃`**: if `Λ` is a consistent perturbation over `𝒰` for the representative `R`, then also for the representative `R'`. -/
theorem consistentPerturbationIndep (hn : 2 ≤ n) : ConsistentPerturbationIndep δ := by
  intro R R' hR hR' 𝒰 Λ h
  have hRR := hR.trans hR'.symm
  exact { h with
    multi := isOver_pullΛ_of_rep hRR h.multi
    generalPos := fun x hx hpos => isInGeneralPositionAt_pullΛ_of_rep hRR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR').1 h.multi h.generalPos hx hpos }

end SFT
