import GWMemoir.Torus4ZS4
import Polyfold.Chapter15.TransversalityEquivalence

/-!
# Surjective fillings, Part I's `f'(x)` onto, and Definition 15.2.1 for `Λ₀`

HWZ, *Polyfold and Fredholm Theory* (2021), Definition 3.1.4 and Proposition 3.1.5 (fillings),
Definition 15.2.1 (p. 688) and Definition 15.3.5 (p. 693), for the trivial multisection `Λ₀`;
used for the model of `Z_{0,4}(T^{2n})` in `GWMemoir.Torus4ZM2`, `GWMemoir.Torus4ZM3`.

* `T4zmFillerOnto B f x₀`: a strong bundle chart centred at `x₀`, with `C = E₀`, and a filling `g`
  of the principal part of `f`, sc-smooth on `U`, with `Dg(0)` onto.
* **`t4zm_isLinSurjAt_of_fillerOnto`**: at a zero `x₀`, such data give Part I's "`f'(x₀)` onto"
  (`IsLinSurjAt`): `Tf(0) = Dg(0)|_{T₀O}` is onto `K₀` (Proposition 3.1.5 (1)) and it is the
  linearization `Lin(0)` of the chart (`fillerRestrict_eq_linAt`).
* `t4zm_fillerOnto_sigmaSection`: the data pass from a piece `g_i` to `sigmaSection g` at `(i, x)`.
* **`t4zm_isOntoAtLevel_of_isLinSurjAt`**: for an sc-Fredholm section functor `f` of a strong
  bundle over an ep-groupoid, Part I's "`f'(x)` onto" at a zero gives `T(f, Λ₀)(x)` onto
  (Definition 15.2.1): the one operator of the formal sum is `(f − 0)'(x)`, which is the
  linearization `Lin(z)` of any chart at `z` over `φ(x)`.
* `t4zm_mem_reduced_of_C_univ`: with a chart of `C = E₀` at `x`, every operator of `T(f, Λ₀)(x)`
  onto `W_x` is onto on the reduced tangent space (Definition 15.3.5).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace GWMemoir

open Polyfold StrongBundle StrongRetr

universe u v

/-! ### 1. Surjective fillings give `f'(x₀)` onto -/

section Bridge

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

variable (B f) in
/-- **A surjective filling at `x₀`**: a strong bundle chart `c` centred at `x₀` with `C = E₀`, and
a filling `g` of `f̂` (Definition 3.1.4), sc-smooth on `U`, with `Dg(0)` onto. -/
def T4zmFillerOnto (x₀ : X) : Prop :=
  ∃ (c : StrongBundleChart PX P) (_ : B.IsChart c) (_ : x₀ ∈ c.φ.source) (_ : c.φ x₀ = 0)
    (_ : c.φ.model.C = univ) (h0 : (0 : c.φ.model.E 0) ∈ c.U) (g : c.φ.model.E 0 → c.F 0)
    (_ : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f) g) (_ : IsScSmooth c.U g),
    Surjective (scDeriv c.U g 0)

/-- **`f'(x₀)` onto from a surjective filling** (Proposition 3.1.5 (1) of the book): at a zero
`x₀`, a filling `g` of `f̂` in a chart centred at `x₀` with `Dg(0)` onto gives `Lin(0) : T₀O → K₀`
onto. -/
theorem t4zm_isLinSurjAt_of_filling (hf : B.IsScSmoothSection f) {x₀ : X}
    (hz : IsZeroAt P f x₀) {c : StrongBundleChart PX P} (hc : B.IsChart c)
    (hxV : x₀ ∈ c.φ.source) (hφ0 : c.φ x₀ = 0) (h0 : (0 : c.φ.model.E 0) ∈ c.U)
    {g : c.φ.model.E 0 → c.F 0}
    (hfill : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f) g)
    (hg : IsScSmooth c.U g) (hs : Surjective (scDeriv c.U g 0)) :
    B.IsLinSurjAt f x₀ := by
  have hU := c.relOpen
  have hR := c.isRetraction
  obtain ⟨h0O, hfb0, hfK⟩ := c.zero_data hf.1 hxV hφ0 hz
  have hfillG := hfill.isFillingGerm
  have hg0 : g 0 = 0 := by
    rw [← hfillG.eq_on.self_of_nhds h0O]; exact hfb0
  set G₁ := ScNbhdGerm.ofSet hU.relOpen h0 with hG₁
  have hDg : IsSc1GermWith G₁ g (scDeriv c.U g) := hg.isSc1.isSc1GermWith_ofSet hU.relOpen h0
  have hG : G₁.U 0 ⊆ c.U := fun y hy => by
    rw [hG₁, ScNbhdGerm.ofSet_U, ScBanach.mem_lvlSet] at hy
    exact hy
  obtain ⟨h1, hSiff, -, -⟩ := hfillG.proposition_3_1_5 hU hR h0 hg0 h0O hfK hG hDg
  have hfr : IsSc1 c.U (c.principal f ∘ r c.R) := hf.principal_comp_r_isSc1 hc
  have hlin := hfillG.fillerRestrict_eq_linAt hU hR h0O hfr hDg h1
  refine ⟨c, hc, hxV, 0, by rw [map_zero, hφ0], fun k hk => ?_⟩
  have hkr : k ∈ rangeS (ρCLM hR h0) := by
    rw [mem_rangeS_ρCLM_iff hR h0O h0]
    rw [hφ0] at hk
    exact hk
  obtain ⟨x, hx⟩ := (hSiff.2 hs) ⟨k, hkr⟩
  exact ⟨x, (hlin x).symm.trans (congrArg Subtype.val hx)⟩

/-- `T4zmFillerOnto` at a zero gives `IsLinSurjAt`. -/
theorem t4zm_isLinSurjAt_of_fillerOnto (hf : B.IsScSmoothSection f) {x₀ : X}
    (hz : IsZeroAt P f x₀) (h : T4zmFillerOnto B f x₀) : B.IsLinSurjAt f x₀ := by
  obtain ⟨c, hc, hxV, hφ0, -, h0, g, hfill, hg, hs⟩ := h
  exact t4zm_isLinSurjAt_of_filling hf hz hc hxV hφ0 h0 hfill hg hs

end Bridge

/-! ### 2. Pieces of a disjoint union -/

section Sigma

variable {ι : Type*} {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, ParacompactSpace (X i)] {PX : ∀ i, MPolyfold (X i)}
  {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
  [∀ i, ParacompactSpace (Y i)] {p : ∀ i, Y i → X i}
  [∀ i x, AddCommGroup (p i ⁻¹' {x})] [∀ i x, Module ℝ (p i ⁻¹' {x})]
  {B : ∀ i, StrongBundle (PX i) (p i)}

/-- A surjective filling of a piece `g_i` at `x` is one of `sigmaSection g` at `(i, x)`, in the
pushed chart. -/
theorem t4zm_fillerOnto_sigmaSection (g : ∀ i, X i → Y i) {i : ι} {x : X i}
    (h : T4zmFillerOnto (B i) (g i) x) :
    T4zmFillerOnto (StrongBundle.sigma B) (sigmaSection g) (⟨i, x⟩ : Σ i, X i) := by
  obtain ⟨c, hc, hxV, hφ0, hC, h0, g', hfill, hgs, hs⟩ := h
  refine ⟨c.sigmaPush (B i).continuous, isChart_sigmaPush hc, ⟨x, hxV, rfl⟩, ?_, hC, h0, g', ?_,
    hgs, hs⟩
  · change MPolyfold.sigmaChart i c.φ ⟨i, x⟩ = 0
    rw [MPolyfold.sigmaChart_apply]; exact hφ0
  · change IsFilling2021 c.relOpen c.isRetraction h0
      ((c.sigmaPush (B i).continuous).principal (sigmaSection g)) g'
    rw [principal_sigmaPush]; exact hfill

/-- A chart of a piece with `C = E₀` at `x` pushes to one of the disjoint union at `(i, x)`. -/
theorem t4zm_chartUniv_sigma {i : ι} {x : X i}
    (h : ∃ c : StrongBundleChart (PX i) (p i), (B i).IsChart c ∧ x ∈ c.φ.source ∧
      c.φ.model.C = univ) :
    ∃ c : StrongBundleChart (MPolyfold.sigma PX) (sigmaBundleProj p),
      (StrongBundle.sigma B).IsChart c ∧ (⟨i, x⟩ : Σ i, X i) ∈ c.φ.source ∧
        c.φ.model.C = univ := by
  obtain ⟨c, hc, hxV, hC⟩ := h
  exact ⟨c.sigmaPush (B i).continuous, isChart_sigmaPush hc, ⟨x, hxV, rfl⟩, hC⟩

end Sigma

/-! ### 3. Definition 15.2.1 for `Λ₀` from `f'(x)` onto -/

section Onto

open Polyfold.SBLocalization MPolyfold

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-- In a chart, `(f̂ − 0̂) ∘ r` has the derivative of `f̂ ∘ r`. -/
theorem t4zm_subDeriv_zero (hf : A.B.IsScSmoothSection f) {c : StrongBundleChart A.X.PObj A.P}
    (hc : A.B.IsChart c) {z : c.φ.model.E 1} (hz : z ∈ c.φ.model.E.lvlSet c.U 1) :
    subDeriv c f (fiberZero A.P) z = scDeriv c.U (c.principal f ∘ r c.R) z := by
  have h1 := isSc1_sub_comp_r hf (isScPlusSectionOn_fiberZero isOpen_univ) hc (subset_univ _)
  have h2 : IsSc1 c.U (c.principal f ∘ r c.R) := hf.principal_comp_r_isSc1 hc
  unfold subDeriv
  refine scDeriv_eq_of_eqOn_relOpen c.relOpen h1 h2 subset_rfl subset_rfl (fun u hu => ?_) hz
  have hu' : c.φ.symm (r c.R u) ∈ c.φ.source :=
    c.φ.symm_mapsTo (c.r_mem_O hu)
  simp only [comp_apply]
  change c.principal f (r c.R u) - (c (fiberZero A.P (c.φ.symm (r c.R u)))).2 = _
  rw [c.snd_fiberZero hu', sub_zero]

/-- **`T(f, Λ₀)(x)` onto from Part I's `f'(x)` onto** (Definition 15.2.1, 2021 p. 688): at a zero
`x ∈ X₁` of an sc-Fredholm section functor, the one operator `(f − 0)'(x)` of the formal sum is
the linearization of a chart, which is onto when `f'(x)` is onto in some chart
(`IsLinSurjAt.linAt_surjective`). -/
theorem t4zm_isOntoAtLevel_of_isLinSurjAt (hf : A.E.IsScFredholmSectionFunctor f)
    {x : A.X.PObj.Level 1}
    (hx0 : f (A.X.PObj.levelVal 1 x) = fiberZero A.P (A.X.PObj.levelVal 1 x))
    (h : A.B.IsLinSurjAt f (A.X.PObj.levelVal 1 x)) :
    IsOntoAtLevel f (zeroMultisection A) x := by
  obtain ⟨c, hcm, hx⟩ := A.B.exists_chart_mem (A.X.PObj.levelVal 1 x)
  have hc : A.B.IsChart c := A.B.isChart_of_mem hcm
  have hz0 : IsZeroAt A.P f (A.X.PObj.levelVal 1 x) := hx0
  intro L hL
  rw [← (mem_support_linearization_zero_iff hf hc hx hx0 L).1 hL]
  refine (surjective_toIntr_subDeriv_iff hf.1.1 (isScPlusSectionOn_fiberZero isOpen_univ) hc
    (subset_univ _) hx hx0).2 ?_
  set z := levelLift c.φ 1 (A.X.PObj.levelVal 1 x) with hzdef
  have ha : c.φ.model.E.toBase 1 z = c.φ (A.X.PObj.levelVal 1 x) :=
    A.X.PObj.toBase_levelLift c.isChart hx (levelVal_mem x)
  have hzU : c.φ.model.E.toBase 1 z ∈ c.U :=
    mem_U_of_mem_O c.isRetraction (by rw [c.r_image, ha]; exact c.φ.mapsTo_model _ hx)
  intro k hk
  rw [ha] at hk
  obtain ⟨⟨v, hv⟩, hvk⟩ := h.linAt_surjective hf.1.1 hz0 hc hx ha k hk
  refine ⟨v, hv, ?_⟩
  rw [t4zm_subDeriv_zero hf.1.1 hc (by rw [ScBanach.mem_lvlSet]; exact hzU)]
  exact hvk

/-- **Reduced tangent space**: in a chart with `C = E₀` at `x`, an operator of `T(f, Λ₀)(x)`
which is onto `W_x` is onto on the reduced tangent space `T^R_xX` (Definition 15.3.5). -/
theorem t4zm_isInGeneralPosition
    (htr : ∀ x : A.X.PObj.Level 1, 0 < zeroMultisection A (f (A.X.PObj.levelVal 1 x)) →
      IsOntoAtLevel f (zeroMultisection A) x)
    (hC : ∀ x : A.X.PObj.Level 1, 0 < zeroMultisection A (f (A.X.PObj.levelVal 1 x)) →
      ∃ c : StrongBundleChart A.X.PObj A.P, A.B.IsChart c ∧
        A.X.PObj.levelVal 1 x ∈ c.φ.source ∧ c.φ.model.C = univ) :
    IsInGeneralPosition A f (zeroMultisection A) := by
  refine isInGeneralPosition_iff_exists.2 fun x hpos => ?_
  obtain ⟨c, hc, hx, hCu⟩ := hC x hpos
  obtain ⟨k, V, Tp, hT⟩ := c.φ.model.isPartialQuadrant
  refine ⟨c.φ, c.isChart, hx, k, V, Tp, hT, fun L hL w => ?_⟩
  obtain ⟨α, hα⟩ := htr x hpos L hL w
  exact ⟨⟨α, AffOrient.mem_reducedTangentFiber_of_C_univ c.isChart hx Tp hT hCu α⟩, hα⟩

end Onto

end GWMemoir
