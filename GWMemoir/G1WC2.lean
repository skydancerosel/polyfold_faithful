import GWMemoir.G1WC1
import Polyfold.Chapter15.ParametricGeneralPosition
import Polyfold.Chapter15.TransversalExtension

/-!
# The multisection of `P(4,6)`: transversality and general position

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 15.1.7,
15.2.1, 15.3.5.  `M` is locally sc-diffeomorphic to `ℝⁿ`.

In the product of the chart `x ↦ x - x₀` of the slice and a chart `c` of `M`, the section
`f − (σ, 0)` reads `(x, m') ↦ (g1wSub σ (x + x₀), 0)`, with `g1wSub σ (z, w) = (−σ(z), w)`.

## What is formalized (namespace `GWMemoir`)

* `isInGeneralPosition_of_forall_surjective`: over a base without boundary, general position is
  surjectivity of the operators of the linearization.
* `g1wCh p`, `isChart_g1wCh`: the chart of the bundle centred at `p`.
* `g1wSub σ`, `g1wSub_apply`, `g1wSub_deriv`: the local expression; at a zero of a branch its
  derivative is an isomorphism of negative determinant.
* **`subDeriv_g1wFM`**: the operator of `f − (σ, 0)` in the product chart is
  `(v, m') ↦ (D(g1wSub σ)(p) v, 0)`.
* **`g1w_linearization_chart`**: at a perturbed solution every operator of `T(f, Λ)` is onto and is
  `(v, m') ↦ (A v, 0)` in the chart, `A` an isomorphism of negative determinant;
  `mem_ker_toIntr_g1wProdOp`: its kernel consists of the vectors with coordinates `(0, m')`;
  `g1w_linearization_surjective_finrank_ker`: the dimension of the kernel is `n = dim M`;
  `g1w_linearization_bijective`: for `n = 0` it is an isomorphism.
* **`isInGeneralPosition_g1wLamW`**, `isTransversal_g1wLamW`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Polyfold Polyfold.MPolyfold Filter Module

open scoped ContDiff ComplexConjugate

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.SBLocalization Polyfold.StrongRetr
  Polyfold.Linearization15

/-! ### General position over a base without boundary -/

/-- **Over a base without boundary, general position is transversality**: it suffices that every
operator of the linearization is onto. -/
theorem isInGeneralPosition_of_forall_surjective {A : SEP.{0}} {f : A.Obj → A.W}
    {Λ : A.W → ℚ≥0} (hd : ∀ x, A.X.PObj.degIndex x = 0)
    (h : ∀ x : A.X.PObj.Level 1, 0 < Λ (f (A.X.PObj.levelVal 1 x)) →
      ∀ L ∈ (linearization f Λ x).support, Surjective L) : IsInGeneralPosition A f Λ := by
  refine isInGeneralPosition_iff_exists.2 fun x hpos => ?_
  obtain ⟨χ, hχ, hx, hdχ⟩ := A.X.PObj.exists_isChart_degIndex_eq (A.X.PObj.levelVal 1 x)
  obtain ⟨k, V, T, hT⟩ := χ.model.isPartialQuadrant
  have h0 : Polyfold.degIndex χ.model.E χ.model.C (χ (A.X.PObj.levelVal 1 x)) = 0 := by
    have := hd (A.X.PObj.levelVal 1 x); rw [hdχ] at this; exact this
  have hint : χ (A.X.PObj.levelVal 1 x) ∈ interior χ.model.C :=
    (degIndex_eq_zero_iff χ.model.isPartialQuadrant (χ.apply_mem_C hx)).1 h0
  have htop : MPolyfold.reducedTangentFiber hχ hx T = ⊤ := by
    change (minimalSubspaceWith T (χ (A.X.PObj.levelVal 1 x))).comap _ = ⊤
    rw [minimalSubspaceWith_eq_top_of_mem_interior T hT hint, Submodule.comap_top]
  refine ⟨χ, hχ, hx, k, V, T, hT, fun L hL w => ?_⟩
  obtain ⟨α, hα⟩ := h x hpos L hL w
  exact ⟨⟨α, by rw [htop]; exact Submodule.mem_top⟩, hα⟩

/-! ### The chart of the slice -/

/-- **The chart of the bundle centred at `p`**: `(i, x, v) ↦ (x - p, v)` on the slice of `p`. -/
def g1wCh (p : G1wObj) : StrongBundleChart g1wPObj g1wP :=
  (chart (k := 4) p.2).sigmaPush (PX := fun _ : Fin 2 => rnPolyfold 4)
    (p := fun _ : Fin 2 => proj 4 4) (i := p.1) (bundle 4 4).continuous

theorem isChart_g1wCh (p : G1wObj) : g1wB.IsChart (g1wCh p) :=
  g1wB.isChart_of_mem (sigmaPush_mem_sigma_atlas (B := fun _ : Fin 2 => bundle 4 4) (i := p.1)
    (mem_range_self p.2))

theorem mem_g1wCh (p : G1wObj) : p ∈ (g1wCh p).φ.source := ⟨p.2, mem_univ _, rfl⟩

theorem g1wCh_source (p : G1wObj) : (g1wCh p).φ.source = {q : G1wObj | q.1 = p.1} := by
  ext ⟨i, x⟩
  constructor
  · rintro ⟨y, -, hy⟩
    exact (congrArg Sigma.fst hy).symm
  · intro h
    have h' : i = p.1 := h
    subst h'
    exact ⟨x, mem_univ _, rfl⟩

/-- `p` has the coordinate `0`. -/
theorem g1wCh_self (p : G1wObj) : (g1wCh p).φ p = (0 : Fin 4 → ℝ) := by
  obtain ⟨i, x⟩ := p
  exact (MPolyfold.sigmaChart_apply (X := fun _ : Fin 2 => Fin 4 → ℝ) i _ x).trans (sub_self x)

/-- The point with coordinate `u`. -/
theorem g1wCh_symm (p : G1wObj) (u : Fin 4 → ℝ) : (g1wCh p).φ.symm u = (⟨p.1, u + p.2⟩ : G1wObj) :=
  rfl

/-- The principal part of a section `(i, x) ↦ (i, (x, φ(x)))` in the chart. -/
theorem g1wCh_principal (p : G1wObj) (φ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (u : Fin 4 → ℝ) :
    (g1wCh p).principal (StrongBundle.sigmaSection fun _ : Fin 2 => graphSection φ) u =
      φ (u + p.2) := by
  change ((g1wCh p) (⟨p.1, graphSection φ (u + p.2)⟩ : G1wTot)).2 = _
  refine (congrArg Prod.snd (StrongBundleChart.sigmaPush_apply (PX := fun _ : Fin 2 => rnPolyfold 4)
    (p := fun _ : Fin 2 => proj 4 4) (i := p.1) (chart (k := 4) p.2) (bundle 4 4).continuous
    (graphSection φ (u + p.2)))).trans ?_
  rfl

/-! ### The local expression -/

/-- **`(z, w) ↦ (−σ(z), w)`**, the local expression of `f − (σ, 0)`. -/
def g1wSub (σ : ℂ → ℂ) (x : Fin 4 → ℝ) : Fin 4 → ℝ := g1wPhi x - g1wMk (σ (g1wFst x)) 0

theorem g1wSub_eq (σ : ℂ → ℂ) :
    g1wSub σ = fun x => g1wCE.symm (0, (g1wCE x).2) - g1wCE.symm (σ (g1wCE x).1, 0) := by
  funext x
  change g1wPhi x - _ = _
  rw [g1wPhi_apply]
  rfl

theorem g1wSub_apply (σ : ℂ → ℂ) (x : Fin 4 → ℝ) :
    g1wSub σ x = g1wMk (-σ (g1wFst x)) (g1wSnd x) := by
  rw [g1wSub_eq]
  refine (map_sub g1wCE.symm _ _).symm.trans ?_
  rw [Prod.mk_sub_mk, zero_sub, sub_zero]
  rfl

theorem contDiff_g1wSub {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) : ContDiff ℝ ∞ (g1wSub σ) :=
  contDiff_g1wPhi.sub (contDiff_g1wBr hσ)

theorem hasFDerivAt_g1wSub {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (x : Fin 4 → ℝ) :
    HasFDerivAt (g1wSub σ) (fderiv ℝ (g1wSub σ) x) x :=
  ((contDiff_g1wSub hσ).differentiable (by simp)).differentiableAt.hasFDerivAt

/-- **At a zero of a branch, `D(f − (σ_l, 0))` is an isomorphism of negative determinant.** -/
theorem g1wSub_deriv {i : Fin 2} {V : Set ℂ} {σ : Fin 24 → ℂ → ℂ} (h : G1wbRep i V σ)
    {x : Fin 4 → ℝ} (hx : g1wFst x ∈ V) {l : Fin 24} (h0 : σ l (g1wFst x) = 0) :
    Bijective (fderiv ℝ (g1wSub (σ l)) x) ∧
      LinearMap.det (fderiv ℝ (g1wSub (σ l)) x : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) < 0 := by
  rw [g1wSub_eq]
  exact h.fderiv_sub_branch g1wCE hx h0

/-! ### The operator in the product chart -/

section Model

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ}

/-- **The product chart**, over the open set `O`, of the chart of the slice at `p` and a chart `c`
of the zero bundle over `M`. -/
abbrev g1wChM (p : G1wObj) (c : StrongBundleChart PM (g1wPM : M → M)) {O : Set (G1wObj × M)}
    (hO : IsOpen O) : StrongBundleChart (g1wAM PM).X.PObj (g1wAM PM).P :=
  ((g1wCh p).prod c).restrictInter hO

theorem isChart_g1wChM (p : G1wObj) {c : StrongBundleChart PM (g1wPM : M → M)}
    (hc : (g1wZ0 PM).IsChart c) {O : Set (G1wObj × M)} (hO : IsOpen O) :
    (g1wAM PM).B.IsChart (g1wChM p c hO) :=
  (StrongBundle.IsChart.prod (isChart_g1wCh p) hc).restrictInter hO

variable {c : StrongBundleChart PM (g1wPM : M → M)} {O : Set (G1wObj × M)} (hO : IsOpen O)

theorem g1wChM_R (p : G1wObj) (hR : ∀ w, c.R w = w)
    (w : (g1wChM p c hO).φ.model.E 0 × (g1wChM p c hO).F 0) : (g1wChM p c hO).R w = w := by
  change prodBundleMap (g1wCh p).R c.R w = w
  refine (prodBundleMap_apply (g1wCh p).R c.R w).trans ?_
  have h2 := hR (w.1.2, w.2.2)
  rw [h2]
  rfl

theorem r_g1wChM (p : G1wObj) (hR : ∀ w, c.R w = w) : r (g1wChM p c hO).R = id :=
  funext fun u => congrArg Prod.fst (g1wChM_R hO p hR (u, 0))

/-- `(v, m') ↦ (A v, 0)`. -/
def g1wProdOp (A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (E' F' : ScBanach) :
    (Fin 4 → ℝ) × E' 0 →L[ℝ] (Fin 4 → ℝ) × F' 0 :=
  (A.comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (E' 0))).prod 0

@[simp] theorem g1wProdOp_apply (A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (E' F' : ScBanach)
    (v : (Fin 4 → ℝ) × E' 0) : g1wProdOp A E' F' v = (A v.1, 0) := rfl

/-- **The operator of `f − (σ, 0)` in the product chart** at a point `(p, m)` is
`(v, m') ↦ (D(g1wSub σ)(p) v, 0)`. -/
theorem subDeriv_g1wFM (hM : IsLocallyRn PM n) {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (p : G1wObj)
    (hc : (g1wZ0 PM).IsChart c) (hR : ∀ w, c.R w = w) [Subsingleton (c.F 0)]
    {z : (g1wChM p c hO).φ.model.E 1}
    (hzU : z ∈ (g1wChM p c hO).φ.model.E.lvlSet (g1wChM p c hO).U 1)
    (hz : ((g1wChM p c hO).φ.model.E.toBase 1 z : (Fin 4 → ℝ) × c.φ.model.E 0).1 = 0) :
    subDeriv (g1wChM p c hO) (g1wFM PM) (g1wBrM PM σ) z =
      g1wProdOp (fderiv ℝ (g1wSub σ) p.2) c.φ.model.E c.F := by
  have hs : IsScPlusSectionOn (g1wAM PM) (g1wBrM PM σ) univ :=
    IsScPlusSectionOn.of_isScPlusSection (isScPlusSection_g1wBrM hσ) isOpen_univ
  refine scDeriv_eq_of_hasFDerivAt (g1wChM p c hO).relOpen
    (isSc1_sub_comp_r (isScFredholmSectionFunctor_g1wFM hM).1.1 hs (isChart_g1wChM p hc hO)
      (subset_univ _)) hzU ?_
  have hcomp : ((fun y => (g1wChM p c hO).principal (g1wFM PM) y -
      (g1wChM p c hO).principal (g1wBrM PM σ) y) ∘ r (g1wChM p c hO).R) =
      fun u : (Fin 4 → ℝ) × c.φ.model.E 0 => ((g1wSub σ (u.1 + p.2), 0) : (Fin 4 → ℝ) × c.F 0) := by
    rw [r_g1wChM hO p hR]
    funext u
    refine Prod.ext ?_ (Subsingleton.elim (α := c.F 0) _ _)
    have h1 := g1wCh_principal p g1wPhi (show (Fin 4 → ℝ) × c.φ.model.E 0 from u).1
    have h2 := g1wCh_principal p (fun x => g1wMk (σ (g1wFst x)) 0)
      (show (Fin 4 → ℝ) × c.φ.model.E 0 from u).1
    exact congrArg₂ (fun a b : Fin 4 → ℝ => a - b) h1 h2
  rw [hcomp]
  set u₀ : (Fin 4 → ℝ) × c.φ.model.E 0 := (g1wChM p c hO).φ.model.E.toBase 1 z with hu₀
  have h1 : HasFDerivAt (fun u : (Fin 4 → ℝ) × c.φ.model.E 0 => u.1 + p.2)
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (c.φ.model.E 0)) u₀ := hasFDerivAt_fst.add_const _
  have h2 : HasFDerivAt (g1wSub σ) (fderiv ℝ (g1wSub σ) p.2) (u₀.1 + p.2) := by
    have e : u₀.1 + p.2 = p.2 := by
      have hz' : u₀.1 = (0 : Fin 4 → ℝ) := hz
      rw [hz']
      exact zero_add _
    rw [e]
    exact hasFDerivAt_g1wSub hσ p.2
  exact (h2.comp u₀ h1).prodMk (hasFDerivAt_const (0 : c.F 0) u₀)

/-! ### The linearization at a perturbed solution -/

theorem surjective_g1wProdOp {A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)} (hA : Surjective A)
    (E' F' : ScBanach) [Subsingleton (F' 0)] : Surjective (g1wProdOp A E' F') := fun w => by
  obtain ⟨v, hv⟩ := hA w.1
  exact ⟨(v, 0), Prod.ext hv (Subsingleton.elim _ _)⟩

/-- **The linearization `T(f, Λ)` at a perturbed solution** `x = (p, m)`, in the product over an
open set `O ∋ x` with a flat chart `c` of the zero bundle over `M`: every operator `L` of its
support is onto, and is the operator `(v, m') ↦ (A v, 0)` of the chart for an isomorphism `A` of
`ℝ⁴` of negative determinant, the derivative of `(z, w) ↦ (−σ_l(z), w)` for a branch `σ_l`
with `f(x) = (σ_l, 0)(x)`. -/
theorem g1w_linearization_chart (hM : IsLocallyRn PM n) {x : (g1wAM PM).X.PObj.Level 1}
    {p : G1wObj} {m : M} (hxp : (g1wAM PM).X.PObj.levelVal 1 x = ((p, m) : G1wObj × M))
    (hc : (g1wZ0 PM).IsChart c) (hmc : m ∈ c.φ.source) (hR : ∀ w, c.R w = w)
    [Subsingleton (c.F 0)]
    {L : (g1wAM PM).X.PObj.tangentFiber x →ₗ[ℝ]
      (g1wAM PM).P ⁻¹' {(g1wAM PM).X.PObj.levelVal 1 x}}
    (hL : L ∈ (linearization (g1wFM PM) (g1wLamW PM) x).support) :
    ∃ (O : Set (G1wObj × M)) (hO : IsOpen O)
      (hx : (g1wAM PM).X.PObj.levelVal 1 x ∈ (g1wChM p c hO).φ.source)
      (A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)), Bijective A ∧
      LinearMap.det (A : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) < 0 ∧
      L = toIntr (g1wChM p c hO) hx (g1wProdOp A c.φ.model.E c.F) ∧ Surjective L := by
  classical
  have hf := isScFredholmSectionFunctor_g1wFM hM
  obtain ⟨V, σ, h, hzV, hyO, hO, hrep⟩ := exists_isLocalRepOn_g1wLamW (PM := PM) p m
  set O : Set (G1wObj × M) := g1wOn p.1 V ×ˢ (univ : Set M) with hOdef
  let ch := g1wChM p c hO
  have hch : (g1wAM PM).B.IsChart ch := isChart_g1wChM p hc hO
  have hsub : ch.φ.source ⊆ O := ((g1wCh p).prod c).restrictInter_source_subset hO
  have hx' : ((p, m) : G1wObj × M) ∈ ch.φ.source :=
    ((g1wCh p).prod c).mem_restrictInter_source hO ⟨mem_g1wCh p, hmc⟩ hyO
  have hx : (g1wAM PM).X.PObj.levelVal 1 x ∈ ch.φ.source := by rw [hxp]; exact hx'
  let d : LocalLinData (g1wAM PM) (g1wLamW PM) x :=
    ⟨O, hO, 24, fun l => g1wBrM PM (σ l), fun _ => (1 / 24 : ℚ≥0), hrep, ch, hch, hsub, hx⟩
  rw [linearization_eq hf d] at hL
  obtain ⟨l, hl, hLl⟩ := (mem_support_linSumIntr_iff (k := 24)
    (s := fun l => g1wBrM PM (σ l)) (σ := fun _ => (1 / 24 : ℚ≥0)) hf.1.1.1
    (fun _ => by norm_num) (fun l y hy => (hrep.2.1 l).1 y hy) hsub hx L).1 hL
  have h0 : σ l (g1wZ p) = 0 := by
    rw [hxp] at hl
    have h1 : g1wBr (σ l) p = g1wF p := congrArg Prod.fst hl
    rw [g1wF_apply] at h1
    exact congrArg (fun e : G1wTot => g1wFst (g1wV e)) h1
  obtain ⟨hA, hdet⟩ := g1wSub_deriv h (x := p.2) hzV h0
  set z := levelLift ch.φ 1 ((g1wAM PM).X.PObj.levelVal 1 x) with hzdef
  have hzb : ch.φ.model.E.toBase 1 z = ch.φ ((g1wAM PM).X.PObj.levelVal 1 x) :=
    (g1wAM PM).X.PObj.toBase_levelLift ch.isChart hx ((g1wAM PM).X.PObj.levelVal_mem x)
  have hzU : z ∈ ch.φ.model.E.lvlSet ch.U 1 := by
    change ch.φ.model.E.toBase 1 z ∈ ch.U
    rw [hzb]
    exact mem_U_of_mem_O ch.isRetraction (ch.r_image ▸ ch.φ.mapsTo_model _ hx)
  have hz0 : (ch.φ.model.E.toBase 1 z : (Fin 4 → ℝ) × c.φ.model.E 0).1 = 0 := by
    rw [hzb, hxp]
    exact g1wCh_self p
  have hD := subDeriv_g1wFM hO hM (h.smooth l) p hc hR hzU hz0
  refine ⟨O, hO, hx, _, hA, hdet, ?_, ?_⟩
  · rw [← hLl]
    exact congrArg (toIntr ch hx) hD
  · rw [← hLl]
    refine (surjective_toIntr_subDeriv_iff hf.1.1 (hrep.2.1 l) hch hsub hx hl.symm).2 ?_
    intro w _
    obtain ⟨v, hv⟩ := surjective_g1wProdOp hA.2 c.φ.model.E c.F w
    have hr : r ch.R = id := r_g1wChM hO p hR
    have hDr : scDeriv ch.U (r ch.R) z = ContinuousLinearMap.id ℝ _ := by
      rw [hr]
      exact scDeriv_eq_of_hasFDerivAt ch.relOpen
        (isScSmooth_id ch.relOpen.isScDomain 1).isSc1 hzU (hasFDerivAt_id _)
    refine ⟨v, ⟨v, ?_⟩, ?_⟩
    · exact congrArg (fun S : ch.φ.model.E 0 →L[ℝ] ch.φ.model.E 0 => S v) hDr
    · exact (congrArg (fun S : ch.φ.model.E 0 →L[ℝ] ch.F 0 => S v) hD).trans hv

/-- A flat chart of the zero bundle over `M` around `m`, on finite-dimensional models of dimensions
`n` and `0`. -/
theorem exists_flatChart_g1wZ0 (hM : IsLocallyRn PM n) (m : M) :
    ∃ c : StrongBundleChart PM (g1wPM : M → M), (g1wZ0 PM).IsChart c ∧ m ∈ c.φ.source ∧
      (∀ w, c.R w = w) ∧ Subsingleton (c.F 0) ∧ FiniteDimensional ℝ (c.φ.model.E 0) ∧
      finrank ℝ (c.φ.model.E 0) = n := by
  obtain ⟨c, hc, hmc, hR, hE, hF, ha, hb⟩ := hasFlatChart_g1wZ0 hM m
  exact ⟨c, hc, hmc, hR, finrank_zero_iff.1 hb, hE, ha⟩

/-- At a point of the chart all of `ℝ⁴ × E'` is tangent. -/
theorem tangentFiberModel_g1wChM (p : G1wObj) (hR : ∀ w, c.R w = w)
    {x : (g1wAM PM).X.PObj.Level 1}
    (hx : (g1wAM PM).X.PObj.levelVal 1 x ∈ (g1wChM p c hO).φ.source) :
    tangentFiberModel (g1wChM p c hO).isChart hx = ⊤ := by
  let ch := g1wChM p c hO
  have hr : r ch.R = id := r_g1wChM hO p hR
  have hzb := (g1wAM PM).X.PObj.toBase_levelLift ch.isChart hx
    ((g1wAM PM).X.PObj.levelVal_mem x)
  have hzU : levelLift ch.φ 1 ((g1wAM PM).X.PObj.levelVal 1 x) ∈
      ch.φ.model.E.lvlSet ch.U 1 := by
    change ch.φ.model.E.toBase 1 _ ∈ ch.U
    rw [hzb]
    exact mem_U_of_mem_O ch.isRetraction (ch.r_image ▸ ch.φ.mapsTo_model _ hx)
  have hDr : scDeriv ch.U (r ch.R) (levelLift ch.φ 1 ((g1wAM PM).X.PObj.levelVal 1 x)) =
      ContinuousLinearMap.id ℝ _ := by
    rw [hr]
    exact scDeriv_eq_of_hasFDerivAt ch.relOpen
      (isScSmooth_id ch.relOpen.isScDomain 1).isSc1 hzU (hasFDerivAt_id _)
  refine eq_top_iff.2 fun v _ => (ch.mem_tangentFiberModel_iff_rangeS hx v).2 ⟨v, ?_⟩
  exact congrArg (fun S : ch.φ.model.E 0 →L[ℝ] ch.φ.model.E 0 => S v) hDr

/-- The coordinates of the tangent vectors at a point of the chart: all of `ℝ⁴ × E'`. -/
def g1wTanEquiv (p : G1wObj) (hR : ∀ w, c.R w = w) {x : (g1wAM PM).X.PObj.Level 1}
    (hx : (g1wAM PM).X.PObj.levelVal 1 x ∈ (g1wChM p c hO).φ.source) :
    (g1wAM PM).X.PObj.tangentFiber x ≃ₗ[ℝ] (Fin 4 → ℝ) × c.φ.model.E 0 :=
  (tangentFiberLinearEquiv (g1wChM p c hO).isChart hx).trans
    (LinearEquiv.ofTop _ (tangentFiberModel_g1wChM hO p hR hx))

/-- **The kernel of the operator `(v, m') ↦ (A v, 0)`**, for an injective `A`: the vectors with
coordinates `(0, m')`, the tangent vectors of `M`. -/
theorem mem_ker_toIntr_g1wProdOp (p : G1wObj) (hR : ∀ w, c.R w = w)
    {x : (g1wAM PM).X.PObj.Level 1}
    (hx : (g1wAM PM).X.PObj.levelVal 1 x ∈ (g1wChM p c hO).φ.source)
    {A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)} (hA : Injective A)
    (α : (g1wAM PM).X.PObj.tangentFiber x) :
    toIntr (g1wChM p c hO) hx (g1wProdOp A c.φ.model.E c.F) α = 0 ↔
      (g1wTanEquiv hO p hR hx α).1 = 0 := by
  set ch := g1wChM p c hO with hch
  have hrange : ∀ α, chartOp ch hx (g1wProdOp A c.φ.model.E c.F) α ∈
      LinearMap.range (ch.fiberLin hx) := fun α => by
    refine ch.mem_range_fiberLin hx ?_
    exact ⟨(ch.φ ((g1wAM PM).X.PObj.levelVal 1 x), _),
      ⟨mem_U_of_mem_O ch.isRetraction (ch.r_image ▸ ch.φ.mapsTo_model _ hx), mem_univ _⟩,
      g1wChM_R hO p hR _⟩
  have h1 := fiberLin_toIntr ch hx hrange α
  have h2 : chartOp ch hx (g1wProdOp A c.φ.model.E c.F) α =
      ((A (g1wTanEquiv hO p hR hx α).1, 0) : (Fin 4 → ℝ) × c.F 0) := rfl
  rw [h2] at h1
  constructor
  · intro h
    rw [h, map_zero] at h1
    have h3 : A (g1wTanEquiv hO p hR hx α).1 = 0 := (congrArg Prod.fst h1).symm
    exact hA (h3.trans (map_zero A).symm)
  · intro h
    rw [h, map_zero] at h1
    exact ch.fiberLin_injective hx (h1.trans (map_zero (ch.fiberLin hx)).symm)

/-- **At a perturbed solution every operator of `T(f, Λ)` is onto, with kernel of dimension
`n = dim M`.** -/
theorem g1w_linearization_surjective_finrank_ker (hM : IsLocallyRn PM n)
    {x : (g1wAM PM).X.PObj.Level 1}
    {L : (g1wAM PM).X.PObj.tangentFiber x →ₗ[ℝ]
      (g1wAM PM).P ⁻¹' {(g1wAM PM).X.PObj.levelVal 1 x}}
    (hL : L ∈ (linearization (g1wFM PM) (g1wLamW PM) x).support) :
    Surjective L ∧ FiniteDimensional ℝ ((g1wAM PM).X.PObj.tangentFiber x) ∧
      finrank ℝ (LinearMap.ker L) = n := by
  obtain ⟨⟨p, m⟩, hxp⟩ : ∃ y : G1wObj × M, (g1wAM PM).X.PObj.levelVal 1 x = y := ⟨_, rfl⟩
  obtain ⟨c, hc, hmc, hR, hF, hE, hn⟩ := exists_flatChart_g1wZ0 hM m
  obtain ⟨O, hO, hx, A, hA, -, hLA, hs⟩ := g1w_linearization_chart hM hxp hc hmc hR hL
  let e := g1wTanEquiv hO p hR hx
  have hfd : FiniteDimensional ℝ ((g1wAM PM).X.PObj.tangentFiber x) :=
    Module.Finite.equiv e.symm
  refine ⟨hs, hfd, ?_⟩
  let g : (g1wAM PM).X.PObj.tangentFiber x →ₗ[ℝ] (Fin 4 → ℝ) :=
    (LinearMap.fst ℝ (Fin 4 → ℝ) (c.φ.model.E 0)).comp e.toLinearMap
  have hker : LinearMap.ker L = LinearMap.ker g := by
    ext α
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hLA]
    exact mem_ker_toIntr_g1wProdOp hO p hR hx hA.1 α
  have hg : LinearMap.range g = ⊤ :=
    LinearMap.range_eq_top.2 (Prod.fst_surjective.comp e.surjective)
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hg, finrank_top, e.finrank_eq, Module.finrank_prod, hn] at h1
  rw [hker]
  exact Nat.add_left_cancel h1

/-- **For `n = 0` the operators of `T(f, Λ)` at a perturbed solution are isomorphisms.** -/
theorem g1w_linearization_bijective (hM : IsLocallyRn PM 0) {x : (g1wAM PM).X.PObj.Level 1}
    {L : (g1wAM PM).X.PObj.tangentFiber x →ₗ[ℝ]
      (g1wAM PM).P ⁻¹' {(g1wAM PM).X.PObj.levelVal 1 x}}
    (hL : L ∈ (linearization (g1wFM PM) (g1wLamW PM) x).support) : Bijective L := by
  obtain ⟨hs, hfd, hk⟩ := g1w_linearization_surjective_finrank_ker hM hL
  exact ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 hk), hs⟩

/-! ### General position -/

/-- **`(f, Λ)` is in general position** (Definition 15.3.5): at a perturbed solution the
operators `(v, m') ↦ (A v, 0)` of the linearization are onto, and the base has no boundary. -/
theorem isInGeneralPosition_g1wLamW (hM : IsLocallyRn PM n) :
    IsInGeneralPosition (g1wAM PM) (g1wFM PM) (g1wLamW PM) :=
  isInGeneralPosition_of_forall_surjective (A := g1wAM PM) (fun x => degIndex_g1wXM hM x)
    fun _ _ _ hL => (g1w_linearization_surjective_finrank_ker hM hL).1

/-- **`(f, Λ)` is transversal** (Definition 15.2.1). -/
theorem isTransversal_g1wLamW (hM : IsLocallyRn PM n) :
    IsTransversal (g1wFM PM) (g1wLamW PM) :=
  (isInGeneralPosition_g1wLamW hM).isTransversal (isScFredholmSectionFunctor_g1wFM hM)
    isScPlusMultisection_g1wLamW

end Model

end GWMemoir
