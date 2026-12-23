import GWMemoir.G1WC3
import Polyfold.Examples.Classical.SignedWeight
import Polyfold.Examples.Classical.Orientation

/-!
# The sign of an orientation at the perturbed zero `(1, z = 1, w = 0)`

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorem 15.4.1
(pp. 701–702) in dimension `0` and Definition 6.2.1.

## What is formalized (namespace `GWMemoir`)

`M` is a parameter space of dimension `0` (`IsLocallyRn PM 0`).

* `g1wNeg PM σ`: the sc⁺-section `-(σ, 0)`; `sectionAdd_g1wNeg`: `f + g1wNeg σ = f - (σ, 0)`.
* `g1wPt`: a chart point at `(p, m)`; `g1wPtT`, `g1wPtK`: `T_zO` and `K_z` are `ℝ⁴`;
  `g1wPtK_stabT`: `(f - (σ, 0))'(p, m)` is `D((z, w) ↦ (-σ(z), w))(p)`.
* **`G1wPosId oo m`**: the orientation `oo` of `f` is positive at the operator of
  `(z, w) ↦ (z - 1, w)` at `((1, z = 1, w = 0), m)`, whose derivative is the identity.
* **`isPosOr_branch_iff`**: at a branch `σ_l` of `Λ` with `σ_l(1) = 0` the orientation is positive
  iff it is not positive at the identity.
* **`signedWeight_g1wOne`**: the signed weight of the canonical orientation at
  `((1, z = 1, w = 0), m)` is `-2/24` if `G1wPosId oo m` holds and `2/24` otherwise.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Polyfold Polyfold.MPolyfold Filter

open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
  Polyfold.StrongPolyfoldBundleStructure Polyfold.SBLocalization Polyfold.EpGroupoid
  Polyfold.Examples.Classical
  Polyfold.StrongRetr

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ}

/-! ### The section `f - (σ, 0)` -/

section Congr

open scoped Classical

variable {X Y : Type*} (P : Y → X) [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]

/-- The value of `a s` at `x` depends on `s(x)` only. -/
theorem sectionSmul_congr_at (a : X → ℝ) {s s' : X → Y} {x : X} (h : s x = s' x) :
    sectionSmul P a s x = sectionSmul P a s' x :=
  congrArg (fun y : Y => if h : P y = x then ((a x • (⟨y, h⟩ : P ⁻¹' {x}) : P ⁻¹' {x}) : Y)
    else y) h

/-- The value of `f + s` at `x` depends on `s(x)` only. -/
theorem sectionAdd_congr_at (f : X → Y) {s s' : X → Y} {x : X} (h : s x = s' x) :
    sectionAdd P f s x = sectionAdd P f s' x :=
  congrArg (fun y : Y => if h : P (f x) = x ∧ P y = x then
    (((⟨f x, h.1⟩ : P ⁻¹' {x}) + (⟨y, h.2⟩ : P ⁻¹' {x}) : P ⁻¹' {x}) : Y) else f x) h

end Congr

variable (PM) in
/-- **The section `-(σ, 0)`**, `(p, m) ↦ ((p, -(σ(z), 0)), m)`. -/
def g1wNeg (σ : ℂ → ℂ) : (g1wAM PM).Obj → (g1wAM PM).W :=
  sectionSmul (g1wAM PM).P (fun _ => (-1 : ℝ)) (g1wBrM PM σ)

theorem isScPlusSection_g1wNeg {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) :
    (g1wAM PM).B.IsScPlusSection (g1wNeg PM σ) :=
  (isScPlusSection_g1wBrM hσ).smul_left (isScSmoothMap_real_const _)

/-- **`f + (-(σ, 0)) = f - (σ, 0)`** on every set. -/
theorem sectionAdd_g1wNeg (σ : ℂ → ℂ) (hσ : ContDiff ℝ ∞ σ) {O : Set (g1wAM PM).Obj}
    {x : (g1wAM PM).Obj} (hx : x ∈ O) :
    sectionAdd (g1wAM PM).P (g1wFM PM) (g1wNeg PM σ) x =
      subSec (A := g1wAM PM) (g1wFM PM) (g1wBrM PM σ) O x := by
  have hsec : IsSection (g1wAM PM).P (g1wBrM PM σ) := (isScPlusSection_g1wBrM hσ).1
  have he : extendZero (A := g1wAM PM) O (g1wBrM PM σ) x = g1wBrM PM σ x :=
    (extendZero_eqOn (A := g1wAM PM) (fun y _ => hsec y) hx).symm
  exact sectionAdd_congr_at _ _ (sectionSmul_congr_at _ _ he.symm)

theorem isSection_g1wFM (hM : IsLocallyRn PM n) : IsSection (g1wAM PM).P (g1wFM PM) :=
  (isScFredholmSectionFunctor_g1wFM hM).1.1.1

/-- `f - (σ, 0)` vanishes at `(p, m)` iff `w = 0` and `σ(z) = 0`. -/
theorem isZeroAt_g1wNeg_iff (hM : IsLocallyRn PM n) {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ)
    (x : G1wObj × M) :
    IsZeroAt (g1wAM PM).P (sectionAdd (g1wAM PM).P (g1wFM PM) (g1wNeg PM σ)) x ↔
      g1wFM PM x = g1wBrM PM σ x := by
  have h := isZeroAt_subSec_iff (A := g1wAM PM) (O := univ) (isSection_g1wFM hM)
    (fun y _ => (isScPlusSection_g1wBrM hσ).1 y) (mem_univ x)
  rw [← h]
  unfold IsZeroAt
  rw [sectionAdd_g1wNeg σ hσ (mem_univ x)]

theorem g1wFM_eq_g1wBrM_iff (σ : ℂ → ℂ) (p : G1wObj) (m : M) :
    g1wFM PM (p, m) = g1wBrM PM σ (p, m) ↔ g1wW p = 0 ∧ σ (g1wZ p) = 0 := by
  have h0 : g1wFM PM (p, m) = (g1wF p, m) := rfl
  rw [h0, g1wBrM_apply, g1wF_apply]
  constructor
  · intro h
    have h1 := congrArg (fun e : G1wTot × M => g1wCE (g1wV e.1)) h
    have h2 : ((0 : ℂ), g1wW p) = (σ (g1wZ p), 0) := by
      refine Eq.trans ?_ (h1.trans ?_)
      · exact (g1wCE.apply_symm_apply ((0 : ℂ), g1wW p)).symm
      · exact g1wCE.apply_symm_apply ((σ (g1wZ p) : ℂ), (0 : ℂ))
    exact ⟨congrArg Prod.snd h2, (congrArg Prod.fst h2).symm⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem mem_smoothSet_g1wAM (hM : IsLocallyRn PM n) (x : G1wObj × M) :
    x ∈ (g1wAM PM).X.PObj.smoothSet :=
  MPolyfold.mem_smoothSet_prod.2 ⟨by
      have h : g1wA.X.PObj.smoothSet = univ := smoothSet_g1wPObj
      rw [h]; exact mem_univ _,
    by
      have h : (EpGroupoid.trivial PM).PObj.smoothSet = univ := hM.smoothSet
      rw [h]; exact mem_univ _⟩

/-! ### The operators at a chart point -/

section ChartPt

variable (hM : IsLocallyRn PM 0) {c : StrongBundleChart PM (g1wPM : M → M)}
  (hc : (g1wZ0 PM).IsChart c) (p : G1wObj) {m : M} (hmc : m ∈ c.φ.source)

include hM hc hmc in
theorem mem_g1wChM_source :
    ((p, m) : G1wObj × M) ∈ (g1wChM (PM := PM) p c isOpen_univ).φ.source :=
  ((g1wCh p).prod c).mem_restrictInter_source isOpen_univ ⟨mem_g1wCh p, hmc⟩ (mem_univ _)

/-- **The chart point at `(p, m)`** in the product chart centred at `p`. -/
def g1wPt : ChartPoint (g1wAM PM).B ((p, m) : G1wObj × M) :=
  chartPtOf (g1wChM p c isOpen_univ) (isChart_g1wChM p hc isOpen_univ)
    (mem_g1wChM_source hM hc p hmc) (mem_smoothSet_g1wAM hM (p, m))

theorem g1wPt_z_fst : ((g1wPt hM hc p hmc).c.φ.model.E.toBase 1 (g1wPt hM hc p hmc).z :
    (Fin 4 → ℝ) × c.φ.model.E 0).1 = 0 := by
  rw [(g1wPt hM hc p hmc).toBase_z]
  exact g1wCh_self p

variable (hR : ∀ w, c.R w = w)

include hR in
/-- All of `ℝ⁴ × E'` is tangent. -/
theorem g1wPt_T (v : (g1wPt hM hc p hmc).c.φ.model.E 0) : v ∈ (g1wPt hM hc p hmc).T := by
  let q := g1wPt hM hc p hmc
  have hr : r q.c.R = id := r_g1wChM isOpen_univ p hR
  have hDr : scDeriv q.c.U (r q.c.R) q.z = ContinuousLinearMap.id ℝ _ := by
    rw [hr]
    exact scDeriv_eq_of_hasFDerivAt q.c.relOpen
      (isScSmooth_id q.c.relOpen.isScDomain 1).isSc1 q.mem_U (hasFDerivAt_id _)
  exact ⟨v, congrArg (fun S : q.c.φ.model.E 0 →L[ℝ] q.c.φ.model.E 0 => S v) hDr⟩

include hR in
/-- All of `ℝ⁴ × F'` is the fibre. -/
theorem g1wPt_K (v : (g1wPt hM hc p hmc).c.F 0) : v ∈ (g1wPt hM hc p hmc).K := by
  let q := g1wPt hM hc p hmc
  exact (mem_rangeS_ρCLM_iff q.c.isRetraction q.mem_O q.mem_U).2
    ⟨(q.c.φ.model.E.toBase 1 q.z, v), ⟨q.mem_U, mem_univ _⟩, g1wChM_R isOpen_univ p hR _⟩

variable [Subsingleton (c.φ.model.E 0)] [Subsingleton (c.F 0)]

/-- `T_zO ≅ ℝ⁴`. -/
def g1wPtT : ↥(g1wPt hM hc p hmc).T ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.ofBijective
    ((LinearMap.fst ℝ (Fin 4 → ℝ) (c.φ.model.E 0)).comp (g1wPt hM hc p hmc).T.subtype)
    ⟨fun _ _ h => Subtype.ext (Prod.ext h (Subsingleton.elim (α := c.φ.model.E 0) _ _)),
      fun u => ⟨⟨((u, 0) : (Fin 4 → ℝ) × c.φ.model.E 0), g1wPt_T hM hc p hmc hR _⟩, rfl⟩⟩

/-- `K_z ≅ ℝ⁴`. -/
def g1wPtK : ↥(g1wPt hM hc p hmc).K ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.ofBijective
    ((LinearMap.fst ℝ (Fin 4 → ℝ) (c.F 0)).comp (g1wPt hM hc p hmc).K.subtype)
    ⟨fun _ _ h => Subtype.ext (Prod.ext h (Subsingleton.elim (α := c.F 0) _ _)),
      fun u => ⟨⟨((u, 0) : (Fin 4 → ℝ) × c.F 0), g1wPt_K hM hc p hmc hR _⟩, rfl⟩⟩

theorem g1wPtT_apply (v : ↥(g1wPt hM hc p hmc).T) :
    g1wPtT hM hc p hmc hR v = (v.1 : (Fin 4 → ℝ) × c.φ.model.E 0).1 := rfl

theorem g1wPtK_apply (v : ↥(g1wPt hM hc p hmc).K) :
    g1wPtK hM hc p hmc hR v = (v.1 : (Fin 4 → ℝ) × c.F 0).1 := rfl

/-- **`(f - (σ, 0))'(p, m) = D((z, w) ↦ (-σ(z), w))(p)`** in the coordinates of the chart
point. -/
theorem g1wPtK_stabT (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)) {σ : ℂ → ℂ}
    (hσ : ContDiff ℝ ∞ σ) (h0 : g1wFM PM (p, m) = g1wBrM PM σ (p, m))
    (hx : IsZeroAt (g1wAM PM).P (sectionAdd (g1wAM PM).P (g1wFM PM) (g1wNeg PM σ)) (p, m))
    (v : ↥(g1wPt hM hc p hmc).T) :
    g1wPtK hM hc p hmc hR
        ((g1wPt hM hc p hmc).stabT hf (isScPlusSection_g1wNeg hσ) hx v) =
      fderiv ℝ (g1wSub σ) p.2 (g1wPtT hM hc p hmc hR v) := by
  have hs : IsScPlusSectionOn (g1wAM PM) (g1wBrM PM σ) univ :=
    IsScPlusSectionOn.of_isScPlusSection (isScPlusSection_g1wBrM hσ) isOpen_univ
  have e := subOp_eq_stabT hf hs (g1wPt hM hc p hmc) (subset_univ _) h0
    (isScPlusSection_g1wNeg hσ) hx (fun x' _ => sectionAdd_g1wNeg σ hσ (mem_univ x'))
  rw [← e, g1wPtK_apply, coe_subOp]
  have hD := subDeriv_g1wFM isOpen_univ hM hσ p hc hR (g1wPt hM hc p hmc).mem_U
    (g1wPt_z_fst hM hc p hmc)
  exact congrArg (fun S : (Fin 4 → ℝ) × c.φ.model.E 0 →L[ℝ] (Fin 4 → ℝ) × c.F 0 =>
    (S (v.1 : (Fin 4 → ℝ) × c.φ.model.E 0)).1) hD

/-- The basis of `T_zO` of the coordinates `ℝ⁴`. -/
abbrev g1wPtTB : Module.Basis (Fin 4) ℝ ↥(g1wPt hM hc p hmc).T :=
  (Pi.basisFun ℝ (Fin 4)).map (g1wPtT hM hc p hmc hR).symm

/-- The basis of `K_z` of the coordinates `ℝ⁴`. -/
abbrev g1wPtKB : Module.Basis (Fin 4) ℝ ↥(g1wPt hM hc p hmc).K :=
  (Pi.basisFun ℝ (Fin 4)).map (g1wPtK hM hc p hmc hR).symm

/-- The determinant of `(f - (σ, 0))'(p, m)`. -/
theorem det_stabT_g1wPt (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)) {σ : ℂ → ℂ}
    (hσ : ContDiff ℝ ∞ σ) (h0 : g1wFM PM (p, m) = g1wBrM PM σ (p, m))
    (hx : IsZeroAt (g1wAM PM).P (sectionAdd (g1wAM PM).P (g1wFM PM) (g1wNeg PM σ)) (p, m)) :
    (LinearMap.toMatrix (g1wPtTB hM hc p hmc hR) (g1wPtKB hM hc p hmc hR)
      ((g1wPt hM hc p hmc).stabT hf (isScPlusSection_g1wNeg hσ) hx :
        ↥(g1wPt hM hc p hmc).T →ₗ[ℝ] ↥(g1wPt hM hc p hmc).K)).det =
      LinearMap.det (fderiv ℝ (g1wSub σ) p.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
  rw [det_toMatrix_map]
  congr 1
  refine LinearMap.ext fun u => ?_
  refine (g1wPtK_stabT hM hc p hmc hR hf hσ h0 hx _).trans ?_
  exact congrArg (fderiv ℝ (g1wSub σ) p.2) ((g1wPtT hM hc p hmc hR).apply_symm_apply u)

include hR in
/-- `(f - (σ, 0))'(p, m)` is an isomorphism if `D((z, w) ↦ (-σ(z), w))(p)` is one. -/
theorem bijective_stabT_g1wPt (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)) {σ : ℂ → ℂ}
    (hσ : ContDiff ℝ ∞ σ) (h0 : g1wFM PM (p, m) = g1wBrM PM σ (p, m))
    (hx : IsZeroAt (g1wAM PM).P (sectionAdd (g1wAM PM).P (g1wFM PM) (g1wNeg PM σ)) (p, m))
    (hb : Bijective (fderiv ℝ (g1wSub σ) p.2)) :
    Bijective ((g1wPt hM hc p hmc).stabT hf (isScPlusSection_g1wNeg hσ) hx) := by
  have h : ⇑(g1wPtK hM hc p hmc hR) ∘
      ⇑((g1wPt hM hc p hmc).stabT hf (isScPlusSection_g1wNeg hσ) hx) =
      ⇑(fderiv ℝ (g1wSub σ) p.2) ∘ ⇑(g1wPtT hM hc p hmc hR) :=
    funext fun v => g1wPtK_stabT hM hc p hmc hR hf hσ h0 hx v
  have h2 := hb.comp (g1wPtT hM hc p hmc hR).bijective
  rw [← h] at h2
  exact (Bijective.of_comp_iff' (g1wPtK hM hc p hmc hR).bijective _).1 h2

end ChartPt

/-! ### The sign -/

/-- `σ₀(z) = 1 - z`: `f - (σ₀, 0)` is `(z, w) ↦ (z - 1, w)`. -/
def g1wSg0 : ℂ → ℂ := fun z => 1 - z

theorem contDiff_g1wSg0 : ContDiff ℝ ∞ g1wSg0 := contDiff_const.sub contDiff_id

/-- `D((z, w) ↦ (z - 1, w)) = 1`. -/
theorem fderiv_g1wSub_g1wSg0 (x : Fin 4 → ℝ) :
    fderiv ℝ (g1wSub g1wSg0) x = ContinuousLinearMap.id ℝ (Fin 4 → ℝ) := by
  have h : g1wSub g1wSg0 = fun x => x - g1wMk 1 0 := by
    funext x
    rw [g1wSub_apply]
    refine g1wCE.injective ?_
    rw [map_sub]
    refine (g1wCE.apply_symm_apply (_, _)).trans ?_
    have h2 : g1wCE (g1wMk 1 0) = ((1 : ℂ), (0 : ℂ)) :=
      g1wCE.apply_symm_apply ((1 : ℂ), (0 : ℂ))
    rw [h2]
    refine Prod.ext ?_ ?_
    · change -(1 - (g1wCE x).1) = (g1wCE x).1 - 1
      ring
    · exact (sub_zero _).symm
  rw [h]
  exact ((hasFDerivAt_id x).sub_const _).fderiv

/-- `f = (σ, 0)` at `((1, z = 1, w = 0), m)` if `σ(1) = 0`. -/
theorem g1wFM_one_eq {σ : ℂ → ℂ} (h : σ 1 = 0) (m : M) :
    g1wFM PM (g1wOne, m) = g1wBrM PM σ (g1wOne, m) :=
  (g1wFM_eq_g1wBrM_iff σ g1wOne m).2 ⟨rfl, h⟩

theorem isZeroAt_g1wNeg_one (hM : IsLocallyRn PM n) {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ)
    (h : σ 1 = 0) (m : M) :
    IsZeroAt (g1wAM PM).P (sectionAdd (g1wAM PM).P (g1wFM PM) (g1wNeg PM σ)) (g1wOne, m) :=
  (isZeroAt_g1wNeg_iff hM hσ _).2 (g1wFM_one_eq h m)

theorem g1wSg0_one : g1wSg0 1 = 0 := sub_self 1

/-- **The orientation is positive at the identity**: `oo` is positive at the operator
`(f - (σ₀, 0))'((1, z = 1, w = 0), m)` of `(z, w) ↦ (z - 1, w)`, whose derivative is the
identity, a complex linear isomorphism. -/
def G1wPosId (hM : IsLocallyRn PM n) {hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)}
    (oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy) (m : M) : Prop :=
  IsPosOr hf (mem_smoothSet_g1wAM hM (g1wOne, m)) (oo _ (mem_smoothSet_g1wAM hM (g1wOne, m)))
    (g1wNeg PM g1wSg0) (isScPlusSection_g1wNeg contDiff_g1wSg0)
    (isZeroAt_g1wNeg_one hM contDiff_g1wSg0 g1wSg0_one m)

/-- **The sign at an operator `(f - (σ, 0))'` compared with the sign at the identity**
(`ChartPoint.isPos_iff_det`). -/
theorem isPosOr_g1wNeg_iff (hM : IsLocallyRn PM 0)
    {hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)}
    (oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy) (m : M)
    {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (h : σ 1 = 0)
    (hb : Bijective (fderiv ℝ (g1wSub σ) g1wOne.2)) :
    (∃ q : ChartPoint (g1wAM PM).B ((g1wOne, m) : G1wObj × M), Bijective
      (q.stabT hf (isScPlusSection_g1wNeg hσ) (isZeroAt_g1wNeg_one hM hσ h m))) ∧
    (IsPosOr hf (mem_smoothSet_g1wAM hM (g1wOne, m))
        (oo _ (mem_smoothSet_g1wAM hM (g1wOne, m))) (g1wNeg PM σ) (isScPlusSection_g1wNeg hσ)
        (isZeroAt_g1wNeg_one hM hσ h m) ↔
      (G1wPosId hM oo m ↔
        0 < LinearMap.det (fderiv ℝ (g1wSub σ) g1wOne.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)))) := by
  obtain ⟨c, hc, hmc, hR, hF, hE, hn⟩ := exists_flatChart_g1wZ0 hM m
  have hE0 : Subsingleton (c.φ.model.E 0) := Module.finrank_zero_iff.1 hn
  let q := g1wPt hM hc g1wOne hmc
  have hS0 : (g1wAM PM).B.IsScPlusSection (g1wNeg PM g1wSg0) :=
    isScPlusSection_g1wNeg contDiff_g1wSg0
  have hx0 := isZeroAt_g1wNeg_one hM contDiff_g1wSg0 g1wSg0_one m
  have hb0 := bijective_stabT_g1wPt hM hc g1wOne hmc hR hf contDiff_g1wSg0
    (g1wFM_one_eq g1wSg0_one m) hx0 (by rw [fderiv_g1wSub_g1wSg0]; exact bijective_id)
  have hb1 := bijective_stabT_g1wPt hM hc g1wOne hmc hR hf hσ (g1wFM_one_eq h m)
    (isZeroAt_g1wNeg_one hM hσ h m) hb
  refine ⟨⟨q, hb1⟩, ?_⟩
  unfold G1wPosId
  have e1 := isPosOr_iff_chart hf (mem_smoothSet_g1wAM hM (g1wOne, m))
    (oo _ (mem_smoothSet_g1wAM hM (g1wOne, m))) (isScPlusSection_g1wNeg hσ)
    (isZeroAt_g1wNeg_one hM hσ h m) (g1wChM g1wOne c isOpen_univ)
    (isChart_g1wChM g1wOne hc isOpen_univ) (mem_g1wChM_source hM hc g1wOne hmc)
  have e0 := isPosOr_iff_chart hf (mem_smoothSet_g1wAM hM (g1wOne, m))
    (oo _ (mem_smoothSet_g1wAM hM (g1wOne, m))) hS0 hx0 (g1wChM g1wOne c isOpen_univ)
    (isChart_g1wChM g1wOne hc isOpen_univ) (mem_g1wChM_source hM hc g1wOne hmc)
  have : FiniteDimensional ℝ ↥q.T := Module.Finite.equiv (g1wPtT hM hc g1wOne hmc hR).symm
  have : FiniteDimensional ℝ ↥q.K := Module.Finite.equiv (g1wPtK hM hc g1wOne hmc hR).symm
  have key := isPos_iff_det q (toChartOr hf (mem_smoothSet_g1wAM hM (g1wOne, m)) _
      (isChart_g1wChM g1wOne hc isOpen_univ) (mem_g1wChM_source hM hc g1wOne hmc)
      (oo _ (mem_smoothSet_g1wAM hM (g1wOne, m))))
    (q.stabT_mem_linSet hf hS0 hx0 (mem_smoothSet_g1wAM hM (g1wOne, m)))
    (q.stabT_mem_linSet hf (isScPlusSection_g1wNeg hσ) (isZeroAt_g1wNeg_one hM hσ h m)
      (mem_smoothSet_g1wAM hM (g1wOne, m))) hb0 hb1
    (g1wPtTB hM hc g1wOne hmc hR) (g1wPtKB hM hc g1wOne hmc hR)
  have d0 := det_stabT_g1wPt hM hc g1wOne hmc hR hf contDiff_g1wSg0
    (g1wFM_one_eq g1wSg0_one m) hx0
  have d1 := det_stabT_g1wPt hM hc g1wOne hmc hR hf hσ (g1wFM_one_eq h m)
    (isZeroAt_g1wNeg_one hM hσ h m)
  rw [fderiv_g1wSub_g1wSg0, ContinuousLinearMap.coe_id, LinearMap.det_id] at d0
  refine e1.trans (key.trans (iff_congr e0.symm ?_))
  rw [d0, d1, one_mul]

/-- **At a branch the sign is opposite to the sign at the identity**: the derivative of
`(z, w) ↦ (-σ_l(z), w)` at a zero of `σ_l` has negative determinant. -/
theorem isPosOr_branch_iff (hM : IsLocallyRn PM 0)
    {hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)}
    (oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy) (m : M)
    {V : Set ℂ} {σ : Fin 24 → ℂ → ℂ} (h : G1wbRep g1wOne.1 V σ) (h1 : (1 : ℂ) ∈ V) {l : Fin 24}
    (h0 : σ l 1 = 0) :
    (∃ q : ChartPoint (g1wAM PM).B ((g1wOne, m) : G1wObj × M), Bijective
      (q.stabT hf (isScPlusSection_g1wNeg (h.smooth l))
        (isZeroAt_g1wNeg_one hM (h.smooth l) h0 m))) ∧
    (IsPosOr hf (mem_smoothSet_g1wAM hM (g1wOne, m))
        (oo _ (mem_smoothSet_g1wAM hM (g1wOne, m))) (g1wNeg PM (σ l))
        (isScPlusSection_g1wNeg (h.smooth l))
        (isZeroAt_g1wNeg_one hM (h.smooth l) h0 m) ↔ ¬ G1wPosId hM oo m) := by
  obtain ⟨hA, hdet⟩ := g1wSub_deriv h (x := g1wOne.2) h1 h0
  obtain ⟨hb, hi⟩ := isPosOr_g1wNeg_iff hM oo m (h.smooth l) h0 hA
  refine ⟨hb, hi.trans ?_⟩
  exact ⟨fun h' hp => absurd (h'.1 hp) (not_lt.2 hdet.le),
    fun h' => ⟨fun hp => absurd hp h', fun hd => absurd hd (not_lt.2 hdet.le)⟩⟩

open scoped Classical in
/-- **The signed weight of the canonical orientation at `((1, z = 1, w = 0), m)`** (Theorem
15.4.1, dimension `0`): `-2/24` if the orientation `oo` of `f` is positive at the identity, and
`2/24` if it is not. -/
theorem signedWeight_g1wOne (hM : IsLocallyRn PM 0)
    {hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)}
    {hsec : (g1wAM PM).B.HasScPlusSectionsThrough}
    {oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy}
    {T : (g1wAM PM).Obj → (g1wAM PM).X.PObj.OrTangent →₀ ℚ}
    (hT : IsCanonicalFor (g1wLamW PM) hf hsec oo 0 T) (m : M) :
    signedWeight (X := (g1wAM PM).X) (T (g1wOne, m)) =
      if G1wPosId hM oo m then -(2 / 24) else 2 / 24 := by
  obtain ⟨V, σ, h, hzV, hyO, hO, hrep⟩ := exists_isLocalRepOn_g1wLamW (PM := PM) g1wOne m
  have hw := g1wLamW_g1wFM_one (PM := PM) m
  have hy : ((g1wOne, m) : (g1wAM PM).Obj) ∈
      EpGroupoid.supp (fun z : (g1wAM PM).Obj => ((g1wLamW PM (g1wFM PM z) : ℚ≥0) : ℚ)) := by
    change (0 : ℚ) < ((g1wLamW PM (g1wFM PM (g1wOne, m)) : ℚ≥0) : ℚ)
    rw [hw]; norm_num
  have key := IsCanonicalFor.signedWeight_eq_sign hT hy (mem_smoothSet_g1wAM hM (g1wOne, m))
    hO hyO hrep (fun l => g1wNeg PM (σ l)) (fun l => isScPlusSection_g1wNeg (h.smooth l))
    (fun l x' hx' => sectionAdd_g1wNeg (σ l) (h.smooth l) hx') (¬ G1wPosId hM oo m)
    (fun l hl => by
      have h0 : σ l 1 = 0 := ((g1wFM_eq_g1wBrM_iff (PM := PM) (σ l) g1wOne m).1 hl.symm).2
      exact ⟨_, isPosOr_branch_iff hM oo m h hzV h0⟩)
  rw [key, hw]
  split_ifs <;> norm_num

end GWMemoir
