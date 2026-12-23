import GWMemoir.G1WA7
import GWMemoir.G1WB4
import Polyfold.Chapter15.ProductMultisection

/-!
# The multisection of `P(4,6)`: the functor, its local branches and the solutions

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 13.2.1.

At a point `((p, v), m)` of the total space, `p` on the slice `i` with slice point `(x, y)`, the
weight is `g1wLam2 x y v`: the average over the roots `u⁴ = x`, `t⁶ = y` of the indicator of
`v = (½ conj(χ u + ψ t), 0)`.

## What is formalized (namespace `GWMemoir`)

* `isScPlusSection_sigmaSection`: a family of sc⁺-sections is an sc⁺-section of the disjoint union.
* `g1wLamT`, `g1wBr σ`, `g1wOn i V`: the weight function on `G1wTot`, the section
  `p ↦ (p, (σ(z), 0))`, the open set `z ∈ V` of the slice `i`; `isWFunctor_g1wLamT`,
  `isLocalRepOn_g1wLamT`, `isScPlusMultisection_g1wLamT`.
* `g1wLamW PM`, `g1wBrM PM σ`: the same with the parameter `M`; **`isScPlusMultisection_g1wLamW`**,
  `isLocalRepOn_g1wLamW`, `exists_isLocalRepOn_g1wLamW` (24 branches of weight `1/24`).
* `g1wLamW_g1wFM`: `Λ(f(p, m))` is `2/24` if `w = 0` and `z² = 1` (slice `0`) or `z³ = 1`
  (slice `1`), and `0` otherwise; **`g1wLamW_g1wFM_pos_iff_π`**: it is positive exactly on the orbit
  of `(1, z = 1, w = 0)` times `M`.
* `g1w_image_solutions`, `isCompact_solutions_g1wLamW`: the perturbed solution set in the orbit
  space is the injective continuous image of `M`; it is compact for compact `M`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Polyfold Polyfold.MPolyfold Filter

open scoped ContDiff ComplexConjugate

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.SBLocalization

/-! ### sc⁺-sections of a disjoint union -/

section Sigma

universe u v

variable {ι : Type*} {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, ParacompactSpace (X i)] {PX : ∀ i, MPolyfold (X i)}
  {Y : ι → Type v} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
  [∀ i, ParacompactSpace (Y i)] {p : ∀ i, Y i → X i}
  [∀ i x, AddCommGroup (p i ⁻¹' {x})] [∀ i x, Module ℝ (p i ⁻¹' {x})]
  (B : ∀ i, StrongBundle (PX i) (p i))

/-- **A family of sc⁺-sections is an sc⁺-section of the disjoint union.** -/
theorem isScPlusSection_sigmaSection {g : ∀ i, X i → Y i} (hg : ∀ i, (B i).IsScPlusSection (g i)) :
    (StrongBundle.sigma B).IsScPlusSection (sigmaSection g) := by
  have h := fun i => ((B i).isScPlusSection_iff (g i)).1 (hg i)
  choose hsec g₀ hg₀ hg₀s using h
  refine ((StrongBundle.sigma B).isScPlusSection_iff _).2
    ⟨isSection_sigmaSection hsec, (sigmaOneEquiv B).symm ∘ Sigma.map id g₀, ?_, ?_⟩
  · funext x
    obtain ⟨i, x⟩ := x
    change (⟨i, (B i).oneVal (g₀ i x)⟩ : Σ i, Y i) = ⟨i, g i x⟩
    rw [← hg₀ i]
    rfl
  · exact (isScSmoothMap_sigmaOneEquiv_symm B).comp
      (MPolyfold.isScSmoothMap_sigmaMap _ fun i => hg₀s i)

end Sigma

/-! ### The slice point -/

/-- The slice point of `p` in the two notations. -/
theorem g1wbSl_eq (p : G1wObj) : g1wbSl p.1 (g1wZ p) = (g1wSl p 0, g1wSl p 1) := by
  obtain ⟨i, x⟩ := p
  fin_cases i <;> rfl

theorem g1wbSl_fst (p : G1wObj) : (g1wbSl p.1 (g1wZ p)).1 = g1wSl p 0 :=
  congrArg Prod.fst (g1wbSl_eq p)

theorem g1wbSl_snd (p : G1wObj) : (g1wbSl p.1 (g1wZ p)).2 = g1wSl p 1 :=
  congrArg Prod.snd (g1wbSl_eq p)

/-! ### The weight function on `G1wTot` -/

/-- **The weight function**: at `(p, v)`, with `(x, y)` the slice point of `p`, the average over
the roots `u⁴ = x`, `t⁶ = y` of the indicator of `v = (½ conj(χ u + ψ t), 0)`. -/
def g1wLamT (e : G1wTot) : ℚ≥0 := g1wLam2 (g1wSl (g1wP e) 0) (g1wSl (g1wP e) 1) (g1wCE (g1wV e))

theorem g1wLamT_TM (p : G1wObj) (a b : ℂ) :
    g1wLamT (g1wTM p (g1wMk a b)) = g1wLam2 (g1wSl p 0) (g1wSl p 1) (a, b) := rfl

/-- **`Λ` is a functor** (Definition 13.2.1): `λ` carries the roots to the roots. -/
theorem isWFunctor_g1wLamT : IsWFunctor g1wA g1wLamT := by
  rintro ⟨⟨q, e⟩, hq⟩
  have h : g1wP e = g1wSrc q := hq
  change g1wLamT (g1wMu ⟨(q, e), hq⟩) = g1wLamT e
  unfold g1wLamT
  have h1 : g1wP (g1wMu ⟨(q, e), hq⟩) = g1wTgt q := g1wP_mu _
  have h2 : g1wCE (g1wV (g1wMu ⟨(q, e), hq⟩)) =
      (conj (g1wL q) * (g1wCE (g1wV e)).1, conj (g1wL q) * (g1wCE (g1wV e)).2) := rfl
  rw [h1, h2, h, g1wSl_tgt, g1wSl_tgt]
  exact g1wLam2_smul (g1wL_ne_zero q) _ _ _

/-! ### The branches -/

/-- **The section `p ↦ (p, (σ(z), 0))`** of a function `σ` of the slice coordinate. -/
def g1wBr (σ : ℂ → ℂ) : G1wObj → G1wTot :=
  StrongBundle.sigmaSection fun _ : Fin 2 =>
    graphSection fun x : Fin 4 → ℝ => g1wMk (σ (g1wFst x)) 0

theorem g1wBr_apply (σ : ℂ → ℂ) (p : G1wObj) : g1wBr σ p = g1wTM p (g1wMk (σ (g1wZ p)) 0) := rfl

theorem contDiff_g1wBr {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun x : Fin 4 → ℝ => g1wMk (σ (g1wFst x)) 0 :=
  contDiff_g1wMk.comp ((hσ.comp contDiff_g1wFst).prodMk contDiff_const)

theorem isScPlusSection_g1wBr {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) :
    g1wB.IsScPlusSection (g1wBr σ) :=
  isScPlusSection_sigmaSection (fun _ : Fin 2 => bundle 4 4) fun _ =>
    isScPlusSection_graphSection (contDiff_g1wBr hσ)

/-- The open set `z ∈ V` of the slice `i`. -/
def g1wOn (i : Fin 2) (V : Set ℂ) : Set G1wObj := {p | p.1 = i ∧ g1wZ p ∈ V}

theorem isOpen_g1wOn (i : Fin 2) {V : Set ℂ} (hV : IsOpen V) : IsOpen (g1wOn i V) :=
  ((isOpen_discrete {i}).preimage (continuous_sigma fun _ => continuous_const :
    Continuous fun p : G1wObj => p.1)).inter (hV.preimage continuous_g1wZ)

theorem eq_g1wBr_iff (σ : ℂ → ℂ) (e : G1wTot) :
    e = g1wBr σ (g1wP e) ↔ g1wCE (g1wV e) = (σ (g1wZ (g1wP e)), 0) := by
  constructor
  · intro h
    exact congrArg (fun e : G1wTot => g1wCE (g1wV e)) h
  · intro h
    refine g1wTot_ext rfl (g1wCE.injective ?_)
    exact h

/-- **The local representation of `Λ`** by the branches `p ↦ (p, (σ_l(z), 0))` of weight `1/24`. -/
theorem isLocalRepOn_g1wLamT {i : Fin 2} {V : Set ℂ} {σ : Fin 24 → ℂ → ℂ} (h : G1wbRep i V σ) :
    IsLocalRepOn g1wA g1wLamT (g1wOn i V) (k := 24) (fun l => g1wBr (σ l))
      (fun _ => (1 / 24 : ℚ≥0)) := by
  classical
  refine ⟨fun _ => by norm_num, fun l => IsScPlusSectionOn.of_isScPlusSection (A := g1wA)
    (isScPlusSection_g1wBr (h.smooth l)) (isOpen_g1wOn i h.isOpen), sum_g1wb_weights, ?_⟩
  rintro e ⟨hi, hz⟩
  have hi' : (g1wP e).1 = i := hi
  have hr := h.rep2 hz (g1wCE (g1wV e))
  rw [← hi', g1wbSl_eq] at hr
  refine hr.trans (Finset.sum_congr rfl fun l _ => ?_)
  by_cases hl : g1wCE (g1wV e) = (σ l (g1wZ (g1wP e)), 0)
  · exact (if_pos hl).trans (if_pos ((eq_g1wBr_iff _ e).2 hl)).symm
  · exact (if_neg hl).trans (if_neg fun h' => hl ((eq_g1wBr_iff _ e).1 h')).symm

/-- **`Λ` is an sc⁺-multisection** (Definition 13.2.1). -/
theorem isScPlusMultisection_g1wLamT : IsScPlusMultisection g1wA g1wLamT := by
  refine ⟨isWFunctor_g1wLamT, fun p => ?_⟩
  obtain ⟨V, σ, hz, h⟩ := exists_g1wbRep_fin p.1 (g1wZ p)
  exact hasLocalSectionStructure_of_isLocalRepOn (isOpen_g1wOn p.1 h.isOpen) ⟨rfl, hz⟩
    (isLocalRepOn_g1wLamT h)

/-! ### `Λ(f(p))` -/

/-- **`Λ(f(p))` is `2/24` if `w = 0` and `z² = 1` (slice `0`), `z³ = 1` (slice `1`), and `0`
otherwise.** -/
theorem g1wLamT_g1wF (p : G1wObj) :
    g1wLamT (g1wF p) = if g1wW p = 0 ∧ g1wZ p ^ g1wbExp p.1 = 1 then 2 / 24 else 0 := by
  rw [g1wF_apply, g1wLamT_TM, ← g1wbSl_fst, ← g1wbSl_snd]
  exact g1wLam2_section p.1 (g1wZ p) (g1wW p)

theorem g1wLamT_g1wF_pos_iff (p : G1wObj) :
    0 < g1wLamT (g1wF p) ↔ g1wW p = 0 ∧ g1wZ p ^ g1wbExp p.1 = 1 := by
  rw [g1wLamT_g1wF]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by norm_num⟩
  · exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' h⟩

/-- The points with `w = 0` and a zero as slice point are the orbit of `(1, z = 1, w = 0)`. -/
theorem g1w_zero_iff_π (p : G1wObj) :
    (g1wW p = 0 ∧ g1wZ p ^ g1wbExp p.1 = 1) ↔ g1wX.π g1wOne = g1wX.π p := by
  rw [g1w_π_eq_iff, ← g1wbSl_orbit_iff, g1wbSl_fst, g1wbSl_snd]
  have h0 : g1wW g1wOne = 0 := rfl
  constructor
  · rintro ⟨hw, t, ht, hx, hy⟩
    refine ⟨t, fun k => ?_, by rw [hw, h0, mul_zero]⟩
    rw [g1wSl_one, mul_one]
    fin_cases k
    · exact hx
    · exact hy
  · rintro ⟨t, hk, hw⟩
    have h1 : ∀ k, g1wSl p k = t ^ g1wd k := fun k => by rw [hk k, g1wSl_one, mul_one]
    refine ⟨by rw [hw, h0, mul_zero], t, fun ht => ?_, h1 0, h1 1⟩
    have h2 := g1wSl_self p
    rw [h1, ht, zero_pow (g1wd_ne_zero _)] at h2
    exact zero_ne_one h2

/-! ### With the parameter `M` -/

section Model

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] (PM : MPolyfold M)

/-- **The multisection `Λ`** on the total space `G1wTot × M`: the weight does not depend on
`m`. -/
def g1wLamW : (g1wAM PM).W → ℚ≥0 := fun w => g1wLamT w.1

/-- **The branch `(p, m) ↦ ((p, (σ(z), 0)), m)`.** -/
def g1wBrM (σ : ℂ → ℂ) : (g1wAM PM).Obj → (g1wAM PM).W := Prod.map (g1wBr σ) (g1wPM : M → M)

variable {PM}

theorem g1wLamW_apply (e : G1wTot) (m : M) : g1wLamW PM (e, m) = g1wLamT e := rfl

theorem g1wLamW_eq (p : G1wObj) (a b : ℂ) (m : M) :
    g1wLamW PM (g1wTM p (g1wMk a b), m) = g1wLam2 (g1wSl p 0) (g1wSl p 1) (a, b) := rfl

theorem g1wBrM_apply (σ : ℂ → ℂ) (p : G1wObj) (m : M) :
    g1wBrM PM σ (p, m) = (g1wTM p (g1wMk (σ (g1wZ p)) 0), m) := rfl

theorem isScPlusSection_g1wPM : (g1wZ0 PM).IsScPlusSection (g1wPM : M → M) := by
  have h := StrongBundle.isScPlusSection_fiberZero (B := g1wZ0 PM)
  have e : fiberZero (g1wPM : M → M) = g1wPM := funext fiberZero_g1wPM
  rwa [e] at h

/-- The branches are sc⁺-sections. -/
theorem isScPlusSection_g1wBrM {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) :
    (g1wAM PM).B.IsScPlusSection (g1wBrM PM σ) :=
  StrongBundle.IsScPlusSection.prod (isScPlusSection_g1wBr hσ) isScPlusSection_g1wPM

theorem isWFunctor_g1wLamW : IsWFunctor (g1wAM PM) (g1wLamW PM) := by
  rintro ⟨⟨q, w⟩, hq⟩
  have hq1 : (q.1, w.1) ∈ pullbackSpace g1wP g1wX.src := congrArg Prod.fst hq
  exact isWFunctor_g1wLamT ⟨(q.1, w.1), hq1⟩

theorem eq_g1wBrM_iff (σ : ℂ → ℂ) (w : G1wTot × M) :
    (w : (g1wAM PM).W) = g1wBrM PM σ ((g1wAM PM).P w) ↔ w.1 = g1wBr σ (g1wP w.1) :=
  ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩

/-- **The local representation of `Λ`** over `{z ∈ V} × M` by the 24 branches
`(p, m) ↦ ((p, (σ_l(z), 0)), m)` of weight `1/24`. -/
theorem isLocalRepOn_g1wLamW {i : Fin 2} {V : Set ℂ} {σ : Fin 24 → ℂ → ℂ} (h : G1wbRep i V σ) :
    IsLocalRepOn (g1wAM PM) (g1wLamW PM) (g1wOn i V ×ˢ (univ : Set M)) (k := 24)
      (fun l => g1wBrM PM (σ l)) (fun _ => (1 / 24 : ℚ≥0)) := by
  classical
  have h0 := isLocalRepOn_g1wLamT h
  have hO : IsOpen (g1wOn i V ×ˢ (univ : Set M)) := (isOpen_g1wOn i h.isOpen).prod isOpen_univ
  refine ⟨h0.1, fun l => IsScPlusSectionOn.of_isScPlusSection (A := g1wAM PM)
    (isScPlusSection_g1wBrM (h.smooth l)) hO, h0.2.2.1, fun w hw => ?_⟩
  refine (h0.2.2.2 w.1 hw.1).trans (Finset.sum_congr rfl fun l _ => ?_)
  by_cases hl : w.1 = g1wBr (σ l) (g1wP w.1)
  · exact (if_pos hl).trans (if_pos ((eq_g1wBrM_iff _ w).2 hl)).symm
  · exact (if_neg hl).trans (if_neg fun h' => hl ((eq_g1wBrM_iff _ w).1 h')).symm

/-- **Around every object there are 24 sc⁺-branches of weight `1/24`.** -/
theorem exists_isLocalRepOn_g1wLamW (p : G1wObj) (m : M) :
    ∃ (V : Set ℂ) (σ : Fin 24 → ℂ → ℂ), G1wbRep p.1 V σ ∧ g1wZ p ∈ V ∧
      ((p, m) : G1wObj × M) ∈ g1wOn p.1 V ×ˢ (univ : Set M) ∧
      IsOpen (g1wOn p.1 V ×ˢ (univ : Set M)) ∧
      IsLocalRepOn (g1wAM PM) (g1wLamW PM) (g1wOn p.1 V ×ˢ (univ : Set M)) (k := 24)
        (fun l => g1wBrM PM (σ l)) (fun _ => (1 / 24 : ℚ≥0)) := by
  obtain ⟨V, σ, hz, h⟩ := exists_g1wbRep_fin p.1 (g1wZ p)
  exact ⟨V, σ, h, hz, ⟨⟨rfl, hz⟩, mem_univ _⟩, (isOpen_g1wOn _ h.isOpen).prod isOpen_univ,
    isLocalRepOn_g1wLamW h⟩

/-- **`Λ` is an sc⁺-multisection** (Definition 13.2.1). -/
theorem isScPlusMultisection_g1wLamW : IsScPlusMultisection (g1wAM PM) (g1wLamW PM) := by
  refine ⟨isWFunctor_g1wLamW, ?_⟩
  rintro ⟨p, m⟩
  obtain ⟨V, σ, h, hz, hx, hO, hr⟩ := exists_isLocalRepOn_g1wLamW (PM := PM) p m
  exact hasLocalSectionStructure_of_isLocalRepOn (A := g1wAM PM) hO hx hr

/-! ### The perturbed solutions -/

/-- **`Λ(f(p, m))` is `2/24` if `w = 0` and `z² = 1` (slice `0`), `z³ = 1` (slice `1`), and `0`
otherwise.** -/
theorem g1wLamW_g1wFM (x : G1wObj × M) :
    g1wLamW PM (g1wFM PM x) =
      if g1wW x.1 = 0 ∧ g1wZ x.1 ^ g1wbExp x.1.1 = 1 then 2 / 24 else 0 := g1wLamT_g1wF x.1

theorem g1wLamW_g1wFM_pos_iff (x : G1wObj × M) :
    0 < g1wLamW PM (g1wFM PM x) ↔ g1wW x.1 = 0 ∧ g1wZ x.1 ^ g1wbExp x.1.1 = 1 :=
  g1wLamT_g1wF_pos_iff x.1

theorem g1wLamW_g1wFM_of_pos {x : G1wObj × M} (h : 0 < g1wLamW PM (g1wFM PM x)) :
    g1wLamW PM (g1wFM PM x) = 2 / 24 := by
  rw [g1wLamW_g1wFM, if_pos ((g1wLamW_g1wFM_pos_iff x).1 h)]

/-- `Λ(f(1, z = 1, w = 0, m)) = 2/24`. -/
theorem g1wLamW_g1wFM_one (m : M) : g1wLamW PM (g1wFM PM (g1wOne, m)) = 2 / 24 := by
  rw [g1wLamW_g1wFM]
  exact if_pos ⟨rfl, one_pow _⟩

/-- **The perturbed solutions are the orbit of `(1, z = 1, w = 0)` times `M`.** -/
theorem g1wLamW_g1wFM_pos_iff_π (p : G1wObj) (m : M) :
    0 < g1wLamW PM (g1wFM PM (p, m)) ↔ (g1wXM PM).π (g1wOne, m) = (g1wXM PM).π (p, m) := by
  rw [g1wLamW_g1wFM_pos_iff, g1wXM_π_eq_iff, ← g1w_π_eq_iff]
  exact (g1w_zero_iff_π p).trans (and_iff_left rfl).symm

/-- Every perturbed solution is isomorphic to a point `(1, z = 1, w = 0, m)`. -/
theorem g1w_exists_π_eq {x : G1wObj × M} (h : 0 < g1wLamW PM (g1wFM PM x)) :
    ∃ m : M, (g1wXM PM).π (g1wOne, m) = (g1wXM PM).π x :=
  ⟨x.2, (g1wLamW_g1wFM_pos_iff_π x.1 x.2).1 h⟩

/-- The points `|(1, z = 1, w = 0, m)|` are different for different `m`. -/
theorem injective_g1w_π_one : Injective fun m : M => (g1wXM PM).π (g1wOne, m) :=
  fun _ _ h => (g1wXM_π_eq_iff.1 h).2

theorem continuous_g1w_π_one : Continuous fun m : M => (g1wXM PM).π (g1wOne, m) :=
  (g1wXM PM).continuous_π.comp (continuous_const.prodMk continuous_id)

/-- **The perturbed solution set in the orbit space is `{|(1, z = 1, w = 0, m)| : m ∈ M}`.** -/
theorem g1w_image_solutions :
    (g1wXM PM).π '' {x : G1wObj × M | 0 < g1wLamW PM (g1wFM PM x)} =
      range fun m : M => (g1wXM PM).π (g1wOne, m) := by
  ext ζ
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact g1w_exists_π_eq hx
  · rintro ⟨m, rfl⟩
    exact ⟨(g1wOne, m), (g1wLamW_g1wFM_pos_iff_π g1wOne m).2 rfl, rfl⟩

/-- **The perturbed solution set has compact orbit space**, for compact `M`. -/
theorem isCompact_solutions_g1wLamW [CompactSpace M] :
    IsCompact ((g1wXM PM).π '' {x : G1wObj × M | 0 < g1wLamW PM (g1wFM PM x)}) := by
  rw [g1w_image_solutions]
  exact isCompact_range continuous_g1w_π_one

end Model

end GWMemoir
