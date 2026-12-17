import GWMemoir.P1TripCR
import GWMemoir.P1TripDom
import Polyfold.Chapter2.LevelsWeak
import Polyfold.Chapter2.StrongBundle
import Polyfold.Chapter6.SolutionFaces

/-!
# The evaluation maps on the charts at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
evaluation maps are sc-smooth), on the charts at the stratum `D₁₂₃` of `M̄₀,₃(ℙ¹, 1)`
(`GWMemoir.P1TripCR`): the parameters are `(λ, a, x)`, `κ = κ₀ + λ ∈ Λ₀`, `x ∈ E_c`, and the
marked points are `p1TripMarked l κ` (`GWMemoir.P1TripDom`).  The last marked point
`χ⁻¹(lκ)` of the ghost moves with `κ`.

## Evaluation of the sections

For a tree chart `C`, `x ∈ E_c` represents a continuous section `η_x` along `c.fold`
(`p1teSec`), and `p1teEv C y : x ↦ η_x(y)` is a continuous linear map for every point `y`
(the limit argument of `GWMemoir.ntStabEv`).  On an open set `N` where `c.fold` is constant
(a ghost component), the sections are continuous on `N` (`p1te_continuousOn_sec`); on a
compact `K ⊆ N` the evaluations are bounded uniformly in `y ∈ K` (`p1te_exists_bound`, by the
uniform boundedness principle) and `(y, x) ↦ η_x(y)` is continuous on `K × E_c`
(`p1te_continuousOn_eval`).

## On the chart domain

* **`p1teFix_isScSmooth`**: at a fixed point `y`, `(λ, a, x) ↦ η_x(y)` is sc-smooth on every
  sc-domain (it is `C^∞` on every level, Corollary 1.2.5);
  **`p1teFixEx_isScSmooth`**: so is `(λ, a, x) ↦ ex(c(y), η_x(y))` for the local addition
  `p1NLoc`, read in `ℝ³` (`p1teLocE_eq`).
* **`p1teMov_isSc0`**: at a point `p(κ₀ + λ)` moving continuously in a compact subset of a set
  where `c.fold` is constant, `(λ, a, x) ↦ η_x(p(κ₀ + λ))` is sc⁰ on the chart domain;
  `p1teMovEx_isSc0`: likewise after `ex`.
* `P1TripEvMovSc`: the named input that the moving evaluation is sc-smooth.  It holds for a
  constant point (`p1te_movSc_const`); under it, the moving evaluation after `ex` is sc-smooth
  (`P1TripEvMovSc.ex`).

## At `D₁₂₃`

On `sphTree2` the ghost `range inr` is open and compact, and `c.fold = e₂` there.  The marked
points `0, …, 3` of `p1TripMarked l κ` do not depend on `κ` (`p1te_marked_fix`); the point `4`
is `p1teGhostPt l κ = inr χ⁻¹(lκ)`, continuous in `κ`.

* **`p1te_D123`**: for every chart `C` at `ntCentre2`, every `l`, open `Λ₀ ⊆ ℂ`, `κ₀`, and every
  open `U`: the evaluations at the marked points `0, …, 3` (and after `ex`) are sc-smooth on
  the chart domain, and the evaluation at the moving point `4` (and after `ex`) is sc⁰.
* `p1te_lam_one`: `{|κ + 1| < 1/2} ⊆ Λ_1`, so the marking `p1TripMarked 1 κ` is admissible.
* **`p1te_witness`**: at `l = 1`, `κ₀ = −1`, `Λ₀ = {|κ + 1| < 1/2}`: a chart with the
  Cauchy–Riemann conclusions of `GWMemoir.p1trc_main_D123` (index `6`) and the evaluation
  statements above.

## What is not proved here

The sc-smoothness of the moving evaluation (`P1TripEvMovSc` at `p1teGhostPt l`).  Level `m`
of `E_c` is `H^{3+m}` on the ghost disc blocks; the library has the sup bound (`H³ ⊂ C⁰`) and
the `C¹` bound of the disc coordinates at level `0` (`GWMemoir.P1NZeroBound`), but not
`H^{3+m} ⊂ C^{m+1}` with bounds on the levels, which the criterion
`IsScSmooth.of_contDiffOn_levels_finiteDimensional_text` needs (`C^{l+1}` on level `l`).
Another route is the reparametrization `GWMemoir.Cor255.memoir_corollary_2_55` along the
translations of a ghost disc, followed by the evaluation at a fixed point of `H³(K)`; it
needs the passage from `E_c` to a ghost disc block in the coordinates of `C.A` and a
continuous linear evaluation on the restriction spaces `rpD_Hon`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The evaluation of the sections of `E_c` -/

section Eval

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- `E_c ⊆ H^{3,δ₀}_c(c*TS²)`. -/
def p1teFu (x : (ntEuSc C) 0) : (ntFuSc C) 0 := ⟨x.1, ntEu_le C x.2⟩

/-- **The section along `c.fold` represented by `x ∈ E_c`.** -/
def p1teSec (x : (ntEuSc C) 0) : Section E2 T.X := ntSecOf C (p1teFu C x)

lemma p1teSec_spec (x : (ntEuSc C) 0) :
    IsContSection c.fold (p1teSec C x) ∧ IsMatchingSection T.X (p1teSec C x) ∧
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (p1teSec C x) x.1 :=
  ntSecOf_spec C _

lemma p1teSec_eq {x : (ntEuSc C) 0} {η : Section E2 T.X} (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1) :
    p1teSec C x = η :=
  ntSecOf_eq C (x := p1teFu C x) hc hr

/-- **The evaluation at a point `y`**, `x ↦ η_x(y)`, a continuous linear map on `E_c`. -/
def p1teEv (y : T.X.S) : (ntEuSc C) 0 →L[ℝ] E2 where
  toFun x := p1teSec C x y
  map_add' x x' := by
    have h := p1teSec_spec C x
    have h' := p1teSec_spec C x'
    rw [p1teSec_eq C (x := x + x') (h.1.add h'.1) (h.2.2.add h'.2.2)]
    rfl
  map_smul' r x := by
    have h := p1teSec_spec C x
    rw [p1teSec_eq C (x := r • x) (h.1.smul r) (h.2.2.smul r)]
    rfl
  cont := by
    refine continuous_iff_seqContinuous.2 fun xs x hx => ?_
    have hv : Tendsto (fun n => (xs n).1) atTop (𝓝 x.1) :=
      (continuous_subtype_val.tendsto x).comp hx
    obtain ⟨η', hc', hr', hlim⟩ := exists_limit_section_nodal C.ntAtlas
      c.contMDiff_fold.continuous hv (fun n => (p1teSec_spec C (xs n)).1)
      (fun n => (p1teSec_spec C (xs n)).2.2)
    have e := p1teSec_eq C hc' hr'
    change Tendsto (fun n => p1teSec C (xs n) y) atTop (𝓝 (p1teSec C x y))
    rw [e]
    exact hlim y

lemma p1teEv_apply (y : T.X.S) (x : (ntEuSc C) 0) : p1teEv C y x = p1teSec C x y := rfl

/-- The sections vanish at the stabilization points. -/
lemma p1teEv_sigma (l : Fin C.s) (x : (ntEuSc C) 0) : p1teEv C (C.σ l) x = 0 := by
  obtain ⟨η, hc, -, hr, h⟩ := (mem_ntEu_iff C).1 x.2
  rw [p1teEv_apply, p1teSec_eq C hc hr]
  exact h l

variable {C}

/-- **On an open set where `c.fold` is constant, the sections are continuous.** -/
theorem p1te_continuousOn_sec {N : Set T.X.S} (hN : IsOpen N) {q : S2}
    (hq : ∀ y ∈ N, c.fold y = q) {η : Section E2 T.X} (hc : IsContSection c.fold η) :
    ContinuousOn η N := by
  intro x hx
  refine (ContinuousAt.congr (hc x) ?_).continuousWithinAt
  filter_upwards [hN.mem_nhds hx] with y hy
  rw [hq y hy, hq x hx]
  exact tangentCoordChange_self (mem_extChartAt_source q)

/-- **The evaluations on a compact `K ⊆ N` are uniformly bounded** (uniform boundedness). -/
theorem p1te_exists_bound {N K : Set T.X.S} (hN : IsOpen N) (hK : IsCompact K) (hKN : K ⊆ N)
    {q : S2} (hq : ∀ y ∈ N, c.fold y = q) : ∃ M, ∀ y ∈ K, ‖p1teEv C y‖ ≤ M := by
  have h : ∀ x, ∃ M, ∀ y : K, ‖p1teEv C y x‖ ≤ M := fun x => by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((p1te_continuousOn_sec hN hq (p1teSec_spec C x).1).mono hKN)
    exact ⟨M, fun y => hM y y.2⟩
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun y : K => p1teEv C y) h
  exact ⟨M, fun y hy => hM ⟨y, hy⟩⟩

/-- **`(y, x) ↦ η_x(y)` is continuous on `K × E_c`.** -/
theorem p1te_continuousOn_eval {N K : Set T.X.S} (hN : IsOpen N) (hK : IsCompact K)
    (hKN : K ⊆ N) {q : S2} (hq : ∀ y ∈ N, c.fold y = q) :
    ContinuousOn (fun p : T.X.S × (ntEuSc C) 0 => p1teEv C p.1 p.2) (K ×ˢ univ) := by
  obtain ⟨M, hM⟩ := p1te_exists_bound (C := C) hN hK hKN hq
  rintro ⟨y₀, x₀⟩ ⟨hy₀, -⟩
  have hca : ContinuousAt (p1teSec C x₀) y₀ :=
    (p1te_continuousOn_sec hN hq (p1teSec_spec C x₀).1).continuousAt (hN.mem_nhds (hKN hy₀))
  have h1 : Tendsto (fun p : T.X.S × (ntEuSc C) 0 => p1teEv C p.1 x₀)
      (𝓝[K ×ˢ univ] (y₀, x₀)) (𝓝 (p1teEv C y₀ x₀)) :=
    (hca.comp continuousAt_fst).continuousWithinAt
  have h2 : Tendsto (fun p : T.X.S × (ntEuSc C) 0 => p1teEv C p.1 (p.2 - x₀))
      (𝓝[K ×ˢ univ] (y₀, x₀)) (𝓝 0) := by
    have hb : Tendsto (fun p : T.X.S × (ntEuSc C) 0 => M * ‖p.2 - x₀‖)
        (𝓝[K ×ˢ univ] (y₀, x₀)) (𝓝 0) := by
      have : Continuous fun p : T.X.S × (ntEuSc C) 0 => M * ‖p.2 - x₀‖ :=
        continuous_const.mul ((continuous_snd.sub continuous_const).norm)
      have h0 := (this.tendsto (y₀, x₀)).mono_left (nhdsWithin_le_nhds (s := K ×ˢ univ))
      simpa using h0
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact ((p1teEv C p.1).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM p.1 hp.1) (norm_nonneg _))
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun p => ?_
  rw [map_sub, add_sub_cancel]

end Eval

/-! ## 2. The local addition `p1NLoc` at a fixed base point -/

/-- `v ↦ ex(q, v)` for the local addition `p1NLoc`, read in `ℝ³`. -/
def p1teLocE (q : S2) (v : E2) : E3 := p1lG (p1lCen (q : E3)) (q : E3) (incD q v)

lemma p1teLocE_eq (q : S2) (v : E2) : p1teLocE q v = ((p1NLoc.ex ⟨q, v⟩ : S2) : E3) :=
  (p1NLoc_ex_coe q v).symm

theorem contDiff_p1teLocE (q : S2) : ContDiff ℝ ∞ (p1teLocE q) := by
  have hg : ContDiff ℝ ∞ fun v : E2 => (p1lCen (q : E3), ((q : E3), incD q v)) :=
    contDiff_const.prodMk (contDiff_const.prodMk (incD q).contDiff)
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  have h := ContDiffAt.comp (g := fun w : E3 × E3 × E3 => p1lG w.1 w.2.1 w.2.2)
    (f := fun v : E2 => (p1lCen (q : E3), ((q : E3), incD q v))) v
    (contDiffAt_p1lG (q := (p1lCen (q : E3), ((q : E3), incD q v))) (p1lCen_ne q))
    hg.contDiffAt
  exact h

/-! ## 3. On the chart domain -/

section Chart

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- An sc⁰ map into a constant sc-structure from a continuous map on level `0`. -/
theorem p1te_isSc0_const {E : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {U : Set (E 0)} {f : E 0 → (ScBanach.const W) 0}
    (hf : ContinuousOn f U) : IsSc0 E (ScBanach.const W) U f := by
  have hlvl : ∀ m, levelMap f m = f ∘ E.toBase m := fun m => funext fun x =>
    levelMap_eq_of_toBase_eq (ScBanach.const_toBase W m _)
  refine ⟨fun m x _ => ⟨f (E.toBase m x), ScBanach.const_toBase W m _⟩, fun m => ?_⟩
  rw [hlvl]
  exact hf.comp (E.toBase m).continuous.continuousOn (E.mapsTo_toBase_lvlSet U m)

lemma p1te_toBase_snd (l : ℕ) (z : (parDom (Λ × V) (ntEuSc C)) l) :
    ((parDom (Λ × V) (ntEuSc C)).toBase l z).2 = (ntEuSc C).toBase l z.2 := by
  rw [ScBanach.prodScale_toBase]

lemma p1te_toBase_fst (l : ℕ) (z : (parDom (Λ × V) (ntEuSc C)) l) :
    ((parDom (Λ × V) (ntEuSc C)).toBase l z).1 = z.1 := by
  rw [ScBanach.prodScale_toBase]
  exact ScBanach.const_toBase _ l _

/-- **The evaluation at a fixed point `y`**, `(λ, a, x) ↦ η_x(y)`. -/
def p1teFix (y : T.X.S) : (parDom (Λ × V) (ntEuSc C)) 0 → E2 := fun z => p1teEv C y z.2

/-- **The evaluation at a fixed point after `ex`**, `(λ, a, x) ↦ ex(c(y), η_x(y))` in `ℝ³`. -/
def p1teFixEx (y : T.X.S) : (parDom (Λ × V) (ntEuSc C)) 0 → E3 :=
  fun z => p1teLocE (c.fold y) (p1teEv C y z.2)

/-- On level `l`, the fixed evaluation is the continuous linear map
`(λ, a, x) ↦ η_{ι x}(y)`. -/
lemma p1teFix_comp_toBase (y : T.X.S) (l : ℕ) :
    p1teFix (Λ := Λ) (V := V) C y ∘ (parDom (Λ × V) (ntEuSc C)).toBase l =
      ((p1teEv C y).comp ((ntEuSc C).toBase l)).comp
        (ContinuousLinearMap.snd ℝ (Λ × V) ((ntEuSc C) l)) := by
  funext z
  change p1teEv C y ((parDom (Λ × V) (ntEuSc C)).toBase l z).2 = _
  rw [p1te_toBase_snd]
  rfl

/-- **The evaluation at a fixed point is sc-smooth** on every sc-domain of `(Λ × V) ⊕ E_c`. -/
theorem p1teFix_isScSmooth {U : Set ((parDom (Λ × V) (ntEuSc C)) 0)}
    (hU : IsScDomain (parDom (Λ × V) (ntEuSc C)) U) (y : T.X.S) :
    IsScSmooth (E := parDom (Λ × V) (ntEuSc C)) (F := ScBanach.const E2) U
      (p1teFix C y) := by
  refine IsScSmooth.of_contDiffOn_levels_finiteDimensional_text hU fun l => ?_
  rw [p1teFix_comp_toBase]
  exact (ContinuousLinearMap.contDiff _).contDiffOn

/-- **The evaluation at a fixed point after `ex` is sc-smooth.** -/
theorem p1teFixEx_isScSmooth {U : Set ((parDom (Λ × V) (ntEuSc C)) 0)}
    (hU : IsScDomain (parDom (Λ × V) (ntEuSc C)) U) (y : T.X.S) :
    IsScSmooth (E := parDom (Λ × V) (ntEuSc C)) (F := ScBanach.const E3) U
      (p1teFixEx C y) := by
  refine IsScSmooth.of_contDiffOn_levels_finiteDimensional_text hU fun l => ?_
  have e : p1teFixEx (Λ := Λ) (V := V) C y ∘ (parDom (Λ × V) (ntEuSc C)).toBase l =
      p1teLocE (c.fold y) ∘ (p1teFix C y ∘ (parDom (Λ × V) (ntEuSc C)).toBase l) := rfl
  rw [e, p1teFix_comp_toBase]
  exact ((contDiff_p1teLocE _).of_le (natCast_add_one_le_infty l) |>.comp
    (ContinuousLinearMap.contDiff _)).contDiffOn

/-- **The evaluation at a point moving with `κ = κ₀ + λ`**, `(λ, a, x) ↦ η_x(p(κ₀ + λ))`. -/
def p1teMov (p : Λ → T.X.S) (κ₀ : Λ) : (parDom (Λ × V) (ntEuSc C)) 0 → E2 :=
  fun z => p1teEv C (p (κ₀ + z.1.1)) z.2

/-- The moving evaluation after `ex` at a base point `q`. -/
def p1teMovEx (q : S2) (p : Λ → T.X.S) (κ₀ : Λ) : (parDom (Λ × V) (ntEuSc C)) 0 → E3 :=
  fun z => p1teLocE q (p1teMov C p κ₀ z)

lemma p1teMov_const (y : T.X.S) (κ₀ : Λ) :
    p1teMov (V := V) C (fun _ => y) κ₀ = p1teFix C y := rfl

variable {C}

/-- The moving evaluation is continuous on level `0` of the chart domain. -/
theorem p1teMov_continuousOn {N K : Set T.X.S} (hN : IsOpen N) (hK : IsCompact K)
    (hKN : K ⊆ N) {q : S2} (hq : ∀ y ∈ N, c.fold y = q) {Λ₀ : Set Λ} {p : Λ → T.X.S}
    (hp : ContinuousOn p Λ₀) (hpK : MapsTo p Λ₀ K) (κ₀ : Λ)
    (U : Set ((parDom V (ntEuSc C)) 0)) :
    ContinuousOn (p1teMov C p κ₀) (p1trcDom Λ₀ κ₀ U) := by
  have hc := p1te_continuousOn_eval (C := C) hN hK hKN hq
  have h1 : Continuous fun z : (parDom (Λ × V) (ntEuSc C)) 0 => κ₀ + z.1.1 :=
    continuous_const.add (continuous_fst.comp continuous_fst)
  have hlam : ContinuousOn (fun z : (parDom (Λ × V) (ntEuSc C)) 0 => p (κ₀ + z.1.1))
      (p1trcDom Λ₀ κ₀ U) :=
    hp.comp h1.continuousOn fun z hz => hz.1
  have h2 : ContinuousOn (fun z : (parDom (Λ × V) (ntEuSc C)) 0 => (p (κ₀ + z.1.1), z.2))
      (p1trcDom Λ₀ κ₀ U) :=
    hlam.prodMk continuous_snd.continuousOn
  have h3 := ContinuousOn.comp (g := fun p : T.X.S × (ntEuSc C) 0 => p1teEv C p.1 p.2) hc h2
    fun z hz => ⟨hpK hz.1, mem_univ _⟩
  exact h3

/-- **The moving evaluation is sc⁰** on the chart domain, for a point moving continuously in a
compact subset of an open set where `c.fold` is constant. -/
theorem p1teMov_isSc0 {N K : Set T.X.S} (hN : IsOpen N) (hK : IsCompact K) (hKN : K ⊆ N)
    {q : S2} (hq : ∀ y ∈ N, c.fold y = q) {Λ₀ : Set Λ} {p : Λ → T.X.S}
    (hp : ContinuousOn p Λ₀) (hpK : MapsTo p Λ₀ K) (κ₀ : Λ)
    (U : Set ((parDom V (ntEuSc C)) 0)) :
    IsSc0 (parDom (Λ × V) (ntEuSc C)) (ScBanach.const E2) (p1trcDom Λ₀ κ₀ U)
      (p1teMov C p κ₀) :=
  p1te_isSc0_const (p1teMov_continuousOn hN hK hKN hq hp hpK κ₀ U)

/-- **The moving evaluation after `ex` is sc⁰.** -/
theorem p1teMovEx_isSc0 {N K : Set T.X.S} (hN : IsOpen N) (hK : IsCompact K) (hKN : K ⊆ N)
    {q : S2} (hq : ∀ y ∈ N, c.fold y = q) {Λ₀ : Set Λ} {p : Λ → T.X.S}
    (hp : ContinuousOn p Λ₀) (hpK : MapsTo p Λ₀ K) (κ₀ : Λ)
    (U : Set ((parDom V (ntEuSc C)) 0)) :
    IsSc0 (parDom (Λ × V) (ntEuSc C)) (ScBanach.const E3) (p1trcDom Λ₀ κ₀ U)
      (p1teMovEx C q p κ₀) :=
  p1te_isSc0_const ((contDiff_p1teLocE q).continuous.comp_continuousOn
    (p1teMov_continuousOn hN hK hKN hq hp hpK κ₀ U))

variable (C) in
/-- **The named input: the evaluation at the moving point is sc-smooth** on the chart domain
(HWZ, Theorem 1.12, at a marked point which moves with the cross-ratio). -/
def P1TripEvMovSc (Λ₀ : Set Λ) (κ₀ : Λ) (U : Set ((parDom V (ntEuSc C)) 0))
    (p : Λ → T.X.S) : Prop :=
  IsScSmooth (E := parDom (Λ × V) (ntEuSc C)) (F := ScBanach.const E2) (p1trcDom Λ₀ κ₀ U)
    (p1teMov C p κ₀)

/-- **The named input holds for a point which does not move.** -/
theorem p1te_movSc_const {U : Set ((parDom V (ntEuSc C)) 0)} (hU : IsOpen U) {Λ₀ : Set Λ}
    (hΛ : IsOpen Λ₀) (κ₀ : Λ) (y : T.X.S) : P1TripEvMovSc C Λ₀ κ₀ U (fun _ => y) :=
  p1teFix_isScSmooth C (p1trcDom_isScDomain hU hΛ) y

/-- **Under the named input, the moving evaluation after `ex` is sc-smooth.** -/
theorem P1TripEvMovSc.ex {U : Set ((parDom V (ntEuSc C)) 0)} (hU : IsOpen U)
    {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) {κ₀ : Λ} {p : Λ → T.X.S}
    (h : P1TripEvMovSc C Λ₀ κ₀ U p) (q : S2) :
    IsScSmooth (E := parDom (Λ × V) (ntEuSc C)) (F := ScBanach.const E3) (p1trcDom Λ₀ κ₀ U)
      (p1teMovEx C q p κ₀) := by
  have hg : IsScSmooth (E := ScBanach.const E2) (F := ScBanach.const E3) univ (p1teLocE q) :=
    isScSmooth_of_contDiffOn_const_finiteDim (isScDomain_univ _)
      (contDiff_p1teLocE q).contDiffOn
  exact hg.comp (p1trcDom_isScDomain hU hΛ) (isScDomain_univ _) h (mapsTo_univ _ _)

end Chart

/-! ## 4. At `D₁₂₃` -/

section D123

/-- **The ghost sphere of `sphTree2`.** -/
def p1teGhost : Set sphTree2.X.S := range (Sum.inr : S2 → S2 ⊕ S2)

lemma p1teGhost_isOpen : IsOpen p1teGhost := isOpen_range_inr

lemma p1teGhost_isCompact : IsCompact p1teGhost := isCompact_range continuous_inr

/-- `c.fold = e₂` on the ghost. -/
lemma p1teGhost_fold : ∀ y ∈ p1teGhost, ntCentre2.fold y = pt 2 := by
  rintro _ ⟨z, rfl⟩
  rw [ntCentre2_fold]
  rfl

/-- **The moving marked point** `χ⁻¹(lκ)` of the ghost. -/
def p1teGhostPt (l κ : ℂ) : sphTree2.X.S := (Sum.inr (nodeU_chart.symm (l * κ)) : S2 ⊕ S2)

lemma p1te_marked_four (l κ : ℂ) :
    (p1TripMarked l κ 4 : sphTree2.X.S) = p1teGhostPt l κ := rfl

lemma p1teGhostPt_mem (l κ : ℂ) : p1teGhostPt l κ ∈ p1teGhost := ⟨_, rfl⟩

theorem continuous_p1teGhostPt (l : ℂ) : Continuous (p1teGhostPt l) := by
  have h : Continuous nodeU_chart.symm :=
    continuousOn_univ.1 (nodeU_chart.continuousOn_symm.mono fun z _ => mem_univ z)
  exact continuous_inr.comp (h.comp (continuous_const.mul continuous_id))

/-- **The marked points `0, …, 3` do not depend on `κ`.** -/
lemma p1te_marked_fix (l κ : ℂ) (i : Fin 4) :
    p1TripMarked l κ (Fin.castSucc i) = p1TripMarked l 0 (Fin.castSucc i) := by
  fin_cases i <;> simp [p1TripMarked]

variable (C : NTChart sphTree2 ntCentre2)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The evaluation at the marked point `i`** of `p1TripMarked l κ`, `κ = κ₀ + λ`, on the
chart domain: `(λ, a, x) ↦ η_x(z_i(κ))`. -/
def p1teMark (l : ℂ) (i : Fin 5) (κ₀ : ℂ) : (parDom (ℂ × V) (ntEuSc C)) 0 → E2 :=
  p1teMov C (fun κ => (p1TripMarked l κ i : sphTree2.X.S)) κ₀

lemma p1teMark_fix (l : ℂ) (i : Fin 4) (κ₀ : ℂ) :
    p1teMark (V := V) C l (Fin.castSucc i) κ₀ =
      p1teFix C (p1TripMarked l 0 (Fin.castSucc i) : sphTree2.X.S) := by
  funext z
  change p1teEv C (p1TripMarked l (κ₀ + z.1.1) (Fin.castSucc i)) z.2 = _
  rw [p1te_marked_fix]
  rfl

lemma p1teMark_four (l κ₀ : ℂ) : p1teMark (V := V) C l 4 κ₀ = p1teMov C (p1teGhostPt l) κ₀ :=
  rfl

/-- **The evaluations at `D₁₂₃`.**  On the domain `{κ₀ + λ ∈ Λ₀} × U` of a chart at
`ntCentre2` (`U` open, `Λ₀ ⊆ ℂ` open):

1. at the marked points `0, …, 3` of `p1TripMarked l κ`, which do not move, the evaluation
   `(λ, a, x) ↦ η_x(z_i)` and the evaluation `(λ, a, x) ↦ ex(c(z_i), η_x(z_i))` of the maps
   are sc-smooth;
2. at the marked point `4`, `χ⁻¹(lκ)`, which moves with `κ` on the ghost, the evaluation and
   the evaluation of the maps `ex(e₂, η_x(χ⁻¹(lκ)))` are sc⁰. -/
theorem p1te_D123 (l : ℂ) {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) (κ₀ : ℂ)
    {U : Set ((parDom V (ntEuSc C)) 0)} (hU : IsOpen U) :
    (∀ i : Fin 4,
      IsScSmooth (E := parDom (ℂ × V) (ntEuSc C)) (F := ScBanach.const E2) (p1trcDom Λ₀ κ₀ U)
        (p1teMark C l (Fin.castSucc i) κ₀) ∧
      IsScSmooth (E := parDom (ℂ × V) (ntEuSc C)) (F := ScBanach.const E3) (p1trcDom Λ₀ κ₀ U)
        (p1teFixEx C (p1TripMarked l 0 (Fin.castSucc i) : sphTree2.X.S))) ∧
    IsSc0 (parDom (ℂ × V) (ntEuSc C)) (ScBanach.const E2) (p1trcDom Λ₀ κ₀ U)
      (p1teMark C l 4 κ₀) ∧
    IsSc0 (parDom (ℂ × V) (ntEuSc C)) (ScBanach.const E3) (p1trcDom Λ₀ κ₀ U)
      (p1teMovEx C (pt 2) (p1teGhostPt l) κ₀) := by
  have hD := p1trcDom_isScDomain (κ₀ := κ₀) hU hΛ
  refine ⟨fun i => ⟨?_, p1teFixEx_isScSmooth C hD _⟩, ?_, ?_⟩
  · rw [p1teMark_fix]
    exact p1teFix_isScSmooth C hD _
  · exact p1teMov_isSc0 p1teGhost_isOpen p1teGhost_isCompact subset_rfl p1teGhost_fold
      (continuous_p1teGhostPt l).continuousOn (fun κ _ => p1teGhostPt_mem l κ) κ₀ U
  · exact p1teMovEx_isSc0 p1teGhost_isOpen p1teGhost_isCompact subset_rfl p1teGhost_fold
      (continuous_p1teGhostPt l).continuousOn (fun κ _ => p1teGhostPt_mem l κ) κ₀ U

/-- After `ex`, the moving evaluation is the evaluation of the map `ex(c, η_x)` at the moving
point: `c = e₂` on the ghost. -/
lemma p1teMovEx_ghost (l κ₀ : ℂ) (z : (parDom (ℂ × V) (ntEuSc C)) 0) :
    p1teMovEx C (pt 2) (p1teGhostPt l) κ₀ z =
      ((p1NLoc.ex ⟨ntCentre2.fold (p1teGhostPt l (κ₀ + z.1.1)),
        p1teSec C z.2 (p1teGhostPt l (κ₀ + z.1.1))⟩ : S2) : E3) := by
  rw [p1teGhost_fold _ (p1teGhostPt_mem l _)]
  exact p1teLocE_eq _ _

end D123

/-! ## 5. The witness at `l = 1`, `κ₀ = −1` -/

/-- `Λ₀ = {|κ + 1| < 1/2}` lies in `Λ_1` (`GWMemoir.P1TripLam`): the marking
`p1TripMarked 1 κ` is admissible there. -/
theorem p1te_lam_one {κ : ℂ} (hκ : κ ∈ p1trcLam) : P1TripLam 1 κ := by
  obtain ⟨h0, h1⟩ := p1trcLam_ne κ hκ
  have h : ‖κ + 1‖ < 1 / 2 := by
    have := mem_ball.1 hκ
    rwa [dist_eq_norm, sub_neg_eq_add] at this
  have he : Real.exp (-2 * Real.pi) < 1 / 2 := by
    have h2 : 2 < Real.exp (2 * Real.pi) := by
      have := Real.add_one_le_exp (2 * Real.pi)
      linarith [Real.pi_gt_three]
    rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hk : 1 / 2 < ‖κ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-κ)
    rw [norm_neg, norm_one, sub_neg_eq_add, add_comm] at this
    linarith
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [norm_one]; linarith
  · rw [one_mul]; linarith

/-- **The witness at `l = 1`, `κ₀ = −1`**: a chart at `D₁₂₃` (`sphTree2`, `ntCentre2`,
`σ = (e₀, e₁)`) whose section satisfies the Cauchy–Riemann conclusions of
`GWMemoir.p1trc_main_D123` (index `6`) on `Λ₀ = {|κ + 1| < 1/2}`, on whose domain the
evaluations at the marked points `0, …, 3` of `p1TripMarked 1 κ` are sc-smooth and the
evaluation at the moving point `χ⁻¹(κ)` is sc⁰, and for which the named input holds at every
point which does not move. -/
theorem p1te_witness :
    ∃ C : NTChart sphTree2 ntCentre2,
      (∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        P1TripCRMain (p1trcLam : Set ℂ) (-1)
          (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
            {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2})
          (ntFill C ntNodeDiscs_centre2 e)
          (p1trcDom_zero_mem_lvl p1trcLam_mem (ntFin_zero_mem C _)) (ntKerSp C) 6 6) ∧
      (∀ i : Fin 4,
        IsScSmooth (E := parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) (F := ScBanach.const E2)
          (p1trcDom (p1trcLam : Set ℂ) (-1) (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
            {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2}))
          (p1teMark C 1 (Fin.castSucc i) (-1))) ∧
      IsSc0 (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) (ScBanach.const E2)
        (p1trcDom (p1trcLam : Set ℂ) (-1) (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
          {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2}))
        (p1teMark C 1 4 (-1)) ∧
      ∀ y : sphTree2.X.S, P1TripEvMovSc C (p1trcLam : Set ℂ) (-1)
        (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
          {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2}) (fun _ => y) := by
  obtain ⟨C, -, -, -, -, -, -, H⟩ := p1trc_main_D123
  have hU := ntFin_isOpen C ntNodeDiscs_centre2
  obtain ⟨h1, h2, -⟩ := p1te_D123 C 1 p1trcLam.isOpen (-1) hU
  exact ⟨C, fun he => (H he).2, fun i => (h1 i).1, h2,
    fun y => p1te_movSc_const hU p1trcLam.isOpen (-1) y⟩

end GWMemoir
