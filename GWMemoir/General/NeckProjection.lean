import GWMemoir.General.Splicing
import GWMemoir.GwIsoKSwap
import GWMemoir.GwIsoIsoLoc

/-!
# The formula of the projection `π_a` on the neck blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, (2.10), (2.11).

Let `Fx`, `Fy : ℝ × ℝ → ℝ` be the values of a section, read in the chart of `Q`, in *positive*
polar coordinates at the two points `x`, `y` of a nodal pair, `1`-periodic in `t`, with the common
asymptotic constant `c`; the neck blocks are `(c, χ (Fx - c))`, `(c, χ (Fy - c))` with the cut-off
`χ`.  With `s_x + s_y = R`, `t_x + t_y = ϑ` on the neck, formulas (2.10), (2.11) take the same form
at both points:

  `η'(s, t) = (1 - β_a/γ_a) av + (β_a²/γ_a) Fx(s, t) + (β_a (1 - β_a)/γ_a) Fy(R - s, ϑ - t)`

and the same with `x`, `y` exchanged; `av` is the mean of the averages over the circles `s = R/2`.
So the result does not depend on the order of the pair.

## Main results

* `neckFormula`: the right-hand side; `neckFormula_near`, `neckFormula_far`, `neckFormula_periodic`.
* `piLvl_eq_neckFormula`: the values of `π_a` on `E`, for elements given by functions.
* `HolAtlas.splicingProj_neck`: the neck blocks of `π_a v`, with `a_n ≠ 0`: if the blocks of `v` at
  `x`, `y` are `(c, χ (Fx - c))`, `(c, χ (Fy - c))`, then those of `π_a v` are `(c', χ (Fx' - c'))`,
  `(c', χ (Fy' - c'))` with the formula above for `Fx'`, `Fy'`.
* `HolAtlas.splicingProj_neck_zero`: at a node with `a_n = 0` nothing changes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 F4 glLength glTwist reflH shH mulHL Van)

/-! ## 1. The formula -/

section Formula

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The formula (2.10)**:
`(1 - β_a/γ_a) av + (β_a/γ_a) (β_a Fx(s, t) + (1 - β_a) Fy(R - s, ϑ - t))`, where
`β_a = β(s - R/2)`, `γ_a = β_a² + (1 - β_a)²`. -/
def neckFormula (β : ℝ → ℝ) (R ϑ : ℝ) (av : V) (Fx Fy : ℝ × ℝ → V) (p : ℝ × ℝ) : V :=
  (1 - F3 (βa β R p.1)) • av +
    F3 (βa β R p.1) • (βa β R p.1 • Fx p + (1 - βa β R p.1) • Fy (R - p.1, ϑ - p.2))

/-- The formula in the form of the memoir, (2.10). -/
lemma neckFormula_eq_memoir (β : ℝ → ℝ) (R ϑ : ℝ) (av : V) (Fx Fy : ℝ × ℝ → V) (s t : ℝ) :
    neckFormula β R ϑ av Fx Fy (s, t) =
      (1 - βa β R s / Neck.γa β R s) • av + (βa β R s ^ 2 / Neck.γa β R s) • Fx (s, t) +
        (βa β R s * (1 - βa β R s) / Neck.γa β R s) • Fy (R - s, ϑ - t) := by
  simp only [neckFormula, F3, Neck.γa, smul_add, smul_smul]
  rw [add_assoc]
  congr 3
  · ring
  · ring

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {R ϑ : ℝ} {av : V} {Fx Fy : ℝ × ℝ → V}

include hβ in
/-- `η' = Fx` for `s ≤ R/2 - 1`. -/
lemma neckFormula_near {p : ℝ × ℝ} (hp : p.1 ≤ R / 2 - 1) :
    neckFormula β R ϑ av Fx Fy p = Fx p := by
  have h1 : F3 1 = 1 := by norm_num [F3]
  rw [neckFormula, Neck.βa_one hβ hp, h1]
  simp

include hβ in
/-- `η'` is the constant `av` for `s ≥ R/2 + 1`. -/
lemma neckFormula_far {p : ℝ × ℝ} (hp : R / 2 + 1 ≤ p.1) :
    neckFormula β R ϑ av Fx Fy p = av := by
  rw [neckFormula, Neck.βa_zero hβ hp, Neck.F3_zero]
  simp

lemma neckFormula_periodic (hx : ∀ s t, Fx (s, t + 1) = Fx (s, t))
    (hy : ∀ s t, Fy (s, t + 1) = Fy (s, t)) (s t : ℝ) :
    neckFormula β R ϑ av Fx Fy (s, t + 1) = neckFormula β R ϑ av Fx Fy (s, t) := by
  have h : Fy (R - s, ϑ - (t + 1)) = Fy (R - s, ϑ - t) := by
    rw [← hy (R - s) (ϑ - (t + 1))]; congr 2; ring
  simp only [neckFormula, hx, h]

lemma neckFormula_map {V' : Type*} [AddCommGroup V'] [Module ℝ V'] (T : V →ₗ[ℝ] V') (p : ℝ × ℝ) :
    T (neckFormula β R ϑ av Fx Fy p) =
      neckFormula β R ϑ (T av) (fun q => T (Fx q)) (fun q => T (Fy q)) p := by
  simp only [neckFormula, map_add, map_smul]

end Formula

/-! ## 2. The projection on `E` in terms of functions -/

section Level

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ)

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)

open Neck in
/-- The mean `c + ½ [f]_{R/2} + ½ [g]_{R/2}` of the averages over the middle circle. -/
def blockMean (R c : ℝ) (f g : H0) : ℝ :=
  c + ((1 / 2 : ℝ) * Neck.trH (Neck.hm3 0) (R / 2) f +
    (1 / 2 : ℝ) * Neck.trH (Neck.hm3 0) (R / 2) g)

lemma blockMean_comm (R c : ℝ) (f g : H0) :
    blockMean δ h0 hmono R c f g = blockMean δ h0 hmono R c g f := by
  rw [blockMean, blockMean, add_comm (1 / 2 * _)]

open Neck in
/-- The representative of the component on `ℝ⁺ × S¹` of `π_a (c, f, g(-s, -t))`. -/
def blockGlue (R c : ℝ) (f g : H0) : H0 :=
  mulHL _ (m3 hβ R (3 + 0)) (c • toH (3 + 0) (δ_nonneg δ h0 hmono 0) (isTest_chiZ R) +
      mulHL _ (m1 hβ R (3 + 0)) f + mulHL _ (m2 hβ R (3 + 0)) (shH R ϑ (reflH 0 0 g))) -
    blockMean δ h0 hmono R c f g •
      mulHL _ (m3 hβ R (3 + 0)) (toH (3 + 0) (δ_nonneg δ h0 hmono 0) (isTest_chiZ R))

/-- The element `(c, f, g(-s, -t))` of `E`. -/
def pairOf (c : ℝ) (f g : H0) : (Neck.scPair δ h0 hmono) 0 :=
  (c, Neck.qPo 3 δ h0 hmono 0 f, Neck.qNo 3 δ h0 hmono 0 (reflH 0 0 g))

open Neck in
lemma piLvl_pairOf (c : ℝ) (f g : H0) :
    (piLvl δ h0 hmono hβ hR2 ϑ 0 (pairOf δ h0 hmono c f g)).1 = blockMean δ h0 hmono R c f g ∧
    (piLvl δ h0 hmono hβ hR2 ϑ 0 (pairOf δ h0 hmono c f g)).2.1 =
      Neck.qPo 3 δ h0 hmono 0 (blockGlue δ h0 hmono hβ ϑ R c f g) := by
  set x := pairOf δ h0 hmono c f g with hx
  set v := (Phi δ h0 hmono hβ hR2 ϑ 0 x).1 with hv
  have h1 : c = TZ δ h0 hmono hR2 0 v - (Phi δ h0 hmono hβ hR2 ϑ 0 x).2.1 :=
    (congrArg Prod.fst (psi_phi (δ := δ) (h0 := h0) (hmono := hmono) hβ hR2 ϑ 0 x)).symm
  have h2 : (Phi δ h0 hmono hβ hR2 ϑ 0 x).2.1 =
      (1 / 2 : ℝ) * trH (hm3 0) (R / 2) f + (1 / 2 : ℝ) * trH (hm3 0) (R / 2) g := by
    change (1 / 2 : ℝ) • trH (hm3 0) (R / 2) f +
      (1 / 2 : ℝ) • trH (hm3 0) (-(R / 2)) (reflH 0 0 g) = _
    rw [gwIsoK_trH_reflH, zero_sub, neg_neg]; rfl
  have h3 : TZ δ h0 hmono hR2 0 v = blockMean δ h0 hmono R c f g := by
    rw [blockMean, ← h2]; linarith
  have h4 : piLvl δ h0 hmono hβ hR2 ϑ 0 x = Psi δ h0 hmono hβ hR2 ϑ 0 (v, 0, 0) := rfl
  refine ⟨?_, ?_⟩
  · rw [h4, psi_apply]
    change TZ δ h0 hmono hR2 0 v - 0 = _
    rw [h3, sub_zero]
  · rw [h4, psi_apply]
    change PP δ h0 hmono hβ hR2 0 v -
      (TZ δ h0 hmono hR2 0 v - 0) • Neck.eP δ h0 hmono hβ (R := R) 0 -
        WP δ h0 hmono hβ (R := R) 0 0 = _
    rw [h3, map_zero, sub_zero, sub_zero]
    rfl

open Neck in
/-- **The values of `π_a` on `E`**: `π_a (c, f, g(-s, -t)) = (c', f', g'(-s, -t))`, with
`c' = c'(c, f, g)`, `f' = blockGlue c f g`, `g' = blockGlue c g f`. -/
theorem piLvl_pairOf_eq (c : ℝ) (f g : H0) :
    piLvl δ h0 hmono hβ hR2 ϑ 0 (pairOf δ h0 hmono c f g) =
      pairOf δ h0 hmono (blockMean δ h0 hmono R c f g) (blockGlue δ h0 hmono hβ ϑ R c f g)
        (blockGlue δ h0 hmono hβ ϑ R c g f) := by
  have e1 := piLvl_pairOf δ h0 hmono hβ hR2 ϑ c f g
  have e2 := piLvl_pairOf δ h0 hmono hβ hR2 ϑ c g f
  have hs : gwIsoK_swap δ h0 hmono 0 (pairOf δ h0 hmono c f g) = pairOf δ h0 hmono c g f := by
    have := gwIsoK_swap_mk (δ := δ) (h0 := h0) (hmono := hmono) (m := 0) c f (reflH 0 0 g)
    rw [reflH_reflH] at this
    exact this
  have h3 := gwIsoK_piLvl_swap (δ := δ) (h0 := h0) (hmono := hmono) (hβ := hβ) (hR2 := hR2)
    (ϑ := ϑ) (pairOf δ h0 hmono c f g)
  rw [hs] at h3
  have h4 := congrArg (gwIsoK_swap δ h0 hmono 0) h3
  rw [gwIsoK_swap_swap] at h4
  refine Prod.ext e1.1 (Prod.ext e1.2 ?_)
  rw [← h4]
  change gwIsoK_rPN δ h0 hmono 0 (piLvl δ h0 hmono hβ hR2 ϑ 0 (pairOf δ h0 hmono c g f)).2.1 = _
  rw [e2.2]
  rfl

end Level

/-! ## 3. Functions -/

section Values

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {R : ℝ} (ϑ : ℝ)

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)

/-- `w` is the neck remainder `χ (F - c)`. -/
def IsNeckRem {d : ℝ} {hd : 0 ≤ d} (F : ℝ × ℝ → ℝ) (c : ℝ) (w : H (3 + 0) hd) : Prop :=
  (valCLM _ _ w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => Real.smoothTransition p.1 * (F p - c)

/-- `F` is `1`-periodic in `t` and continuous for `s > 0`. -/
structure IsNeckFun {V : Type*} [TopologicalSpace V] (F : ℝ × ℝ → V) : Prop where
  periodic : ∀ s t, F (s, t + 1) = F (s, t)
  cont : ContinuousOn F (Ioi 0 ×ˢ univ)

lemma IsNeckFun.periodic_int {V : Type*} [TopologicalSpace V] {F : ℝ × ℝ → V} (h : IsNeckFun F)
    (s t : ℝ) (n : ℤ) : F (s, t + n) = F (s, t) := by
  have hp : Function.Periodic (fun t => F (s, t)) 1 := fun t => h.periodic s t
  simpa using (hp.int_mul n) t

/-- The average over the circle `s`. -/
def circleMean (F : ℝ × ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in Ioc (0 : ℝ) 1, F (s, t)

lemma IsNeckFun.integrableOn {V : Type*} [NormedAddCommGroup V] {F : ℝ × ℝ → V} (h : IsNeckFun F)
    {s : ℝ} (hs : 0 < s) : IntegrableOn (fun t => F (s, t)) (Ioc 0 1) := by
  have h1 : Continuous fun t => F (s, t) :=
    h.cont.comp_continuous (Continuous.prodMk_right s) fun t => ⟨hs, mem_univ _⟩
  exact (h1.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self

/-- `[χ (F - c)]_{R/2} = [F]_{R/2} - c`. -/
lemma trH_isNeckRem {d : ℝ} {hd : 0 ≤ d} {F : ℝ × ℝ → ℝ} (hF : IsNeckFun F) {c : ℝ}
    {w : H (3 + 0) hd} (hw : IsNeckRem F c w) (hR : 4 ≤ R) :
    Neck.trH (Neck.hm3 0) (R / 2) w = circleMean F (R / 2) - c := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => Real.smoothTransition p.1 * (F p - c))
      (Ioo (R / 2 - 2) (R / 2 + 2) ×ˢ Ioo 0 1) := by
    refine ((Real.smoothTransition.continuous.comp continuous_fst).continuousOn).mul
      ((hF.cont.mono ?_).sub continuousOn_const)
    rintro p ⟨h1, -⟩
    exact ⟨show (0 : ℝ) < p.1 by linarith [h1.1], mem_univ _⟩
  have h := gwIsoIL_trH_eval (hd := hd) (Neck.hm3 0) (R / 2) w hw hc
  refine h.trans ?_
  have h1 : Real.smoothTransition (R / 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp only [h1, one_mul]
  rw [integral_sub (hF.integrableOn (by linarith)) (integrable_const c)]
  simp [circleMean]

/-- The mean of the averages of `Fx`, `Fy` over the circle `s = R/2`. -/
def neckMean (R : ℝ) (Fx Fy : ℝ × ℝ → ℝ) : ℝ :=
  1 / 2 * circleMean Fx (R / 2) + 1 / 2 * circleMean Fy (R / 2)

lemma neckMean_comm (R : ℝ) (Fx Fy : ℝ × ℝ → ℝ) : neckMean R Fx Fy = neckMean R Fy Fx :=
  add_comm _ _

variable {Fx Fy : ℝ × ℝ → ℝ} (hx : IsNeckFun Fx) (hy : IsNeckFun Fy) {c : ℝ}
  {f g : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)}
  (hf : IsNeckRem Fx c f) (hg : IsNeckRem Fy c g) (hR : 4 ≤ R)

include hx hy hf hg hR in
lemma blockMean_eq : blockMean δ h0 hmono R c f g = neckMean R Fx Fy := by
  rw [blockMean, trH_isNeckRem hx hf hR, trH_isNeckRem hy hg hR, neckMean]; ring

open Neck in
/-- `(g(-·))` shifted by `(R, ϑ)` has the values `g(R - s, ϑ - t)`. -/
lemma ae_shift_refl {d : ℝ} {hd : 0 ≤ d} {g : H (3 + 0) hd} (hg : IsNeckRem Fy c g)
    (hy : IsNeckFun Fy) :
    (valCLM _ _ (shH R ϑ (reflH 0 0 g)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      Real.smoothTransition (R - p.1) * (Fy (R - p.1, ϑ - p.2) - c) := by
  have q1 := (measurePreserving_shT R ϑ).quasiMeasurePreserving
  have q2 := (measurePreserving_rfT 0 0).quasiMeasurePreserving
  filter_upwards [val_shH R ϑ (reflH 0 0 g), q1.ae (val_reflH 0 0 g), q1.ae (q2.ae hg)]
    with p h1 h2 h3
  rw [h1, h2, h3]
  obtain ⟨k, hk⟩ := rot_int ϑ p.2
  obtain ⟨l, hl⟩ := rot_int' 0 (rot ϑ p.2)
  have e1 : (rfT 0 0 (Neck.shT R ϑ p)).1 = R - p.1 := by simp only [rfT, Neck.shT]; ring
  have e2 : (rfT 0 0 (Neck.shT R ϑ p)).2 = (ϑ - p.2) + ((l - k : ℤ) : ℝ) := by
    simp only [rfT, Neck.shT]; rw [hl, hk]; push_cast; ring
  have e3 : rfT 0 0 (Neck.shT R ϑ p) = (R - p.1, (ϑ - p.2) + ((l - k : ℤ) : ℝ)) := Prod.ext e1 e2
  rw [e3, hy.periodic_int]

include hβ hx hy hf hg hR in
open Neck in
/-- **The remainder after the projection**: adding `χ (f' - f)` to `f = χ (Fx - c)` gives
`χ (Fx' - c')`. -/
theorem isNeckRem_neckFormula :
    IsNeckRem (neckFormula β R ϑ (neckMean R Fx Fy) Fx Fy) (neckMean R Fx Fy)
      (f + (mulHL _ (mult_reinsCut 0 (3 + 0)) (blockGlue δ h0 hmono hβ ϑ R c f g - f) -
        (neckMean R Fx Fy - c) • saEP δ h0 hmono le_rfl 0)) := by
  set M := neckMean R Fx Fy with hM
  set z : H0 := toH (3 + 0) (δ_nonneg δ h0 hmono 0) (isTest_chiZ R) with hz
  set G := shH R ϑ (reflH 0 0 g) with hG
  set w1 : H0 := mulHL _ (m1 hβ R (3 + 0)) f with hw1
  set w2 : H0 := mulHL _ (m2 hβ R (3 + 0)) G with hw2
  set v : H0 := c • z + w1 + w2 with hv
  set w3 : H0 := mulHL _ (m3 hβ R (3 + 0)) v with hw3
  set w4 : H0 := mulHL _ (m3 hβ R (3 + 0)) z with hw4
  have hbg : blockGlue δ h0 hmono hβ ϑ R c f g = w3 - M • w4 := by
    rw [blockGlue, blockMean_eq hx hy hf hg hR]
  rw [hbg]
  set d : H0 := w3 - M • w4 - f with hd
  set w5 : H0 := mulHL _ (mult_reinsCut 0 (3 + 0)) d with hw5
  set ep : H0 := saEP δ h0 hmono le_rfl 0 with hep
  unfold IsNeckRem
  have a1 : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (f + (w5 - (M - c) • ep)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => valCLM _ _ f p + (valCLM _ _ w5 p - (M - c) * valCLM _ _ ep p) := by
    rw [map_add, map_sub, map_smul]
    filter_upwards [Lp.coeFn_add (valCLM _ _ f) (valCLM _ _ w5 - (M - c) • valCLM _ _ ep),
      Lp.coeFn_sub (valCLM _ _ w5) ((M - c) • valCLM _ _ ep),
      Lp.coeFn_smul (M - c) (valCLM _ _ ep)] with p h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3]; rfl
  have a2 : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) d : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => valCLM _ _ w3 p - M * valCLM _ _ w4 p - valCLM _ _ f p := by
    rw [hd, map_sub, map_sub, map_smul]
    filter_upwards [Lp.coeFn_sub (valCLM _ _ w3 - M • valCLM _ _ w4) (valCLM _ _ f),
      Lp.coeFn_sub (valCLM _ _ w3) (M • valCLM _ _ w4),
      Lp.coeFn_smul M (valCLM _ _ w4)] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3]; rfl
  have a3 : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) v : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => c * valCLM _ _ z p + valCLM _ _ w1 p + valCLM _ _ w2 p := by
    rw [hv, map_add, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (c • valCLM _ _ z + valCLM _ _ w1) (valCLM _ _ w2),
      Lp.coeFn_add (c • valCLM _ _ z) (valCLM _ _ w1),
      Lp.coeFn_smul c (valCLM _ _ z)] with p h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3]; rfl
  filter_upwards [a1, a2, a3, val_mulHL _ (mult_reinsCut 0 (3 + 0)) d,
    val_mulHL _ (m3 hβ R (3 + 0)) v, val_mulHL _ (m3 hβ R (3 + 0)) z,
    val_mulHL _ (m1 hβ R (3 + 0)) f, val_mulHL _ (m2 hβ R (3 + 0)) G,
    val_toH (m := 3 + 0) (hδ := δ_nonneg δ h0 hmono 0) (isTest_chiZ R),
    val_toH (m := 3 + 0) (hδ := δ_nonneg δ h0 hmono 0) (isTest_saEPsi (σ := 0) le_rfl),
    hf, ae_shift_refl (R := R) ϑ hg hy] with p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have h9' : valCLM _ _ z p = chiZ R p.1 := h9
  have h10' : valCLM _ _ ep p = saEPsi 0 p.1 := h10
  rw [h1, h4, h2, h5, h6, h3, h7, h8, h9', h10', h11, h12]
  have hE : saEPsi 0 p.1 = 0 := by simp [saEPsi, reinsCut]
  have hC : reinsCut 0 p.1 = Real.smoothTransition p.1 := by simp [reinsCut]
  rw [hE, hC, neckFormula]
  simp only [smul_eq_mul]
  rcases le_or_gt p.1 0 with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos hs]; ring
  rcases le_or_gt (R / 2 + 1) p.1 with hs2 | hs2
  · have h1s : Real.smoothTransition p.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [βa_zero hβ hs2, F3_zero, h1s]; ring
  have hZ : chiZ R p.1 = 1 := chiZ_one ⟨hs.le, by linarith⟩
  have h2s : Real.smoothTransition (R - p.1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [hZ, h2s]
  rcases le_or_gt 1 p.1 with hs1 | hs1
  · rw [Real.smoothTransition.one_of_one_le hs1]; ring
  · have hb : βa β R p.1 = 1 := βa_one hβ (by linarith)
    have h3' : F3 1 = 1 := by norm_num [F3]
    rw [hb, h3']; ring

end Values

/-! ## 4. The neck blocks of `π_a v` -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {o : NodeOrder X} {β : ℝ → ℝ} {hβ : IsCutoff β} {hδ : 0 < δ 0}

/-- The difference `π_{a_n}(P_{n,k} v) - P_{n,k} v`. -/
def nodeDiff (A : HolAtlas (E := E) X u) (hβ : IsCutoff β) (x y : nodalPts X)
    (k : Fin (finrank ℝ E)) (a : ℂ) (v : (A.blocks δ h0 hmono) 0) : (Neck.scPair δ h0 hmono) 0 :=
  Neck.spl249_proj δ h0 hmono hβ a (A.nodePair δ h0 hmono x y k 0 v) -
    A.nodePair δ h0 hmono x y k 0 v

/-- The neck blocks at the first point of a node. -/
lemma splicingProj_fst_block (a : X.nodes → ℂ) (v : (A.blocks δ h0 hmono) 0) (n : X.nodes)
    (k : Fin (finrank ℝ E)) :
    (A.splicingProj δ h0 hmono o hβ hδ a v).2 (o.fst n, k) = v.2 (o.fst n, k) +
      saLamX δ h0 hmono le_rfl 0 (nodeDiff A hβ (o.fst n) (o.snd n) k (a n) v) := by
  have e := (A.splicingProj_apply δ h0 hmono o hβ hδ a v)
  rw [e]
  let T : (A.blocks δ h0 hmono) 0 →L[ℝ] (Neck.scCylC δ h0 hmono) 0 :=
    (ContinuousLinearMap.proj (o.fst n, k)).comp (ContinuousLinearMap.snd ℝ _ _)
  refine (map_add T _ _).trans (congrArg (T v + ·) ?_)
  rw [map_sum, Finset.sum_eq_single (n, k)]
  · exact A.nodeInsL_x δ h0 hmono 0 (o.fst n) (o.snd n) k _
  · rintro ⟨n', k'⟩ - hne
    refine A.nodeInsL_other δ h0 hmono 0 (j := (o.fst n, k)) ?_ ?_ _
    · intro h
      by_cases hn : n = n'
      · subst hn; exact hne (Prod.ext rfl (congrArg Prod.snd h).symm)
      · exact o.fst_ne_fst hn (congrArg Prod.fst h)
    · intro h
      by_cases hn : n = n'
      · subst hn; exact o.fst_ne_snd n (congrArg Prod.fst h)
      · exact o.fst_ne_snd' hn (congrArg Prod.fst h)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The neck blocks at the second point of a node. -/
lemma splicingProj_snd_block (a : X.nodes → ℂ) (v : (A.blocks δ h0 hmono) 0) (n : X.nodes)
    (k : Fin (finrank ℝ E)) :
    (A.splicingProj δ h0 hmono o hβ hδ a v).2 (o.snd n, k) = v.2 (o.snd n, k) +
      saLamY δ h0 hmono le_rfl 0 (nodeDiff A hβ (o.fst n) (o.snd n) k (a n) v) := by
  have e := (A.splicingProj_apply δ h0 hmono o hβ hδ a v)
  rw [e]
  let T : (A.blocks δ h0 hmono) 0 →L[ℝ] (Neck.scCylC δ h0 hmono) 0 :=
    (ContinuousLinearMap.proj (o.snd n, k)).comp (ContinuousLinearMap.snd ℝ _ _)
  refine (map_add T _ _).trans (congrArg (T v + ·) ?_)
  rw [map_sum, Finset.sum_eq_single (n, k)]
  · exact A.nodeInsL_y δ h0 hmono 0 (o.fst_ne_snd n) k _
  · rintro ⟨n', k'⟩ - hne
    refine A.nodeInsL_other δ h0 hmono 0 (j := (o.snd n, k)) ?_ ?_ _
    · intro h
      by_cases hn : n = n'
      · subst hn; exact o.fst_ne_snd n (congrArg Prod.fst h).symm
      · exact o.fst_ne_snd' (Ne.symm hn) (congrArg Prod.fst h).symm
    · intro h
      by_cases hn : n = n'
      · subst hn; exact hne (Prod.ext rfl (congrArg Prod.snd h).symm)
      · exact o.snd_ne_snd hn (congrArg Prod.fst h)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **At a node with `a_n = 0` the neck blocks are not changed.** -/
theorem splicingProj_neck_zero {a : X.nodes → ℂ} {n : X.nodes} (hn : a n = 0)
    (v : (A.blocks δ h0 hmono) 0) (k : Fin (finrank ℝ E)) :
    neckBlock (A.splicingProj δ h0 hmono o hβ hδ a v) (o.fst n) k = neckBlock v (o.fst n) k ∧
    neckBlock (A.splicingProj δ h0 hmono o hβ hδ a v) (o.snd n) k = neckBlock v (o.snd n) k := by
  have h : nodeDiff A hβ (o.fst n) (o.snd n) k (a n) v = 0 := by
    rw [nodeDiff, hn]; simp [Neck.spl249_proj]
  constructor
  · refine (splicingProj_fst_block a v n k).trans ?_
    rw [h, map_zero, add_zero]; rfl
  · refine (splicingProj_snd_block a v n k).trans ?_
    rw [h, map_zero, add_zero]; rfl

/-- `w` is the neck block `(c, χ (F - c))`. -/
def IsNeckBlock {d : ℝ} {hd : 0 ≤ d} (F : ℝ × ℝ → ℝ) (c : ℝ) (w : ℝ × H 3 hd) : Prop :=
  w.1 = c ∧ (H.val w.2 : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => Real.smoothTransition p.1 * (F p - c)

open Neck in
/-- **The neck blocks of `π_a v`**, (2.10), (2.11): if the blocks of `v` at the nodal pair are
`(c, χ (Fx - c))` and `(c, χ (Fy - c))`, those of `π_a v` are given by `neckFormula`, at both points
in the same form. -/
theorem splicingProj_neck {a : X.nodes → ℂ} {n : X.nodes} (hn : a n ≠ 0) (ha : ‖a n‖ < 1 / 2)
    {v : (A.blocks δ h0 hmono) 0} {k : Fin (finrank ℝ E)} {Fx Fy : ℝ × ℝ → ℝ} (hx : IsNeckFun Fx)
    (hy : IsNeckFun Fy) {c : ℝ} (hvx : IsNeckBlock Fx c (neckBlock v (o.fst n) k))
    (hvy : IsNeckBlock Fy c (neckBlock v (o.snd n) k)) :
    IsNeckBlock (neckFormula β (glLength (a n)) (glTwist (a n)) (neckMean (glLength (a n)) Fx Fy)
        Fx Fy) (neckMean (glLength (a n)) Fx Fy)
      (neckBlock (A.splicingProj δ h0 hmono o hβ hδ a v) (o.fst n) k) ∧
    IsNeckBlock (neckFormula β (glLength (a n)) (glTwist (a n)) (neckMean (glLength (a n)) Fx Fy)
        Fy Fx) (neckMean (glLength (a n)) Fx Fy)
      (neckBlock (A.splicingProj δ h0 hmono o hβ hδ a v) (o.snd n) k) := by
  set R := glLength (a n) with hR
  set ϑ := glTwist (a n)
  have hR4 : 4 ≤ R := (four_lt_glLength hn ha).le
  have hR2 : 2 ≤ R := by linarith
  let f : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) := (neckBlock v (o.fst n) k).2
  let g : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) := (neckBlock v (o.snd n) k).2
  have hf : IsNeckRem Fx c f := hvx.2
  have hg : IsNeckRem Fy c g := hvy.2
  set M := neckMean R Fx Fy with hM
  have hP : A.nodePair δ h0 hmono (o.fst n) (o.snd n) k 0 v = pairOf δ h0 hmono c f g :=
    Prod.ext hvx.1 rfl
  have hD : nodeDiff A hβ (o.fst n) (o.snd n) k (a n) v =
      pairOf δ h0 hmono M (blockGlue δ h0 hmono hβ ϑ R c f g) (blockGlue δ h0 hmono hβ ϑ R c g f) -
        pairOf δ h0 hmono c f g := by
    have e : Neck.spl249_proj δ h0 hmono hβ (a n) = piLvl δ h0 hmono hβ hR2 ϑ 0 :=
      dif_pos (And.intro hn ha)
    rw [nodeDiff, hP, e, piLvl_pairOf_eq, blockMean_eq hx hy hf hg hR4]
  have h1 := isNeckRem_neckFormula (δ := δ) (h0 := h0) (hmono := hmono) hβ ϑ hx hy hf hg hR4
  have h2 := isNeckRem_neckFormula (δ := δ) (h0 := h0) (hmono := hmono) hβ ϑ hy hx hg hf hR4
  rw [neckMean_comm R Fy Fx] at h2
  constructor
  · have e : neckBlock (A.splicingProj δ h0 hmono o hβ hδ a v) (o.fst n) k =
        (M, f + (mulHL _ (mult_reinsCut 0 (3 + 0)) (blockGlue δ h0 hmono hβ ϑ R c f g - f) -
          (M - c) • saEP δ h0 hmono le_rfl 0)) := by
      refine (splicingProj_fst_block a v n k).trans ?_
      rw [hD]
      refine Prod.ext ?_ rfl
      change (neckBlock v (o.fst n) k).1 + (M - c) = M
      rw [hvx.1]; ring
    rw [e]; exact ⟨rfl, h1⟩
  · have e : neckBlock (A.splicingProj δ h0 hmono o hβ hδ a v) (o.snd n) k =
        (M, g + (mulHL _ (mult_reinsCut 0 (3 + 0)) (blockGlue δ h0 hmono hβ ϑ R c g f - g) -
          (M - c) • saEP δ h0 hmono le_rfl 0)) := by
      refine (splicingProj_snd_block a v n k).trans ?_
      rw [hD]
      refine Prod.ext ?_ ?_
      · change (neckBlock v (o.snd n) k).1 + (M - c) = M
        rw [hvy.1]; ring
      · change g + (mulHL _ (mult_reinsCut 0 (3 + 0)) (reflH 0 0
            (reflH 0 0 (blockGlue δ h0 hmono hβ ϑ R c g f) - reflH 0 0 g)) - _) = _
        rw [map_sub, reflH_reflH, reflH_reflH]
        rfl
    rw [e]; exact ⟨rfl, h2⟩

end HolAtlas

end GWMemoir.General
