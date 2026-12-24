import GWMemoir.General.FilledCRSectionLinearization
import GWMemoir.General.GluedLinearNeckBound
import GWMemoir.General.GluedLocalClasses

/-!
# The operator `∂_s + J ∂_t` on the cylinders of the anti-glued parts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.15 (p. 109) and
the proof of Proposition 4.12 (pp. 104-107): the anti-glued parts `⊖_a η` are functions on the
infinite cylinder with asymptotic constants `c` for `s → ∞` and `-c` for `s → -∞`, and
`∂_s + J(u(x)) ∂_t` is a bijection of these functions onto the anti-glued forms.

## Main results

* `CylClass.sub_left`: the class `H^{k,δ}(ℝ × S¹)` is invariant under `p ↦ c - p`.
* `OppClass k δ c w`: `w` has the asymptotic constants `c`, `-c`, in the class `(k, δ)`;
  `OppClass.reflect`: the function `-w(c - p)` is of the same kind, with the same constant.
* **`exists_opposite_solution`**: the solutions of `(∂_s + J ∂_t) w = g` for the two functions
  `g_x`, `g_y` of a pair, `g_y(R - s, ϑ - t) = g_x(s, t)`, with
  `w_y(R - s, ϑ - t) = -w_x(s, t)`.
* **`HolAtlas.cylClass_hatAntiGlue`**: `⊖̂_a ξ` is of class `H^{k,δ}(ℝ × S¹)`, for a form of class
  `(k, δ)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (stdCutoff isCutoff_stdCutoff IsCutoff βa F3 glLength glTwist)

section Cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {δ : ℝ}

/-- **Invariance under the reflections** `p ↦ c - p`. -/
lemma CylClass.sub_left {F : ℝ × ℝ → E} (h : CylClass k δ F) (c : ℝ × ℝ) :
    CylClass k δ fun p => F (c - p) := by
  have h1 := h.uni.smul_affine h.nonneg (Or.inr rfl) (fun _ => c)
    (UniSmooth.const (c := fun _ : Unit => (1 : ℝ)) (C := 1) fun _ => by simp)
    (fun _ _ => zero_le_one) (K := Real.exp (δ * |c.1|)) fun i x => by
      rw [one_mul, wt, wt, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e : (c + (-1 : ℝ) • x).1 = c.1 - x.1 := by simp [sub_eq_add_neg]
      have h2 : |x.1| ≤ |c.1| + |c.1 - x.1| := by
        have := abs_sub c.1 (c.1 - x.1)
        rwa [sub_sub_cancel] at this
      rw [e, ← mul_add]
      exact mul_le_mul_of_nonneg_left h2 h.nonneg
  simpa [sub_eq_add_neg] using h1.member ()

/-- `w` is of class `H^{k,δ}` up to the asymptotic constants `c` at `∞` and `-c` at `-∞`. -/
def OppClass (k : ℕ) (δ : ℝ) (c : E) (w : ℝ × ℝ → E) : Prop :=
  CylClass k δ fun p => w p - (1 - 2 * stdCutoff p.1) • c

lemma AsymClass.oppClass {c : E} {h : ℝ × ℝ → E} (hh : AsymClass k δ c h) :
    OppClass k δ c fun p => h p + c := by
  have e : (fun p => h p + (2 * stdCutoff p.1) • c) =
      fun p => h p + c - (1 - 2 * stdCutoff p.1) • c := funext fun p => by module
  rw [AsymClass, e] at hh
  exact hh

namespace OppClass

variable {c d : E} {w v : ℝ × ℝ → E}

private lemma smooth_chi (c : E) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - 2 * stdCutoff p.1) • c :=
  (contDiff_const.sub contDiff_cut).smul contDiff_const

lemma per (h : OppClass k δ c w) (s t : ℝ) : w (s, t + 1) = w (s, t) := by
  simpa using CylClass.per h s t

lemma continuous (h : OppClass k δ c w) : Continuous w := by
  have := h.cont.add (smooth_chi c).continuous
  refine this.congr fun p => ?_
  simp

/-- `w` is of the local class. -/
lemma loc (h : OppClass k δ c w) (z : ℝ × ℝ) : SobInvAt saGL k w z :=
  ((CylClass.loc h z).add (p1wi_smooth (Eventually.of_forall fun _ =>
    (smooth_chi c).contDiffAt))).congr (Eventually.of_forall fun p => by simp)

/-- `w` has the limit `c` at the end `s → ∞`. -/
lemma endClass (h : OppClass k δ c w) : EndClass k δ w c :=
  (CylClass.end_ h).congr (s₁ := 1) fun p hp => by
    rw [isCutoff_stdCutoff.zero_of_ge hp]; simp

lemma contDiff_one (hk : 3 ≤ k) (h : OppClass k δ c w) : ContDiff ℝ 1 w := by
  have := (CylClass.contDiff_one hk h).add ((smooth_chi c).of_le (by simp))
  simpa using this

lemma add (h : OppClass k δ c w) (h' : OppClass k δ d v) :
    OppClass k δ (c + d) fun p => w p + v p := by
  have := CylClass.add h h'
  have e : (fun p => w p - (1 - 2 * stdCutoff p.1) • c + (v p - (1 - 2 * stdCutoff p.1) • d)) =
      fun p => w p + v p - (1 - 2 * stdCutoff p.1) • (c + d) := funext fun p => by module
  rwa [e] at this

lemma const_smul (r : ℝ) (h : OppClass k δ c w) : OppClass k δ (r • c) fun p => r • w p := by
  have := CylClass.const_smul r h
  have e : (fun p => r • (w p - (1 - 2 * stdCutoff p.1) • c)) =
      fun p => r • w p - (1 - 2 * stdCutoff p.1) • r • c := funext fun p => by module
  rwa [e] at this

/-- **The reflected function**. -/
theorem reflect (h : OppClass k δ c w) (r : ℝ × ℝ) : OppClass k δ c fun p => -w (r - p) := by
  have h1 := (CylClass.sub_left h r).const_smul (-1)
  have h2 : CylClass k δ fun p : ℝ × ℝ =>
      (2 * stdCutoff (r.1 - p.1) - 2 * (1 - stdCutoff p.1)) • c := by
    refine CylClass.of_local (a := -|r.1| - 1) (b := |r.1| + 1) (fun s t => rfl)
      (fun x hx => ?_) (fun z => p1wi_smooth (Eventually.of_forall fun p => ?_)) h.nonneg
    · have h3 := le_abs_self r.1
      have h4 := neg_abs_le r.1
      rcases lt_or_ge x.1 (-|r.1| - 1) with hx1 | hx1
      · have e1 : stdCutoff (r.1 - x.1) = 0 := isCutoff_stdCutoff.zero_of_ge (by linarith)
        have e2 : stdCutoff x.1 = 1 := isCutoff_stdCutoff.one_of_le _ (by linarith)
        rw [e1, e2]; simp
      · have hx2 : |r.1| + 1 < x.1 := by
          by_contra hc; exact hx ⟨hx1, not_lt.1 hc⟩
        have e1 : stdCutoff (r.1 - x.1) = 1 := isCutoff_stdCutoff.one_of_le _ (by linarith)
        have e2 : stdCutoff x.1 = 0 := isCutoff_stdCutoff.zero_of_ge (by linarith)
        rw [e1, e2]; simp
    · have h5 := isCutoff_stdCutoff.smooth
      exact (((contDiff_const.mul (h5.comp (contDiff_const.sub contDiff_fst))).sub
        (contDiff_const.mul (contDiff_const.sub (h5.comp contDiff_fst)))).smul
        contDiff_const).contDiffAt
  have h3 := h1.add h2
  have e : (fun p : ℝ × ℝ => (-1 : ℝ) • (w (r - p) - (1 - 2 * stdCutoff (r - p).1) • c) +
      (2 * stdCutoff (r.1 - p.1) - 2 * (1 - stdCutoff p.1)) • c) =
      fun p => -w (r - p) - (1 - 2 * stdCutoff p.1) • c := funext fun p => by
    rw [Prod.fst_sub]; module
  rw [e] at h3
  exact h3

end OppClass

/-- **Solutions with antipodal constants for the two functions of a pair.** -/
theorem exists_opposite_solution {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) (h0 : 0 < δ)
    (h1 : δ < 2 * π) (hk : 2 ≤ k) {G : ℝ × ℝ → E} (hG : CylClass k δ G) :
    ∃ c w, OppClass (k + 1) δ c w ∧
      ∀ p, fderiv ℝ w p (1, 0) + J (fderiv ℝ w p (0, 1)) = G p := by
  obtain ⟨c, h, hh, he⟩ := exists_solution hJ h0 h1 hk (hG.const_smul (1 / 2))
  refine ⟨c, _, hh.oppClass, fun p => ?_⟩
  have h2 : fderiv ℝ (fun p => h p + c) p = fderiv ℝ h p := fderiv_add_const c
  have h3 := he p
  rw [dbarC] at h3
  rw [h2]
  exact smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0) h3

end Cylinder

/-! ## 2. The hat anti-gluing of a form of class `(k, δ)` -/

section HatAnti

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {k : ℕ} {δ : ℝ} {A : HolAtlas (E := E) X u}
  {JJ : ComplexAlong (E := E) u} {β : ℝ → ℝ} {a : X.nodes → ℂ}

namespace HolAtlas

/-- `ξ(∂_s)` on a half-cylinder, multiplied by a smooth function which vanishes near `s = 0` and
is equal to `1` for large `s`. -/
private lemma cylClass_cut (hS : A.IsSeparated) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ : Form E X}
    (ha : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y) (hξ : FormClass u k δ ξ) (x : nodalPts X)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ s, s ≤ 1 → φ s = 0) {s₁ : ℝ}
    (h1 : ∀ s, s₁ ≤ s → φ s = 1) :
    CylClass k δ fun p => φ p.1 • A.formVal ξ x p := by
  have hloc : ∀ p : ℝ × ℝ, 0 ≤ p.1 → SobInvAt saGL k (A.formVal ξ x) p := fun p hp => by
    have hn := neckPt_off hS (x := x) hp
    exact (formReg_iff_polar hu (A.neck_hol x) (A.neckQ_mem x) (A.mem_neck_target hp)
      (A.neck_image x _ (A.neckPt_mem hp)) (eventually_anti ha hn)).1 (hξ.1 _ hn)
  have hend : P1WiEnd k δ (A.formVal ξ x) :=
    (hξ.2 x.1 x.2).all hu (by
      filter_upwards [eventually_off_node (X := X) x.1] with z hz using ha z hz) (A.neck_hol x)
      (A.neck_mem x) (A.neck_zero x) (A.neckQ_mem x) (A.neck_image x _ (A.neck_mem x))
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 := hφ.comp contDiff_fst
  have hper : ∀ s t, φ s • A.formVal ξ x (s, t + 1) = φ s • A.formVal ξ x (s, t) := fun s t => by
    rw [formVal_periodic]
  have hL : ∀ p : ℝ × ℝ, 0 ≤ p.1 → SobInvAt saGL k (fun p => φ p.1 • A.formVal ξ x p) p :=
    fun p hp => (hloc p hp).smul (Eventually.of_forall fun _ => hsm.contDiffAt)
  refine ⟨continuous_iff_continuousAt.2 fun p => ?_, fun s t => hper s t, fun ℓ => ?_⟩
  · rcases le_or_gt 0 p.1 with hp | hp
    · exact (hL p hp).1
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      have hq : q.1 < 0 := hq
      rw [h0 _ (by linarith), zero_smul]
  · have h2 := neckH_of_local hL (fun s t _ => hper s t)
      (hend.congr (G := fun p => φ p.1 • A.formVal ξ x p) (s₁ := s₁) fun p hp => by
        rw [h1 _ hp, one_smul]) ℓ
    refine h2.congr' fun p => ?_
    rcases le_or_gt p.1 1 with hp | hp
    · simp only [h0 _ hp, zero_smul, map_zero, mul_zero]
    · rw [Real.smoothTransition.one_of_one_le hp.le, one_mul]

/-- **`⊖̂_a ξ` is of class `H^{k,δ}(ℝ × S¹)`** for every form `ξ` of class `(k, δ)`. -/
theorem cylClass_hatAntiGlue (hS : A.IsSeparated) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hβ : IsCutoff β)
    (ha : ∀ n, ‖a n‖ < 1 / 2) {ξ : Form E X} (hanti : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y)
    (hξ : FormClass u k δ ξ) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) :
    CylClass k δ (A.hatAntiGlue β a ξ x) := by
  have hR := four_lt_lenAt ha hx
  have hφ : ContDiff ℝ ∞ fun s => 1 - βa β (lenAt a x) s :=
    contDiff_const.sub (hβ.smooth.comp (contDiff_id.sub contDiff_const))
  have key : ∀ y : nodalPts X, CylClass k δ fun p : ℝ × ℝ =>
      (1 - βa β (lenAt a x) p.1) • A.formVal ξ y p := fun y =>
    cylClass_cut (JJ := JJ) hS hu hanti hξ y hφ
      (fun s hs => by rw [Neck.βa_one hβ (by linarith), sub_self])
      (s₁ := lenAt a x / 2 + 1) fun s hs => by rw [Neck.βa_zero hβ hs, sub_zero]
  have h2 := (((key (partner x)).sub_left (lenAt a x, glTwist (a (nodeOf x)))).add (key x)).const_smul
    (-1)
  refine (congrArg (CylClass k δ) (funext fun p => ?_)).mp h2
  simp only [hatAntiGlue, antiVal, Prod.fst_sub, βa_refl hβ, sub_sub_cancel, sub_zero, smul_neg]
  rw [show ((lenAt a x, glTwist (a (nodeOf x))) - p : ℝ × ℝ) =
    (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) from rfl]
  module

end HolAtlas

end HatAnti

end GWMemoir.General
