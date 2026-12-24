import GWMemoir.General.FredholmCRSectionCylinder

/-!
# The sections with vanishing gluing and given anti-gluing

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 and the proof of
Proposition 4.12 (pp. 104-107): for `a ≠ 0` the anti-gluing `⊖_a` is a bijection from the kernel of
the total gluing onto the functions on the cylinders with antipodal asymptotic constants.  On the
kernel of the splicing projection the filled section is the operator `∂_s + J(u(x)) ∂_t` between the
anti-glued parts and is a bijection onto the forms with `ρ_a ξ = 0`.

## Main results

* `HolAtlas.antiUnglue w c`: the section which vanishes on the core and is
  `-((1 - β_a)/(β_a² + (1 - β_a)²)) w_x` on the disc at `x`;
  **`HolAtlas.totalGlue_antiUnglue`**, **`HolAtlas.antiGlue_antiUnglue`**: its gluing is `0`, its
  anti-gluing is `w`; **`HolAtlas.secClass_antiUnglue`**: its class.
* **`HolAtlas.eq_hatCap_of_projForm`**: a form with `ρ_a ξ = 0` is determined by `⊖̂_a ξ`.
* **`HolAtlas.exists_hatCap_antiCR_eq`**: every form `ξ` of class `(k, δ)`, `0 < δ < 2π`, with
  `ρ_a ξ = 0` is the form with `⊕̂_a = 0` and `⊖̂_a = (∂_s + J(u(x)) ∂_t) ⊖_a η`, for a section `η` of
  class `(k + 1, δ)` with `π_a η = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)
open P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {k : ℕ} {δ : ℝ}

namespace HolAtlas

variable (A : HolAtlas (E := E) X u) (β : ℝ → ℝ) (a : X.nodes → ℂ)

/-! ## 1. The section -/

/-- The reading of the section on the neck at `x`. -/
def antiUnglueNeck (w : nodalPts X → ℝ × ℝ → E) (x : nodalPts X) (p : ℝ × ℝ) : E :=
  -(F4 (βa β (lenAt a x) p.1) • w x p)

open Classical in
/-- The reading of the section on the coordinate disc at `x`. -/
def antiUnglueCap (w : nodalPts X → ℝ × ℝ → E) (c : nodalPts X → E) (x : nodalPts X) (z : X.S) :
    E :=
  if z = x.1 then -c x else antiUnglueNeck β a w x (logE (A.neck x z))

open Classical in
/-- **The section with vanishing gluing and the anti-gluing `w`.** -/
def antiUnglue (w : nodalPts X → ℝ × ℝ → E) (c : nodalPts X → E) : Section E X := fun z =>
  if h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x then
    rdInv (A.neckQ h.choose) (u z) (A.antiUnglueCap β a w c h.choose z) else 0

variable {A β a} {w : nodalPts X → ℝ × ℝ → E} {c : nodalPts X → E}

lemma antiUnglue_of_mem (hA : A.DisjointNecks) {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {z : X.S}
    (hz : z ∈ A.openDisc x) :
    A.antiUnglue β a w c z = rdInv (A.neckQ x) (u z) (A.antiUnglueCap β a w c x z) := by
  have h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x := ⟨x, ha, hz⟩
  have hx : h.choose = x :=
    hA.eq_of_mem (openDisc_subset _ h.choose_spec.2) (openDisc_subset _ hz)
  rw [antiUnglue, dif_pos h, hx]

lemma antiUnglue_core {z : X.S} (hz : z ∈ A.glueCore a) : A.antiUnglue β a w c z = 0 :=
  dif_neg fun ⟨x, h1, h2⟩ => hz x h1 h2

lemma F4_one : F4 1 = 0 := by simp [F4]

lemma F4_zero : F4 0 = 1 := by norm_num [F4]

lemma contDiff_F4 : ContDiff ℝ ∞ F4 := by
  have : F4 = fun b => F3 (1 - b) := funext fun b => by
    rw [← F4_symm, sub_sub_cancel]
  rw [this]; exact Neck.contDiff_F3.comp (contDiff_const.sub contDiff_id)

section

variable (hA : A.DisjointNecks) (hβ : IsCutoff β) (ha : ∀ n, ‖a n‖ < 1 / 2)
  (hper : ∀ x s t, w x (s, t + 1) = w x (s, t))
  (hsymm : ∀ x p, w (partner x) ((lenAt a x, glTwist (a (nodeOf x))) - p) = -w x p)

lemma antiUnglueNeck_zero (hβ : IsCutoff β) {x : nodalPts X} {p : ℝ × ℝ}
    (hp : p.1 ≤ lenAt a x / 2 - 1) : antiUnglueNeck β a w x p = 0 := by
  rw [antiUnglueNeck, Neck.βa_one hβ hp, F4_one, zero_smul, neg_zero]

include hper in
lemma antiUnglueNeck_periodic (x : nodalPts X) (s t : ℝ) :
    antiUnglueNeck β a w x (s, t + 1) = antiUnglueNeck β a w x (s, t) := by
  simp only [antiUnglueNeck, hper]

include hA hβ ha in
/-- The section vanishes off the parts `s ≥ 1` of the glued necks. -/
lemma antiUnglue_eq_zero {z : X.S} (hz : ∀ x, a (nodeOf x) ≠ 0 → z ∉ A.deep x 1) :
    A.antiUnglue β a w c z = 0 := by
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
  · obtain ⟨x, hx, hzx⟩ := h
    have hR := four_lt_lenAt ha hx
    have hne : z ≠ x.1 := fun e => hz x hx (e ▸ self_mem_deep x 1)
    obtain ⟨-, hp, hpt⟩ := polar_of_mem_deep (openDisc_subset x hzx) hne
    have h1 : (logE (A.neck x z)).1 < 1 := by
      by_contra hc
      exact hz x hx (by rw [← hpt]; exact (neckPt_mem_deep hp).2 (not_lt.1 hc))
    rw [antiUnglue_of_mem hA hx hzx, antiUnglueCap, if_neg hne,
      antiUnglueNeck_zero hβ (by linarith), map_zero]
  · exact dif_neg h

include hA hβ ha hper in
/-- **The reading of the section** in the coordinates of the neck. -/
lemma nv_antiUnglue {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.nv (A.antiUnglue β a w c) x p = antiUnglueNeck β a w x p := by
  have hR := four_lt_lenAt ha hx
  rcases hp.eq_or_lt with h0 | h0
  · have hc : A.neckPt x p ∈ A.glueCore a := by
      have := neckPt_zero_mem_glueCore (a := a) hA x p.2
      rwa [show ((0 : ℝ), p.2) = p from Prod.ext h0 rfl] at this
    rw [nv, antiUnglue_core hc, map_zero, antiUnglueNeck_zero hβ (by linarith)]
  · have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv (A.mem_neck_target hp)
    rw [nv, antiUnglue_of_mem hA hx (neckPt_mem_openDisc h0),
      rd_rdInv (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem hp)), antiUnglueCap,
      if_neg (A.neckPt_ne hp), h]
    exact comp_logE_expPolar (F := antiUnglueNeck β a w x) (antiUnglueNeck_periodic hper x) p

/-- The reading on the neck of the partner, in the coordinates at `x`. -/
lemma antiUnglueNeck_partner (hβ : IsCutoff β)
    (hsymm : ∀ x p, w (partner x) ((lenAt a x, glTwist (a (nodeOf x))) - p) = -w x p)
    (x : nodalPts X) (p : ℝ × ℝ) : antiUnglueNeck β a w (partner x)
      (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) = F3 (βa β (lenAt a x) p.1) • w x p := by
  have h := hsymm x p
  rw [show ((lenAt a x, glTwist (a (nodeOf x))) - p : ℝ × ℝ) =
    (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) from rfl] at h
  rw [antiUnglueNeck, lenAt_partner, h]
  simp only [βa_refl hβ, F4_symm, smul_neg, neg_neg]

include hA hβ ha hper hsymm in
/-- **`⊕_a` of the section is `0`.** -/
theorem totalGlue_antiUnglue : A.totalGlue β a (A.antiUnglue β a w c) = 0 := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · by_cases hz : z ∈ A.glueCore a
    · rw [totalGlue_core hz, antiUnglue_core hz]; rfl
    · exact if_neg hz
  · by_cases h : a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x)
    · have hx' : a (nodeOf (partner x)) ≠ 0 := by rw [nodeOf_partner]; exact h.1
      rw [totalGlue_neck h.1 h.2, glueVal, nv_antiUnglue hA hβ ha hper h.1 h.2.1,
        nv_antiUnglue hA hβ ha hper hx'
          (p := (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2)) (sub_nonneg.2 h.2.2),
        antiUnglueNeck_partner hβ hsymm, antiUnglueNeck, F3, F4]
      change _ = (0 : E)
      module
    · exact if_neg h

include hA hβ ha hper hsymm in
/-- The mean over the middle circle is `0`. -/
lemma meanAt_antiUnglue {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) :
    A.meanAt a (A.antiUnglue β a w c) x = 0 := by
  have hR := four_lt_lenAt ha hx
  have hx' : a (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
  have hb : βa β (lenAt a x) (lenAt a x / 2) = 1 / 2 := by
    have h := βa_refl hβ (lenAt a x) (lenAt a x / 2)
    rw [sub_half] at h; linarith
  have hF : F4 (1 / 2) = F3 (1 / 2) := by norm_num [F3, F4]
  have e1 : ∀ t, A.nv (A.antiUnglue β a w c) x (lenAt a x / 2, t) =
      -(F3 (1 / 2) • w x (lenAt a x / 2, t)) := fun t => by
    rw [nv_antiUnglue hA hβ ha hper hx (by simp only; linarith), antiUnglueNeck, hb, hF]
  have e2 : ∀ t, A.nv (A.antiUnglue β a w c) (partner x)
      (lenAt a x / 2, glTwist (a (nodeOf x)) - t) = F3 (1 / 2) • w x (lenAt a x / 2, t) :=
    fun t => by
      have h := antiUnglueNeck_partner hβ hsymm x (lenAt a x / 2, t)
      simp only [sub_half, hb] at h
      rw [nv_antiUnglue hA hβ ha hper hx' (by simp only; linarith), h]
  rw [meanAt, vecMean, ← integral_circle_reflect
    (f := fun t => A.nv (A.antiUnglue β a w c) (partner x) (lenAt a x / 2, t))
    (fun t => nv_periodic _ _ _ t) (glTwist (a (nodeOf x)))]
  simp only [e1, e2, integral_neg]
  simp

include hA hβ ha hper hsymm in
/-- **`⊖_a` of the section is `w`.** -/
theorem antiGlue_antiUnglue {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) :
    A.antiGlue β a (A.antiUnglue β a w c) x = w x := by
  funext p
  have hR := four_lt_lenAt ha hx
  have hx' : a (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
  set b := βa β (lenAt a x) p.1 with hb
  have hγ : b ^ 2 + (1 - b) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * b - 1)]
  have h1 : (1 - b) • A.nv (A.antiUnglue β a w c) x p = -(((1 - b) * F4 b) • w x p) := by
    by_cases hp : 0 ≤ p.1
    · rw [nv_antiUnglue hA hβ ha hper hx hp, antiUnglueNeck, smul_neg, smul_smul]
    · have : b = 1 := Neck.βa_one hβ (by linarith)
      rw [this]; simp
  have h2 : b • A.nv (A.antiUnglue β a w c) (partner x)
      (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) = (b * F3 b) • w x p := by
    by_cases hp : p.1 ≤ lenAt a x
    · rw [nv_antiUnglue hA hβ ha hper hx' (by simpa using hp), antiUnglueNeck_partner hβ hsymm,
        smul_smul]
    · have : b = 0 := Neck.βa_zero hβ (by linarith)
      rw [this]; simp
  rw [antiGlue, antiVal, meanAt_antiUnglue hA hβ ha hper hsymm hx, ← hb, sub_zero, sub_zero, h1, h2,
    F3, F4, sub_neg_eq_add, ← add_smul]
  have : b * (b / (b ^ 2 + (1 - b) ^ 2)) + (1 - b) * ((1 - b) / (b ^ 2 + (1 - b) ^ 2)) = 1 := by
    field_simp
  rw [this, one_smul]

/-! ### The class of the section -/

variable (hw : ∀ x, a (nodeOf x) ≠ 0 → OppClass k δ (c x) (w x))

include hA hβ ha hper hw in
/-- **The class of the section.** -/
theorem secClass_antiUnglue (hS : A.IsSeparated) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hδ : 0 ≤ δ) : SecClass k δ u (A.antiUnglue β a w c) := by
  intro y
  have hcut : ∀ x : nodalPts X, ContDiff ℝ ∞ fun p : ℝ × ℝ => -F4 (βa β (lenAt a x) p.1) :=
    fun x => (contDiff_F4.comp ((hβ.smooth.comp (contDiff_id.sub contDiff_const)).comp
      contDiff_fst)).neg
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ y ∈ A.deep x 1
  · obtain ⟨x, hx, hyx⟩ := h
    have hyo : y ∈ A.openDisc x := by
      refine ⟨hyx.1, hyx.2.trans_lt ?_⟩
      rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
    have hcap : ∀ᶠ z in 𝓝 y, A.antiUnglueCap β a w c x z =
        rd (A.neckQ x) (u z) (A.antiUnglue β a w c z) := by
      filter_upwards [(isOpen_openDisc x).mem_nhds hyo] with z hz
      rw [antiUnglue_of_mem hA hx hz, rd_rdInv (A.neckQ_mem x) (A.neck_image x z hz.1)]
    refine ⟨A.neckQ x, A.neckQ_mem x, A.neck_image x y hyo.1, PtClass.congr ?_ hcap⟩
    have hp1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 →
        A.antiUnglueCap β a w c x (A.neckPt x p) = antiUnglueNeck β a w x p := fun p hp => by
      have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv (A.mem_neck_target hp)
      rw [antiUnglueCap, if_neg (A.neckPt_ne hp), h]
      exact comp_logE_expPolar (F := antiUnglueNeck β a w x) (antiUnglueNeck_periodic hper x) p
    constructor
    · intro hyn
      have hne : y ≠ x.1 := fun e => hyn (e ▸ x.2)
      obtain ⟨-, hp, hpt⟩ := polar_of_mem_deep (openDisc_subset x hyo) hne
      set p := logE (A.neck x y)
      have hp' : 1 ≤ p.1 := (neckPt_mem_deep hp).1 (by rw [hpt]; exact hyx)
      rw [← hpt]
      refine (hloc_iff_polar (A.neck_hol x) (A.mem_neck_target hp) _).2 ?_
      refine (((hw x hx).loc p).smul (h := fun p => -F4 (βa β (lenAt a x) p.1))
        (Eventually.of_forall fun _ => (hcut x).contDiffAt)).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (a := 0)
        (by linarith : (0 : ℝ) < p.1))] with q hq
      have h3 := hp1 q (le_of_lt hq)
      rw [neckPt] at h3
      rw [h3, antiUnglueNeck, neg_smul]
    · intro hyn
      have hyx' : y = x.1 := by
        have := hS x ⟨y, hyn⟩ hyo.1
        exact (congrArg Subtype.val this)
      subst hyx'
      refine ⟨A.neck x, A.neck_hol x, A.neck_mem x, A.neck_zero x, ?_⟩
      have h3 : A.antiUnglueCap β a w c x x.1 = -c x := if_pos rfl
      rw [h3]
      have h4 := (hw x hx).endClass.clm (-ContinuousLinearMap.id ℝ E)
      refine EndClass.congr (s₁ := max 0 (lenAt a x / 2 + 1)) (c := -c x) h4 fun p hp => ?_
      have h5 := hp1 p ((le_max_left _ _).trans hp)
      rw [neckPt] at h5
      rw [h5, antiUnglueNeck, Neck.βa_zero hβ ((le_max_right _ _).trans hp), F4_zero, one_smul]
      rfl
  · have hz : ∀ᶠ z in 𝓝 y, (0 : E) = rd (chartAt E (u y)) (u z) (A.antiUnglue β a w c z) := by
      have h1 : ∀ᶠ z in 𝓝 y, ∀ x, a (nodeOf x) ≠ 0 → z ∉ A.deep x 1 := by
        haveI : Finite (nodalPts X) := (finite_nodalPts X).to_subtype
        refine eventually_all.2 fun x => ?_
        by_cases hx : a (nodeOf x) ≠ 0
        · have h2 : IsClosed (A.deep x 1) := (isCompact_deep zero_le_one).isClosed
          filter_upwards [h2.isOpen_compl.mem_nhds fun h' => h ⟨x, hx, h'⟩] with z hz _ using hz
        · exact Eventually.of_forall fun _ h' => absurd h' hx
      filter_upwards [h1] with z hz
      rw [antiUnglue_eq_zero hA hβ ha hz, map_zero]
    exact ⟨chartAt E (u y), IsManifold.chart_mem_maximalAtlas _, mem_chart_source E _,
      (PtClass.const hδ (0 : E)).congr hz⟩

include hA hsymm hw in
/-- The section has equal values at the nodal pairs. -/
theorem isMatching_antiUnglue (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (hc : ∀ x, c (partner x) = c x) : IsMatchingSection X (A.antiUnglue β a w c) := by
  intro x y hxy
  have hxn : x ∈ nodalPts X := (mem_nodalPts_of_mem_nodes hxy).1
  have hyn : y ∈ nodalPts X := (mem_nodalPts_of_mem_nodes hxy).2
  obtain rfl : y = (partner ⟨x, hxn⟩).1 :=
    congrArg Subtype.val (mem_nodes_iff (x := ⟨x, hxn⟩) (y := ⟨y, hyn⟩).1 hxy)
  set z : nodalPts X := ⟨x, hxn⟩
  by_cases hz : a (nodeOf z) ≠ 0
  · have hz' : a (nodeOf (partner z)) ≠ 0 := by rwa [nodeOf_partner]
    have h1 := antiUnglue_of_mem (β := β) (w := w) (c := c) hA hz (self_mem_openDisc z)
    have h2 := antiUnglue_of_mem (β := β) (w := w) (c := c) hA hz' (self_mem_openDisc (partner z))
    rw [antiUnglueCap, if_pos rfl] at h1 h2
    change A.antiUnglue β a w c z.1 = _
    rw [h1, h2, hc, (neckQ_partner (A := A) hm z).1, (neckQ_partner (A := A) hm z).2]
  · have hc0 : ∀ y : nodalPts X, a (nodeOf y) = 0 → y.1 ∈ A.glueCore a := fun y hy x' hx' h => by
      have := hA.eq_of_mem (self_mem_deep y 0) (openDisc_subset x' h)
      subst this; exact hx' hy
    rw [not_not] at hz
    change A.antiUnglue β a w c z.1 = _
    rw [antiUnglue_core (hc0 z hz), antiUnglue_core (hc0 _ (by rwa [nodeOf_partner]))]

end

/-! ## 2. The operator on the kernel of the splicing projection -/

section Onto

variable {JJ : ComplexAlong (E := E) u} {J : AlmostComplexStructure E Q} {σ : ℝ} {T : Set X.S}
  (hS : A.IsSeparated) (hA : A.DisjointNecks) (hβ : IsCutoff β) (hD : A.DeepNecks σ T)
  (hs : SmallFor σ a) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hS hA hβ hD hs hu in
/-- **A form with `ρ_a ξ = 0` is determined by its hat anti-gluing.** -/
theorem eq_hatCap_of_projForm {ξ : Form E X} (hξ : IsForm JJ ξ)
    (h0 : A.projForm JJ β a ξ = 0) : ξ = A.hatCap β a JJ (A.hatAntiGlue β a ξ) := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  have hg : A.hatTotalGlue β a ξ = 0 := by
    rw [← hatTotalGlue_projForm hA hβ hD hs hu hS hξ, h0, map_zero]
  funext z
  by_cases hn : z ∈ nodalPts X
  · rw [hξ.node z hn, hatCap_node hA _ ⟨z, hn⟩]
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
  · obtain ⟨x, hx, hz⟩ := h
    have hzx : z ≠ x.1 := fun e => hn (e ▸ x.2)
    have hz0 := openDisc_subset x hz
    obtain ⟨-, hp, -⟩ := polar_of_mem_deep hz0 hzx
    refine eq_of_nval hz.1 hzx (hξ.anti z hn) (isAnti_hatCap hA _ z) ?_
    rw [nval_of_cap hz.1 hzx (hatCap_of_mem hA _ hx hz hzx), nval_eq hz0 hzx]
    set p := logE (A.neck x z)
    set b := βa β (lenAt a x) p.1 with hb
    have hγ : b ^ 2 + (1 - b) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * b - 1)]
    have h1 : b • A.formVal ξ x p =
        -((1 - b) • -A.formVal ξ (partner x) (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2)) ∨
          b = 0 := by
      rcases le_or_gt p.1 (lenAt a x) with h1 | h1
      · have h2 := hatTotalGlue_neck (A := A) (β := β) (ξ := ξ) hx (p := p) ⟨hp, h1⟩
        rw [hg] at h2
        exact Or.inl (eq_neg_of_add_eq_zero_left h2.symm)
      · have hR := four_lt_lenAt ha hx
        exact Or.inr (Neck.βa_zero hβ (by linarith))
    rw [hatAntiGlue, antiVal, ← hb, sub_zero, sub_zero, F4]
    set f := A.formVal ξ x p
    set g := -A.formVal ξ (partner x) (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2)
    rcases h1 with h1 | h1
    · have h3 : (1 - b) • g = -(b • f) := by rw [h1, neg_neg]
      have h4 : (1 - b) • (b • g - (1 - b) • f) = -((b ^ 2 + (1 - b) ^ 2) • f) := by
        rw [smul_sub, smul_comm, h3]; module
      rw [div_eq_inv_mul, mul_smul, h4, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hγ, one_smul]
    · rw [h1]; simp
  · have hz : z ∈ A.glueCore a := fun x hx h' => h ⟨x, hx, h'⟩
    have h1 := congrArg Prod.fst hg
    rw [hatCap_core _ hz, ← hatTotalGlue_core (A := A) (β := β) (ξ := ξ) hz, h1]; rfl

/-- `hatCap` depends only on the functions on the cylinders of the glued nodes. -/
lemma hatCap_congr {K K' : nodalPts X → ℝ × ℝ → E} (h : ∀ x, a (nodeOf x) ≠ 0 → K x = K' x) :
    A.hatCap β a JJ K = A.hatCap β a JJ K' := by
  funext z
  by_cases hz : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x ∧ z ≠ x.1
  · rw [hatCap, hatCap, dif_pos hz, dif_pos hz, h _ hz.choose_spec.1]
  · rw [hatCap, hatCap, dif_neg hz, dif_neg hz]

include hS hA hβ hD hs hu in
/-- **The operator `∂_s + J(u(x)) ∂_t` from the sections with `π_a η = 0` is onto the forms with
`ρ_a ξ = 0`**, with the regularity of the solution. -/
theorem exists_hatCap_antiCR_eq (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (h0 : 0 < δ)
    (h1 : δ < 2 * π) (hk : 2 ≤ k) {ξ : Form E X} (hξ : IsForm JJ ξ) (hc : FormClass u k δ ξ)
    (hρ : A.projForm JJ β a ξ = 0) :
    ∃ η : Section E X, SecClass (k + 1) δ u η ∧ IsMatchingSection X η ∧ projSec A β a η = 0 ∧
      (∀ z ∈ A.glueCore a, η z = 0) ∧ A.hatCap β a JJ (A.antiCR J β a η) = ξ := by
  classical
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  set G : nodalPts X → ℝ × ℝ → E := fun x => if a (nodeOf x) ≠ 0 then A.hatAntiGlue β a ξ x else 0
    with hG
  have hGx : ∀ x, a (nodeOf x) ≠ 0 → G x = A.hatAntiGlue β a ξ x := fun x hx => if_pos hx
  have hGc : ∀ x, CylClass k δ (G x) := fun x => by
    by_cases hx : a (nodeOf x) ≠ 0
    · rw [hGx x hx]; exact cylClass_hatAntiGlue hS hu hβ ha hξ.anti hc hx
    · rw [hG]; simp only [if_neg hx]; exact CylClass.zero h0.le
  have hGs : ∀ x p, G (partner x) ((lenAt a x, glTwist (a (nodeOf x))) - p) = G x p := fun x p => by
    by_cases hx : a (nodeOf x) ≠ 0
    · rw [hGx x hx, hGx _ (by rwa [nodeOf_partner])]; exact hatAntiGlue_partner hβ ξ x p
    · simp only [hG, nodeOf_partner, if_neg hx]; rfl
  choose c₀ w₀ hw₀ he₀ using fun x : nodalPts X => exists_opposite_solution
    (readJ_readJ J (A.neckQ_mem x) (A.neck_image x x.1 (A.neck_mem x))) h0 h1 hk (hGc x)
  set r : nodalPts X → ℝ × ℝ := fun x => (lenAt a x, glTwist (a (nodeOf x))) with hr
  have hrp : ∀ x, r (partner x) = r x := fun x => by simp only [hr, lenAt_partner, nodeOf_partner]
  set w : nodalPts X → ℝ × ℝ → E := fun x p =>
    (1 / 2 : ℝ) • (w₀ x p + -w₀ (partner x) (r x - p)) with hw
  set c : nodalPts X → E := fun x => (1 / 2 : ℝ) • (c₀ x + c₀ (partner x)) with hcd
  have hwc : ∀ x, OppClass (k + 1) δ (c x) (w x) := fun x =>
    ((hw₀ x).add ((hw₀ (partner x)).reflect (r x))).const_smul _
  have hper : ∀ x s t, w x (s, t + 1) = w x (s, t) := fun x => (hwc x).per
  have hsymm : ∀ x p, w (partner x) ((lenAt a x, glTwist (a (nodeOf x))) - p) = -w x p :=
    fun x p => by
      change w (partner x) (r x - p) = _
      simp only [hw, hrp, partner_partner, sub_sub_cancel]
      module
  have hcp : ∀ x, c (partner x) = c x := fun x => by
    simp only [hcd, partner_partner, add_comm]
  have hcl : SecClass (k + 1) δ u (A.antiUnglue β a w c) :=
    secClass_antiUnglue hA hβ ha hper (fun x _ => hwc x) hS hu h0.le
  have hcont := hcl.isContSection (by omega) hu.continuous
  refine ⟨A.antiUnglue β a w c, hcl, isMatching_antiUnglue (k := k + 1) (δ := δ) hA hsymm (fun x _ => hwc x) hm hcp, ?_,
    fun z hz => antiUnglue_core hz, ?_⟩
  · rw [projSec_eq_unglue hA ha hβ hD hs hu.continuous hcont,
      totalGlue_antiUnglue hA hβ ha hper hsymm]
    funext z
    by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
    · obtain ⟨x, hx, hz⟩ := h
      have e : A.unglueCap β a 0 x z = 0 := by
        simp [unglueCap, glueMean, unglueNeck, unglueVal, stripExt]
      rw [unglueSec_of_mem hA _ hx hz, e, map_zero]; rfl
    · exact unglueSec_core _ fun x hx h' => h ⟨x, hx, h'⟩
  · have key : ∀ x, a (nodeOf x) ≠ 0 →
        A.antiCR J β a (A.antiUnglue β a w c) x = A.hatAntiGlue β a ξ x := fun x hx => by
      funext p
      have d1 : ∀ y, Differentiable ℝ (w₀ y) := fun y =>
        ((hw₀ y).contDiff_one (by omega)).differentiable (by simp)
      have d2 : ∀ v, fderiv ℝ (w x) p v = (1 / 2 : ℝ) •
          (fderiv ℝ (w₀ x) p v + fderiv ℝ (w₀ (partner x)) (r x - p) v) := fun v => by
        have d3 : Differentiable ℝ fun p => w₀ (partner x) (r x - p) :=
          (d1 _).comp ((differentiable_const _).sub differentiable_id)
        have h2 := fderiv_const_smul (𝕜 := ℝ) (((d1 x) p).add (d3 p).neg) (1 / 2 : ℝ)
        have h3 := fderiv_add ((d1 x) p) (d3 p).neg
        have h4 := fderiv_neg (𝕜 := ℝ) (f := fun p => w₀ (partner x) (r x - p)) (x := p)
        have h5 : fderiv ℝ (w x) p = (1 / 2 : ℝ) • fderiv ℝ
          ((w₀ x) + -fun p => w₀ (partner x) (r x - p)) p := h2
        rw [h5, h3, h4]
        simp only [smul_apply, add_apply, neg_apply, fderiv_comp_reflect, neg_neg]
      have e1 := he₀ x p
      have e2 := he₀ (partner x) (r x - p)
      rw [(neckQ_partner (A := A) hm x).1, (neckQ_partner (A := A) hm x).2] at e2
      have e3 : G (partner x) (r x - p) = G x p := hGs x p
      rw [antiCR, antiGlue_antiUnglue hA hβ ha hper hsymm hx, d2, d2, map_smul, map_add, ← smul_add,
        add_add_add_comm, e1, e2, e3, ← hGx x hx]
      module
    rw [hatCap_congr key]
    exact (eq_hatCap_of_projForm hS hA hβ hD hs hu hξ hρ).symm

end Onto

end HolAtlas

end GWMemoir.General
