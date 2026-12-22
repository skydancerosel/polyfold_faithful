import GWMemoir.P1NN105
import GWMemoir.P1GlGl25

/-!
# The moved stabilization point near a general base point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73).

* **`p1ng1_sharp`**: let `R(x, X)` be a family of readings, sc-smooth in `(X, x)` and classically
  `C¹` in `X` with derivative continuous in `(x, X)`, and `Φ` `C^∞`.  Near a solution `X₀` of
  `Φ(X, R(x₀, X)) = τ` with injective derivative, the equation `Φ(X, R(x, X)) = τ` has exactly one
  solution `X = v(x)` near `X₀`, for `x` near `x₀`, and `v` is sc-smooth.
* `p1ng1Rd_continuousAt`: the readings of the sections in a disc on the main sphere satisfy the
  hypotheses;
* **`p1ng1_moved_disc`**: the point `Q(x)` with `M_c(exp_{u₀}(η_x)(Q(x))) = t`, near a solution
  `Q(x₀)` in the open core of a disc where the derivative is injective, is sc-smooth in `x`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. The general statement -/

section Gen

variable {S : ScBanach}

/-- `x ↦ (0, x)`. -/
def p1ng1In (S : ScBanach) : ScOperator S ((ScBanach.const ℝ).prod S) where
  lvl m := (0 : S m →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (S m))
  incl_comm _ _ := rfl

/-- **The moved point near a non-degenerate solution.** -/
theorem p1ng1_sharp {Ev : Type} [NormedAddCommGroup Ev] [NormedSpace ℝ Ev]
    [FiniteDimensional ℝ Ev] {B : Set E2} (hB : IsOpen B) {R : S 0 → E2 → Ev}
    (hRd : IsScSmooth (F := ScBanach.const Ev) (famDom S B)
      fun z : ((ScBanach.const E2).prod S) 0 => R z.2 z.1)
    (hRdiff : ∀ x, ∀ X ∈ B, DifferentiableAt ℝ (R x) X)
    (hRc : ∀ x, ∀ X ∈ B, ContinuousAt (fun p : S 0 × E2 => R p.1 p.2) (x, X))
    (hRc' : ∀ x, ∀ X ∈ B, ContinuousAt (fun p : S 0 × E2 => fderiv ℝ (R p.1) p.2) (x, X))
    {W : Set (E2 × Ev)} (hW : IsOpen W) {Φ : E2 × Ev → E2} (hΦ : ContDiffOn ℝ ∞ Φ W)
    {x₀ : S 0} {X₀ : E2} (hX₀ : X₀ ∈ B) (hW₀ : (X₀, R x₀ X₀) ∈ W)
    (hinj : Injective (fderiv ℝ (fun X => Φ (X, R x₀ X)) X₀)) {r : ℝ} (hr : 0 < r) :
    ∃ (O : Set (S 0)) (e : ℝ) (v : S 0 → E2), IsOpen O ∧ x₀ ∈ O ∧ 0 < e ∧ e < r ∧ v x₀ = X₀ ∧
      (∀ x ∈ O, v x ∈ closedBall X₀ e ∧ v x ∈ B ∧ (v x, R x (v x)) ∈ W ∧
        Φ (v x, R x (v x)) = Φ (X₀, R x₀ X₀)) ∧
      (∀ x ∈ O, ∀ X ∈ closedBall X₀ e, Φ (X, R x X) = Φ (X₀, R x₀ X₀) → X = v x) ∧
      ContinuousOn v O ∧ IsScSmooth (F := ScBanach.const E2) O v := by
  set τ := Φ (X₀, R x₀ X₀) with hτ
  set F : S 0 → E2 → E2 := fun x X => Φ (X, R x X) with hF
  set D : S 0 → E2 → E2 →L[ℝ] E2 := fun x X =>
    (fderiv ℝ Φ (X, R x X)).comp ((ContinuousLinearMap.id ℝ E2).prod (fderiv ℝ (R x) X)) with hD
  have hder : ∀ x, ∀ X ∈ B, (X, R x X) ∈ W → HasFDerivAt (F x) (D x X) X := fun x X hX hXW => by
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ (X, R x X)) (X, R x X) :=
      ((hΦ.contDiffAt (hW.mem_nhds hXW)).differentiableAt (by simp)).hasFDerivAt
    exact HasFDerivAt.comp (g := Φ) (f := fun X => (X, R x X)) X h1
      ((hasFDerivAt_id X).prodMk (hRdiff x X hX).hasFDerivAt)
  have hPc : ∀ x, ∀ X ∈ B, ContinuousAt (fun p : S 0 × E2 => (p.2, R p.1 p.2)) (x, X) :=
    fun x X hX => continuous_snd.continuousAt.prodMk (hRc x X hX)
  have hDc : ContinuousAt (fun p : S 0 × E2 => D p.1 p.2) (x₀, X₀) := by
    have h1 : ContinuousAt (fderiv ℝ Φ) (X₀, R x₀ X₀) :=
      (hΦ.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds hW₀)
    have h2 : ContinuousAt (fun p : S 0 × E2 => fderiv ℝ Φ (p.2, R p.1 p.2)) (x₀, X₀) :=
      ContinuousAt.comp (g := fderiv ℝ Φ) h1 (hPc x₀ X₀ hX₀)
    have h3 : ContinuousAt (fun p : S 0 × E2 =>
        (ContinuousLinearMap.id ℝ E2).prod (fderiv ℝ (R p.1) p.2)) (x₀, X₀) := by
      have e : ∀ T : E2 →L[ℝ] Ev, (ContinuousLinearMap.id ℝ E2).prod T =
          ContinuousLinearMap.inl ℝ E2 Ev + (ContinuousLinearMap.inr ℝ E2 Ev).comp T := fun T => by
        ext v <;> simp
      simp only [e]
      exact continuousAt_const.add (continuousAt_const.clm_comp (hRc' x₀ X₀ hX₀))
    exact h2.clm_comp h3
  have hinj' : Injective (D x₀ X₀) := by
    have : fderiv ℝ (fun X => Φ (X, R x₀ X)) X₀ = D x₀ X₀ := (hder x₀ X₀ hX₀ hW₀).fderiv
    rwa [this] at hinj
  obtain ⟨L, hLc⟩ : ∃ L : E2 ≃L[ℝ] E2, (L : E2 →L[ℝ] E2) = D x₀ X₀ :=
    ⟨(LinearEquiv.ofInjectiveEndo (D x₀ X₀).toLinearMap hinj').toContinuousLinearEquiv,
      by ext y; rfl⟩
  have hnear : ∀ ε > 0, ∀ᶠ p : S 0 × E2 in 𝓝 (x₀, X₀), ‖D p.1 p.2 - (L : E2 →L[ℝ] E2)‖ < ε := by
    intro ε hε
    have := (hDc.tendsto.sub_const (D x₀ X₀)).norm
    rw [sub_self, norm_zero] at this
    rw [hLc]
    exact this (Iio_mem_nhds hε)
  have hev1 : ∀ᶠ p : S 0 × E2 in 𝓝 (x₀, X₀), p.2 ∈ B :=
    continuous_snd.continuousAt.preimage_mem_nhds (hB.mem_nhds hX₀)
  have hev2 : ∀ᶠ p : S 0 × E2 in 𝓝 (x₀, X₀), (p.2, R p.1 p.2) ∈ W :=
    (hPc x₀ X₀ hX₀).preimage_mem_nhds (hW.mem_nhds hW₀)
  have hev := (hev1.and hev2).and (hnear _ (p1g22K_pos L))
  rw [nhds_prod_eq] at hev
  obtain ⟨P₁, hP₁, Q₁, hQ₁, hPQ⟩ := eventually_prod_iff.1 hev
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ₁
  obtain ⟨e, he, her, hH⟩ := p1g22_local_inv (ξ₀ := x₀) (F := F) (F' := D) (x₀ := X₀) L
    (lt_min hr₀ hr)
    (by
      filter_upwards [hP₁] with x hx X hX
      have h := (hPQ hx (hball X (ball_subset_ball (min_le_left _ _) hX))).1
      exact hder x X h.1 h.2)
    (fun ε hε => by rw [← nhds_prod_eq]; exact hnear ε hε)
  have hcb : ∀ X ∈ closedBall X₀ e, Q₁ X := fun X hX =>
    hball X (closedBall_subset_ball (her.trans_le (min_le_left _ _)) hX)
  have hFc : ∀ x, ∀ X ∈ B, (X, R x X) ∈ W →
      ContinuousAt (fun p : S 0 × E2 => F p.1 p.2) (x, X) := fun x X hX hXW =>
    ContinuousAt.comp (g := Φ) (hΦ.contDiffAt (hW.mem_nhds hXW)).continuousAt (hPc x X hX)
  have hev4 : ∀ᶠ x in 𝓝 x₀, dist τ (F x X₀) ≤ p1g22K L * e := by
    have h1 : ContinuousAt (fun x : S 0 => F x X₀) x₀ :=
      ContinuousAt.comp (g := fun p : S 0 × E2 => F p.1 p.2) (f := fun x : S 0 => (x, X₀))
        (hFc x₀ X₀ hX₀ hW₀) (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [h1 (closedBall_mem_nhds _ (mul_pos (p1g22K_pos L) he))] with x hx
    rw [dist_comm]; exact mem_closedBall.1 hx
  obtain ⟨O, hOsub, hOo, hx₀O⟩ := _root_.mem_nhds_iff.1 (hH.and (hP₁.and hev4))
  have hok : ∀ x ∈ O, ∀ X ∈ closedBall X₀ e, (X ∈ B ∧ (X, R x X) ∈ W) ∧
      ‖D x X - (L : E2 →L[ℝ] E2)‖ < p1g22K L :=
    fun x hx X hX => hPQ (hOsub hx).2.1 (hcb X hX)
  have hex : ∀ x ∈ O, ∃ X ∈ closedBall X₀ e, F x X = τ := fun x hx => by
    obtain ⟨X, hX, hXe⟩ := (hOsub hx).1.2 (mem_closedBall.2 (hOsub hx).2.2)
    exact ⟨X, hX, hXe⟩
  obtain ⟨v, hvs⟩ : ∃ v : S 0 → E2, ∀ x ∈ O, v x ∈ closedBall X₀ e ∧ F x (v x) = τ := by
    classical
    exact ⟨fun x => if hx : ∃ X ∈ closedBall X₀ e, F x X = τ then hx.choose else X₀,
      fun x hx => by simp only [dif_pos (hex x hx)]; exact (hex x hx).choose_spec⟩
  have hvu : ∀ x ∈ O, ∀ X ∈ closedBall X₀ e, F x X = τ → X = v x :=
    fun x hx X hX hXe => (hOsub hx).1.1 hX (hvs x hx).1 (hXe.trans (hvs x hx).2.symm)
  have hvc : ContinuousOn v O := by
    refine p1nsi_continuousOn_of_unique (isCompact_closedBall X₀ e)
      (G := fun p : S 0 × E2 => F p.1 p.2) ?_ (fun x hx => (hvs x hx).1)
      (fun x hx => (hvs x hx).2) hvu
    intro p hp
    obtain ⟨⟨h1, h2⟩, -⟩ := hok p.1 hp.1 p.2 hp.2
    exact (hFc p.1 p.2 h1 h2).continuousWithinAt
  refine ⟨O, e, v, hOo, hx₀O, he, her.trans_le (min_le_right _ _),
    (hvu x₀ hx₀O X₀ (mem_closedBall_self he.le) rfl).symm, fun x hx => ?_, hvu, hvc, ?_⟩
  · have h1 := (hok x hx _ (hvs x hx).1).1
    exact ⟨(hvs x hx).1, h1.1, h1.2, (hvs x hx).2⟩
  -- sc-smoothness
  have hO'o : IsOpen {p : ((ScBanach.const ℝ).prod S) 0 | p.2 ∈ O} := hOo.preimage continuous_snd
  have hg' : IsScSmooth (F := ScBanach.const E2) {p : ((ScBanach.const ℝ).prod S) 0 | p.2 ∈ O}
      (fun p => v p.2) := by
    refine p1nsi_point_isScSmooth (P := ℝ) (Λ := E2) (Ev := Ev) hB hRd
      (W := {w : ℝ × E2 × Ev | w.2 ∈ W}) (hW.preimage continuous_snd)
      (Φ := fun w : ℝ × E2 × Ev => Φ w.2 - τ)
      ((hΦ.comp contDiff_snd.contDiffOn fun _ hw => hw).sub contDiffOn_const) hO'o
      (hvc.comp continuous_snd.continuousOn fun _ hp => hp)
      (fun p hp => ?_) (fun p hp => ?_) (fun x hx => ?_)
    · exact (hok p.2 hp _ (hvs p.2 hp).1).1
    · exact sub_eq_zero.2 (hvs p.2 hp).2
    · have hxb : (((ScBanach.const ℝ).prod S).toBase 1 x).2 ∈ O := hx
      obtain ⟨⟨h1, h2⟩, h3⟩ := hok _ hxb _ (hvs _ hxb).1
      exact ⟨D _ (v (((ScBanach.const ℝ).prod S).toBase 1 x).2),
        (hder _ _ h1 h2).sub_const τ, p1g25_inj_of_near h3⟩
  have hD0 := p1nsi_isScDomain hOo
  have h := IsScSmooth.comp hD0 (p1nsi_isScDomain hO'o) hg' ((p1ng1In S).isScSmooth hD0)
    fun x hx => hx
  exact h

end Gen

/-! ## 2. The readings in a disc -/

section Disc

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- The image of the open core in the chart at the centre of the disc `i`. -/
def p1ng1Oc (i : Fin A.nd) : Set E2 :=
  placeInv (X := twoSpheres) (A.center i) (A.ε i) ⁻¹' p1g23Core

lemma isOpen_p1ng1Oc (i : Fin A.nd) : IsOpen (p1ng1Oc i) :=
  isOpen_p1g23Core.preimage (contDiff_placeInv _ _).continuous

/-- **The disc coordinates of a continuous section along `u₀` are `C¹` on the open core.** -/
theorem p1ng1Rd_contDiffOn_cU {η : Section E2 twoSpheres} (hc : IsContSection p1NFold η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep (A := p1NAtlas A hA) η v) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) : ContDiffOn ℝ 1 (cU (p1NAtlas A hA) i k η) p1g23Core := by
  have D := (exists_discC1U (A := p1NAtlas A hA) twoSpheres_chartsOnto
    contMDiff_p1NFold (p1NAtlas_discsInCharts hA) δ h0 hmono hc hr i k).some
  set G : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun x =>
    D.gd 0 x • ContinuousLinearMap.fst ℝ ℝ ℝ + D.gd 1 x • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hG : Continuous G :=
    ((D.cont_gd 0).smul continuous_const).add ((D.cont_gd 1).smul continuous_const)
  have hg : ContDiffOn ℝ 1 D.g openStrip := by
    have hso : IsOpen openStrip := isOpen_univ.prod isOpen_Ioo
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hso]
    refine ⟨fun x hx => (D.deriv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hG.continuousOn.congr fun x hx => (D.deriv x hx).fderiv
  refine (hg.mono p1g23Core_sub_strip).congr fun p hp => ?_
  rw [D.eq (p1g23Core_sub_strip hp)]
  change cU (p1NAtlas A hA) i k η p = discCut p * cU (p1NAtlas A hA) i k η p
  rw [discCut_eq_one (le_of_lt hp), one_mul]

/-- **The section read in the disc is `C¹` on the open core.** -/
theorem p1ng1Rd_contDiffOn_rd {η : Section E2 twoSpheres} (hc : IsContSection p1NFold η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep (A := p1NAtlas A hA) η v) (i : Fin A.nd) :
    ContDiffOn ℝ 1 (p1nzRd p1NFold (A.center i) η) (p1ng1Oc i) := by
  have hε := (A.ε_pos i).ne'
  have e : EqOn (p1nzRd p1NFold (A.center i) η) (fun x => ∑ k, cU (p1NAtlas A hA) i k η
      (placeInv (X := twoSpheres) (A.center i) (A.ε i) x) • Module.finBasis ℝ E2 k)
      (p1ng1Oc i) := fun x _ => p1nzRd_eq_sum (A := p1NAtlas A hA) i η hε x
  refine ContDiffOn.congr ?_ e
  refine ContDiffOn.sum fun k _ => ?_
  have hP : ContDiff ℝ 1 (placeInv (X := twoSpheres) (A.center i) (A.ε i)) :=
    (contDiff_placeInv _ _).of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast le_top)
  exact ((p1ng1Rd_contDiffOn_cU hA δ h0 hmono hc hr i k).comp hP.contDiffOn
    fun x hx => hx).smul contDiffOn_const

/-- **The section `η_v` read in the disc `i`.** -/
def p1ng1Rdd (i : Fin A.nd) (v : EU 0) : E2 → E2 :=
  p1nzRd p1NFold (A.center i) (ηe v)

local notation "RR" => p1ng1Rdd hA δ h0 hmono hD

lemma p1ng1Rdd_add (i : Fin A.nd) (v w : EU 0) :
    RR i (v + w) = RR i v + RR i w := by
  funext x
  simp only [p1ng1Rdd, p1nzRd, Pi.add_apply, p1NEta_add, secAt, map_add]

lemma p1ng1Rdd_sub (i : Fin A.nd) (v w : EU 0) :
    RR i v = RR i w + RR i (v - w) := by
  rw [← p1ng1Rdd_add, add_sub_cancel]

lemma p1ng1Rd_contDiffOn (i : Fin A.nd) (v : EU 0) :
    ContDiffOn ℝ 1 (RR i v) (p1ng1Oc i) :=
  p1ng1Rd_contDiffOn_rd hA δ h0 hmono (p1NEta_spec hA δ h0 hmono hD v).1
    (p1NEta_spec hA δ h0 hmono hD v).2.2.1 i

lemma p1ng1Rd_differentiableAt (i : Fin A.nd) (v : EU 0) {x : E2} (hx : x ∈ p1ng1Oc i) :
    DifferentiableAt ℝ (RR i v) x :=
  ((p1ng1Rd_contDiffOn hA δ h0 hmono hD i v).differentiableOn one_ne_zero x hx).differentiableAt
    ((isOpen_p1ng1Oc i).mem_nhds hx)

/-- The `C¹` bound of `p1nz_disc_bound` on the open core, for the sections of the model. -/
lemma p1ng1Rd_exists_bound (i : Fin A.nd) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : EU 0) (x : E2),
    x ∈ p1ng1Oc i → ‖RR i v x‖ ≤ K * ‖v‖ ∧ ‖fderiv ℝ (RR i v) x‖ ≤ K * ‖v‖ := by
  obtain ⟨K, hK0, hK⟩ := p1nz_disc_bound (A := p1NAtlas A hA) twoSpheres_chartsOnto
    contMDiff_p1NFold (p1NAtlas_discsInCharts hA) δ h0 hmono
  refine ⟨K, hK0, fun v x hx => ?_⟩
  have hε := (A.ε_pos i).ne'
  set p := placeInv (X := twoSpheres) (A.center i) (A.ε i) x
  have hxp : twoSpheres.place (A.center i) (A.ε i) p = x := place_placeInv _ hε x
  have h := hK (ηe v) v.1 (p1NEta_spec hA δ h0 hmono hD v).1
    (p1NEta_spec hA δ h0 hmono hD v).2.2.1 i p (le_of_lt hx)
  change DifferentiableAt ℝ (RR i v) (twoSpheres.place (A.center i) (A.ε i) p) ∧
    ‖RR i v (twoSpheres.place (A.center i) (A.ε i) p)‖ ≤ K * ‖v‖ ∧
    ‖fderiv ℝ (RR i v) (twoSpheres.place (A.center i) (A.ε i) p)‖ ≤ K * ‖v‖ at h
  rw [hxp] at h
  exact ⟨h.2.1, h.2.2⟩

/-- **The section read in a disc and its derivative depend continuously on the point of the
model and on the point of the open core.** -/
theorem p1ng1Rd_continuousAt (i : Fin A.nd) (v₀ : EU 0) {x₀ : E2} (hx₀ : x₀ ∈ p1ng1Oc i) :
    ContinuousAt (fun p : EU 0 × E2 => RR i p.1 p.2) (v₀, x₀) ∧
      ContinuousAt (fun p : EU 0 × E2 => fderiv ℝ (RR i p.1) p.2) (v₀, x₀) := by
  obtain ⟨K, hK0, hK⟩ := p1ng1Rd_exists_bound hA δ h0 hmono hD i
  have hO := isOpen_p1ng1Oc i
  have hev : ∀ᶠ p : EU 0 × E2 in 𝓝 (v₀, x₀), p.2 ∈ p1ng1Oc i :=
    continuous_snd.continuousAt.preimage_mem_nhds (hO.mem_nhds hx₀)
  have hc0 : ContinuousAt (RR i v₀) x₀ :=
    (p1ng1Rd_differentiableAt hA δ h0 hmono hD i v₀ hx₀).continuousAt
  have hd0 : ContinuousAt (fderiv ℝ (RR i v₀)) x₀ :=
    ((p1ng1Rd_contDiffOn hA δ h0 hmono hD i v₀).continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt
      (hO.mem_nhds hx₀)
  have hvn : Tendsto (fun p : EU 0 × E2 => K * ‖p.1 - v₀‖) (𝓝 (v₀, x₀)) (𝓝 0) := by
    have : Tendsto (fun p : EU 0 × E2 => ‖p.1 - v₀‖) (𝓝 (v₀, x₀)) (𝓝 0) := by
      have h := (((continuous_fst (X := EU 0) (Y := E2)).sub
        (continuous_const (y := v₀))).norm.tendsto (v₀, x₀))
      simpa using h
    simpa using this.const_mul K
  constructor
  · have h1 : Tendsto (fun p : EU 0 × E2 => RR i v₀ p.2) (𝓝 (v₀, x₀))
        (𝓝 (RR i v₀ x₀)) := hc0.tendsto.comp continuous_snd.continuousAt
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).add hvn
    rw [zero_add] at h2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hev] with p hp
    rw [p1ng1Rdd_sub hA δ h0 hmono hD i p.1 v₀, Pi.add_apply]
    calc ‖RR i v₀ p.2 + RR i (p.1 - v₀) p.2 - RR i v₀ x₀‖
        ≤ ‖RR i v₀ p.2 - RR i v₀ x₀‖ + ‖RR i (p.1 - v₀) p.2‖ := by
          rw [add_sub_right_comm]; exact norm_add_le _ _
      _ ≤ ‖RR i v₀ p.2 - RR i v₀ x₀‖ + K * ‖p.1 - v₀‖ := by
          gcongr; exact (hK _ _ hp).1
  · have h1 : Tendsto (fun p : EU 0 × E2 => fderiv ℝ (RR i v₀) p.2) (𝓝 (v₀, x₀))
        (𝓝 (fderiv ℝ (RR i v₀) x₀)) := hd0.tendsto.comp continuous_snd.continuousAt
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).add hvn
    rw [zero_add] at h2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hev] with p hp
    have hfd : fderiv ℝ (RR i p.1) p.2 =
        fderiv ℝ (RR i v₀) p.2 + fderiv ℝ (RR i (p.1 - v₀)) p.2 := by
      rw [p1ng1Rdd_sub hA δ h0 hmono hD i p.1 v₀]
      exact fderiv_add (p1ng1Rd_differentiableAt hA δ h0 hmono hD i v₀ hp) (p1ng1Rd_differentiableAt hA δ h0 hmono hD i _ hp)
    rw [hfd]
    calc ‖fderiv ℝ (RR i v₀) p.2 + fderiv ℝ (RR i (p.1 - v₀)) p.2 -
          fderiv ℝ (RR i v₀) x₀‖
        ≤ ‖fderiv ℝ (RR i v₀) p.2 - fderiv ℝ (RR i v₀) x₀‖ +
            ‖fderiv ℝ (RR i (p.1 - v₀)) p.2‖ := by
          rw [add_sub_right_comm]; exact norm_add_le _ _
      _ ≤ ‖fderiv ℝ (RR i v₀) p.2 - fderiv ℝ (RR i v₀) x₀‖ + K * ‖p.1 - v₀‖ := by
          gcongr; exact (hK _ _ hp).2


/-- The moving evaluation is the reading of the section. -/
lemma p1ng1Rd_eq (i : Fin A.nd) (l : E2) (x : EU 0) :
    p1nnRd hA δ h0 hmono hD i (p1nnQ i) 0 ((l, x) : ((ScBanach.const E2).prod EU) 0) =
      RR i x l := by
  have hε := (A.ε_pos i).ne'
  change p1nzRd p1NFold (A.center i) (ηe x)
      (twoSpheres.place (A.center i) (A.ε i) (p1nnQ i (0 + l))) = _
  rw [zero_add, p1nnQ, place_placeInv _ hε]
  rfl

/-! ## 3. The moved point in a disc -/

/-- **The moved stabilization point near a general base point, in a disc** (Lemma 3.15): let
`Q₀ = ψ_z⁻¹ X₀` lie in the open core of a disc of the main sphere, `M_c(exp_{u₀}(η_{x₀})(Q₀)) = t`,
and let the reading of this map have an injective derivative at `X₀`.  Then for `x` near `x₀`
there is exactly one solution `v(x)` near `X₀` of `M_c(exp_{u₀}(η_x)(ψ_z⁻¹(v x))) = t`, and `v` is
continuous and sc-smooth. -/
theorem p1ng1_moved_disc {i : Fin A.nd} {z : S2} (hz : A.center i = Sum.inl z) (c : p1Conf3)
    {t : S2} {x₀ : EU 0} {X₀ : E2} (hX₀ : X₀ ∈ p1ng1Oc i)
    (hval : p1nnU0 c x₀ (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X₀)) = t)
    (hinj : Injective (fderiv ℝ (p1nnF z c t x₀) X₀)) {r : ℝ} (hr : 0 < r) :
    ∃ (O : Set (EU 0)) (e : ℝ) (v : EU 0 → E2), IsOpen O ∧ x₀ ∈ O ∧ 0 < e ∧ e < r ∧ v x₀ = X₀ ∧
      (∀ x ∈ O, v x ∈ closedBall X₀ e ∧
        p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (v x))) = t) ∧
      (∀ x ∈ O, ∀ X ∈ closedBall X₀ e,
        p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X)) = t → X = v x) ∧
      ContinuousOn v O ∧ IsScSmooth (F := ScBanach.const E2) O v := by
  have hq₀D : p1nnQ i X₀ ∈ discD := mem_discD_of_core (le_of_lt hX₀)
  obtain ⟨ρ', hρ', hρD⟩ := Metric.isOpen_iff.1 isOpen_discD _ hq₀D
  have hρ : 0 < ρ' / 2 := by positivity
  have hD' : ball (p1nnQ i X₀) (2 * (ρ' / 2)) ⊆ discD := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact hρD
  set B : Set E2 := p1ng1Oc i ∩ p1nnQ i ⁻¹' ball (p1nnQ i X₀) (ρ' / 2) with hBdef
  have hBo : IsOpen B := (isOpen_p1ng1Oc i).inter
    (isOpen_ball.preimage (contDiff_p1nnQ i).continuous)
  have hsc := p1nn_rd_isScSmooth hA δ h0 hmono hD i hBo (0 : E2)
    ((contDiff_p1nnQ (A := A) i).contDiffOn) hρ (fun κ hκ => hκ.2) hD'
  have eB : p1emV B (0 : E2) = B := by
    ext l
    change (0 : E2) + l ∈ B ↔ _
    rw [zero_add]
  rw [eB] at hsc
  have hRd : IsScSmooth (F := ScBanach.const E2) (famDom EU B)
      (fun w : ((ScBanach.const E2).prod EU) 0 => RR i w.2 w.1) := by
    have e : (fun w : ((ScBanach.const E2).prod EU) 0 => RR i w.2 w.1) =
        p1nnRd hA δ h0 hmono hD i (p1nnQ i) 0 :=
      funext fun w => (p1ng1Rd_eq hA δ h0 hmono hD i w.1 w.2).symm
    rw [e]; exact hsc
  have hl : ContDiff ℝ ∞ fun w : E2 × E2 => (((0 : E2), w) : E2 × E2 × E2) :=
    contDiff_const.prodMk contDiff_id
  have eU : ∀ (x : EU 0) (X : E2),
      p1Mob c (retr (mmY1 z ((0 : E2) + X, RR i x X))) =
        p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X)) := fun x X => by
    have h := p1nn_G_eq hA δ h0 hmono hD hz c 0 x X
    rw [p1ng1Rd_eq] at h
    rw [h, zero_add]
  have eF : ∀ (x : EU 0) (X : E2), p1nnPhi z c t 0 ((0 : E2), X, RR i x X) = p1nnF z c t x X :=
    fun x X => by
      change extChartAt 𝓘(ℝ, E2) t (p1Mob c (retr (mmY1 z ((0 : E2) + X, RR i x X)))) - 0 = _
      rw [eU, sub_zero]; rfl
  obtain ⟨O, e, v, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := p1ng1_sharp hBo hRd
    (fun x X hX => p1ng1Rd_differentiableAt hA δ h0 hmono hD i x hX.1)
    (fun x X hX => (p1ng1Rd_continuousAt hA δ h0 hmono hD i x hX.1).1)
    (fun x X hX => (p1ng1Rd_continuousAt hA δ h0 hmono hD i x hX.1).2)
    (W := {w : E2 × E2 | ((0 : E2), w) ∈ p1nnW z c t 0})
    ((isOpen_p1nnW z c t 0).preimage hl.continuous)
    (Φ := fun w : E2 × E2 => p1nnPhi z c t 0 ((0 : E2), w))
    ((contDiffOn_p1nnPhi z c t 0).comp hl.contDiffOn fun _ hw => hw)
    (x₀ := x₀) (X₀ := X₀) ⟨hX₀, mem_ball_self hρ⟩
    (by
      change p1Mob c (retr (mmY1 z ((0 : E2) + X₀, RR i x₀ X₀))) ∈ (extChartAt 𝓘(ℝ, E2) t).source
      rw [eU, hval]; exact mem_extChartAt_source t)
    (by simp only [eF]; exact hinj) hr
  refine ⟨O, e, v, h1, h2, h3, h4, h5, fun x hx => ⟨(h6 x hx).1, ?_⟩, fun x hx X hX hXt => ?_,
    h8, h9⟩
  · obtain ⟨-, -, k1, k2⟩ := h6 x hx
    simp only [eF] at k2
    have k3 : p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (v x))) ∈
        (extChartAt 𝓘(ℝ, E2) t).source := by
      rw [← eU]; exact k1
    refine (extChartAt 𝓘(ℝ, E2) t).injOn k3 (mem_extChartAt_source t) (k2.trans ?_)
    change extChartAt 𝓘(ℝ, E2) t (p1nnU0 c x₀ _) = _
    rw [hval]
  · refine h7 x hx X hX ?_
    simp only [eF]
    change extChartAt 𝓘(ℝ, E2) t (p1nnU0 c x _) = extChartAt 𝓘(ℝ, E2) t (p1nnU0 c x₀ _)
    rw [hXt, hval]

end Disc

end GWMemoir
