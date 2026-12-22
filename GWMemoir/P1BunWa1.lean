import GWMemoir.P1BunX8
import GWMemoir.P1BunX15
import GWMemoir.P1TCa13

/-!
# The far parts of a fibre map over a general parameter space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52, Theorem 2.55, pp. 57–60), Lemma 3.17 (pp. 72–74) and §4 (pp. 101–121).

The fibre maps between two charts with a node at `A ∼ B` are given over a parameter space `S` which
may contain further parameters (the gluing parameter of a second node, the position of a marked
point).  The section `x(s)` of the source and the section `x'(s)` of the target belong to section
spaces over two atlases.  The base data at a fixed gluing parameter `c` are asked only near the
given sections `x₀`, `x₀'`, which have to be small in the `C⁰` sense and not in the norm: the
sections of a corner chart glued at the second node are small in `C⁰` uniformly in the second
gluing parameter.

* `p1bwt_G_near`: at a fixed `c ≠ 0` the glued maps `G_c(η_x)` converge uniformly for `x → x₀`;
* `P1bwtRad As x₀ r`: for `0 < |c| < r` the base data hold for `x` near `x₀`;
  **`p1bwt_exists_rad`**: it follows from the closeness of `exp(η_{x₀})` to `(id, e₂)` in `C⁰`;
* `p1bwt_exists_m`, `p1bwt_local`: the section `ξ_x` and the maps `NA`, `NB` near `x₀`;
* **`p1bwt_exists_far`**: the far part over a general parameter space.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Glued maps at a fixed parameter -/

section Near

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- A family of maps, continuous at one parameter and Lipschitz in the parameter uniformly on `S²`,
is continuous in both variables. -/
lemma p1bwt_joint {X F : Type*} [NormedAddCommGroup X] [NormedAddCommGroup F] {f : X → S2 → F}
    {K : ℝ} (hK : ∀ x x' y, ‖f x y - f x' y‖ ≤ K * ‖x - x'‖) {x₀ : X} (hc : Continuous (f x₀))
    (y₀ : S2) : ContinuousAt (fun p : X × S2 => f p.1 p.2) (x₀, y₀) := by
  have h1 : Tendsto (fun p : X × S2 => f p.1 p.2 - f x₀ p.2) (𝓝 (x₀, y₀)) (𝓝 0) := by
    refine squeeze_zero_norm (fun p => hK p.1 x₀ p.2) ?_
    have h2 : Continuous fun p : X × S2 => K * ‖p.1 - x₀‖ := by fun_prop
    have h3 := h2.tendsto (x₀, y₀)
    simpa using h3
  have h2 : Tendsto (fun p : X × S2 => f x₀ p.2) (𝓝 (x₀, y₀)) (𝓝 (f x₀ y₀)) :=
    (hc.comp continuous_snd).tendsto (x₀, y₀)
  have h3 := h1.add h2
  simp only [sub_add_cancel, zero_add] at h3
  exact h3

variable (As) in
include As hG hs1 in
/-- **At a fixed `a ≠ 0` the glued maps converge uniformly** for `x → x₀`. -/
theorem p1bwt_G_near {a : ℂ} (ha : a ∈ t4kΛ) (x₀ : EU 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ y, dist (p1bu1G a (ηe x) y) (p1bu1G a (ηe x₀) y) < ε := by
  obtain ⟨F₁, F₂, hF⟩ := p1bx5_exists_inputs hA δ h0 hmono hD hG hs1 (As := As) δ h0 hmono ha
  have hA1 : ∀ x : EU 0, Continuous (p1nsAf (ηe x)) := fun x =>
    (p1nsCutS' (4 / 5) (9 / 10)).contMDiff.continuous.smul
      (p1ns_continuous_incD (p1NEta_spec hA δ h0 hmono hD x).1)
  have hZ1 : ∀ x : EU 0, Continuous (p1bx5Z a (ηe x)) := fun x => by
    have hz := p1ns_zeta_continuous (contMDiff_p1nsCut (-1 / 2) 0).continuous
      (fun y hy => p1nsChit_eq_zero hy) (p1NEta_spec hA δ h0 hmono hD x).1
    exact p1ns_continuous_nodeSec_G isCutoff_stdCutoff ha.1 ha.2 (hz.comp continuous_inl)
      (hz.comp continuous_inr)
  have hK0 : 0 ≤ ncLocK E3 := ncLocK_nonneg
  have L1 : ∀ x x' : EU 0, ∀ y, ‖p1nsAf (ηe x) y - p1nsAf (ηe x') y‖ ≤
      (ncLocK E3 * ‖(F₁ 0 : EU 0 →L[ℝ] _)‖) * ‖x - x'‖ := fun x x' y => by
    refine (p1ns_cst_sup_sub (hA1 x) (hA1 x') (hF x).1 (hF x').1 y).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [← map_sub]
    exact (F₁ 0).le_opNorm _
  have L2 : ∀ x x' : EU 0, ∀ y, ‖p1bx5Z a (ηe x) y - p1bx5Z a (ηe x') y‖ ≤
      (‖p1nsP32‖ * (ncLocK E3 * ‖(F₂ 0 : EU 0 →L[ℝ] _)‖)) * ‖x - x'‖ := fun x x' y => by
    refine (p1ns_norm_sub_le_I23 _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (p1ns_cst_sup_sub (p1nsI23.continuous.comp (hZ1 x)) (p1nsI23.continuous.comp (hZ1 x'))
      (hF x).2 (hF x').2 y).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [← map_sub]
    exact (F₂ 0).le_opNorm _
  have key : ∀ y₀ : S2, ContinuousAt (fun p : EU 0 × S2 => p1bu1G a (ηe p.1) p.2) (x₀, y₀) := by
    intro y₀
    have e : (fun p : EU 0 × S2 => p1bu1G a (ηe p.1) p.2) = fun p => retr (p1nsKE stdCutoff a p.2
        (p1nsAf (ηe p.1) p.2) (p1bx5Z a (ηe p.1) p.2)) := funext fun p => p1bx5_gl ha _ _
    rw [e]
    have hf : ContinuousAt (fun p : EU 0 × S2 => ((a, p.2, p1nsAf (ηe p.1) p.2,
        p1bx5Z a (ηe p.1) p.2) : ℂ × S2 × E3 × E2)) (x₀, y₀) :=
      continuousAt_const.prodMk (continuous_snd.continuousAt.prodMk
        ((p1bwt_joint L1 (hA1 x₀) y₀).prodMk (p1bwt_joint L2 (hZ1 x₀) y₀)))
    have hK : ContinuousAt (fun p : EU 0 × S2 => p1nsKE stdCutoff a p.2 (p1nsAf (ηe p.1) p.2)
        (p1bx5Z a (ηe p.1) p.2)) (x₀, y₀) :=
      ContinuousAt.comp (g := fun q : ℂ × S2 × E3 × E2 =>
          p1nsKE stdCutoff q.1 q.2.1 q.2.2.1 q.2.2.2)
        (f := fun p : EU 0 × S2 => ((a, p.2, p1nsAf (ηe p.1) p.2, p1bx5Z a (ηe p.1) p.2) :
          ℂ × S2 × E3 × E2))
        (contMDiffAt_p1nsKE isCutoff_stdCutoff ha.1 y₀ _ _).continuousAt hf
    have h1 : ‖p1nsKE stdCutoff a y₀ (p1nsAf (ηe x₀) y₀) (p1bx5Z a (ηe x₀) y₀)‖ = 1 :=
      norm_p1nsKE isCutoff_stdCutoff ha _ (fun y hy => p1nsZeta_neck (y := y) _ hy)
        (fun _ => rfl) y₀ (p1nsAf_far (y := y₀) _)
    have h0' : p1nsKE stdCutoff a y₀ (p1nsAf (ηe x₀) y₀) (p1bx5Z a (ηe x₀) y₀) ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    exact ContinuousAt.comp (g := retr) (ncM_contMDiffAt_retr h0').continuousAt hK
  have h2 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x₀)
    (P := fun (x : EU 0) (y : S2) => dist (p1bu1G a (ηe x) y) (p1bu1G a (ηe x₀) y) < ε)
    fun y _ => by
      have h3 : ContinuousAt (fun p : EU 0 × S2 =>
          dist (p1bu1G a (ηe p.1) p.2) (p1bu1G a (ηe x₀) p.2)) (x₀, y) :=
        (key y).dist
          ((p1bx5_continuous_G hA δ h0 hmono hD ha x₀).comp continuous_snd).continuousAt
      refine h3.eventually (gt_mem_nhds ?_)
      change dist (p1bu1G a (ηe x₀) y) (p1bu1G a (ηe x₀) y) < ε
      rw [dist_self]; exact hε
  filter_upwards [h2] with x hx y
  exact hx y (mem_univ y)

/-! ## 2. The base data near a section -/

/-- **The base data near `x₀`** for `0 < |a| < r`: for `x` near `x₀` the glued map is near the
identity, the base data hold with `Θ = id`, `N = id`, and `ξ_x` is small on the discs. -/
def P1bwtRad (As : SectionAtlas (E := E2) sphere3 ncMU) (x₀ : EU 0) (r : ℝ) : Prop :=
  ∀ a : ℂ, a ≠ 0 → ‖a‖ < r → ∀ᶠ x in 𝓝 x₀,
    (∀ y : S2, 2 * (1 / 4) ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a (ηe x) y : S2) : E3)) ∧
    P1BvtBase a p1bxIdD (ηe x) p1bxId (p1bxXi a (ηe x)) ∧
    ∀ i, ∀ p ∈ closedDisc, (p1bvPl (As.center i) (As.ε i) p, p1bvRd As (p1bxXi a (ηe x)) i p) ∈
      s2Good jStd (As.center i)

/-- **`exp(η_x)` is within `ε` of `(id, e₂)`.** -/
def P1bwtC0 (x : EU 0) (ε : ℝ) : Prop :=
  (∀ y, dist (p1NPre p1NLoc (ηe x) (Sum.inl y)) y < ε) ∧
    ∀ z, dist (p1NPre p1NLoc (ηe x) (Sum.inr z)) (pt 2) < ε

variable (As) in
include hG hs1 in
/-- **The base data near a section which is small in `C⁰`.** -/
theorem p1bwt_exists_rad : ∃ ε > 0, ∃ r > 0, r ≤ 1 / 2 ∧ ∀ x₀ : EU 0,
    P1bwtC0 hA δ h0 hmono hD x₀ ε → P1bwtRad hA δ h0 hmono hD As x₀ r := by
  obtain ⟨ε, hε, hε1, H⟩ := p1bx6_exi_le (As := As) (s2BlkEps_pos jStd As)
  obtain ⟨ε', hε', a₀, ha₀, Hr⟩ := p1c8_gl_close (half_pos hε)
  refine ⟨ε', hε', min a₀ (1 / 2), lt_min ha₀ (by norm_num), min_le_right _ _,
    fun x₀ hx₀ a ha0 ha => ?_⟩
  have hΛ : a ∈ t4kΛ := ⟨ha0, ha.trans_le (min_le_right _ _)⟩
  have hcl₀ := Hr isCutoff_stdCutoff a ha0 (ha.trans_le (min_le_left _ _))
    (p1NPre p1NLoc (ηe x₀)) hx₀.1 hx₀.2
  filter_upwards [p1bwt_G_near hA δ h0 hmono hD hG hs1 As hΛ x₀ (half_pos hε)] with x hx
  have hcl : ∀ y, dist (p1bu1G a (ηe x) y) y < ε := fun y => by
    have h1 := hcl₀ y
    have h2 := dist_triangle (p1bu1G a (ηe x) y) (p1bu1G a (ηe x₀) y) y
    have h3 := hx y
    change dist (p1bu1G a (ηe x₀) y) y < ε / 2 at h1
    linarith
  have hin : ∀ y : S2, 1 / 2 ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a (ηe x) y : S2) : E3) :=
    fun y => (p1bx6_inner ((hcl y).le.trans hε1)).1
  have hhemi : ∀ y, p1bu1G a (ηe x) y ∈ ncM_hemi (ncMU y) := fun y =>
    lt_of_lt_of_le (by norm_num) (hin y)
  have hrd : ∀ i, ∀ p ∈ KP, ‖s2C (As.center i) (p1bxXi a (ηe x))
      (sphere3.place (As.center i) (As.ε i) p)‖ ≤ s2BlkEps jStd As := by
    intro i p hp
    have h := H i p hp _ (hcl (p1nsDp (As.center i) (As.ε i) p))
    rw [← p1bx6_read (As.center i) (As.ε i) p (hhemi (p1nsDp (As.center i) (As.ε i) p))] at h
    exact h
  exact ⟨fun y => by have := hin y; linarith, ⟨hΛ, p1bu1_hU _, fun y =>
    p1bta_isUnit_of_small _ hrd y, p1bxIdD_holo, fun y => (p1g6_ex_eta hhemi y).symm⟩,
    fun i p hp => s2BlkEps_spec jStd As i p (closedDisc_sub_KP hp) _
      (hrd i p (closedDisc_sub_KP hp))⟩

/-- Sections of small norm are small in `C⁰`. -/
theorem p1bwt_C0_of_norm {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ x : EU 0, ‖x‖ < r →
    P1bwtC0 hA δ h0 hmono hD x ε := by
  obtain ⟨r, hr, hcl⟩ := p1c7_eta_close hA δ h0 hmono hD p1NLoc hε
  refine ⟨r, hr, fun x hx => ⟨fun y => ?_, fun z => ?_⟩⟩
  · have := hcl x hx (Sum.inl y); rwa [p1NFold_inl] at this
  · have := hcl x hx (Sum.inr z); rwa [p1NFold_inr] at this

/-! ## 3. The reading at the neck -/

/-- **For small `x` the reading of `η_x` at the node is at most `ε`.** -/
theorem p1bwt_exists_neck (hs0 : ∀ j, 1 ≤ A.s0 j) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ r > 0, ∀ x : EU 0, ‖x‖ < r → ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ ε := by
  obtain ⟨r₁, hr₁, hsm⟩ := p1nz_exists_small p1NLoc (A := p1NAtlas A hA) twoSpheres_target
    contMDiff_p1NFold (p1NAtlas_discsInCharts hA) δ h0 hmono
  obtain ⟨r₂, hr₂, hcl⟩ := p1ng1_exists_close hA δ h0 hmono hs0 (ε := ε) hε
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  have hs := hsm _ x.1 hc hrep (hx.trans_le (min_le_left _ _))
  have hclo := hcl _ x.1 hc hrep (hx.trans_le (min_le_right _ _))
  have hyp : P1NFNeckHyp (ηe x) :=
    ⟨p1ng1_continuous_pre hc, fun z hz => ⟨(hclo z hz).1, (hclo z hz).2.trans hε1⟩,
      fun x' hx' hq => p1nz_sobInvHloc_chart hA p1NLoc (M := fun q : S2 => q) contMDiff_id hc hrep
        hs hx' (pt 2) hq⟩
  refine ⟨_, p1nf_gluNeck hA hs0 hrep hyp, fun z => ?_⟩
  by_cases hz : z ∈ p1nfC
  · rw [p1nfZeta, norm_smul, Real.norm_of_nonneg (p1nfTheta_mem z).1]
    have h1 := (p1nfTheta_mem z).2
    have h2 := (hclo z hz).2.le
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
  · rw [p1nfZeta_of_not_mem _ hz, norm_zero]; exact hε.le

/-- A reading at the neck of norm at most `ε`. -/
def P1bwtNk (x : EU 0) (ε : ℝ) : Prop :=
  ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ ε

/-- **Near a section with a reading `≤ 1/8` at the neck the readings are at most `1/4`.** -/
theorem p1bwt_smN_near (hs0 : ∀ j, 1 ≤ A.s0 j) {x₀ : EU 0}
    (hx₀ : P1bwtNk hA δ h0 hmono hD x₀ (1 / 8)) :
    ∀ᶠ x in 𝓝 x₀, P1bxSmN δ h0 hmono hA hD x := by
  obtain ⟨r, hr, h⟩ := p1bwt_exists_neck hA δ h0 hmono hD hs0 (ε := 1 / 8) (by norm_num)
    (by norm_num)
  obtain ⟨ζ₀, hN₀, hζ₀⟩ := hx₀
  filter_upwards [ball_mem_nhds x₀ hr] with x hx
  obtain ⟨ζ, hN, hζ⟩ := h (x - x₀) (by rwa [← dist_eq_norm])
  have e : ηe x₀ + ηe (x - x₀) = ηe x := by rw [← p1ce_eta_add, add_sub_cancel]
  have hrep := (p1NEta_spec hA δ h0 hmono hD x).2.2.1
  rw [← e] at hrep
  have hb : ∀ z, ‖ζ₀ z + ζ z‖ ≤ 1 / 4 := fun z =>
    (norm_add_le _ _).trans ((add_le_add (hζ₀ z) (hζ z)).trans (by norm_num))
  have H := p1cc_neck_add hA hs0 hN₀ hN hrep fun z => (hb z).trans_lt (by norm_num)
  rw [e] at H
  exact ⟨_, _, H, hb⟩

end Near

/-! ## 4. The base maps near a section -/

section Loc

variable (C : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD
local notation "FS" => s2FibSc jStd hAs δs h0s hmonos
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- `m : (t, x) ↦ (1, ξ_x)` as an sc-smooth map which represents `ξ_x` where the glued map has a
margin. -/
def P1bwtM (a : ℂ) (m : (parDom ℂ EU) 0 → (p1buCX As 1 δs h0s hmonos) 0) : Prop :=
  IsScSmooth (E := parDom ℂ EU) (F := p1buCX As 1 δs h0s hmonos) univ m ∧
    ∀ q : (parDom ℂ EU) 0, ((m q).1 : Fin 1 → ℝ) = (fun _ => 1) ∧
      ((∀ y : S2, 2 * (1 / 4) ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a (ηe q.2) y : S2) : E3)) →
        IsContSection ncMU (p1bxXi a (ηe q.2)) ∧
        IsRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) (p1bxXi a (ηe q.2)) (m q).2)

include hG hs1 hAs in
theorem p1bwt_exists_m {a : ℂ} (ha2 : a ∈ t4kΛ) :
    ∃ m, P1bwtM δs h0s hmonos hA δ h0 hmono hD (As := As) a m := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨m, hm, hm'⟩ := p1bx5_exists_xi hA δ h0 hmono hD hG hs1 hAs δs h0s hmonos GB ha2
    (m₀ := 1 / 4) (by norm_num)
  have hd := isScDomain_univ (parDom ℂ EU)
  have hc : IsScSmooth (E := parDom ℂ EU) (F := ScBanach.const (Fin 1 → ℝ)) univ
      (fun _ => (fun _ => 1 : Fin 1 → ℝ)) := ncMap_isScSmooth_of
    (fun m _ => ⟨(fun _ => 1 : Fin 1 → ℝ), by rw [ScBanach.const_toBase]⟩)
    fun m => contDiff_const
  have h2 : IsScSmooth (E := parDom ℂ EU) (F := blocks As δs h0s hmonos) univ (fun q => m q.2) :=
    hm.comp hd (isScDomain_univ _) (((ScBanach.const ℂ).prodSndOp EU).isScSmooth hd)
      (mapsTo_univ _ _)
  refine ⟨_, hc.scPair hd h2, fun q => ⟨rfl, fun hq => ?_⟩⟩
  obtain ⟨k1, k2, -⟩ := hm' q.2 hq
  exact ⟨k1, k2⟩

/-- **`NA` and `NB` at a fixed `a` as families of fibre maps** near `(t₀, x₀)`. -/
theorem p1bwt_local (GS : GlueData As) (h1 : ∀ o, C.A.s0 o = 1) {r : ℝ} {x₀ : EU 0}
    (hr : P1bwtRad hA δ h0 hmono hD As x₀ r) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < r)
    (haC : ‖a‖ < ntSpA1 C) {m : (parDom ℂ EU) 0 → (p1buCX As 1 δs h0s hmonos) 0}
    (hm : P1bwtM δs h0s hmonos hA δ h0 hmono hD a m) (t₀ : ℂ) :
    ∃ G' : Set ((parDom ℂ EU) 0), IsOpen G' ∧ (t₀, x₀) ∈ G' ∧
      ∃ (NA : (parDom ℂ EU) 0 → (ntFib C) 0 →L[ℝ] (FS) 0)
        (NB : (parDom ℂ EU) 0 → (FS) 0 →L[ℝ] (ntFib C) 0), P1BvFib G' NA ∧ P1BvFib G' NB ∧
      ∀ u ∈ G', ∀ H : P1BvtBase a p1bxIdD (ηe u.2) p1bxId (p1bxXi a (ηe u.2)),
        (∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
          IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
          repC (F : Form E2 sphTree2.X) w.1 →
          IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) (p1bvtNA H F)
            (NA u w).1) ∧
        (∀ (ϖ : Form E2 sphere3) (w : (FS) 0), IsAntiOff jStd sphere3 ncMU ϖ →
          IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ϖ w.1 →
          repC (p1bvtNB H ϖ : Form E2 sphTree2.X) (NB u w).1) := by
  have hev := hr a ha0 ha
  have h₀ := hev.self_of_nhds
  obtain ⟨O⟩ := p1bx6_exists_ops C (As := As) δs h0s hmonos h₀.2.1.ha t₀
  have hc2 : Continuous fun u : (parDom ℂ EU) 0 => u.2 := continuous_snd
  obtain ⟨G, hGs, hGo, hmG⟩ := _root_.mem_nhds_iff.1
    ((hc2.tendsto ((t₀, x₀) : (parDom ℂ EU) 0)).eventually hev)
  obtain ⟨k1, k2⟩ := hm.2 (t₀, x₀)
  obtain ⟨G', hG'o, hmem, hG'G, NA, NB, hNA, hNB, H⟩ := p1bvt_local C hAs δs h0s hmonos
    (p1bx6Par a) GS h1 hGo hmG (hm.1.of_subset (relOpen_of_isOpen hGo).isScDomain (subset_univ _))
    (k2 h₀.1).1 (k2 h₀.1).2 (fun e => by
      have h : ((m (t₀, x₀)).1 : Fin 1 → ℝ) 0 = 0 := congrFun e 0
      rw [k1] at h; exact one_ne_zero h)
    (Eventually.of_forall (p1bx6Par_smAt h₀.2.1.ha)) O h₀.2.1 h₀.2.2
  refine ⟨G', hG'o, hmem, NA, NB, hNA, hNB, fun u hu Hb => ?_⟩
  obtain ⟨l1, l2⟩ := (hm.2 u).2 (hGs (hG'G hu)).1
  obtain ⟨n1, n2, -⟩ := H u hu _ (ηe u.2) p1bxId rfl rfl rfl haC l1 l2 Hb
  exact ⟨n1, n2⟩

end Loc

/-! ## 5. The far part -/

section Far

variable (C : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGB : GlueCharts B) (hsB : ∀ j, B.s0 j = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

local notation "EA" => p1NEuSc hA δ h0 hmono hD
local notation "EB" => p1NEuSc hB δ h0 hmono hDB
local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

include hG hs1 hGB hsB hAs in
/-- **The far part as a family of fibre maps** near `s₀`: `x(s)` is the section of the source,
`x'(s)` the section of the target, `κ(s)` the parameter of the diffeomorphisms. -/
theorem p1bwt_exists_far (h1 : ∀ o, C.A.s0 o = 1) {s₀ : (parDom V W) 0} {G : Set ((parDom V W) 0)}
    (hGo : IsOpen G) (hs₀ : s₀ ∈ G) {x : (parDom V W) 0 → EA 0} {x' : (parDom V W) 0 → EB 0}
    (hx : IsScSmooth G x) (hx' : IsScSmooth G x') {r : ℝ}
    (hr : P1bwtRad hA δ h0 hmono hD As (x s₀) r) (hr' : P1bwtRad hB δ h0 hmono hDB As (x' s₀) r)
    {a : ℂ} (ha : a ∈ t4kΛ) (har : ‖a‖ < r) (haC : ‖a‖ < ntSpA1 C)
    (g : HolAutS2) {Ω : S2 → ℝ} (hΩ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ Ω)
    {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {D : Pa → S2D} (hD' : ∀ κ ∈ Λ, ∀ y, D κ y = Nf (κ, y))
    (hhol : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y).comp (jStdMap y) =
      (jStdMap (D κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y))
    {κ : (parDom V W) 0 → Pa} (hκ : IsScSmooth (E := parDom V W) (F := ScBanach.const Pa) G κ)
    (hκ₀ : κ s₀ ∈ Λ) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ s₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ T : (parDom V W) 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0, P1BvFib G' T ∧
        ∀ s ∈ G', (∀ y, Ω y ≠ 0 →
            g.φ (p1bu1G a (ηA (x s)) (D (κ s) y)) = p1bu1G a (ηB (x' s)) y) →
          ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 →
            repC ((p1bu1TrN ha (ηB (x' s)) (p1bu1_hU _)).B
              (p1bx8G ha (ηA (x s)) g Ω (D (κ s)) F) : Form E2 sphTree2.X) (T s w).1 := by
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨m, hm⟩ := p1bwt_exists_m hAs C.δ C.h0 C.hmono hA δ h0 hmono hD hG hs1 ha
  obtain ⟨m', hm'⟩ := p1bwt_exists_m hAs C.δ C.h0 C.hmono hB δ h0 hmono hDB hGB hsB ha
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hGo).isScDomain
  have hzero : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G (fun _ => (0 : ℂ)) :=
    (ncMap_isScSmooth_of (fun m _ => ⟨(0 : ℂ), by rw [ScBanach.const_toBase]⟩)
      fun m => contDiff_const).of_subset hGd (subset_univ _)
  -- the points of the two base families
  set f : (parDom V W) 0 → (parDom ℂ EA) 0 := fun s => ((0 : ℂ), x s) with hf
  set f' : (parDom V W) 0 → (parDom ℂ EB) 0 := fun s => ((0 : ℂ), x' s) with hf'
  have hfs : IsScSmooth (E := parDom V W) (F := parDom ℂ EA) G f := hzero.scPair hGd hx
  have hfs' : IsScSmooth (E := parDom V W) (F := parDom ℂ EB) G f' := hzero.scPair hGd hx'
  have hxc : ContinuousOn x G := hx.isSc1.isSc0.continuousOn_base
  have hxc' : ContinuousOn x' G := hx'.isSc1.isSc0.continuousOn_base
  have hev : ∀ᶠ s in 𝓝 s₀, s ∈ G ∧
      ((∀ y : S2, 2 * (1 / 4) ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a (ηA (x s)) y : S2) : E3)) ∧
        P1BvtBase a p1bxIdD (ηA (x s)) p1bxId (p1bxXi a (ηA (x s)))) ∧
      ((∀ y : S2, 2 * (1 / 4) ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a (ηB (x' s)) y : S2) : E3)) ∧
        P1BvtBase a p1bxIdD (ηB (x' s)) p1bxId (p1bxXi a (ηB (x' s)))) := by
    filter_upwards [hGo.mem_nhds hs₀,
      (hxc.continuousAt (hGo.mem_nhds hs₀)).eventually (hr a ha.1 har),
      (hxc'.continuousAt (hGo.mem_nhds hs₀)).eventually (hr' a ha.1 har)] with s h1 h2 h3
    exact ⟨h1, ⟨h2.1, h2.2.1⟩, ⟨h3.1, h3.2.1⟩⟩
  obtain ⟨G₀, hG₀s, hG₀o, hs₀'⟩ := _root_.mem_nhds_iff.1 hev
  have hG₀G : G₀ ⊆ G := fun s hs => (hG₀s hs).1
  have hd₀ : IsScDomain (parDom V W) G₀ := (relOpen_of_isOpen hG₀o).isScDomain
  obtain ⟨G₁, hG₁, hu₁, hs₁, hκ₁, R, hR, HR⟩ := p1bx7_exists_far hAs C.δ C.h0 C.hmono GS hG₀o hs₀'
    (m := fun s => m (f s)) (m' := fun s => m' (f' s))
    (IsScSmooth.comp hd₀ (isScDomain_univ _) hm.1 (hfs.of_subset hd₀ hG₀G) (mapsTo_univ _ _))
    (IsScSmooth.comp hd₀ (isScDomain_univ _) hm'.1 (hfs'.of_subset hd₀ hG₀G) (mapsTo_univ _ _))
    (ξ := fun s => p1bxXi a (ηA (x s))) (ξ' := fun s => p1bxXi a (ηB (x' s)))
    (fun s => (hm.2 (f s)).1) (fun s => (hm'.2 (f' s)).1)
    (fun s hs => (hm.2 (f s)).2 (hG₀s hs).2.1.1) (fun s hs => (hm'.2 (f' s)).2 (hG₀s hs).2.2.1)
    (hr a ha.1 har).self_of_nhds.2.2 (hr' a ha.1 har).self_of_nhds.2.2
    g hΩ hΛ hNf hD' (hκ.of_subset hd₀ hG₀G) hκ₀
  obtain ⟨G₂, hG₂, hu₂, NA, _, hNA, _, HA⟩ := p1bwt_local C hAs C.δ C.h0 C.hmono hA δ h0 hmono hD
    GS h1 hr ha.1 har haC hm 0
  obtain ⟨G₃, hG₃, hu₃, _, NB, _, hNB, HB⟩ := p1bwt_local C hAs C.δ C.h0 C.hmono hB δ h0 hmono hDB
    GS h1 hr' ha.1 har haC hm' 0
  have hfc : ContinuousOn f G := hfs.isSc1.isSc0.continuousOn_base
  have hfc' : ContinuousOn f' G := hfs'.isSc1.isSc0.continuousOn_base
  set G' : Set ((parDom V W) 0) := G₁ ∩ ((G₀ ∩ f ⁻¹' G₂) ∩ (G₀ ∩ f' ⁻¹' G₃)) with hG'
  have hG'o : IsOpen G' := hG₁.inter (((hfc.mono hG₀G).isOpen_inter_preimage hG₀o hG₂).inter
    ((hfc'.mono hG₀G).isOpen_inter_preimage hG₀o hG₃))
  have hd' : IsScDomain (parDom V W) G' := (relOpen_of_isOpen hG'o).isScDomain
  have hG'G : G' ⊆ G := fun s hs => hG₀G hs.2.1.1
  have hNA' : P1BvFib G' fun s => NA (f s) :=
    p1by_fib_pre hG'o hG₂ (hfs.of_subset hd' hG'G) (fun s hs => hs.2.1.2) hNA
  have hNB' : P1BvFib G' fun s => NB (f' s) :=
    p1by_fib_pre hG'o hG₃ (hfs'.of_subset hd' hG'G) (fun s hs => hs.2.2.2) hNB
  refine ⟨G', hG'o, ⟨hu₁, ⟨hs₀', hu₂⟩, hs₀', hu₃⟩, hG'G,
    fun s hs => hκ₁ hs.1, fun s => (NB (f' s)).comp ((R s).comp (NA (f s))),
    hNB'.comp hG'o ((hR.mono hG'o fun s hs => hs.1).comp hG'o hNA'),
    fun s hs hc F w hF hw => ?_⟩
  have H := (hG₀s hs.2.1.1).2.1.2
  have H' := (hG₀s hs.2.1.1).2.2.2
  have f1 := (HA (f s) hs.2.1.2 H).1 F w hF hw
  have hν : IsAntiOff jStd sphere3 ncMU (p1bvtNA H F) :=
    p1bvtNA_anti (π := p1bx6Par a) (l := fun _ => 1) H hF
  have h2 := p1bx7F_anti (g := g) (Ω := Ω) (D := D (κ s)) (ξ := p1bxXi a (ηA (x s)))
    (ξ' := p1bxXi a (ηB (x' s))) (hhol _ (hκ₁ hs.1)) H'.hS (fun y h0 => by
      rw [p1bx8_base_ex H, p1bx8_base_ex H']; exact hc y h0) hν
  have f2 := HR s hs.1 _ _ h2 f1
  have f3 := (HB (f' s) hs.2.2.2 H').2 _ _ h2 f2
  rw [p1bx8_NB H', p1bx8_mid H H' hc F] at f3
  exact f3

end Far

end GWMemoir
