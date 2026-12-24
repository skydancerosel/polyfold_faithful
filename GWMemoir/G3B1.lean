import GWMemoir.G3B0
import GWMemoir.G2D11
import GWMemoir.G2G1
import GWMemoir.Pull257Wit

/-!
# Smooth families of vectors in the fibre of the forms with a prescribed reading on the torus

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the class of families
of Theorem 2.50, pp. 51-52) and §3.6 (p. 96), at the self-node of `sphereNode`.

`X` is the fibre of the forms, with the levels `H^{2+m,δ_m}`, and `H_a(x) : S¹ × S¹ → E` the glued
coefficient `⊕̂_a f(x)` (`g1za_H`).  Let `κ_τ : S¹ × S¹ → ℝ` be a family of functions, jointly
smooth in the shape `τ` and the point.

* `g3b_retr`: a smooth map of a finite-dimensional space into a small ball, the identity near the
  centre.
* `g3b_coef`: the coefficient `m_R(s) κ_τ(π_σ(s + it))`, `R = Re σ - 2`, with the weight `m_R` of
  `GWMemoir.GwIsoIsoSec`; `g3b_coef_hyp`: near every `(σ₀, τ₀)` it agrees with a coefficient to
  which Theorem 5.1 applies.
* **`g3b_fam_exists`**: near `(σ₀, τ₀)` there is a family `T_{σ,τ} : E → X` of sc-operators in the
  class `IsScFam n` for all `n`, with `T_{σ,τ} y` in the hat core over `a` and
  `H_a(T_{σ,τ} y)(π_a ζ) = κ_τ(π_σ ζ) y` whenever `σ = τ(a) + m i`.  So for `y` depending smoothly
  on `(σ, τ)` the vectors `T_{σ,τ} y` depend sc-smoothly on `(σ, τ)`, on every level.
* `g3b_shift_smooth`: `t ↦ T_{p(t)} y(t) ∈ X¹` is sc-smooth for smooth `p, y`.
* **`g3b_tor_exists`**, **`g3b_node_exists`**: the vectors of `X_c` with `H_c = κ_τ y(τ)` depend
  sc-smoothly on `τ`, and the vectors of `X_a` with `H_a = κ_{τ(a)} y(a)` depend sc-smoothly on
  `a ≠ 0`, both with values in `X¹`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck GWMemoir.Comp51 GWMemoir.Reparam255 GWMemoir.Neck.Trans257

/-! ## 1. A smooth map into a ball, the identity near the centre -/

/-- **A smooth map `φ : P → B̄(p₀, r)`, the identity near `p₀`.** -/
theorem g3b_retr {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (p₀ : P) {r : ℝ} (hr : 0 < r) : ∃ φ : P → P, ContDiff ℝ ∞ φ ∧
      (∀ p ∈ Metric.ball p₀ (r / 2), φ p = p) ∧ ∀ p, φ p ∈ Metric.closedBall p₀ r := by
  let χ : ContDiffBump p₀ := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨fun p => p₀ + χ p • (p - p₀), ?_, fun p hp => ?_, fun p => ?_⟩
  · exact contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))
  · have : χ p = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)
    simp only [this, one_smul, add_sub_cancel]
  · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg χ.nonneg]
    by_cases h : dist p p₀ < r
    · rw [← dist_eq_norm]
      calc χ p * dist p p₀ ≤ 1 * dist p p₀ := by gcongr; exact χ.le_one
        _ ≤ r := by linarith
    · rw [χ.zero_of_le_dist (not_lt.1 h), zero_mul]
      exact hr.le

/-! ## 2. The coefficient -/

section Coef

/-- The coordinates of `ζ = s + it` on the torus of the shape `σ`. -/
def g3b_uv (σ : ℂ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1 / σ.re, x.2 - σ.im * (x.1 / σ.re))

lemma g3b_uv_mk (σ ζ : ℂ) : g1ya_mk (g3b_uv σ (ζ.re, ζ.im)) = g1ya_pi σ ζ := rfl

/-- **The coefficient** `m_R(s) K(τ, uv_σ(s, t))`, `R = Re σ - 2`. -/
def g3b_coef (β : ℝ → ℝ) (K : ℂ × ℝ × ℝ → ℝ) (z : (ℂ × ℂ) × (ℝ × ℝ)) : ℝ :=
  gwIsoIS_m β (z.1.1.re - 2) z.2.1 * K (z.1.2, g3b_uv z.1.1 z.2)

/-- The parameters `(σ, τ)` with `Re σ > 2` and `Re τ > 0`. -/
def g3b_B : Set (ℂ × ℂ) := {p | 2 < p.1.re ∧ 0 < p.2.re}

lemma g3b_isOpen_B : IsOpen g3b_B :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {K : ℂ × ℝ × ℝ → ℝ}
  (hK : ContDiffOn ℝ ∞ K {z | 0 < z.1.re})

include hβ hK in
lemma g3b_coef_smooth : ContDiffOn ℝ ∞ (g3b_coef β K) {z | z.1 ∈ g3b_B} := by
  have hs : ContDiff ℝ ∞ fun z : (ℂ × ℂ) × (ℝ × ℝ) => z.2.1 := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun z : (ℂ × ℂ) × (ℝ × ℝ) => z.2.2 := contDiff_snd.comp contDiff_snd
  have hσ : ContDiff ℝ ∞ fun z : (ℂ × ℂ) × (ℝ × ℝ) => z.1.1.re :=
    Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hσ' : ContDiff ℝ ∞ fun z : (ℂ × ℂ) × (ℝ × ℝ) => z.1.1.im :=
    Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hτ : ContDiff ℝ ∞ fun z : (ℂ × ℂ) × (ℝ × ℝ) => z.1.2 := contDiff_snd.comp contDiff_fst
  have hu : ContDiffOn ℝ ∞ (fun z : (ℂ × ℂ) × (ℝ × ℝ) => z.2.1 / z.1.1.re) {z | z.1 ∈ g3b_B} :=
    hs.contDiffOn.div hσ.contDiffOn fun z hz => by
      have : 2 < z.1.1.re := hz.1
      linarith
  refine ((gwIsoQR_contDiff_m hβ).comp ((hσ.sub contDiff_const).prodMk hs)).contDiffOn.mul ?_
  refine hK.comp (hτ.contDiffOn.prodMk (hu.prodMk
    (ht.contDiffOn.sub (hσ'.contDiffOn.mul hu)))) fun z hz => hz.2

/-- `ψ_p = id` satisfies the hypotheses of Theorem 5.1. -/
lemma g3b_id_hyp {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {b : P × (ℝ × ℝ) → ℝ}
    (hb : ContDiff ℝ ∞ b) (hper : ∀ p s t, b (p, (s, t + 1)) = b (p, (s, t)))
    (hbd : c51_Bdd (univ : Set P) b) :
    c51_Hyp (univ : Set P) b (fun z => z.2) where
  isOpen := isOpen_univ
  smooth_b := hb
  smooth_Ψ := contDiff_snd
  per_b := hper
  per_Ψ p s t := Prod.ext (add_zero _).symm rfl
  inj _ _ x y k h := ⟨k, h⟩
  bdd_b := hbd
  bdd_Ψ := by
    have e : (fun z : P × (ℝ × ℝ) => _root_.fderiv ℝ (fun z : P × (ℝ × ℝ) => z.2) z) =
        fun _ => ContinuousLinearMap.snd ℝ P (ℝ × ℝ) := funext fun z => fderiv_snd
    rw [e]
    exact c51_Bdd.const _ _
  det p₀ _ := ⟨1, one_pos, Eventually.of_forall fun p x => by
    have e : _root_.fderiv ℝ (fun y : ℝ × ℝ => y) x = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      fderiv_fun_id
    change 1 ≤ |(_root_.fderiv ℝ (fun y : ℝ × ℝ => y) x).det|
    rw [e, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one]⟩
  disp p₀ _ := ⟨0, Eventually.of_forall fun p x => by simp⟩

variable (hper : ∀ τ : ℂ, 0 < τ.re → ∀ u v : ℝ, K (τ, (u, v + 1)) = K (τ, (u, v)))

include hβ hK hper in
/-- **Near `(σ₀, τ₀)` the coefficient agrees with one to which Theorem 5.1 applies**, which
vanishes for `|s| > S`. -/
theorem g3b_coef_hyp {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ g3b_B) :
    ∃ (b : (ℂ × ℂ) × (ℝ × ℝ) → ℝ) (U : Set (ℂ × ℂ)) (S : ℝ), IsOpen U ∧ p₀ ∈ U ∧ U ⊆ g3b_B ∧
      0 ≤ S ∧ c51_Hyp (univ : Set (ℂ × ℂ)) b (fun z => z.2) ∧
      (∀ p x, S < |x.1| → b (p, x) = 0) ∧ ∀ p ∈ U, ∀ x, b (p, x) = g3b_coef β K (p, x) := by
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 g3b_isOpen_B p₀ hp₀
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := g3b_retr p₀ (r := r / 2) (by positivity)
  have hφB : ∀ p, φ p ∈ g3b_B := fun p =>
    hrB (Metric.closedBall_subset_ball (by linarith) (hφ2 p))
  set b : (ℂ × ℂ) × (ℝ × ℝ) → ℝ := fun z => g3b_coef β K (φ z.1, z.2) with hb
  have hbs : ContDiff ℝ ∞ b := by
    have := (g3b_coef_smooth hβ hK).comp_contDiff
      ((hφ.comp contDiff_fst).prodMk contDiff_snd : ContDiff ℝ ∞
        fun z : (ℂ × ℂ) × (ℝ × ℝ) => (φ z.1, z.2)) fun z => hφB z.1
    exact this
  have hbp : ∀ p s t, b (p, (s, t + 1)) = b (p, (s, t)) := fun p s t => by
    simp only [hb, g3b_coef, g3b_uv]
    rw [show t + 1 - (φ p).1.im * (s / (φ p).1.re) = t - (φ p).1.im * (s / (φ p).1.re) + 1 by ring,
      hper _ (hφB p).2]
  set S : ℝ := (p₀.1.re + r) / 2 + 2 with hS
  have hp1 : 2 < p₀.1.re := hp₀.1
  have hb0 : ∀ p x, S < |x.1| → b (p, x) = 0 := fun p x hx => by
    have h1 : |(φ p).1.re - p₀.1.re| ≤ r / 2 := by
      have h2 := mem_closedBall_iff_norm.1 (hφ2 p)
      rw [← Complex.sub_re]
      exact ((Complex.abs_re_le_norm _).trans (norm_fst_le (φ p - p₀))).trans h2
    have h3 := (abs_le.1 h1).2
    have h4 : 2 < (φ p).1.re := (hφB p).1
    simp only [hb, g3b_coef]
    rw [gwIsoQR_m_zero hβ (by linarith) (by linarith), zero_mul]
  refine ⟨b, Metric.ball p₀ (r / 2 / 2), S, Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity),
    (Metric.ball_subset_ball (by linarith)).trans hrB, by positivity,
    g3b_id_hyp hbs hbp (pull257_bdd univ hbs hbp hb0), hb0, fun p hp x => ?_⟩
  simp only [hb, hφ1 p hp]

end Coef

/-! ## 3. The family of vectors -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "nE" => Module.finrank ℝ E
local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "ZZ" => Zs δ h0 hmono 2

variable (E) in
/-- The constant readings `y ↦ (ζ ↦ y)`. -/
def g3b_cst : (ScBanach.const E) 0 →ₗ[ℝ] (ℂ → E) where
  toFun y _ := y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma g3b_cst_per : G1zaPer (g3b_cst E) where
  per _ _ _ := rfl
  lvl _ _ _ := sobInvAt_const sobInv_Lℂ _ _
  cont _ := continuous_id

include hβ in
/-- **Families of vectors with a prescribed reading.** -/
theorem g3b_fam_exists {K : ℂ × ℝ × ℝ → ℝ} (hK : ContDiffOn ℝ ∞ K {z | 0 < z.1.re})
    {κ : ℂ → G1yaT → ℝ} (hκ : ∀ τ : ℂ, 0 < τ.re → ∀ p, κ τ (g1ya_mk p) = K (τ, p))
    {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ g3b_B) :
    ∃ (U : Set (ℂ × ℂ)) (T : ℂ × ℂ → ScOperator (ScBanach.const E) XX), IsOpen U ∧ p₀ ∈ U ∧
      U ⊆ g3b_B ∧ (∀ n, IsScFam n (ℂ × ℂ) (ScBanach.const E) XX U T) ∧
      (∀ p ∈ U, ∀ y : E, g1za_f J F hS hF (T p 0 y) = g1za_spl
        (g1za_cut (gwIsoIS_m β (p.1.re - 2)) fun ζ => κ p.2 (g1ya_pi p.1 ζ) • y)) ∧
      ∀ p ∈ U, ∀ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (m : ℤ),
        p.1 = g1ya_shape a + (m : ℂ) * Complex.I → ∀ y : E,
        G1zaCore J F hS hF β a (T p 0 y) ∧
          ∀ ζ, g1za_H J F hS hF β ha0 ha (T p 0 y) (g1ya_pi (g1ya_shape a) ζ) =
            κ p.2 (g1ya_pi p.1 ζ) • y := by
  have hper : ∀ τ : ℂ, 0 < τ.re → ∀ u v : ℝ, K (τ, (u, v + 1)) = K (τ, (u, v)) := by
    intro τ hτ u v
    rw [← hκ τ hτ, ← hκ τ hτ]
    congr 1
    exact Prod.ext rfl (by simp [g1ya_mk])
  obtain ⟨b, U, S, hU, hp₀U, hUB, hS0, hb, hb0, hbU⟩ := g3b_coef_hyp hβ hK hper hp₀
  have hR : ∀ x, S + 1 ≤ |x| → gwIsoQ_rho S x = 0 := fun x hx => gwIsoQ_rho_zero hx
  set T : ℂ × ℂ → ScOperator (ScBanach.const E) XX :=
    g1za_fam J F hS hF δ h0 hmono (g3b_cst_per (E := E)) S (gwIsoQ_rho_contDiff S) hR
      (c51_core 2 δ h0 hmono b (fun z => z.2)) with hT
  have hread : ∀ p ∈ U, ∀ y : E, g1za_f J F hS hF (T p 0 y) = g1za_spl
      (g1za_cut (gwIsoIS_m β (p.1.re - 2)) fun ζ => κ p.2 (g1ya_pi p.1 ζ) • y) := by
    intro p hp y
    have h0 : g1za_f J F hS hF (T p 0 y) = g1za_spl (g1za_cut (gwIsoQ_rho S) fun ζ =>
        ∑ k, (b (p, (ζ.re, ζ.im)) * (gwIsoQ_rho S ζ.re * crd k y)) • Module.finBasis ℝ E k) := by
      refine g1za_fam_read J F hS hF δ h0 hmono (g3b_cst_per (E := E)) S
        (gwIsoQ_rho_contDiff S) hR
        (Φ := fun k x => b (p, x) * (gwIsoQ_rho S x.1 * crd k y)) (fun k => ?_) (fun k s t => ?_)
        fun k => ?_
      · exact ((rp255_contDiff_slice hb.smooth_b p).continuous).mul
          (((gwIsoQ_rho_contDiff S).continuous.comp continuous_fst).mul continuous_const)
      · simp only [hb.per_b]
      · have h1 := c51_coeFn_opH (hb.ok (mem_univ p))
          (g1za_In δ h0 hmono (g3b_cst_per (E := E)) S k 0 y)
        have h2 := g1za_In_ae δ h0 hmono (g3b_cst_per (E := E)) S k y
        refine h1.trans ?_
        filter_upwards [h2, ae_snd_mem] with x h3 h4
        have h5 : c51_bar (fun y : ℝ × ℝ => y) x = x := c51_w_of_mem ⟨mem_univ _, h4⟩
        rw [h5]
        exact congrArg _ h3
    rw [h0]
    congr 1
    funext ζ
    simp only [g1za_cut, mul_smul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, gwIsoQ_sum_crd, hbU p hp, g3b_coef]
    have e2 : κ p.2 (g1ya_pi p.1 ζ) = K (p.2, g3b_uv p.1 (ζ.re, ζ.im)) := by
      rw [← g3b_uv_mk, hκ _ (hUB hp).2]
    rw [e2]
    by_cases hz : |ζ.re| ≤ S
    · rw [gwIsoQ_rho_one hz]
      simp only [one_smul, mul_smul]
    · have h6 := hb0 p (ζ.re, ζ.im) (not_le.1 hz)
      rw [hbU p hp, g3b_coef] at h6
      simp only at h6
      rw [h6, zero_smul, smul_zero, ← mul_smul, h6, zero_smul]
  refine ⟨U, T, hU, hp₀U, hUB, fun n => ?_, hread, fun p hp a ha0 ha m hm y => ?_⟩
  · exact (g1za_fam_isScFam J F hS hF δ h0 hmono (g3b_cst_per (E := E)) S _ hR
      (c51_isScFam 2 δ h0 hmono n hb)).mono (subset_univ _)
  · have hlen := gwIsoT_P_L ha0 ha
    have hσre : p.1.re - 2 = glLength a := by
      have h1 : p.1.re = (gwIsoT_P a).L := by rw [hm]; simp [g1ya_shape]
      rw [h1, hlen]; ring
    have hr := hread p hp y
    rw [hσre] at hr
    have hinv : ∀ ζ d, gwIsoT_pi (gwIsoT_P a) d = 0 →
        κ p.2 (g1ya_pi p.1 (ζ + d)) • y = κ p.2 (g1ya_pi p.1 ζ) • y := fun ζ d hd => by
      have e : ∀ ζ, g1ya_pi p.1 ζ = g1ya_sl (g1ya_shear m) (gwIsoT_pi (gwIsoT_P a) ζ) := fun ζ => by
        rw [hm, ← g1ya_shear_pi, g1ya_pi_shape]
      simp only [e, map_add, hd, add_zero]
    obtain ⟨h1, h2⟩ := g1za_spl_lift J F hS hF hβ ha0 ha hinv hr
    exact ⟨h1, fun ζ => (g1za_H_pi J F hS hF ha0 ha _ ζ).trans (congrFun h2 ζ)⟩

/-! ## 4. Smooth curves of vectors in `X¹` -/

/-- **`t ↦ T_{p(t)} y(t) ∈ X¹` is sc-smooth** for smooth `p`, `y`. -/
theorem g3b_shift_smooth {X : ScBanach} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {T : ℂ × ℂ → ScOperator (ScBanach.const E) X}
    (hT : ∀ n, IsScFam n (ℂ × ℂ) (ScBanach.const E) X U T) {B : Set ℂ} (hB : IsOpen B)
    {p : ℂ → ℂ × ℂ} {y : ℂ → E} (hp : ContDiffOn ℝ ∞ p B) (hpU : MapsTo p B U)
    (hy : ContDiffOn ℝ ∞ y B) :
    IsScSmooth (E := ScBanach.const ℂ) (F := X.shift) B fun t => T (p t) 1 (y t) := by
  have h1 := (g1za_smooth_of_fam hU hT).shift (isScDomain_famDom hU)
  have h2 : IsScSmooth (E := (ScBanach.const (ℂ × ℂ)).prod (ScBanach.const E)) (F := X.shift)
      (famDom (ScBanach.const E) U) fun q => T q.1 1 q.2 := by
    refine h1.congr (isScDomain_famDom hU) fun q _ => ?_
    apply levelMap_eq_of_toBase_eq
    exact (T q.1).toBase_comm 1 q.2
  have hBd : IsScDomain (ScBanach.const ℂ) B := (relOpen_of_isOpen hB).isScDomain
  have h3 : IsScSmooth (E := ScBanach.const ℂ) (F := ScBanach.const (ℂ × ℂ)) B p :=
    IsScSmooth.of_contDiffOn_finiteDimensional hBd hp
  have h4 : IsScSmooth (E := ScBanach.const ℂ) (F := ScBanach.const E) B y :=
    IsScSmooth.of_contDiffOn_finiteDimensional hBd hy
  exact IsScSmooth.comp hBd (isScDomain_famDom hU) h2 (h3.scPair hBd h4) hpU

section Curves

variable {K : ℂ × ℝ × ℝ → ℝ} (hK : ContDiffOn ℝ ∞ K {z | 0 < z.1.re})
  {κ : ℂ → G1yaT → ℝ} (hκ : ∀ τ : ℂ, 0 < τ.re → ∀ p, κ τ (g1ya_mk p) = K (τ, p))

include hβ hK hκ in
/-- **On the torus with the fixed parameter `c`**: vectors of `X_c` with `H_c = κ_τ y(τ)`, sc-smooth
in `τ` with values in `X¹`. -/
theorem g3b_tor_exists {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 2) {τ₀ : ℂ} (hτ₀ : 0 < τ₀.re)
    {V : Set ℂ} (hV : V ∈ 𝓝 τ₀) :
    ∃ B : Set ℂ, IsOpen B ∧ τ₀ ∈ B ∧ B ⊆ V ∧ (∀ τ ∈ B, 0 < τ.re) ∧
      ∀ y : ℂ → E, ContDiffOn ℝ ∞ y V → ∃ W : ℂ → (XX).shift 0,
        IsScSmooth (E := ScBanach.const ℂ) (F := (XX).shift) B W ∧ ∀ τ ∈ B,
          G1zaCore J F hS hF β c ((XX).toBase 1 (W τ)) ∧
            g1za_H J F hS hF β hc0 hc ((XX).toBase 1 (W τ)) = fun t => κ τ t • y τ := by
  have hp₀ : (g1ya_shape c, τ₀) ∈ g3b_B := ⟨by
    change 2 < (gwIsoT_P c).L
    rw [gwIsoT_P_L hc0 hc]; linarith [four_lt_glLength hc0 hc], hτ₀⟩
  obtain ⟨U, T, hU, hp₀U, hUB, hT, -, h⟩ := g3b_fam_exists J F (h0 := h0) (hmono := hmono)
    hS hF hβ hK hκ hp₀
  have hP : Continuous fun τ : ℂ => (g1ya_shape c, τ) := continuous_const.prodMk continuous_id
  refine ⟨(fun τ => (g1ya_shape c, τ)) ⁻¹' U ∩ interior V, (hU.preimage hP).inter isOpen_interior,
    ⟨hp₀U, mem_interior_iff_mem_nhds.2 hV⟩, inter_subset_right.trans interior_subset,
    fun τ hτ => (hUB hτ.1).2, fun y hy => ⟨fun τ => T (g1ya_shape c, τ) 1 (y τ), ?_, ?_⟩⟩
  · exact g3b_shift_smooth hU hT ((hU.preimage hP).inter isOpen_interior)
      (contDiffOn_const.prodMk contDiffOn_id) (fun τ hτ => hτ.1)
      (hy.mono (inter_subset_right.trans interior_subset))
  · intro τ hτ
    have e : (XX).toBase 1 (T (g1ya_shape c, τ) 1 (y τ)) = T (g1ya_shape c, τ) 0 (y τ) :=
      (T (g1ya_shape c, τ)).toBase_comm 1 (y τ)
    obtain ⟨h1, h2⟩ := h _ hτ.1 c hc0 hc 0 (by simp) (y τ)
    rw [e]
    refine ⟨h1, funext fun t => ?_⟩
    obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective (gwIsoT_P c) t
    exact h2 ζ

include hβ hK hκ in
/-- **Over the gluing parameters `a ≠ 0`**: vectors of `X_a` with `H_a(π_a ζ) = κ_t(π_t ζ) y(a)`,
`t = τ(a) + m i` the smooth branch of the shape near `a₀`, sc-smooth in `a` with values in
`X¹`. -/
theorem g3b_node_exists {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) {V : Set ℂ}
    (hV : V ∈ 𝓝 a₀) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ V ∧ B ⊆ gwIsoPa_W a₀ ∧
      ∀ y : ℂ → E, ContDiffOn ℝ ∞ y V → ∃ W : ℂ → (XX).shift 0,
        IsScSmooth (E := ScBanach.const ℂ) (F := (XX).shift) B W ∧
        ∀ a ∈ B, ∀ (h : a ≠ 0) (h' : ‖a‖ < 1 / 2),
          G1zaCore J F hS hF β a ((XX).toBase 1 (W a)) ∧ ∀ ζ,
            g1za_H J F hS hF β h h' ((XX).toBase 1 (W a)) (g1ya_pi (g1ya_shape a) ζ) =
              κ (g1ya_tau a₀ a) (g1ya_pi (g1ya_tau a₀ a) ζ) • y a := by
  have hW0 := gwIsoPa_mem_W ha0 ha
  have hp₀ : (g1ya_tau a₀ a₀, g1ya_tau a₀ a₀) ∈ g3b_B := by
    have h1 : (g1ya_tau a₀ a₀).re = glLength a₀ + 2 := by
      rw [g1ya_tau_re ha0 ha ha0 ha, gwIsoT_P_L ha0 ha]
    have h2 := four_lt_glLength ha0 ha
    exact ⟨by change 2 < (g1ya_tau a₀ a₀).re; linarith,
      by change 0 < (g1ya_tau a₀ a₀).re; linarith⟩
  obtain ⟨U, T, hU, hp₀U, hUB, hT, -, h⟩ := g3b_fam_exists J F (h0 := h0) (hmono := hmono)
    hS hF hβ hK hκ hp₀
  have hτ : ContDiffOn ℝ ∞ (g1ya_tau a₀) (gwIsoPa_W a₀) :=
    contDiffOn_const.add ((gwIsoPa_shape_contDiffOn a₀).mono fun a ha => ha.1)
  have hP : ContDiffOn ℝ ∞ (fun a => (g1ya_tau a₀ a, g1ya_tau a₀ a)) (gwIsoPa_W a₀) :=
    hτ.prodMk hτ
  have hB : IsOpen (gwIsoPa_W a₀ ∩ (fun a => (g1ya_tau a₀ a, g1ya_tau a₀ a)) ⁻¹' U) :=
    hP.continuousOn.isOpen_inter_preimage (gwIsoPa_isOpen_W a₀) hU
  refine ⟨_, hB.inter isOpen_interior, ⟨⟨hW0, hp₀U⟩, mem_interior_iff_mem_nhds.2 hV⟩,
    inter_subset_right.trans interior_subset, fun a h => h.1.1,
    fun y hy => ⟨fun a => T (g1ya_tau a₀ a, g1ya_tau a₀ a) 1 (y a), ?_, ?_⟩⟩
  · exact g3b_shift_smooth hU hT (hB.inter isOpen_interior) (hP.mono fun a h => h.1.1)
      (fun a h => h.1.2) (hy.mono (inter_subset_right.trans interior_subset))
  · intro a haB h1 h2
    have e : (XX).toBase 1 (T (g1ya_tau a₀ a, g1ya_tau a₀ a) 1 (y a)) =
        T (g1ya_tau a₀ a, g1ya_tau a₀ a) 0 (y a) :=
      (T (g1ya_tau a₀ a, g1ya_tau a₀ a)).toBase_comm 1 (y a)
    obtain ⟨m, hm⟩ := g1ya_tau_eq ha0 ha h1 h2
    rw [e]
    exact h _ haB.1.2 a h1 h2 m hm (y a)

end Curves

end Fam

end GWMemoir
