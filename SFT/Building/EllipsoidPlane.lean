import SFT.EllipsoidOrbits
import SFT.Building.ConvergesMaps

/-!
# Holomorphic maps into the symplectization of the ellipsoid

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.1.4 and §18.2, for the contact form of `SFT.Ellipsoid` on `S³` with weights `1` and `b ≥ 1`.

The map `(a, q) ↦ (e^a z₁, e^{ba} z₂)` is a diffeomorphism `ℝ × S³ → ℂ² ∖ 0`, and it carries `J̃` to the multiplication by `i`.  Hence a holomorphic map into `ℂ² ∖ 0` gives a `J̃`-holomorphic map into `ℝ × S³`.

* `lev b z`: the number `a` with `e^{-2a} |z₁|² + e^{-2ba} |z₂|² = 1`; `lev_eq_iff`, `contDiffAt_lev`.
* `sph b z = (e^{-a} z₁, e^{-ba} z₂)`, a point of `S³`; `contMDiffAt_sph`.
* `lev_scale`, `sph_scale`: `(e^τ z₁, e^{bτ} z₂)` has the level `a + τ` and the same point of `S³`.
* **`cylHol_ell`**: if `F` is a holomorphic map of a surface to `ℂ²` and `F y ≠ 0`, then `(lev ∘ F, sph ∘ F)` is `J̃`-holomorphic at `y`.
* `circ2`, `circOrb2`, `isReebOrbit_circle2`: the orbit `{z₁ = 0}` with its coverings; the period is `2πk/b`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

namespace Ellipsoid

variable {b : ℝ}

/-! ## 1. The level -/

/-- `ℂ² = ℝ⁴`. -/
def vec : ℂ × ℂ →L[ℝ] R4 :=
  ((EuclideanSpace.equiv (Fin (3 + 1)) ℝ).symm : (Fin (3 + 1) → ℝ) →L[ℝ] R4).comp (ContinuousLinearMap.pi
    ![Complex.reCLM.comp (.fst ℝ ℂ ℂ), Complex.imCLM.comp (.fst ℝ ℂ ℂ), Complex.reCLM.comp (.snd ℝ ℂ ℂ), Complex.imCLM.comp (.snd ℝ ℂ ℂ)])

@[simp] theorem vec_0 (z : ℂ × ℂ) : vec z 0 = z.1.re := rfl
@[simp] theorem vec_1 (z : ℂ × ℂ) : vec z 1 = z.1.im := rfl
@[simp] theorem vec_2 (z : ℂ × ℂ) : vec z 2 = z.2.re := rfl
@[simp] theorem vec_3 (z : ℂ × ℂ) : vec z 3 = z.2.im := rfl

/-- `e^{-2a} |z₁|² + e^{-2ba} |z₂|²`. -/
def levF (b : ℝ) (p : (ℂ × ℂ) × ℝ) : ℝ := Real.exp (-2 * p.2) * Complex.normSq p.1.1 + Real.exp (-2 * b * p.2) * Complex.normSq p.1.2

theorem normSq_pos_of_ne {z : ℂ × ℂ} (hz : z ≠ 0) : 0 < Complex.normSq z.1 ∨ 0 < Complex.normSq z.2 := by
  by_contra h
  rw [not_or, Complex.normSq_pos, Complex.normSq_pos, not_not, not_not] at h
  exact hz (Prod.ext h.1 h.2)

theorem strictAnti_levF (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) : StrictAnti fun a => levF b (z, a) := fun s t hst => by
  have h1 : Real.exp (-2 * t) < Real.exp (-2 * s) := Real.exp_lt_exp.2 (by linarith)
  have h2 : Real.exp (-2 * b * t) < Real.exp (-2 * b * s) := Real.exp_lt_exp.2 (by nlinarith)
  have n1 := Complex.normSq_nonneg z.1
  have n2 := Complex.normSq_nonneg z.2
  simp only [levF]
  rcases normSq_pos_of_ne hz with h | h <;> nlinarith

theorem exists_lev (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) : ∃ a, levF b (z, a) = 1 := by
  have hc : Continuous fun a => levF b (z, a) := by unfold levF; fun_prop
  have n1 := Complex.normSq_nonneg z.1
  have n2 := Complex.normSq_nonneg z.2
  have hexp : ∀ x : ℝ, x + 1 ≤ Real.exp x := Real.add_one_le_exp
  refine mem_range_of_exists_le_of_exists_ge hc ?_ ?_
  · set N := Complex.normSq z.1 + Complex.normSq z.2
    refine ⟨N, ?_⟩
    have hN : 0 ≤ N := add_nonneg n1 n2
    have h1 : Real.exp (-2 * b * N) ≤ Real.exp (-2 * N) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (-2 * N) * N ≤ 1 := by
      have h3 : N ≤ Real.exp (2 * N) := by linarith [hexp (2 * N)]
      calc Real.exp (-2 * N) * N ≤ Real.exp (-2 * N) * Real.exp (2 * N) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    calc levF b (z, N) ≤ Real.exp (-2 * N) * Complex.normSq z.1 + Real.exp (-2 * N) * Complex.normSq z.2 := by
          simp only [levF]; gcongr
      _ = Real.exp (-2 * N) * N := by ring
      _ ≤ 1 := h2
  · have key : ∀ c r : ℝ, 1 ≤ c → 0 < r → 1 ≤ Real.exp (-2 * c * -r⁻¹) * r := fun c r hc hr => by
      have h1 : r⁻¹ ≤ Real.exp (-2 * c * -r⁻¹) := by
        have h2 : 0 < r⁻¹ := inv_pos.2 hr
        nlinarith [hexp (-2 * c * -r⁻¹)]
      calc 1 = r⁻¹ * r := (inv_mul_cancel₀ hr.ne').symm
        _ ≤ _ := by gcongr
    rcases normSq_pos_of_ne hz with h | h
    · refine ⟨-(Complex.normSq z.1)⁻¹, ?_⟩
      have h1 := key 1 _ le_rfl h
      have h2 : 0 ≤ Real.exp (-2 * b * -(Complex.normSq z.1)⁻¹) * Complex.normSq z.2 := by positivity
      simp only [levF]; rw [mul_one] at h1; linarith
    · refine ⟨-(Complex.normSq z.2)⁻¹, ?_⟩
      have h1 := key b _ hb h
      have h2 : 0 ≤ Real.exp (-2 * -(Complex.normSq z.2)⁻¹) * Complex.normSq z.1 := by positivity
      simp only [levF]; linarith

open Classical in
/-- **The level `a` of the point `z = (e^a u₁, e^{ba} u₂)`**, `|u| = 1`; it is `0` for `z = 0`. -/
def lev (b : ℝ) (z : ℂ × ℂ) : ℝ := if h : ∃ a, levF b (z, a) = 1 then h.choose else 0

theorem levF_lev (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) : levF b (z, lev b z) = 1 := by
  rw [lev, dif_pos (exists_lev hb hz)]; exact (exists_lev hb hz).choose_spec

theorem lev_eq_iff (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) {a : ℝ} : lev b z = a ↔ levF b (z, a) = 1 :=
  ⟨fun h => h ▸ levF_lev hb hz, fun h => (strictAnti_levF hb hz).injective ((levF_lev hb hz).trans h.symm)⟩

/-- **The level is smooth.** -/
theorem contDiffAt_lev (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (lev b) z := by
  have hs : ContDiff ℝ ∞ (levF b) := by
    have e : levF b = fun p => Real.exp (-2 * p.2) * (p.1.1.re * p.1.1.re + p.1.1.im * p.1.1.im) + Real.exp (-2 * b * p.2) * (p.1.2.re * p.1.2.re + p.1.2.im * p.1.2.im) := by
      funext p; simp only [levF, Complex.normSq_apply]
    have h1 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.1.re := Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.1.im := Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
    have h3 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.2.re := Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
    have h4 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.2.im := Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
    rw [e]; fun_prop
  set a := lev b z with ha
  have hF := levF_lev hb hz
  have hd : HasDerivAt (fun t => levF b (z, t)) (-2 * Real.exp (-2 * a) * Complex.normSq z.1 + -2 * b * Real.exp (-2 * b * a) * Complex.normSq z.2) a := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * a)) a := by
      simpa [mul_comm] using ((hasDerivAt_id a).const_mul (-2)).exp
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-2 * b * t)) (-2 * b * Real.exp (-2 * b * a)) a := by
      simpa [mul_comm] using ((hasDerivAt_id a).const_mul (-2 * b)).exp
    exact (h1.mul_const (Complex.normSq z.1)).add (h2.mul_const (Complex.normSq z.2))
  have hd0 : -2 * Real.exp (-2 * a) * Complex.normSq z.1 + -2 * b * Real.exp (-2 * b * a) * Complex.normSq z.2 ≠ 0 := by
    simp only [levF, ← ha] at hF
    have : 0 ≤ Real.exp (-2 * b * a) * Complex.normSq z.2 := mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)
    nlinarith
  have hi : (fderiv ℝ (levF b) (z, a) ∘L .inr ℝ (ℂ × ℂ) ℝ).IsInvertible := by
    have h1 : HasFDerivAt (fun t => levF b (z, t)) (fderiv ℝ (levF b) (z, a) ∘L .inr ℝ (ℂ × ℂ) ℝ) a :=
      (hs.differentiable (by simp) (z, a)).hasFDerivAt.comp a (hasFDerivAt_prodMk_right z a)
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd0), ?_⟩
    rw [h1.unique hd.hasFDerivAt]
    ext; simp
  have hA : ContDiffAt ℝ ∞ (levF b) (z, a) := hs.contDiffAt
  refine (hA.contDiffAt_implicitFunction (by simp) hi).congr_of_eventuallyEq ?_
  filter_upwards [hA.eventually_apply_implicitFunction (by simp) hi, isOpen_ne.mem_nhds hz] with x hx hx0
  exact (lev_eq_iff hb hx0).2 (hx.trans hF)

/-! ## 2. The point of the sphere -/

/-- `(e^a z₁, e^{ba} z₂)`. -/
def scl (b a : ℝ) : R4 →L[ℝ] R4 := Real.exp a • P1 + Real.exp (b * a) • P2

/-- `(z₁, b z₂)`. -/
def Dv (b : ℝ) : R4 →L[ℝ] R4 := P1 + b • P2

theorem scl_vec_mem (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) : scl b (-lev b z) (vec z) ∈ sphere (0 : R4) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h1 := levF_lev hb hz
  have h2 : ⟪scl b (-lev b z) (vec z), scl b (-lev b z) (vec z)⟫ = 1 := by
    rw [← h1, inner4]
    simp only [levF, Complex.normSq_apply]
    rw [show -2 * lev b z = -lev b z + -lev b z by ring, show -2 * b * lev b z = b * -lev b z + b * -lev b z by ring, Real.exp_add, Real.exp_add]
    simp [scl, P1, P2, co_apply]; ring
  rw [real_inner_self_eq_norm_sq] at h2
  nlinarith [norm_nonneg (scl b (-lev b z) (vec z))]

open Classical in
/-- **The point `(e^{-a} z₁, e^{-ba} z₂)` of `S³`**, where `a` is the level of `z ≠ 0`. -/
def sph (b : ℝ) (z : ℂ × ℂ) : S3 := if h : scl b (-lev b z) (vec z) ∈ sphere (0 : R4) 1 then ⟨_, h⟩ else pt

theorem incl_sph (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) : incl (sph b z) = scl b (-lev b z) (vec z) := by
  rw [sph, dif_pos (scl_vec_mem hb hz)]; rfl

theorem incl_inj {q q' : S3} (h : incl q = incl q') : q = q' := Subtype.ext h

theorem contDiffAt_scl (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun z => scl b (-lev b z) (vec z)) z := by
  have h1 := contDiffAt_lev hb hz
  have h2 : ContDiffAt ℝ ∞ (fun z => vec z) z := vec.contDiff.contDiffAt
  exact ((h1.neg.exp).smul (P1.contDiff.contDiffAt.comp z h2)).add (((contDiffAt_const.mul h1.neg).exp).smul (P2.contDiff.contDiffAt.comp z h2))

/-- **`z ↦ u` is smooth.** -/
theorem contMDiffAt_sph (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, R3) ∞ (sph b) z := by
  let U : TopologicalSpace.Opens (ℂ × ℂ) := ⟨{z | z ≠ 0}, isOpen_ne⟩
  have h1 : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, R4) ∞ fun x : U => scl b (-lev b x.1) (vec x.1) := fun x =>
    contMDiffAt_subtype_iff.2 (contDiffAt_scl hb x.2).contMDiffAt
  have h2 := ContMDiff.codRestrict_sphere (E := R4) (n := 3) h1 fun x => scl_vec_mem hb x.2
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨z, hz⟩)).1 ((h2 ⟨z, hz⟩).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_))
  exact incl_inj (incl_sph hb x.2)

/-! ## 3. The flow of the levels -/

theorem scale_ne_zero {z : ℂ × ℂ} (hz : z ≠ 0) (τ : ℝ) : ((Real.exp τ : ℂ) * z.1, (Real.exp (b * τ) : ℂ) * z.2) ≠ (0 : ℂ × ℂ) := fun h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have e : ∀ x : ℝ, (Real.exp x : ℂ) ≠ 0 := fun x => by exact_mod_cast (Real.exp_pos x).ne'
  exact hz (Prod.ext ((mul_eq_zero.1 h1).resolve_left (e _)) ((mul_eq_zero.1 h2).resolve_left (e _)))

theorem lev_scale (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) (τ : ℝ) : lev b ((Real.exp τ : ℂ) * z.1, (Real.exp (b * τ) : ℂ) * z.2) = lev b z + τ := by
  rw [lev_eq_iff hb (scale_ne_zero hz τ), ← levF_lev hb hz]
  simp only [levF, Complex.normSq_mul, Complex.normSq_ofReal, ← mul_assoc, ← Real.exp_add]
  congr 3 <;> ring_nf

theorem sph_scale (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) (τ : ℝ) : sph b ((Real.exp τ : ℂ) * z.1, (Real.exp (b * τ) : ℂ) * z.2) = sph b z := by
  refine incl_inj ?_
  rw [incl_sph hb (scale_ne_zero hz τ), incl_sph hb hz, lev_scale hb hz]
  have e1 : Real.exp (-(lev b z + τ)) * Real.exp τ = Real.exp (-lev b z) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (b * -(lev b z + τ)) * Real.exp (b * τ) = Real.exp (b * -lev b z) := by rw [← Real.exp_add]; congr 1; ring
  generalize -(lev b z + τ) = s at e1 e2 ⊢
  generalize -lev b z = t at e1 e2 ⊢
  refine ext4 ?_ ?_ ?_ ?_ <;> simp [scl, P1, P2, co_apply, -Complex.ofReal_exp] <;> rw [← mul_assoc] <;> first | rw [e1] | rw [e2]

/-! ## 4. The structure -/

theorem inner_Dv_pos (hb : 1 ≤ b) (q : S3) : 0 < ⟪incl q, Dv b (incl q)⟫ := by
  have h := sq_sum q
  rw [inner4]
  simp only [Dv, P1, P2, _root_.add_apply, _root_.smul_apply, PiLp.add_apply, PiLp.smul_apply, mk4_0, mk4_1, mk4_2, mk4_3, co_apply, _root_.zero_apply, smul_eq_mul]
  nlinarith [mul_nonneg (sub_nonneg.2 hb) (add_nonneg (sq_nonneg (incl q 2)) (sq_nonneg (incl q 3)))]

/-- The differential of `(a, q) ↦ (e^a z₁, e^{ba} z₂)`, up to the factor `(e^a, e^{ba})`. -/
theorem Dv_inc_injective (hb : 1 ≤ b) (q : S3) {x y : ℝ × R3} (h : x.1 • Dv b (incl q) + inc q x.2 = y.1 • Dv b (incl q) + inc q y.2) : x = y := by
  have h1 := congrArg (fun w => ⟪incl q, w⟫) h
  simp only [inner_add_right, inner_smul_right, inner_inc, add_zero] at h1
  have h2 := mul_right_cancel₀ (inner_Dv_pos hb q).ne' h1
  refine Prod.ext h2 (inc_injective q ?_)
  rw [h2] at h
  exact add_left_cancel h

theorem inc_Jell (hb : 1 ≤ b) (q : S3) {v : R3} (hv : v ∈ (ellSH hb).xi q) : inc q (Jell b q v) = Iv (inc q v) := by
  rw [xi_frame hb q hv, Jell_comb hb, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, inc_Ff, inc_Gf]
  refine ext4 ?_ ?_ ?_ ?_ <;> simp [Iv, Fv, Gv, co_apply] <;> ring

/-- **`J̃` is the multiplication by `i`.** -/
theorem Dv_inc_Jtilde (hb : 1 ≤ b) (q : S3) (x : ℝ × R3) :
    ((ellCJ hb).Jtilde q x).1 • Dv b (incl q) + inc q ((ellCJ hb).Jtilde q x).2 = Iv (x.1 • Dv b (incl q) + inc q x.2) := by
  obtain ⟨h, v⟩ := x
  have hv : v = (ellSH hb).lam q ![v] • (ellSH hb).reeb q + (v - (ellSH hb).lam q ![v] • (ellSH hb).reeb q) := by abel
  have hΔ := (ellSH hb).sub_mem_xi q v
  set k := (ellSH hb).lam q ![v]
  set Δ := v - k • (ellSH hb).reeb q
  rw [hv, (ellCJ hb).Jtilde_eq q h k hΔ]
  change -k • Dv b (incl q) + inc q (h • (ellSH hb).reeb q + Jell b q Δ) = Iv (h • Dv b (incl q) + inc q (k • (ellSH hb).reeb q + Δ))
  rw [map_add, map_add, map_smul, map_smul, inc_reeb, inc_Jell hb q hΔ, map_add, map_add, map_smul, map_smul]
  have e1 : Iv (Dv b (incl q)) = Rv b (incl q) := by refine ext4 ?_ ?_ ?_ ?_ <;> simp [Iv, Dv, Rv, P1, P2, co_apply]
  have e2 : Iv (Rv b (incl q)) = -Dv b (incl q) := by refine ext4 ?_ ?_ ?_ ?_ <;> simp [Iv, Dv, Rv, P1, P2, co_apply]
  rw [e1, inc_reeb, e2]; module

theorem hasFDerivAt_lev (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) : HasFDerivAt (lev b) (fderiv ℝ (lev b) z) z :=
  ((contDiffAt_lev hb hz).differentiableAt (by simp)).hasFDerivAt

/-- The derivatives of the level and of the point of `S³` determine the vector. -/
theorem Dv_inc_deriv (hb : 1 ≤ b) {z : ℂ × ℂ} (hz : z ≠ 0) {T : ℂ × ℂ →L[ℝ] R3} (hT : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, R3) (sph b) z T) (x : ℂ × ℂ) :
    fderiv ℝ (lev b) z x • Dv b (incl (sph b z)) + inc (sph b z) (T x) = scl b (-lev b z) (vec x) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, R4) (fun z => incl (sph b z)) z ((inc (sph b z)).comp T : ℂ × ℂ →L[ℝ] R4) :=
    HasMFDerivAt.comp z (hasMFDerivAt_incl _) hT
  have h2 : HasFDerivAt (fun z => scl b (-lev b z) (vec z)) ((inc (sph b z)).comp T : ℂ × ℂ →L[ℝ] R4) z :=
    (hasMFDerivAt_iff_hasFDerivAt.1 h1).congr_of_eventuallyEq (by filter_upwards [(isOpen_ne (x := (0 : ℂ × ℂ))).mem_nhds hz] with y hy using (incl_sph hb hy).symm)
  have hl := hasFDerivAt_lev hb hz
  have h3 := (hl.neg.exp.smul ((P1.comp vec).hasFDerivAt (x := z))).add ((hl.neg.const_mul b).exp.smul ((P2.comp vec).hasFDerivAt (x := z)))
  have h4 : inc (sph b z) (T x) = _ := DFunLike.congr_fun (h2.unique h3) x
  rw [h4, incl_sph hb hz]
  refine ext4 ?_ ?_ ?_ ?_ <;> simp [scl, Dv, P1, P2, co_apply] <;> ring

/-- **Holomorphic maps into `ℂ² ∖ 0` give holomorphic maps into `ℝ × S³`.** -/
theorem cylHol_ell (hb : 1 ≤ b) {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {F : M → ℂ × ℂ} {y : M}
    (hF : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ × ℂ) ∞ F y) (h0 : F y ≠ 0)
    {L : E2 →L[ℝ] ℂ × ℂ} (hF' : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ × ℂ) F y L) (hh : ∀ v : E2, L (k.J y v) = Complex.I • L v) :
    CylHol (ellCJ hb).Jtilde k (fun y => lev b (F y)) (fun y => sph b (F y)) y := by
  have ha := (contDiffAt_lev hb h0).contMDiffAt
  have hu := contMDiffAt_sph hb h0
  refine ⟨ha.comp y hF, hu.comp y hF, fun v => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ × ℂ →L[ℝ] R3, T = mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, R3) (sph b) (F y) := ⟨_, rfl⟩
  have hT' : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, R3) (sph b) (F y) T := hT ▸ (hu.mdifferentiableAt (by simp)).hasMFDerivAt
  have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun y => lev b (F y)) y = (fderiv ℝ (lev b) (F y)).comp L := ((hasFDerivAt_lev hb h0).hasMFDerivAt.comp y hF').mfderiv
  have e2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) (fun y => sph b (F y)) y = T.comp L := (hT'.comp y hF').mfderiv
  have e : ∀ v, tmapM (E := R3) (fun y => lev b (F y)) (fun y => sph b (F y)) y v = (fderiv ℝ (lev b) (F y) (L v), T (L v)) := fun v => by
    rw [tmapM, e1, e2]; rfl
  rw [e, e, hh]
  refine Dv_inc_injective hb (sph b (F y)) ?_
  rw [Dv_inc_Jtilde, Dv_inc_deriv hb h0 hT', Dv_inc_deriv hb h0 hT']
  refine ext4 ?_ ?_ ?_ ?_ <;> simp [scl, Iv, P1, P2, co_apply]

/-! ## 5. The orbit `{z₁ = 0}` -/

/-- The point `(0, 1)`. -/
def pt2 : S3 := ⟨EuclideanSpace.single 2 1, by simp⟩

theorem incl_fw_pt2 (t : ℝ) : incl (fw b t pt2) = vec (0, Complex.exp (b * t * Complex.I)) := by
  have h0 : incl pt2 0 = 0 := by simp [incl, pt2]
  have h1 : incl pt2 1 = 0 := by simp [incl, pt2]
  have h2 : incl pt2 2 = 1 := by simp [incl, pt2]
  have h3 : incl pt2 3 = 0 := by simp [incl, pt2]
  rw [← Complex.ofReal_mul]
  refine ext4 ?_ ?_ ?_ ?_ <;> rw [incl_fw]
  · rw [rot_0, h0, h1]; simp
  · rw [rot_1, h0, h1]; simp
  · rw [rot_2, h2, h3, vec_2, Complex.exp_ofReal_mul_I_re]; ring
  · rw [rot_3, h2, h3, vec_3, Complex.exp_ofReal_mul_I_im]; ring

theorem fw_pt2_eq (s t : ℝ) : fw b s pt2 = fw b t pt2 ↔ ∃ k : ℤ, b * s = b * t + k * (2 * Real.pi) := by
  have e : fw b s pt2 = fw b t pt2 ↔ Complex.exp (b * s * Complex.I) = Complex.exp (b * t * Complex.I) := by
    refine ⟨fun h => ?_, fun h => incl_inj (by rw [incl_fw_pt2, incl_fw_pt2, h])⟩
    have h1 := congrArg incl h
    rw [incl_fw_pt2, incl_fw_pt2] at h1
    exact Complex.ext (congrArg (fun x : R4 => x 2) h1) (congrArg (fun x : R4 => x 3) h1)
  rw [e, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  rw [show (b * t * Complex.I + k * (2 * Real.pi * Complex.I) : ℂ) = (b * t + k * (2 * Real.pi)) * Complex.I by ring, mul_left_inj' Complex.I_ne_zero]
  exact_mod_cast Iff.rfl

/-- The loop `t ↦ (0, e^{2πit})`. -/
def circ2 (hb : 1 ≤ b) : S¹ → S3 := Function.Periodic.lift (f := fun t : ℝ => fw b (2 * Real.pi / b * t) pt2) (c := 1) fun t =>
  (fw_pt2_eq _ _).2 ⟨1, by have : b ≠ 0 := by linarith
                           push_cast; field_simp⟩

theorem circ2_coe (hb : 1 ≤ b) (t : ℝ) : circ2 hb (t : S¹) = fw b (2 * Real.pi / b * t) pt2 := rfl

theorem incl_circ2 (hb : 1 ≤ b) (t : ℝ) : incl (circ2 hb (t : S¹)) = vec (0, Complex.exp (2 * Real.pi * t * Complex.I)) := by
  rw [circ2_coe, incl_fw_pt2]
  have : (b : ℂ) ≠ 0 := by exact_mod_cast (by linarith : b ≠ 0)
  congr 4
  push_cast; field_simp

theorem contMDiff_circ2 (hb : 1 ≤ b) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ fun s : ℝ => circ2 hb (s : S¹) :=
  (contMDiff_curve pt2).comp (contDiff_const.mul contDiff_id).contMDiff

theorem solvesReeb_circ2 (hb : 1 ≤ b) : SolvesReeb (ellSH hb) (circ2 hb) (2 * Real.pi / b) := fun t _ => by
  have h1 : HasDerivAt (fun s : ℝ => incl (circ2 hb (s : S¹))) ((2 * Real.pi / b) • Rv b (rot b (2 * Real.pi / b * t) (incl pt2))) t := by
    have h2 : HasDerivAt (fun s : ℝ => 2 * Real.pi / b * s) (2 * Real.pi / b) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi / b)
    exact HasDerivAt.scomp t (hasDerivAt_rot (b := b) (2 * Real.pi / b * t) (incl pt2)) h2
  refine (hasMFDerivAt_curve ((contMDiff_circ2 hb).mdifferentiableAt (by simp)) h1 ?_).hasMFDerivWithinAt
  rw [map_smul, inc_reeb hb]; rfl

theorem isEmbeddedLoop_circ2 (hb : 1 ≤ b) : IsEmbeddedLoop R3 (circ2 hb) where
  smooth := contMDiff_circ2 hb
  inj := fun s t h => by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨k, hk⟩ := (fw_pt2_eq _ _).1 h
    have hk' : s = t + k := by
      have hb0 : b ≠ 0 := by linarith
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      apply mul_left_cancel₀ hpi
      have h3 : ∀ x : ℝ, b * (2 * Real.pi / b * x) = 2 * Real.pi * x := fun x => by field_simp
      rw [h3, h3] at hk; rw [hk]; ring
    rw [← sub_eq_zero]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp [hk']⟩
  immersion t h := by
    have hb0 : 0 < b := by linarith
    have h1 := (solvesReeb_circ2 hb t (mem_univ _)).hasMFDerivAt univ_mem
    have h2 := congrArg (fun L : ℝ →L[ℝ] R3 => L 1) (h1.mfderiv.symm.trans h)
    change (1 : ℝ) • (2 * Real.pi / b) • (ellSH hb).reeb _ = 0 at h2
    rw [one_smul] at h2
    exact (smul_ne_zero (by positivity) (reeb_ne_zero (ellSH hb) _)) h2

/-- The orbit `([t ↦ (0, e^{2πit})], 2πk/b, k)`. -/
def circOrb2 (hb : 1 ≤ b) (k : ℕ) (hk : 1 ≤ k) : PeriodicOrbit R3 S3 :=
  PeriodicOrbit.mk' ⟨circ2 hb, isEmbeddedLoop_circ2 hb⟩ (2 * Real.pi / b * k) k
    (mul_pos (div_pos (by positivity) (by linarith)) (by exact_mod_cast hk)) hk

theorem isReebOrbit_circle2 (hb : 1 ≤ b) (k : ℕ) (hk : 1 ≤ k) : IsReebOrbit (ellSH hb) (circOrb2 hb k hk) := by
  refine isReebOrbit_of (γ := ⟨circ2 hb, isEmbeddedLoop_circ2 hb⟩) rfl ?_
  have h1 : (circOrb2 hb k hk).minPeriod = 2 * Real.pi / b :=
    mul_div_cancel_right₀ _ (by exact_mod_cast (by omega : k ≠ 0))
  rw [h1]; exact solvesReeb_circ2 hb

end Ellipsoid

end SFT
