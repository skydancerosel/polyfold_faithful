import SFT.Building.BreakingSequence
import SFT.Building.EllipsoidEnds

/-!
# The ends of the curves of a sequence which breaks

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Proposition 5.6.

The curves are those of `SFT.Building.BreakingSequence`. At each puncture the map into `ℂ² ∖ 0` has the form of an `EndModel` in polar coordinates.

* `lowerModel`, `upperModel`: the ends at the orbit `{z₂ = 0}`, of the plane `(w, 1)` for `w → ∞` and of the cylinder `(w, w²)` for `w → 0`.
* `topModel`: the end of `(w, κ + δ w²)` for `w → ∞`, at the orbit `{z₁ = 0}` covered twice; `κ = 0`, `δ = 1` for the limit and `κ = 1` for the sequence.
* **`pubEnd_lower`**, **`pubEnd_upper`**, **`pubEnd_top`**, **`pubEnd_seq`**: the conditions of `PubEnd` at the four ends.
* `dirLimit_lower`, `dirLimit_upper`: the limits along rays at the nodal pair.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

namespace Ellipsoid

variable {b : ℝ}

/-! ## 1. The two orbits -/

/-- `e^{2πit}`. -/
def ec (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

theorem contDiff_ec : ContDiff ℝ ∞ ec := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
  exact ((contDiff_const.mul h).mul contDiff_const).cexp

theorem ec_ne (t : ℝ) : ec t ≠ 0 := Complex.exp_ne_zero _

theorem ec_add (s t : ℝ) : ec (s + t) = ec s * ec t := by
  rw [ec, ec, ec, ← Complex.exp_add]; congr 1; push_cast; ring

theorem ec_int (n : ℤ) : ec n = 1 := by
  rw [ec]
  refine Complex.exp_eq_one_iff.2 ⟨n, ?_⟩
  push_cast; ring

theorem ec_add_int (t : ℝ) (n : ℤ) : ec (t + n) = ec t := by rw [ec_add, ec_int, mul_one]

theorem normSq_ec (t : ℝ) : Complex.normSq (ec t) = 1 := by
  rw [Complex.normSq_eq_norm_sq, ec, show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem expPolar_in (s t : ℝ) : expPolar (s, t) = (Real.exp (-(2 * Real.pi * s)) : ℂ) * ec (-t) := by
  rw [expPolar, ec, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

theorem expPolar_out (s t : ℝ) : expPolar (-(s, t)) = (Real.exp (2 * Real.pi * s) : ℂ) * ec t := by
  rw [show -(s, t) = (-s, -t) from rfl, expPolar_in, neg_neg]; congr 3; ring_nf

/-- The points of the unit sphere have level `0`. -/
theorem incl_sph_unit (hb : 1 ≤ b) {z : ℂ × ℂ} (h : Complex.normSq z.1 + Complex.normSq z.2 = 1) : incl (sph b z) = vec z := by
  have hz : z ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  have h1 : lev b z = 0 := (lev_eq_iff hb hz).2 (by simp [levF, h])
  rw [incl_sph hb hz, h1]
  refine ext4 ?_ ?_ ?_ ?_ <;> simp [scl, P1, P2, co_apply]

theorem sph_circ (hb : 1 ≤ b) (t : ℝ) : sph b (ec t, 0) = circ b (t : S¹) := by
  refine incl_inj ?_
  rw [incl_sph_unit hb (by simp [normSq_ec]), circ_coe, incl_fw]
  have e : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  refine ext4 ?_ ?_ ?_ ?_
  · rw [rot_0, pt_0, pt_1, vec_0, ec, e, Complex.exp_ofReal_mul_I_re]; ring
  · rw [rot_1, pt_0, pt_1, vec_1, ec, e, Complex.exp_ofReal_mul_I_im]; ring
  · rw [rot_2, pt_2, pt_3, vec_2]; simp
  · rw [rot_3, pt_2, pt_3, vec_3]; simp

theorem sph_circ2 (hb : 1 ≤ b) (t : ℝ) : sph b (0, ec t) = circ2 hb (t : S¹) := by
  refine incl_inj ?_
  rw [incl_sph_unit hb (by simp [normSq_ec]), incl_circ2]; rfl

/-! ## 2. The models -/

theorem contDiff_ofReal_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun v => (f v : ℂ) := Complex.ofRealCLM.contDiff.comp h

theorem contDiff_p1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.1.1 : ℂ) := contDiff_ofReal_comp (by fun_prop)
theorem contDiff_p2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.1.2 : ℂ) := contDiff_ofReal_comp (by fun_prop)

/-- `(w, 1)` for `w → ∞`. -/
def lowerModel (hb : 1 ≤ b) : EndModel b (sgn true) 1 (circ b) where
  ζ q := (ec q.2, (q.1.1 : ℂ))
  smooth := (contDiff_ec.comp contDiff_snd).prodMk contDiff_p1
  per p t := Prod.ext (by simpa using ec_add_int t 1) rfl
  ne t h := ec_ne t (congrArg Prod.fst h)
  loop t := by
    have := sph_circ hb t
    simpa [sgn_true] using this
  c := (1, 0)
  k₁ := 2 * Real.pi * b
  k₂ := 1
  k₁_pos := mul_pos (by positivity) (by linarith)
  k₂_pos := one_pos

/-- `(w, w²)` for `w → 0`. -/
def upperModel (hb : 1 ≤ b) (hb2 : b < 2) : EndModel b (sgn false) 1 (circ b) where
  ζ q := (ec (-q.2), (q.1.1 : ℂ) * ec (-(2 * q.2)))
  smooth := (contDiff_ec.comp (by fun_prop)).prodMk (contDiff_p1.mul (contDiff_ec.comp (by fun_prop)))
  per p t := by
    have h1 := ec_add_int (-t) (-1)
    have h2 := ec_add_int (-(2 * t)) (-2)
    refine Prod.ext ?_ ?_
    · change ec (-(t + 1)) = ec (-t)
      rw [← h1]; congr 1; push_cast; ring
    · change (p.1 : ℂ) * ec (-(2 * (t + 1))) = (p.1 : ℂ) * ec (-(2 * t))
      rw [← h2]; congr 2; push_cast; ring
  ne t h := ec_ne (-t) (congrArg Prod.fst h)
  loop t := by
    have := sph_circ hb (-t)
    simpa [sgn_false] using this
  c := (1, 0)
  k₁ := 2 * Real.pi * (2 - b)
  k₂ := 1
  k₁_pos := mul_pos (by positivity) (by linarith)
  k₂_pos := one_pos

theorem rate_pos (hb : 1 ≤ b) (hb2 : b < 2) : 0 < 2 / b - 1 := by
  have h : 0 < b := by linarith
  rw [sub_pos, lt_div_iff₀ h]; linarith

/-- `(w, κ + δ w²)` for `w → ∞`. -/
def topModel (hb : 1 ≤ b) (hb2 : b < 2) (κ δ : ℝ) : EndModel b (sgn true) 2 (circ2 hb) where
  ζ q := ((q.1.1 : ℂ) * ec q.2, ec (2 * q.2) + (q.1.2 : ℂ))
  smooth := (contDiff_p1.mul (contDiff_ec.comp contDiff_snd)).prodMk ((contDiff_ec.comp (by fun_prop)).add contDiff_p2)
  per p t := by
    have h1 := ec_add_int t 1
    have h2 := ec_add_int (2 * t) 2
    refine Prod.ext ?_ ?_
    · change (p.1 : ℂ) * ec (t + 1) = (p.1 : ℂ) * ec t
      rw [← h1]; congr 2; push_cast; ring
    · change ec (2 * (t + 1)) + (p.2 : ℂ) = ec (2 * t) + (p.2 : ℂ)
      rw [← h2]; congr 2; push_cast; ring
  ne t h := by
    have h1 : ec (2 * t) + ((0 : ℝ) : ℂ) = 0 := congrArg Prod.snd h
    rw [Complex.ofReal_zero, add_zero] at h1
    exact ec_ne _ h1
  loop t := by
    have := sph_circ2 hb (2 * t)
    simpa [sgn_true] using this
  c := (Real.exp (-(Real.log δ / b)), κ / δ)
  k₁ := 2 * Real.pi * (2 / b - 1)
  k₂ := 4 * Real.pi
  k₁_pos := mul_pos (by positivity) (rate_pos hb hb2)
  k₂_pos := by positivity

/-! ## 3. The maps in polar coordinates -/

theorem of_form (hb : 1 ≤ b) {F z : ℂ × ℂ} {τ : ℝ} (hz : z ≠ 0) (h1 : F.1 = (Real.exp τ : ℂ) * z.1) (h2 : F.2 = (Real.exp (b * τ) : ℂ) * z.2) : lev b F = τ + lev b z ∧ sph b F = sph b z := by
  obtain rfl : F = ((Real.exp τ : ℂ) * z.1, (Real.exp (b * τ) : ℂ) * z.2) := Prod.ext h1 h2
  exact ⟨(lev_scale hb hz τ).trans (add_comm _ _), sph_scale hb hz τ⟩

theorem lower_form (hb : 1 ≤ b) (s t : ℝ) : lev b (limF false (expPolar (-(s, t)))) = 2 * Real.pi * s + lev b ((lowerModel hb).ζ ((lowerModel hb).p s, t)) ∧
    sph b (limF false (expPolar (-(s, t)))) = sph b ((lowerModel hb).ζ ((lowerModel hb).p s, t)) := by
  refine of_form hb (fun h => ec_ne t (congrArg Prod.fst h)) (expPolar_out s t) ?_
  change (1 : ℂ) = (Real.exp (b * (2 * Real.pi * s)) : ℂ) * ((1 * Real.exp (-(2 * Real.pi * b) * s) : ℝ) : ℂ)
  rw [← Complex.ofReal_mul, one_mul, ← Real.exp_add, show b * (2 * Real.pi * s) + -(2 * Real.pi * b) * s = 0 by ring, Real.exp_zero, Complex.ofReal_one]

theorem upper_form (hb : 1 ≤ b) (hb2 : b < 2) (s t : ℝ) : lev b (limF true (expPolar (s, t))) = -(2 * Real.pi * s) + lev b ((upperModel hb hb2).ζ ((upperModel hb hb2).p s, t)) ∧
    sph b (limF true (expPolar (s, t))) = sph b ((upperModel hb hb2).ζ ((upperModel hb hb2).p s, t)) := by
  refine of_form hb (fun h => ec_ne (-t) (congrArg Prod.fst h)) (expPolar_in s t) ?_
  change expPolar (s, t) ^ 2 = (Real.exp (b * -(2 * Real.pi * s)) : ℂ) * (((1 * Real.exp (-(2 * Real.pi * (2 - b)) * s) : ℝ) : ℂ) * ec (-(2 * t)))
  rw [expPolar_in, mul_pow, ← mul_assoc, ← Complex.ofReal_mul, one_mul, ← Real.exp_add, sq (ec _), ← ec_add, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 3 <;> push_cast <;> ring

theorem top_form (hb : 1 ≤ b) (hb2 : b < 2) (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) (s t : ℝ) {F : ℂ × ℂ} (h1 : F.1 = expPolar (-(s, t))) (h2 : F.2 = (κ : ℂ) + (δ : ℂ) * expPolar (-(s, t)) ^ 2) :
    lev b F = (4 * Real.pi * s + Real.log δ) / b + lev b ((topModel hb hb2 κ δ).ζ ((topModel hb hb2 κ δ).p s, t)) ∧ sph b F = sph b ((topModel hb hb2 κ δ).ζ ((topModel hb hb2 κ δ).p s, t)) := by
  have hb0 : b ≠ 0 := by linarith
  have e0 : (((topModel hb hb2 κ δ).p s).1 : ℂ) ≠ 0 := by
    change ((Real.exp (-(Real.log δ / b)) * Real.exp (-(2 * Real.pi * (2 / b - 1)) * s) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (by positivity : Real.exp (-(Real.log δ / b)) * Real.exp (-(2 * Real.pi * (2 / b - 1)) * s) ≠ 0)
  refine of_form hb (fun h => mul_ne_zero e0 (ec_ne t) (congrArg Prod.fst h)) ?_ ?_
  · change F.1 = (Real.exp ((4 * Real.pi * s + Real.log δ) / b) : ℂ) * (((Real.exp (-(Real.log δ / b)) * Real.exp (-(2 * Real.pi * (2 / b - 1)) * s) : ℝ) : ℂ) * ec t)
    rw [h1, expPolar_out, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    congr 3; field_simp; ring
  · change F.2 = (Real.exp (b * ((4 * Real.pi * s + Real.log δ) / b)) : ℂ) * (ec (2 * t) + ((κ / δ * Real.exp (-(4 * Real.pi) * s) : ℝ) : ℂ))
    have e1 : Real.exp (b * ((4 * Real.pi * s + Real.log δ) / b)) = Real.exp (2 * Real.pi * s) ^ 2 * δ := by
      rw [mul_div_cancel₀ _ hb0, Real.exp_add, Real.exp_log hδ, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have e2 : Real.exp (2 * Real.pi * s) ^ 2 * δ * (κ / δ * Real.exp (-(4 * Real.pi) * s)) = κ := by
      have : Real.exp (2 * Real.pi * s) ^ 2 * Real.exp (-(4 * Real.pi) * s) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; convert Real.exp_zero using 2; push_cast; ring
      calc _ = κ * (δ / δ) * (Real.exp (2 * Real.pi * s) ^ 2 * Real.exp (-(4 * Real.pi) * s)) := by ring
        _ = κ := by rw [this, div_self hδ.ne', mul_one, mul_one]
    rw [h2, e1, mul_add, ← Complex.ofReal_mul, e2, expPolar_out, mul_pow, show ec (2 * t) = ec t ^ 2 by rw [two_mul t, ec_add, sq]]; push_cast; ring

/-! ## 4. The ends -/

theorem tendsto_linear (m c : ℝ) : Tendsto (fun s : ℝ => (m * s + c) / s) atTop (𝓝 m) := by
  have h1 : Tendsto (fun s : ℝ => m + c * s⁻¹) atTop (𝓝 (m + c * 0)) := tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul c)
  rw [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  field_simp

theorem polar_etaX (i : Bool) (p : ℝ × ℝ) : brkX.polar (kX i etaS) p = bp i (zetaS.symm (expPolar (-p))) := polar_eta i p
theorem polar_zetaX (i : Bool) (p : ℝ × ℝ) : brkX.polar (kX i zetaS) p = bp i (zetaS.symm (expPolar p)) := polar_zeta i p
theorem polar_etaZ (p : ℝ × ℝ) : brkZ.polar (kZ true) p = zp (zetaS.symm (expPolar (-p))) := polar_eta () p

theorem brkB_symm (hb : 1 ≤ b) (i : Bool) (w : ℂ) : (brkB hb).a (bp i (zetaS.symm w)) = lev b (limF i w) ∧ (brkB hb).u (bp i (zetaS.symm w)) = sph b (limF i w) := by
  have h : zetaS (zetaS.symm w) = w := kp_symm false w
  refine ⟨?_, ?_⟩
  · change lev b (limF i (zetaS (zetaS.symm w))) = _; rw [h]
  · change sph b (limF i (zetaS (zetaS.symm w))) = _; rw [h]

theorem brkBn_symm (hb : 1 ≤ b) (ε : ℝ) (w : ℂ) : (brkBn hb ε).a (zp (zetaS.symm w)) = lev b (brkF b ε w) ∧ (brkBn hb ε).u (zp (zetaS.symm w)) = sph b (brkF b ε w) := by
  have h : zetaS (zetaS.symm w) = w := kp_symm false w
  refine ⟨?_, ?_⟩
  · change lev b (brkF b ε (zetaS (zetaS.symm w))) = _; rw [h]
  · change sph b (brkF b ε (zetaS (zetaS.symm w))) = _; rw [h]

theorem hol_lower : brkX.IsHolChart (kX false etaS) (bp false inftyS) := isHolChart_kX false (holChart_kp true) (ce_mem true).1 (ce_mem true).2
theorem hol_upper : brkX.IsHolChart (kX true zetaS) (bp true zeroS) := isHolChart_kX true (holChart_kp false) (ce_mem false).1 (ce_mem false).2
theorem hol_top : brkX.IsHolChart (kX true etaS) (bp true inftyS) := isHolChart_kX true (holChart_kp true) (ce_mem true).1 (ce_mem true).2
theorem hol_seq : brkZ.IsHolChart (kZ true) (zp inftyS) := liftChart_isHolChart () (holChart_kp true) (ce_mem true).1 (ce_mem true).2

theorem u_lower (hb : 1 ≤ b) (s t : ℝ) : (brkB hb).u (brkX.polar (kX false etaS) (s, t)) = sph b ((lowerModel hb).ζ ((lowerModel hb).p s, t)) := by
  rw [polar_etaX, (brkB_symm hb _ _).2]; exact (lower_form hb s t).2

theorem u_upper (hb : 1 ≤ b) (hb2 : b < 2) (s t : ℝ) : (brkB hb).u (brkX.polar (kX true zetaS) (s, t)) = sph b ((upperModel hb hb2).ζ ((upperModel hb hb2).p s, t)) := by
  rw [polar_zetaX, (brkB_symm hb _ _).2]; exact (upper_form hb hb2 s t).2

/-- **The positive end of the lower floor.** -/
theorem pubEnd_lower (hb : 1 ≤ b) : PubEnd brkX (ellSH hb) true (orb1 hb).1 (brkB hb).a (brkB hb).u (bp false inftyS) := by
  refine EndModel.pubEnd hb (P := (orb1 hb).1) (γ := ⟨circ b, isEmbeddedLoop_circ hb⟩) rfl (lowerModel hb) (τ := fun s => 2 * Real.pi * s) ?_ hol_lower (fun s t => ?_) (u_lower hb)
  · have h : sgn true * (orb1 hb).1.T = 2 * Real.pi := by
      rw [sgn_true, one_mul]; change 2 * Real.pi * ((1 : ℕ) : ℝ) = _; simp
    rw [h]; simpa using tendsto_linear (2 * Real.pi) 0
  · rw [polar_etaX, (brkB_symm hb _ _).1]; exact (lower_form hb s t).1

/-- **The negative end of the upper floor.** -/
theorem pubEnd_upper (hb : 1 ≤ b) (hb2 : b < 2) : PubEnd brkX (ellSH hb) false (orb1 hb).1 (brkB hb).a (brkB hb).u (bp true zeroS) := by
  refine EndModel.pubEnd hb (P := (orb1 hb).1) (γ := ⟨circ b, isEmbeddedLoop_circ hb⟩) rfl (upperModel hb hb2) (τ := fun s => -(2 * Real.pi * s)) ?_ hol_upper (fun s t => ?_) (u_upper hb hb2)
  · have h : sgn false * (orb1 hb).1.T = -(2 * Real.pi) := by
      rw [sgn_false]; change -1 * (2 * Real.pi * ((1 : ℕ) : ℝ)) = _; simp
    rw [h]; simpa using tendsto_linear (-(2 * Real.pi)) 0
  · rw [polar_zetaX, (brkB_symm hb _ _).1]; exact (upper_form hb hb2 s t).1

theorem tendsto_top (hb : 1 ≤ b) (c : ℝ) : Tendsto (fun s : ℝ => (4 * Real.pi * s + c) / b / s) atTop (𝓝 (sgn true * (orb2 hb).1.T)) := by
  have h : sgn true * (orb2 hb).1.T = 4 * Real.pi / b := by
    rw [sgn_true, one_mul]; change 2 * Real.pi / b * ((2 : ℕ) : ℝ) = _; push_cast; ring
  rw [h]
  refine (tendsto_linear (4 * Real.pi / b) (c / b)).congr fun s => ?_
  congr 1; ring

/-- **The positive end of the upper floor.** -/
theorem pubEnd_top (hb : 1 ≤ b) (hb2 : b < 2) : PubEnd brkX (ellSH hb) true (orb2 hb).1 (brkB hb).a (brkB hb).u (bp true inftyS) := by
  have h := fun s t => top_form hb hb2 0 one_pos s t (F := limF true (expPolar (-(s, t)))) rfl (by simp [limF])
  refine EndModel.pubEnd hb (P := (orb2 hb).1) (γ := ⟨circ2 hb, isEmbeddedLoop_circ2 hb⟩) rfl (topModel hb hb2 0 1) (tendsto_top hb (Real.log 1)) hol_top (fun s t => ?_) fun s t => ?_
  · rw [polar_etaX, (brkB_symm hb _ _).1]; exact (h s t).1
  · rw [polar_etaX, (brkB_symm hb _ _).2]; exact (h s t).2

/-- **The end of the curves of the sequence.** -/
theorem pubEnd_seq (hb : 1 ≤ b) (hb2 : b < 2) {ε : ℝ} (hε : 0 < ε) : PubEnd brkZ (ellSH hb) true (orb2 hb).1 (brkBn hb ε).a (brkBn hb ε).u (zp inftyS) := by
  have h := fun s t => top_form hb hb2 1 (Real.rpow_pos_of_pos hε (2 * (2 - b))) s t (F := brkF b ε (expPolar (-(s, t)))) rfl (by simp [brkF])
  refine EndModel.pubEnd hb (P := (orb2 hb).1) (γ := ⟨circ2 hb, isEmbeddedLoop_circ2 hb⟩) rfl (topModel hb hb2 1 (ε ^ (2 * (2 - b)))) (tendsto_top hb (Real.log (ε ^ (2 * (2 - b))))) hol_seq (fun s t => ?_) fun s t => ?_
  · rw [polar_etaZ, (brkBn_symm hb _ _).1]; exact (h s t).1
  · rw [polar_etaZ, (brkBn_symm hb _ _).2]; exact (h s t).2

/-! ## 5. The limits along rays at the nodal pair -/

theorem dirLimit_lower (hb : 1 ≤ b) {v : E2} {r θ : ℝ} (hr : 0 < r) (hv : brkX.dφ (kX false etaS) (bp false inftyS) v = r * Complex.exp (-2 * Real.pi * θ * Complex.I)) :
    brkX.IsDirLimit (brkB hb).u (bp false inftyS) v (circ b (θ : S¹)) := by
  have h := (lowerModel hb).isDirLimit hb hol_lower (u_lower hb) hr hv
  have e : (lowerModel hb).ζ (0, θ) = (ec θ, 0) := Prod.ext rfl Complex.ofReal_zero
  rwa [e, sph_circ hb] at h

theorem dirLimit_upper (hb : 1 ≤ b) (hb2 : b < 2) {v : E2} {r θ : ℝ} (hr : 0 < r) (hv : brkX.dφ (kX true zetaS) (bp true zeroS) v = r * Complex.exp (-2 * Real.pi * θ * Complex.I)) :
    brkX.IsDirLimit (brkB hb).u (bp true zeroS) v (circ b ((-θ : ℝ) : S¹)) := by
  have h := (upperModel hb hb2).isDirLimit hb hol_upper (u_upper hb hb2) hr hv
  have e : (upperModel hb hb2).ζ (0, θ) = (ec (-θ), 0) := Prod.ext rfl (by change ((0 : ℝ) : ℂ) * _ = 0; simp)
  rwa [e, sph_circ hb] at h

end Ellipsoid

end SFT
