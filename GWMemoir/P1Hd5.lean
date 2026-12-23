import GWMemoir.P1Hd4

/-!
# Lifting maps `S² → S²` to families of Möbius maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.4, 1.5, 3.9.

* `p1hdAff l b`: the triple of the Möbius map `z ↦ e^l z + b` of the stereographic coordinate,
  which fixes `e₂`; `p1hd_aff_lift`: a smooth family of Möbius maps fixing `e₂` is locally of this
  form with smooth `l`, `b`.
* **`p1hd_straight`**: a family `c` with `M_{c(y)}(e₂)` constant near `p` can be changed near `p`,
  keeping `M_{c(y)}(e₂)`, so that it takes a prescribed value near `p`.
* **`p1hd_lift_main`**: a smooth map of the class `[ℙ¹]` which is a Möbius map `M_{c₀}` near `e₂`
  is `y ↦ M_{c(y)}(y)` with `c` smooth and equal to `c₀` near `e₂`.
* **`p1hd_lift_ghost`**: a smooth map of area `0` which is constant near the points of a finite set
  `F` is `y ↦ M_{c(y)}(e₂)` with `c` smooth, with prescribed values near the points of `F`.

In `p1hd_lift_main_rot` and `p1hd_lift_ghost_rot` the family has values in a compact set which does
not depend on the map: rotations, up to one fixed Möbius map.
-/

set_option maxSynthPendingDepth 3

open scoped ContDiff Topology Manifold
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

/-! ## 1. Rotations among the triples -/

section Rot

lemma P1hdIsRot.mul {c d : p1Conf3} (hc : P1hdIsRot c) (hd : P1hdIsRot d) :
    P1hdIsRot (p1hdMul c d) := by
  obtain ⟨R, hR, hRc⟩ := hc
  obtain ⟨S, hS, hSd⟩ := hd
  refine ⟨S.trans R, fun a b => ?_, fun w => ?_⟩
  · change R (S _) = crossL (R (S a)) (R (S b))
    rw [hS, hR]
  · rw [p1Mob_p1hdMul, hSd, hRc]; rfl

lemma P1hdIsRot.inv {c : p1Conf3} (hc : P1hdIsRot c) : P1hdIsRot (p1hdInv c) := by
  obtain ⟨R, hR, hRc⟩ := hc
  refine ⟨R.symm, hR.symm, fun w => ?_⟩
  apply p1Mob_injective c
  rw [p1Mob_p1hdInv, p1Mob_p1MobInv, hRc, rotS_rotS_symm]

lemma p1hdMul_std (c : p1Conf3) : p1hdMul c p1Std = c :=
  p1Mob_inj fun y => by rw [p1Mob_p1hdMul, p1Mob_std]

lemma p1hd_std_mul (c : p1Conf3) : p1hdMul p1Std c = c :=
  p1Mob_inj fun y => by rw [p1Mob_p1hdMul, p1Mob_std]

lemma p1hd_mul_inv_mul (c d : p1Conf3) : p1hdMul c (p1hdMul (p1hdInv c) d) = d :=
  p1Mob_inj fun y => by rw [p1Mob_p1hdMul, p1Mob_p1hdMul, p1Mob_p1hdInv, p1Mob_p1MobInv]

end Rot

/-! ## 2. The Möbius maps fixing `e₂` -/

section Aff


lemma p1hd_sig_apply (y : S2) : holChart (1 : ℝ) (by norm_num) y = stereoC 1 (y : E3) := rfl

lemma p1hd_sig_flat {y : S2} (h : (y : E3) 2 = 0) :
    holChart (1 : ℝ) (by norm_num) y = ((y : E3) 0 : ℂ) - Complex.I * ((y : E3) 1 : ℂ) := by
  rw [p1hd_sig_apply, stereoC, h]; simp

lemma p1hd_sig_pt0 : holChart (1 : ℝ) (by norm_num) (pt 0) = 1 := by
  rw [p1hd_sig_flat (by simp [pt])]; simp [pt]

lemma p1hd_sig_pt1 : holChart (1 : ℝ) (by norm_num) (pt 1) = -Complex.I := by
  rw [p1hd_sig_flat (by simp [pt])]; simp [pt]

lemma p1hd_tau_ne (z : ℂ) : (holChart (1 : ℝ) (by norm_num)).symm z ≠ pt 2 :=
  (p1hd_src _).1 (holChart_symm_mem 1 (by norm_num) z)

lemma p1hd_tau_inj : Injective (holChart (1 : ℝ) (by norm_num)).symm := fun z w h => by
  rw [← holChart_holChart_symm 1 (by norm_num) z, h, holChart_holChart_symm]

lemma p1hd_tau_sig {y : S2} (h : y ≠ pt 2) :
    (holChart (1 : ℝ) (by norm_num)).symm (holChart (1 : ℝ) (by norm_num) y) = y :=
  (holChart (1 : ℝ) (by norm_num)).left_inv ((p1hd_src y).2 h)

lemma p1hd_one_add_I : (1 : ℂ) + Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this

/-- The triple of `z ↦ e^l z + b`. -/
def p1hdAff (l b : ℂ) : p1Conf3 :=
  ⟨((holChart (1 : ℝ) (by norm_num)).symm (Complex.exp l + b),
    (holChart (1 : ℝ) (by norm_num)).symm (-Complex.I * Complex.exp l + b), pt 2),
    fun h => by
      have h1 := p1hd_tau_inj h
      have h2 : (1 + Complex.I) * Complex.exp l = 0 := by linear_combination h1
      exact (mul_ne_zero p1hd_one_add_I (Complex.exp_ne_zero l)) h2,
    p1hd_tau_ne _, p1hd_tau_ne _⟩

lemma p1hdAff_pt2 (l b : ℂ) : p1Mob (p1hdAff l b) (pt 2) = pt 2 := p1Mob_eval _ 2

lemma p1hdAff_zero : p1hdAff 0 0 = p1Std := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · change (holChart (1 : ℝ) (by norm_num)).symm (Complex.exp 0 + 0) = pt 0
    rw [Complex.exp_zero, add_zero, ← p1hd_sig_pt0, p1hd_tau_sig (p1hd_pt_ne (by decide))]
  · change (holChart (1 : ℝ) (by norm_num)).symm (-Complex.I * Complex.exp 0 + 0) = pt 1
    rw [Complex.exp_zero, add_zero, mul_one, ← p1hd_sig_pt1, p1hd_tau_sig (p1hd_pt_ne (by decide))]

lemma p1hdAff_smoothAt {l b : S2 → ℂ} {y : S2} (hl : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ l y)
    (hb : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ b y) :
    ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ (fun y => p1hdAff (l y) (b y)) y := by
  have he : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun y => Complex.exp (l y)) y :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.contMDiffAt.comp y hl
  have hc : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun y => -Complex.I * Complex.exp (l y)) y :=
    ((contDiff_const (c := -Complex.I)).mul contDiff_id).contDiffAt.contMDiffAt.comp y he
  exact p1hd_conf_smoothAt
    ((contMDiff_holChart_symm 1 (by norm_num)).contMDiffAt.comp y (he.add hb))
    ((contMDiff_holChart_symm 1 (by norm_num)).contMDiffAt.comp y (hc.add hb)) contMDiffAt_const

/-- **A smooth family of Möbius maps fixing `e₂`** is locally `z ↦ e^{l(y)} z + b(y)`. -/
theorem p1hd_aff_lift {d : S2 → p1Conf3} {p : S2}
    (hd : ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ d y)
    (h2 : ∀ᶠ y in 𝓝 p, p1Mob (d y) (pt 2) = pt 2) :
    ∃ l b : S2 → ℂ, ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ l y ∧
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ b y ∧ p1hdAff (l y) (b y) = d y := by
  set A : S2 → ℂ := fun y => (holChart (1 : ℝ) (by norm_num) (d y).1.1 -
    holChart (1 : ℝ) (by norm_num) (d y).1.2.1) * (1 + Complex.I)⁻¹ with hA
  set b : S2 → ℂ := fun y => holChart (1 : ℝ) (by norm_num) (d y).1.1 - A y with hb
  have h2' : ∀ᶠ y in 𝓝 p, (d y).1.2.2 = pt 2 := h2.mono fun y hy =>
    (p1Mob_eval (d y) 2).symm.trans hy
  -- smoothness of the two coordinates
  have hs : ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ A y ∧
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ b y ∧ A y ≠ 0 ∧ (d y).1.1 ≠ pt 2 ∧ (d y).1.2.1 ≠ pt 2 := by
    filter_upwards [hd, h2'] with y hy hy2
    have n0 : (d y).1.1 ≠ pt 2 := fun h => (d y).2.2.1 (h.trans hy2.symm)
    have n1 : (d y).1.2.1 ≠ pt 2 := fun h => (d y).2.2.2 (h.trans hy2.symm)
    obtain ⟨s0, s1, -⟩ := p1hd_conf_val hy
    have t0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞
        (fun y => holChart (1 : ℝ) (by norm_num) (d y).1.1) y :=
      (contMDiffAt_holChart 1 (by norm_num) ((p1hd_src _).2 n0)).comp y s0
    have t1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞
        (fun y => holChart (1 : ℝ) (by norm_num) (d y).1.2.1) y :=
      (contMDiffAt_holChart 1 (by norm_num) ((p1hd_src _).2 n1)).comp y s1
    have t2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ A y :=
      (contDiff_id.mul (contDiff_const (c := (1 + Complex.I)⁻¹))).contDiffAt.contMDiffAt.comp y
        (t0.sub t1)
    refine ⟨t2, t0.sub t2, mul_ne_zero (fun h => (d y).2.1 ?_) (inv_ne_zero p1hd_one_add_I), n0, n1⟩
    rw [← p1hd_tau_sig n0, sub_eq_zero.1 h, p1hd_tau_sig n1]
  have hAp := hs.self_of_nhds.2.2.1
  have hslit : ∀ᶠ y in 𝓝 p, A y / A p ∈ Complex.slitPlane := by
    have hc : ContinuousAt (fun y => A y / A p) p :=
      hs.self_of_nhds.1.continuousAt.div_const _
    exact hc.eventually (Complex.isOpen_slitPlane.mem_nhds (by
      change A p / A p ∈ _
      rw [div_self hAp]; exact Complex.one_mem_slitPlane))
  refine ⟨fun y => Complex.log (A p) + Complex.log (A y / A p), b, ?_⟩
  filter_upwards [hs, hslit, h2'] with y ⟨sA, sb, hA0, n0, n1⟩ hy hy2
  refine ⟨?_, sb, ?_⟩
  · have g : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.log (A p) + Complex.log (z / A p)) (A y) := by
      refine contDiffAt_const.add ?_
      exact ((Complex.contDiffAt_log hy).restrict_scalars ℝ).comp (A y)
        (contDiffAt_id.div_const (A p))
    exact g.contMDiffAt.comp y sA
  · have he : Complex.exp (Complex.log (A p) + Complex.log (A y / A p)) = A y := by
      rw [Complex.exp_add, Complex.exp_log hAp, Complex.exp_log (div_ne_zero hA0 hAp)]
      field_simp
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ hy2.symm))
    · change (holChart (1 : ℝ) (by norm_num)).symm (_ + b y) = _
      rw [he, hb]
      simp only [add_sub_cancel]
      exact p1hd_tau_sig n0
    · change (holChart (1 : ℝ) (by norm_num)).symm (-Complex.I * _ + b y) = _
      rw [he]
      have e : -Complex.I * A y + b y = holChart (1 : ℝ) (by norm_num) (d y).1.2.1 := by
        have h1 : A y * (1 + Complex.I) = holChart (1 : ℝ) (by norm_num) (d y).1.1 -
            holChart (1 : ℝ) (by norm_num) (d y).1.2.1 := by
          simp only [hA]; rw [mul_assoc, inv_mul_cancel₀ p1hd_one_add_I, mul_one]
        simp only [hb]
        linear_combination -h1
      rw [e]
      exact p1hd_tau_sig n1

/-- `z ↦ e^l z` is a rotation for imaginary `l`. -/
lemma p1hdAff_isRot {l : ℂ} (hl : l.re = 0) : P1hdIsRot (p1hdAff l 0) := by
  set x := Real.cos l.im with hx
  set y := Real.sin l.im with hy
  have hxy : x ^ 2 + y ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have he : Complex.exp l = x + y * Complex.I := by
    have : l = (l.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hl]
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  set a : E3 := WithLp.toLp 2 ![x, -y, 0] with ha
  have a0 : a 0 = x := rfl
  have a1 : a 1 = -y := rfl
  have a2 : a 2 = 0 := rfl
  have p0 : ((pt 2 : S2) : E3) 0 = 0 := by simp [pt]
  have p1 : ((pt 2 : S2) : E3) 1 = 0 := by simp [pt]
  have p2 : ((pt 2 : S2) : E3) 2 = 1 := by simp [pt]
  have q0 : ((pt 0 : S2) : E3) 0 = 1 := by simp [pt]
  have q1 : ((pt 0 : S2) : E3) 1 = 0 := by simp [pt]
  have q2 : ((pt 0 : S2) : E3) 2 = 0 := by simp [pt]
  have r0 : ((pt 1 : S2) : E3) 0 = 0 := by simp [pt]
  have r1 : ((pt 1 : S2) : E3) 1 = 1 := by simp [pt]
  have r2 : ((pt 1 : S2) : E3) 2 = 0 := by simp [pt]
  have hV : inner ℝ ((pt 2 : S2) : E3) (pt 2 : S2) = 1 := by rw [inner_E3, p0, p1, p2]; norm_num
  have hc : inner ℝ ((pt 0 : S2) : E3) (pt 0 : S2) = 1 := by rw [inner_E3, q0, q1, q2]; norm_num
  have hVc : inner ℝ ((pt 2 : S2) : E3) (pt 0 : S2) = 0 := by
    rw [inner_E3, p0, p1, p2, q0, q1, q2]; norm_num
  have haa : inner ℝ a a = 1 := by rw [inner_E3, a0, a1, a2]; linear_combination hxy
  have hVa : inner ℝ ((pt 2 : S2) : E3) a = 0 := by rw [inner_E3, p0, p1, p2, a2]; norm_num
  obtain ⟨R, hR, hRw⟩ := p1hd_frm_isRot hV hc hVc hV haa hVa
  have e0 : ((rotS R (pt 0) : S2) : E3) = a := by
    rw [rotS_coe, hRw, p1hdFrm_apply, hc, hVc, real_inner_comm,
      (p1hd_cross_basis hV hc hVc).2.2.2.2]
    simp
  have e1 : ((rotS R (pt 1) : S2) : E3) = crossL ((pt 2 : S2) : E3) a := by
    rw [rotS_coe, hRw, p1hdFrm_apply]
    have k1 : inner ℝ ((pt 0 : S2) : E3) (pt 1 : S2) = 0 := by
      rw [inner_E3, q0, q1, q2, r0]; norm_num
    have k2 : inner ℝ ((pt 2 : S2) : E3) (pt 1 : S2) = 0 := by
      rw [inner_E3, p0, p1, r2]; norm_num
    have k3 : inner ℝ (crossL ((pt 2 : S2) : E3) (pt 0 : S2)) (pt 1 : S2) = 1 := by
      rw [inner_E3, p1hd_c0, p1hd_c1, p1hd_c2, p0, p1, p2, q0, q1, q2, r0, r1, r2]; norm_num
    rw [k1, k2, k3]; simp
  have e2 : rotS R (pt 2) = pt 2 := Subtype.ext (by rw [rotS_coe, hRw, p1hdFrm_V hV hc hVc])
  have key : p1hdAff l 0 = p1hdConf R := by
    have n : ∀ i : Fin 3, i ≠ 2 → rotS R (pt i) ≠ pt 2 := fun i hi h =>
      p1hd_pt_ne hi (rotS_injective R (h.trans e2.symm))
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ e2.symm))
    · change (holChart (1 : ℝ) (by norm_num)).symm (Complex.exp l + 0) = rotS R (pt 0)
      rw [← p1hd_tau_sig (n 0 (by decide)), p1hd_sig_flat (by rw [e0, a2]), e0, a0, a1, he]
      congr 1
      push_cast; ring
    · change (holChart (1 : ℝ) (by norm_num)).symm (-Complex.I * Complex.exp l + 0) = rotS R (pt 1)
      rw [← p1hd_tau_sig (n 1 (by decide)), p1hd_sig_flat (by
        rw [e1, p1hd_c2, p0, p1]; ring), e1, p1hd_c0, p1hd_c1, p0, p1, p2, a0, a1, a2, he]
      congr 1
      push_cast
      linear_combination (-(y : ℂ)) * Complex.I_sq
  rw [key]
  exact ⟨R, hR, p1Mob_p1hdConf hR⟩

/-- If `z ↦ e^l z + b` is a rotation, then `l` is imaginary and `b = 0`. -/
lemma p1hdAff_rot {l b : ℂ} (h : P1hdIsRot (p1hdAff l b)) : l.re = 0 ∧ b = 0 := by
  obtain ⟨R, hR, hRw⟩ := h
  have e2 : R ((pt 2 : S2) : E3) = (pt 2 : S2) := by
    have := congrArg Subtype.val (hRw (pt 2))
    rw [p1hdAff_pt2] at this
    exact this.symm
  have p0 : ((pt 2 : S2) : E3) 0 = 0 := by simp [pt]
  have p1 : ((pt 2 : S2) : E3) 1 = 0 := by simp [pt]
  have p2 : ((pt 2 : S2) : E3) 2 = 1 := by simp [pt]
  have h01 : ((pt 1 : S2) : E3) = crossL ((pt 2 : S2) : E3) (pt 0 : S2) := by
    ext i; fin_cases i <;> simp [p1hd_c0, p1hd_c1, p1hd_c2, pt]
  set v : E3 := R ((pt 0 : S2) : E3) with hv
  have hv2 : v 2 = 0 := by
    have h1 := R.inner_map_map ((pt 2 : S2) : E3) (pt 0 : S2)
    rw [e2, ← hv, inner_E3, inner_E3, p0, p1, p2] at h1
    simpa [pt] using h1
  have hvn : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h1 := R.inner_map_map ((pt 0 : S2) : E3) (pt 0 : S2)
    rw [← hv, inner_E3, inner_E3, hv2] at h1
    simp [pt] at h1
    linarith
  have hw : R ((pt 1 : S2) : E3) = crossL ((pt 2 : S2) : E3) v := by rw [h01, hR, e2]
  have s0 : Complex.exp l + b = (v 0 : ℂ) - Complex.I * (v 1 : ℂ) := by
    have h1 : (holChart (1 : ℝ) (by norm_num)).symm (Complex.exp l + b) = rotS R (pt 0) :=
      (p1Mob_eval (p1hdAff l b) 0).symm.trans (hRw (pt 0))
    rw [← holChart_holChart_symm 1 (by norm_num) (Complex.exp l + b), h1,
      p1hd_sig_flat (by rw [rotS_coe, ← hv, hv2]), rotS_coe, ← hv]
  have s1 : -Complex.I * Complex.exp l + b = -(v 1 : ℂ) - Complex.I * (v 0 : ℂ) := by
    have h1 : (holChart (1 : ℝ) (by norm_num)).symm (-Complex.I * Complex.exp l + b) =
      rotS R (pt 1) := (p1Mob_eval (p1hdAff l b) 1).symm.trans (hRw (pt 1))
    rw [← holChart_holChart_symm 1 (by norm_num) (-Complex.I * Complex.exp l + b), h1,
      p1hd_sig_flat (by rw [rotS_coe, hw, p1hd_c2, p0, p1]; ring), rotS_coe, hw, p1hd_c0, p1hd_c1,
      p0, p1, p2]
    push_cast; ring
  have s2 : Complex.exp l = (v 0 : ℂ) - Complex.I * (v 1 : ℂ) := by
    refine mul_left_cancel₀ p1hd_one_add_I ?_
    linear_combination s0 - s1 + (v 1 : ℂ) * Complex.I_sq
  refine ⟨?_, by rw [s2] at s0; linear_combination s0⟩
  have h3 : ‖Complex.exp l‖ ^ 2 = 1 := by
    rw [s2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    linarith
  have h4 : ‖Complex.exp l‖ = 1 := by
    have := norm_nonneg (Complex.exp l)
    nlinarith
  rw [Complex.norm_exp] at h4
  exact (Real.exp_eq_one_iff _).1 h4

/-- **Straightening a family near a point.**  Let `M_{c(y)}(e₂) = M_{c₁}(e₂)` for `y` near `p`.
Then `c` can be changed in a given neighbourhood of `p`, keeping `M_{c(y)}(e₂)`, so that it is `c₁`
near `p`; rotations are changed to rotations. -/
theorem p1hd_straight {c : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c) {p : S2} {c₁ : p1Conf3}
    (h : ∀ᶠ y in 𝓝 p, p1Mob (c y) (pt 2) = p1Mob c₁ (pt 2)) {N : Set S2} (hN : N ∈ 𝓝 p) :
    ∃ c' : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c' ∧
      (∀ y, p1Mob (c' y) (pt 2) = p1Mob (c y) (pt 2)) ∧ (∀ y ∉ N, c' y = c y) ∧
      (∀ᶠ y in 𝓝 p, c' y = c₁) ∧
      ((∀ y, P1hdIsRot (c y)) → P1hdIsRot c₁ → ∀ y, P1hdIsRot (c' y)) := by
  classical
  have hd : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ fun y => p1hdMul (p1hdInv c₁) (c y) := fun y =>
    p1hdMul_smoothAt contMDiffAt_const (hc y)
  obtain ⟨l, b, hlb⟩ := p1hd_aff_lift (d := fun y => p1hdMul (p1hdInv c₁) (c y)) (p := p)
    (Eventually.of_forall hd) (h.mono fun y hy => by
      rw [p1Mob_p1hdMul, hy, p1Mob_p1hdInv, p1MobInv_p1Mob])
  obtain ⟨W, hW, hWo, hpW⟩ := _root_.mem_nhds_iff.1 ((hlb.and h).and hN)
  obtain ⟨χ, hχ', hχ1, hχW⟩ : ∃ χ : S2 → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ᶠ y in 𝓝 p, χ y = 1) ∧ tsupport χ ⊆ W := by
    obtain ⟨χ, h1, h2, h3, -⟩ := p1na_exists_cutoff sphere3 (K := {p}) (O := W)
      isClosed_singleton hWo (singleton_subset_iff.2 hpW)
    exact ⟨χ, h1, h2 p rfl, h3⟩
  set c' : S2 → p1Conf3 := fun y => if y ∈ W then
    p1hdMul c₁ (p1hdAff ((1 - χ y : ℝ) • l y) ((1 - χ y : ℝ) • b y)) else c y with hc'
  have hcW : ∀ y ∈ W, c' y = p1hdMul c₁ (p1hdAff ((1 - χ y : ℝ) • l y) ((1 - χ y : ℝ) • b y)) :=
    fun y hy => if_pos hy
  have hcz : ∀ y, χ y = 0 → c' y = c y := fun y hy => by
    by_cases hyW : y ∈ W
    · rw [hcW y hyW, hy, sub_zero, one_smul, one_smul, (hW hyW).1.1.2.2, p1hd_mul_inv_mul]
    · exact if_neg hyW
  refine ⟨c', fun y => ?_, fun y => ?_, fun y hy => if_neg fun h => hy (hW h).2, ?_,
    fun hr hr1 y => ?_⟩
  · by_cases hyW : y ∈ W
    · obtain ⟨⟨⟨h1, h2, -⟩, -⟩, -⟩ := hW hyW
      have k : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun y => 1 - χ y) y :=
        contMDiffAt_const.sub (hχ' y)
      refine (p1hdMul_smoothAt contMDiffAt_const
        (p1hdAff_smoothAt (k.smul h1) (k.smul h2))).congr_of_eventuallyEq (f := fun y =>
          p1hdMul c₁ (p1hdAff ((1 - χ y : ℝ) • l y) ((1 - χ y : ℝ) • b y))) ?_
      filter_upwards [hWo.mem_nhds hyW] with w hw using hcW w hw
    · refine (hc y).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hyW (hχW h)] with w hw
      exact hcz w (image_eq_zero_of_notMem_tsupport hw)
  · by_cases hyW : y ∈ W
    · rw [hcW y hyW, p1Mob_p1hdMul, p1hdAff_pt2, (hW hyW).1.2]
    · rw [show c' y = c y from if_neg hyW]
  · filter_upwards [hWo.mem_nhds hpW, hχ1] with y hy hy1
    rw [hcW y hy, hy1, sub_self, zero_smul, zero_smul, p1hdAff_zero, p1hdMul_std]
  · by_cases hyW : y ∈ W
    · rw [hcW y hyW]
      have h1 : P1hdIsRot (p1hdAff (l y) (b y)) := by
        rw [(hW hyW).1.1.2.2]; exact hr1.inv.mul (hr y)
      obtain ⟨h2, h3⟩ := p1hdAff_rot h1
      rw [h3, smul_zero]
      exact hr1.mul (p1hdAff_isRot (by simp [h2]))
    · rw [show c' y = c y from if_neg hyW]; exact hr y

end Aff
/-! ## 3. The lifting lemmas -/

section Lift

/-- On a connected surface the class `[ℙ¹]` is the condition that the area is that of `S²`. -/
lemma p1hd_class_conn {m : ℕ} (X : NodalSurface m) [PreconnectedSpace X.S] (u : X.S → S2)
    (x : X.S) :
    P1soClass X u ↔ X.area omS2 u x = p1soA := by
  have h1 : ∀ C : ConnectedComponents X.S, C = ConnectedComponents.mk x := fun C => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
    exact ConnectedComponents.coe_eq_coe.2
      ((PreconnectedSpace.connectedComponent_eq_univ y).trans
        (PreconnectedSpace.connectedComponent_eq_univ x).symm)
  unfold P1soClass
  rw [finsum_eq_single _ (ConnectedComponents.mk x) fun C hC => absurd (h1 C) hC,
    p1so_area_congr_comp (p1so_out_comp x)]

lemma p1hd_class_iff (u : S2 → S2) :
    P1soClass sphere3 u ↔ sphere3.area omS2 u (pt 0) = p1soA :=
  have : PreconnectedSpace sphere3.S := inferInstanceAs (PreconnectedSpace S2)
  p1hd_class_conn sphere3 u (pt 0)

/-- **The lifting lemma for the main component**, with rotations: `u(y) = M_{c₀}(M_{c(y)}(y))` with
rotations `M_{c(y)}` which are the identity near `p`. -/
theorem p1hd_lift_main_rot {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hcl : P1soClass sphere3 u) {c₀ : p1Conf3} {p : S2} (h : ∀ᶠ y in 𝓝 p, u y = p1Mob c₀ y) :
    ∃ c : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c ∧ (∀ y, P1hdIsRot (c y)) ∧
      (∀ y, p1Mob (p1hdMul c₀ (c y)) y = u y) ∧ ∀ᶠ y in 𝓝 p, c y = p1Std := by
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun y => p1Mob (p1hdInv c₀) (u y) := fun y =>
    p1hd_mob_smoothAt contMDiffAt_const (hu y)
  have ha : sphere3.area omS2 (fun y => p1Mob (p1hdInv c₀) (u y)) (pt 0) =
      sphere3.area omS2 (id : S2 → S2) (pt 0) :=
    (p1hd_area_mob hu _ _).trans ((p1hd_class_iff u).1 hcl)
  obtain ⟨c, hc, hcr, hcu, hcp⟩ := p1hd_lift_rot_at (p := p) hs contMDiff_id (h.mono fun y hy => by
    rw [hy, p1Mob_p1hdInv, p1MobInv_p1Mob]; rfl) ha
  refine ⟨c, hc, hcr, fun y => ?_, hcp⟩
  have := hcu y
  rw [id] at this
  rw [p1Mob_p1hdMul, this, p1Mob_p1hdInv, p1Mob_p1MobInv]

/-- **The lifting lemma for the main component.**  A smooth map `u : S² → S²` of the class `[ℙ¹]`
which is the Möbius map `M_{c₀}` near `e₂` is `y ↦ M_{c(y)}(y)`, `c` smooth, `c = c₀` near `e₂`. -/
theorem p1hd_lift_main {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hcl : P1soClass sphere3 u) {c₀ : p1Conf3} (h : ∀ᶠ y in 𝓝 (pt 2 : S2), u y = p1Mob c₀ y) :
    ∃ c : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c ∧ (∀ y, p1Mob (c y) y = u y) ∧
      ∀ᶠ y in 𝓝 (pt 2 : S2), c y = c₀ := by
  obtain ⟨c, hc, -, hcu, hcp⟩ := p1hd_lift_main_rot hu hcl h
  exact ⟨fun y => p1hdMul c₀ (c y), fun y => p1hdMul_smoothAt contMDiffAt_const (hc y), hcu,
    hcp.mono fun y hy => by
      change p1hdMul c₀ (c y) = c₀
      rw [hy, p1hdMul_std]⟩

/-- **A smooth map of area zero** is `y ↦ M_{c(y)}(e₂)` for a smooth family of rotations. -/
theorem p1hd_lift_zero {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (h0 : sphere3.area omS2 u (pt 0) = 0) :
    ∃ c : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c ∧ (∀ y, P1hdIsRot (c y)) ∧
      ∀ y, p1Mob (c y) (pt 2) = u y := by
  have hn : ∀ y : S2, inner ℝ (y : E3) y = 1 := fun y => by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  set q : S2 := u (pt 2) with hq
  have huc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ fun y => (u y : E3) :=
    (contMDiff_coe_sphere (n := 2)).comp hu
  have hN : IsOpen {y : S2 | 1 / 2 < inner ℝ (q : E3) (u y)} :=
    isOpen_lt continuous_const (continuous_const.inner huc.continuous)
  obtain ⟨χ, hχ, hχ1, hχN, hχ01⟩ : ∃ χ : S2 → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ᶠ y in 𝓝 (pt 2 : S2), χ y = 1) ∧ tsupport χ ⊆ {y : S2 | 1 / 2 < inner ℝ (q : E3) (u y)} ∧
      ∀ y, χ y ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨χ, h1, h2, h3, h4⟩ := p1na_exists_cutoff sphere3 (K := {(pt 2 : S2)}) (O := _)
      isClosed_singleton hN (singleton_subset_iff.2 (by
        change 1 / 2 < inner ℝ (q : E3) (u (pt 2))
        rw [← hq, hn]; norm_num))
    exact ⟨χ, h1, h2 _ rfl, h3, h4⟩
  -- the map `u`, cut off to a map with values in the hemisphere about `q`
  set x : S2 → E3 := fun y => (q : E3) + χ y • ((u y : E3) - q) with hx
  have hxq : ∀ y, 0 < inner ℝ (q : E3) (x y) := fun y => by
    simp only [hx, inner_add_right, inner_smul_right, inner_sub_right, hn]
    by_cases h : y ∈ tsupport χ
    · have h1 : 1 / 2 < inner ℝ (q : E3) (u y) := hχN h
      obtain ⟨h2, h3⟩ := hχ01 y
      nlinarith
    · rw [image_eq_zero_of_notMem_tsupport h]; norm_num
  have hx0 : ∀ y, x y ≠ 0 := fun y h => by
    have := hxq y
    rw [h, inner_zero_right] at this
    exact lt_irrefl _ this
  have hxs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ x :=
    contMDiff_const.add (hχ.smul (huc.sub contMDiff_const))
  have hmem : ∀ y, ‖x y‖⁻¹ • x y ∈ Metric.sphere (0 : E3) 1 := fun y => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hx0 y))]
  set w : S2 → S2 := Set.codRestrict (fun y => ‖x y‖⁻¹ • x y) _ hmem with hw
  have hws : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ w := by
    refine ContMDiff.codRestrict_sphere (n := 2) (f := fun y => ‖x y‖⁻¹ • x y) (fun y => ?_) hmem
    have k : ContDiffAt ℝ ∞ (fun v : E3 => ‖v‖⁻¹ • v) (x y) :=
      ((contDiffAt_norm ℝ (hx0 y)).inv (norm_ne_zero_iff.2 (hx0 y))).smul contDiffAt_id
    exact k.contMDiffAt.comp y (hxs y)
  have hwq : ∀ y, 0 < inner ℝ (q : E3) (w y) := fun y => by
    change 0 < inner ℝ (q : E3) (‖x y‖⁻¹ • x y)
    rw [inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hx0 y))) (hxq y)
  have hw0 : sphere3.area omS2 w (pt 0) = 0 := p1hd_area_off hws (q := q) (fun y h => by
    have := hwq y
    rw [h, coe_neg_sphere, inner_neg_right, hn] at this
    linarith) _
  have huw : ∀ᶠ y in 𝓝 (pt 2 : S2), u y = w y := hχ1.mono fun y hy => Subtype.ext (by
    change (u y : E3) = ‖x y‖⁻¹ • x y
    have : x y = u y := by simp only [hx, hy, one_smul, add_sub_cancel]
    rw [this, norm_eq_of_mem_sphere, inv_one, one_smul])
  obtain ⟨c₁, h1, h1r, h1q, -, -⟩ := p1hd_min_family (p := fun _ => q) contMDiff_const hws
    fun y => (by linarith [hwq y] : (0 : ℝ) < _).ne'
  obtain ⟨c₂, h2, h2r, h2q, -⟩ := p1hd_lift_rot_at hu hws huw (h0.trans hw0.symm)
  obtain ⟨ρ, hρ, hρq⟩ := p1hd_exists_rot (pt 2) q
  refine ⟨fun y => p1hdMul (c₂ y) (p1hdMul (c₁ y) ρ), fun y =>
    p1hdMul_smoothAt (h2 y) (p1hdMul_smoothAt (h1 y) contMDiffAt_const),
    fun y => (h2r y).mul ((h1r y).mul hρ), fun y => ?_⟩
  rw [p1Mob_p1hdMul, p1Mob_p1hdMul, hρq, h1q, h2q]

/-- **The lifting lemma for the components of degree zero**, for any finite set `F`; if the
prescribed values are rotations, all values are rotations. -/
theorem p1hd_lift_ghost_rot {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (h0 : sphere3.area omS2 u (pt 0) = 0) (F : Finset S2) (c₀ : S2 → p1Conf3)
    (h : ∀ p ∈ F, ∀ᶠ y in 𝓝 p, u y = p1Mob (c₀ p) (pt 2)) :
    ∃ c : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c ∧ (∀ y, p1Mob (c y) (pt 2) = u y) ∧
      (∀ p ∈ F, ∀ᶠ y in 𝓝 p, c y = c₀ p) ∧
      ((∀ p ∈ F, P1hdIsRot (c₀ p)) → ∀ y, P1hdIsRot (c y)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨c, hc, hcr, hcu⟩ := p1hd_lift_zero hu h0
    exact ⟨c, hc, hcu, fun p hp => absurd hp (Finset.notMem_empty p), fun _ => hcr⟩
  | insert p s hps ih =>
    obtain ⟨c, hc, hcu, hcs, hcr⟩ := ih fun q hq => h q (Finset.mem_insert_of_mem hq)
    obtain ⟨V, W, hV, hW, hpV, hsW, hVW⟩ := SeparatedNhds.of_isCompact_isCompact
      (isCompact_singleton (x := p)) s.finite_toSet.isCompact (disjoint_singleton_left.2 hps)
    obtain ⟨c', h1, h2, h3, h4, h5⟩ := p1hd_straight hc (p := p) (c₁ := c₀ p)
      ((h p (Finset.mem_insert_self p s)).mono fun y hy => by rw [hcu, hy])
      (hV.mem_nhds (hpV rfl))
    refine ⟨c', h1, fun y => (h2 y).trans (hcu y), fun q hq => ?_, fun hr => h5 (hcr fun q hq =>
      hr q (Finset.mem_insert_of_mem hq)) (hr p (Finset.mem_insert_self p s))⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact h4
    · filter_upwards [hcs q hq, hW.mem_nhds (hsW hq)] with y hy hyW
      rw [h3 y fun hyV => disjoint_left.1 hVW hyV hyW, hy]

/-- **The lifting lemma for the components of degree zero.**  A smooth map `u : S² → S²` of area
`0` which is constant near the points of `F`, `u = M_{c₀(p)}(e₂)` near `p`, is `y ↦ M_{c(y)}(e₂)`
with `c` smooth and `c = c₀(p)` near every `p ∈ F`. -/
theorem p1hd_lift_ghost {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (h0 : sphere3.area omS2 u (pt 0) = 0) {F : Finset S2} (_hF : F.card ≤ 2) (c₀ : S2 → p1Conf3)
    (h : ∀ p ∈ F, ∀ᶠ y in 𝓝 p, u y = p1Mob (c₀ p) (pt 2)) :
    ∃ c : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c ∧ (∀ y, p1Mob (c y) (pt 2) = u y) ∧
      ∀ p ∈ F, ∀ᶠ y in 𝓝 p, c y = c₀ p := by
  obtain ⟨c, h1, h2, h3, -⟩ := p1hd_lift_ghost_rot hu h0 F c₀ h
  exact ⟨c, h1, h2, h3⟩

/-- **Lifts of nearby maps.**  Let `c` be a smooth family and `u`, `v` smooth maps such that
`M_{c(y)}⁻¹(u(y))` is nowhere antipodal to `v(y)`.  Then `u(y) = M_{c'(y)}(v(y))` for the family
`M_{c'(y)} = M_{c(y)} ∘ ρ(y)`, `ρ(y)` the minimal rotation carrying `v(y)` to `M_{c(y)}⁻¹(u(y))`;
`c' = c` at the points where `u(y) = M_{c(y)}(v(y))` already. -/
theorem p1hd_lift_near {c : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c) {u v : S2 → S2}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v)
    (hd : ∀ y, 1 + inner ℝ (v y : E3) (p1MobInv (c y) (u y)) ≠ 0) :
    ∃ ρ : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ ρ ∧ (∀ y, P1hdIsRot (ρ y)) ∧
      ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (fun y => p1hdMul (c y) (ρ y)) ∧
      (∀ y, p1Mob (p1hdMul (c y) (ρ y)) (v y) = u y) ∧
      (∀ y w, ((p1Mob (ρ y) w : S2) : E3) = p1hdMinL (v y) (p1MobInv (c y) (u y)) w) ∧
      ∀ y, p1Mob (c y) (v y) = u y → p1hdMul (c y) (ρ y) = c y := by
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := p1hd_min_family hv
    (q := fun y => p1MobInv (c y) (u y)) (fun y => p1hd_mobInv_smoothAt (hc y) (hu y)) hd
  refine ⟨ρ, h1, h2, fun y => p1hdMul_smoothAt (hc y) (h1 y), fun y => ?_, h4, fun y hy => ?_⟩
  · rw [p1Mob_p1hdMul, h3, p1Mob_p1MobInv]
  · rw [h5 y (by rw [← hy, p1MobInv_p1Mob]), p1hdMul_std]

end Lift

end GWMemoir
