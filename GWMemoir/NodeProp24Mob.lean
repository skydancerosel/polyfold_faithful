import GWMemoir.NodeDef212
import GWMemoir.NodeSaMfdMob

/-!
# Normal forms of four-pointed spheres and of `twoSpheres` with moved marked points

This file collects the Möbius normalizations used in `NodeProp24` to compare the basis
`V(α, U, D, ε)` of Memoir Proposition 2.4 with the cross-ratio topology of `NodeDef212`.

* `nodeProp24_mobD`: the Möbius map `z ↦ (pz + q)/(rz + t)` (`pt - qr ≠ 0`, any `r`) as a
  `j`-holomorphic diffeomorphism of `S²`.  For `r = 0` it is the composite of `z ↦ 1/z` and
  `w ↦ (qw + p)/(tw + r)`.
* `nodeProp24_sphere P`: the Riemann sphere with four distinct marked points `P`.
* **`nodeProp24_normalize`**: if `P₀, P₂, P₃ ≠ -e₂` and `P₁ ≠ e₂`, then `(S², j, P)` is
  isomorphic to the normal form `S(κ)` of `NodeDef212`, where `κ` is the cross-ratio
  `κ = (z₃ - z₂)(z₀ w₁ - 1)/((z₃ w₁ - 1)(z₀ - z₂))` with `z_i = χ(P_i)` and `w₁ = σ(P₁)`.  It is
  the image of `P₃` under the Möbius map sending `P₀, P₁, P₂` to `1, ∞, 0`.
* `nodeProp24_two P`: the nodal surface `twoSpheres` with the marked points moved to
  `P₀, P₁` on the first sphere and `P₂, P₃` on the second.  **`nodeProp24_two_iso`**: it is
  isomorphic to `twoSpheres` when the points are distinct from `±e₂`.  On each sphere a Möbius map
  keeps the nodal point `e₂` in place and sends the two marked points to `e₀, e₁`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. Möbius maps with any `r` -/

section Mob

variable {p q r t : ℂ}

lemma nodeProp24_t_ne (hr : r = 0) (hd : p * t - q * r ≠ 0) : t ≠ 0 := by
  rintro rfl; apply hd; simp [hr]

lemma nodeProp24_det_swap (hd : p * t - q * r ≠ 0) : q * r - p * t ≠ 0 := by
  intro h; apply hd; linear_combination -h

lemma nodeProp24_det01 : (0 : ℂ) * 0 - 1 * 1 ≠ 0 := by norm_num

/-- **The Möbius map `z ↦ (pz + q)/(rz + t)`, `pt - qr ≠ 0`, as a diffeomorphism of `S²`.**
For `r ≠ 0` it is `nodeSaMfd_mobD`; for `r = 0` it is `w ↦ (qw + p)/(tw + r)` after `z ↦ 1/z`. -/
def nodeProp24_mobD (hd : p * t - q * r ≠ 0) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  if hr : r = 0 then
    (nodeSaMfd_mobD (p := 0) (q := 1) (r := 1) (t := 0) one_ne_zero nodeProp24_det01).trans
      (nodeSaMfd_mobD (p := q) (q := p) (r := t) (t := r) (nodeProp24_t_ne hr hd)
        (nodeProp24_det_swap hd))
  else nodeSaMfd_mobD hr hd

variable (hd : p * t - q * r ≠ 0)

lemma nodeProp24_mobD_of_r0 (hr : r = 0) (y : S2) :
    nodeProp24_mobD hd y = nodeSaMfd_mob q p t r (nodeSaMfd_mob 0 1 1 0 y) := by
  unfold nodeProp24_mobD; rw [dif_pos hr]; rfl

lemma nodeProp24_mobD_of_rne (hr : r ≠ 0) (y : S2) :
    nodeProp24_mobD hd y = nodeSaMfd_mob p q r t y := by
  unfold nodeProp24_mobD; rw [dif_neg hr]; rfl

/-- The value of the Möbius map at a point `y ≠ ∞` which is not the pole. -/
theorem nodeProp24_mobD_apply {y : S2} (hy : y ≠ -pt 2)
    (hden : r * nodeU_chart y + t ≠ 0) :
    nodeProp24_mobD hd y =
      nodeU_chart.symm ((p * nodeU_chart y + q) / (r * nodeU_chart y + t)) := by
  by_cases hr : r = 0
  · have ht := nodeProp24_t_ne hr hd
    rw [nodeProp24_mobD_of_r0 hd hr]
    by_cases hz : nodeU_chart y = 0
    · rw [nodeSaMfd_mob_pole hy (by rw [hz]; simp), nodeSaMfd_mob_neg, hz, hr]
      congr 1; simp
    · have h1 : nodeU_chart y ≠ -0 / 1 := by simpa using hz
      rw [nodeSaMfd_mob_of hy h1]
      have h2 : nodeU_chart (nodeU_chart.symm (nodeSaMfd_F 0 1 1 0 (nodeU_chart y))) ≠ -r / t := by
        rw [nodeSa_chi_chi_symm, hr]; simp [nodeSaMfd_F, hz]
      rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne _) h2, nodeSa_chi_chi_symm]
      congr 1
      simp only [nodeSaMfd_F, hr, zero_mul, zero_add, one_mul, add_zero]
      field_simp
      ring
  · rw [nodeProp24_mobD_of_rne hd hr]
    have h1 : nodeU_chart y ≠ -t / r := by
      intro h; apply hden; rw [h]; field_simp; ring
    rw [nodeSaMfd_mob_of hy h1]; rfl

/-- For `r = 0` the Möbius map keeps `∞ = -e₂` in place. -/
lemma nodeProp24_mobD_neg_of_r0 (hr : r = 0) : nodeProp24_mobD hd (-pt 2) = -pt 2 := by
  have ht := nodeProp24_t_ne hr hd
  rw [nodeProp24_mobD_of_r0 hd hr, nodeSaMfd_mob_neg, zero_div, nodeSa_chi_symm_zero]
  refine nodeSaMfd_mob_pole nodeSa_pt2_ne_neg ?_
  rw [holChart_neg_pt2, hr]; simp

/-- For `r ≠ 0` the pole `-t/r` goes to `∞ = -e₂`. -/
lemma nodeProp24_mobD_pole (hr : r ≠ 0) {y : S2} (hy : y ≠ -pt 2)
    (h : r * nodeU_chart y + t = 0) : nodeProp24_mobD hd y = -pt 2 := by
  rw [nodeProp24_mobD_of_rne hd hr]
  refine nodeSaMfd_mob_pole hy ?_
  rw [eq_div_iff hr]; linear_combination h

/-- **The Möbius map is `j`-holomorphic.** -/
theorem nodeProp24_mobD_holo (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeProp24_mobD hd) y).comp (jStdMap y) =
      (jStdMap (nodeProp24_mobD hd y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeProp24_mobD hd) y) := by
  by_cases hr : r = 0
  · have ht := nodeProp24_t_ne hr hd
    set A := nodeSaMfd_mobD (p := 0) (q := 1) (r := 1) (t := 0) one_ne_zero nodeProp24_det01
    set B := nodeSaMfd_mobD (p := q) (q := p) (r := t) (t := r) ht (nodeProp24_det_swap hd)
    have e : (nodeProp24_mobD hd : S2 → S2) = B ∘ A := by
      unfold nodeProp24_mobD; rw [dif_pos hr]; rfl
    have hA : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) A y := A.contMDiff.mdifferentiable (by simp) _
    have hB : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) B (A y) :=
      B.contMDiff.mdifferentiable (by simp) _
    have hAj := (nodeSaMfd_mob_smooth (p := 0) (q := 1) (r := 1) (t := 0) one_ne_zero
      nodeProp24_det01 y).2
    have hBj := (nodeSaMfd_mob_smooth (p := q) (q := p) (r := t) (t := r) ht
      (nodeProp24_det_swap hd) (A y)).2
    rw [e, mfderiv_comp y hB hA]
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A y (jStdMap y v) =
        jStdMap (A y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A y v) := congrArg (fun L => L v) hAj
    have h2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B (A y) (jStdMap (A y)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A y v)) = jStdMap (B (A y))
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B (A y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A y v)) :=
      congrArg (fun L => L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A y v)) hBj
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B (A y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A y (jStdMap y v)) =
      jStdMap (B (A y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B (A y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A y v))
    rw [h1]
    exact h2
  · have e : (nodeProp24_mobD hd : S2 → S2) = nodeSaMfd_mob p q r t := by
      unfold nodeProp24_mobD; rw [dif_neg hr]; rfl
    rw [e]
    exact (nodeSaMfd_mob_smooth hr hd y).2

end Mob

/-! ## 2. Four-pointed spheres -/

/-- **The Riemann sphere `(S², j, P, ∅)` with four distinct marked points.** -/
def nodeProp24_sphere (P : Fin 4 → S2) (hP : Injective P) : NodalSurface 4 where
  S := S2
  j := jStd
  marked := ⟨P, hP⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := by simp
  disjoint := by simp
  marked_not_nodal := by simp
  connected := connectedSpace_quot _

/-- A Möbius map carrying the marked points `P` to `P'` is an isomorphism. -/
def nodeProp24_mobIso {p q r t : ℂ} (hd : p * t - q * r ≠ 0) {P P' : Fin 4 → S2}
    (hP : Injective P) (hP' : Injective P') (h : ∀ i, nodeProp24_mobD hd (P i) = P' i) :
    (nodeProp24_sphere P hP).Iso (nodeProp24_sphere P' hP') where
  φ := nodeProp24_mobD hd
  holo := nodeProp24_mobD_holo hd
  marked := h
  nodes := by simp [nodeProp24_sphere]

/-- The normal form `S(κ)` is the sphere with the marked points `e₀, -e₂, e₂, χ⁻¹(κ)`. -/
lemma nodeProp24_sph_eq {κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1) :
    nodeDef212_sph κ h0 h1 =
      nodeProp24_sphere (nodeDef212_pts κ) (nodeDef212_pts_injective h0 h1) :=
  rfl

/-- **The cross-ratio** `(z₃ - z₂)(z₀ w₁ - 1)/((z₃ w₁ - 1)(z₀ - z₂))` of four points with
coordinates `z₀, z₂, z₃` in `χ` and `w₁` in `σ`: the image of the fourth point under the Möbius map
sending the first three to `1, ∞, 0`. -/
def nodeProp24_cr (z0 w1 z2 z3 : ℂ) : ℂ := (z3 - z2) * (z0 * w1 - 1) / ((z3 * w1 - 1) * (z0 - z2))

/-- The cross-ratio of four points of `S²`. -/
def nodeProp24_crP (P : Fin 4 → S2) : ℂ :=
  nodeProp24_cr (nodeU_chart (P 0)) (sig (P 1)) (nodeU_chart (P 2)) (nodeU_chart (P 3))

lemma nodeProp24_sig_symm_sig {y : S2} (hy : y ≠ pt 2) : sig.symm (sig y) = y :=
  sig.left_inv ((mem_sig_source_iff y).2 hy)

lemma nodeProp24_eq_neg_of_sig {y : S2} (hy : y ≠ pt 2) (h : sig y = 0) : y = -pt 2 := by
  rw [← nodeProp24_sig_symm_sig hy, h, nodeSa_sig_symm_zero]

lemma nodeProp24_chi_of_sig {y : S2} (hy : y ≠ pt 2) (h : sig y ≠ 0) :
    y ≠ -pt 2 ∧ nodeU_chart y = (sig y)⁻¹ := by
  have hn : y ≠ -pt 2 := by rintro rfl; exact h nodeSa_sig_neg_pt2
  exact ⟨hn, by rw [nodeSa_sig_eq_inv hn hy, inv_inv]⟩

/-- `χ(y) σ(y') ≠ 1` for distinct points `y ≠ ∞`, `y' ≠ 0`. -/
lemma nodeProp24_chi_sig_ne {y y' : S2} (hy : y ≠ -pt 2) (hy' : y' ≠ pt 2) (hne : y ≠ y') :
    nodeU_chart y * sig y' ≠ 1 := by
  intro h
  have hs : sig y' ≠ 0 := by rintro h'; rw [h', mul_zero] at h; exact zero_ne_one h
  obtain ⟨hn, hc⟩ := nodeProp24_chi_of_sig hy' hs
  apply hne
  refine nodeSa_chi_injOn hy hn ?_
  rw [hc]
  exact eq_inv_of_mul_eq_one_left h

/-- **Normal form of a four-pointed sphere**: if `P₀, P₂, P₃ ≠ ∞` and `P₁ ≠ 0`, the Möbius map
sending `P₀, P₁, P₂` to `1, ∞, 0` is an isomorphism onto `S(κ)`, `κ` the cross-ratio. -/
theorem nodeProp24_normalize {P : Fin 4 → S2} (hP : Injective P) (h0 : P 0 ≠ -pt 2)
    (h1 : P 1 ≠ pt 2) (h2 : P 2 ≠ -pt 2) (h3 : P 3 ≠ -pt 2) :
    ∃ (hk0 : nodeProp24_crP P ≠ 0) (hk1 : nodeProp24_crP P ≠ 1),
      Nonempty ((nodeProp24_sphere P hP).Iso (nodeDef212_sph (nodeProp24_crP P) hk0 hk1)) := by
  set z0 := nodeU_chart (P 0) with hz0
  set w1 := sig (P 1) with hw1
  set z2 := nodeU_chart (P 2) with hz2
  set z3 := nodeU_chart (P 3) with hz3
  have d0 : z0 * w1 - 1 ≠ 0 :=
    sub_ne_zero.2 (nodeProp24_chi_sig_ne h0 h1 (hP.ne (by decide)))
  have d2 : z2 * w1 - 1 ≠ 0 :=
    sub_ne_zero.2 (nodeProp24_chi_sig_ne h2 h1 (hP.ne (by decide)))
  have d3 : z3 * w1 - 1 ≠ 0 :=
    sub_ne_zero.2 (nodeProp24_chi_sig_ne h3 h1 (hP.ne (by decide)))
  have d02 : z0 - z2 ≠ 0 := fun h => hP.ne (by decide : (0 : Fin 4) ≠ 2)
    (nodeSa_chi_injOn h0 h2 (sub_eq_zero.1 h))
  have hd : (z0 * w1 - 1) * -(z0 - z2) - -z2 * (z0 * w1 - 1) * (w1 * (z0 - z2)) ≠ 0 := by
    have e : (z0 * w1 - 1) * -(z0 - z2) - -z2 * (z0 * w1 - 1) * (w1 * (z0 - z2)) =
        (z0 * w1 - 1) * (z0 - z2) * (z2 * w1 - 1) := by ring
    rw [e]; exact mul_ne_zero (mul_ne_zero d0 d02) d2
  set N := nodeProp24_mobD hd
  have v0 : N (P 0) = pt 0 := by
    have hden : w1 * (z0 - z2) * z0 + -(z0 - z2) ≠ 0 := by
      rw [show w1 * (z0 - z2) * z0 + -(z0 - z2) = (z0 - z2) * (z0 * w1 - 1) by ring]
      exact mul_ne_zero d02 d0
    rw [nodeProp24_mobD_apply hd h0 hden, ← nodeSa_chi_symm_one]
    congr 1
    rw [div_eq_one_iff_eq hden]; ring
  have v2 : N (P 2) = pt 2 := by
    have hden : w1 * (z0 - z2) * z2 + -(z0 - z2) ≠ 0 := by
      rw [show w1 * (z0 - z2) * z2 + -(z0 - z2) = (z0 - z2) * (z2 * w1 - 1) by ring]
      exact mul_ne_zero d02 d2
    rw [nodeProp24_mobD_apply hd h2 hden, ← nodeSa_chi_symm_zero]
    congr 1
    rw [div_eq_zero_iff]; left; ring
  have v3 : N (P 3) = nodeU_chart.symm (nodeProp24_crP P) := by
    have hden : w1 * (z0 - z2) * z3 + -(z0 - z2) ≠ 0 := by
      rw [show w1 * (z0 - z2) * z3 + -(z0 - z2) = (z0 - z2) * (z3 * w1 - 1) by ring]
      exact mul_ne_zero d02 d3
    rw [nodeProp24_mobD_apply hd h3 hden]
    congr 1
    rw [nodeProp24_crP, nodeProp24_cr, div_eq_div_iff hden (mul_ne_zero d3 d02)]
    ring
  have v1 : N (P 1) = -pt 2 := by
    by_cases hw : w1 = 0
    · have hP1 := nodeProp24_eq_neg_of_sig h1 hw
      rw [hP1]
      exact nodeProp24_mobD_neg_of_r0 hd (by rw [hw, zero_mul])
    · obtain ⟨hn, hc⟩ := nodeProp24_chi_of_sig h1 hw
      refine nodeProp24_mobD_pole hd (mul_ne_zero hw d02) hn ?_
      rw [hc, ← hw1]; field_simp; ring
  have hk0 : nodeProp24_crP P ≠ 0 := by
    intro h
    have : N (P 3) = N (P 2) := by rw [v3, v2, h, nodeSa_chi_symm_zero]
    exact hP.ne (by decide : (3 : Fin 4) ≠ 2) (N.injective this)
  have hk1 : nodeProp24_crP P ≠ 1 := by
    intro h
    have : N (P 3) = N (P 0) := by rw [v3, v0, h, nodeSa_chi_symm_one]
    exact hP.ne (by decide : (3 : Fin 4) ≠ 0) (N.injective this)
  refine ⟨hk0, hk1, ⟨?_⟩⟩
  rw [nodeProp24_sph_eq]
  refine nodeProp24_mobIso hd hP _ fun i => ?_
  fin_cases i
  exacts [v0, v1, v2, v3]

/-! ## 3. `twoSpheres` with moved marked points -/

lemma nodeProp24_two_inj {P : Fin 4 → S2} (h01 : P 0 ≠ P 1) (h23 : P 2 ≠ P 3) :
    Injective (![Sum.inl (P 0), Sum.inl (P 1), Sum.inr (P 2), Sum.inr (P 3)] : Fin 4 → S22) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- **`twoSpheres` with the marked points moved** to `P₀, P₁` on the first sphere and `P₂, P₃` on
the second (all different from the nodal point `e₂`). -/
def nodeProp24_two (P : Fin 4 → S2) (hc : ∀ i, P i ≠ pt 2) (h01 : P 0 ≠ P 1) (h23 : P 2 ≠ P 3) :
    NodalSurface 4 where
  S := S22
  j := jStd.sum jStd
  marked := ⟨![Sum.inl (P 0), Sum.inl (P 1), Sum.inr (P 2), Sum.inr (P 3)],
    nodeProp24_two_inj h01 h23⟩
  nodes := {s(Sum.inl (pt 2), Sum.inr (pt 2))}
  finite_nodes := twoSpheres.finite_nodes
  not_diag := twoSpheres.not_diag
  disjoint := twoSpheres.disjoint
  marked_not_nodal i p hp := by
    rw [mem_singleton_iff] at hp
    subst hp
    rw [Sym2.mem_iff]
    have := hc i
    fin_cases i <;> simp_all
  connected := twoSpheres.connected

/-- The Möbius map `z ↦ z/(αz + β)`: it keeps `0 = χ(e₂)` and sends `z₀, z₁` to `1, i`. -/
def nodeProp24_alpha (z0 z1 : ℂ) : ℂ := (z0 + Complex.I * z1) / (z0 - z1)

/-- The constant `β`. -/
def nodeProp24_beta (z0 z1 : ℂ) : ℂ := -(z0 * z1 * (1 + Complex.I)) / (z0 - z1)

lemma nodeProp24_one_add_I_ne : (1 : ℂ) + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma nodeProp24_beta_ne {z0 z1 : ℂ} (h0 : z0 ≠ 0) (h1 : z1 ≠ 0) (h01 : z0 - z1 ≠ 0) :
    1 * nodeProp24_beta z0 z1 - 0 * nodeProp24_alpha z0 z1 ≠ 0 := by
  rw [one_mul, zero_mul, sub_zero, nodeProp24_beta]
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero h0 h1) nodeProp24_one_add_I_ne)) h01

/-- **On one sphere: a Möbius map keeping `e₂` and sending `y₀, y₁` to `e₀, e₁`.** -/
theorem nodeProp24_fix2 {y0 y1 : S2} (hn0 : y0 ≠ -pt 2) (hn1 : y1 ≠ -pt 2) (h0 : y0 ≠ pt 2)
    (h1 : y1 ≠ pt 2) (h01 : y0 ≠ y1) :
    ∃ M : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞,
      (∀ y, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y).comp (jStdMap y) =
        (jStdMap (M y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y)) ∧
      M y0 = pt 0 ∧ M y1 = pt 1 ∧ M (pt 2) = pt 2 := by
  set z0 := nodeU_chart y0
  set z1 := nodeU_chart y1
  have hz0 : z0 ≠ 0 := fun h => h0 ((nodeSa_chi_eq_zero_iff hn0).1 h)
  have hz1 : z1 ≠ 0 := fun h => h1 ((nodeSa_chi_eq_zero_iff hn1).1 h)
  have hz01 : z0 - z1 ≠ 0 := fun h => h01 (nodeSa_chi_injOn hn0 hn1 (sub_eq_zero.1 h))
  have hd := nodeProp24_beta_ne hz0 hz1 hz01
  refine ⟨nodeProp24_mobD hd, nodeProp24_mobD_holo hd, ?_, ?_, ?_⟩
  · have hden : nodeProp24_alpha z0 z1 * z0 + nodeProp24_beta z0 z1 = z0 := by
      unfold nodeProp24_alpha nodeProp24_beta; field_simp; ring
    rw [nodeProp24_mobD_apply hd hn0 (by rw [hden]; exact hz0), hden, ← nodeSa_chi_symm_one]
    congr 1
    simp only [one_mul, add_zero]
    exact div_self hz0
  · have hden : nodeProp24_alpha z0 z1 * z1 + nodeProp24_beta z0 z1 = -Complex.I * z1 := by
      unfold nodeProp24_alpha nodeProp24_beta; field_simp; ring
    have hI : -Complex.I * z1 ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hz1
    rw [nodeProp24_mobD_apply hd hn1 (by rw [hden]; exact hI), hden, ← nodeSa_chi_symm_I]
    congr 1
    rw [div_eq_iff hI]
    linear_combination z1 * Complex.I_sq
  · have hb : nodeProp24_beta z0 z1 ≠ 0 := by simpa using hd
    have hden : nodeProp24_alpha z0 z1 * nodeU_chart (pt 2) + nodeProp24_beta z0 z1 ≠ 0 := by
      rw [holChart_neg_pt2, mul_zero, zero_add]; exact hb
    rw [nodeProp24_mobD_apply hd nodeSa_pt2_ne_neg hden, holChart_neg_pt2, ← nodeSa_chi_symm_zero]
    congr 1; simp

lemma nodeProp24_mfderiv_sum_inl (A B : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr A B) (Sum.inl x) : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) A x := by
  rw [mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M' := S2)]
  have hinl : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (@Sum.inl S2 S2) (A x) :=
    ((ContMDiff.inl (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) (n := ∞)).mdifferentiable
      (by simp) _)
  have hA : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) A x := A.contMDiff.mdifferentiable (by simp) _
  have e : (Diffeomorph.sumCongr A B : S22 → S22) ∘ Sum.inl = Sum.inl ∘ A := rfl
  rw [e, mfderiv_comp x hinl hA, mfderiv_sumInl (p := Sum.inl (A x))]
  rfl

lemma nodeProp24_mfderiv_sum_inr (A B : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr A B) (Sum.inr x) : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B x := by
  rw [mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M := S2)]
  have hinr : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (@Sum.inr S2 S2) (B x) :=
    ((ContMDiff.inr (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) (n := ∞)).mdifferentiable
      (by simp) _)
  have hB : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) B x := B.contMDiff.mdifferentiable (by simp) _
  have e : (Diffeomorph.sumCongr A B : S22 → S22) ∘ Sum.inr = Sum.inr ∘ B := rfl
  rw [e, mfderiv_comp x hinr hB, mfderiv_sumInr]
  rfl

/-- **`twoSpheres` with moved marked points is isomorphic to `twoSpheres`** (the points distinct
from `±e₂`): on each sphere a Möbius map keeps the nodal point `e₂` and sends the two marked
points to `e₀, e₁`. -/
theorem nodeProp24_two_iso {P : Fin 4 → S2} (hc : ∀ i, P i ≠ pt 2) (hn : ∀ i, P i ≠ -pt 2)
    (h01 : P 0 ≠ P 1) (h23 : P 2 ≠ P 3) :
    Nonempty ((nodeProp24_two P hc h01 h23).Iso twoSpheres) := by
  obtain ⟨A, hAj, hA0, hA1, hA2⟩ := nodeProp24_fix2 (hn 0) (hn 1) (hc 0) (hc 1) h01
  obtain ⟨B, hBj, hB0, hB1, hB2⟩ := nodeProp24_fix2 (hn 2) (hn 3) (hc 2) (hc 3) h23
  refine ⟨{ φ := Diffeomorph.sumCongr A B, holo := ?_, marked := ?_, nodes := ?_ }⟩
  · rintro (x | x)
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr A B) (Sum.inl x)).comp
          (jStdMap x) = (jStdMap (A x)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr A B) (Sum.inl x))
      rw [nodeProp24_mfderiv_sum_inl]; exact hAj x
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr A B) (Sum.inr x)).comp
          (jStdMap x) = (jStdMap (B x)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr A B) (Sum.inr x))
      rw [nodeProp24_mfderiv_sum_inr]; exact hBj x
  · intro i
    fin_cases i
    · change Sum.inl (A (P 0)) = Sum.inl (pt 0); rw [hA0]
    · change Sum.inl (A (P 1)) = Sum.inl (pt 1); rw [hA1]
    · change Sum.inr (B (P 2)) = Sum.inr (pt 0); rw [hB0]
    · change Sum.inr (B (P 3)) = Sum.inr (pt 1); rw [hB1]
  · change Sym2.map (Diffeomorph.sumCongr A B) '' {s(Sum.inl (pt 2), Sum.inr (pt 2))} =
      {s(Sum.inl (pt 2), Sum.inr (pt 2))}
    rw [image_singleton, Sym2.map_mk]
    change {s(Sum.inl (A (pt 2)), Sum.inr (B (pt 2)))} = _
    rw [hA2, hB2]

end GWMemoir
