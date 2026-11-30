import GWMemoir.GwIsoTorusModel
import GWMemoir.GwIsoAut

/-!
# The glued surface `S_a` at the self-node of `sphereNode` is a torus

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–14), Definitions 1.2, 1.3 (pp. 3–4) and Definition 3.9 (p. 67), at the nodal pair
`{e₂, -e₂}` of `sphereNode` (the sphere with the marked point `e₀`), for `0 < |a| < 1/2`.

The small disks are `D_x = {|χ| ≤ e^{-2π}}` at `x = e₂` (`χ = σ₋₁`, as for `nodeU_stdDisks`) and
`D_y = R(D_x) = {|σ| ≤ e^{-2π}}` at `y = -e₂` (`σ = σ₁ = χ ∘ R`, `R(z) = 1/z`, `gwIso_chi_R`).
The glued surface is `S_a = (S² \ (D_x ∪ D_y)) ∪ Z_a` (`gwIsoT_Sa`), with `Z_a = [0, R] × S¹`,
`R = φ(|a|)`, as for `twoSpheres` (`nodeU_Sa`).  A point `[s, t] ∈ Z_a` has the coordinate
`z = e^{-2π(s + 1 + it)}` in `D_x` and `w = e^{2π(s - R - 1) + 2πi(t - ϑ)}` in `D_y`, so the
gluing reads `z w = c(a)` with the gluing constant `c(a) = e^{-2π(R + 2)} a/|a|` of
`nodeSa_c` (`gwIsoT_gluing`).

* The core is the annulus `e^{-2π} < |χ| < e^{2π}` (`gwIsoT_core_iff`).
* `gwIsoT_P a`: the torus parameters `L = R + 2`, `ϑ = ϑ(a)`; `T_a = ℂ / (iℤ + (L + iϑ)ℤ)`.
* `gwIsoT_Pm`: the map `ℂ* → T_a`, `e^{-2πζ} ↦ π(ζ)`; **`gwIsoT_Pm_eq_iff`**: it identifies
  `z` and `z'` iff `z' = c(a)ⁿ z`, so `T_a = ℂ* / c(a)^ℤ`.
* **`gwIsoT_Phi_bijective`**: `Φ_a : S_a → T_a`, `p ↦ P(χ(p))` on the core and
  `[s, t] ↦ P(e^{-2π(s + 1 + it)})` on `Z_a`, is a bijection.
* `GwIsoTT e`: a set identified with `T_a`, with the transported topology, charts and complex
  structure; **`gwIsoT_surf`**: `S_a` as a noded Riemann surface with one marked point
  (`e₀`, in the core) and no nodal pairs.  It is compact and connected, its transition maps are
  translations (`gwIsoT_trans_eq`), and it is **not simply connected**
  (`gwIsoT_Sa_not_simplyConnected`), so its component is stable in the sense of
  `IsUnstableComponent` (`gwIsoT_surf_not_unstable`).
* `gwIsoT_witness`: at `a = 1/4`.

The genus of `NodalSurface.genusOf` (the rank of `H₁ = π₁^{ab}`) is not computed here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The core and the glued surface -/

/-- **The core of the self-node**, `S² \ (D_x ∪ D_y)` with `D_y = R(D_x)`. -/
def gwIsoT_Core : Type := {p : S2 // ¬ nodeSa_disc p ∧ ¬ nodeSa_disc (gwIso_R p)}

/-- **The glued surface** `S_a = (S² \ (D_x ∪ D_y)) ∪ Z_a`, `R = φ(|a|)`, as a set. -/
def gwIsoT_Sa (a : ℂ) : Type := gwIsoT_Core ⊕ Zcyl (glLength a)

lemma gwIsoT_R_eq_neg_iff (p : S2) : gwIso_R p = -pt 2 ↔ p = pt 2 := by
  constructor
  · intro h
    rw [← gwIso_R_R p, h, gwIso_R_neg_pt2]
  · rintro rfl; exact gwIso_R_pt2

lemma gwIsoT_exp_lt_inv {r : ℝ} (hr : 0 < r) :
    Real.exp (-2 * Real.pi) < r⁻¹ ↔ r < Real.exp (2 * Real.pi) := by
  rw [lt_inv_comm₀ (Real.exp_pos _) hr, ← Real.exp_neg]
  ring_nf

/-- **The core is the annulus** `e^{-2π} < |χ| < e^{2π}` (without `±e₂`). -/
lemma gwIsoT_core_iff (p : S2) :
    (¬ nodeSa_disc p ∧ ¬ nodeSa_disc (gwIso_R p)) ↔
      p ≠ -pt 2 ∧ p ≠ pt 2 ∧ Real.exp (-2 * Real.pi) < ‖nodeU_chart p‖ ∧
        ‖nodeU_chart p‖ < Real.exp (2 * Real.pi) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hn : p ≠ -pt 2 := by
      rintro rfl
      apply h2
      rw [gwIso_R_neg_pt2]
      exact nodeSa_disc_pt2
    have h2' : p ≠ pt 2 := by rintro rfl; exact h1 nodeSa_disc_pt2
    refine ⟨hn, h2', ?_, ?_⟩
    · rcases (nodeSa_not_disc_iff p).1 h1 with h | ⟨-, h⟩
      · exact absurd h hn
      · exact h
    · rcases (nodeSa_not_disc_iff _).1 h2 with h | ⟨-, h⟩
      · exact absurd ((gwIsoT_R_eq_neg_iff p).1 h) h2'
      · rw [gwIso_chi_R h2', nodeSa_sig_eq_inv hn h2', norm_inv] at h
        have hz : 0 < ‖nodeU_chart p‖ :=
          norm_pos_iff.2 fun h0 => h2' ((nodeSa_chi_eq_zero_iff hn).1 h0)
        exact (gwIsoT_exp_lt_inv hz).1 h
  · rintro ⟨hn, h2', hlo, hhi⟩
    refine ⟨(nodeSa_not_disc_iff p).2 (Or.inr ⟨hn, hlo⟩), (nodeSa_not_disc_iff _).2 (Or.inr ?_)⟩
    refine ⟨fun h => h2' ((gwIsoT_R_eq_neg_iff p).1 h), ?_⟩
    rw [gwIso_chi_R h2', nodeSa_sig_eq_inv hn h2', norm_inv]
    have hz : 0 < ‖nodeU_chart p‖ := (Real.exp_pos _).trans hlo
    exact (gwIsoT_exp_lt_inv hz).2 hhi

/-! ## 2. Logarithmic coordinates -/

/-- `e^{-2π(s + 1 + it)} e^{-2π(s' + 1 + it')} = e^{-2π((s + s' + 1) + 1 + i(t + t'))}`. -/
lemma gwIsoT_ep_mul (s s' : ℝ) (t t' : S1) :
    nodeU_ep (s, t) * nodeU_ep (s', t') = nodeU_ep (s + s' + 1, t + t') := by
  simp only [nodeU_ep]
  rw [neg_add, AddCircle.toCircle_add, Circle.coe_mul]
  have : Real.exp (-2 * Real.pi * (s + s' + 1 + 1)) =
      Real.exp (-2 * Real.pi * (s + 1)) * Real.exp (-2 * Real.pi * (s' + 1)) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]
  push_cast
  ring

lemma gwIsoT_ep_neg_one : nodeU_ep (-1, 0) = 1 := by
  simp [nodeU_ep]

/-- The logarithmic coordinates of `z ≠ 0`: `z = e^{-2π(q₁ + 1 + i q₂)}` (`gwIsoT_ep_q`). -/
def gwIsoT_q (z : ℂ) : ℝ × S1 :=
  (-Real.log ‖z‖ / (2 * Real.pi) - 1, ((-Complex.arg z / (2 * Real.pi) : ℝ) : S1))

lemma gwIsoT_ep_q {z : ℂ} (hz : z ≠ 0) : nodeU_ep (gwIsoT_q z) = z := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [gwIsoT_q, nodeU_ep, ← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have e1 : -2 * Real.pi * (-Real.log ‖z‖ / (2 * Real.pi) - 1 + 1) = Real.log ‖z‖ := by
    field_simp; ring
  have e2 : 2 * Real.pi / 1 * -(-Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
    field_simp
  simp only
  rw [e1, e2, Real.exp_log hnz]
  exact Complex.norm_mul_exp_arg_mul_I z

lemma gwIsoT_q_ep (q : ℝ × S1) : gwIsoT_q (nodeU_ep q) = q :=
  nodeU_ep_injective (gwIsoT_ep_q (nodeU_ep_ne_zero q))

lemma gwIsoT_norm_eq {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ = Real.exp (-2 * Real.pi * ((gwIsoT_q z).1 + 1)) := by
  conv_lhs => rw [← gwIsoT_ep_q hz]
  exact nodeU_norm_ep _

/-- `q(z z') = q(z) + q(z') + (1, 0)`. -/
lemma gwIsoT_q_mul {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    gwIsoT_q (z * z') =
      ((gwIsoT_q z).1 + (gwIsoT_q z').1 + 1, (gwIsoT_q z).2 + (gwIsoT_q z').2) := by
  conv_lhs => rw [← gwIsoT_ep_q hz, ← gwIsoT_ep_q hz', gwIsoT_ep_mul]
  exact gwIsoT_q_ep _

/-- `q(1/z) = -q(z) - (2, 0)`. -/
lemma gwIsoT_q_inv {z : ℂ} (hz : z ≠ 0) :
    gwIsoT_q z⁻¹ = (-(gwIsoT_q z).1 - 2, -(gwIsoT_q z).2) := by
  have h : nodeU_ep (gwIsoT_q z) * nodeU_ep (-(gwIsoT_q z).1 - 2, -(gwIsoT_q z).2) = 1 := by
    have e : ((gwIsoT_q z).1 + (-(gwIsoT_q z).1 - 2) + 1, (gwIsoT_q z).2 + -(gwIsoT_q z).2) =
        ((-1 : ℝ), (0 : S1)) := Prod.ext (by simp only; ring) (by simp)
    rw [gwIsoT_ep_mul, e, gwIsoT_ep_neg_one]
  rw [gwIsoT_ep_q hz] at h
  rw [← gwIsoT_q_ep (-(gwIsoT_q z).1 - 2, -(gwIsoT_q z).2), eq_inv_of_mul_eq_one_right h]

/-! ## 3. The torus `T_a` and the map `ℂ* → T_a` -/

/-- **The torus parameters of `S_a`**: `L = R + 2` (`R = φ(|a|)`, `R > 4` for
`0 < |a| < 1/2`), `ϑ = ϑ(a)` the twist (`a = |a| e^{-2πiϑ}`). -/
def gwIsoT_P (a : ℂ) : GwIsoTP := ⟨max (glLength a + 2) 1, glTwist a, le_max_right _ _⟩

lemma gwIsoT_P_L {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (gwIsoT_P a).L = glLength a + 2 :=
  max_eq_left (by linarith [four_lt_glLength ha0 ha])

variable (P : GwIsoTP)

/-- The torus point of the cylinder coordinates `(s, t)`, `π(s + it)`. -/
def gwIsoT_kap (q : ℝ × S1) : GwIsoTor P := show UnitAddCircle × UnitAddCircle from
  (((q.1 / P.L : ℝ) : UnitAddCircle), q.2 - ((P.ϑ * (q.1 / P.L) : ℝ) : UnitAddCircle))

lemma gwIsoT_kap_coe (s t : ℝ) : gwIsoT_kap P (s, (t : S1)) = gwIsoT_pi P ⟨s, t⟩ := by
  change (((s / P.L : ℝ) : UnitAddCircle), (t : UnitAddCircle) -
    ((P.ϑ * (s / P.L) : ℝ) : UnitAddCircle)) = gwIsoT_mk P (s / P.L) (t - P.ϑ * (s / P.L))
  rw [← AddCircle.coe_sub]
  rfl

lemma gwIsoT_continuous_kap : Continuous (gwIsoT_kap P) := by
  refine ((AddCircle.continuous_mk' 1).comp (continuous_fst.div_const _)).prodMk ?_
  exact continuous_snd.sub ((AddCircle.continuous_mk' 1).comp
    (continuous_const.mul (continuous_fst.div_const _)))

lemma gwIsoT_kap_add (q q' : ℝ × S1) :
    gwIsoT_kap P (q + q') = gwIsoT_kap P q + gwIsoT_kap P q' := by
  obtain ⟨s, t⟩ := q
  obtain ⟨s', t'⟩ := q'
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective t'
  change gwIsoT_kap P (s + s', ((t + t' : ℝ) : S1)) = _
  rw [gwIsoT_kap_coe, gwIsoT_kap_coe, gwIsoT_kap_coe, ← map_add]
  rfl

lemma gwIsoT_kap_neg (q : ℝ × S1) : gwIsoT_kap P (-q) = -gwIsoT_kap P q := by
  rw [eq_neg_iff_add_eq_zero, ← gwIsoT_kap_add, neg_add_cancel]
  change gwIsoT_kap P (0, ((0 : ℝ) : S1)) = 0
  rw [gwIsoT_kap_coe]
  exact map_zero _

/-- **The periodicity** `κ(s + L, t + ϑ) = κ(s, t)`. -/
lemma gwIsoT_kap_period (q : ℝ × S1) :
    gwIsoT_kap P (q.1 + P.L, q.2 + (P.ϑ : S1)) = gwIsoT_kap P q := by
  have h0 : gwIsoT_kap P (P.L, (P.ϑ : S1)) = 0 := by
    rw [gwIsoT_kap_coe, gwIsoT_pi_eq_zero_iff]
    exact ⟨0, 1, by simp⟩
  change gwIsoT_kap P (q + (P.L, (P.ϑ : S1))) = _
  rw [gwIsoT_kap_add, h0, add_zero]

lemma gwIsoT_coe_eq_coe {x y : ℝ} : (x : S1) = (y : S1) ↔ ∃ n : ℤ, y = x + n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, gwIsoT_coe_eq_zero]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨-n, by push_cast; linarith⟩
  · rintro ⟨n, hn⟩; exact ⟨-n, by push_cast; linarith⟩

lemma gwIsoT_kap_eq_iff (q q' : ℝ × S1) : gwIsoT_kap P q = gwIsoT_kap P q' ↔
    ∃ n : ℤ, q'.1 = q.1 + n * P.L ∧ q'.2 = q.2 + ((n * P.ϑ : ℝ) : S1) := by
  obtain ⟨s, t⟩ := q
  obtain ⟨s', t'⟩ := q'
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective t'
  change gwIsoT_kap P (s, (t : S1)) = gwIsoT_kap P (s', (t' : S1)) ↔
    ∃ n : ℤ, s' = s + n * P.L ∧ (t' : S1) = (t : S1) + ((n * P.ϑ : ℝ) : S1)
  rw [gwIsoT_kap_coe, gwIsoT_kap_coe, ← sub_eq_zero, ← map_sub, gwIsoT_pi_eq_zero_iff]
  constructor
  · rintro ⟨m, n, h⟩
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im] at hre him
    refine ⟨-n, by push_cast; linarith, ?_⟩
    rw [← AddCircle.coe_add, gwIsoT_coe_eq_coe]
    exact ⟨m, by push_cast; linarith⟩
  · rintro ⟨n, hs, ht⟩
    rw [← AddCircle.coe_add, gwIsoT_coe_eq_coe] at ht
    obtain ⟨m, hm⟩ := ht
    refine ⟨m, -n, Complex.ext ?_ ?_⟩ <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im] <;>
      push_cast <;> linarith

/-- The fundamental domain `(-1, L - 1] × S¹`. -/
def gwIsoT_FD : Set (ℝ × S1) := {q | q.1 ∈ Ioc (-1) (P.L - 1)}

/-- **`κ` is injective on the fundamental domain.** -/
lemma gwIsoT_kap_injOn : InjOn (gwIsoT_kap P) (gwIsoT_FD P) := by
  rintro ⟨s, t⟩ ⟨hs1, hs2⟩ ⟨s', t'⟩ ⟨hs1', hs2'⟩ h
  obtain ⟨n, hn, ht⟩ := (gwIsoT_kap_eq_iff P _ _).1 h
  simp only at hn ht hs1 hs2 hs1' hs2'
  have hL := gwIsoT_L_pos P
  have hn0 : n = 0 := by
    have h1 : (n : ℝ) * P.L < P.L := by linarith
    have h2 : -P.L < (n : ℝ) * P.L := by linarith
    have h3 : (n : ℝ) < 1 := by nlinarith
    have h4 : (-1 : ℝ) < n := by nlinarith
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  subst hn0
  simp only [Int.cast_zero, zero_mul, add_zero, AddCircle.coe_zero] at hn ht
  rw [hn, ht]

/-- **`κ` maps the fundamental domain onto `T`.** -/
lemma gwIsoT_kap_surjOn (x : GwIsoTor P) : ∃ q ∈ gwIsoT_FD P, gwIsoT_kap P q = x := by
  have hL := gwIsoT_L_pos P
  obtain ⟨x1, x2⟩ := x
  set u : ℝ := (AddCircle.equivIoc 1 (-1 / P.L) x1 : ℝ) with hu
  have hmem := (AddCircle.equivIoc 1 (-1 / P.L) x1).2
  refine ⟨(u * P.L, x2 + ((P.ϑ * u : ℝ) : S1)), ⟨?_, ?_⟩, ?_⟩
  · have := hmem.1
    rw [← hu, div_lt_iff₀ hL] at this
    simpa using this
  · have := hmem.2
    rw [← hu] at this
    have h2 : u * P.L ≤ (-1 / P.L + 1) * P.L := mul_le_mul_of_nonneg_right this hL.le
    rw [add_mul, div_mul_cancel₀ _ hL.ne'] at h2
    simp only
    linarith
  · change ((((u * P.L) / P.L : ℝ) : UnitAddCircle), x2 + ((P.ϑ * u : ℝ) : S1) -
      ((P.ϑ * ((u * P.L) / P.L) : ℝ) : UnitAddCircle)) = (x1, x2)
    rw [mul_div_cancel_right₀ _ hL.ne', add_sub_cancel_right, hu, AddCircle.coe_equivIoc]

/-- **The map `P : ℂ* → T`**, `e^{-2πζ} ↦ π(ζ)`: `P(z) = κ(q(z) + (1, 0))`. -/
def gwIsoT_Pm (z : ℂ) : GwIsoTor P := gwIsoT_kap P ((gwIsoT_q z).1 + 1, (gwIsoT_q z).2)

lemma gwIsoT_Pm_ep (q : ℝ × S1) : gwIsoT_Pm P (nodeU_ep q) = gwIsoT_kap P (q.1 + 1, q.2) := by
  rw [gwIsoT_Pm, gwIsoT_q_ep]

/-! ## 4. The identification `Φ_a : S_a → T_a` -/

section Phi

variable {a : ℂ}

/-- The cylinder coordinates of a point of `S_a`: `q(χ(p)) + (1, 0)` on the core, `(s + 1, t)` on
`Z_a`, so that the point is `e^{-2π(σ + it)}` in the coordinate `χ` for `(σ, t)`. -/
def gwIsoT_coord (a : ℂ) : gwIsoT_Sa a → ℝ × S1 :=
  Sum.elim (fun p => ((gwIsoT_q (nodeU_chart p.1)).1 + 1, (gwIsoT_q (nodeU_chart p.1)).2))
    (fun z => (z.1.1 + 1, z.2))

/-- **`Φ_a : S_a → T_a`**: `p ↦ P(χ(p))` on the core, `[s, t] ↦ P(e^{-2π(s + 1 + it)})` on
`Z_a`. -/
def gwIsoT_Phi (a : ℂ) (x : gwIsoT_Sa a) : GwIsoTor (gwIsoT_P a) :=
  gwIsoT_kap (gwIsoT_P a) (gwIsoT_coord a x)

lemma gwIsoT_Phi_core (p : gwIsoT_Core) :
    gwIsoT_Phi a (Sum.inl p) = gwIsoT_Pm (gwIsoT_P a) (nodeU_chart p.1) := rfl

lemma gwIsoT_Phi_cyl (z : Zcyl (glLength a)) :
    gwIsoT_Phi a (Sum.inr z) = gwIsoT_Pm (gwIsoT_P a) (nodeU_ep (z.1.1, z.2)) :=
  (gwIsoT_Pm_ep (gwIsoT_P a) (z.1.1, z.2)).symm

lemma gwIsoT_chi_ne_zero (p : gwIsoT_Core) : nodeU_chart p.1 ≠ 0 := fun h =>
  ((gwIsoT_core_iff p.1).1 p.2).2.1 ((nodeSa_chi_eq_zero_iff ((gwIsoT_core_iff p.1).1 p.2).1).1 h)

lemma gwIsoT_coord_core_mem (p : gwIsoT_Core) :
    (gwIsoT_q (nodeU_chart p.1)).1 + 1 ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨-, -, hlo, hhi⟩ := (gwIsoT_core_iff p.1).1 p.2
  rw [gwIsoT_norm_eq (gwIsoT_chi_ne_zero p)] at hlo hhi
  rw [Real.exp_lt_exp] at hlo hhi
  have := Real.pi_pos
  constructor <;> nlinarith

lemma gwIsoT_coord_injective : Injective (gwIsoT_coord a) := by
  rintro (p | z) (p' | z') h
  · have h1 : gwIsoT_q (nodeU_chart p.1) = gwIsoT_q (nodeU_chart p'.1) := by
      have h' : ((gwIsoT_q (nodeU_chart p.1)).1 + 1, (gwIsoT_q (nodeU_chart p.1)).2) =
        ((gwIsoT_q (nodeU_chart p'.1)).1 + 1, (gwIsoT_q (nodeU_chart p'.1)).2) := h
      have := Prod.ext_iff.1 h'
      simp only at this
      exact Prod.ext (by linarith [this.1]) this.2
    have h2 : nodeU_chart p.1 = nodeU_chart p'.1 := by
      rw [← gwIsoT_ep_q (gwIsoT_chi_ne_zero p), h1, gwIsoT_ep_q (gwIsoT_chi_ne_zero p')]
    have h3 := nodeSa_chi_injOn ((gwIsoT_core_iff p.1).1 p.2).1 ((gwIsoT_core_iff p'.1).1 p'.2).1 h2
    exact congrArg Sum.inl (Subtype.ext h3)
  · exfalso
    have h1 := congrArg Prod.fst h
    have := (gwIsoT_coord_core_mem p).2
    have := z'.1.2.1
    change (gwIsoT_q (nodeU_chart p.1)).1 + 1 = z'.1.1 + 1 at h1
    linarith
  · exfalso
    have h1 := congrArg Prod.fst h
    have := (gwIsoT_coord_core_mem p').2
    have := z.1.2.1
    change z.1.1 + 1 = (gwIsoT_q (nodeU_chart p'.1)).1 + 1 at h1
    linarith
  · have := Prod.ext_iff.1 h
    have h1 : z.1.1 = z'.1.1 := by
      have h' : z.1.1 + 1 = z'.1.1 + 1 := this.1
      linarith
    exact congrArg Sum.inr (Prod.ext (Subtype.ext h1) this.2)

variable (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
include ha0 ha

lemma gwIsoT_coord_mem (x : gwIsoT_Sa a) : gwIsoT_coord a x ∈ gwIsoT_FD (gwIsoT_P a) := by
  have hR := four_lt_glLength ha0 ha
  rw [gwIsoT_FD, mem_ofPred_eq, gwIsoT_P_L ha0 ha]
  rcases x with p | z
  · have := gwIsoT_coord_core_mem p
    exact ⟨this.1, by
      change (gwIsoT_q (nodeU_chart p.1)).1 + 1 ≤ _; linarith [this.2]⟩
  · have := z.1.2
    exact ⟨by change -1 < z.1.1 + 1; linarith [this.1],
      by change z.1.1 + 1 ≤ _; linarith [this.2]⟩

lemma gwIsoT_coord_onto {q : ℝ × S1} (hq : q ∈ gwIsoT_FD (gwIsoT_P a)) :
    ∃ x, gwIsoT_coord a x = q := by
  obtain ⟨σ, t⟩ := q
  rw [gwIsoT_FD, mem_ofPred_eq, gwIsoT_P_L ha0 ha] at hq
  obtain ⟨h1, h2⟩ := hq
  simp only at h1 h2
  by_cases hσ : σ < 1
  · set z := nodeU_ep (σ - 1, t)
    have hz : z ≠ 0 := nodeU_ep_ne_zero _
    have hp : ¬ nodeSa_disc (nodeU_chart.symm z) ∧
        ¬ nodeSa_disc (gwIso_R (nodeU_chart.symm z)) := by
      rw [gwIsoT_core_iff, nodeSa_chi_chi_symm]
      refine ⟨nodeSa_chi_symm_ne z, fun h => ?_, ?_, ?_⟩
      · have := congrArg nodeU_chart h
        rw [nodeSa_chi_chi_symm, holChart_neg_pt2] at this
        exact hz this
      · rw [nodeU_norm_ep, Real.exp_lt_exp]; have := Real.pi_pos; nlinarith
      · rw [nodeU_norm_ep, Real.exp_lt_exp]; have := Real.pi_pos; nlinarith
    refine ⟨Sum.inl ⟨_, hp⟩, ?_⟩
    change ((gwIsoT_q (nodeU_chart (nodeU_chart.symm z))).1 + 1,
      (gwIsoT_q (nodeU_chart (nodeU_chart.symm z))).2) = (σ, t)
    rw [nodeSa_chi_chi_symm, gwIsoT_q_ep]
    simp
  · refine ⟨Sum.inr (⟨σ - 1, by linarith, by linarith⟩, t), ?_⟩
    change (σ - 1 + 1, t) = (σ, t)
    simp

/-- **`Φ_a : S_a → T_a` is a bijection** for `0 < |a| < 1/2`. -/
theorem gwIsoT_Phi_bijective : Bijective (gwIsoT_Phi a) := by
  constructor
  · intro x y h
    exact gwIsoT_coord_injective (gwIsoT_kap_injOn _ (gwIsoT_coord_mem ha0 ha x)
      (gwIsoT_coord_mem ha0 ha y) h)
  · intro w
    obtain ⟨q, hq, rfl⟩ := gwIsoT_kap_surjOn _ w
    obtain ⟨x, rfl⟩ := gwIsoT_coord_onto ha0 ha hq
    exact ⟨x, rfl⟩

/-- `Φ_a` as an equivalence. -/
def gwIsoT_e : gwIsoT_Sa a ≃ GwIsoTor (gwIsoT_P a) :=
  Equiv.ofBijective _ (gwIsoT_Phi_bijective ha0 ha)

lemma gwIsoT_e_apply (x : gwIsoT_Sa a) : gwIsoT_e ha0 ha x = gwIsoT_Phi a x := rfl

/-- **The gluing at the self-node**: `P(c(a) z) = P(z)`, so `T_a` is `ℂ* / c(a)^ℤ`. -/
lemma gwIsoT_Pm_c {z : ℂ} (hz : z ≠ 0) :
    gwIsoT_Pm (gwIsoT_P a) (nodeSa_c a * z) = gwIsoT_Pm (gwIsoT_P a) z := by
  rw [gwIsoT_Pm, gwIsoT_q_mul (nodeSa_c_ne_zero a) hz, nodeSa_c, gwIsoT_q_ep, gwIsoT_Pm]
  rw [← gwIsoT_kap_period (gwIsoT_P a) ((gwIsoT_q z).1 + 1, (gwIsoT_q z).2), gwIsoT_P_L ha0 ha]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only; ring
  · simp only; rw [add_comm]; rfl

/-- **The gluing relation `z w = c(a)`**: a point `[s, t] ∈ Z_a` has the coordinate
`z = e^{-2π(s + 1 + it)}` in `D_x` (`|z| ≤ e^{-2π}`, coordinate `χ`) and
`w = e^{-2π(R - s + 1 + i(ϑ - t))} = e^{2π(s - R - 1) + 2πi(t - ϑ)}` in `D_y` (`|w| ≤ e^{-2π}`,
coordinate `σ = 1/χ`); `z w = c(a)`, and `Φ_a([s, t])` is the image of both: `P(z) = P(1/w)`. -/
theorem gwIsoT_gluing (z : Zcyl (glLength a)) :
    nodeU_ep (z.1.1, z.2) * nodeU_ep (glLength a - z.1.1, (glTwist a : S1) - z.2) =
        nodeSa_c a ∧
      ‖nodeU_ep (z.1.1, z.2)‖ ≤ Real.exp (-2 * Real.pi) ∧
      ‖nodeU_ep (glLength a - z.1.1, (glTwist a : S1) - z.2)‖ ≤ Real.exp (-2 * Real.pi) ∧
      gwIsoT_Phi a (Sum.inr z) = gwIsoT_Pm (gwIsoT_P a) (nodeU_ep (z.1.1, z.2)) ∧
      gwIsoT_Phi a (Sum.inr z) =
        gwIsoT_Pm (gwIsoT_P a) (nodeU_ep (glLength a - z.1.1, (glTwist a : S1) - z.2))⁻¹ := by
  have hzw : nodeU_ep (z.1.1, z.2) * nodeU_ep (glLength a - z.1.1, (glTwist a : S1) - z.2) =
      nodeSa_c a := by
    rw [gwIsoT_ep_mul, nodeSa_c]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only; ring
    · simp
  have hz0 := z.1.2
  refine ⟨hzw, ?_, ?_, gwIsoT_Phi_cyl z, ?_⟩
  · rw [nodeU_norm_ep]; exact (nodeSa_exp_le_iff0 _).2 hz0.1
  · rw [nodeU_norm_ep]; exact (nodeSa_exp_le_iff0 _).2 (by simp only; linarith [hz0.2])
  · rw [gwIsoT_Phi_cyl]
    have hw := nodeU_ep_ne_zero (glLength a - z.1.1, (glTwist a : S1) - z.2)
    have hz := nodeU_ep_ne_zero (z.1.1, z.2)
    have : (nodeU_ep (glLength a - z.1.1, (glTwist a : S1) - z.2))⁻¹ =
        (nodeSa_c a)⁻¹ * nodeU_ep (z.1.1, z.2) := by
      rw [← hzw]; field_simp
    rw [this, ← gwIsoT_Pm_c ha0 ha (mul_ne_zero (inv_ne_zero (nodeSa_c_ne_zero a)) hz),
      ← mul_assoc, mul_inv_cancel₀ (nodeSa_c_ne_zero a), one_mul]

end Phi

/-! ## 5. A set identified with `T`, as a Riemann surface -/

/-- **A set identified with the torus `T` by `e`**, as a type of its own. -/
def GwIsoTT {X : Type} {P : GwIsoTP} (_e : X ≃ GwIsoTor P) : Type := X

section Transport

variable {X : Type} {P : GwIsoTP} (e : X ≃ GwIsoTor P)

instance : TopologicalSpace (GwIsoTT e) :=
  TopologicalSpace.induced (e : X → GwIsoTor P) inferInstance

/-- `e` as a homeomorphism. -/
def gwIsoTT_homeo : GwIsoTT e ≃ₜ GwIsoTor P where
  toEquiv := e
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    change @Continuous (GwIsoTor P) (GwIsoTT e) _ _ e.symm
    refine continuous_induced_rng.2 ?_
    exact continuous_id.congr fun y => (e.apply_symm_apply y).symm

lemma gwIsoTT_homeo_apply (x : GwIsoTT e) : gwIsoTT_homeo e x = e x := rfl

instance : T2Space (GwIsoTT e) := (gwIsoTT_homeo e).isEmbedding.t2Space

instance : CompactSpace (GwIsoTT e) := (gwIsoTT_homeo e).symm.compactSpace

instance : ConnectedSpace (GwIsoTT e) :=
  (gwIsoTT_homeo e).symm.surjective.connectedSpace (gwIsoTT_homeo e).symm.continuous

local notation "hΦ" => gwIsoTT_homeo e

instance : ChartedSpace E2 (GwIsoTT e) where
  atlas := {f | ∃ c ∈ atlas E2 (GwIsoTor P), f = (hΦ).toOpenPartialHomeomorph ≫ₕ c}
  chartAt x := (hΦ).toOpenPartialHomeomorph ≫ₕ chartAt E2 (hΦ x)
  mem_chart_source x := by simp [mem_chart_source]
  chart_mem_atlas x := ⟨_, chart_mem_atlas E2 _, rfl⟩

lemma gwIsoTT_chartAt (x : GwIsoTT e) :
    chartAt E2 x = (hΦ).toOpenPartialHomeomorph ≫ₕ chartAt E2 (hΦ x) := rfl

lemma gwIsoTT_trans_symm_trans (c c' : OpenPartialHomeomorph (GwIsoTor P) E2) :
    ((hΦ).toOpenPartialHomeomorph ≫ₕ c).symm ≫ₕ ((hΦ).toOpenPartialHomeomorph ≫ₕ c') =
      c.symm ≫ₕ c' := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc (hΦ).toOpenPartialHomeomorph.symm,
    ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
    Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.refl_trans]

/-- **`GwIsoTT e` is a smooth surface.** -/
instance : IsManifold 𝓘(ℝ, E2) ∞ (GwIsoTT e) where
  compatible := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    rw [gwIsoTT_trans_symm_trans]
    exact HasGroupoid.compatible hc hc'

/-- **The transition maps of `GwIsoTT e` are translations**, so they are holomorphic. -/
theorem gwIsoTT_trans_eq (x y : GwIsoTT e) :
    ∃ k : E2, ∀ w ∈ ((chartAt E2 x).symm ≫ₕ chartAt E2 y).source,
      ((chartAt E2 x).symm ≫ₕ chartAt E2 y) w = w + k := by
  rw [gwIsoTT_chartAt, gwIsoTT_chartAt, gwIsoTT_trans_symm_trans]
  exact gwIsoT_trans_eq P (hΦ x) (hΦ y)

theorem gwIsoTT_contMDiff : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (hΦ : GwIsoTT e → GwIsoTor P) := by
  intro x
  set c := chartAt E2 (hΦ x)
  have hx : x ∈ (chartAt E2 x).source := mem_chart_source E2 x
  have hcx : (chartAt E2 x) x ∈ c.target := c.map_source (mem_chart_source E2 (hΦ x))
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 x) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt E2 x).open_source.mem_nhds hx)
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ c.symm ((chartAt E2 x) x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hcx)
  refine (h2.comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E2 x).open_source.mem_nhds hx] with y hy
  have hy' : hΦ y ∈ c.source := by simpa [gwIsoTT_chartAt] using hy
  exact (c.left_inv hy').symm

theorem gwIsoTT_contMDiff_symm :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ((hΦ).symm : GwIsoTor P → GwIsoTT e) := by
  intro y
  set x := (hΦ).symm y
  have hxy : hΦ x = y := (hΦ).apply_symm_apply y
  set c := chartAt E2 (hΦ x) with hc
  have hy : y ∈ c.source := by
    have := mem_chart_source E2 (hΦ x)
    rw [← hc] at this
    rwa [hxy] at this
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  have hcy : c y ∈ (chartAt E2 x).target := by
    rw [gwIsoTT_chartAt, ← hc, OpenPartialHomeomorph.trans_target]
    exact ⟨c.map_source hy, trivial⟩
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 x).symm (c y) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E2 x).open_target.mem_nhds hcy)
  refine (h2.comp y h1).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hy] with y' hy'
  change (hΦ).symm y' = (hΦ).symm (c.symm (c y'))
  rw [c.left_inv hy']

/-- **`e` as a diffeomorphism `GwIsoTT e → T`.** -/
def gwIsoTT_diffeo : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GwIsoTT e) (GwIsoTor P) ∞ where
  toEquiv := e
  contMDiff_toFun := gwIsoTT_contMDiff e
  contMDiff_invFun := gwIsoTT_contMDiff_symm e

lemma gwIsoTT_diffeo_apply (x : GwIsoTT e) : gwIsoTT_diffeo e x = e x := rfl

/-- In the charts, `e` has derivative the identity. -/
theorem gwIsoTT_mfderiv (x : GwIsoTT e) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoTT_diffeo e : GwIsoTT e → GwIsoTor P) x =
      ContinuousLinearMap.id ℝ E2 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoTT_diffeo e : GwIsoTT e → GwIsoTor P) x :=
    (gwIsoTT_contMDiff e x).mdifferentiableAt (by simp)
  have h : writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) x (gwIsoTT_diffeo e : GwIsoTT e → GwIsoTor P)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) x x)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) (hΦ x)] with z hz
    change extChartAt 𝓘(ℝ, E2) (hΦ x) (hΦ ((hΦ).symm ((extChartAt 𝓘(ℝ, E2) (hΦ x)).symm z)))
      = z
    rw [(hΦ).apply_symm_apply]
    exact (extChartAt 𝓘(ℝ, E2) (hΦ x)).right_inv hz
  rw [hmd.mfderiv]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [h.fderiv_eq, fderiv_id]

theorem gwIsoTT_mfderiv_symm (y : GwIsoTor P) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((gwIsoTT_diffeo e).symm : GwIsoTor P → GwIsoTT e) y =
      ContinuousLinearMap.id ℝ E2 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      ((gwIsoTT_diffeo e).symm : GwIsoTor P → GwIsoTT e) y :=
    (gwIsoTT_contMDiff_symm e y).mdifferentiableAt (by simp)
  have h : writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) y
      ((gwIsoTT_diffeo e).symm : GwIsoTor P → GwIsoTT e)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) y y)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) y] with z hz
    change extChartAt 𝓘(ℝ, E2) (hΦ ((hΦ).symm y))
      (hΦ ((hΦ).symm ((extChartAt 𝓘(ℝ, E2) y).symm z))) = z
    rw [(hΦ).apply_symm_apply, (hΦ).apply_symm_apply]
    exact (extChartAt 𝓘(ℝ, E2) y).right_inv hz
  rw [hmd.mfderiv]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [h.fderiv_eq, fderiv_id]

lemma gwIsoTT_tcc (x y z : GwIsoTT e) :
    tangentCoordChange 𝓘(ℝ, E2) x y z = tangentCoordChange 𝓘(ℝ, E2) (hΦ x) (hΦ y) (hΦ z) := by
  rw [tangentCoordChange_def, tangentCoordChange_def]
  congr 1
  funext w
  change extChartAt 𝓘(ℝ, E2) (hΦ y) (hΦ ((hΦ).symm ((extChartAt 𝓘(ℝ, E2) (hΦ x)).symm w))) =
    extChartAt 𝓘(ℝ, E2) (hΦ y) ((extChartAt 𝓘(ℝ, E2) (hΦ x)).symm w)
  rw [(hΦ).apply_symm_apply]

/-- **The complex structure of `GwIsoTT e`**: multiplication by `i` in every chart, that of `T`
read through `e`. -/
def gwIsoTT_j : AlmostComplexStructure E2 (GwIsoTT e) where
  J _ := gwIsoT_Jc
  sq _ := gwIsoT_Jc_sq
  smooth x₀ := by
    refine (contMDiffAt_const (c := gwIsoT_Jc)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with x hx
    have hx' : hΦ x ∈ (chartAt E2 (hΦ x₀)).source := by simpa [gwIsoTT_chartAt] using hx
    rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx hx]
    change tangentCoordChange 𝓘(ℝ, E2) x x₀ x ∘L gwIsoT_Jc ∘L tangentCoordChange 𝓘(ℝ, E2) x₀ x x
      = gwIsoT_Jc
    rw [gwIsoTT_tcc, gwIsoTT_tcc, gwIsoT_tcc P (mem_chart_source E2 _) hx',
      gwIsoT_tcc P hx' (mem_chart_source E2 _)]
    rfl

lemma gwIsoTT_j_apply (x : GwIsoTT e) : (gwIsoTT_j e).J x = gwIsoT_Jc := rfl

/-- **`e` is biholomorphic**: `Te ∘ j = j_T ∘ Te`. -/
theorem gwIsoTT_holo (x : GwIsoTT e) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoTT_diffeo e : GwIsoTT e → GwIsoTor P) x).comp
        ((gwIsoTT_j e).J x) =
      ((gwIsoT_j P).J (gwIsoTT_diffeo e x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoTT_diffeo e : GwIsoTT e → GwIsoTor P) x) := by
  rw [gwIsoTT_mfderiv, gwIsoTT_j_apply, gwIsoT_j_apply]
  rfl

/-- **`GwIsoTT e` is not simply connected**, nor is any subspace containing all of it. -/
theorem gwIsoTT_not_simplyConnected_sub {C : Set (GwIsoTT e)} (hC : C = univ) :
    ¬ SimplyConnectedSpace C := by
  let x₀ : C := ⟨(hΦ).symm 0, by rw [hC]; trivial⟩
  let γ : Path x₀ x₀ :=
    { toFun := fun t => ⟨(hΦ).symm (gwIsoT_loop P t), by rw [hC]; trivial⟩
      continuous_toFun := ((hΦ).symm.continuous.comp (gwIsoT_loop P).continuous).subtype_mk
        fun _ => by rw [hC]; trivial
      source' := by
        apply Subtype.ext
        change (hΦ).symm (gwIsoT_loop P 0) = (hΦ).symm 0
        rw [(gwIsoT_loop P).source]
      target' := by
        apply Subtype.ext
        change (hΦ).symm (gwIsoT_loop P 1) = (hΦ).symm 0
        rw [(gwIsoT_loop P).target] }
  let g : C(C, UnitAddCircle) :=
    (gwIsoT_fst P).comp (⟨fun x => hΦ x.1, (hΦ).continuous.comp continuous_subtype_val⟩)
  refine gwIsoT_not_simplyConnected_of g γ fun t => ?_
  change gwIsoT_fst P (hΦ ((hΦ).symm (gwIsoT_loop P t))) = _
  rw [(hΦ).apply_symm_apply]
  rfl

/-- **`GwIsoTT e` is not simply connected.** -/
theorem gwIsoTT_not_simplyConnected : ¬ SimplyConnectedSpace (GwIsoTT e) := by
  let γ : Path ((hΦ).symm 0) ((hΦ).symm 0) := (gwIsoT_loop P).map (hΦ).symm.continuous
  let g : C(GwIsoTT e, UnitAddCircle) := (gwIsoT_fst P).comp ⟨hΦ, (hΦ).continuous⟩
  refine gwIsoT_not_simplyConnected_of g γ fun t => ?_
  change gwIsoT_fst P (hΦ ((hΦ).symm (gwIsoT_loop P t))) = _
  rw [(hΦ).apply_symm_apply]
  rfl

end Transport

/-! ## 6. `S_a` as a noded Riemann surface -/

section Surf

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- `e₀` lies in the core: `χ(e₀) = 1`. -/
lemma gwIsoT_pt0_core : ¬ nodeSa_disc (pt 0) ∧ ¬ nodeSa_disc (gwIso_R (pt 0)) := by
  rw [gwIsoT_core_iff, nodeU_chart_pt0, norm_one]
  refine ⟨pt_ne_neg 0, pt0_ne_pt2, ?_, ?_⟩
  · rw [← Real.exp_zero, Real.exp_lt_exp]; nlinarith [Real.pi_pos]
  · rw [← Real.exp_zero, Real.exp_lt_exp]; nlinarith [Real.pi_pos]

/-- **The marked point `e₀ ∈ S_a`**, in the core. -/
def gwIsoT_mark (a : ℂ) : gwIsoT_Sa a := Sum.inl ⟨pt 0, gwIsoT_pt0_core⟩

lemma gwIsoT_Phi_mark : gwIsoT_Phi a (gwIsoT_mark a) = 0 := by
  change gwIsoT_Pm _ (nodeU_chart (pt 0)) = 0
  rw [nodeU_chart_pt0, ← gwIsoT_ep_neg_one, gwIsoT_Pm_ep]
  change gwIsoT_kap _ ((-1 : ℝ) + 1, ((0 : ℝ) : S1)) = 0
  rw [neg_add_cancel, gwIsoT_kap_coe]
  exact map_zero _

/-- **The glued surface `S_a` at the self-node as a noded Riemann surface**: `S_a` with the
topology, the smooth structure and the complex structure of `T_a` read through `Φ_a`, the
marked point `e₀` and no nodal pairs. -/
def gwIsoT_surf : NodalSurface 1 where
  S := GwIsoTT (gwIsoT_e ha0 ha)
  j := gwIsoTT_j _
  marked := ⟨fun _ => gwIsoT_mark a, fun _ _ _ => Subsingleton.elim _ _⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := by simp
  disjoint := by simp
  marked_not_nodal := by simp
  connected := connectedSpace_quot _

lemma gwIsoT_surf_S : (gwIsoT_surf ha0 ha).S = GwIsoTT (gwIsoT_e ha0 ha) := rfl

/-- **`S_a` is not simply connected.** -/
theorem gwIsoT_Sa_not_simplyConnected :
    ¬ SimplyConnectedSpace (GwIsoTT (gwIsoT_e ha0 ha)) :=
  gwIsoTT_not_simplyConnected (gwIsoT_e ha0 ha)

/-- **The component of `S_a` is stable**: `S_a` is not simply connected and carries the marked
point, so neither clause of `IsUnstableComponent` holds. -/
theorem gwIsoT_surf_not_unstable (x : (gwIsoT_surf ha0 ha).S) :
    ¬ (gwIsoT_surf ha0 ha).IsUnstableComponent x := by
  have : ConnectedSpace (gwIsoT_surf ha0 ha).S :=
    inferInstanceAs (ConnectedSpace (GwIsoTT (gwIsoT_e ha0 ha)))
  have hC : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  rintro (⟨h, -⟩ | ⟨-, h⟩)
  · exact gwIsoTT_not_simplyConnected_sub (gwIsoT_e ha0 ha) hC h
  · have : (gwIsoT_surf ha0 ha).marked 0 ∈ (gwIsoT_surf ha0 ha).special ∩ connectedComponent x :=
      ⟨Or.inl ⟨0, rfl⟩, by rw [hC]; trivial⟩
    rw [h] at this
    exact this

/-- **`S_a` is a compact connected Riemann surface, identified with `T_a` by the
biholomorphism `Φ_a`, not simply connected, with a stable component.** -/
theorem gwIsoT_surf_spec :
    CompactSpace (gwIsoT_surf ha0 ha).S ∧ ConnectedSpace (gwIsoT_surf ha0 ha).S ∧
    (gwIsoT_surf ha0 ha).nodes = ∅ ∧
    (∀ x : GwIsoTT (gwIsoT_e ha0 ha), gwIsoTT_diffeo (gwIsoT_e ha0 ha) x = gwIsoT_Phi a x) ∧
    (gwIsoT_surf ha0 ha).j = gwIsoTT_j (gwIsoT_e ha0 ha) ∧
    (∀ x : GwIsoTT (gwIsoT_e ha0 ha), (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (gwIsoTT_diffeo (gwIsoT_e ha0 ha)) x).comp ((gwIsoTT_j (gwIsoT_e ha0 ha)).J x) =
      ((gwIsoT_j (gwIsoT_P a)).J (gwIsoTT_diffeo (gwIsoT_e ha0 ha) x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoTT_diffeo (gwIsoT_e ha0 ha)) x)) ∧
    gwIsoT_Phi a ((gwIsoT_surf ha0 ha).marked 0) = 0 ∧
    ¬ SimplyConnectedSpace (gwIsoT_surf ha0 ha).S ∧
    ∀ x, ¬ (gwIsoT_surf ha0 ha).IsUnstableComponent x :=
  ⟨inferInstanceAs (CompactSpace (GwIsoTT (gwIsoT_e ha0 ha))),
    inferInstanceAs (ConnectedSpace (GwIsoTT (gwIsoT_e ha0 ha))), rfl, fun _ => rfl, rfl,
    gwIsoTT_holo _, gwIsoT_Phi_mark, gwIsoT_Sa_not_simplyConnected ha0 ha,
    gwIsoT_surf_not_unstable ha0 ha⟩

end Surf

lemma gwIsoT_quarter_ne : (1 / 4 : ℂ) ≠ 0 := by norm_num

lemma gwIsoT_norm_quarter : ‖(1 / 4 : ℂ)‖ < 1 / 2 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num

/-- **Witness**: at `a = 1/4` the hypotheses hold and `S_{1/4}` is a compact connected Riemann
surface with one marked point and no nodal pairs, not simply connected, with a stable
component. -/
theorem gwIsoT_witness :
    ∃ (h0 : (1 / 4 : ℂ) ≠ 0) (h : ‖(1 / 4 : ℂ)‖ < 1 / 2),
      CompactSpace (gwIsoT_surf h0 h).S ∧ ConnectedSpace (gwIsoT_surf h0 h).S ∧
      (gwIsoT_surf h0 h).nodes = ∅ ∧ ¬ SimplyConnectedSpace (gwIsoT_surf h0 h).S ∧
      ∀ x, ¬ (gwIsoT_surf h0 h).IsUnstableComponent x := by
  obtain ⟨h1, h2, h3, -, -, -, -, h4, h5⟩ := gwIsoT_surf_spec gwIsoT_quarter_ne gwIsoT_norm_quarter
  exact ⟨gwIsoT_quarter_ne, gwIsoT_norm_quarter, h1, h2, h3, h4, h5⟩

end GWMemoir
