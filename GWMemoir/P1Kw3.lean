import GWMemoir.P1Kw1

/-!
# The transport of the round sphere as a trivialisation

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66): the bundle charts
of `W` use the parallel transport of a complex connection along `t ↦ exp_p(t v)`.  For `S²` with the
round metric and `J = jStd` the Levi-Civita connection is complex, and its transport along a great
circle from `p` to `e`, `e ≠ -p`, is the rotation `R(p, e)` of `ℝ³` in the plane of `p` and `e`.

* `p1kwR`: the rotation; `p1kwR_perp`, **`p1kwR_cross`**: on the vectors orthogonal to `p` it has
  values orthogonal to `e` and intertwines `p × ·` and `e × ·`;
* **`p1kwLC L`**: the trivialisation `Γ(p, v) = R(p, ex_p v)` for a local addition `L`, an instance of
  `GWMemoir.P1kwTr`;
* **`p1kwLC_parallel`**: for the central projection `ncM_localAddition`, whose rays are great circles,
  `t ↦ Γ(p, t v) x` is parallel along `t ↦ ex_p(t v)`: its derivative in `ℝ³` is normal to the sphere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Bundle

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

/-- **The rotation `R(p, e)`** of `ℝ³` which carries `p` to `e` along the great circle through these
points, on the vectors orthogonal to `p`: `R(p, e) w = w - (1 + ⟨p, e⟩)⁻¹ ⟨e, w⟩ (p + e)`. -/
def p1kwR (r : E3 × E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - (1 + (inner ℝ r.1 r.2 : ℝ))⁻¹ • p1kwN r.2 (r.1 + r.2)

lemma p1kwR_apply (p e w : E3) : p1kwR (p, e) w =
    w - ((1 + (inner ℝ p e : ℝ))⁻¹ * (inner ℝ e w : ℝ)) • (p + e) := by
  change w - (1 + (inner ℝ p e : ℝ))⁻¹ • ((inner ℝ e w : ℝ) • (p + e)) = _
  rw [smul_smul]

lemma p1kwR_smooth {r : E3 × E3} (h : 1 + (inner ℝ r.1 r.2 : ℝ) ≠ 0) :
    ContDiffAt ℝ ∞ p1kwR r := by
  have h0 : ContDiffAt ℝ ∞ (fun r : E3 × E3 => 1 + (inner ℝ r.1 r.2 : ℝ)) r :=
    contDiffAt_const.add (contDiffAt_fst.inner ℝ contDiffAt_snd)
  have h1 : ContDiffAt ℝ ∞ (fun r : E3 × E3 => (1 + (inner ℝ r.1 r.2 : ℝ))⁻¹) r := h0.inv h
  have hl : ContDiff ℝ ∞ fun r : E3 × E3 => (r.2, r.1 + r.2) :=
    contDiff_snd.prodMk (contDiff_fst.add contDiff_snd)
  have h2 : ContDiffAt ℝ ∞ (fun r : E3 × E3 => p1kwN r.2 (r.1 + r.2)) r :=
    (p1kwN_smooth.comp hl).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun r : E3 × E3 =>
      (1 + (inner ℝ r.1 r.2 : ℝ))⁻¹ • p1kwN r.2 (r.1 + r.2)) r := h1.smul h2
  have h4 : ContDiffAt ℝ ∞ (fun _ : E3 × E3 => ContinuousLinearMap.id ℝ E3) r := contDiffAt_const
  exact h4.sub h3

lemma p1kwR_perp {p e : S2} (h : 1 + (inner ℝ (p : E3) (e : E3) : ℝ) ≠ 0) (w : E3) :
    inner ℝ (e : E3) (p1kwR ((p : E3), (e : E3)) w) = 0 := by
  rw [p1kwR_apply, inner_sub_right, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, real_inner_comm (p : E3) (e : E3)]
  field_simp
  ring

lemma p1kwR_cross {p e : S2} (h : 1 + (inner ℝ (p : E3) (e : E3) : ℝ) ≠ 0) {w : E3}
    (hw : inner ℝ (p : E3) w = 0) : crossL (e : E3) (p1kwR ((p : E3), (e : E3)) w) =
      p1kwR ((p : E3), (e : E3)) (crossL (p : E3) w) := by
  have hi : ∀ a b : E3, (inner ℝ a b : ℝ) = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have hp : (inner ℝ (p : E3) (p : E3) : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  have he : (inner ℝ (e : E3) (e : E3) : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  rw [hi] at hp he hw
  have key : (1 + (inner ℝ (p : E3) (e : E3) : ℝ)) • crossL (e : E3) w -
      (inner ℝ (e : E3) w : ℝ) • crossL (e : E3) (p : E3) =
      (1 + (inner ℝ (p : E3) (e : E3) : ℝ)) • crossL (p : E3) w -
        (inner ℝ (e : E3) (crossL (p : E3) w) : ℝ) • ((p : E3) + (e : E3)) := by
    ext i
    rw [hi, hi, hi]
    generalize (p : E3) = p at *
    generalize (e : E3) = e at *
    fin_cases i
    · simp [crossL_apply, cross_apply, PiLp.sub_apply, PiLp.smul_apply]
      linear_combination (-e 1 * w 2 + e 2 * w 1) * hp + (p 1 * w 2 - p 2 * w 1) * he +
        (e 1 * p 2 - e 2 * p 1) * hw
    · simp [crossL_apply, cross_apply, PiLp.sub_apply, PiLp.smul_apply]
      linear_combination (-e 2 * w 0 + e 0 * w 2) * hp + (p 2 * w 0 - p 0 * w 2) * he +
        (e 2 * p 0 - e 0 * p 2) * hw
    · simp [crossL_apply, cross_apply, PiLp.sub_apply, PiLp.smul_apply]
      linear_combination (-e 0 * w 1 + e 1 * w 0) * hp + (p 0 * w 1 - p 1 * w 0) * he +
        (e 0 * p 1 - e 1 * p 0) * hw
  have hee : crossL (e : E3) (e : E3) = 0 := by
    ext i; fin_cases i <;> simp [crossL_apply]
  have h1 := congrArg (fun x : E3 => (1 + (inner ℝ (p : E3) (e : E3) : ℝ))⁻¹ • x) key
  simp only [smul_sub, smul_smul, inv_mul_cancel₀ h, one_smul] at h1
  rw [p1kwR_apply, p1kwR_apply, map_sub, map_smul, map_add, hee, add_zero, h1]

/-- **The Levi-Civita transport of the round sphere** along the great circles, for any local addition
`L`: `Γ(p, v) = R(p, ex_p v)` on `T_p S²`. -/
def p1kwLC (L : LocalAddition E2 S2) : P1kwTr L where
  Γ p v := (retrD (L.ex ⟨p, v⟩)).comp
    ((p1kwR ((p : E3), ((L.ex ⟨p, v⟩ : S2) : E3))).comp (incD p))
  O := {v | v ∈ L.O ∧ L.ex v ∈ ncM_hemi v.1}
  isOpen := by
    have h : ContinuousOn (fun v : TangentBundle 𝐈 S2 =>
        (inner ℝ (v.1 : E3) ((L.ex v : S2) : E3) : ℝ)) L.O := fun v hv =>
      ((continuous_subtype_val.comp (FiberBundle.continuous_proj E2 (TangentSpace 𝐈))).continuousAt.inner
        (continuous_subtype_val.continuousAt.comp
          (L.smooth.contMDiffAt (L.isOpen.mem_nhds hv)).continuousAt)).continuousWithinAt
    exact h.isOpen_inter_preimage L.isOpen (isOpen_Ioi (a := (0 : ℝ)))
  zero_mem q := by
    refine ⟨L.zero_mem q, ?_⟩
    have h : L.ex ⟨q, 0⟩ = q := L.ex_zero q
    change 0 < inner ℝ (q : E3) ((L.ex ⟨q, 0⟩ : S2) : E3)
    rw [h, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  smooth := by
    have e : (fun v : TangentBundle 𝐈 S2 => p1wiHat v.1 (L.ex v) ((retrD (L.ex ⟨v.1, v.2⟩)).comp
        ((p1kwR ((v.1 : E3), ((L.ex ⟨v.1, v.2⟩ : S2) : E3))).comp (incD v.1)))) =
        fun v => (p1wiP ((L.ex v : S2) : E3)).comp
          ((p1kwR ((v.1 : E3), ((L.ex v : S2) : E3))).comp (p1wiP (v.1 : E3))) := funext fun v => by
      rw [← p1wiHat_id, ← p1wiHat_id]; rfl
    rw [e]
    intro v hv
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt 𝐈.tangent 𝓘(ℝ, E3) ∞
        (fun v : TangentBundle 𝐈 S2 => ((L.ex v : S2) : E3)) v :=
      p1kw_coe (L.smooth.contMDiffAt (L.isOpen.mem_nhds hv.1))
    have h2 : ContMDiffAt 𝐈.tangent 𝓘(ℝ, E3) ∞
        (fun v : TangentBundle 𝐈 S2 => ((v.1 : S2) : E3)) v :=
      p1kw_coe (contMDiff_proj (TangentSpace 𝐈) v)
    have h3 : 1 + (inner ℝ (v.1 : E3) ((L.ex v : S2) : E3) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < inner ℝ (v.1 : E3) ((L.ex v : S2) : E3) := hv.2
      linarith
    have k1 : ContMDiffAt 𝐈.tangent 𝓘(ℝ, E3 →L[ℝ] E3) ∞
        (fun v : TangentBundle 𝐈 S2 => p1wiP ((L.ex v : S2) : E3)) v :=
      (contDiff_p1wiP.contMDiff _).comp v h1
    have k2 : ContMDiffAt 𝐈.tangent 𝓘(ℝ, E3 →L[ℝ] E3) ∞
        (fun v : TangentBundle 𝐈 S2 => p1wiP ((v.1 : S2) : E3)) v :=
      (contDiff_p1wiP.contMDiff _).comp v h2
    have k3 : ContMDiffAt 𝐈.tangent 𝓘(ℝ, E3 →L[ℝ] E3) ∞
        (fun v : TangentBundle 𝐈 S2 => p1kwR ((v.1 : E3), ((L.ex v : S2) : E3))) v :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E3 × E3)) (g := p1kwR) v
        (p1kwR_smooth (r := ((v.1 : E3), ((L.ex v : S2) : E3))) h3).contMDiffAt (h2.prodMk_space h1)
    exact k1.clm_comp (k3.clm_comp k2)
  comp_J q v h := by
    have h3 : 1 + (inner ℝ (q : E3) ((L.ex ⟨q, v⟩ : S2) : E3) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < inner ℝ (q : E3) ((L.ex ⟨q, v⟩ : S2) : E3) := h.2
      linarith
    refine ContinuousLinearMap.ext fun x => ?_
    change retrD (L.ex ⟨q, v⟩) (p1kwR ((q : E3), ((L.ex ⟨q, v⟩ : S2) : E3)) (incD q (retrD q
      (crossL q (incD q x))))) = retrD (L.ex ⟨q, v⟩) (crossL (L.ex ⟨q, v⟩ : S2) (incD (L.ex ⟨q, v⟩)
        (retrD (L.ex ⟨q, v⟩) (p1kwR ((q : E3), ((L.ex ⟨q, v⟩ : S2) : E3)) (incD q x)))))
    rw [incD_retrD_of_perp q (inner_crossL_self _ _), incD_retrD_of_perp _ (p1kwR_perp h3 _),
      p1kwR_cross h3 (inner_incD q x)]
  zero q := by
    have h0 : L.ex ⟨q, (0 : E2)⟩ = q := L.ex_zero q
    refine ContinuousLinearMap.ext fun x => ?_
    change retrD (L.ex ⟨q, (0 : E2)⟩) (p1kwR ((q : E3), ((L.ex ⟨q, (0 : E2)⟩ : S2) : E3)) (incD q x)) = x
    rw [h0, p1kwR_apply, inner_incD, mul_zero, zero_smul, sub_zero, retrD_incD]

lemma p1kwLC_incD (L : LocalAddition E2 S2) {p : S2} {v : E2}
    (h : 1 + (inner ℝ (p : E3) ((L.ex ⟨p, v⟩ : S2) : E3) : ℝ) ≠ 0) (x : E2) :
    incD (L.ex ⟨p, v⟩) ((p1kwLC L).Γ p v x) =
      p1kwR ((p : E3), ((L.ex ⟨p, v⟩ : S2) : E3)) (incD p x) :=
  incD_retrD_of_perp _ (p1kwR_perp h _)

/-- **It is the parallel transport along the rays** `t ↦ ex_p(t v)` of the round metric, for
`ncM_localAddition`: the field `t ↦ Γ(p, t v) x` along `e(t) = ex_p(t v)` has at every time a
derivative in `ℝ³` normal to the sphere at `e(t)`. -/
theorem p1kwLC_parallel (p : S2) (v x : E2) (t : ℝ) :
    ∃ c : ℝ, HasDerivAt (fun t : ℝ => incD (ncM_localAddition.ex ⟨p, t • v⟩)
      ((p1kwLC ncM_localAddition).Γ p (t • v) x))
        (c • ((ncM_localAddition.ex ⟨p, t • v⟩ : S2) : E3)) t := by
  set V : E3 := incD p v with hV
  set X : E3 := incD p x with hX
  have hpV : inner ℝ (p : E3) V = 0 := inner_incD p v
  have hpX : inner ℝ (p : E3) X = 0 := inner_incD p x
  have hpp : inner ℝ (p : E3) (p : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  -- the norm of `p + t V`
  let N : ℝ → ℝ := fun t => Real.sqrt (1 + t ^ 2 * inner ℝ V V)
  have hpos : ∀ t : ℝ, 0 < 1 + t ^ 2 * inner ℝ V V := fun t => by
    have : 0 ≤ inner ℝ V V := real_inner_self_nonneg
    positivity
  have hN : ∀ t, ‖(p : E3) + incD p (t • v)‖ = N t := fun t => by
    have h : ‖(p : E3) + incD p (t • v)‖ ^ 2 = 1 + t ^ 2 * inner ℝ V V := by
      rw [← real_inner_self_eq_norm_sq, map_smul, ← hV]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hpp, hpV,
        conj_trivial]
      rw [real_inner_comm, hpV]; ring
    change _ = Real.sqrt (1 + t ^ 2 * inner ℝ V V)
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  have hNp : ∀ t, 0 < N t := fun t => Real.sqrt_pos.2 (hpos t)
  have hNs : ∀ t, N t ^ 2 = 1 + t ^ 2 * inner ℝ V V := fun t => Real.sq_sqrt (hpos t).le
  have he : ∀ t : ℝ, ((ncM_localAddition.ex ⟨p, t • v⟩ : S2) : E3) =
      (N t)⁻¹ • ((p : E3) + t • V) := fun t => by
    refine (ncM_ex_coe p (t • v)).trans ?_
    rw [hN, map_smul]
  have hc : ∀ t : ℝ, (inner ℝ (p : E3) ((ncM_localAddition.ex ⟨p, t • v⟩ : S2) : E3) : ℝ) =
      (N t)⁻¹ := fun t => by
    rw [he, inner_smul_right, inner_add_right, inner_smul_right, hpp, hpV]; ring
  have hF : ∀ t : ℝ, incD (ncM_localAddition.ex ⟨p, t • v⟩)
      ((p1kwLC ncM_localAddition).Γ p (t • v) x) =
        X - ((N t + 1)⁻¹ * (t * inner ℝ V X)) • ((1 + (N t)⁻¹) • (p : E3) + (t * (N t)⁻¹) • V) :=
      fun t => by
    have h1 : 1 + (inner ℝ (p : E3) ((ncM_localAddition.ex ⟨p, t • v⟩ : S2) : E3) : ℝ) ≠ 0 := by
      rw [hc]; have := inv_pos.2 (hNp t); positivity
    rw [p1kwLC_incD _ h1, p1kwR_apply, hc, he, inner_smul_left, inner_add_left, inner_smul_left,
      ← hX, hpX]
    have h2 := (hNp t).ne'
    have h3 : N t + 1 ≠ 0 := by have := hNp t; positivity
    have h4 : (1 + (N t)⁻¹)⁻¹ * ((N t)⁻¹ * (t * inner ℝ V X)) =
        (N t + 1)⁻¹ * (t * inner ℝ V X) := by field_simp
    simp only [conj_trivial, zero_add]
    rw [h4]
    congr 2
    match_scalars <;> ring
  have hNd : HasDerivAt N ((N t)⁻¹ * (t * inner ℝ V V)) t := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * inner ℝ V V) (2 * t * inner ℝ V V) t := by
      have := ((hasDerivAt_pow 2 t).mul_const (inner ℝ V V : ℝ)).const_add 1
      simpa using this
    convert h1.sqrt (hpos t).ne' using 1
    change _ = _ / (2 * N t)
    field_simp
  have hG : (fun t : ℝ => incD (ncM_localAddition.ex ⟨p, t • v⟩)
      ((p1kwLC ncM_localAddition).Γ p (t • v) x)) = fun t =>
        X - (inner ℝ V X * (t * (N t)⁻¹)) • (p : E3) -
          (inner ℝ V X * (t ^ 2 * (N t * (N t + 1))⁻¹)) • V := funext fun t => by
    rw [hF]
    have h2 := (hNp t).ne'
    have h3 : N t + 1 ≠ 0 := by have := hNp t; positivity
    match_scalars
    · ring
    · field_simp
    · field_simp
  rw [hG]
  have h2 := (hNp t).ne'
  have h3 : N t + 1 ≠ 0 := by have := hNp t; positivity
  have h4 := hNs t
  have ha : HasDerivAt (fun t => t * (N t)⁻¹) ((N t)⁻¹ ^ 3) t := by
    have h5 : HasDerivAt (fun t => t * (N t)⁻¹) (1 * (N t)⁻¹ + t *
      (-((N t)⁻¹ * (t * inner ℝ V V)) / N t ^ 2)) t := (hasDerivAt_id t).mul (hNd.inv h2)
    have e : (N t)⁻¹ ^ 3 = 1 * (N t)⁻¹ + t * (-((N t)⁻¹ * (t * inner ℝ V V)) / N t ^ 2) := by
      field_simp
      linear_combination -h4
    rw [e]; exact h5
  have hb : HasDerivAt (fun t => t ^ 2 * (N t * (N t + 1))⁻¹) (t * (N t)⁻¹ ^ 3) t := by
    have h5 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h6 : HasDerivAt (fun t => t ^ 2 * (N t * (N t + 1))⁻¹) (2 * t * (N t * (N t + 1))⁻¹ +
      t ^ 2 * (-((N t)⁻¹ * (t * inner ℝ V V) * (N t + 1) + N t * ((N t)⁻¹ * (t * inner ℝ V V))) /
        (N t * (N t + 1)) ^ 2)) t :=
      h5.mul ((hNd.mul (hNd.add_const 1)).inv (mul_ne_zero h2 h3))
    have e : t * (N t)⁻¹ ^ 3 = 2 * t * (N t * (N t + 1))⁻¹ +
      t ^ 2 * (-((N t)⁻¹ * (t * inner ℝ V V) * (N t + 1) + N t * ((N t)⁻¹ * (t * inner ℝ V V))) /
        (N t * (N t + 1)) ^ 2) := by
      field_simp
      linear_combination (-t * (2 * N t + 1)) * h4
    rw [e]; exact h6
  refine ⟨-(inner ℝ V X * (N t)⁻¹ ^ 2), ?_⟩
  have h6 := ((hasDerivAt_const t X).sub ((ha.const_mul (inner ℝ V X)).smul_const (p : E3))).sub
    ((hb.const_mul (inner ℝ V X)).smul_const V)
  have h7 : (0 : E3) - (inner ℝ V X * (N t)⁻¹ ^ 3) • (p : E3) -
      (inner ℝ V X * (t * (N t)⁻¹ ^ 3)) • V =
      (-(inner ℝ V X * (N t)⁻¹ ^ 2)) • ((ncM_localAddition.ex ⟨p, t • v⟩ : S2) : E3) := by
    rw [he]
    match_scalars <;> ring
  rw [← h7]
  exact h6

end GWMemoir
