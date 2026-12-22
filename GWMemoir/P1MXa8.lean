import GWMemoir.P1MXa7

/-!
# The domain map and the sc-smooth parameters at a point where one neck of a corner chart is glued

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(transitions between the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

Let `q = (a₂, (c₁, A, B))` be the parameters of `GWMemoir.P1MXa7`.

* `p1mxCA`, **`p1mx_domA`**: the map `D_A` as a Möbius transformation of the sphere on which `A` and
  `B` are glued, in the coordinate of `A`; `p1mx_CA_smooth`: it depends smoothly on `q`;
* **`p1mx_CA_scale`**: `D_A ∘ S_{c₁} = S_{c₁^{new}} ∘ D_B` on the whole sphere, `S_c : χ ↦ cχ`;
* **`p1mx_CA_marks`**: `D_A` maps the marked points `c₁`, `c₁c₂`, `−i c₁c₂` to those of the new
  parameters;
* **`p1mx_par_sc`**: for sc-smooth `(c₁, a₂, w₀, w₁)` on an sc-space `S`, the parameter map
  `P : S → ℂ × ℂ³` with the conditions `p1mxSol`, and the neck coefficients `P1mxCoef` with
  `b(P s) = a₂(s)`, whose values at `P s` are the data of `D_B`, `D_C`: the hypotheses of
  `GWMemoir.p1mx_neck_tt` on the parameters.
-/

open Set Filter Topology Polyfold Metric
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck

/-- Two continuous maps of the sphere that agree off finitely many points are equal. -/
theorem p1mx_eq_of_chi {f g : S2 → S2} (hf : Continuous f) (hg : Continuous g) {F : Set ℂ}
    (hF : F.Finite) (h : ∀ w, w ∉ F → f (nodeU_chart.symm w) = g (nodeU_chart.symm w)) (y : S2) :
    f y = g y := by
  have : Nontrivial S2 := ⟨⟨pt 0, pt 2, by simpa using pt_injective.ne (by decide)⟩⟩
  have hF' : ((nodeU_chart.symm '' F) ∪ {-pt 2} : Set S2).Finite :=
    (hF.image _).union (finite_singleton _)
  refine congrFun (Continuous.ext_on (dense_univ.sdiff_finite hF') hf hg fun y hy => ?_) y
  have hy2 : y ≠ -pt 2 := fun e => hy.2 (Or.inr e)
  have e := nodeSa_chi_symm_chi hy2
  rw [← e]
  exact h _ fun hw => hy.2 (Or.inl ⟨_, hw, e⟩)

/-- `{w | a + b w = 0}` is finite for `a ≠ 0`. -/
lemma p1mx_finite_lin {a : ℂ} (b : ℂ) (ha : a ≠ 0) : {w : ℂ | a + b * w = 0}.Finite := by
  refine (finite_singleton (-a / b)).subset fun w hw => ?_
  have hw' : a + b * w = 0 := hw
  have hb : b ≠ 0 := fun e => ha (by rw [e, zero_mul, add_zero] at hw'; exact hw')
  rw [mem_singleton_iff, eq_div_iff hb]
  linear_combination hw'

lemma p1mx_continuous_mob (c : p1Conf3) : Continuous (p1Mob c) :=
  (contMDiff_p1Mob_left c).continuous

section DA

variable (m k : ℂ)

/-- `e = (c₁c₂)²S`. -/
def p1mxE (q : ℂ × p1ccPar) : ℂ :=
  (q.2.1 * sdnl_cZ q.1) ^ 2 * p1ccS m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2

/-- **The map `D_A` as a Möbius transformation of `S²`.** -/
def p1mxCA (q : ℂ × p1ccPar) : p1Conf3 :=
  p1ng1GhT (1 / q.2.2.1) (p1mxE m k q) (q.2.2.2 / q.2.2.1)

/-- The parameters at which `D_A` is a Möbius transformation. -/
def p1mxUA : Set (ℂ × p1ccPar) := {q | q ∈ p1mxU m k ∧ q.2.2.1 - q.2.2.2 * p1mxE m k q ≠ 0}

lemma p1mx_mem_UA_zero {c1 A B : ℂ} (hA : A ≠ 0) (hF : A + B * c1 ≠ 0) :
    ((0 : ℂ), (c1, A, B)) ∈ p1mxUA m k := by
  refine ⟨p1mx_mem_U_zero m k hA hF, ?_⟩
  change A - B * ((c1 * sdnl_cZ 0) ^ 2 * _) ≠ 0
  rw [sdnl_cZ_zero]
  simpa using hA

lemma p1mx_e_smoothAt {q : ℂ × p1ccPar} (h : q ∈ p1mxU m k) :
    ContDiffAt ℝ ∞ (p1mxE m k) q := by
  obtain ⟨h1, h2, h3, h4⟩ := p1mx_coord_smooth
  exact (((h1.mul h2).pow 2).contDiffAt).mul (p1mx_S_smoothAt m k (p1ccOk.E_ne h))

theorem p1mx_isOpen_UA : IsOpen (p1mxUA m k) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨h1, h2, h3, h4⟩ := p1mx_coord_smooth
  have h := (h3.continuous.continuousAt (x := q)).sub
    (h4.continuous.continuousAt.mul (p1mx_e_smoothAt m k hq.1).continuousAt)
  filter_upwards [(p1mx_isOpen_U m k).mem_nhds hq.1, h.eventually_ne hq.2] with x a b
  exact ⟨a, b⟩

variable {m k}

lemma p1mx_UA_det {q : ℂ × p1ccPar} (h : q ∈ p1mxUA m k) :
    1 - p1mxE m k q * (q.2.2.2 / q.2.2.1) ≠ 0 := by
  have hA := p1ccOk.A_ne h.1
  have e : 1 - p1mxE m k q * (q.2.2.2 / q.2.2.1) =
      (q.2.2.1 - q.2.2.2 * p1mxE m k q) / q.2.2.1 := by field_simp
  rw [e]; exact div_ne_zero h.2 hA

/-- **The Möbius transformation in the coordinate of `A`.** -/
theorem p1mx_domA {q : ℂ × p1ccPar} (h : q ∈ p1mxUA m k) {y : ℂ}
    (hy : q.2.2.1 + q.2.2.2 * y ≠ 0) :
    p1Mob (p1mxCA m k q) (nodeU_chart.symm y) =
      nodeU_chart.symm (p1ccDA m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 y) := by
  have hA := p1ccOk.A_ne h.1
  have e : 1 + q.2.2.2 / q.2.2.1 * y = (q.2.2.1 + q.2.2.2 * y) / q.2.2.1 := by field_simp
  rw [p1mxCA, p1ng1_mob_ghT (one_div_ne_zero hA) (p1mx_UA_det h)
    (by rw [e]; exact div_ne_zero hy hA), e]
  congr 1
  rw [p1mxE, p1ccDA]
  generalize q.2.2.1 + q.2.2.2 * y = X at hy ⊢
  field_simp

/-- **`D_A` depends smoothly on the parameters.** -/
theorem p1mx_CA_smooth {q : ℂ × p1ccPar} (h : q ∈ p1mxUA m k) :
    ContMDiffAt 𝓘(ℝ, ℂ × p1ccPar) p1I3 ∞ (p1mxCA m k) q := by
  obtain ⟨h1, h2, h3, h4⟩ := p1mx_coord_smooth
  have hA := p1ccOk.A_ne h.1
  exact p1tt_contMDiffAt_GhT (p1cc_div contDiffAt_const h3.contDiffAt hA)
    (p1mx_e_smoothAt m k h.1) (p1cc_div h4.contDiffAt h3.contDiffAt hA) (one_div_ne_zero hA)
    (p1mx_UA_det h)

/-- **Over `a₂ = 0` the map `D_A` is `y ↦ y/(A + By)`.** -/
theorem p1mx_domA_zero {q : ℂ × p1ccPar} (h : q ∈ p1mxUA m k) (hq : q.1 = 0) {y : ℂ}
    (hy : q.2.2.1 + q.2.2.2 * y ≠ 0) :
    p1Mob (p1mxCA m k q) (nodeU_chart.symm y) =
      nodeU_chart.symm (y / (q.2.2.1 + q.2.2.2 * y)) := by
  rw [p1mx_domA h hy, p1cc_DA_zero (by rw [hq, sdnl_cZ_zero, mul_zero])]

/-- **`D_A ∘ S_{c₁} = S_{c₁^{new}} ∘ D_B`** on the sphere. -/
theorem p1mx_CA_scale {q : ℂ × p1ccPar} (h : q ∈ p1mxUA m k) {K1 K2 Dp : ℂ × p1ccPar → ℂ}
    (e1 : K1 q = p1mxK1 m k q) (e2 : K2 q = p1mxK2 q)
    (e3 : Complex.exp (-2 * Real.pi * Dp q) = p1mxQp m k q) (hq : q ∈ p1ttLa K1 K2)
    (hc : q.2.1 ≠ 0) {d : ℂ} (hd : d ≠ 0)
    (hdc : p1ccC1 m k q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 = d) (y : S2) :
    p1Mob (p1mxCA m k q) (sdlJ_scale q.2.1 hc y) =
      sdlJ_scale d hd (p1Mob (p1ttCf K1 K2 Dp q) y) := by
  have hA := p1ccOk.A_ne h.1
  refine p1mx_eq_of_chi ((p1mx_continuous_mob _).comp (sdlJ_scale _ hc).continuous)
    ((sdlJ_scale d hd).continuous.comp (p1mx_continuous_mob _))
    (p1mx_finite_lin (q.2.2.2 * q.2.1) hA) (fun w hw => ?_) y
  have hw' : q.2.2.1 + q.2.2.2 * q.2.1 * w ≠ 0 := hw
  simp only [Function.comp_apply]
  rw [sdlJ_scale_chi, p1mx_domA h (by rw [← mul_assoc]; exact hw'), p1cc_DA_DB h.1 hw', hdc,
    p1mx_domB h.1 e1 e2 e3 hq hw', sdlJ_scale_chi]

/-- **The marked points**: `D_A` maps `c₁`, `p = c₁c₂`, `−ip` to `c₁^{new}`, `p^{new}`,
`−ip^{new}`, `p^{new} = p/E`. -/
theorem p1mx_CA_marks {q : ℂ × p1ccPar} (h : q ∈ p1mxUA Complex.I (1 - Complex.I))
    (hp : q.2.2.1 + q.2.2.2 * (q.2.1 * sdnl_cZ q.1) ≠ 0)
    (hp' : q.2.2.1 + q.2.2.2 * (-Complex.I * (q.2.1 * sdnl_cZ q.1)) ≠ 0) :
    p1Mob (p1mxCA Complex.I (1 - Complex.I) q) (nodeU_chart.symm q.2.1) =
        nodeU_chart.symm (p1ccC1 Complex.I (1 - Complex.I) q.2.1 (sdnl_cZ q.1) q.2.2.1
          q.2.2.2) ∧
      p1Mob (p1mxCA Complex.I (1 - Complex.I) q) (nodeU_chart.symm (q.2.1 * sdnl_cZ q.1)) =
        nodeU_chart.symm (q.2.1 * sdnl_cZ q.1 /
          p1ccE (1 - Complex.I) q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2) ∧
      p1Mob (p1mxCA Complex.I (1 - Complex.I) q)
          (nodeU_chart.symm (-Complex.I * (q.2.1 * sdnl_cZ q.1))) =
        nodeU_chart.symm (-Complex.I * (q.2.1 * sdnl_cZ q.1 /
          p1ccE (1 - Complex.I) q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2)) := by
  have hE := p1ccOk.E_ne h.1
  have hF := p1ccOk.F_ne h.1
  refine ⟨?_, ?_, ?_⟩
  · have hw : q.2.2.1 + q.2.2.2 * q.2.1 * 1 ≠ 0 := by rw [mul_one]; exact hF
    have e := p1cc_DA_DB h.1 hw
    rw [mul_one, p1cc_DB_one h.1, mul_one] at e
    rw [p1mx_domA h hF, e]
  · rw [p1mx_domA h hp]
    congr 1
    rw [p1ccDA, p1ccS]
    have hEd : p1ccE (1 - Complex.I) q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 =
      q.2.2.1 + (1 - Complex.I) * q.2.2.2 * (q.2.1 * sdnl_cZ q.1) := rfl
    generalize p1ccE (1 - Complex.I) q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 = X at hE hEd ⊢
    generalize q.2.1 * sdnl_cZ q.1 = p at hp hEd ⊢
    have e : (p + p ^ 2 * (Complex.I * q.2.2.2 / X)) * X =
        p * X + p ^ 2 * (Complex.I * q.2.2.2) := by
      field_simp
    rw [div_eq_div_iff hp hE, e, hEd]
    ring
  · rw [p1mx_domA h hp']
    congr 1
    rw [p1ccDA, p1ccS]
    have hEd : p1ccE (1 - Complex.I) q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 =
      q.2.2.1 + (1 - Complex.I) * q.2.2.2 * (q.2.1 * sdnl_cZ q.1) := rfl
    generalize p1ccE (1 - Complex.I) q.2.1 (sdnl_cZ q.1) q.2.2.1 q.2.2.2 = X at hE hEd ⊢
    generalize q.2.1 * sdnl_cZ q.1 = p at hp' hEd ⊢
    have e : (-Complex.I * p + p ^ 2 * (Complex.I * q.2.2.2 / X)) * X =
        -Complex.I * p * X + p ^ 2 * (Complex.I * q.2.2.2) := by
      field_simp
    rw [show -Complex.I * (p / X) = -Complex.I * p / X by ring, div_eq_div_iff hp' hE, e, hEd]
    linear_combination (0 : ℂ) * Complex.I_sq

end DA

/-! ## The parameters on an sc-space -/

section Sc

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

/-- **The parameters on an sc-space.**  For sc-smooth `z = (c₁, a₂, w₀, w₁)` with `a₂(s₀) = 0`,
`w₀(s₀) ≠ w₁(s₀)`, such that `D_A⁻¹(c₁(s₀)) ≠ ∞`, there are near `s₀` an sc-smooth parameter map `P`
with the conditions `p1mxSol`, and coefficients which satisfy the hypotheses of the neck theorem
`GWMemoir.p1mx_neck_tt` for `a = a₂`. -/
theorem p1mx_par_sc {S : ScBanach} {Us : Set (S 0)} (hUs : IsOpen Us)
    {z : S 0 → ℂ × ℂ × ℂ × ℂ} (hz : IsScSmooth (F := ScBanach.const (ℂ × ℂ × ℂ × ℂ)) Us z)
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (ha₀ : (z s₀).2.1 = 0) (hw : (z s₀).2.2.1 ≠ (z s₀).2.2.2)
    (hF : (p1mxAB' (z s₀).2.2.1 (z s₀).2.2.2).1 +
      (p1mxAB' (z s₀).2.2.1 (z s₀).2.2.2).2 * (z s₀).1 ≠ 0) :
    ∃ (V : Set (S 0)) (P : S 0 → ℂ × p1ccPar) (w₀ : p1ccPar) (K1 K2 Dp Dm : ℂ × p1ccPar → ℂ)
      (M : ℝ) (Vw : Set p1ccPar), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ Us ∧
      w₀ = (p1mxC1 (z s₀).1 (z s₀).2.2.1 (z s₀).2.2.2, p1ccAB (z s₀).2.2.1 (z s₀).2.2.2) ∧
      P s₀ = ((0 : ℂ), w₀) ∧ IsScSmooth (F := ScBanach.const (ℂ × p1ccPar)) V P ∧
      P1mxCoef w₀ (p1ccB (p1mxQp mI kI) (p1mxQm kI)) K1 K2 Dp Dm M Vw ∧
      ∀ s ∈ V, p1mxSol (z s) (P s) ∧ P s ∈ p1mxUA mI kI ∧
        p1ccB (p1mxQp mI kI) (p1mxQm kI) (P s) = (z s).2.1 ∧ ((z s).2.1 = 0 ↔ (P s).1 = 0) ∧
        K1 (P s) = p1mxK1 mI kI (P s) ∧ K2 (P s) = p1mxK2 (P s) ∧
        Complex.exp (-2 * Real.pi * Dp (P s)) = p1mxQp mI kI (P s) ∧
        Complex.exp (2 * Real.pi * Dm (P s)) = p1mxQm kI (P s) := by
  have e0 : z s₀ = ((z s₀).1, 0, (z s₀).2.2.1, (z s₀).2.2.2) :=
    Prod.ext rfl (Prod.ext ha₀ rfl)
  obtain ⟨Q, hQ0, N, hNo, hN0, hQs, hQ⟩ := p1mx_param hw hF
  rw [← e0] at hN0 hQ0
  set w₀ : p1ccPar :=
    (p1mxC1 (z s₀).1 (z s₀).2.2.1 (z s₀).2.2.2, p1ccAB (z s₀).2.2.1 (z s₀).2.2.2) with hw₀
  have hok := (hQ _ hN0).mem
  rw [hQ0] at hok
  have hA := p1ccOk.A_ne hok
  have hF' := p1ccOk.F_ne hok
  obtain ⟨K1, K2, Dp, Dm, M, r, hr, -, hC, hval⟩ := p1mx_coef_of_nk (p1mx_nk mI kI hA hF')
  have hzc : ContinuousOn z Us := hz.isSc1.isSc0.continuousOn_base
  have hQc : ContinuousOn Q N := hQs.continuousOn
  set G : Set (ℂ × p1ccPar) := ball ((0 : ℂ), w₀) r ∩ p1mxUA mI kI with hG
  have hGo : IsOpen G := isOpen_ball.inter (p1mx_isOpen_UA mI kI)
  have hNG : IsOpen (N ∩ Q ⁻¹' G) := hQc.isOpen_inter_preimage hNo hGo
  have hVo : IsOpen (Us ∩ z ⁻¹' (N ∩ Q ⁻¹' G)) := hzc.isOpen_inter_preimage hUs hNG
  have hVd : IsScDomain S (Us ∩ z ⁻¹' (N ∩ Q ⁻¹' G)) := p1nsi_isScDomain hVo
  refine ⟨Us ∩ z ⁻¹' (N ∩ Q ⁻¹' G), fun s => Q (z s), w₀, K1, K2, Dp, Dm, M, ball w₀ r, hVo,
    ⟨hs₀, hN0, ?_⟩, inter_subset_left, rfl, hQ0, ?_, hC, fun s hs => ?_⟩
  · change Q (z s₀) ∈ G
    rw [hQ0]
    exact ⟨mem_ball_self hr, p1mx_mem_UA_zero mI kI hA hF'⟩
  · exact p1nex_isScSmooth_contDiffOn_comp hVd (hz.of_subset hVd inter_subset_left) hNo
      (fun s hs => hs.2.1) hQs
  · obtain ⟨-, hN, hB, hU⟩ := hs
    obtain ⟨h1, h2, h3, h4, -⟩ := hval _ hB
    exact ⟨hQ _ hN, hU, (hQ _ hN).b2, (hQ _ hN).zero2, h1, h2, h3, h4⟩

/-- **The hypotheses are satisfiable**: `S = ℂ`, `z(a) = (1, a, 1, −i)`. -/
theorem p1mx_par_sc_witness :
    IsScSmooth (E := ScBanach.const ℂ) (F := ScBanach.const (ℂ × ℂ × ℂ × ℂ)) univ
        (fun a : ℂ => ((1 : ℂ), a, (1 : ℂ), -mI)) ∧ (1 : ℂ) ≠ -mI ∧
      (p1mxAB' 1 (-mI)).1 + (p1mxAB' 1 (-mI)).2 * 1 ≠ 0 :=
  ⟨IsScSmooth.of_contDiffOn_finiteDimensional (p1nsi_isScDomain isOpen_univ)
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn,
    p1mx_param_witness.1, p1mx_param_witness.2.1⟩

end Sc

end GWMemoir
