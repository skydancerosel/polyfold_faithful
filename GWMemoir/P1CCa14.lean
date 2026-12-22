import GWMemoir.P1CCa13
import GWMemoir.P1CCa5
import GWMemoir.P1TTa10

/-!
# The corner charts near two nodes: the moved points and the parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73), for the
corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near the points `a₁ = a₂ = 0`.

* `p1cc_ghT_U`: the Möbius map `ω ↦ L(ω + q)/(1 + rω)` in the coordinate `1/χ` of the target;
* **`p1cc_exists_moved`**: let `M_{κ'} ∘ exp(η_{x₀'}) = M_κ ∘ exp(η_{x₀}) ∘ (D ⊔ id ⊔ id)`.
  The points `1/w₀(x)`, `1/w₁(x)` of `A` which `M_κ ∘ exp(η_x)` maps to `κ'₀`, `κ'₁` are sc-smooth in `x`;
* **`p1cc_along`**: the parameters `q(s)` of the domain maps along sc-smooth `(a₁, a₂, w₀, w₁)`, with
  `D_A(1) = 1/w₀`, `D_A(i) = 1/w₁`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

/-! ## 1. The values at the pole -/

/-- `ω ↦ L(ω + q)/(1 + rω)` in the coordinate `1/χ` of the target. -/
theorem p1cc_ghT_U {L q r y : ℂ} (hL : L ≠ 0) (hd : 1 - q * r ≠ 0) (hy : y + q ≠ 0) :
    p1Mob (p1ng1GhT L q r) (nodeU_chart.symm y) = p1ttU ((1 + r * y) / (L * (y + q))) := by
  by_cases h : 1 + r * y = 0
  · have hy0 : y ≠ 0 := fun e => by rw [e, mul_zero, add_zero] at h; exact one_ne_zero h
    rw [h, zero_div, p1ttU_zero, p1ng1GhT, dif_pos ⟨hL, hd⟩, p1nf4_mob_trOf]
    change nodeSaMfd_mob (L * q) L 1 r (nodeSaMfd_mob 0 1 1 0 (nodeU_chart.symm y)) = _
    rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne y) (by rw [nodeSa_chi_chi_symm]; simpa using hy0),
      nodeSa_chi_chi_symm]
    have e1 : nodeSaMfd_F 0 1 1 0 y = y⁻¹ := by simp [nodeSaMfd_F]
    have hr : r = -y⁻¹ := by
      field_simp
      linear_combination h
    rw [e1, nodeSaMfd_mob_pole (nodeSa_chi_symm_ne _) (by
      rw [nodeSa_chi_chi_symm, hr, div_one, neg_neg])]
  · rw [p1ng1_mob_ghT hL hd h, p1ttU_of (div_ne_zero h (mul_ne_zero hL hy))]
    congr 1
    field_simp

/-! ## 2. The moved points -/

section Moved

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hs1 : ∀ j, C.A.s0 j = 1)

include hL in
/-- The map of the corner chart over `a₁ = a₂ = 0`. -/
lemma p1cc_E00 (κ : p1Conf3) (x : (ntEuSc C) 0) (z : chain3.X.S) :
    p1CMapE00 C κ x z = p1Mob κ (p1ccUx x z) := by
  rw [p1CMapE00, hL]; rfl

include hL hσ hs1 in
/-- **The two moved points on `A`**, in the coordinate `1/χ`, for `x₀'` below a radius which
depends on `κ'` only. -/
theorem p1cc_exists_moved (κ' : p1Conf3) : ∃ r : ℝ, 0 < r ∧
    ∀ (κ : p1Conf3) (x₀ x₀' : (ntEuSc C) 0) (D : HolAutS2), ‖x₀'‖ < r →
      P1ccRel0 C κ κ' x₀ x₀' D →
      ∃ (U : Set ((ntEuSc C) 0)) (w : (ntEuSc C) 0 → ℂ × ℂ), IsOpen U ∧ x₀ ∈ U ∧
        ContinuousOn w U ∧ IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U w ∧
        (w x₀).1 ≠ (w x₀).2 ∧ D.φ (pt 0) = p1ttU (w x₀).1 ∧ D.φ (pt 1) = p1ttU (w x₀).2 ∧
        ∀ x ∈ U, p1Mob κ (p1ccUx x (NTSph.comp chain3.k 0 (p1ttU (w x).1))) = p1Pt κ' 0 ∧
          p1Mob κ (p1ccUx x (NTSph.comp chain3.k 0 (p1ttU (w x).2))) = p1Pt κ' 1 := by
  have hA := p1csA1_isStdNeck C
  have hGC := p1csA1_glueCharts C
  have h1 := p1cc_s0A1 (C := C) hs1
  obtain ⟨r, hr, z, κz, hκz, hnd⟩ := p1tt_nondeg_pt hA C.δ C.h0 C.hmono (p1ccD1 C) 0
    (p1tt_pt0_not_mem_N hGC h1) κ'
  obtain ⟨r', hr', z', κz', hκz', hnd'⟩ := p1tt_nondeg_pt hA C.δ C.h0 C.hmono (p1ccD1 C) 1
    (p1nl_pt1_not_mem_N hGC h1) κ'
  have hOc : Continuous fun x : (ntEuSc C) 0 => p1ccOA hσ 0 x := (p1ccOA hσ 0).continuous
  obtain ⟨ρ, hρ, hρb⟩ := Metric.eventually_nhds_iff.1 ((hOc.norm.continuousAt (x := 0)).eventually
    (gt_mem_nhds (by rw [map_zero, norm_zero]; exact lt_min hr hr' :
      ‖p1ccOA hσ 0 (0 : (ntEuSc C) 0)‖ < min r r')))
  refine ⟨ρ, hρ, fun κ x₀ x₀' D hx₀' hrel => ?_⟩
  have hb : ‖p1ccOA hσ 0 x₀'‖ < min r r' := hρb (by rwa [dist_zero_right])
  set e : p1Conf3 := p1nf4TrOf D with he
  have heD : ∀ y, p1Mob e y = D.φ y := fun y => p1nf4_mob_trOf D y
  have hU0 : ∀ (c : p1Conf3) (x : (ntEuSc C) 0) (y : S2),
      p1nnU0 c (p1ccOA hσ 0 x) (Sum.inl y) = p1Mob c (p1ccUx x (NTSph.comp chain3.k 0 y)) :=
    fun c x y => congrArg (p1Mob c) (p1ccUx_OA_inl hσ x y)
  have hrel' : ∀ y, p1nnU0 κ' (p1ccOA hσ 0 x₀') (Sum.inl y) =
      p1nnU0 κ (p1ccOA hσ 0 x₀) (Sum.inl (p1Mob e y)) := fun y => by
    rw [hU0, hU0, heD, ← p1cc_E00 hL, ← p1cc_E00 hL]
    exact hrel.relA y
  have hfix : ∀ i : Fin 3, ntocEta C x₀' (NTSph.comp chain3.k 0 (pt i)) = 0 →
      p1nnU0 κ' (p1ccOA hσ 0 x₀') (Sum.inl (pt i)) = p1Pt κ' i := fun i h => by
    rw [hU0, p1ccUx_A, h]
    exact (congrArg (p1Mob κ') (p1NLoc.ex_zero (pt i))).trans (p1Mob_eval κ' i)
  obtain ⟨Ux, v, hUo, hxU, hvc, hvs, hve, hvp⟩ := p1tt_moved hA C.δ C.h0 C.hmono (p1ccD1 C) hGC h1
    (e := e) ((heD _).trans hrel.fix) hrel' (hfix 0 (p1cc_eta_sig hσ x₀').1)
    (hfix 1 (p1cc_eta_sig hσ x₀').2) ⟨z, κz, hκz, hnd _ (hb.trans_le (min_le_left _ _))⟩
    ⟨z', κz', hκz', hnd' _ (hb.trans_le (min_le_right _ _))⟩
  -- the two values in the coordinate `1/χ`
  let W : ℂ × ℂ → ℂ × ℂ := fun v => (Complex.exp (2 * Real.pi * v.1) * (1 + v.2),
    Complex.exp (2 * Real.pi * v.1) * (-mI + v.2))
  have hW : ContDiff ℝ ∞ W := by
    have e1 : ContDiff ℝ ∞ fun v : ℂ × ℂ => Complex.exp (2 * Real.pi * v.1) :=
      (contDiff_const.mul contDiff_fst).cexp
    exact (e1.mul (contDiff_const.add contDiff_snd)).prodMk
      (e1.mul (contDiff_const.add contDiff_snd))
  have hD0 : ∀ v a, p1ttU (W v).1 = p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (a, v)) (pt 0) :=
    fun v a => (p1ttD_pt0 (a, v)).symm
  have hD1 : ∀ v a, p1ttU (W v).2 = p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (a, v)) (pt 1) :=
    fun v a => by rw [← p1ttU_negI]; exact (p1tt_cf_U (a, v) _).symm
  set U : Set ((ntEuSc C) 0) := (fun x => p1ccOA hσ 0 x) ⁻¹' Ux with hU
  have hUU : IsOpen U := hUo.preimage hOc
  have hUd := p1nsi_isScDomain hUU
  have hvO : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U fun x => v (p1ccOA hσ 0 x) :=
    IsScSmooth.comp hUd (p1nsi_isScDomain hUo) hvs ((p1ccOA hσ).isScSmooth hUd) fun x hx => hx
  refine ⟨U, fun x => W (v (p1ccOA hσ 0 x)), hUU, hxU, ?_, ?_, fun h => ?_, ?_, ?_,
    fun x hx => ⟨?_, ?_⟩⟩
  · exact hW.continuous.comp_continuousOn (hvc.comp hOc.continuousOn fun x hx => hx)
  · have h1 : IsScSmooth (E := ScBanach.const (ℂ × ℂ)) (F := ScBanach.const (ℂ × ℂ)) univ W :=
      IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) hW.contDiffOn
    exact h1.comp hUd (isScDomain_univ _) hvO (mapsTo_univ _ _)
  · have h2 : D.φ (pt 0) = D.φ (pt 1) := by
      rw [← heD, ← heD, ← hve 0, ← hve 0, ← hD0, ← hD1, h]
    exact absurd (pt_injective (Function.LeftInverse.injective D.left h2)) (by decide)
  · rw [← heD, ← hve 0, hD0 _ 0]
  · rw [← heD, ← hve 0, hD1 _ 0]
  · rw [hD0 _ 0, ← hU0]; exact (hvp _ hx 0).1
  · rw [hD1 _ 0, ← hU0]; exact (hvp _ hx 0).2

end Moved

/-! ## 3. The parameters along `s` -/

section Along

variable {w₀ w₁ : ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}

/-- The values of `D_A` at `e₀`, `e₁`. -/
theorem P1ccNd.marks {AB : ℂ × ℂ} (H : P1ccNd AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N)
    {q : ℂ × p1ccPar} (hq : q ∈ N) {z : ℂ × ℂ × ℂ × ℂ} (hs : p1ccSol z q) :
    p1Mob (p1ttCf K1 K2 Dp q) (pt 0) = p1ttU z.2.2.1 ∧
      p1Mob (p1ttCf K1 K2 Dp q) (pt 1) = p1ttU z.2.2.2 := by
  have hA := p1ccOk.A_ne (H.ok q hq)
  have hdet := (H.ua q hq).2
  have hE : p1mxE mI kI (p1ccMx q) = (sdnl_cZ q.1 * sdnl_cZ q.2.1) ^ 2 *
    p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 := rfl
  have h0 := hs.pt0
  have h1 := hs.pt1
  rw [← hE] at h0 h1
  change q.2.2.1 - q.2.2.2 * p1mxE mI kI (p1ccMx q) ≠ 0 at hdet
  have hd := p1mx_UA_det (H.ua q hq)
  rw [H.domA hq]
  change p1Mob (p1ng1GhT (1 / q.2.2.1) (p1mxE mI kI (p1ccMx q)) (q.2.2.2 / q.2.2.1)) _ = _ ∧
    p1Mob (p1ng1GhT (1 / q.2.2.1) (p1mxE mI kI (p1ccMx q)) (q.2.2.2 / q.2.2.1)) _ = _
  change 1 - p1mxE mI kI (p1ccMx q) * (q.2.2.2 / q.2.2.1) ≠ 0 at hd
  generalize p1mxE mI kI (p1ccMx q) = E at h0 h1 hdet hd ⊢
  constructor
  · have hy : (1 : ℂ) + E ≠ 0 := fun e => hdet (by
      rw [e, mul_zero] at h0
      linear_combination h0 - q.2.2.2 * e)
    rw [← nodeSa_chi_symm_one, p1cc_ghT_U (one_div_ne_zero hA) hd hy]
    congr 1
    rw [div_eq_iff (mul_ne_zero (one_div_ne_zero hA) hy)]
    field_simp
    linear_combination h0
  · have hy : mI + E ≠ 0 := fun e => hdet (by
      rw [e, mul_zero] at h1
      linear_combination h1 - q.2.2.2 * e)
    rw [← nodeSa_chi_symm_I, p1cc_ghT_U (one_div_ne_zero hA) hd hy]
    congr 1
    rw [div_eq_iff (mul_ne_zero (one_div_ne_zero hA) hy)]
    field_simp
    linear_combination h1

/-- **The parameters along `s`**: for sc-smooth `z = (a₁, a₂, w₀, w₁)` with
`z(s₀) = (0, 0, w₀°, w₁°)`, `w₀° ≠ w₁°`, sc-smooth `q(s) ∈ N` with the conditions `p1ccSol`. -/
theorem p1cc_along (hw : w₀ ≠ w₁)
    (H : P1ccNd (p1ccAB w₀ w₁) K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N)
    {S : ScBanach} {U : Set (S 0)} (hU : IsOpen U) {z : S 0 → ℂ × ℂ × ℂ × ℂ}
    (hz : IsScSmooth (F := ScBanach.const (ℂ × ℂ × ℂ × ℂ)) U z) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    (hz₀ : z s₀ = (0, 0, w₀, w₁)) :
    ∃ (V : Set (S 0)) (q : S 0 → ℂ × p1ccPar), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧
      IsScSmooth (F := ScBanach.const (ℂ × p1ccPar)) V q ∧
      q s₀ = ((0 : ℂ), ((0 : ℂ), p1ccAB w₀ w₁)) ∧ ∀ s ∈ V, q s ∈ N ∧ p1ccSol (z s) (q s) := by
  obtain ⟨P, hP0, N₁, hN₁o, hN₁, hPs, hP⟩ := p1cc_param hw
  have hzc : ContinuousOn z U := hz.isSc1.isSc0.continuousOn_base
  have hG : IsOpen (N₁ ∩ P ⁻¹' N) := hPs.continuousOn.isOpen_inter_preimage hN₁o H.isOpen
  have hVo : IsOpen (U ∩ z ⁻¹' (N₁ ∩ P ⁻¹' N)) := hzc.isOpen_inter_preimage hU hG
  have hVd := p1nsi_isScDomain hVo
  refine ⟨_, fun s => P (z s), hVo, ⟨hs₀, ?_, ?_⟩, inter_subset_left, ?_,
    by change P (z s₀) = _; rw [hz₀, hP0]; try rfl,
    fun s hs => ⟨hs.2.2, hP _ hs.2.1⟩⟩
  · rw [hz₀]; exact hN₁
  · change P (z s₀) ∈ N
    rw [hz₀, hP0]; exact H.mem
  · have hPd : IsScDomain (ScBanach.const (ℂ × ℂ × ℂ × ℂ)) N₁ :=
      p1nsi_isScDomain (Y := ScBanach.const (ℂ × ℂ × ℂ × ℂ)) hN₁o
    have h1 : IsScSmooth (E := ScBanach.const (ℂ × ℂ × ℂ × ℂ))
        (F := ScBanach.const (ℂ × p1ccPar)) N₁ P :=
      IsScSmooth.of_contDiffOn_finiteDimensional hPd hPs
    exact h1.comp hVd hPd (hz.of_subset hVd inter_subset_left) fun s hs => hs.2.1

end Along

end GWMemoir
