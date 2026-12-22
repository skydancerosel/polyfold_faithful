import GWMemoir.P1NN114

/-!
# The lift between two ghost-bubble charts at every position, in two steps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58),
Lemma 3.15 and Proposition 3.39 (pp. 73, 94).

* `P1ng1Rel0 c c' x x' Q`: `M_{c'} ∘ exp(η_{x'}) = M_c ∘ exp(η_x) ∘ D_Q` on the nodal domain;
* `p1ng1_lift_good`: the lift `P1ng1Lift` for `‖x₀‖ < r₁` and `‖x₀'‖ < r₂(c')`, when the factor of
  `μ_Q` is admissible;
* **`p1ng1_lift_two`**: a radius `R(c) > 0`, depending on the centre `c` only, such that for
  `‖x₀‖ < R(c)`, `‖x₀'‖ < R(c')` and every `Q` there are a centre `c″` and `x″` with a lift from
  `c` to `c″` near `(0, x₀)` and a lift from `c″` to `c'` near `(0, x″)`, each with all of its data
  (`c″ = c`, `x″ = x₀` when the factor of `μ_Q` is admissible, and `c″ = (c₀, M_c(Q_i), c₂)`,
  `Q_i` the point with factor `i`, in the other case).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The centre `(c₀, M_c(Q), c₂)` -/

/-- The centre `c″` with `M_{c″} = M_c ∘ μ_Q`. -/
def p1ng1Cc (c : p1Conf3) (Q : S2) (h0 : Q ≠ pt 0) (h2 : Q ≠ pt 2) : p1Conf3 :=
  ⟨(p1Mob c (pt 0), p1Mob c Q, p1Mob c (pt 2)), fun h => h0 (p1Mob_injective c h).symm,
    fun h => p1nn_pt02 (p1Mob_injective c h), fun h => h2 (p1Mob_injective c h)⟩

lemma p1ng1_mob_cc (c : p1Conf3) (Q : S2) (h0 : Q ≠ pt 0) (h2 : Q ≠ pt 2) (y : S2) :
    p1Mob (p1ng1Cc c Q h0 h2) y = p1Mob c (p1nnMu Q h0 h2 y) := by
  have h := p1Mob_unique (p1ng1Cc c Q h0 h2) (p1MAutComp (p1MobAut (p1nnConf Q h0 h2))
    (p1MobAut c)) fun i => by
      change p1Mob c (p1nnMu Q h0 h2 (pt i)) = _
      fin_cases i
      · change p1Mob c (p1nnMu Q h0 h2 (pt 0)) = p1Mob c (pt 0)
        rw [p1nnMu_e0]
      · change p1Mob c (p1nnMu Q h0 h2 (pt 1)) = p1Mob c Q
        rw [p1nnMu_e1]
      · change p1Mob c (p1nnMu Q h0 h2 (pt 2)) = p1Mob c (pt 2)
        rw [p1nnMu_e2]
  exact (congrFun h y).symm

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The relation over `a = 0`** with the moved point `Q`. -/
def P1ng1Rel0 (c c' : p1Conf3) (x x' : EU 0) (Q : S2) (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2) : Prop :=
  (∀ y, p1nnU0 c' x' (Sum.inl y) = p1nnU0 c x (Sum.inl (p1nnMu Q hQ0 hQ2 y))) ∧
    ∀ y, p1nnU0 c' x' (Sum.inr y) = p1nnU0 c x (Sum.inr y)

lemma p1ng1_rel0_self (c : p1Conf3) (x : EU 0) :
    P1ng1Rel0 hA hD c c x x (pt 1) p1nn_pt01.symm p1nn_pt12 :=
  ⟨fun y => by rw [p1nnMu_one], fun _ => rfl⟩

/-- The relation at `x = x' = 0`, for `c″ = (c₀, M_c(Q), c₂)`. -/
lemma p1ng1_rel0_cc (c : p1Conf3) (Q : S2) (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2) :
    P1ng1Rel0 hA hD c (p1ng1Cc c Q hQ0 hQ2) 0 0 Q hQ0 hQ2 := by
  have e : ∀ (c : p1Conf3) y, p1nnU0 (hA := hA) (hD := hD) c 0 y = p1Mob c (p1NFold y) :=
    fun c y => by
      change p1Mob c (p1NPre p1NLoc (ηe 0) y) = _
      rw [p1NEta_zero, p1NPre_zero]
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rw [e, e]
    exact p1ng1_mob_cc c Q hQ0 hQ2 y
  · rw [e, e]
    have h := p1ng1_mob_cc c Q hQ0 hQ2 (pt 2)
    rw [p1nnMu_e2] at h
    exact h

/-- **The quotient of two relations.** -/
theorem p1ng1_rel0_div {c c₁ c' : p1Conf3} {x x₁ x' : EU 0} {Q₁ Q : S2} {h10 : Q₁ ≠ pt 0}
    {h12 : Q₁ ≠ pt 2} {hQ0 : Q ≠ pt 0} {hQ2 : Q ≠ pt 2}
    (H₁ : P1ng1Rel0 hA hD c c₁ x x₁ Q₁ h10 h12) (H : P1ng1Rel0 hA hD c c' x x' Q hQ0 hQ2) :
    P1ng1Rel0 hA hD c₁ c' x₁ x' (p1ng1Dv h10 h12 Q) (p1ng1_dv_ne0 h10 h12 hQ0)
      (p1ng1_dv_ne2 h10 h12 hQ2) :=
  ⟨fun y => by rw [H.1, H₁.1, p1ng1_mu_dv_comp], fun y => by rw [H.2, H₁.2]⟩

variable (hGC : GlueCharts A) (hσD : P1NSigDisc A) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) (hs1 : ∀ j, A.s0 j = 1)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

variable {hA hD hGC hσD hβ}

lemma P1ng1Lift.mono {c c' : p1Conf3} {N₂ N₂' : Set (EU 0)} (hN : N₂ ⊆ N₂') {x₀ x₀' : EU 0}
    {h : ℂ × ℂ → ℂ} {z₀ : ℂ} {ρ : ℝ} {Z : E2 → ℂ} {v : EU 0 → E2}
    {V : Set (((ScBanach.const ℂ).prod EU) 0)}
    {F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0}
    (L : P1ng1Lift hA hD hGC hσD hβ c c' N₂ x₀ x₀' h z₀ ρ Z v V F) :
    P1ng1Lift hA hD hGC hσD hβ c c' N₂' x₀ x₀' h z₀ ρ Z v V F :=
  { L with snd_mem := fun q hq => hN (L.snd_mem q hq) }

/-- The moved point over `a = 0` in terms of the data of a lift. -/
theorem P1ng1Lift.rel0 {c c' : p1Conf3} {N₂ : Set (EU 0)} {x₀ x₀' : EU 0}
    {h : ℂ × ℂ → ℂ} {z₀ : ℂ} {ρ : ℝ} {Z : E2 → ℂ} {v : EU 0 → E2}
    {V : Set (((ScBanach.const ℂ).prod EU) 0)}
    {F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0}
    (L : P1ng1Lift hA hD hGC hσD hβ c c' N₂ x₀ x₀' h z₀ ρ Z v V F) {x : EU 0}
    (hx : ((0 : ℂ), x) ∈ V) :
    (F ((0 : ℂ), x)).1 = 0 ∧ ∃ (h0' : nodeU_chart.symm (Z (v x)) ≠ pt 0)
      (h2' : nodeU_chart.symm (Z (v x)) ≠ pt 2),
      P1ng1Rel0 hA hD c c' x (F ((0 : ℂ), x)).2 (nodeU_chart.symm (Z (v x))) h0' h2' := by
  have hpx : p1nexPar Z v (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0) = ((0 : ℂ), v x) :=
    p1nexPar_zero Z v x
  have hκ := L.memD _ hx
  rw [hpx] at hκ
  obtain ⟨hO, -, -, hzc, hl, -⟩ := id hκ
  have h00 : h ((0 : ℂ), Z (v x)) = 0 := by
    have h1 : (sdnl_cZ 0, Z (v x)) ∈ Metric.ball ((0 : ℂ), z₀) ρ := hO
    rw [sdnl_cZ_zero] at h1
    exact ((L.inv _ h1).2 rfl).1
  have hzc' : Z (v x) ≠ 0 := by
    have h1 : Z (v x) ≠ h (sdnl_cZ 0, Z (v x)) := hzc
    rwa [sdnl_cZ_zero, h00] at h1
  have hl' : p1ncLfLam 0 (Z (v x)) ≠ 0 := by
    have h1 : p1ncLfLam (h (sdnl_cZ 0, Z (v x))) (Z (v x)) ≠ 0 := hl
    rwa [sdnl_cZ_zero, h00] at h1
  have h0' : nodeU_chart.symm (Z (v x)) ≠ pt 0 := fun e => by
    have h1 := congrArg nodeU_chart (e.trans nodeSa_chi_symm_one.symm)
    rw [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h1
    apply hl'
    rw [p1ng1_lam0 hzc', h1]
    simp
  have h2' : nodeU_chart.symm (Z (v x)) ≠ pt 2 := fun e => by
    have h1 := congrArg nodeU_chart (e.trans nodeSa_chi_symm_zero.symm)
    rw [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h1
    exact hzc' h1
  refine ⟨(L.zero_iff _ hx).1 rfl, h0', h2', fun y => ?_, fun y => ?_⟩
  · have h1 := L.rel_zero_main _ hx rfl y
    rw [hpx, p1ng1_cf_zero L.inv hκ h0' h2' rfl y] at h1
    change p1Mob c' (p1NPre p1NLoc (ηe (F ((0 : ℂ), x)).2) (Sum.inl y)) = _
    rw [h1, p1ng1Tg, p1Mob_p1MobInv]
    rfl
  · have h1 := L.rel_zero_ghost _ hx rfl y
    change p1Mob c' (p1NPre p1NLoc (ηe (F ((0 : ℂ), x)).2) (Sum.inr y)) = _
    rw [h1, p1ng1Tg, p1Mob_p1MobInv]
    rfl

variable (hA hD hGC hσD hβ)

include hW hδ hs1 hδ0 in
/-- **The lift for an admissible factor**: `r₁` is independent of the centres and `r₂ ≤ r₁`
depends on `c'` only. -/
theorem p1ng1_lift_good : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ c' : p1Conf3, ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ r₁ ∧
    ∀ (c : p1Conf3) (x₀ x₀' : EU 0) (Q : S2) (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2),
      p1ng1Gd (p1ng1Fac Q) → ‖x₀‖ < r₁ → ‖x₀'‖ < r₂ → P1ng1Rel0 hA hD c c' x₀ x₀' Q hQ0 hQ2 →
      ∀ N₂ : Set (EU 0), IsOpen N₂ → x₀' ∈ N₂ →
      ∃ (h : ℂ × ℂ → ℂ) (ρ : ℝ) (Z : E2 → ℂ) (v : EU 0 → E2)
        (V : Set (((ScBanach.const ℂ).prod EU) 0))
        (F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0),
        P1ng1Lift hA hD hGC hσD hβ c c' N₂ x₀ x₀' h (nodeU_chart Q) ρ Z v V F := by
  obtain ⟨r₁, hr₁, hneck⟩ := p1ng1_exists_neck hA δ h0 hmono hD fun j => (hs1 j).ge
  refine ⟨r₁, hr₁, fun c' => ?_⟩
  obtain ⟨r, hr, z, κ, hκ, hnd⟩ := p1ng1_nondeg_pt1 hA δ h0 hmono hD
    (p1nl_pt1_not_mem_N hGC hs1) c'
  refine ⟨min r r₁, lt_min hr hr₁, min_le_right _ _, fun c x₀ x₀' Q hQ0 hQ2 hQg hx₀ hx₀' hrel
    N₂ hN₂ hxN₂ => ?_⟩
  obtain ⟨hgood, hQn⟩ := p1ng1_good_of_gd hQg
  have ht : p1nnU0 c x₀ (Sum.inl Q) = p1Pt c' 1 := by
    have e := hrel.1 (pt 1)
    rw [p1nnMu_e1] at e
    exact e.symm.trans (p1NMap0_eta p1NLoc hA δ h0 hmono hD c' x₀').1
  have hmov := p1ng1_moved hA δ h0 hmono hD hGC hs1 hQ0 hQ2 hQn hrel.1 ht hκ
    (hnd x₀' (hx₀'.trans_le (min_le_left _ _)))
  obtain ⟨h, ρ, Z, v, V, F, L⟩ := p1ng1_lift_full hA hD hGC hσD hδ0 hδ hW hs1 hβ hQ0 hQ2 hgood
    hmov (N₁ := {x | ‖x‖ < r₁}) (N₂ := {x | ‖x‖ < r₁} ∩ N₂)
    (isOpen_lt continuous_norm continuous_const)
    ((isOpen_lt continuous_norm continuous_const).inter hN₂) (fun x hx => hneck x hx)
    (fun x hx => hneck x hx.1) hx₀ ⟨hx₀'.trans_le (min_le_right _ _), hxN₂⟩ hrel.1 hrel.2
  exact ⟨h, ρ, Z, v, V, F, L.mono inter_subset_right⟩

include hW hδ hs1 hδ0 in
/-- **The lift in two steps, at every position of the moved point.** -/
theorem p1ng1_lift_two : ∃ R : p1Conf3 → ℝ, (∀ c, 0 < R c) ∧
    ∀ (c c' : p1Conf3) (x₀ x₀' : EU 0) (Q : S2) (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2),
      ‖x₀‖ < R c → ‖x₀'‖ < R c' → P1ng1Rel0 hA hD c c' x₀ x₀' Q hQ0 hQ2 →
      ∀ N₂ : Set (EU 0), IsOpen N₂ → x₀' ∈ N₂ →
      ∃ (c₁ : p1Conf3) (x₁ : EU 0) (Q₁ Q₂ : S2)
        (h₁ : ℂ × ℂ → ℂ) (ρ₁ : ℝ) (Z₁ : E2 → ℂ) (v₁ : EU 0 → E2)
        (V₁ : Set (((ScBanach.const ℂ).prod EU) 0))
        (F₁ : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0)
        (h₂ : ℂ × ℂ → ℂ) (ρ₂ : ℝ) (Z₂ : E2 → ℂ) (v₂ : EU 0 → E2)
        (V₂ : Set (((ScBanach.const ℂ).prod EU) 0))
        (F₂ : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0),
        P1ng1Lift hA hD hGC hσD hβ c c₁ univ x₀ x₁ h₁ (nodeU_chart Q₁) ρ₁ Z₁ v₁ V₁ F₁ ∧
        P1ng1Lift hA hD hGC hσD hβ c₁ c' N₂ x₁ x₀' h₂ (nodeU_chart Q₂) ρ₂ Z₂ v₂ V₂ F₂ := by
  obtain ⟨r₁, hr₁, H⟩ := p1ng1_lift_good hA hD hGC hσD hδ0 hδ hW hs1 hβ
  choose r₂ hr₂ hr₂₁ H using H
  -- the first step at `x₀ = 0`
  have key : ∀ c : p1Conf3, ∃ r₃ : ℝ, 0 < r₃ ∧ ∀ x₀ : EU 0, ‖x₀‖ < r₃ →
      ∃ (x₁ : EU 0) (Q₁ : S2) (h10 : Q₁ ≠ pt 0) (h12 : Q₁ ≠ pt 2), Q₁ ≠ -pt 2 ∧
        ‖p1ng1Fac Q₁ - Complex.I‖ < 1 / 10 ∧
        ‖x₁‖ < r₂ (p1ng1Cc c p1ng1Qi p1ng1Qi_ne0 p1ng1Qi_ne2) ∧
        P1ng1Rel0 hA hD c (p1ng1Cc c p1ng1Qi p1ng1Qi_ne0 p1ng1Qi_ne2) x₀ x₁ Q₁ h10 h12 := by
    intro c
    set c₁ := p1ng1Cc c p1ng1Qi p1ng1Qi_ne0 p1ng1Qi_ne2 with hc₁
    have hgi : p1ng1Gd (p1ng1Fac p1ng1Qi) := by
      rw [p1ng1Fac_Qi]; exact p1ng1_gd_near_I (by rw [sub_self, norm_zero]; norm_num)
    obtain ⟨h, ρ, Z, v, V, F, L⟩ := H c₁ c 0 0 p1ng1Qi p1ng1Qi_ne0 p1ng1Qi_ne2 hgi
      (by rw [norm_zero]; exact hr₁) (by rw [norm_zero]; exact hr₂ c₁)
      (p1ng1_rel0_cc hA hD c _ _ _) {x | ‖x‖ < r₂ c₁} (isOpen_lt continuous_norm continuous_const)
      (by change ‖(0 : EU 0)‖ < _; rw [norm_zero]; exact hr₂ c₁)
    have hin : Continuous fun x : EU 0 => (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0) :=
      Continuous.prodMk_right (0 : ℂ)
    have hV0 : ∀ᶠ x : EU 0 in 𝓝 0, (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0) ∈ V :=
      hin.continuousAt.preimage_mem_nhds (L.isOpen.mem_nhds L.mem)
    have hcp : ContinuousAt (fun x : EU 0 =>
        p1nexPar Z v (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0)) 0 :=
      ContinuousAt.comp (g := p1nexPar Z v)
        (f := fun x : EU 0 => (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0))
        ((L.par_smooth 0).continuousOn_base.continuousAt (L.isOpen.mem_nhds L.mem))
        hin.continuousAt
    have hcv : ContinuousAt v 0 := by
      have h1 := hcp.snd
      refine h1.congr (Eventually.of_forall fun x => ?_)
      change (p1nexPar Z v (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0)).2 = v x
      rw [p1nexPar_zero]
    have hcz : ContinuousAt (fun x => Z (v x)) 0 :=
      ContinuousAt.comp (g := Z) L.Z_smooth.continuous.continuousAt hcv
    have hz0 : Z (v 0) ≠ 0 := by
      rw [L.Z_base, p1ng1Qi, nodeSa_chi_chi_symm]
      exact div_ne_zero one_ne_zero p1ng1_two_sub_I
    have hcl : ContinuousAt (fun x => p1ncLfLam 0 (Z (v x))) 0 := by
      unfold p1ncLfLam
      refine continuousAt_const.sub (ContinuousAt.div ?_ ?_ ?_)
      · exact continuousAt_const.mul (hcz.sub continuousAt_const)
      · exact continuousAt_const.mul (hcz.sub continuousAt_const)
      · rw [sub_zero]; exact mul_ne_zero nodeSa_one_sub_I_ne hz0
    have hl0 : p1ncLfLam 0 (Z (v 0)) = Complex.I := by
      rw [L.Z_base, ← p1ng1Fac_symm, ← p1ng1Fac_Qi]
      congr 1
      rw [p1ng1Qi, nodeSa_chi_chi_symm]
    have hL0 : ∀ᶠ x : EU 0 in 𝓝 0, ‖p1ncLfLam 0 (Z (v x)) - Complex.I‖ < 1 / 10 := by
      have h1 := hcl.preimage_mem_nhds (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 10 by norm_num))
      filter_upwards [h1] with x hx
      rw [mem_preimage, hl0, mem_ball, dist_eq_norm] at hx
      exact hx
    obtain ⟨r₃, hr₃, hb⟩ := Metric.eventually_nhds_iff.1 (hV0.and hL0)
    refine ⟨r₃, hr₃, fun x₀ hx₀ => ?_⟩
    obtain ⟨hxV, hxL⟩ := hb (show dist x₀ 0 < r₃ by rwa [dist_zero_right])
    obtain ⟨-, h0', h2', hR⟩ := L.rel0 hxV
    exact ⟨_, _, h0', h2', nodeSa_chi_symm_ne _, by rw [p1ng1Fac_symm]; exact hxL,
      L.snd_mem _ hxV, hR⟩
  choose r₃ hr₃ K using key
  refine ⟨fun c => min (r₂ c) (r₃ c), fun c => lt_min (hr₂ c) (hr₃ c),
    fun c c' x₀ x₀' Q hQ0 hQ2 hx₀ hx₀' hrel N₂ hN₂ hxN₂ => ?_⟩
  have hx₀2 := hx₀.trans_le (min_le_left _ _)
  have hx₀1 := hx₀2.trans_le (hr₂₁ c)
  have hx₀'2 := hx₀'.trans_le (min_le_left _ _)
  by_cases hg : p1ng1Gd (p1ng1Fac Q)
  · have hg1 : p1ng1Gd (p1ng1Fac (pt 1)) := by
      have e : p1ng1Fac (pt 1) = 1 := by
        rw [← nodeSa_chi_symm_I, p1ng1Fac_symm, p1ng1_lam0 Complex.I_ne_zero]
        have := nodeSa_one_sub_I_ne
        field_simp
      rw [e]; exact p1ng1_gd_one
    obtain ⟨h₁, ρ₁, Z₁, v₁, V₁, F₁, L₁⟩ := H c c x₀ x₀ (pt 1) p1nn_pt01.symm p1nn_pt12 hg1 hx₀1
      hx₀2 (p1ng1_rel0_self hA hD c x₀) univ isOpen_univ (mem_univ _)
    obtain ⟨h₂, ρ₂, Z₂, v₂, V₂, F₂, L₂⟩ := H c' c x₀ x₀' Q hQ0 hQ2 hg hx₀1 hx₀'2 hrel N₂ hN₂ hxN₂
    exact ⟨c, x₀, pt 1, Q, h₁, ρ₁, Z₁, v₁, V₁, F₁, h₂, ρ₂, Z₂, v₂, V₂, F₂, L₁, L₂⟩
  · obtain ⟨x₁, Q₁, h10, h12, h1n, hF, hx₁, hR₁⟩ := K c x₀ (hx₀.trans_le (min_le_right _ _))
    set c₁ := p1ng1Cc c p1ng1Qi p1ng1Qi_ne0 p1ng1Qi_ne2 with hc₁
    have hfac := p1ng1Fac_mu h10 h12 h1n (p1ng1_dv_ne2 h10 h12 hQ2)
    rw [p1ng1_mu_dv] at hfac
    have hg2 := p1ng1_gd_div (p1ng1Fac_ne hQ0 hQ2) hg hF hfac
    obtain ⟨h₁, ρ₁, Z₁, v₁, V₁, F₁, L₁⟩ := H c₁ c x₀ x₁ Q₁ h10 h12 (p1ng1_gd_near_I hF) hx₀1 hx₁
      hR₁ univ isOpen_univ (mem_univ _)
    obtain ⟨h₂, ρ₂, Z₂, v₂, V₂, F₂, L₂⟩ := H c' c₁ x₁ x₀' _ _ _ hg2 (hx₁.trans_le (hr₂₁ c₁))
      hx₀'2 (p1ng1_rel0_div hA hD hR₁ hrel) N₂ hN₂ hxN₂
    exact ⟨c₁, x₁, Q₁, _, h₁, ρ₁, Z₁, v₁, V₁, F₁, h₂, ρ₂, Z₂, v₂, V₂, F₂, L₁, L₂⟩

end Two

end GWMemoir
