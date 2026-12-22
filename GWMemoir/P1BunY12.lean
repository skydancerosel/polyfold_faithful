import GWMemoir.P1BunY11

/-!
# The fibre part near the nodal points for two ghost-bubble charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58),
Proposition 3.39 (p. 94) and §4 (the bundle `W`, pp. 101–121).

Near a point over `a = 0` of the overlap of two ghost-bubble charts the transition is the composite
of two lifts `GWMemoir.P1ng1Lift` through an intermediate centre.  The fibre statement for the pair
follows from the fibre statement for one lift:

* `P1byLiftFib NF rb`: for every lift between points of norm `< rb` there is near `(0, x₀)` a family
  of fibre maps, sc-smooth with its `[1]`-part, which maps the fibre at `q` to the fibre at `F q`
  and has the relation `GWMemoir.P1byRel` there;
* `P1byRad R rb`: the radius function of `GWMemoir.P1ng1Rad` with an intermediate point of norm
  `< rb`; **`p1by_exists_rad`**, `p1by_exists_rhoN`: it exists;
* **`p1by_half_NN_zero`**: the one-sided local pull-back `GWMemoir.P1byHalf` at every point over
  `a = 0` of the overlap of `N_{s,j}` and `N_{s,j'}`;
* **`p1by_exists_fam_NN`**: families `P1FinFam` to which this applies.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Two lifts with a bounded intermediate point -/

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGC : GlueCharts A) (hσD : P1NSigDisc A) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) (hs1 : ∀ j, A.s0 j = 1)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The radius function with a bounded intermediate point**: as `GWMemoir.P1ng1Rad`, with
`R ≤ rb` and `‖x₁‖ < rb`. -/
def P1byRad (R : p1Conf3 → ℝ) (rb : ℝ) : Prop :=
  (∀ c, 0 < R c ∧ R c ≤ rb) ∧
    ∀ (c c' : p1Conf3) (x₀ x₀' : EU 0) (Q : S2) (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2),
      ‖x₀‖ < R c → ‖x₀'‖ < R c' → P1ng1Rel0 hA hD c c' x₀ x₀' Q hQ0 hQ2 →
      ∀ N₂ : Set (EU 0), IsOpen N₂ → x₀' ∈ N₂ →
      ∃ (c₁ : p1Conf3) (x₁ : EU 0) (_ : ‖x₁‖ < rb) (Q₁ Q₂ : S2)
        (h₁ : ℂ × ℂ → ℂ) (ρ₁ : ℝ) (Z₁ : E2 → ℂ) (v₁ : EU 0 → E2)
        (V₁ : Set (((ScBanach.const ℂ).prod EU) 0))
        (F₁ : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0)
        (h₂ : ℂ × ℂ → ℂ) (ρ₂ : ℝ) (Z₂ : E2 → ℂ) (v₂ : EU 0 → E2)
        (V₂ : Set (((ScBanach.const ℂ).prod EU) 0))
        (F₂ : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0),
        P1ng1Lift hA hD hGC hσD hβ c c₁ univ x₀ x₁ h₁ (nodeU_chart Q₁) ρ₁ Z₁ v₁ V₁ F₁ ∧
        P1ng1Lift hA hD hGC hσD hβ c₁ c' N₂ x₁ x₀' h₂ (nodeU_chart Q₂) ρ₂ Z₂ v₂ V₂ F₂

include hW hδ hs1 hδ0 in
/-- **The radius function exists for every bound `rb > 0`.** -/
theorem p1by_exists_rad {rb : ℝ} (hrb : 0 < rb) :
    ∃ R : p1Conf3 → ℝ, P1byRad hA hD hGC hσD hβ R rb := by
  obtain ⟨r₁, hr₁, H⟩ := p1ng1_lift_good hA hD hGC hσD hδ0 hδ hW hs1 hβ
  choose r₂' hr₂' hr₂₁' H' using H
  -- the bound of the intermediate point
  set r₂ : p1Conf3 → ℝ := fun c => min (r₂' c) rb with hr₂def
  have hr₂ : ∀ c, 0 < r₂ c := fun c => lt_min (hr₂' c) hrb
  have hr₂₁ : ∀ c, r₂ c ≤ r₁ := fun c => (min_le_left _ _).trans (hr₂₁' c)
  have hr₂b : ∀ c, r₂ c ≤ rb := fun c => min_le_right _ _
  have H := fun (c' c : p1Conf3) (x₀ x₀' : EU 0) (Q : S2) (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2)
    (hg : p1ng1Gd (p1ng1Fac Q)) (h1 : ‖x₀‖ < r₁) (h2 : ‖x₀'‖ < r₂ c') =>
      H' c' c x₀ x₀' Q hQ0 hQ2 hg h1 (h2.trans_le (min_le_left _ _))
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
  refine ⟨fun c => min (r₂ c) (r₃ c), fun c => ⟨lt_min (hr₂ c) (hr₃ c), (min_le_left _ _).trans (hr₂b c)⟩,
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
    exact ⟨c, x₀, hx₀2.trans_le (hr₂b c), pt 1, Q, h₁, ρ₁, Z₁, v₁, V₁, F₁, h₂, ρ₂, Z₂, v₂, V₂, F₂, L₁, L₂⟩
  · obtain ⟨x₁, Q₁, h10, h12, h1n, hF, hx₁, hR₁⟩ := K c x₀ (hx₀.trans_le (min_le_right _ _))
    set c₁ := p1ng1Cc c p1ng1Qi p1ng1Qi_ne0 p1ng1Qi_ne2 with hc₁
    have hfac := p1ng1Fac_mu h10 h12 h1n (p1ng1_dv_ne2 h10 h12 hQ2)
    rw [p1ng1_mu_dv] at hfac
    have hg2 := p1ng1_gd_div (p1ng1Fac_ne hQ0 hQ2) hg hF hfac
    obtain ⟨h₁, ρ₁, Z₁, v₁, V₁, F₁, L₁⟩ := H c₁ c x₀ x₁ Q₁ h10 h12 (p1ng1_gd_near_I hF) hx₀1 hx₁
      hR₁ univ isOpen_univ (mem_univ _)
    obtain ⟨h₂, ρ₂, Z₂, v₂, V₂, F₂, L₂⟩ := H c' c₁ x₁ x₀' _ _ _ hg2 (hx₁.trans_le (hr₂₁ c₁))
      hx₀'2 (p1ng1_rel0_div hA hD hR₁ hrel) N₂ hN₂ hxN₂
    exact ⟨c₁, x₁, hx₁.trans_le (hr₂b c₁), Q₁, _, h₁, ρ₁, Z₁, v₁, V₁, F₁, h₂, ρ₂, Z₂, v₂, V₂, F₂, L₁, L₂⟩

end Two

/-! ## 2. The radius function on the charts of a family -/

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The radius function for the ghost-bubble charts of `D`. -/
abbrev P1byRadD (R : p1Conf3 → ℝ) (rb : ℝ) : Prop :=
  P1byRad D.hA D.hDN D.hG D.hσ isCutoff_stdCutoff R rb

/-- **One radius function for all families on the chosen tree charts.** -/
theorem p1by_exists_rhoN {rb : ℝ} (hrb : 0 < rb) : ∃ R : p1Conf3 → ℝ, (∀ c, 0 < R c) ∧
    ∀ {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (NF : P1GBNFit D), D.CT = p1mob8CT →
      NF.C = p1mob8CN → P1byRadD D R rb := by
  have hδ : p1mob8CT.δ = nodeWeights := p1nb_D123.choose_spec.2.2.2.2.1
  have hs1 : ∀ j, (ntA2 p1mob8CN).s0 j = 1 := p1gb10_chart.choose_spec.2.1
  have hW : ∃ κw Dw, P1ndtWt p1mob8CT.δ κw Dw := ⟨_, _, by rw [hδ]; exact p1ndtWt_nodeWeights⟩
  obtain ⟨κw, Dw, hW⟩ := hW
  have hδ2 : ∀ m, p1mob8CT.δ m < 2 * Real.pi := by rw [hδ]; exact nodeWeights_spec.2.2
  by_cases H : GlueCharts (ntA2 p1mob8CN) ∧ P1NSigDisc (ntA2 p1mob8CN)
  · obtain ⟨R, hR⟩ := p1by_exists_rad p1mob9_hA p1mob9_hDN H.1 H.2 p1mob8CT.hδ0 hδ2 hW hs1
      isCutoff_stdCutoff hrb
    refine ⟨R, fun c => (hR.1 c).1, fun D NF hCT hNC => ?_⟩
    have key : ∀ {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
        {CT : NTChart sphTree2 ntCentre2} (hA : IsStdNeck A) (hD : P1NDense hA CT.δ CT.h0 CT.hmono)
        (hG : GlueCharts A) (hσ : P1NSigDisc A), A = ntA2 p1mob8CN → CT = p1mob8CT →
        P1byRad hA hD hG hσ isCutoff_stdCutoff R rb := by
      rintro _ _ hA hD hG hσ rfl rfl
      exact hR
    exact key D.hA D.hDN D.hG D.hσ (p1mob9_A_eq NF hNC) hCT
  · refine ⟨fun _ => 1, fun _ => one_pos, fun D NF hCT hNC => absurd ?_ H⟩
    have e := p1mob9_A_eq NF hNC
    exact ⟨e ▸ D.hG, e ▸ D.hσ⟩

end Fam

/-! ## 3. The fibre statement for one lift and for the pair -/

section Fib

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D)

set_option hygiene false in
local notation "EUD" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
set_option hygiene false in
local notation "QD" => (((ScBanach.const ℂ).prod EUD) 0)
set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)

/-- `w` is a vector of the fibre over the gluing parameter `a`. -/
def P1byFix (a : ℂ) (w : (ntFib NF.C) 0) : Prop := (ΦN).P a 0 w = w

/-- **The relation of the fibre maps on the fibres**: a vector of the fibre at `q` goes to a vector
of the fibre at `q'` with the relation `P1byRel`. -/
def P1byRelF (c c' : p1Conf3) (q : QD) (w : (ntFib NF.C) 0) (q' : QD) (w' : (ntFib NF.C) 0) :
    Prop :=
  P1byFix NF q.1 w → P1byFix NF q'.1 w' ∧ P1byRel NF c c' q w q' w'

variable {NF} in
/-- The relation on the fibres is transitive. -/
lemma P1byRelF.trans {c c₁ c' : p1Conf3} {q q' q'' : QD} {w w' w'' : (ntFib NF.C) 0}
    (k : P1byRelF NF c c₁ q w q' w') (k' : P1byRelF NF c₁ c' q' w' q'' w'') :
    P1byRelF NF c c' q w q'' w'' := fun h =>
  ⟨(k' (k h).1).1, (k h).2.trans (k' (k h).1).2⟩

/-- A step of fibre maps between two ghost-bubble charts. -/
abbrev P1byStepN (c c' : p1Conf3) (G : Set QD) (F : QD → QD)
    (A : QD → (ntFib NF.C) 0 →L[ℝ] (ntFib NF.C) 0) : Prop :=
  P1byStep (V₁ := ℂ) (V₂ := ℂ) (W₁ := EUD) (W₂ := EUD) (X₁ := ntFib NF.C) (X₂ := ntFib NF.C)
    (P1byRelF NF c c') G F A

variable {NF} in
/-- The steps between ghost-bubble charts compose. -/
lemma P1byStepN.comp {c c₁ c' : p1Conf3} {G₁ G₂ : Set QD} {F₁ F₂ : QD → QD}
    {A₁ A₂ : QD → (ntFib NF.C) 0 →L[ℝ] (ntFib NF.C) 0} (H₁ : P1byStepN NF c c₁ G₁ F₁ A₁)
    (H₂ : P1byStepN NF c₁ c' G₂ F₂ A₂) :
    P1byStepN NF c c' (G₁ ∩ F₁ ⁻¹' G₂) (fun q => F₂ (F₁ q))
      (fun q => (A₂ (F₁ q)).comp (A₁ q)) :=
  P1byStep.comp (V₁ := ℂ) (V₂ := ℂ) (V₃ := ℂ) (W₁ := EUD) (W₂ := EUD) (W₃ := EUD)
    (X₁ := ntFib NF.C) (X₂ := ntFib NF.C) (X₃ := ntFib NF.C)
    (R₁ := P1byRelF NF c c₁) (R₂ := P1byRelF NF c₁ c') (R₃ := P1byRelF NF c c')
    (fun _ _ _ _ _ _ k k' => k.trans k') H₁ H₂

/-- **The fibre statement for the lifts**: along every lift between points of norm `< rb` there is
near `(0, x₀)` a step (`GWMemoir.P1byStep`) of fibre maps with the relation `P1byRelF`. -/
def P1byLiftFib (rb : ℝ) : Prop :=
  ∀ (c c' : p1Conf3) (N₂ : Set (EUD 0)) (x₀ x₀' : EUD 0) (h : ℂ × ℂ → ℂ) (z₀ : ℂ) (ρ : ℝ)
    (Z : E2 → ℂ) (v : EUD 0 → E2) (V : Set QD) (F : QD → QD),
    P1ng1Lift D.hA D.hDN D.hG D.hσ isCutoff_stdCutoff c c' N₂ x₀ x₀' h z₀ ρ Z v V F →
    ‖x₀‖ < rb → ‖x₀'‖ < rb →
    ∃ (G : Set QD) (A : QD → (ntFib NF.C) 0 →L[ℝ] (ntFib NF.C) 0),
      ((0 : ℂ), x₀) ∈ G ∧ G ⊆ V ∧
      P1byStepN NF c c' G F A

variable (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

set_option hygiene false in
local notation "ΨB" => p1gbΨ D In h322

/-- **`t` is the pull-back of forms** for the realisation `GWMemoir.p1bz12N` of the nodal charts. -/
def P1byGeN (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (s : Fin 3) (j j' : Fin nN)
    (y : (ΨB (.N s j)).O) (y' : (ΨB (.N s j')).O)
    (t : p1fLU (ΦN) y.down.1.1 → p1fLU (ΦN) y'.down.1.1) : Prop :=
  ∀ (f : StableMap.Iso (p1bz7Ob D (.N s j) y) (p1bz7Ob D (.N s j') y'))
    (v : (p1gb10B NF In h322 s j).rep.L y) (ξ : Form E2 (p1bz7Ob D (.N s j) y).dom),
    (p1bz12N NF In h322 s j (hrN s j) y).Rep v ξ →
      (p1bz12N NF In h322 s j' (hrN s j') y').Rep (t v) (f.symm.φ.pullbackForm ξ)

variable {In h322 NF} in
/-- A map with the relation `P1byRel` on the fibres is the pull-back of forms. -/
lemma p1by_geN_of_rel (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (s : Fin 3) (j j' : Fin nN)
    (y : (ΨB (.N s j)).O) (y' : (ΨB (.N s j')).O)
    (t : p1fLU (ΦN) y.down.1.1 → p1fLU (ΦN) y'.down.1.1)
    (h : ∀ v, P1byRel NF (D.cN s j) (D.cN s j') y.down.1 v.1.down y'.down.1 (t v).1.down) :
    P1byGeN NF In h322 hrN s j j' y y' t :=
  fun f v ξ hv => p1by_geo_of_rel NF s hrN (v := v) (v' := t v) (h v) f ξ hv

variable {In h322 NF} in
/-- **The one-sided local pull-back near a point over `a = 0`** of the overlap of `N_{s,j}` and
`N_{s,j'}`, from the fibre statement for the lifts. -/
theorem p1by_half_NN_zero {rb : ℝ} (HF : P1byLiftFib NF rb) {R : p1Conf3 → ℝ}
    (hR : P1byRadD D R rb) (hr : ∀ s j, D.rN s j ≤ R (D.cN s j))
    (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (s : Fin 3) (j j' : Fin nN) (x : (ΨB (.N s j)).O)
    (hx : x ∈ p1bz8V D (.N s j) (.N s j')) (ha : x.down.1.1 = 0) :
    P1byHalf (ΦN) (ΦN) (p1bz8Tau D (.N s j) (.N s j')) (p1bz8V D (.N s j) (.N s j'))
      (P1byGeN NF In h322 hrN s j j') x := by
  obtain ⟨x', hiso⟩ := hx
  obtain ⟨f⟩ := id hiso
  have ha' : x'.down.1.1 = 0 :=
    (p1nn_iso_zero_iff_zero s (D.hRN s j) (D.hRN s j') x.down x'.down f).1 ha
  obtain ⟨Q, hQ0, hQ2, hrel⟩ :=
    (p1nn_iso_zero_iff s (D.hRN s j) (D.hRN s j') x.down x'.down ha ha').1 hiso
  have hm := (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
    isCutoff_stdCutoff).1 x.down.2
  have hm' := (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
    isCutoff_stdCutoff).1 x'.down.2
  obtain ⟨c₁, x₁, hx₁, Q₁, Q₂, h₁, ρ₁, Z₁, v₁, V₁, F₁, h₂, ρ₂, Z₂, v₂, V₂, F₂, L₁, L₂⟩ :=
    hR.2 _ _ _ _ Q hQ0 hQ2 (hm.2.2.trans_le (hr s j)) (hm'.2.2.trans_le (hr s j'))
      ⟨fun y => hrel (Sum.inl y), fun y => hrel (Sum.inr y)⟩ {x | ‖x‖ < D.rN s j'}
      (isOpen_lt continuous_norm continuous_const) hm'.2.2
  obtain ⟨G₁, A₁, m₁, s₁, H₁⟩ := HF _ _ _ _ _ _ _ _ _ _ _ _ L₁
    (hm.2.2.trans_le ((hr s j).trans (hR.1 _).2)) hx₁
  obtain ⟨G₂, A₂, m₂, s₂, H₂⟩ := HF _ _ _ _ _ _ _ _ _ _ _ _ L₂ hx₁
    (hm'.2.2.trans_le ((hr s j').trans (hR.1 _).2))
  have H := P1byStepN.comp H₁ H₂
  have hx0 : x.down.1 = ((0 : ℂ), x.down.1.2) := Prod.ext ha rfl
  have hxG : x.down.1 ∈ G₁ ∩ F₁ ⁻¹' G₂ := by
    rw [hx0]
    refine ⟨m₁, ?_⟩
    change F₁ ((0 : ℂ), x.down.1.2) ∈ G₂
    rw [L₁.base]; exact m₂
  refine p1by_half_of_fib H.isOpen hxG H.fib fun y _ hyG y' hyy => ?_
  have hτ := (p1ng1_tau_eq D L₁ L₂ ⟨s₁ hyG.1, s₂ hyG.2⟩).2
  have hy' : y'.down.1 = F₂ (F₁ y.down.1) := by rw [← hyy]; exact hτ
  refine ⟨fun ζ hζ => ?_, fun t ht => p1by_geN_of_rel hrN s j j' y y' t fun v => ?_⟩
  · have h := (H.rel _ hyG ζ hζ).1
    rw [← hy'] at h
    exact h
  · have h := (H.rel _ hyG v.1.down ((p1f_mem_LU (ΦN)).1 v.2)).2
    rw [← hy'] at h
    exact (congrArg (P1byRel NF (D.cN s j) (D.cN s j') y.down.1 v.1.down y'.down.1) (ht v)).mpr h

end Fib

section NN

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

set_option hygiene false in
local notation "ΨB" => p1gbΨ D In h322
set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)

/-- For the realisation `GWMemoir.p1byReal` of all fibres, `P1byGeN` is `P1Bz7Real.Geo`. -/
lemma p1by_geo_iff (s : Fin 3) (j j' : Fin nN) (y : (ΨB (.N s j)).O) (y' : (ΨB (.N s j')).O)
    (t : p1fLU (ΦN) y.down.1.1 → p1fLU (ΦN) y'.down.1.1) :
    P1Bz7Real.Geo (p1byReal CF In h322 hrN hrT hrC) (i := .N s j) (j := .N s j') y y' t ↔
      P1byGeN NF In h322 hrN s j j' y y' t := Iff.rfl

/-- **The part of `P1byHalves.NN` over `a ≠ 0`**: the one-sided local pull-back at the points of
the overlap over `a ≠ 0` whose stable map is isomorphic to no object of the smooth chart. -/
def P1byNNne : Prop :=
  ∀ s j j', j ≠ j' → ∀ x : (ΨB (.N s j)).O, p1btZ D In h322 (.N s j) x → x.down.1.1 ≠ 0 →
    x ∈ p1bz8V D (.N s j) (.N s j') →
    P1byHalf (ΦN) (ΦN) (p1bz8Tau D (.N s j) (.N s j')) (p1bz8V D (.N s j) (.N s j'))
      (P1byGeN NF In h322 hrN s j j') x

/-- **The field `NN` of `P1byHalves`** from the fibre statement for the lifts and the part over
`a ≠ 0`. -/
theorem p1by_halves_NN {rb : ℝ} (HF : P1byLiftFib NF rb) {R : p1Conf3 → ℝ}
    (hR : P1byRadD D R rb) (hr : ∀ s j, D.rN s j ≤ R (D.cN s j))
    (Hne : P1byNNne (NF := NF) In h322 hrN) :
    ∀ s j j', j ≠ j' → ∀ x : (ΨB (.N s j)).O, p1btZ D In h322 (.N s j) x →
      x ∈ p1bz8V D (.N s j) (.N s j') →
      P1byHalf (ΦN) (ΦN) (p1bz8Tau D (.N s j) (.N s j')) (p1bz8V D (.N s j) (.N s j'))
        (fun y y' t => P1Bz7Real.Geo (p1byReal CF In h322 hrN hrT hrC) (i := .N s j)
          (j := .N s j') y y' t) x := by
  intro s j j' hjj x hz hx
  by_cases ha : x.down.1.1 = 0
  · exact p1by_half_NN_zero HF hR hr hrN s j j' x hx ha
  · exact Hne s j j' hjj x hz ha hx

end NN

/-! ## 4. The families -/

/-- **Families with the radii of `p1by_half_NN_zero`**, and radii below given positive bounds. -/
theorem p1by_exists_fam_NN {rb : ℝ} (hrb : 0 < rb) (ρN : Fin 3 → p1Conf3 → ℝ)
    (hρN : ∀ s c, 0 < ρN s c) (ρT : p1Conf3 → ℝ) (hρT : ∀ c, 0 < ρT c)
    (ρC : Fin 3 → p1Conf3 → ℝ) (hρC : ∀ s c, 0 < ρC s c) :
    ∃ F : P1FinFam, F.D.CT = p1mob8CT ∧ F.D.CC₀ = p1mob8CC ∧ F.NF.C = p1mob8CN ∧
      (∀ s j, F.D.rN s j ≤ ρN s (F.D.cN s j)) ∧ (∀ j, F.D.rT j ≤ ρT (F.D.cT j)) ∧
      (∀ s j, F.D.rC s j ≤ ρC s (F.D.κC s j)) ∧
      ∃ R : p1Conf3 → ℝ, P1byRadD F.D R rb ∧ ∀ s j, F.D.rN s j ≤ R (F.D.cN s j) := by
  obtain ⟨R, hR0, hR⟩ := p1by_exists_rhoN hrb
  obtain ⟨F, hCT, hCC, hNC, h1, h2, h3⟩ := p1ng1_exists_fam (fun s c => min (ρN s c) (R c))
    (fun s c => lt_min (hρN s c) (hR0 c)) ρT hρT ρC hρC
  exact ⟨F, hCT, hCC, hNC, fun s j => (h1 s j).trans (min_le_left _ _), h2, h3, R,
    hR F.D F.NF hCT hNC, fun s j => (h1 s j).trans (min_le_right _ _)⟩

end GWMemoir
