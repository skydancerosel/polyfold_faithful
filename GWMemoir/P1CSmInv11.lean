import GWMemoir.P1CSmInv10

/-!
# The inverse of the corner chart map into the smooth chart: the reading is open and `C^∞`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

The reading `p1crAK` of `GWMemoir.P1CSmInv10` is a composition of Möbius maps in their three
points (`contMDiff_p1Mob`, `contMDiff_p1MobInv`), the chart `χ`, `κ⁻¹` (`contDiffAt_p1cfKInv`),
`κ` and the local inverses `μₖ`:

* **`isOpen_p1crGood`**: the domain `p1crGood τ T₁ T₂` is open for `T₁`, `T₂` open;
* **`contMDiffAt_p1crAK`**: the reading is `C^∞` on it;
* **`isOpen_p1crLam`**, **`contDiffOn_p1crAE`**: the same in the chart coordinates of two discs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

set_option quotPrecheck false in
local notation "II" => (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))

section Smooth

variable {τ : Equiv.Perm (Fin 3)}

lemma contMDiffAt_p1crCf {f : S2 × S2 → S2 × S2 × S2} {y : S2 × S2}
    (hf : ContMDiffAt II p1I3 ∞ f y) (hy : f y ∈ p1Conf3) :
    ContMDiffAt II p1I3 ∞ (fun y => p1crCf (f y)) y := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds (p1Conf3.isOpen.mem_nhds hy)] with y' hy'
  change (p1crCf (f y')).1 = f y'
  rw [p1crCf_of hy']

lemma contMDiffAt_mobInv' {g : S2 × S2 → p1Conf3} {w : S2 × S2 → S2} {y : S2 × S2}
    (hg : ContMDiffAt II p1I3 ∞ g y) (hw : ContMDiffAt II 𝓘(ℝ, E2) ∞ w y) :
    ContMDiffAt II 𝓘(ℝ, E2) ∞ (fun y => p1MobInv (g y) (w y)) y := by
  have hp : ContMDiffAt II (p1I3.prod 𝓘(ℝ, E2)) ∞ (fun y => ((g y, w y) : p1Conf3 × S2)) y :=
    hg.prodMk hw
  have h : ContMDiffAt II 𝓘(ℝ, E2) ∞ ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
      (fun y => ((g y, w y) : p1Conf3 × S2))) y :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) y (contMDiff_p1MobInv _) hp
  exact h

lemma contMDiffAt_mob' {g : S2 × S2 → p1Conf3} {w : S2 × S2 → S2} {y : S2 × S2}
    (hg : ContMDiffAt II p1I3 ∞ g y) (hw : ContMDiffAt II 𝓘(ℝ, E2) ∞ w y) :
    ContMDiffAt II 𝓘(ℝ, E2) ∞ (fun y => p1Mob (g y) (w y)) y := by
  have hp : ContMDiffAt II (p1I3.prod 𝓘(ℝ, E2)) ∞ (fun y => ((g y, w y) : p1Conf3 × S2)) y :=
    hg.prodMk hw
  have h : ContMDiffAt II 𝓘(ℝ, E2) ∞ ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      (fun y => ((g y, w y) : p1Conf3 × S2))) y :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) y (contMDiff_p1Mob _) hp
  exact h

lemma contMDiffAt_chi' {w : S2 × S2 → S2} {y : S2 × S2} (hw : ContMDiffAt II 𝓘(ℝ, E2) ∞ w y)
    (hne : w y ≠ -pt 2) : ContMDiffAt II 𝓘(ℝ, ℂ) ∞ (fun y => nodeU_chart (w y)) y :=
  (contMDiffAt_holChart (-1) (by norm_num) ((nodeSa_mem_chi_source_iff _).2 hne)).comp y hw

lemma contMDiffAt_chiSymm' {u : S2 × S2 → ℂ} {y : S2 × S2} (hu : ContMDiffAt II 𝓘(ℝ, ℂ) ∞ u y) :
    ContMDiffAt II 𝓘(ℝ, E2) ∞ (fun y => nodeU_chart.symm (u y)) y :=
  (contMDiff_holChart_symm (-1) (by norm_num)).contMDiffAt.comp y hu

lemma contMDiffAt_cplx {u : S2 × S2 → ℂ} {y : S2 × S2} (hu : ContMDiffAt II 𝓘(ℝ, ℂ) ∞ u y)
    {f : ℂ → ℂ} (hf : ContDiffAt ℝ ∞ f (u y)) :
    ContMDiffAt II 𝓘(ℝ, ℂ) ∞ (fun y => f (u y)) y :=
  (contMDiffAt_iff_contDiffAt.2 hf).comp y hu

lemma contMDiffAt_p1crX (y : S2 × S2) : ContMDiffAt II p1I3 ∞ (p1crX τ) y :=
  contMDiffAt_fst.prodMk (contMDiffAt_snd.prodMk contMDiffAt_const)

/-- The smooth form of the cross-ratio coordinate. -/
def p1crKs (τ : Equiv.Perm (Fin 3)) (y : S2 × S2) : ℂ :=
  nodeU_chart (p1Mob p1cfZ (p1MobInv (p1crCf (p1crX τ y)) (pt (τ.symm 1))))

lemma p1crK_eq {y : S2 × S2} (h : p1crX τ y ∈ p1Conf3) : p1crK τ y = p1crKs τ y := by
  rw [p1crK, p1cfK, p1cfT, p1cfMobInv_of h, p1crKs, p1crCf_of h]

/-- The smooth form of `Q`. -/
def p1crQs (τ : Equiv.Perm (Fin 3)) (y : S2 × S2) : S2 :=
  p1Mob (p1crCf (p1crX τ y)) (p1MobInv p1cfZ (nodeU_chart.symm (p1tco_m (p1crC τ y))))

lemma p1crQ_eq {y : S2 × S2} (h : p1crX τ y ∈ p1Conf3) : p1crQ τ y = p1crQs τ y := by
  rw [p1crQ, p1cfQ, p1cfG, p1cfMob_of h, p1crQs, p1crCf_of h]
  rfl

lemma contDiffAt_p1tco_m {c : ℂ} (hc : c ≠ 1) : ContDiffAt ℝ ∞ p1tco_m c := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => -(1 + Complex.I) * z) c :=
    contDiffAt_const.mul contDiffAt_id
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => 1 - z) c := contDiffAt_const.sub contDiffAt_id
  refine (h1.mul (h2.inv (sub_ne_zero.2 (Ne.symm hc)))).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  simp [p1tco_m, div_eq_mul_inv]

variable {T₁ T₂ : Set ℂ}

/-- The facts of `p1crGood` used for the smoothness. -/
lemma p1crGood_facts {y : S2 × S2} (hy : y ∈ p1crGood τ T₁ T₂) :
    p1crX τ y ∈ p1Conf3 ∧ p1Mob p1cfZ (p1MobInv (p1crCf (p1crX τ y)) (pt (τ.symm 1))) ≠ -pt 2 ∧
      ‖p1crK τ y‖ < 1 ∧ p1crC τ y ≠ 1 ∧ (y.1, y.2, p1crQ τ y) ∈ p1Conf3 := by
  obtain ⟨hG, -⟩ := hy
  obtain ⟨hx, hy', hK⟩ := hG
  obtain ⟨hC, hQc, -⟩ := p1cf_pair_spec (le_refl _) ⟨hx, hy', hK⟩
  refine ⟨hx, ?_, hK.trans (by norm_num), p1tco_ne_one (hC.trans (by norm_num)), hQc⟩
  have h := p1cfT_ne_neg hx hy'
  rwa [p1cfT, p1cfMobInv_of hx, ← p1crCf_of hx] at h

lemma contMDiffAt_p1crK {y : S2 × S2} (hy : y ∈ p1crGood τ T₁ T₂) :
    ContMDiffAt II 𝓘(ℝ, ℂ) ∞ (p1crK τ) y := by
  obtain ⟨hx, hne, -, -, -⟩ := p1crGood_facts hy
  have hX := contMDiffAt_p1crCf (contMDiffAt_p1crX (τ := τ) y) hx
  have hs : ContMDiffAt II 𝓘(ℝ, ℂ) ∞ (p1crKs τ) y :=
    contMDiffAt_chi' ((contMDiff_p1Mob_left p1cfZ).contMDiffAt.comp y
      (contMDiffAt_mobInv' hX contMDiffAt_const)) hne
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [(contMDiffAt_p1crX (τ := τ) y).continuousAt.preimage_mem_nhds
    (p1Conf3.isOpen.mem_nhds hx)] with y' hy'
  exact p1crK_eq hy'

lemma contMDiffAt_p1crC {y : S2 × S2} (hy : y ∈ p1crGood τ T₁ T₂) :
    ContMDiffAt II 𝓘(ℝ, ℂ) ∞ (p1crC τ) y := by
  obtain ⟨-, -, hK, -, -⟩ := p1crGood_facts hy
  exact contMDiffAt_cplx (contMDiffAt_p1crK hy) (contDiffAt_p1cfKInv hK)

lemma contMDiffAt_p1crQ {y : S2 × S2} (hy : y ∈ p1crGood τ T₁ T₂) :
    ContMDiffAt II 𝓘(ℝ, E2) ∞ (p1crQ τ) y := by
  obtain ⟨hx, -, -, hC1, -⟩ := p1crGood_facts hy
  have hX := contMDiffAt_p1crCf (contMDiffAt_p1crX (τ := τ) y) hx
  have hm := contMDiffAt_cplx (contMDiffAt_p1crC hy) (contDiffAt_p1tco_m hC1)
  have hs : ContMDiffAt II 𝓘(ℝ, E2) ∞ (p1crQs τ) y :=
    contMDiffAt_mob' hX ((contMDiff_p1MobInv_left p1cfZ).contMDiffAt.comp y
      (contMDiffAt_chiSymm' hm))
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [(contMDiffAt_p1crX (τ := τ) y).continuousAt.preimage_mem_nhds
    (p1Conf3.isOpen.mem_nhds hx)] with y' hy'
  exact p1crQ_eq hy'

lemma contMDiffAt_p1crM {y : S2 × S2} (hy : y ∈ p1crGood τ T₁ T₂) :
    ContMDiffAt II p1I3 ∞ (p1crM τ) y := by
  obtain ⟨-, -, -, -, hQc⟩ := p1crGood_facts hy
  exact contMDiffAt_p1crCf (f := fun y => (y.1, y.2, p1crQ τ y))
    (contMDiffAt_fst.prodMk (contMDiffAt_snd.prodMk (contMDiffAt_p1crQ hy))) hQc

lemma contMDiffAt_p1crMi {y : S2 × S2} (hy : y ∈ p1crGood τ T₁ T₂) :
    ContMDiffAt II 𝓘(ℝ, E2) ∞ (fun y => p1MobInv (p1crM τ y) (pt (τ.symm 2))) y :=
  contMDiffAt_mobInv' (contMDiffAt_p1crM hy) contMDiffAt_const

lemma contMDiffAt_p1crC1 {y : S2 × S2} (hy : y ∈ p1crGood τ T₁ T₂) :
    ContMDiffAt II 𝓘(ℝ, ℂ) ∞ (p1crC1 τ) y :=
  contMDiffAt_chi' (contMDiffAt_p1crMi hy) hy.2.1

lemma contMDiffAt_p1crC2 {y : S2 × S2} (hy : y ∈ p1crGood τ T₁ T₂) :
    ContMDiffAt II 𝓘(ℝ, ℂ) ∞ (p1crC2 τ) y := by
  have hq : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × ℂ => p.1 * p.2⁻¹)
      (p1crC τ y, p1crC1 τ y) :=
    contMDiffAt_iff_contDiffAt.2 (contDiffAt_fst.mul (contDiffAt_snd.inv hy.2.2.1))
  have h := hq.comp y ((contMDiffAt_p1crC hy).prodMk_space (contMDiffAt_p1crC1 hy))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y' => ?_)
  simp [p1crC2, div_eq_mul_inv, Function.comp]

/-- **`p1crGood` is open** for `T₁`, `T₂` open. -/
theorem isOpen_p1crGood (hT₁ : IsOpen T₁) (hT₂ : IsOpen T₂) :
    IsOpen (p1crGood τ T₁ T₂) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨⟨hx, hy1, hK⟩, hM2, hC10, hC1, hk1, hC2, hk2⟩ := id hy
  have cX := (contMDiffAt_p1crX (τ := τ) y).continuousAt
  have cK := (contMDiffAt_p1crK hy).continuousAt
  have cM := (contMDiffAt_p1crMi hy).continuousAt
  have c1 := (contMDiffAt_p1crC1 hy).continuousAt
  have c2 := (contMDiffAt_p1crC2 hy).continuousAt
  have ck1 := (contDiffAt_nodeSa_kappa (nodeSa_one_sub_sq_ne hC1)).continuousAt.comp c1
  have ck2 := (contDiffAt_nodeSa_kappa (nodeSa_one_sub_sq_ne hC2)).continuousAt.comp c2
  have hne : IsOpen {y : S2 | y ≠ -pt 2} := isOpen_ne
  have hy1o : IsOpen {y' : S2 × S2 | pt (τ.symm 1) ≠ y'.2} :=
    isOpen_ne_fun continuous_const continuous_snd
  filter_upwards [cX.preimage_mem_nhds (p1Conf3.isOpen.mem_nhds hx), hy1o.mem_nhds hy1,
    cK.preimage_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hK),
    cM.preimage_mem_nhds (hne.mem_nhds hM2), c1.preimage_mem_nhds (isOpen_ne.mem_nhds hC10),
    c1.preimage_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hC1),
    ck1.preimage_mem_nhds (hT₁.mem_nhds hk1),
    c2.preimage_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hC2),
    ck2.preimage_mem_nhds (hT₂.mem_nhds hk2)] with y' h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, h9⟩

variable {μ₁ μ₂ : ℂ → ℂ}

/-- **The reading is `C^∞` on `p1crGood`.** -/
theorem contMDiffAt_p1crAK (hT₁ : IsOpen T₁) (hT₂ : IsOpen T₂) (hμ₁ : ContDiffOn ℝ ∞ μ₁ T₁)
    (hμ₂ : ContDiffOn ℝ ∞ μ₂ T₂) {y : S2 × S2} (hy : y ∈ p1crGood τ T₁ T₂) :
    ContMDiffAt II 𝓘(ℝ, ℂ × ℂ) ∞ (p1crAK τ μ₁ μ₂) y := by
  obtain ⟨-, -, -, hC1, hk1, hC2, hk2⟩ := id hy
  have h1 := contMDiffAt_cplx (contMDiffAt_cplx (contMDiffAt_p1crC1 hy)
    (contDiffAt_nodeSa_kappa (nodeSa_one_sub_sq_ne hC1))) (hμ₁.contDiffAt (hT₁.mem_nhds hk1))
  have h2 := contMDiffAt_cplx (contMDiffAt_cplx (contMDiffAt_p1crC2 hy)
    (contDiffAt_nodeSa_kappa (nodeSa_one_sub_sq_ne hC2))) (hμ₂.contDiffAt (hT₂.mem_nhds hk2))
  exact h1.prodMk_space h2

/-- **The open set of chart coordinates** on which the parameters are read. -/
def p1crLam (τ : Equiv.Perm (Fin 3)) (z₀ z₁ : S2) (T₁ T₂ : Set ℂ) : Set (E2 × E2) :=
  {w | w.1 ∈ (extChartAt 𝓘(ℝ, E2) z₀).target ∧ w.2 ∈ (extChartAt 𝓘(ℝ, E2) z₁).target ∧
    p1tvCh z₀ z₁ w ∈ p1crGood τ T₁ T₂}

theorem isOpen_p1crLam (z₀ z₁ : S2) (hT₁ : IsOpen T₁) (hT₂ : IsOpen T₂) :
    IsOpen (p1crLam τ z₀ z₁ T₁ T₂) := by
  have ho : IsOpen {w : E2 × E2 | w.1 ∈ (extChartAt 𝓘(ℝ, E2) z₀).target ∧
      w.2 ∈ (extChartAt 𝓘(ℝ, E2) z₁).target} :=
    ((isOpen_extChartAt_target z₀).preimage continuous_fst).inter
      ((isOpen_extChartAt_target z₁).preimage continuous_snd)
  have hc : ContinuousOn (p1tvCh z₀ z₁) {w : E2 × E2 | w.1 ∈ (extChartAt 𝓘(ℝ, E2) z₀).target ∧
      w.2 ∈ (extChartAt 𝓘(ℝ, E2) z₁).target} := fun w hw =>
    (contMDiffAt_p1tvCh z₀ z₁ hw.1 hw.2).continuousAt.continuousWithinAt
  have h := hc.isOpen_inter_preimage ho (isOpen_p1crGood (τ := τ) hT₁ hT₂)
  convert h using 1
  ext w
  simp only [p1crLam, mem_inter_iff, mem_ofPred_eq, mem_preimage, and_assoc]

/-- **The parameters are `C^∞` in the chart coordinates** on `p1crLam`. -/
theorem contDiffOn_p1crAE (z₀ z₁ : S2) (hT₁ : IsOpen T₁) (hT₂ : IsOpen T₂)
    (hμ₁ : ContDiffOn ℝ ∞ μ₁ T₁) (hμ₂ : ContDiffOn ℝ ∞ μ₂ T₂) :
    ContDiffOn ℝ ∞ (fun w => p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ w)) (p1crLam τ z₀ z₁ T₁ T₂) := by
  intro w hw
  have h := (contMDiffAt_p1crAK hT₁ hT₂ hμ₁ hμ₂ hw.2.2).comp w
    (contMDiffAt_p1tvCh z₀ z₁ hw.1 hw.2.1)
  exact (contMDiffAt_iff_contDiffAt.1 h).contDiffWithinAt

end Smooth

end GWMemoir
