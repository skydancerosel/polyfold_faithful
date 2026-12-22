import GWMemoir.P1TCa9
import GWMemoir.P1TTa8

/-!
# The marked points of the two kinds of ghost spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73), for the
transitions of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near an object with one node, a main sphere and a ghost sphere.

* `p1tcMT λ`: the ghost marks `(1/λ, 0, 1/(λκ))` of a chart at `D₁₂₃` as functions of `κ`;
  `p1tcMC τ`: the ghost marks `(c, −ic, 1) ∘ τ` of a corner chart over `a₁ = 0` as functions of
  `c = c(a₂)`, in the coordinate `1/χ`;
* **`P1tcMk m`**: near every datum over `a = 0` the parameters of the domain maps towards the marks
  `m(K)`, with `K` a `C^∞` function of the source data; **`p1tcMk_T`**, **`p1tcMk_C`**;
* `p1tc1_affine`: a Möbius map which fixes `e₂` is affine in the coordinate `1/χ`;
* **`p1tc1_moved`**: the points of the main sphere which a section and a change of target map to two
  given points, for a relation at the base point with an arbitrary map.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Manifold
open Set Function Filter Metric Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The marks -/

/-- The ghost marks of a chart at `D₁₂₃`. -/
def p1tcMT (l : ℂ) (K : ℂ) : Fin 3 → ℂ := ![1 / l, 0, 1 / (l * K)]

/-- The ghost marks of a corner chart over `a₁ = 0`. -/
def p1tcMC (τ : Equiv.Perm (Fin 3)) (K : ℂ) (i : Fin 3) : ℂ := p1cstG K (τ i)

/-- The source data `(a, (W₀, W₁), w)`. -/
abbrev P1tcZ : Type := ℂ × (ℂ × ℂ) × (Fin 3 → ℂ)

/-- **The parameters towards the marks `m(K)`** near a datum over `a = 0` whose ghost marks are the
image of `m(K₀)` under the affine map `u ↦ αu + β`. -/
def P1tcMk (m : ℂ → Fin 3 → ℂ) : Prop :=
  ∀ (z₀ : P1tcZ) (K₀ α β : ℂ), z₀.1 = 0 → z₀.2.1.1 ≠ z₀.2.1.2 → K₀ ≠ 0 → α ≠ 0 →
    (∀ i, z₀.2.2 i = α * m K₀ i + β) →
    ∃ (N : Set P1tcZ) (F : P1tcZ → ℂ × P1tcW) (K : P1tcZ → ℂ), IsOpen N ∧ z₀ ∈ N ∧
      ContDiffOn ℝ ∞ F N ∧ ContDiffOn ℝ ∞ K N ∧ F z₀ = ((0 : ℂ), (F z₀).2) ∧ K z₀ = K₀ ∧
      (∀ u, p1tcC (F z₀) (p1ttU u) = p1ttU (α * u + β)) ∧
      ∀ z ∈ N, p1tcB (F z) = z.1 ∧ (z.1 = 0 ↔ (F z).1 = 0) ∧ F z ∈ p1ttLa p1tcK1 p1tcK2 ∧
        K z ≠ 0 ∧ p1tcD (F z) (pt 0) = p1ttU z.2.1.1 ∧ p1tcD (F z) (pt 1) = p1ttU z.2.1.2 ∧
        ∀ i, p1tcC (F z) (p1ttU (m (K z) i)) = p1ttU (z.2.2 i)

/-- Over `a = 0` the ghost map is affine. -/
lemma p1tc1_C_zero {p : ℂ × P1tcW} (hp : p = ((0 : ℂ), p.2)) :
    ∃ α' β' : ℂ, α' ≠ 0 ∧ ∀ u, p1tcC p (p1ttU u) = p1ttU (α' * u + β') := by
  have hLa : p ∈ p1ttLa p1tcK1 p1tcK2 := by rw [hp]; exact p1tc_mem_La_zero rfl
  have hc : sdnl_cZ p.1 = 0 := by rw [hp]; exact sdnl_cZ_zero
  refine ⟨Complex.exp (-(2 * Real.pi * p1tcDm p)),
    Complex.exp (-(2 * Real.pi * p1tcDm p)) * p1tcK1 p, Complex.exp_ne_zero _, fun u => ?_⟩
  rw [p1tcC_u hLa (by rw [hc]; simp), hc]
  congr 1
  simp; ring

section Coord

variable (z₀ : P1tcZ)

lemma p1tc1_sm_a : p1ccSm (fun z : P1tcZ => z.1) z₀ := .of_contDiff contDiff_fst
lemma p1tc1_sm_0 : p1ccSm (fun z : P1tcZ => z.2.1.1) z₀ :=
  .of_contDiff (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))
lemma p1tc1_sm_1 : p1ccSm (fun z : P1tcZ => z.2.1.2) z₀ :=
  .of_contDiff (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
lemma p1tc1_sm_w (i : Fin 3) : p1ccSm (fun z : P1tcZ => z.2.2 i) z₀ :=
  .of_contDiff ((contDiff_apply ℝ ℂ i).comp (contDiff_snd.comp contDiff_snd))

end Coord

/-- **The marks of a chart at `D₁₂₃`.** -/
theorem p1tcMk_T {l : ℂ} (hl : l ≠ 0) : P1tcMk (p1tcMT l) := by
  intro z₀ K₀ α β ha hne hK hα hw
  have h0 : z₀.2.2 0 = α * (1 / l) + β := hw 0
  have h1 : z₀.2.2 1 = α * 0 + β := hw 1
  have h2 : z₀.2.2 2 = α * (1 / (l * K₀)) + β := hw 2
  have h01 : z₀.2.2 0 - z₀.2.2 1 = α / l := by rw [h0, h1]; ring
  have h21 : z₀.2.2 2 - z₀.2.2 1 = α / (l * K₀) := by rw [h2, h1]; ring
  obtain ⟨N, F, K, hN, hz, hF, hKs, hF0, hK0, H⟩ := p1tc1_par_T hl (p1tc1_sm_a z₀) (p1tc1_sm_0 z₀)
    (p1tc1_sm_1 z₀) (p1tc1_sm_w z₀ 0) (p1tc1_sm_w z₀ 1) (p1tc1_sm_w z₀ 2) ha hne
    (sub_ne_zero.1 (by rw [h01]; exact div_ne_zero hα hl))
    (sub_ne_zero.1 (by rw [h21]; exact div_ne_zero hα (mul_ne_zero hl hK)))
  have hKe : K z₀ = K₀ := by rw [hK0, h01, h21]; field_simp
  refine ⟨N, F, K, hN, hz, hF, hKs, hF0, hKe, ?_, fun z hz' => ?_⟩
  · obtain ⟨α', β', hα', hC⟩ := p1tc1_C_zero hF0
    obtain ⟨-, -, -, -, -, -, k1, k2, -⟩ := H z₀ hz
    rw [hC] at k1 k2
    have k1' := p1ttU_injective k1
    have k2' := p1ttU_injective k2
    have hβ : β' = β := by linear_combination k2' + h1
    have hα2 : α' = α := by
      have : (α' - α) * (1 / l) = 0 := by linear_combination k1' + h0 - hβ
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (one_div_ne_zero hl))
    intro u; rw [hC, hα2, hβ]
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := H z hz'
    refine ⟨g1, g2, g3, g4, g5, g6, fun i => ?_⟩
    fin_cases i
    exacts [g7, g8, g9]

/-- **The marks of a corner chart over `a₁ = 0`.** -/
theorem p1tcMk_C (τ : Equiv.Perm (Fin 3)) : P1tcMk (p1tcMC τ) := by
  intro z₀ K₀ α β ha hne hK hα hw
  have hI := p1tt_one_add_I
  have hw' : ∀ j, z₀.2.2 (τ.symm j) = α * p1cstG K₀ j + β := fun j => by
    rw [hw, p1tcMC, Equiv.apply_symm_apply]
  have h0 : z₀.2.2 (τ.symm 0) = α * K₀ + β := hw' 0
  have h1 : z₀.2.2 (τ.symm 1) = α * (-Complex.I * K₀) + β := hw' 1
  have h2 : z₀.2.2 (τ.symm 2) = α * 1 + β := hw' 2
  obtain ⟨N, F, K, hN, hz, hF, hKs, hF0, H⟩ := p1tc1_par_C (p1tc1_sm_a z₀) (p1tc1_sm_0 z₀)
    (p1tc1_sm_1 z₀) (p1tc1_sm_w z₀ (τ.symm 2)) (p1tc1_sm_w z₀ (τ.symm 0))
    (p1tc1_sm_w z₀ (τ.symm 1)) ha hne
    (sub_ne_zero.1 (by
      rw [h0, h1, show α * K₀ + β - (α * (-Complex.I * K₀) + β) = α * K₀ * (1 + Complex.I) by ring]
      exact mul_ne_zero (mul_ne_zero hα hK) hI))
    (sub_ne_zero.1 (by
      rw [h0, h1, h2, show (1 + Complex.I) * (α * 1 + β) - (α * (-Complex.I * K₀) + β +
        Complex.I * (α * K₀ + β)) = (1 + Complex.I) * α by ring]
      exact mul_ne_zero hI hα))
  obtain ⟨α', β', hα', hC⟩ := p1tc1_C_zero hF0
  obtain ⟨-, -, -, -, -, -, k1, k2, k3⟩ := H z₀ hz
  rw [hC] at k1 k2 k3
  have k1' : α' * 1 + β' = α * 1 + β := (p1ttU_injective k1).trans h2
  have k2' : α' * K z₀ + β' = α * K₀ + β := (p1ttU_injective k2).trans h0
  have k3' : α' * (-Complex.I * K z₀) + β' = α * (-Complex.I * K₀) + β :=
    (p1ttU_injective k3).trans h1
  have hβ : β' = β := by
    have : (1 + Complex.I) * (β' - β) = 0 := by linear_combination k3' + Complex.I * k2'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hI)
  have hα2 : α' = α := by linear_combination k1' - hβ
  have hKe : K z₀ = K₀ := by
    have : α * (K z₀ - K₀) = 0 := by rw [hα2, hβ] at k2'; linear_combination k2'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hα)
  refine ⟨N, F, K, hN, hz, hF, hKs, hF0, hKe, fun u => by rw [hC, hα2, hβ], fun z hz' => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := H z hz'
  refine ⟨g1, g2, g3, g4, g5, g6, fun i => ?_⟩
  have key : ∀ j, p1tcC (F z) (p1ttU (p1cstG (K z) j)) = p1ttU (z.2.2 (τ.symm j)) := fun j => by
    fin_cases j
    exacts [g8, g9, g7]
  have h := key (τ i)
  rwa [Equiv.symm_apply_apply] at h

/-! ## 2. Möbius maps with `e₂ ↦ e₂` -/

/-- **A Möbius map which fixes `e₂` is affine in the coordinate `1/χ`.** -/
theorem p1tc1_affine {f : p1Conf3} (hf : p1Mob f (pt 2) = pt 2) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ u, p1Mob f (p1ttU u) = p1ttU (α * u + β) := by
  have hne : ∀ i : Fin 3, i ≠ 2 → p1Mob f (pt i) ≠ pt 2 := fun i hi h =>
    hi (pt_injective (p1Mob_injective f (h.trans hf.symm)))
  set w : ℂ × ℂ := (p1ttUi (p1Mob f (pt 0)), p1ttUi (p1Mob f (pt 1))) with hw
  have e0 : p1ttU w.1 = p1Mob f (pt 0) := p1ttU_Ui (hne 0 (by decide))
  have e1 : p1ttU w.2 = p1Mob f (pt 1) := p1ttU_Ui (hne 1 (by decide))
  have hw12 : w.1 ≠ w.2 := fun h => by
    have h' : p1Mob f (pt 0) = p1Mob f (pt 1) := by rw [← e0, ← e1, h]
    exact absurd (pt_injective (p1Mob_injective f h')) (by decide)
  obtain ⟨k1, k2⟩ := p1tt_sg one_ne_zero hw12
  set v := p1ttSg 1 w
  have key : p1Mob f = p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp ((0 : ℂ), v)) := by
    refine p1tt_mob_ext fun i => ?_
    fin_cases i
    · change p1Mob f (pt 0) = p1Mob _ (pt 0)
      rw [← e0, ← k1, ← p1ttU_one]; exact (p1tt_cf_U ((0 : ℂ), v) 1).symm
    · change p1Mob f (pt 1) = p1Mob _ (pt 1)
      rw [← e1, ← k2, ← p1ttU_negI]; exact (p1tt_cf_U ((0 : ℂ), v) _).symm
    · exact hf.trans (p1tt_cf_pt2 _).symm
  refine ⟨Complex.exp (2 * Real.pi * v.1), Complex.exp (2 * Real.pi * v.1) * v.2,
    Complex.exp_ne_zero _, fun u => ?_⟩
  rw [key, ← mul_add]
  exact p1tt_cf_U ((0 : ℂ), v) u

/-! ## 3. The moved points -/

/-- **The derivative of `f` at `e_i` is injective**, in charts. -/
def P1tcNd (f : S2 → S2) (i : Fin 3) : Prop :=
  ∃ (z : S2) (κ : E2), (extChartAt 𝓘(ℝ, E2) z).symm κ = pt i ∧
    Injective (fderiv ℝ (fun X => extChartAt 𝓘(ℝ, E2) (f (pt i))
      (f ((extChartAt 𝓘(ℝ, E2) z).symm X))) κ)

section Moved

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

include hG h1 in
/-- The derivative of the map of a section at a moved point is injective. -/
theorem p1tc1_nondeg {c : p1Conf3} {x₀ : EU 0} {e : p1Conf3} {f : S2 → S2} {i : Fin 3}
    (hQ2 : p1Mob e (pt i) ≠ pt 2)
    (hrel : ∀ y, f y = p1nnU0 c x₀ (Sum.inl (p1Mob e y))) (hn : P1tcNd f i) :
    ∃ (z : S2) (κ : E2), (extChartAt 𝓘(ℝ, E2) z).symm κ = p1Mob e (pt i) ∧
      Injective (fderiv ℝ (p1nnF (hA := hA) (hD := hD) z c (f (pt i)) x₀) κ) := by
  obtain ⟨z', κ', hκ', hinj⟩ := hn
  set t := f (pt i) with ht'
  set Q := p1Mob e (pt i) with hQ
  have ht : p1nnU0 c x₀ (Sum.inl Q) = t := (hrel (pt i)).symm
  obtain ⟨H, z, B, X₀, hH1, hBo, hX₀B, hX₀Q, hBH, hRd, hRr⟩ :=
    p1ng1_exists_reading hA δ h0 hmono hD hG h1 hQ2
  set R := p1ng1RAZ hA δ h0 hmono hD H z with hR
  have hWo := isOpen_p1ng1Wz c z t
  have hval : ∀ x, ∀ X ∈ B, p1ng1Pz c z (X, R x X) =
      p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X)) := fun x X hX =>
    (p1ng1_retr_RAZ hA δ h0 hmono hD hH1 c z x (hBH X hX)).2
  have hW₀ : (X₀, R x₀ X₀) ∈ p1ng1Wz c z t := by
    refine ⟨(p1ng1_retr_RAZ hA δ h0 hmono hD hH1 c z x₀ (hBH X₀ hX₀B)).1, ?_⟩
    rw [hval x₀ X₀ hX₀B, hX₀Q, ht]
    exact mem_extChartAt_source t
  have hev : (fun X => extChartAt 𝓘(ℝ, E2) t (p1ng1Pz c z (X, R x₀ X))) =ᶠ[𝓝 X₀]
      p1nnF z c t x₀ := by
    filter_upwards [hBo.mem_nhds hX₀B] with X hX
    change extChartAt 𝓘(ℝ, E2) t _ = extChartAt 𝓘(ℝ, E2) t _
    rw [hval x₀ X hX]
  have hd : DifferentiableAt ℝ (p1nnF z c t x₀) X₀ := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
    have h2 := ((contDiffOn_p1ng1Wz c z t).contDiffAt (hWo.mem_nhds hW₀)).differentiableAt
      (by simp)
    exact DifferentiableAt.comp
      (g := fun w : E2 × E3 × E2 => extChartAt 𝓘(ℝ, E2) t (p1ng1Pz c z w))
      (f := fun X => (X, R x₀ X)) X₀ h2 (differentiableAt_id.prodMk (hRr x₀ X₀ hX₀B).1)
  refine ⟨z, X₀, hX₀Q, ?_⟩
  set θ : E2 → E2 := p1nnV0 z' e z with hθ
  have hQs : p1Mob e ((extChartAt 𝓘(ℝ, E2) z').symm κ') ∈ (extChartAt 𝓘(ℝ, E2) z).source := by
    rw [hκ', ← hQ, ← hX₀Q]; exact s2_symm_mem_source z X₀
  have hθ0 : θ κ' = X₀ := by
    change extChartAt 𝓘(ℝ, E2) z (p1Mob _ _) = X₀
    rw [hκ', ← hQ, ← hX₀Q]
    exact (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z X₀)
  have hθd : DifferentiableAt ℝ θ κ' :=
    (p1nn_V0_contDiffAt z' e z hQs).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ (p1nnF z c t x₀) (θ κ') := by rw [hθ0]; exact hd
  have hev' : (fun X => extChartAt 𝓘(ℝ, E2) t (f ((extChartAt 𝓘(ℝ, E2) z').symm X)))
      =ᶠ[𝓝 κ'] p1nnF z c t x₀ ∘ θ := by
    filter_upwards [(p1nn_continuous_M z' e).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source z).mem_nhds hQs)] with X hX
    have e' : (extChartAt 𝓘(ℝ, E2) z).symm (θ X) =
        p1Mob e ((extChartAt 𝓘(ℝ, E2) z').symm X) :=
      (extChartAt 𝓘(ℝ, E2) z).left_inv hX
    change extChartAt 𝓘(ℝ, E2) t _ =
      extChartAt 𝓘(ℝ, E2) t (p1nnU0 c x₀ (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (θ X))))
    rw [e', hrel]
  rw [hev'.fderiv_eq, fderiv_comp κ' hFd hθd, hθ0] at hinj
  have hsurj : Surjective ((fderiv ℝ (p1nnF z c t x₀) X₀).comp (fderiv ℝ θ κ')) :=
    LinearMap.surjective_of_injective (f := ((fderiv ℝ (p1nnF z c t x₀) X₀).comp
      (fderiv ℝ θ κ')).toLinearMap) hinj
  have h2 : Surjective (fderiv ℝ (p1nnF z c t x₀) X₀) := fun w => by
    obtain ⟨u, hu⟩ := hsurj w
    exact ⟨_, hu⟩
  exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ (p1nnF z c t x₀) X₀).toLinearMap)).2 h2

include hG h1 in
/-- **The two moved points on the main sphere**, in the coordinate `1/χ`: for `f = u ∘ M_e`, `u` the
map of `x₀` in the target, `M_e(e₂) = e₂`, with `f(e₀) = t₀`, `f(e₁) = t₁` and injective derivatives
there. -/
theorem p1tc1_moved {c : p1Conf3} {x₀ : EU 0} {e : p1Conf3} {f : S2 → S2}
    (he2 : p1Mob e (pt 2) = pt 2)
    (hrel : ∀ y, f y = p1nnU0 c x₀ (Sum.inl (p1Mob e y)))
    (hn0 : P1tcNd f 0) (hn1 : P1tcNd f 1) :
    ∃ (U : Set (EU 0)) (W₀ W₁ : EU 0 → ℂ), IsOpen U ∧ x₀ ∈ U ∧
      IsScSmooth (F := ScBanach.const ℂ) U W₀ ∧ IsScSmooth (F := ScBanach.const ℂ) U W₁ ∧
      W₀ x₀ ≠ W₁ x₀ ∧ p1ttU (W₀ x₀) = p1Mob e (pt 0) ∧ p1ttU (W₁ x₀) = p1Mob e (pt 1) ∧
      ∀ x ∈ U, p1nnU0 c x (Sum.inl (p1ttU (W₀ x))) = f (pt 0) ∧
        p1nnU0 c x (Sum.inl (p1ttU (W₁ x))) = f (pt 1) := by
  have hne : ∀ i : Fin 3, i ≠ 2 → p1Mob e (pt i) ≠ pt 2 := fun i hi h =>
    hi (pt_injective (p1Mob_injective e (h.trans he2.symm)))
  have key : ∀ i : Fin 3, i ≠ 2 → P1tcNd f i →
      ∃ (U : Set (EU 0)) (W : EU 0 → ℂ), IsOpen U ∧ x₀ ∈ U ∧
        IsScSmooth (F := ScBanach.const ℂ) U W ∧ p1ttU (W x₀) = p1Mob e (pt i) ∧
        ∀ x ∈ U, p1nnU0 c x (Sum.inl (p1ttU (W x))) = f (pt i) := fun i hi hn => by
    obtain ⟨z, κ, hκ, hinj⟩ := p1tc1_nondeg hA hD hG h1 (hne i hi) hrel hn
    obtain ⟨U, v, Z, hUo, hxU, hvc, hvs, hZ, hb, hv⟩ := p1tt_moved1 hA δ h0 hmono hD hG h1
      (c := c) (c' := c) (x₀ := x₀) (x₀' := x₀) (e := p1Std) (P := p1Mob e (pt i))
      (p1Mob_std _) (hne i hi) (fun y => by rw [p1Mob_std]) (hrel (pt i)).symm hκ hinj
    have hUd := p1nsi_isScDomain hUo
    have h1 : IsScSmooth (E := ScBanach.const E2) (F := ScBanach.const ℂ) univ Z :=
      IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) hZ.contDiffOn
    exact ⟨U, fun x => Z (v x), hUo, hxU, h1.comp hUd (isScDomain_univ _) hvs (mapsTo_univ _ _),
      hb, hv⟩
  obtain ⟨U, W₀, hU, hxU, hs, hb, hv⟩ := key 0 (by decide) hn0
  obtain ⟨U', W₁, hU', hxU', hs', hb', hv'⟩ := key 1 (by decide) hn1
  have hUU := p1nsi_isScDomain (hU.inter hU')
  refine ⟨U ∩ U', W₀, W₁, hU.inter hU', ⟨hxU, hxU'⟩, hs.of_subset hUU inter_subset_left,
    hs'.of_subset hUU inter_subset_right, fun h => ?_, hb, hb', fun x hx => ⟨hv x hx.1, hv' x hx.2⟩⟩
  have h2 : p1Mob e (pt 0) = p1Mob e (pt 1) := by rw [← hb, ← hb', h]
  exact absurd (pt_injective (p1Mob_injective e h2)) (by decide)

end Moved

end GWMemoir
