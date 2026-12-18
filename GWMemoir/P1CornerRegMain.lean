import GWMemoir.P1CornerRegCmpr

/-!
# The area of the glued maps of the corner charts on the main parts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4) and
§3.1, for the corner charts of `M̄₀,₃(ℙ¹, 1)` (`GWMemoir.P1CornerGlue`).  The first sphere of
types `10` and `01`, and the sphere of type `11`, carry the main component `A` of `chain3`.  On
them the area is `> 0`, by the comparison argument of `GWMemoir.P1CornerRegCmpr` with `W = u_A`
and `Φ = M_{c₁}` (types `10`, `11`) or `Φ = id` (type `01`).

## The input on the main component

`P1crFar L η`: `u_A = exp_{c.fold}(η)|_A` is `ε`-close to the identity in `C¹` on the disc
`‖ψ‖ ≤ r₂` around `-e₂` and misses `-e₂` on `‖ψ‖ ≥ r₀`, for a cut-off `θ` and thresholds
`0 ≤ ε < r₀ < r₁ ≤ r₂`, `r₁ ≤ 2`, `ε (1 + L_θ) ≤ p1ngRho r₂` (the field `far` of `P1NGluAdm`).
It holds at the centre `η = 0`, where `u_A = id` (**`p1crFar_zero`**).

## Main results

* **`p1cr_area10_main`**, **`p1cr_area01_main`**: the area of types `10` and `01` on the first
  sphere is `> 0`; with `p1cr_area10_ghost`, `p1cr_area01_ghost`: **`p1cr_area10`**,
  **`p1cr_area01`** (`P1NArea0`);
* **`p1cr_area11_pos`**, **`p1cr_area11`**: the area of type `11` on `S_a` is `> 0`
  (`P1NAreaSa a`), for every `0 < |a| < 1/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

/-! ## 1. The input -/

/-- **The input on the main component** `u_A` of `exp_{c.fold}(η)`: a cut-off `θ` with radii
`r₁ < r₂` and `u_A` `ε`-close to the identity in `C¹` on `‖ψ‖ ≤ r₂`, missing `-e₂` on
`‖ψ‖ ≥ r₀`, with `0 ≤ ε < r₀ < r₁ ≤ r₂`, `r₁ ≤ 2` and `ε (1 + L_θ) ≤ p1ngRho r₂`. -/
def P1crFar (L : LocalAddition E2 S2) (η : Section E2 chain3.X) : Prop :=
  ∃ (θ : E2 → ℝ) (r₀ r₁ r₂ Lθ ε : ℝ), P1NGluCut r₁ r₂ Lθ θ ∧
    P1NGluFar (fun y : S2 => p1cgCmp (ntExp ntCentre3 L η) 0 y) r₀ r₂ ε ∧ 0 ≤ ε ∧ 0 ≤ Lθ ∧
      ε < r₀ ∧ r₀ < r₁ ∧ r₁ ≤ r₂ ∧ r₁ ≤ 2 ∧ ε * (1 + Lθ) ≤ p1ngRho r₂

/-- **The input holds at the centre**: `u_A = id` for `η = 0`. -/
theorem p1crFar_zero (L : LocalAddition E2 S2) : P1crFar L 0 := by
  obtain ⟨θ, Lθ, hLθ, hC⟩ := p1ngA_exists_cut (r₁ := 1) (r₂ := 2) one_pos one_lt_two
  have hA : (fun y : S2 => p1cgCmp (ntExp ntCentre3 L 0) 0 y) = fun y => y := by
    funext y
    rw [p1cg_ntExp_zero, p1cg_cmp_fold]
    exact p1cg_u_main y
  refine ⟨θ, 1 / 2, 1, 2, Lθ, 0, hC, ?_, le_rfl, hLθ, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  · rw [hA]; exact p1NGluFar_id (by norm_num) le_rfl
  · rw [zero_mul]; exact (p1ngRho_pos 2).le

/-! ## 2. Auxiliary facts -/

/-- The one-node gluing misses `-e₂` at `y` if its first part does. -/
lemma p1cr_gl_ne_at (β : ℝ → ℝ) (a : ℂ) {W : twoSpheres.S → S2} {y : S2}
    (hW : W (Sum.inl y) ≠ -pt 2) : p1NGl β a W y ≠ -pt 2 := by
  unfold p1NGl
  split_ifs
  · exact hW
  · exact p1ng_symm_ne _

/-- The holomorphy of `M_c`, applied to a vector. -/
lemma p1cr_scale_holo (a : ℂ) (y : S2) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)) y (jStdMap y v) =
      jStdMap (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a) y)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)) y v) :=
  congrArg (fun T : E2 →L[ℝ] E2 => T v) (sdlJ_scale_holo (nodeSa_c_ne_zero a) y)

lemma p1cr_refl_holo (y : S2) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) y (jStdMap y v) =
      jStdMap (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞ y)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) y v) := by
  rw [show ⇑(Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) = id from rfl, mfderiv_id]
  rfl

section Main

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (hη : P1crSmall C η)
  {r₀ r₂ ε : ℝ}

include hη in
/-- `u_A` misses `-e₂` at `e₂` and where it is far from `-e₂`. -/
lemma P1crSmall.uA_ne
    (hF : P1NGluFar (fun y : S2 => p1cgCmp (ntExp ntCentre3 C.L η) 0 y) r₀ r₂ ε) {z : S2}
    (h : z = pt 2 ∨ r₀ ≤ ‖ψm z‖) : p1cgCmp (ntExp ntCentre3 C.L η) 0 z ≠ -pt 2 := by
  by_cases hz : z = pt 2
  · rw [hz]
    exact (hη.read.main (pt 2) (pt_ne_neg 2) (by rw [p1ng_phi_pt2, norm_zero]; exact one_pos)).1
  · have := hF.far (ψm z) (h.resolve_left hz)
    rwa [p1ngA_symm_psi hz] at this

include hη in
lemma P1crSmall.uA_c1 {y : S2} (hy : y ≠ pt 2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun y : S2 => p1cgCmp (ntExp ntCentre3 C.L η) 0 y) y :=
  (hη.loc' 0 (p1cr_nn0 hy)).contMDiffAt

end Main

/-! ## 3. Types `01` and `10` -/

section Two

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (hη : P1crSmall C η)
  (hfar : P1crFar C.L η) {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3) {a : ℂ} (ha0 : a ≠ 0)
  (ha : ‖a‖ < 1 / 2)

include hη hfar hβ in
/-- **The area of type `01` on the first sphere is `> 0`.** -/
theorem p1cr_area01_main (x : S2) :
    0 < twoSpheres.area omS2 (p1CMap01 C.L κ β a η) (Sum.inl x) := by
  obtain ⟨θ, r₀, r₁, r₂, Lθ, ε, hC, hF, hε, hLθ, h0, h01, h12, -, hth⟩ := hfar
  have hc := p1CMap01_continuous hβ C.L κ a hη.continuous hη.read.avoid
  have hw1 : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1
      (fun y => p1CMap01 C.L κ β a η (Sum.inl y)) y := fun y hy =>
    (hη.loc (contMDiff_p1Mob_left κ) 0 (p1cr_nn0 hy)).contMDiffAt
  have hfar' : ∀ y : S2, (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) y = pt 2 ∨
      r₀ ≤ ‖ψm ((Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) y)‖ →
      p1CMap01 C.L κ β a η (Sum.inl y) ≠ p1Mob κ (-pt 2) := fun y hy h =>
    hη.uA_ne hF hy (p1Mob_injective κ h)
  refine p1cr_area_inl_pos (Φ := Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) p1cr_refl_holo rfl hC hF
    (fun y hy => hη.uA_c1 hy) hε hLθ h0 h01 h12 hth hc hw1 ?_ (fun y _ _ => rfl) hfar' x
  exact hη.decay (contMDiff_p1Mob_left κ) (vb := (0, true)) p1cr_endPt_A _
    (hc.comp continuous_inl) hw1 (fun z _ => rfl)
    (p1cr_mem_of_ne κ (hfar' (pt 2) (Or.inl rfl)))

include hη hfar hβ ha0 ha in
/-- **The area of type `10` on the first sphere is `> 0`.** -/
theorem p1cr_area10_main (x : S2) :
    0 < twoSpheres.area omS2 (p1CMap10 C.L κ β a η) (Sum.inl x) := by
  obtain ⟨θ, r₀, r₁, r₂, Lθ, ε, hC, hF, hε, hLθ, h0, h01, h12, hr₁, hth⟩ := hfar
  set u := ntExp ntCentre3 C.L η with hu
  set Φ := sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a) with hΦ
  have hc := p1CMap10_continuous hβ C.L κ (a₁ := a) hη.continuous hη.read.avoid
    (p1cr_exp_lt_half' ha0 ha)
  have hw1 : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1
      (fun y => p1CMap10 C.L κ β a η (Sum.inl y)) y := fun y hy =>
    (p1cr_loc_comp_left (f := fun y => p1cgGl10 u β a (Sum.inl y)) (contMDiff_p1Mob_left κ)
      (p1cr_loc10 hη hβ ha0 ha hy)).contMDiffAt
  have hfar' : ∀ y : S2, Φ y = pt 2 ∨ r₀ ≤ ‖ψm (Φ y)‖ →
      p1CMap10 C.L κ β a η (Sum.inl y) ≠ p1Mob κ (-pt 2) := fun y hy h =>
    p1cr_gl_ne_at β a (W := p1cgW1 u) (hη.uA_ne hF hy) (p1Mob_injective κ h)
  have hnear : ∀ y : S2, Φ y ≠ pt 2 → ‖ψm (Φ y)‖ < r₁ →
      p1CMap10 C.L κ β a η (Sum.inl y) = p1Mob κ (p1cgCmp u 0 (Φ y)) := fun y hy hr => by
    change p1Mob κ (p1NGl β a (p1cgW1 u) (p1cgSc a y)) = _
    rw [p1NGl_of_near hβ ha0 ha _ hr₁ (z := p1cgSc a y) hy hr]
    rfl
  refine p1cr_area_inl_pos (Φ := Φ) (p1cr_scale_holo a) (p1cgSc_pt2 a) hC hF
    (fun y hy => hη.uA_c1 hy) hε hLθ h0 h01 h12 hth hc hw1 ?_ hnear hfar' x
  refine hη.decay (contMDiff_p1Mob_left κ) (vb := (1, false)) p1cr_endPt_B' _
    (hc.comp continuous_inl) hw1 (fun z hz => ?_)
    (p1cr_mem_of_ne κ (hfar' (pt 2) (Or.inl (p1cgSc_pt2 a))))
  have h1 : ‖nodeU_chart (nodeU_chart.symm z)‖ ≤ 1 := by rw [nodeSa_chi_chi_symm]; exact hz.le
  change p1Mob κ (p1cgGl10 u β a (Sum.inl (nodeU_chart.symm z))) = _
  rw [p1cg10_inner u hβ ha0 ha (nodeSa_chi_symm_ne z) h1 (hη.read.ghost 1 (by decide) _).1,
    ← p1cr_sgnHol_false_symm]
  rfl

include hη hfar hβ ha0 ha in
/-- **Type `10` satisfies `P1NArea0`**: area `> 0` on the first sphere, `0` on the second. -/
theorem p1cr_area10 : P1NArea0 (p1CMap10 C.L κ β a η) where
  main y := p1cr_area10_main hη hfar hβ κ ha0 ha y
  ghost y := (p1cr_area10_ghost hη hβ κ ha0 ha y).ge

include hη hfar hβ ha0 ha in
/-- **Type `01` satisfies `P1NArea0`**: area `> 0` on the first sphere, `0` on the second. -/
theorem p1cr_area01 : P1NArea0 (p1CMap01 C.L κ β a η) where
  main y := p1cr_area01_main hη hfar hβ κ y
  ghost y := (p1cr_area01_ghost hη hβ κ ha0 ha y).ge

end Two

/-! ## 4. Type `11` -/

section Eleven

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (hη : P1crSmall C η)
  (hfar : P1crFar C.L η) {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3) {a₁ a₂ : ℂ}
  (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2)

/-- Away from the second neck: `‖ψ(M_{c₁} y)‖ < 2` gives `e^{-πR₂} ≤ ‖χ(y)‖`. -/
lemma p1cr_far_of_psi (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) {y : S2} (hy2 : p1cgSc a₁ y ≠ pt 2) (hr : ‖ψm (p1cgSc a₁ y)‖ < 2) :
    y = -pt 2 ∨ Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart y‖ := by
  by_cases hy : y = -pt 2
  · exact Or.inl hy
  · right
    have hn := p1ngA_norm_mul hy2 (p1cgSc_ne a₁ hy)
    rw [p1ng_norm_phi (p1cgSc_ne a₁ hy), p1cgSc_chi_apply a₁ hy, norm_mul] at hn
    have hc := nodeSa_norm_c_lt ha0₁ ha₁
    have hc0 : 0 ≤ ‖nodeSa_c a₁‖ := norm_nonneg _
    have hχ0 : 0 ≤ ‖nodeU_chart y‖ := norm_nonneg _
    have hψ0 : 0 ≤ ‖ψm (p1cgSc a₁ y)‖ := norm_nonneg _
    have he := p1cg_exp_lt_one ha0₂ ha₂
    have h1 : 1 < ‖nodeSa_c a₁‖ * ‖nodeU_chart y‖ := by
      by_contra hcon
      push Not at hcon
      nlinarith
    nlinarith

include hη hfar hβ ha0₁ ha₁ ha0₂ ha₂ in
/-- **The area of type `11` on `S_a` is `> 0`**, for every `0 < |a| < 1/2`. -/
theorem p1cr_area11_pos {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (x : S2) :
    0 < (nodeSa_surf a ha0 ha).area omS2 (p1CMap11 C.L κ β a₁ a₂ η) x := by
  obtain ⟨θ, r₀, r₁, r₂, Lθ, ε, hC, hF, hε, hLθ, h0, h01, h12, hr₁, hth⟩ := hfar
  set u := ntExp ntCentre3 C.L η with hu
  set Φ := sdlJ_scale (nodeSa_c a₁) (nodeSa_c_ne_zero a₁) with hΦ
  have hw1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1CMap11 C.L κ β a₁ a₂ η) := fun y =>
    (p1cr_loc_comp_left (f := p1cgGl11 u β a₁ a₂) (contMDiff_p1Mob_left κ)
      (p1cr_loc11 hη hβ ha0₁ ha₁ ha0₂ ha₂ y)).contMDiffAt
  have hfar' : ∀ y : S2, Φ y = pt 2 ∨ r₀ ≤ ‖ψm (Φ y)‖ →
      p1CMap11 C.L κ β a₁ a₂ η y ≠ p1Mob κ (-pt 2) := fun y hy h =>
    p1cr_gl_ne_at β a₂ (W := p1cgGl10 u β a₁)
      (p1cr_gl_ne_at β a₁ (W := p1cgW1 u) (hη.uA_ne hF hy)) (p1Mob_injective κ h)
  have hnear : ∀ y : S2, Φ y ≠ pt 2 → ‖ψm (Φ y)‖ < r₁ →
      p1CMap11 C.L κ β a₁ a₂ η y = p1Mob κ (p1cgCmp u 0 (Φ y)) := fun y hy hr => by
    change p1Mob κ (p1cgGl11 u β a₁ a₂ y) = _
    rw [p1cg11_eq_10 u hβ (p1cr_far_of_psi ha0₁ ha₁ ha0₂ ha₂ hy (lt_of_lt_of_le hr hr₁))]
    change p1Mob κ (p1NGl β a₁ (p1cgW1 u) (p1cgSc a₁ y)) = _
    rw [p1NGl_of_near hβ ha0₁ ha₁ _ hr₁ (z := p1cgSc a₁ y) hy hr]
    rfl
  exact p1cr_area_sph_pos (Φ := Φ) (p1cr_scale_holo a₁) (p1cgSc_pt2 a₁) hC hF
    (fun y hy => hη.uA_c1 hy) hε hLθ h0 h01 h12 hth ha0 ha hw1 hnear hfar' x

include hη hfar hβ ha0₁ ha₁ ha0₂ ha₂ in
/-- **Type `11` satisfies `P1NAreaSa`**, for every `0 < |a| < 1/2`. -/
theorem p1cr_area11 {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    P1NAreaSa a ha0 ha (p1CMap11 C.L κ β a₁ a₂ η) := fun x =>
  (p1cr_area11_pos hη hfar hβ κ ha0₁ ha₁ ha0₂ ha₂ ha0 ha x).le

end Eleven

end GWMemoir
