import GWMemoir.P1BunC1
import GWMemoir.P1BunG12

/-!
# The strong bundle and the Cauchy–Riemann section on the charts `T_j` at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 (the strong bundle
and the filled Cauchy–Riemann section over a chart, Propositions 4.7, 4.23, 4.25, Theorem 4.6,
pp. 101–121) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the charts `T_j` of the family
`P1GData2` (`GWMemoir.P1Glob2Data`).

The chart `T_j` lives on `O_T = p1t1O C β Λ₀ κ₀ r ρ ⊂ (ℂ × ℂ^1) ⊕ E_c`, `C = D.CT` a tree chart on
`sphTree2`: the points `(λ, a, η)` with `κ₀ + λ ∈ Λ₀` (the cross ratio of the ghost bubble),
`(a, η)` in the splicing core, `‖a‖ < min(a₁, ρ)`, `‖η‖ < r`.  The parameter `λ` does not enter
the object's map; the section is `(λ, a, η) ↦ f′(a, η)` with `f′ = ntFillG C hcap e` the filled
section of the tree chart (`GWMemoir.P1BunN4`).

## The tree chart, any `Λ₀`

* `p1bc_ntSpA1_lt_ntA0`: `ntSpA1 C < ntA0 C` on every tree chart (strict form of
  `GWMemoir.p1gb9_ntSpA1_le_ntA0`), so the family `p1bcTFam` (`(λ, a) ↦ ρ_{χ(a)}`,
  `GWMemoir.P1BunC1`) is `ρ_a` over the whole domain of the base retraction;
* `p1bcT_mem_iff`: `O_T` is the core of the splicing `p1bcTSpl` (`(λ, a) ↦ π_a`) cut to
  `‖η‖ < r`; `p1bcTDB`: the base retraction onto `O_T`, for `Λ₀` within distance `1` of `κ₀`;
* **`p1bcT_props`**: `P1NCProps` for `f′ ∘ pr` on `{κ₀ + λ ∈ Λ₀} × U₀` with the index `n + 2`,
  from the conclusions of step 7 for `f′` with the index `n` (`PFCore.p1trc_addTrivial`);
* **`p1bcT_hgK`**, **`p1bcT_prop_4_7`**, **`p1bcT_point`**, **`p1bcT_idx`**: the fibre condition,
  Proposition 4.7, `P1BgPoint` and the index `n + 2` of the linearizations at every smooth point
  of `O_T`.

## The charts `T_j` of a family

`P1GBTFit D`: `D.CT.L = p1NLoc`, `D.CT.s = 2`, the radii `rT j ≤ ntIdxRad`, `Λ_j` within
distance `1` of `κ_j`; step 7 for `f′` with the index `4` follows (`P1GBTFit.hmain`, from
`GWMemoir.nt_mainG`).  Then:

* `p1bcTData`, `p1bcTB`, `p1bcTg`: the bundle data (fibre `ρ_a(F_c)` over `(λ, a, η)`) and the
  section on `T_j`;
* **`p1bcT_h47`**, **`p1bcT_hch`**, **`p1bcT_hfi`**: the fields `h47T`, `hchT`, `hfiT` of
  `P1GBNodalTC` (Proposition 4.7, `ChartProps` at every smooth point, the filling index `6`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The radii -/

/-- **`glSmall` decreases strictly** for `|y| ≥ 8`. -/
theorem p1bc_glSmall_lt {x y : ℝ} (hy : 8 ≤ |y|) (hxy : |x| < |y|) : glSmall y < glSmall x := by
  unfold glSmall
  have he := Real.exp_pos 1
  have hpx : 0 < Real.log (|x| + Real.exp 1 + 1) :=
    Real.log_pos (by linarith [abs_nonneg x])
  have hpy : 0 < Real.log (|y| + Real.exp 1 + 1) :=
    Real.log_pos (by linarith [abs_nonneg y])
  refine lt_min ?_ ?_ <;> refine (min_le_right _ _).trans_lt ?_
  · have h2 : 2 < Real.log (|y| + Real.exp 1 + 1) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have h22 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h9 := Real.exp_one_lt_d9
      rw [h22]; nlinarith
    calc (Real.log (|y| + Real.exp 1 + 1))⁻¹ < 2⁻¹ :=
          (inv_lt_inv₀ hpy (by norm_num)).2 h2
      _ = 1 / 2 := by norm_num
  · exact (inv_lt_inv₀ hpy hpx).2 (Real.log_lt_log (by linarith [abs_nonneg x]) (by linarith))

section Radii

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **`ntSpA1 C < r⁽ʲ⁾`** at every node. -/
theorem p1bc_ntSpA1_lt_r (j : Fin T.k) : ntSpA1 C < (ntFiMod C j).r := by
  rw [p1gb9_ntFiMod_r, ntSpA1, ntSpSig]
  have hs : 0 ≤ ∑ i, |C.A.s0 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF := abs_nonneg (ntSpFar C)
  have hy0 : (0 : ℝ) ≤ 2 * (|ntSpFar C| + ∑ i, |C.A.s0 i| + 1) + 6 := by linarith
  refine p1bc_glSmall_lt ?_ ?_
  · rw [abs_of_nonneg hy0]; linarith
  · rw [abs_of_nonneg hy0]
    refine (abs_lt.2 ⟨?_, ?_⟩)
    · linarith [neg_abs_le (ntSpFar C)]
    · linarith [le_abs_self (ntSpFar C)]

/-- **`ntSpA1 C < ntA0 C`** on every tree chart. -/
theorem p1bc_ntSpA1_lt_ntA0 : ntSpA1 C < ntA0 C := by
  refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
  rcases Finset.mem_insert.1 hy with h | h
  · rw [h]; exact (ntSpA1_le_half C).trans_lt (by norm_num)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact p1bc_ntSpA1_lt_r C j

end Radii

/-! ## 2. The base of the chart at `D₁₂₃` -/

section TBase

variable (C : NTChart sphTree2 ntCentre2)

/-- The gluing parameters of `O_T`: `‖a‖ < a₁` and `‖a‖ < ρ`. -/
def p1bcW (ρ : ℝ) : Set (Fin sphTree2.k → ℂ) := {a | ‖a‖ < ntSpA1 C ∧ ‖a‖ < ρ}

lemma p1bcW_isOpen (ρ : ℝ) : IsOpen (p1bcW C ρ) :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_norm continuous_const)

lemma p1bcW_sub (ρ : ℝ) : p1bcW C ρ ⊆ (p1b3Spl C).V := fun a ha => by
  change ‖a‖ < p1b3A C
  rw [p1gb9_p1b3A_eq]; exact ha.1

lemma p1bcW_le (ρ : ℝ) : ∀ a ∈ p1bcW C ρ, ‖a‖ ≤ ntSpA1 C := fun _ ha => ha.1.le

variable {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) (κ₀ : ℂ) (ρ : ℝ)

/-- **The splicing `(λ, a) ↦ π_a` of the chart at `D₁₂₃`.** -/
abbrev p1bcTSpl : ScSplicing (ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) (ntEuSc C) univ :=
  p1bcSpl (p1b3Spl C) hΛ κ₀ (p1bcW_isOpen C ρ) (p1bcW_sub C ρ)

/-- **`O_T` is the core of `p1bcTSpl` cut to `‖η‖ < r`.** -/
theorem p1bcT_mem_iff (r : ℝ) (z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :
    z ∈ p1t1O C isCutoff_stdCutoff Λ₀ κ₀ r ρ ↔ z ∈ (p1bcTSpl C hΛ κ₀ ρ).core ∧ ‖z.2‖ < r := by
  constructor
  · intro hz
    obtain ⟨⟨hκ, hO, -⟩, hρ⟩ := hz
    obtain ⟨ha, hp, hr⟩ := (ntO_mem_iff C isCutoff_stdCutoff).1 hO
    exact ⟨(p1bcSpl_mem_core _ _ _ _ _).2 ⟨hκ, ⟨ha, hρ⟩, hp⟩, hr⟩
  · rintro ⟨hc, hr⟩
    obtain ⟨hκ, ⟨ha, hρ⟩, hp⟩ := (p1bcSpl_mem_core _ _ _ _ _).1 hc
    exact ⟨⟨hκ, (ntO_mem_iff C isCutoff_stdCutoff).2 ⟨ha, hp, hr⟩, ha⟩, hρ⟩

/-- **The family `(λ, a) ↦ ρ_{χ(a)}` of radius `1`** on the chart at `D₁₂₃`. -/
abbrev p1bcTFam : P1FibFam (ℂ × (Fin sphTree2.k → ℂ)) :=
  p1bcFam ℂ (p1b3Fam C) (ntSpA1_pos C) (p1bc_ntSpA1_lt_ntA0 C) one_pos

variable {κ₀}

include hΛ in
/-- The parameters of the splicing have norm `< 1`, for `Λ₀` within distance `1` of `κ₀`. -/
lemma p1bcT_hSr (hΛb : ∀ κ ∈ Λ₀, ‖κ - κ₀‖ < 1) :
    ∀ q, q ∈ (p1bcTSpl C hΛ κ₀ ρ).V → ‖q‖ < (p1bcTFam C).r := by
  rintro q ⟨hq1, hq2⟩
  change max ‖q.1‖ ‖q.2‖ < 1
  refine max_lt ?_ ?_
  · have h := hΛb _ hq1
    rwa [add_sub_cancel_left] at h
  · exact hq2.1.trans_le ((ntSpA1_le_half C).trans (by norm_num))

variable (hcap : NTNodeDiscs ntCentre2) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap)
  (hΛb : ∀ κ ∈ Λ₀, ‖κ - κ₀‖ < 1)

/-- **The base retraction onto `O_T`**: `(λ, a, η) ↦ (λ, a, π_a η)` on
`{κ₀ + λ ∈ Λ₀, ‖a‖ < min(a₁, ρ), ‖π_a η‖ < r, ‖η‖ < ntIdxRad}`. -/
abbrev p1bcTDB : P1BgBase (p1t1O C isCutoff_stdCutoff Λ₀ κ₀ r ρ) (p1bcTFam C) :=
  p1b3Base (Φ := p1bcTFam C) hrR (p1bcT_mem_iff C hΛ κ₀ ρ r) (p1bcT_hSr C hΛ ρ hΛb)

/-- The domain of `p1bcTDB` lies in `{κ₀ + λ ∈ Λ₀} × U₀`, `U₀` the domain of step 7. -/
lemma p1bcT_U_sub : (p1bcTDB C hΛ ρ hcap hrR hΛb).r.U ⊆
    p1trcDom Λ₀ κ₀ (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
      {x | ‖x‖ < ntIdxRad C hcap}) := fun _ hy =>
  ⟨hy.1.1, p1b3_U_sub C hcap hrR (p1bc_U_sub (O := p1b3O C r) hrR (fun _ => Iff.rfl)
    (p1b3_hSr C) (p1bcT_mem_iff C hΛ κ₀ ρ r) (p1bcT_hSr C hΛ ρ hΛb) hy)⟩

end TBase

/-! ## 3. The section on `O_T` -/

section TSec

variable (C : NTChart sphTree2 ntCentre2) {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) {κ₀ : ℂ} (hκ : κ₀ ∈ Λ₀)
  (ρ : ℝ) (hcap : NTNodeDiscs ntCentre2) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap)
  (hΛb : ∀ κ ∈ Λ₀, ‖κ - κ₀‖ < 1)
  (e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0)

/-- **The Cauchy–Riemann section on `O_T`**: `(λ, a, η) ↦ f′(a, η)`. -/
def p1bcTG : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0 → (p1bcTFam C).X 0 :=
  ntFillG C hcap e ∘ parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc C) 0

variable {e}

include hΛ hκ in
/-- **`P1NCProps` for `f′ ∘ pr` with the index `n + 2`** on `{κ₀ + λ ∈ Λ₀} × U₀`. -/
theorem p1bcT_props {n : ℤ} {dk dK : ℕ} (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    P1NCProps (p1trcDom Λ₀ κ₀ (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
        {x | ‖x‖ < ntIdxRad C hcap})) (p1bcTG C hcap e)
      (parA (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) (parH (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C))
      (n + 2) := by
  obtain ⟨-, ⟨hgs, h47, h423, h425, -, hidx⟩, -⟩ := hmain
  have hcore : PFCore (Fin sphTree2.k → ℂ) (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
      {x | ‖x‖ < ntIdxRad C hcap}) (ntFillG C hcap e) n :=
    ⟨hgs, h47, h423, h425, 0, ntFin_zero_mem_lvl C hcap,
      (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one,
      (hidx 0 (ntFin_zero_mem_lvl C hcap)
        (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one).2⟩
  have h := (hcore.p1trc_addTrivial (ntFin_isOpen C hcap) (ntFin_zero_mem C hcap) hΛ hκ).props
    (p1trcDom_isOpen (ntFin_isOpen C hcap) hΛ) (p1trcDom_zero_mem hκ (ntFin_zero_mem C hcap))
  rw [Complex.finrank_real_complex] at h
  exact h

variable (hb : NTCapBall C (ntPtdRad C hcap)) (hDe : NTDeNear C e 1)

include hΛ hrR hb hDe in
/-- **The section lies in the fibres over `O_T`.** -/
theorem p1bcT_hgK : ∀ x ∈ p1t1O C isCutoff_stdCutoff Λ₀ κ₀ r ρ,
    (p1bcTFam C).P x.1 0 (p1bcTG C hcap e x) = p1bcTG C hcap e x :=
  p1bc_hgK (fun _ => Iff.rfl) (p1bcW_le C ρ) (p1bcT_mem_iff C hΛ κ₀ ρ r)
    (p1b3_hgK C (p1b4_inFib C hcap hb hDe hrR))

include hκ in
/-- **Proposition 4.7 for the section** on the domain of `p1bcTDB`. -/
theorem p1bcT_prop_4_7 {n : ℤ} {dk dK : ℕ}
    (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    Prop_4_7 (p1bcTDB C hΛ ρ hcap hrR hΛb).r.U (p1bcTG C hcap e) :=
  (p1bcT_props C hΛ hκ hcap hmain).choose_spec.1.of_subset
    (p1bcTDB C hΛ ρ hcap hrR hΛb).r.isScDomain (p1bcT_U_sub C hΛ ρ hcap hrR hΛb)

include hκ hb hDe in
/-- **`P1BgPoint` for the section** at every smooth point of `O_T`. -/
theorem p1bcT_point (he : ∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth)
    {n : ℤ} {dk dK : ℕ} (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    ∀ y ∈ p1t1O C isCutoff_stdCutoff Λ₀ κ₀ r ρ,
      y ∈ (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)).smooth →
      P1BgPoint (p1bcTDB C hΛ ρ hcap hrR hΛb) (p1bcTG C hcap e) y := by
  have hP := p1bcT_props C hΛ hκ hcap hmain
  have hsub := p1bcT_U_sub C hΛ ρ hcap hrR hΛb
  have hg' : IsScSmooth (p1bcTDB C hΛ ρ hcap hrR hΛb).r.U (p1bcTG C hcap e) :=
    hP.choose.of_subset (p1bcTDB C hΛ ρ hcap hrR hΛb).r.isScDomain hsub
  have hcoord : ∀ y ∈ p1t1O C isCutoff_stdCutoff Λ₀ κ₀ r ρ,
      y ∈ (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)).smooth →
      P1B3Coord (p1bcTFam C) (p1bcTDB C hΛ ρ hcap hrR hΛb).r.U (p1bcTG C hcap e) y := by
    intro y hyO hys
    have hyU : y ∈ (p1bcTDB C hΛ ρ hcap hrR hΛb).r.U := by
      have : y ∈ (p1bcTDB C hΛ ρ hcap hrR hΛb).r.retract := by
        rw [(p1bcTDB C hΛ ρ hcap hrR hΛb).retract_eq]; exact hyO
      exact (p1bcTDB C hΛ ρ hcap hrR hΛb).r.retract_subset this
    exact p1b4_coord_pp (S := fun q : ℂ × (Fin sphTree2.k → ℂ) => ntS C q.2)
      (c := fun q : ℂ × (Fin sphTree2.k → ℂ) => ntc C e q.2 - ntEAnti C e q.2)
      (ntPtd_lacLvl_N C hcap)
      (fun q => (ntFib C).smooth.sub_mem (ntc_smooth C he q.2) (ntEAnti_smooth C he q.2))
      (by funext p; simp only [p1bcTG, ntFillG_eq]; rfl)
      (p1trcDom_isOpen (ntFin_isOpen C hcap) hΛ) (p1bcTDB C hΛ ρ hcap hrR hΛb).isOpen hsub hP
      hyU hys
  have hin := p1bc_inputs hrR (fun _ => Iff.rfl) (p1b3_hSr C) (p1bcW_le C ρ)
    (p1bcT_mem_iff C hΛ κ₀ ρ r) (p1bcT_hSr C hΛ ρ hΛb) (p1b3Spl_proj_zero C)
    (p1b3_h47 C hrR hmain).1
    (p1b4_inputs C hcap hrR hb hDe (p1b4_tree_inputs C hcap hrR hb he hmain)) hcoord
  exact p1b3_point hrR (p1bcT_mem_iff C hΛ κ₀ ρ r) (p1bcT_hSr C hΛ ρ hΛb)
    (p1b3Spl_proj_zero C) hg' hin

include hκ in
/-- **The linearization of the translate of the section is Fredholm of index `n + 2`** at every
smooth point of `O_T`. -/
theorem p1bcT_idx {n : ℤ} {dk dK : ℕ} (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    ∀ y ∈ p1t1O C isCutoff_stdCutoff Λ₀ κ₀ r ρ,
      y ∈ (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)).smooth →
      (scDeriv ((fun v => v + y) ⁻¹' (p1bcTDB C hΛ ρ hcap hrR hΛb).r.U)
          (fun v => p1bcTG C hcap e (v + y)) 0).IsFredholm ∧
        fredholmIndex (scDeriv ((fun v => v + y) ⁻¹' (p1bcTDB C hΛ ρ hcap hrR hΛb).r.U)
          (fun v => p1bcTG C hcap e (v + y)) 0) = n + 2 := by
  intro y hyO he
  obtain ⟨hgs, -, -, -, -, hidx⟩ := p1bcT_props C hΛ hκ hcap hmain
  set U := (p1bcTDB C hΛ ρ hcap hrR hΛb).r.U with hUdef
  have hU : IsOpen U := (p1bcTDB C hΛ ρ hcap hrR hΛb).isOpen
  have hU₀ := p1trcDom_isOpen (κ₀ := κ₀) (ntFin_isOpen C hcap) hΛ
  have hsub := p1bcT_U_sub C hΛ ρ hcap hrR hΛb
  have hg : IsScSmooth U (p1bcTG C hcap e) :=
    hgs.of_subset (p1bcTDB C hΛ ρ hcap hrR hΛb).r.isScDomain hsub
  have hgt : IsScSmooth ((fun v => v + y) ⁻¹' U) fun v => p1bcTG C hcap e (v + y) :=
    p1b4_isScSmooth_transl hU he hg
  have hyU : y ∈ U := by
    have : y ∈ (p1bcTDB C hΛ ρ hcap hrR hΛb).r.retract := by
      rw [(p1bcTDB C hΛ ρ hcap hrR hΛb).retract_eq]; exact hyO
    exact (p1bcTDB C hΛ ρ hcap hrR hΛb).r.retract_subset this
  have hx0 : (0 : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 1) ∈
      (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)).lvlSet ((fun v => v + y) ⁻¹' U) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]
    change 0 + y ∈ U
    rw [zero_add]; exact hyU
  have e1 := p1b4_scDeriv_transl hU₀ hU hsub he hgs.isSc1 hgt.isSc1 hx0
  have hyPP := p1b4_mem_transl hsub he hx0
  have hys := ncMap_smoothLvl_add he
    (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)).zero_mem_smoothLvl_one
  obtain ⟨hT, hTi⟩ := hidx _ hyPP hys
  have key : scDeriv ((fun v => v + y) ⁻¹' U) (fun v => p1bcTG C hcap e (v + y)) 0 =
      (derivOpAt hgs hyPP hys) 0 := by
    rw [e1, derivOpAt_zero hgs hyPP hys]
  rw [key]
  exact ⟨(isScFredholm_iff.1 hT).1, hTi⟩

end TSec

/-! ## 4. The charts `T_j` of a family -/

/-- **The data of a family at `D₁₂₃` fitting the construction**: the chart `D.CT` has the local
addition `p1NLoc` and `s = 2` marked points, the radii `rT j` are at most `ntIdxRad`, and the
parameter sets `Λ_j` lie within distance `1` of `κ_j`. -/
structure P1GBTFit {nN nT nC : ℕ} (D : P1GData2 nN nT nC) : Prop where
  hL : D.CT.L = p1NLoc
  hs : D.CT.s = 2
  hrT : ∀ j, D.rT j ≤ ntIdxRad D.CT ntNodeDiscs_centre2
  hΛ : ∀ j, ∀ κ ∈ D.ΛT j, ‖κ - D.κT j‖ < 1

/-- **Step 7 for `f′` on `D.CT` with the index `4`** at every smooth point `e`
(`GWMemoir.nt_mainG`). -/
theorem P1GBTFit.hmain {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBTFit D)
    {e : Fin sphTree2.k → (sectionSc D.CT.A D.CT.δ D.CT.h0 D.CT.hmono (ntPart_secDense D.CT)) 0}
    (he : ∀ j, e j ∈ (sectionSc D.CT.A D.CT.δ D.CT.h0 D.CT.hmono (ntPart_secDense D.CT)).smooth) :
    NTFinMainOf D.CT ntNodeDiscs_centre2 (ntFillG D.CT ntNodeDiscs_centre2 e) 4 4 2 := by
  have hend : sphTree2.endPt (0, true) ∈ sphTree2.X.nodalPts :=
    (nt_endPt_nodal_iff sphTree2 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  have h := nt_mainG (C := D.CT) (hcap := ntNodeDiscs_centre2) F.hL (by rw [F.hs]; norm_num)
    hend he
  refine h.congr ?_ ?_ ?_ <;> rw [F.hs] <;> rfl

section T

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (j : Fin nT)

set_option hygiene false in
local notation "OT" => p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j)
set_option hygiene false in
local notation "HO" => p1t1_isScRetract D.CT isCutoff_stdCutoff (D.hΛo j) (D.κT j) (D.rT j)
  (D.ρT j)
set_option hygiene false in
local notation "O0" => p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos (D.hρT j)
set_option hygiene false in
local notation "ΨT" => (p1gbΨ D In h322 (.T j)).toUniformizer
set_option hygiene false in
local notation "ΦT" => p1bcTFam D.CT
set_option hygiene false in
local notation "ET" => ntEuSc D.CT

/-- The base retraction of `T_j`. -/
abbrev p1bcTDBj : P1BgBase OT (ΦT) :=
  p1bcTDB D.CT (D.hΛo j) (D.ρT j) ntNodeDiscs_centre2 (F.hrT j) (F.hΛ j)

/-- The section of `T_j` with `eⱼ = ntcE`. -/
abbrev p1bcTGj : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ET)) 0 → (ΦT).X 0 :=
  p1bcTG D.CT ntNodeDiscs_centre2 fun _ => ntcE D.CT

include F in
lemma p1bcT_capBall : NTCapBall D.CT (ntPtdRad D.CT ntNodeDiscs_centre2) :=
  ntCapBall_p1NLoc D.CT F.hL _

include F in
lemma p1bcT_hgKj : ∀ x ∈ OT, (ΦT).P x.1 0 (p1bcTGj x) = p1bcTGj x :=
  p1bcT_hgK D.CT (D.hΛo j) (D.ρT j) ntNodeDiscs_centre2 (F.hrT j) (p1bcT_capBall F)
    (ntDeNear_ntcE D.CT (ntCentreUp_two D.CT) 1)

lemma p1bcT_prop_4_7j : Prop_4_7 (p1bcTDBj F j).r.U p1bcTGj :=
  p1bcT_prop_4_7 D.CT (D.hΛo j) (D.hκT j) (D.ρT j) ntNodeDiscs_centre2 (F.hrT j) (F.hΛ j)
    (F.hmain fun _ => ntcE_smooth D.CT)

lemma p1bcT_pointj : ∀ y ∈ OT, y ∈ (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ET)).smooth →
    P1BgPoint (p1bcTDBj F j) p1bcTGj y :=
  p1bcT_point D.CT (D.hΛo j) (D.hκT j) (D.ρT j) ntNodeDiscs_centre2 (F.hrT j) (F.hΛ j)
    (p1bcT_capBall F) (ntDeNear_ntcE D.CT (ntCentreUp_two D.CT) 1)
    (fun _ => ntcE_smooth D.CT) (F.hmain fun _ => ntcE_smooth D.CT)

/-- The fibre `p⁻¹(x) ≃L P_{x₁}(X₀)` of the bundle of `T_j`. -/
def p1bcTFibCLE (x : ULift.{1} OT) :
    (p1bgP (O := OT) (ΦT) ⁻¹' {x}) ≃L[ℝ] p1bgFib (ΦT) x where
  toLinearEquiv := (p1bgFibEquiv (ΦT) x).linearEquiv ℝ
  continuous_toFun := (((continuous_snd.comp continuous_subtype_val).comp
    continuous_uliftDown).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_uliftUp.comp
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _

/-- **The fibres `L(x) = ρ_{x₁₂}(F_c)`** on `T_j`, with the trivial action. -/
def p1bcTRep : GwIsoBunRep (ΨT) (ULift.{1} ((ΦT).X 0)) where
  L q := p1fLU (ΦT) q.down.1.1
  isClosed_L _ := (p1f_isClosed_L (ΦT) _).preimage ContinuousLinearEquiv.ulift.continuous
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem _ _ _ h := h

/-- The trivial action of the group of `T_j` on the total space. -/
@[instance_reducible] def p1bcTAct : MulAction (ΨT).G (P1bgY (O := OT) (ΦT)) where
  smul _ k := k
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **The bundle data on `T_j`**: the strong bundle `p1bgBundle` over `p1t1Poly` with fibre
`ρ_a(F_c)` over `(λ, a, η)`. -/
def p1bcTB : GwIsoBunData (ΨT) (ULift.{1} ((ΦT).X 0)) where
  rep := p1bcTRep In h322 j
  K := P1bgY (O := OT) (ΦT)
  p := p1bgP (O := OT) (ΦT)
  addK q := p1bgFibAddCommGroup (O := OT) (ΦT) q
  modK q := p1bgFibModule (O := OT) (ΦT) q
  B := p1bgBundle (HO) (O0) (p1bcTDBj F j)
  actK := p1bcTAct In h322 j
  p_smul _ _ := rfl
  isStrongBundleMap_smul _ :=
    StrongBundle.IsStrongBundleMap.id (p1bgBundle (HO) (O0) (p1bcTDBj F j))
  fiber q := (p1bcTFibCLE j (show ULift.{1} OT from q)).trans (p1fUpCLE (ΦT) _)
  fiber_smul _ _ := rfl

/-- **The Cauchy–Riemann section on `T_j`** as values in the fibres. -/
def p1bcTg (x : (ΨT).O) : (p1bcTB F In h322 j).rep.L x :=
  ⟨ULift.up (p1bcTGj x.down.1), (p1f_mem_LU (ΦT)).2 (p1bcT_hgKj F j _ x.down.2)⟩

/-- **The section through the fibres is `p1bgSec`.** -/
theorem p1bcT_sec_eq :
    (fun z => (p1bcTB F In h322 j).lift z (p1bcTg F In h322 j z)) = p1bgSec (p1bcT_hgKj F j) := by
  funext z
  refine (p1bcTB F In h322 j).ext ((p1bcTB F In h322 j).p_lift z _) ?_
  rw [(p1bcTB F In h322 j).ι_lift]
  rfl

/-- **The field `h47T` of `P1GBNodalTC`**: Proposition 4.7 for the section on `T_j`. -/
theorem p1bcT_h47 :
    Prop_4_7_section (p1bcTB F In h322 j).B
      fun z => (p1bcTB F In h322 j).lift z (p1bcTg F In h322 j z) := by
  rw [p1bcT_sec_eq]
  exact p1bg_prop_4_7_section (HO) (O0) (p1bcTDBj F j) (p1bcT_hgKj F j) (p1bcT_prop_4_7j F j)

/-- **The field `hchT` of `P1GBNodalTC`**: `ChartProps` at every smooth point of `T_j`. -/
theorem p1bcT_hch :
    ∀ x ∈ (p1gbΨ D In h322 (.T j)).P.smoothSet,
      ChartProps (B := (p1bcTB F In h322 j).B)
        (fun z => (p1bcTB F In h322 j).lift z (p1bcTg F In h322 j z)) x := by
  intro x hx
  rw [p1bcT_sec_eq]
  exact p1bg_chartProps (HO) (O0) (p1bcTDBj F j) (p1bcT_hgKj F j) (p1bcT_prop_4_7j F j).1
    (p1bcT_pointj F j) x hx

/-- **The section over `T_j` is sc-Fredholm with tame germs.** -/
theorem p1bcT_fredholm :
    (p1bcTB F In h322 j).B.IsScFredholmSection
        (fun z => (p1bcTB F In h322 j).lift z (p1bcTg F In h322 j z)) ∧
      (p1bcTB F In h322 j).B.IsScFredholmSectionTame
        (fun z => (p1bcTB F In h322 j).lift z (p1bcTg F In h322 j z)) := by
  rw [p1bcT_sec_eq]
  exact p1bg_isScFredholmSectionTame (HO) (O0) (p1bcTDBj F j) (p1bcT_hgKj F j)
    (p1bcT_prop_4_7j F j) (p1bcT_pointj F j)

/-- **The field `hfiT` of `P1GBNodalTC`**: the filling index `6 = 4 + dim_ℝ ℂ` at every smooth
point of `T_j`. -/
theorem p1bcT_hfi :
    ∀ x ∈ (p1gbΨ D In h322 (.T j)).P.smoothSet,
      Index46FFillerIndex (p1bcTB F In h322 j).B
        (fun z => (p1bcTB F In h322 j).lift z (p1bcTg F In h322 j z)) x 6 := by
  intro x hx
  rw [p1bcT_sec_eq]
  exact p1gb12_fillerIndex (HO) (O0) (p1bcTDBj F j) (p1bcT_hgKj F j) (p1bcT_prop_4_7j F j).1
    (p1bcT_pointj F j)
    (p1bcT_idx D.CT (D.hΛo j) (D.hκT j) (D.ρT j) ntNodeDiscs_centre2 (F.hrT j) (F.hΛ j)
      (F.hmain fun _ => ntcE_smooth D.CT)) x hx

end T

end GWMemoir
