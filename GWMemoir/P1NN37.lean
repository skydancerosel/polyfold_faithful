import GWMemoir.P1NN36
import GWMemoir.P1NSmInv17

/-!
# Two ghost-bubble charts of one stratum: the formula section over `a = 0` is a section of `E_{u₀}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 and
Theorem 3.13 (the transitions between charts of the same type), for the ghost-bubble charts
`N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The formula section `η̃_x(y) = ex_{u₀ y}⁻¹(M_{c'}⁻¹ u_x(D y))` (`GWMemoir.p1nnTil`), `D = D_q`,
`q = ψ_z⁻¹(w)`, is continuous along `u₀` as soon as the point `T(y) = M_{c'}⁻¹ u_x(D(inl y))` is
never opposite to the centre `c(y)` of the chart of `ex_y` (`p1nn_til_isContSection`).  For small
`x`, `w` in the ball of a family `P1NNFam1` and margin `≥ 2m > 0`, this holds at every `y`
(`p1nn_til_margin`): where `χ(y) ≠ 0` (`χ = p1nnChiN`) the moved point `μ_q y` has height
`≤ h₁` and the margin is the margin of the data; where `χ(y) = 0`, `y` is the node or a point of
the far neck (`p1nn_chiN_zero_far`), and the readings of `GWMemoir.p1nn_readAt_small` put `T(y)`
in the chart at `e₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Continuity of `y ↦ ex_y⁻¹(T(y))` -/

section Cont

variable {T : S2 → S2}

/-- **`y ↦ Γ_{y → y₀} ex_y⁻¹(T(y))` is continuous at `y₀`**, for `T` continuous at `y₀` with
`1 + ⟪c(y₀), T(y₀)⟫ ≠ 0`. -/
theorem p1nn_contAt_locInv {y₀ : S2} (hT : ContinuousAt T y₀) (hmar : T y₀ ∈ p1NLocImg y₀) :
    ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) y y₀ y (p1NLocInv y (T y))) y₀ := by
  set ψ := extChartAt 𝓘(ℝ, E2) y₀
  have hψ : ContinuousAt ψ y₀ := continuousAt_extChartAt y₀
  have hl : lbq y₀ (ψ y₀) = y₀ := ψ.left_inv (mem_extChartAt_source y₀)
  have hCn : ContinuousAt (fun y => mmCn y₀ (ψ y)) y₀ :=
    (contDiffAt_mmCn y₀ (ψ y₀)).continuousAt.comp hψ
  have hQ : ContinuousAt (fun y => s2Inc y₀ (ψ y)) y₀ :=
    (contDiff_s2Inc y₀).continuous.continuousAt.comp hψ
  have hS1 : ContinuousAt (fun y => p1lS (mmCn y₀ (ψ y)) (s2Inc y₀ (ψ y))) y₀ :=
    ContinuousAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun y => (mmCn y₀ (ψ y), s2Inc y₀ (ψ y)))
      (contDiffAt_p1lS (q := (mmCn y₀ (ψ y₀), s2Inc y₀ (ψ y₀))) (mmCn_ne y₀ _)).continuousAt
      (hCn.prodMk hQ)
  have hM : 1 + inner ℝ (mmCn y₀ (ψ y₀)) ((T y₀ : S2) : E3) ≠ 0 := by
    have e : mmCn y₀ (ψ y₀) = p1lCen (y₀ : E3) := by
      change p1lCen (s2Inc y₀ (ψ y₀)) = _
      rw [s2Inc_eq, hl]
    rw [e]; exact hmar
  have hTc : ContinuousAt (fun y => ((T y : S2) : E3)) y₀ :=
    continuous_subtype_val.continuousAt.comp hT
  have hS2 : ContinuousAt (fun y => p1lS (mmCn y₀ (ψ y)) ((T y : S2) : E3)) y₀ :=
    ContinuousAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun y => (mmCn y₀ (ψ y), ((T y : S2) : E3)))
      (contDiffAt_p1lS (q := (mmCn y₀ (ψ y₀), ((T y₀ : S2) : E3))) hM).continuousAt
      (hCn.prodMk hTc)
  have hSD := contDiff_mmSD.continuous.continuousAt.comp (x := y₀)
    (hCn.prodMk (hS1.prodMk (hS2.sub hS1)))
  have hL := ((contDiff_lbM y₀).continuous.continuousAt.comp hψ).clm_apply hSD
  refine hL.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₀] with y hy
  have hly : lbq y₀ (ψ y) = y := ψ.left_inv hy
  have e := p1ne_tcc_locInv y₀ (ψ y) (T y)
  rw [hly] at e
  rw [e]
  rfl

end Cont

/-! ## 2. Where `χ = 0`: the node and the far neck -/

section Far

/-- **Where `χ(y) = 0`** (`χ = p1nnChiN`), `y` is the node `e₂` or a point `σ(p)` of the neck at
`inl e₂` with `p₁ > 5/2`. -/
lemma p1nn_chiN_zero_far {y : S2} (hy : p1nnChiN y = 0) :
    y = pt 2 ∨ ∃ p : ℝ × ℝ, 5 / 2 < p.1 ∧ (Sum.inl y : S22) = twoSpheres.polar holChartInl p := by
  have hht : p1nnHs (5 / 2) < p1nsHt y := by
    by_contra h
    have h1 : p1nsCut (p1nnHs (5 / 2)) (p1nnHs (21 / 8)) y = 0 :=
      p1nsCut_eq_zero p1nnChiN_lohi (not_lt.1 h)
    have : p1nnChiN y = 1 := by
      change 1 - p1nsCut (p1nnHs (5 / 2)) (p1nnHs (21 / 8)) y = 1
      rw [h1, sub_zero]
    rw [this] at hy
    exact one_ne_zero hy
  have hyn : y ≠ -pt 2 := by
    intro e
    rw [e, p1nsHt_neg_two] at hht
    linarith [p1nn_le_Hs52]
  set ζ := nodeU_chart y with hζ
  have hyζ : nodeU_chart.symm ζ = y := nodeSa_chi_symm_chi hyn
  by_cases hz : ζ = 0
  · left
    rw [← hyζ, hz, nodeSa_chi_symm_zero]
  right
  set e := Real.exp (-2 * Real.pi * (5 / 2)) with he
  have hlt : ‖ζ‖ < e := by
    refine p1nn_lt_of_ht_frac_lt (Real.exp_pos _).le ?_
    have h1 := hht
    rw [← hyζ, p1nsHt_symm] at h1
    rw [p1nnHs] at h1
    exact h1
  obtain ⟨p, hp, hp1⟩ := exists_expPolar_eq hz
  refine ⟨p, ?_, ?_⟩
  · rw [hp1]
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hz
    have hlog : Real.log ‖ζ‖ < -2 * Real.pi * (5 / 2) := by
      rw [← Real.log_exp (-2 * Real.pi * (5 / 2))]
      exact Real.log_lt_log hn hlt
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [p1nn_polar_inl, hp, hyζ]

end Far

/-! ## 3. The margin at every point -/

section Margin

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- A point in the chart at `e₂` is not opposite to `e₂`. -/
lemma p1nn_one_add_inner_ne {v : S2} (hv : v ∈ (φ₂).source) :
    1 + inner ℝ ((pt 2 : S2) : E3) (v : E3) ≠ 0 := by
  intro h
  have hv' : v ≠ -pt 2 := by
    rw [extChartAt_source] at hv
    change v ∈ (stereographic' 2 (-(pt 2 : S2))).source at hv
    rw [stereographic'_source] at hv
    exact hv
  apply hv'
  have h1 : ‖(v : E3) + ((pt 2 : S2) : E3)‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, real_inner_comm]
    linarith
  have h2 : (v : E3) + ((pt 2 : S2) : E3) = 0 := by
    rwa [sq_eq_zero_iff, norm_eq_zero] at h1
  apply Subtype.ext
  change (v : E3) = -((pt 2 : S2) : E3)
  exact eq_neg_of_add_eq_zero_left h2

include hA in
/-- **The margin of the formula section at every point**: there is `r > 0` such that for
`‖x‖ < r`, `g = M_{c'}⁻¹ ∘ M_c` sending the disc `|φ| < 1` into the domain of `φ`, `w` in the
ball of a family `P1NNFam1`, and margin `≥ 2m > 0` at `(ι⁻¹ w, x)`, the point
`T(y) = M_{c'}⁻¹ u_x(D(inl y))`, `D = D_q`, `q = ψ_z⁻¹(w)`, is not opposite to `c(y)`, for
every `y`. -/
theorem p1nn_til_margin (s : Fin 3) (hs : ∀ j, A.s0 j = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      ∀ {c c' : p1Conf3},
        (∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source) →
      ∀ {z : S2} {κ₀ : E2} {ρ : ℝ} {Λ dd : ℂ × E2 → ℂ},
        (∀ p, ‖Λ p - 1‖ ≤ 1 / 8) → P1NNFam1 z κ₀ ρ Λ dd →
      ∀ {w : E2}, w ∈ ball κ₀ ρ → ∀ {m : ℝ}, 0 < m →
        (∀ y : S2, 2 * m ≤ p1nnIP (p1nnQc z) (p1MobInv c' ∘ p1Mob c)
          (t4zlR.symm w, y,
            p1nnAq hA δ h0 hmono hD (p1nnQc z) ((t4zlR.symm w : ℂ), x) y,
            p1nnZq hA δ h0 hmono hD (p1nnQc z) p1nnPhiB ((t4zlR.symm w : ℂ), x) y)) →
      ∀ (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm w ≠ pt 0)
        (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm w ≠ pt 2) (y : S2),
        p1MobInv c' (p1nnU0 c x
          ((p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm w) hq0 hq2).φ (Sum.inl y))) ∈
          p1NLocImg y := by
  obtain ⟨jl, hjl⟩ := A.exists_node_inl
  obtain ⟨r, hr, hR⟩ := p1nn_readAt_small hA δ h0 hmono hD hjl (hs jl)
  refine ⟨r, hr, fun x hx c c' hg z κ₀ ρ Λ dd hΛb hF w hw m hm hmar hq0 hq2 y => ?_⟩
  set q := (extChartAt 𝓘(ℝ, E2) z).symm w with hqdef
  set Dm := (p1nnDom s q hq0 hq2).φ with hDmdef
  obtain ⟨hU', -, hΛ1, -⟩ := hF ((0 : ℂ), w) hw
  have hne := p1nn_chU_ne hU'
  by_cases hχ : p1nnChiN y = 0
  · -- the node and the far neck: the readings
    obtain ⟨hDsh, hnode⟩ := p1nn_far_dom_shift s hΛb hF hw hq0 hq2
    obtain ⟨hfar, hn⟩ := hR x hx hg 0 hDsh hnode
    have key : ∀ yy : S22, P1NNReadAt (p1nnGExt (p1MobInv c' ∘ p1Mob c) 0) 0
        (p1MobInv c' ∘ p1Mob c) Dm (p1NEta hA δ h0 hmono hD x) yy → p1NFold yy = y →
        p1MobInv c' (p1nnU0 c x (Dm yy)) ∈ p1NLocImg y := by
      intro yy hyy hfy
      obtain ⟨h1, h2, -, -, h5, -⟩ := hyy
      rw [hfy] at h1 h2
      change 1 + inner ℝ (p1lCen (y : E3)) ((p1MobInv c' (p1nnU0 c x (Dm yy)) : S2) : E3) ≠ 0
      rw [p1lCen_of_chart_lt h1 h2]
      exact p1nn_one_add_inner_ne h5
    rcases p1nn_chiN_zero_far hχ with hy2 | ⟨p, hp, hpy⟩
    · subst hy2
      exact key _ hn rfl
    · have e : twoSpheres.polar holChartInl ((p.1 - 1) + 1, p.2) =
          twoSpheres.polar holChartInl p := by
        rw [sub_add_cancel]
      have h := hfar (p.1 - 1, p.2) (by simp only; linarith)
      rw [e, ← hpy] at h
      exact key _ h rfl
  · -- the support of `χ`: the margin of the data
    have hlam : ‖p1nnLam (nodeU_chart q) - 1‖ ≤ 1 / 8 := by
      have hb := hΛb ((0 : ℂ), w)
      have hE : p1nnE ((1 : ℂ) - 1) = 1 := by simp [p1nnE]
      rw [hΛ1, hE, mul_one, add_sub_cancel_left] at hb
      exact hb
    have h0' : p1nnQc z (t4zlR.symm w) ≠ pt 0 := by rw [p1nnQc_symm]; exact hq0
    have h2' : p1nnQc z (t4zlR.symm w) ≠ pt 2 := by rw [p1nnQc_symm]; exact hq2
    have eμ : p1nnMuQ (p1nnQc z) (t4zlR.symm w) y = p1nnMu q hq0 hq2 y := by
      rw [p1nnMuQ_eq h0' h2', p1nnMu_congr (p1nnQc_symm z _) h0' h2' hq0 hq2]
    have hht : p1nsHt (p1nnMuQ (p1nnQc z) (t4zlR.symm w) y) ≤ p1nnH1 := by
      rw [eμ]; exact p1nn_mu_ht hq0 hq2 hne.1 hlam hχ
    have hK := p1nnKE_act hA δ h0 hmono hD (Qf := p1nnQc z) ((t4zlR.symm w : ℂ), x) hht
    have hm2 := hmar y
    unfold p1nnIP at hm2
    simp only at hm2
    rw [hK, retr_coe, eμ] at hm2
    change 1 + inner ℝ (p1lCen (y : E3)) ((p1MobInv c' (p1nnU0 c x (Dm (Sum.inl y))) : S2) : E3) ≠ 0
    have eD : Dm (Sum.inl y) = Sum.inl (p1nnMu q hq0 hq2 y) := by
      rw [hDmdef, p1nnDom_inl]
    rw [eD]
    have : 0 < 1 + inner ℝ (p1lCen (y : E3))
        (((p1MobInv c' ∘ p1Mob c) (p1NLoc.ex ⟨p1nnMu q hq0 hq2 y,
          p1NEta hA δ h0 hmono hD x (Sum.inl (p1nnMu q hq0 hq2 y))⟩) : S2) : E3) := by
      linarith
    exact this.ne'

end Margin

end GWMemoir
