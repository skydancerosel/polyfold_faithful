import GWMemoir.P1GlGl39

/-!
# The chart of `D₁₂₃` into the model at a smooth centre: the base points `Θ_T⁻¹(eⱼ)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl39`.

At a point `q` of the chart `T_j` with `a ≠ 0`, write `Θ_T = Θ_T(a, κ)`, `κ = κ_j + λ`, and `P_x`
for the pre-glued map of the main sphere of the tree chart (`p1g18P`).

* **`p1g40_Tx_local`**: away from the neck, `T_q(y) = M_c(P_x(Θ_T y))`;
* `p1g40_eta`: `η_x(inl eⱼ) = 0`, `j = 0, 1` (the sections of `E_c` vanish at `inl e₀`,
  `p1to_eta_zero`); **`p1g40_Tx_Ys`**: `T_q(Θ_T⁻¹ eⱼ) = M_c(eⱼ)`;
* **`p1g40_Tx_mfderiv_inj`**: under the radius condition `P1g39Rad eⱼ` at the radius of the
  chart, `T_q` is differentiable at `Θ_T⁻¹ eⱼ` with an injective derivative;
* **`p1g40_base`**: if `Θ_T⁻¹ eⱼ` lies in the open core of the disc `i` of a centre at which
  the object of `q` is represented, and `⟪u(Θ_T⁻¹ eⱼ), u(zᵢ)⟫ ≥ 0`, then `ψ_{zᵢ}(Θ_T⁻¹ eⱼ)` is a
  base point for `W_v` with value `ψ_{u zᵢ}(M_c(eⱼ))` and injective derivative (as `p1g26_base`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Loc

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The parameter `κ = κ_j + λ` of a point of `T_j`. -/
abbrev p1g40K (j : Fin nT) (q : (p1g2Psi D (.T j)).O) : ℂ := D.κT j + q.down.1.1.1

/-- The map `Θ_T(a, κ)` of a point of `T_j`. -/
abbrev p1g40Th (j : Fin nT) (q : (p1g2Psi D (.T j)).O) : S2 → S2 :=
  p1tsTh (D.lT j) (p1g2A D j q) (p1g40K D j q)

/-- The pre-glued map `P_x` of the main sphere of a point of `T_j`. -/
abbrev p1g40P (j : Fin nT) (q : (p1g2Psi D (.T j)).O) : S2 → S2 :=
  p1g18P (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) (p1g38X D j q).1.2

/-- **The glued point away from the neck**: `T_q(y) = M_c(P_x(Θ_T y))` where `Θ_T y` has height
`≤ 4/5`. -/
theorem p1g40_Tx_local (j : Fin nT) (q : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q ≠ 0) {y : S2}
    (hy : p1nsHt (p1g40Th D j q y) ≤ 4 / 5) :
    p1g38Tx D j q y = p1Mob (D.cT j) (p1g40P D j q (p1g40Th D j q y)) := by
  have hΛ : (p1g38X D j q).1.1 ∈ t4kΛ := p1g38_mem_t4kΛ D j q ha0
  rw [p1g38_Tx_eq D j q ha0 y]
  change p1Mob (D.cT j) (p1NGl stdCutoff (p1g38X D j q).1.1 (p1NPre p1NLoc
    (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) (p1g38X D j q).1.2))
    (nodeSa_mobInv (nodeSa_c (p1g38X D j q).1.1)
      (p1Mob (p1tstWx (p1g38_lam D j q) (p1g38X D j q) ha0) y))) = _
  rw [p1tst_theta_th ha0 (p1to_half (p1g38X D j q)) (p1g38_lam D j q) y,
    p1ns_gl_far isCutoff_stdCutoff hΛ _ hy]
  rfl

/-- **`η_x(inl eⱼ) = 0`**, `j = 0, 1`. -/
lemma p1g40_eta (j : Fin nT) (q : (p1g2Psi D (.T j)).O) {k : Fin 3} (hk : k = 0 ∨ k = 1) :
    p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) (p1g38X D j q).1.2
      (Sum.inl (pt k)) = 0 := by
  rcases hk with rfl | rfl
  · exact p1to_eta_zero D.CT D.hle D.hE _
  · exact (p1NEta_spec (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
      (p1g38X D j q).1.2).2.2.2

lemma p1g40_ht {k : Fin 3} (hk : k = 0 ∨ k = 1) : p1nsHt (pt k) = 0 := by
  rcases hk with rfl | rfl
  · exact p1nsHt_pt0
  · exact p1nsHt_pt1

lemma p1g40Th_thi (j : Fin nT) (q : (p1g2Psi D (.T j)).O) (y : S2) :
    p1g40Th D j q (p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) y) = y :=
  p1tsTh_p1tsThi _ _ _ _

/-- **`T_q(Θ_T⁻¹ eⱼ) = M_c(eⱼ)`**, `j = 0, 1`. -/
theorem p1g40_Tx_Ys (j : Fin nT) (q : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q ≠ 0) {k : Fin 3}
    (hk : k = 0 ∨ k = 1) :
    p1g38Tx D j q (p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k)) =
      p1Mob (D.cT j) (pt k) := by
  have hy : p1nsHt (p1g40Th D j q (p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k))) ≤
      4 / 5 := by
    rw [p1g40Th_thi, p1g40_ht hk]; norm_num
  rw [p1g40_Tx_local D j q ha0 hy, p1g40Th_thi]
  exact congrArg (p1Mob (D.cT j)) (p1g39P_eq _ _ _ _ _ (p1g40_eta D j q hk))

/-- `Θ_T` as a diffeomorphism. -/
def p1g40ThD (j : Fin nT) (q : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q ≠ 0) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  p1MAutDiffeo (p1MobAut (p1tstV (p1g2A D j q) (D.lT j) (p1g40K D j q) ha0
    (p1to_half (p1g38X D j q)) (p1g38_lam D j q)))

lemma p1g40ThD_eq (j : Fin nT) (q : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q ≠ 0) :
    (p1g40ThD D j q ha0 : S2 → S2) = p1g40Th D j q :=
  funext fun y => p1tst_theta_eq ha0 (p1to_half (p1g38X D j q)) (p1g38_lam D j q) y

/-- The Euclidean part of a point of `T_j` has norm `< r_j`. -/
lemma p1g40_norm_lt (j : Fin nT) (q : (p1g2Psi D (.T j)).O) :
    ‖(p1g38X D j q).1.2‖ < D.rT j :=
  ((mem_p1NO _ _ _ _ _ _ _ _ _).1 (p1g38X D j q).2).2.2

/-- **`T_q` has an injective derivative at `Θ_T⁻¹ eⱼ`** under the radius condition at `eⱼ`. -/
theorem p1g40_Tx_mfderiv_inj (j : Fin nT) (q : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q ≠ 0)
    {k : Fin 3} (hk : k = 0 ∨ k = 1)
    (hR : P1g39Rad (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) (pt k)
      (D.rT j)) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1g38Tx D j q)
        (p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k)) ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1g38Tx D j q)
        (p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k))) := by
  set Θ := p1g40ThD D j q ha0
  have hΘe : (Θ : S2 → S2) = p1g40Th D j q := p1g40ThD_eq D j q ha0
  set P := p1g40P D j q
  set M := p1MAutDiffeo (p1MobAut (D.cT j))
  set y₀ := p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k)
  have hΘ : Θ y₀ = pt k := by rw [hΘe]; exact p1tsTh_p1tsThi _ _ _ _
  obtain ⟨hPd, hPi⟩ := hR _ (p1g40_norm_lt D j q) (p1g40_eta D j q hk)
  have hev : p1g38Tx D j q =ᶠ[𝓝 y₀] (M ∘ P ∘ Θ) := by
    have hc : ContinuousAt (fun y => p1nsHt (Θ y)) y₀ :=
      p1g26_continuous_Ht.continuousAt.comp Θ.continuous.continuousAt
    have hlt : p1nsHt (Θ y₀) < 4 / 5 := by rw [hΘ, p1g40_ht hk]; norm_num
    filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds hlt)] with y hy
    have hy' : p1nsHt (p1g40Th D j q y) ≤ 4 / 5 := by
      rw [← hΘe]; exact le_of_lt hy
    rw [p1g40_Tx_local D j q ha0 hy']
    change _ = p1Mob (D.cT j) (P (Θ y))
    rw [hΘe]
  have hΘd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y₀ :=
    Θ.contMDiff.mdifferentiableAt (by simp)
  have hPd' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) P (Θ y₀) := by rw [hΘ]; exact hPd
  have hMd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) M (P (Θ y₀)) :=
    M.contMDiff.mdifferentiableAt (by simp)
  have hPΘ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (P ∘ Θ) y₀ := hPd'.comp y₀ hΘd
  refine ⟨(hMd.comp y₀ hPΘ).congr_of_eventuallyEq hev, ?_⟩
  rw [hev.mfderiv_eq, mfderiv_comp y₀ hMd hPΘ, mfderiv_comp y₀ hPd' hΘd]
  have hPi' : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) P (Θ y₀)) := by rw [hΘ]; exact hPi
  exact (p1g26_mfderiv_diffeo_inj M _).comp (hPi'.comp (p1g26_mfderiv_diffeo_inj Θ y₀))

end Loc

/-! ## The base points -/

section Base

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The base point `Θ_T⁻¹ eⱼ` at a glued point of `T_j`**, `j = 0, 1`. -/
theorem p1g40_base (j : Fin nT) (q : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q ≠ 0)
    {k : Fin 3} (hk : k = 0 ∨ k = 1)
    (hR : P1g39Rad (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) (pt k)
      (D.rT j))
    {C : P1ggCentre} (i : Fin C.A.nd) {v : C.W 0}
    (hh : ∀ y, p1g38Tx D j q y ∈ ncM_hemi (C.u y))
    (hc : IsContSection (X := sphere3) C.u (p1g6Eta C.u (p1g38Tx D j q)))
    (hr : IsRep (p1g6Eta C.u (p1g38Tx D j q)) v.1)
    (hys : p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k) ∈
      (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source)
    (hcore : extChartAt 𝓘(ℝ, E2) (C.A.center i)
      (p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k)) ∈ p1g23O C i)
    (hUd : extChartAt 𝓘(ℝ, E2) (C.A.center i)
      (p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k)) ∈
        S2DegLin.s2UDom C.u (C.A.center i))
    (hpos : 0 ≤ inner ℝ ((C.u (p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k)) : S2) : E3)
      ((C.u (C.A.center i) : S2) : E3)) :
    p1g24Ok i v (extChartAt 𝓘(ℝ, E2) (C.A.center i)
        (p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k))) ∧
      Injective (p1g24D i v (extChartAt 𝓘(ℝ, E2) (C.A.center i)
        (p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k)))) ∧
      p1g24W i v (extChartAt 𝓘(ℝ, E2) (C.A.center i)
        (p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k))) =
        extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i)) (p1Mob (D.cT j) (pt k)) := by
  set ψ := extChartAt 𝓘(ℝ, E2) (C.A.center i)
  set y₀ := p1tsThi (D.lT j) (p1g2A D j q) (p1g40K D j q) (pt k)
  have hq : ψ.symm (ψ y₀) = y₀ := ψ.left_inv hys
  have hdom : p1g24P i v (ψ y₀) ∈ s2Dom (C.u (C.A.center i)) := by
    rw [p1g26_P_mem_iff i hh hc hr hUd, hq, p1g26_mem_source_iff]
    exact p1g26_ne_neg_of_hemi (hh _) hpos
  have hok : p1g24Ok i v (ψ y₀) := ⟨hcore, hUd, hdom⟩
  refine ⟨hok, p1g26_D_inj i hh hc hr hok ?_, ?_⟩
  · rw [hq]
    exact (p1g40_Tx_mfderiv_inj D j q ha0 hk hR).2
  · rw [p1g26_W_eq i hh hc hr hUd, hq, p1g40_Tx_Ys D j q ha0 hk]

end Base

end GWMemoir
