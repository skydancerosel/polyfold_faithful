import GWMemoir.P1NN81
import GWMemoir.P1NN73
import GWMemoir.P1NN71
import GWMemoir.P1NN97

/-!
# The background as a smooth point, and the neck part with its equations

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 and
Lemmas 3.14–3.17 (transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

* **`p1ng1_exists_bg`**: a *smooth* point `b` of the space of pairs of node pairs, whose glued
  functions are `β(s − R/2) β₊(s) φ(y(s, t))_k` for every `R, ϑ`, whose constants and negative
  halves vanish and whose positive halves are represented by functions equal to
  `φ(y(s, t))_k` on `s > 1`: the reading of the centre of the chart, `φ` the chart at `e₂`;
* **`p1ng1_neck_lift_sol`**: `GWMemoir.p1nex_neck_lift` together with the equations of
  Theorem 2.57 solved by the neck part, and `b(P(a, x)) = a` for the parameter map
  `P = p1nexPar Z v`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open Metric (ball closedBall mem_ball isOpen_ball ball_subset_ball ball_subset_closedBall)
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

/-! ## 1. The background -/

section Bg

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

include hA in
/-- The collapsing section is represented by a smooth point of the block space, for weights
`δ_m < 2π`. -/
theorem p1ng1_exists_rep_smooth (hδ : ∀ m, δ m < 2 * Real.pi) :
    ∃ v ∈ (blocks A δ h0 hmono).smooth,
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) p1nf3Eta v := by
  obtain ⟨χ, hχs, hχ⟩ := p1nd_exists_cut hA
  exact ⟨_, (ScScale.mem_smooth_iff _).2 fun M =>
    ⟨p1ncBlk hA hχs hχ δ h0 hmono p1nf3_fld_sm M (hδ M),
      p1ncBlk_toBase hA hχs hχ δ h0 hmono p1nf3_fld_sm M (hδ M) (hδ 0)⟩,
    p1ncBlk_isRep hA hχs hχ δ h0 hmono p1nf3_fld_sm (hδ 0)⟩

include hA in
/-- **The background is a smooth point.** -/
theorem p1ng1_exists_bg (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1)
    (hδ : ∀ m, δ m < 2 * Real.pi) :
    ∃ b ∈ (p1ndtD2 δ h0 hmono).smooth,
      (∀ (β : ℝ → ℝ) (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
        p1ndtGl β δ h0 hmono R ϑ b j y = p1nf2BgGl β R (p1nexCast j) y) ∧
      ∀ j : Fin 2, p1nexQk δ h0 hmono j 0 b ∈ (scPair δ h0 hmono).smooth ∧
        (p1nexQk δ h0 hmono j 0 b).1 = 0 ∧ (p1nexQk δ h0 hmono j 0 b).2.2 = 0 ∧
        ∃ wb : H0, qP δ h0 hmono 0 wb = (p1nexQk δ h0 hmono j 0 b).2.1 ∧
          ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = p1nf2Bg (p1nexCast j) y := by
  obtain ⟨x, hxs, hr⟩ := p1ng1_exists_rep_smooth hA δ h0 hmono hδ
  have hbs : -p1nexNB δ h0 hmono 0 x ∈ (p1ndtD2 δ h0 hmono).smooth := by
    refine (ScScale.mem_smooth_iff _).2 fun M => ?_
    obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 hxs M
    exact ⟨-(p1nexNB δ h0 hmono M y), by rw [map_neg, ScOperator.toBase_comm, hy]⟩
  have hQ : ∀ j : Fin 2, p1nexQk δ h0 hmono j 0 (-p1nexNB δ h0 hmono 0 x) =
      -nodePairE δ h0 hmono 0 (p1nexCast j) x := fun j => by
    rw [map_neg]
    congr 1
    fin_cases j
    · exact p1nex_Qrep_NB1 δ h0 hmono 0 (p1nexCast 0) x
    · exact p1nex_Qrep_NB1 δ h0 hmono 0 (p1nexCast 1) x
  refine ⟨_, hbs, fun β R ϑ j => ?_, fun j => ⟨?_, ?_, ?_, ?_⟩⟩
  · have e0 : p1nexNB δ h0 hmono 0 x + -p1nexNB δ h0 hmono 0 x = 0 := add_neg_cancel _
    have hadd := p1nez_gl_add (β := β) (δ := δ) (h0 := h0) (hmono := hmono) R ϑ
      (p1nexNB δ h0 hmono 0 x) (-p1nexNB δ h0 hmono 0 x) j
    rw [e0] at hadd
    filter_upwards [hadd, p1nez_gl_ae hA δ h0 hmono hr (β := β) R ϑ j,
      p1nez_gl_zero β δ h0 hmono R ϑ j] with y e1 e2 e3
    rw [e3] at e1
    rw [e2, p1nf3_gl hA hs0X hs0Y] at e1
    simp only [Pi.zero_apply] at e1
    linarith
  · refine (ScScale.mem_smooth_iff _).2 fun M => ?_
    obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 hbs M
    exact ⟨p1nexQk δ h0 hmono j M y, by rw [ScOperator.toBase_comm, hy]⟩
  · have e : (p1nexQk δ h0 hmono j 0 (-p1nexNB δ h0 hmono 0 x)).1 =
        -(x.2 (glNodeX A, p1nexCast j)).1 := by rw [hQ j]; rfl
    have e2 : (x.2 (glNodeX A, p1nexCast j)).1 =
        neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast j) p1nf3Eta :=
      (hr.2 (glNodeX A) (p1nexCast j)).1
    rw [e, e2, p1nf3_const_X hA, neg_zero]
  · have e : (p1nexQk δ h0 hmono j 0 (-p1nexNB δ h0 hmono 0 x)).2.2 =
        -qN δ h0 hmono 0 (reflH 0 0 (x.2 (glNodeY A, p1nexCast j)).2) := by rw [hQ j]; rfl
    have key : ∀ w : H0, (vl w) =ᵐ[cyl] (fun _ => (0 : ℝ)) →
        -qN δ h0 hmono 0 (reflH 0 0 w) = 0 := fun w hw => by
      have hw0 : w = 0 := by
        apply valCLM_injective (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0)
        rw [map_zero]
        exact Lp.ext (hw.trans (Lp.coeFn_zero _ _ _).symm)
      rw [hw0, map_zero, map_zero, neg_zero]
    rw [e]
    refine key _ ((hr.2 (glNodeY A) (p1nexCast j)).2.trans (EventuallyEq.of_eq ?_))
    funext y
    exact p1nf3_rep_Y hA hs0Y (p1nexCast j) y.1 y.2
  · refine ⟨-(x.2 (glNodeX A, p1nexCast j)).2, ?_, ?_⟩
    · rw [hQ j]
      exact map_neg (qP δ h0 hmono 0) _
    · have h1 := (hr.2 (glNodeX A) (p1nexCast j)).2
      have h2 : (vl (-(x.2 (glNodeX A, p1nexCast j)).2)) =ᵐ[cyl]
          fun y => -(vl (x.2 (glNodeX A, p1nexCast j)).2) y := by
        have key : ∀ w : H0, (vl (-w)) =ᵐ[cyl] fun y => -(vl w) y := fun w => by
          rw [map_neg]; exact Lp.coeFn_neg _
        exact key _
      filter_upwards [h1, h2] with y e1 e2 hy
      rw [e2]
      have e3 := e1.trans (p1nf3_rep_X hA hs0X (p1nexCast j) y.1 y.2)
      refine (congrArg Neg.neg e3).trans ?_
      rw [Real.smoothTransition.one_of_one_le hy.le, one_mul, neg_neg]

end Bg

/-! ## 2. The neck part with its equations -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β β' : ℝ → ℝ} (hβ : IsCutoff β)
  (hβ' : IsCutoff β') (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) {κ D : ℝ} (hW : P1ndtWt δ κ D) (b : (p1ndtD2 δ h0 hmono) 0)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The neck part of the lift, sc-smooth across `a = 0`, with its equations.**  In addition to
`GWMemoir.p1nex_neck_lift`: on `U` the parameter map `P = p1nexPar Z v` satisfies `b(P(a, x)) = a`,
`(a, v x)` and `(c(a′), Z(v x))` stay in given neighbourhoods `N₀` of `(0, κ₀)` and `B(0, r₀)`,
`P ∈ L₀` for a given neighbourhood `L₀` of `(0, κ₀)`, and the neck part solves the equations of
Theorem 2.57 with right hand side `[Ξ(a, NB(ι x) + b)]_k`. -/
theorem p1ng1_neck_lift_sol (hδ : 0 < δ 0) (hb : b ∈ (p1ndtD2 δ h0 hmono).smooth) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hD' : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    {h : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    {Z : E2 → ℂ} (hZ : ContDiff ℝ ∞ Z) {κ₀ : E2}
    (hZκ : Z κ₀ = z₀) {Ux : Set (EU 0)} (hUx : IsOpen Ux) {v : EU 0 → E2}
    (hvc : ContinuousOn v Ux) (hvs : IsScSmooth (F := ScBanach.const E2) Ux v) :
    ∃ ρv > 0, ∃ M, 0 ≤ M ∧ ∃ h₀, 1 ≤ h₀ ∧ ∀ h₁, h₀ ≤ h₁ →
      ∀ L₀ : Set (ℂ × E2), IsOpen L₀ → ((0 : ℂ), κ₀) ∈ L₀ → ∃ ρ₁ > 0, ∃ ε > 0,
      ∃ H : p1ncLfHyp ε (ball κ₀ ρv) h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
          (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
          (p1ncLfKc z₀ ρ (p1nexSm h) Z) M,
        ∃ U : Set (((ScBanach.const ℂ).prod EU) 0), IsOpen U ∧ U ⊆ p1nexDomE hA δ h0 hmono hD ∧
          (∀ x ∈ Ux, ‖v x - κ₀‖ < ρ₁ → ((0 : ℂ), x) ∈ U) ∧
          (∀ p ∈ U, p.2 ∈ Ux ∧ p1nexPar Z v p ∈ tr257_dom ε (ball κ₀ ρv) ∧
            p1nexPar Z v p ∈ L₀ ∧ p1nexB h Z (p1nexPar Z v p) = p.1 ∧
            (p.1 ≠ 0 → (p1nexPar Z v p).1 ≠ 0)) ∧
          ContinuousOn (p1nexPar Z v) U ∧
          IsScSmooth (F := ScBanach.const (ℂ × E2)) U (p1nexPar Z v) ∧
          (∀ k : Fin 2, IsScSmooth U
            (p1nexNkE hA hG hβ δ h0 hmono hD hW b
              (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H)) (p1nexPar Z v) k)) ∧
          ∀ p ∈ U, ∀ k : Fin 2,
            tr257_Solves δ h0 hmono hβ hβ' (h257_α h₁ (p1nexPar Z v p).1) p.1
              (tr257_cylMap fun z => p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
                (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
                (p1nexPar Z v p) (z + h₁))
              (tr257_cylMap fun z => (p1ncLfData H).Fm (p1nexPar Z v p) (z - h₁))
              (p1nexQk δ h0 hmono k 0
                (p1ndtXi hG hβ δ h0 hmono hW (p.1, p1nexNB δ h0 hmono 0 p.2.1 + b)))
              (p1nexNkE hA hG hβ δ h0 hmono hD hW b
                (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H)) (p1nexPar Z v) k p) := by
  obtain ⟨M, hM, δ', hδ', h₀, hh₀, hall⟩ :=
    p1nex_theorem_2_57_sol δ h0 hmono hβ hβ' hδ hρ hIB hZ (isCompact_closedBall κ₀ 1)
  obtain ⟨N, hNo, hN0, hU₀o, hPs, hPc, hPar⟩ :=
    p1nex_par_ev hA δ h0 hmono hD hz0 hD' hl hZ hZκ hUx hvc hvs
  have hZc : ContinuousAt Z κ₀ := hZ.continuous.continuousAt
  obtain ⟨r₂, hr₂, hr₂Z⟩ := Metric.continuousAt_iff.1 hZc δ' hδ'
  set ρv : ℝ := min 1 r₂ with hρv
  have hρv0 : 0 < ρv := lt_min one_pos hr₂
  have hVK : ball κ₀ ρv ⊆ closedBall κ₀ 1 :=
    (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  have hZV : ∀ w ∈ ball κ₀ ρv, ‖Z w - z₀‖ < δ' := fun w hw => by
    rw [← hZκ, ← dist_eq_norm]
    exact hr₂Z (lt_of_lt_of_le hw (min_le_right _ _))
  refine ⟨ρv, hρv0, M, hM, h₀, hh₀, fun h₁ hh L₀ hL₀o hL₀ => ?_⟩
  obtain ⟨ε, hε, H, O, hO, hOd, hV0, hΦ, hsol⟩ := hall _ isOpen_ball hVK hZV h₁ hh
  -- the inverse relation near `(0, κ₀)`
  have hBe : ∀ᶠ q : ℂ × E2 in 𝓝 ((0 : ℂ), κ₀), p1nexBq h (p1ncLfA q.1 (Z q.2), Z q.2) = q.1 := by
    have ht : Tendsto (fun q : ℂ × E2 => (q.1, Z q.2)) (𝓝 ((0 : ℂ), κ₀)) (𝓝 ((0 : ℂ), z₀)) := by
      have hc : Continuous fun q : ℂ × E2 => (q.1, Z q.2) :=
        continuous_fst.prodMk (hZ.continuous.comp continuous_snd)
      have := hc.tendsto ((0 : ℂ), κ₀)
      simpa only [hZκ] using this
    exact ht.eventually (p1nex_b_inv hz0 hD' hl hρ hIB)
  obtain ⟨N₁, hN₁, hN₁o, hN₁0⟩ := eventually_nhds_iff.1 (hBe.and (hNo.mem_nhds hN0))
  obtain ⟨r₁, hr₁, hr₁N⟩ := Metric.isOpen_iff.1 hN₁o _ hN₁0
  obtain ⟨r₃, hr₃, hr₃L⟩ := Metric.isOpen_iff.1 hL₀o _ hL₀
  set ρ₁ : ℝ := min ρv (min r₁ r₃) with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min hρv0 (lt_min hr₁ hr₃)
  set U₀ : Set (((ScBanach.const ℂ).prod EU) 0) :=
    {p | p.1 ∈ p1ndtBall ∧ p.2 ∈ Ux ∧ (p.1, v p.2) ∈ N} with hU₀
  set U : Set (((ScBanach.const ℂ).prod EU) 0) :=
    (U₀ ∩ p1nexPar Z v ⁻¹' (O ∩ L₀)) ∩ (U₀ ∩ (fun p => (p.1, v p.2)) ⁻¹' N₁) with hUdef
  have hcv : ContinuousOn (fun p : ((ScBanach.const ℂ).prod EU) 0 => (p.1, v p.2)) U₀ :=
    continuousOn_fst.prodMk (hvc.comp continuousOn_snd fun p hp => hp.2.1)
  have hUo : IsOpen U := (hPc.isOpen_inter_preimage hU₀o (hO.inter hL₀o)).inter
    (hcv.isOpen_inter_preimage hU₀o hN₁o)
  have hUd : IsScDomain _ U := p1nsi_isScDomain hUo
  have hUs : U ⊆ p1nexDomE hA δ h0 hmono hD := fun p hp => hp.1.1.1
  have hPU : IsScSmooth (F := ScBanach.const (ℂ × E2)) U (p1nexPar Z v) :=
    hPs.of_subset hUd fun p hp => hp.1.1
  refine ⟨ρ₁, hρ₁0, ε, hε, H, U, hUo, hUs, fun x hx hxv => ?_, fun p hp => ?_,
    hPc.mono fun p hp => hp.1.1, hPU, fun k => p1nex_isScSmooth_NkE hA hG hβ δ h0 hmono hD hW b hb
      hUd hUs hO hΦ hPU (fun p hp => hp.1.2.1) k, fun p hp k => ?_⟩
  · have hd : ∀ {r : ℝ}, ρ₁ ≤ r → ((0 : ℂ), v x) ∈ ball ((0 : ℂ), κ₀) r := fun hr => by
      rw [mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      exact lt_of_lt_of_le hxv hr
    have hxV : v x ∈ ball κ₀ ρv := by
      rw [mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hxv (min_le_left _ _)
    have hN1 : ((0 : ℂ), v x) ∈ N₁ := hr₁N (hd ((min_le_right _ _).trans (min_le_left _ _)))
    have h0U : ((0 : ℂ), x) ∈ U₀ := by
      refine ⟨?_, hx, (hN₁ _ hN1).2⟩
      change ‖ContinuousLinearMap.id ℝ ℂ 0‖ < 1 / 2
      norm_num
    refine ⟨⟨h0U, ?_⟩, h0U, hN1⟩
    show p1nexPar Z v ((0 : ℂ), x) ∈ O ∩ L₀
    rw [p1nexPar_zero]
    exact ⟨hV0 _ hxV, hr₃L (hd ((min_le_right _ _).trans (min_le_right _ _)))⟩
  · refine ⟨hp.1.1.2.1, hOd hp.1.2.1, hp.1.2.2, (hN₁ _ hp.2.2).1, (hPar p hp.1.1.2.2).2.1⟩
  · have hs := hsol (p1nexPar Z v p, p1nexQk δ h0 hmono k 0
      (p1nexXiB (A := A) hG hβ δ h0 hmono hW b (p1nexIota hA δ h0 hmono hD 0 p))) hp.1.2.1
    have e : (p1ncLfData H).b (p1nexPar Z v p) = p.1 := (hN₁ _ hp.2.2).1
    rw [e] at hs
    exact hs

end Lift

end GWMemoir
