import GWMemoir.S2DegEtaIdx
import GWMemoir.S2EtaProps

/-!
# Propositions 4.23, 4.25 and 4.8 for `f_u` on a ball, at a smooth centre `u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
Proposition 4.25 (p. 121) and Proposition 4.8 (p. 104), in memoir form
(`GWMemoir.FilledSection`, `A = 0`, `H` the section space) for `f_u`
(`GWMemoir.S2DegLin.s2F`, (4.2), p. 102) at a smooth `u : S² → S²` with `P_k = P₂ ∘ u`,
`J = jStd`, on the ball of radius `s2EtaRad`.

* `s2_fderiv_isFredholm_eta`: the level derivatives are Fredholm at the smooth points of the
  ball;
* **`prop_4_23_s2F_eta`**: Proposition 4.23 on the ball, bullet (1) with index `2 + 2k`;
* `prop_4_25_s2F_eta`, **`prop_4_8_s2F_eta`**: Propositions 4.25 and 4.8 on the ball (the
  latter through memoir Proposition 4.26);
* **`prop_4_23_s2F_eta_powS`**, **`prop_4_8_s2F_eta_powS`**: at `u_d`, index `2 + 4d`;
* **`prop_4_23_s2F_eta_powS_witness`**: for every `d ≥ 1` an atlas of `u_d` with discs in the
  charts and glue data exist, and with `δ_n = n + 1` all of the above hold on a ball of
  positive radius.

The generic steps (`GWMemoir.ncLoc_fderiv_levelMap`, `GWMemoir.ncLoc_prop_4_23_3_of`) are the
ones of `GWMemoir.S2EtaProps`, the case `u = id`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

namespace S2DegLin

section Ball

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))

include hk in
/-- The level derivatives of `f_u` are Fredholm at the smooth points of the ball. -/
theorem s2_fderiv_isFredholm_eta (hδ : 0 < δ 0) (m : ℕ) (p₀ : (s2SecSc hu hA δ h0 hmono) m)
    (hp : (s2SecSc hu hA δ h0 hmono).toBase m p₀ ∈ ball 0 (s2EtaRad jStd hu hA))
    (hsm : (s2SecSc hu hA δ h0 hmono).toBase m p₀ ∈ (s2SecSc hu hA δ h0 hmono).smooth) :
    (fderiv ℝ (levelMap (s2F jStd hu hA G δ h0 hmono) m) p₀).IsFredholm := by
  obtain ⟨x, hx1⟩ := ((s2SecSc hu hA δ h0 hmono).mem_smooth_iff.1 hsm) 1
  have hx : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet (ball 0 (s2EtaRad jStd hu hA)) 1 := by
    rw [ScBanach.mem_lvlSet, hx1]; exact hp
  have hs : x ∈ (s2SecSc hu hA δ h0 hmono).smoothLvl 1 := by
    change (s2SecSc hu hA δ h0 hmono).toBase 1 x ∈
      ((s2SecSc hu hA δ h0 hmono).smooth : Set ((s2SecSc hu hA δ h0 hmono) 0))
    rw [hx1]; exact hsm
  rw [ncLoc_fderiv_levelMap (mapsTo_level_s2F jStd hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono) isOpen_ball
    (isScSmooth_s2F_eta hu hA G δ h0 hmono) hx hs m hx1.symm]
  obtain ⟨s⟩ := (s2_derivOpAt_eta hu hA G δ h0 hmono hk hδ hx hs).1
  exact s.isFredholm m

include hk in
/-- **Memoir Proposition 4.23, p. 118, on the ball** (`A = 0`, `H` the section space); the
index in bullet (1) is `2 + 2k` (`s2_derivOpAt_eta`). -/
theorem prop_4_23_s2F_eta (hδ : 0 < δ 0) :
    Prop_4_23 (ball 0 (s2EtaRad jStd hu hA)) (s2F jStd hu hA G δ h0 hmono) ⊥ ⊤
      (isScSmooth_s2F_eta hu hA G δ h0 hmono) := by
  refine ⟨⟨fun x hx hs => (s2_derivOpAt_eta hu hA G δ h0 hmono hk hδ hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono),
    ncLoc_prop_4_23_3_of (mapsTo_level_s2F jStd hu hA G δ h0 hmono)
      (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono) isOpen_ball
      (s2_fderiv_isFredholm_eta hu hA G δ h0 hmono hk hδ)⟩
  rw [(s2_derivOpAt_eta hu hA G δ h0 hmono hk hδ hx hs).2,
    (s2_derivOpAt_eta hu hA G δ h0 hmono hk hδ hx' hs').2]

/-- **Memoir Proposition 4.25, p. 121, on the ball.** -/
theorem prop_4_25_s2F_eta :
    Prop_4_25 (ball 0 (s2EtaRad jStd hu hA)) (s2F jStd hu hA G δ h0 hmono) ⊥ ⊤ :=
  ncLoc_prop_4_25 (mapsTo_level_s2F jStd hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hu hA G δ h0 hmono) isOpen_ball
    (prop_4_25_s2F jStd hu hA G δ h0 hmono)

include hk in
/-- **Memoir Proposition 4.8, p. 104, on the ball**, through memoir Proposition 4.26. -/
theorem prop_4_8_s2F_eta (hδ : 0 < δ 0) :
    Prop_4_8 (ball 0 (s2EtaRad jStd hu hA)) (s2F jStd hu hA G δ h0 hmono) :=
  ncLoc_prop_4_8 isOpen_ball (mem_ball_self (s2EtaRad_pos jStd hu hA))
    (isScSmooth_s2F_eta hu hA G δ h0 hmono) (prop_4_23_s2F_eta hu hA G δ h0 hmono hk hδ)
    (prop_4_25_s2F_eta hu hA G δ h0 hmono)

end Ball

section Pow

variable {d : ℕ} (hd : d ≠ 0) {A : SectionAtlas (E := E2) sphere3 (S2Deg.powS d)}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Memoir Proposition 4.23, p. 118, on the ball at `u_d`.** -/
theorem prop_4_23_s2F_eta_powS (hδ : 0 < δ 0) :
    Prop_4_23 (ball 0 (s2EtaRad jStd (S2Deg.contMDiff_powS d hd) hA))
      (s2F jStd (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono) ⊥ ⊤
      (isScSmooth_s2F_eta (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono) :=
  prop_4_23_s2F_eta _ hA G δ h0 hmono (S2Deg.projK_powS d hd) hδ

/-- **Memoir Proposition 4.8, p. 104, on the ball at `u_d`.** -/
theorem prop_4_8_s2F_eta_powS (hδ : 0 < δ 0) :
    Prop_4_8 (ball 0 (s2EtaRad jStd (S2Deg.contMDiff_powS d hd) hA))
      (s2F jStd (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono) :=
  prop_4_8_s2F_eta _ hA G δ h0 hmono (S2Deg.projK_powS d hd) hδ

/-- **The statements are not vacuous**: for every `d ≥ 1` an atlas of `u_d` with discs in the
charts and glue data exist, and with `δ_n = n + 1` Propositions 4.23 (index `2 + 4d` at every
smooth point of the ball), 4.25 and 4.8 hold for `f_{u_d}` on a ball of positive radius. -/
theorem prop_4_23_s2F_eta_powS_witness (d : ℕ) (hd : d ≠ 0) :
    ∃ (A : SectionAtlas (E := E2) sphere3 (S2Deg.powS d)) (hA : DiscsInCharts A)
      (G : GlueData A),
      0 < s2EtaRad jStd (S2Deg.contMDiff_powS d hd) hA ∧
      Prop_4_23 (ball 0 (s2EtaRad jStd (S2Deg.contMDiff_powS d hd) hA))
        (s2F jStd (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤
        (isScSmooth_s2F_eta (S2Deg.contMDiff_powS d hd) hA G _ _ _) ∧
      (∀ (x : (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1)
        (hx : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono).lvlSet (ball 0 (s2EtaRad jStd (S2Deg.contMDiff_powS d hd) hA)) 1)
        (hs : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono).smoothLvl 1),
        scIndex (derivOpAt (isScSmooth_s2F_eta (S2Deg.contMDiff_powS d hd) hA G _ _ _) hx hs)
          = 2 + 4 * d) ∧
      Prop_4_25 (ball 0 (s2EtaRad jStd (S2Deg.contMDiff_powS d hd) hA))
        (s2F jStd (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤ ∧
      Prop_4_8 (ball 0 (s2EtaRad jStd (S2Deg.contMDiff_powS d hd) hA))
        (s2F jStd (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) := by
  obtain ⟨A, hA⟩ := S2Deg.exists_powAtlas hd
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hδ : 0 < s2EtaW8 0 := by norm_num [s2EtaW8]
  exact ⟨A, hA, G, s2EtaRad_pos jStd _ hA, prop_4_23_s2F_eta_powS hd hA G _ _ _ hδ,
    fun x hx hs => (s2_derivOpAt_eta_powS hd hA G _ _ _ hδ hx hs).2,
    prop_4_25_s2F_eta _ hA G _ _ _, prop_4_8_s2F_eta_powS hd hA G _ _ _ hδ⟩

end Pow

end S2DegLin

end GWMemoir
