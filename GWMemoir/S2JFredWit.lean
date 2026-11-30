import GWMemoir.S2JFredIdx
import GWMemoir.S2JFredOri

/-!
# Propositions 4.23, 4.25 and 4.8 at `u_d` for a structure `J ≠ j`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
Proposition 4.25 (p. 121) and Proposition 4.8 (p. 104), in memoir form (`A = 0`, `H` the
section space), for `f_u` (`GWMemoir.S2DegLin.s2F`, (4.2), p. 102) at the degree `d` map `u_d`
(`GWMemoir.S2Deg.powS`, `P_{2d} = P₂ ∘ u_d`) with `Q = S²` carrying a smooth almost complex
structure `J` for which `Θ = ½ (1 − j J)` is invertible (`GWMemoir.S2DegLin.S2J.S2ThUnit`).

* **`s2_derivOpAt_etaJ_powS`**: index `2 + 4d` at the smooth points of the ball, the index for
  `j` at the same degree;
* `prop_4_23_s2F_etaJ_powS`, `prop_4_8_s2F_etaJ_powS`;
* **`prop_4_23_s2F_frozen_powS`**: for every frozen structure `Ψ_κ^* j`
  (`GWMemoir.nodeKT_jFrozen`) and every `d ≥ 1` an atlas of `u_d` with discs in the charts and
  glue data exist, and with `δ_n = n + 1` Propositions 4.23 (index `2 + 4d`), 4.25 and 4.8 hold
  on a ball of positive radius;
* **`prop_4_23_s2F_J_witness`**: the same for one structure `J ≠ j`, with `Θ` invertible.

The centre `u_d` is `j`-holomorphic but not `J`-holomorphic, so `f_{u_d}(0)` need not vanish.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

namespace S2J

section Pow

variable {J : AlmostComplexStructure E2 S2} {d : ℕ} (hd : d ≠ 0)
  {A : SectionAtlas (E := E2) sphere3 (S2Deg.powS d)} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hΘ : S2ThUnit J)

include hΘ in
/-- **At `u_d`, for `J`, the linearization has index `2 + 4d`** at the smooth points of the
ball. -/
theorem s2_derivOpAt_etaJ_powS (hδ : 0 < δ 0)
    {x : (s2SecSc (S2Deg.contMDiff_powS d hd) hA δ h0 hmono) 1}
    (hx : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA δ h0 hmono).lvlSet
      (ball 0 (s2EtaRad J (S2Deg.contMDiff_powS d hd) hA)) 1)
    (hsm : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_s2F_etaJ J (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono)
        hx hsm) ∧
      scIndex (derivOpAt (isScSmooth_s2F_etaJ J (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono)
        hx hsm) = 2 + 4 * d := by
  obtain ⟨h1, h2⟩ := s2_derivOpAt_etaJ J (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono
    (S2Deg.projK_powS d hd) hΘ hδ hx hsm
  refine ⟨h1, h2.trans ?_⟩
  push_cast
  ring

include hΘ in
/-- **Memoir Proposition 4.23, p. 118, on the ball at `u_d`, for `J`.** -/
theorem prop_4_23_s2F_etaJ_powS (hδ : 0 < δ 0) :
    Prop_4_23 (ball 0 (s2EtaRad J (S2Deg.contMDiff_powS d hd) hA))
      (s2F J (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono) ⊥ ⊤
      (isScSmooth_s2F_etaJ J (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono) :=
  prop_4_23_s2F_etaJ J _ hA G δ h0 hmono (S2Deg.projK_powS d hd) hΘ hδ

include hΘ in
/-- **Memoir Proposition 4.8, p. 104, on the ball at `u_d`, for `J`.** -/
theorem prop_4_8_s2F_etaJ_powS (hδ : 0 < δ 0) :
    Prop_4_8 (ball 0 (s2EtaRad J (S2Deg.contMDiff_powS d hd) hA))
      (s2F J (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono) :=
  prop_4_8_s2F_etaJ J _ hA G δ h0 hmono (S2Deg.projK_powS d hd) hΘ hδ

include hΘ in
/-- Propositions 4.23 (with the index `2 + 4d`), 4.25 and 4.8 together, for some atlas of `u_d`
and glue data, with `δ_n = n + 1`. -/
theorem prop_4_23_s2F_etaJ_powS_all :
    ∃ (A : SectionAtlas (E := E2) sphere3 (S2Deg.powS d)) (hA : DiscsInCharts A)
      (G : GlueData A),
      0 < s2EtaRad J (S2Deg.contMDiff_powS d hd) hA ∧
      Prop_4_23 (ball 0 (s2EtaRad J (S2Deg.contMDiff_powS d hd) hA))
        (s2F J (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤
        (isScSmooth_s2F_etaJ J (S2Deg.contMDiff_powS d hd) hA G _ _ _) ∧
      (∀ (x : (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1)
        (hx : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono).lvlSet (ball 0 (s2EtaRad J (S2Deg.contMDiff_powS d hd) hA)) 1)
        (hs : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono).smoothLvl 1),
        scIndex (derivOpAt (isScSmooth_s2F_etaJ J (S2Deg.contMDiff_powS d hd) hA G _ _ _)
          hx hs) = 2 + 4 * d) ∧
      Prop_4_25 (ball 0 (s2EtaRad J (S2Deg.contMDiff_powS d hd) hA))
        (s2F J (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤ ∧
      Prop_4_8 (ball 0 (s2EtaRad J (S2Deg.contMDiff_powS d hd) hA))
        (s2F J (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) := by
  obtain ⟨A, hA⟩ := S2Deg.exists_powAtlas hd
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hδ : 0 < s2EtaW8 0 := by norm_num [s2EtaW8]
  exact ⟨A, hA, G, s2EtaRad_pos J _ hA, prop_4_23_s2F_etaJ_powS hd hA G _ _ _ hΘ hδ,
    fun x hx hs => (s2_derivOpAt_etaJ_powS hd hA G _ _ _ hΘ hδ hx hs).2,
    prop_4_25_s2F_etaJ J _ hA G _ _ _, prop_4_8_s2F_etaJ_powS hd hA G _ _ _ hΘ hδ⟩

end Pow

section Frozen

variable {κ₀ : ℂ} {h0 : κ₀ ≠ 0} {h1 : κ₀ ≠ 1} {κ : ℂ} (hκ : ‖κ - κ₀‖ < nodeKT_eps h0 h1)

/-- **For every frozen structure `Ψ_κ^* j` and every `d ≥ 1`** an atlas of `u_d` with discs in
the charts and glue data exist, and with `δ_n = n + 1` Propositions 4.23 (index `2 + 4d` at every
smooth point of the ball), 4.25 and 4.8 hold for `f_{u_d}` on a ball of positive radius. -/
theorem prop_4_23_s2F_frozen_powS {d : ℕ} (hd : d ≠ 0) :
    ∃ (A : SectionAtlas (E := E2) sphere3 (S2Deg.powS d)) (hA : DiscsInCharts A)
      (G : GlueData A),
      0 < s2EtaRad (nodeKT_jFrozen hκ) (S2Deg.contMDiff_powS d hd) hA ∧
      Prop_4_23 (ball 0 (s2EtaRad (nodeKT_jFrozen hκ) (S2Deg.contMDiff_powS d hd) hA))
        (s2F (nodeKT_jFrozen hκ) (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono) ⊥ ⊤
        (isScSmooth_s2F_etaJ (nodeKT_jFrozen hκ) (S2Deg.contMDiff_powS d hd) hA G _ _ _) ∧
      (∀ (x : (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1)
        (hx : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono).lvlSet
            (ball 0 (s2EtaRad (nodeKT_jFrozen hκ) (S2Deg.contMDiff_powS d hd) hA)) 1)
        (hs : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono).smoothLvl 1),
        scIndex (derivOpAt (isScSmooth_s2F_etaJ (nodeKT_jFrozen hκ) (S2Deg.contMDiff_powS d hd)
          hA G _ _ _) hx hs) = 2 + 4 * d) ∧
      Prop_4_25 (ball 0 (s2EtaRad (nodeKT_jFrozen hκ) (S2Deg.contMDiff_powS d hd) hA))
        (s2F (nodeKT_jFrozen hκ) (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono) ⊥ ⊤ ∧
      Prop_4_8 (ball 0 (s2EtaRad (nodeKT_jFrozen hκ) (S2Deg.contMDiff_powS d hd) hA))
        (s2F (nodeKT_jFrozen hκ) (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono) :=
  prop_4_23_s2F_etaJ_powS_all hd (s2ThUnit_jFrozen hκ)

end Frozen

/-- **The statements hold together for a structure that is not `j`**: for every `d ≥ 1` there
is a smooth almost complex structure `J ≠ j` on `S²` with `Θ = ½ (1 − j J)` invertible
everywhere, an atlas of `u_d` with discs in the charts and glue data such that, with
`δ_n = n + 1`, on a ball of positive radius, `f_{u_d}` satisfies Proposition 4.23 with index
`2 + 4d` (the index for `j` at the same degree), Proposition 4.25 and Proposition 4.8. -/
theorem prop_4_23_s2F_J_witness {d : ℕ} (hd : d ≠ 0) :
    ∃ (J : AlmostComplexStructure E2 S2) (A : SectionAtlas (E := E2) sphere3 (S2Deg.powS d))
      (hA : DiscsInCharts A) (G : GlueData A),
      J ≠ jStd ∧ S2ThUnit J ∧ 0 < s2EtaRad J (S2Deg.contMDiff_powS d hd) hA ∧
      Prop_4_23 (ball 0 (s2EtaRad J (S2Deg.contMDiff_powS d hd) hA))
        (s2F J (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤
        (isScSmooth_s2F_etaJ J (S2Deg.contMDiff_powS d hd) hA G _ _ _) ∧
      (∀ (x : (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1)
        (hx : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono).lvlSet (ball 0 (s2EtaRad J (S2Deg.contMDiff_powS d hd) hA)) 1)
        (hs : x ∈ (s2SecSc (S2Deg.contMDiff_powS d hd) hA s2EtaW8 s2EtaW8_nonneg
          s2EtaW8_mono).smoothLvl 1),
        scIndex (derivOpAt (isScSmooth_s2F_etaJ J (S2Deg.contMDiff_powS d hd) hA G _ _ _)
          hx hs) = 2 + 4 * d) ∧
      Prop_4_25 (ball 0 (s2EtaRad J (S2Deg.contMDiff_powS d hd) hA))
        (s2F J (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) ⊥ ⊤ ∧
      Prop_4_8 (ball 0 (s2EtaRad J (S2Deg.contMDiff_powS d hd) hA))
        (s2F J (S2Deg.contMDiff_powS d hd) hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) := by
  have h0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have h1 : (2 : ℂ) ≠ 1 := by norm_num
  have he := nodeKT_eps_pos h0 h1
  set κ : ℂ := 2 + ((nodeKT_eps h0 h1 / 2 : ℝ) : ℂ) with hκdef
  have hκ : ‖κ - 2‖ < nodeKT_eps h0 h1 := by
    rw [hκdef, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos he)]
    linarith
  have hne : κ ≠ 2 := by
    intro h
    have h2 : ((nodeKT_eps h0 h1 / 2 : ℝ) : ℂ) = 0 := by
      rw [hκdef] at h; linear_combination h
    have := (Complex.ofReal_eq_zero.1 h2)
    linarith
  obtain ⟨A, hA, G, hr, h423, hidx, h425, h48⟩ := prop_4_23_s2F_frozen_powS hκ hd
  exact ⟨nodeKT_jFrozen hκ, A, hA, G, nodeKT_jFrozen_ne_jStd hκ hne, s2ThUnit_jFrozen hκ, hr,
    h423, hidx, h425, h48⟩

end S2J

end S2DegLin

end GWMemoir
