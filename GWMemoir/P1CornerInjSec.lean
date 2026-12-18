import GWMemoir.P1CornerInjRd

/-!
# The corner charts: equal glued maps have equal readings

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69),
Theorem 2.49 (p. 50) and Definition 3.9 (p. 70), for the glued maps `p1CMap10`, `p1CMap01`,
`p1CMap11` of the corner charts of `M̄₀,₃(ℙ¹, 1)` (`GWMemoir.P1CornerGlueMap`) with the local
addition `p1NLoc`.

Let `η`, `η'` be sections along `c.fold` with equal glued maps of one type.  Then:

* on the cores (`GWMemoir.P1CornerGlueMap`, the `_core` lemmas) the maps are
  `M_κ ∘ exp_{c.fold}(η)`, so `η = η'` there (`M_κ` and `p1NLoc` are injective);
* in each glued neck the map is `φ⁻¹(b φ + nodeSec_G ζ)` (main–ghost node) or
  `φ⁻¹(nodeSec_G ζ)` (ghost–ghost node) (`GWMemoir.P1CornerGlueNeck`), so the glued sections
  `nodeSec_G β aⱼ ζⱼ`, `nodeSec_G β aⱼ ζⱼ'` of the readings agree on the image of `Z_{aⱼ}`.

The cores are the complements of the discs `|χ| ≤ e^{-2π}` at the ends of the glued nodes.

* **`p1ci_sec10`** (type `10`, `a₁ ≠ 0`): glued sections at the main–ghost node; `η = η'` on
  `A`, `B` off the discs at that node and on all of `C`;
* **`p1ci_sec01`** (type `01`, `a₂ ≠ 0`): glued sections at the ghost–ghost node on all of `S²`;
  `η = η'` on all of `A`, on `B` off the disc at `-e₂` and on `C` off the disc at `e₂`;
* **`p1ci_sec11`** (type `11`, `a₁, a₂ ≠ 0`): glued sections at both nodes; `η = η'` off the
  four discs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Auxiliary facts -/

/-- `φ⁻¹` is injective (its target is `S²` read in the chart at `e₂`, all of `E2`). -/
lemma p1ci_symm_inj {e e' : E2} (h : (φe).symm e = (φe).symm e') : e = e' := by
  have e2 := congrArg φe h
  rwa [PartialEquiv.right_inv _ (by rw [S2_target]; trivial),
    PartialEquiv.right_inv _ (by rw [S2_target]; trivial)] at e2

/-- `M_{c(a)}` maps `χ⁻¹(w / c(a))` to `χ⁻¹(w)`. -/
lemma p1ci_sc_div (a w : ℂ) :
    p1cgSc a (nodeU_chart.symm (w / nodeSa_c a)) = nodeU_chart.symm w := by
  rw [p1cgSc_chi, mul_div_cancel₀ _ (nodeSa_c_ne_zero a)]

/-- Off the discs at both ends of the first ghost: `e^{-2π} < |σ₁|`. -/
lemma p1ci_sig_lt {z : S2} (hz : ¬ nodeSa_disc z) (hr : ¬ nodeSa_disc (rotS ntFlip z)) :
    Real.exp (-2 * Real.pi) < ‖sig z‖ := by
  have e : sig z = nodeU_chart (rotS ntFlip z) := nt_holChart_one_eq_rot z
  rw [e]
  rcases (nodeSa_not_disc_iff _).1 hr with h | ⟨-, h⟩
  · refine absurd ?_ hz
    have hz2 : z = pt 2 := by
      rw [← p1cg_flip_flip z, h, ntFlip_rotS_neg_pt2]
    rw [hz2]; exact nodeSa_disc_pt2
  · exact h

variable (κ : p1Conf3)

/-! ## 2. Type `10` -/

section Ten

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2)
  {η η' : Section E2 chain3.X}

include hβ ha0₁ ha₁

/-- **Type `10`: equal glued maps have equal readings**: the glued sections at the main–ghost
node agree on the disc `|χ| < 1/2`, and `η = η'` on `A`, `B` off the discs `|χ| ≤ e^{-2π}` at the
node and on `C`. -/
theorem p1ci_sec10 (h : p1CMap10 p1NLoc κ β a₁ η = p1CMap10 p1NLoc κ β a₁ η') :
    (∀ p : ℝ × S1, 0 ≤ p.1 →
      nodeSec_G β a₁ (p1cgZeta1 η) (nodeU_chart.symm (nodeU_ep p)) =
        nodeSec_G β a₁ (p1cgZeta1 η') (nodeU_chart.symm (nodeU_ep p))) ∧
    (∀ z, ¬ nodeSa_disc z → η (NTSph.comp chain3.k 0 z) = η' (NTSph.comp chain3.k 0 z) ∧
      η (NTSph.comp chain3.k 1 z) = η' (NTSph.comp chain3.k 1 z)) ∧
    ∀ z, η (NTSph.comp chain3.k 2 z) = η' (NTSph.comp chain3.k 2 z) := by
  have hc := p1CMap10_core p1NLoc κ hβ ha0₁ ha₁ η
  have hc' := p1CMap10_core p1NLoc κ hβ ha0₁ ha₁ η'
  refine ⟨fun p hp => ?_, fun z hz => ⟨?_, ?_⟩, fun z => ?_⟩
  · set y := nodeU_chart.symm (nodeU_ep p / nodeSa_c a₁)
    have hSc : p1cgSc a₁ y = nodeU_chart.symm (nodeU_ep p) := p1ci_sc_div a₁ _
    have hy : p1cgSc a₁ y ≠ -pt 2 := by rw [hSc]; exact nodeSa_chi_symm_ne _
    have hρ : ‖φe (p1cgSc a₁ y)‖ < 1 := by rw [hSc]; exact p1np_phi_ep_lt hp p.2
    have e := p1Mob_injective κ (congrFun h (Sum.inl y))
    change p1cgGl10 (ntExp ntCentre3 p1NLoc η) β a₁ (Sum.inl y) =
      p1cgGl10 (ntExp ntCentre3 p1NLoc η') β a₁ (Sum.inl y) at e
    rw [p1cg10_neck (p1cgRead_loc η) β a₁ hy hρ, p1cg10_neck (p1cgRead_loc η') β a₁ hy hρ] at e
    have e2 := add_left_cancel (p1ci_symm_inj e)
    rwa [hSc] at e2
  · exact p1ci_eta_of_map00 κ (((hc.1 z hz).symm.trans (congrFun h _)).trans (hc'.1 z hz))
  · exact p1ci_eta_of_map00 κ
      (((hc.2.1 z hz ((p1cgRead_loc η).ghost 1 (by decide) z).1).symm.trans
        (congrFun h _)).trans (hc'.2.1 z hz ((p1cgRead_loc η').ghost 1 (by decide) z).1))
  · exact p1ci_eta_of_map00 κ (((hc.2.2 z).symm.trans (congrFun h _)).trans (hc'.2.2 z))

end Ten

/-! ## 3. Type `01` -/

section One

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a₂ : ℂ} (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2)
  {η η' : Section E2 chain3.X}

include hβ ha0₂ ha₂

/-- **Type `01`: equal glued maps have equal readings**: the glued sections at the ghost–ghost
node agree on all of `S²`, and `η = η'` on `A`, on `B` off the disc `r(|χ| ≤ e^{-2π})` at
`-e₂` and on `C` off the disc at `e₂`. -/
theorem p1ci_sec01 (h : p1CMap01 p1NLoc κ β a₂ η = p1CMap01 p1NLoc κ β a₂ η') :
    (∀ y, nodeSec_G β a₂ (p1cgZeta2 η) y = nodeSec_G β a₂ (p1cgZeta2 η') y) ∧
    (∀ z, η (NTSph.comp chain3.k 0 z) = η' (NTSph.comp chain3.k 0 z)) ∧
    ∀ z, ¬ nodeSa_disc z →
      η (NTSph.comp chain3.k 1 (rotS ntFlip z)) = η' (NTSph.comp chain3.k 1 (rotS ntFlip z)) ∧
        η (NTSph.comp chain3.k 2 z) = η' (NTSph.comp chain3.k 2 z) := by
  have hc := p1CMap01_core p1NLoc κ hβ ha0₂ ha₂ η
  have hc' := p1CMap01_core p1NLoc κ hβ ha0₂ ha₂ η'
  refine ⟨fun y => ?_, fun z => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · have e := p1Mob_injective κ (congrFun h (Sum.inr (gwIso_R y)))
    change p1cgGl01 (ntExp ntCentre3 p1NLoc η) β a₂ (Sum.inr (gwIso_R y)) =
      p1cgGl01 (ntExp ntCentre3 p1NLoc η') β a₂ (Sum.inr (gwIso_R y)) at e
    rw [p1cg01_neck (p1cgRead_loc η) β a₂, p1cg01_neck (p1cgRead_loc η') β a₂, gwIso_R_R] at e
    exact p1ci_symm_inj e
  · exact p1ci_eta_of_map00 κ (((hc.1 z).symm.trans (congrFun h _)).trans (hc'.1 z))
  · exact p1ci_eta_of_map00 κ (((hc.2.1 z hz).symm.trans (congrFun h _)).trans (hc'.2.1 z hz))
  · exact p1ci_eta_of_map00 κ
      (((hc.2.2 z hz ((p1cgRead_loc η).ghost 2 (by decide) z).1).symm.trans
        (congrFun h _)).trans (hc'.2.2 z hz ((p1cgRead_loc η').ghost 2 (by decide) z).1))

end One

/-! ## 4. Type `11` -/

section Two

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2)
  (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) {η η' : Section E2 chain3.X}

/-- On the image of `Z_{a₁}` in the `Ψ_{a₁}`-coordinate, `|χ| ≥ 1`. -/
lemma p1ci_one_le_chi {p : ℝ × S1} (hp : p.1 ≤ glLength a₁) :
    1 ≤ ‖nodeU_chart (nodeU_chart.symm (nodeU_ep p / nodeSa_c a₁))‖ := by
  rw [nodeSa_chi_chi_symm, norm_div, nodeU_norm_ep, nodeSa_norm_c,
    one_le_div (Real.exp_pos _), Real.exp_le_exp]
  nlinarith [Real.pi_pos]

include hβ ha0₁ ha₁ ha0₂ ha₂

/-- **Type `11`: equal glued maps have equal readings**: the glued sections at the main–ghost
node agree on the image of `Z_{a₁}`, those at the ghost–ghost node on the disc `|χ| < 1`, and
`η = η'` off the discs `|χ| ≤ e^{-2π}` at the ends of the two nodes. -/
theorem p1ci_sec11 (h : p1CMap11 p1NLoc κ β a₁ a₂ η = p1CMap11 p1NLoc κ β a₁ a₂ η') :
    (∀ p : ℝ × S1, p.1 ∈ Icc 0 (glLength a₁) →
      nodeSec_G β a₁ (p1cgZeta1 η) (nodeU_chart.symm (nodeU_ep p)) =
        nodeSec_G β a₁ (p1cgZeta1 η') (nodeU_chart.symm (nodeU_ep p))) ∧
    (∀ p : ℝ × S1, 0 ≤ p.1 →
      nodeSec_G β a₂ (p1cgZeta2 η) (nodeU_chart.symm (nodeU_ep p)) =
        nodeSec_G β a₂ (p1cgZeta2 η') (nodeU_chart.symm (nodeU_ep p))) ∧
    (∀ z, ¬ nodeSa_disc z → η (NTSph.comp chain3.k 0 z) = η' (NTSph.comp chain3.k 0 z)) ∧
    (∀ z, ¬ nodeSa_disc z → ¬ nodeSa_disc (rotS ntFlip z) →
      η (NTSph.comp chain3.k 1 z) = η' (NTSph.comp chain3.k 1 z)) ∧
    ∀ z, ¬ nodeSa_disc z → η (NTSph.comp chain3.k 2 z) = η' (NTSph.comp chain3.k 2 z) := by
  have hc := p1CMap11_core p1NLoc κ hβ ha0₁ ha₁ ha0₂ ha₂ η
  have hc' := p1CMap11_core p1NLoc κ hβ ha0₁ ha₁ ha0₂ ha₂ η'
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz => ?_⟩
  · set y := nodeU_chart.symm (nodeU_ep p / nodeSa_c a₁)
    have hSc : p1cgSc a₁ y = nodeU_chart.symm (nodeU_ep p) := p1ci_sc_div a₁ _
    have hy : p1cgSc a₁ y ≠ -pt 2 := by rw [hSc]; exact nodeSa_chi_symm_ne _
    have hρ : ‖φe (p1cgSc a₁ y)‖ < 1 := by rw [hSc]; exact p1np_phi_ep_lt hp.1 p.2
    have h2 : Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart y‖ := by
      refine le_trans ?_ (p1ci_one_le_chi hp.2)
      rw [Real.exp_le_one_iff]
      nlinarith [Real.pi_pos, four_lt_glLength ha0₂ ha₂]
    have e := p1Mob_injective κ (congrFun h y)
    change p1cgGl11 (ntExp ntCentre3 p1NLoc η) β a₁ a₂ y =
      p1cgGl11 (ntExp ntCentre3 p1NLoc η') β a₁ a₂ y at e
    rw [p1cg11_neck1 (p1cgRead_loc η) hβ a₁ a₂ h2 hy hρ,
      p1cg11_neck1 (p1cgRead_loc η') hβ a₁ a₂ h2 hy hρ] at e
    have e2 := add_left_cancel (p1ci_symm_inj e)
    rwa [hSc] at e2
  · set y := nodeU_chart.symm (nodeU_ep p)
    have hy : y ≠ -pt 2 := nodeSa_chi_symm_ne _
    have h1 : ‖nodeU_chart y‖ ≤ 1 := by
      rw [nodeSa_chi_chi_symm]; exact (nodeU_norm_ep_lt_one hp).le
    have e := p1Mob_injective κ (congrFun h y)
    change p1cgGl11 (ntExp ntCentre3 p1NLoc η) β a₁ a₂ y =
      p1cgGl11 (ntExp ntCentre3 p1NLoc η') β a₁ a₂ y at e
    rw [p1cg11_neck2 (p1cgRead_loc η) hβ ha0₁ ha₁ a₂ hy h1,
      p1cg11_neck2 (p1cgRead_loc η') hβ ha0₁ ha₁ a₂ hy h1] at e
    exact p1ci_symm_inj e
  · exact p1ci_eta_of_map00 κ (((hc.1 z hz).symm.trans (congrFun h _)).trans (hc'.1 z hz))
  · have hs := p1ci_sig_lt hz hr
    exact p1ci_eta_of_map00 κ
      (((hc.2.1 z hz hs ((p1cgRead_loc η).ghost 1 (by decide) z).1).symm.trans
        (congrFun h _)).trans (hc'.2.1 z hz hs ((p1cgRead_loc η').ghost 1 (by decide) z).1))
  · exact p1ci_eta_of_map00 κ
      (((hc.2.2 z hz ((p1cgRead_loc η).ghost 2 (by decide) z).1).symm.trans
        (congrFun h _)).trans (hc'.2.2 z hz ((p1cgRead_loc η').ghost 2 (by decide) z).1))

end Two

end GWMemoir
