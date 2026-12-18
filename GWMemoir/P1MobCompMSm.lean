import GWMemoir.P1MobCompMN

/-!
# Target composition on a tree chart: smallness from the norm

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (target
composition in the transitions between nodal charts), §3.1 (pp. 66–68, the norm of
`H^{3,δ₀}_c(c*TS²)`), and the Sobolev embedding `H³ ⊂ C⁰` on discs and on half-cylinders used in
§5.6 (`GWMemoir.Completeness`, `GWMemoir.CompletenessNodes`).

The target composition `mcPhi` of `GWMemoir.P1MobCompN` reads the section only where the pieces
of its partition of unity live: on the discs `r² < b₁` (`mcMu ≠ 0`), on the necks `s ≥ s₀ + 3/8`
and at the nodal points.  Here:

* `MobSmallS C r η`: the coordinates of `η` are `< r` on the discs `r² ≤ mmBD C`
  (`mmBD C = max b₁ (1/16) < 1/8`, which contains the cores `r² ≤ 1/16` of the cover of the
  atlas), on the necks `s ≥ s₀ + 3/8` and at the nodal points;
* **`mcPhi_targetS`**: `mcPhi_target` with `MobSmallS` in place of `MobSmall`;
* **`mobSmallS_of_norm`**: a constant `mmKs C` (from the Sobolev bound `|h| ≤ 3 ‖h‖_{H³}`, the
  lower bound `discCut ≥ mmCut C > 0` on `r² ≤ mmBD C`, and `β(s) ≥ β(3/8)` on the necks) with
  `MobSmallS C r η` for every continuous section `η` with representative `x` and
  `mmKs C · ‖x‖ < r`; the bound is uniform up to the nodal points (the neck coordinates are bounded
  by the asymptotic constant and the remainder, both blocks of `x`);
* **`mcMob_target_norm`**: for the readings `mcMobN C F` of a family `g_w` of maps of `S²`
  (`GWMemoir.P1MobCompMN`), `‖w‖ < mmRad C F` and `‖x‖ < mmRad C F / mmKs C`,
  `mcPhi (mcMobN C F) (w, x)` holds the blocks of `y ↦ Θ_w(y, η(y))`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-! ## 1. Smallness on the supports of the pieces -/

section Small

/-- The radius `max b₁ (1/16) < 1/8` of the discs on which the section is read. -/
def mmBD : ℝ := max (mcB1 C) (1 / 16)

lemma mmBD_lt : mmBD C < 1 / 8 :=
  max_lt ((mcB1_lt_B2 C).trans (mcB2_lt C)) (by norm_num)

/-- **`η` has coordinates `< r`** on the discs `r² ≤ mmBD C`, on the necks `s ≥ s₀ + 3/8` and at
the nodal points. -/
def MobSmallS (r : ℝ) (η : Section E2 T.X) : Prop :=
  (∀ i q, mcR2 q ≤ mmBD C → ∀ l, |crd l (secAt c.fold (C.A.center i) η
    (T.X.discPt (C.A.center i) (C.A.ε i) q))| < r) ∧
  (∀ j (p : ℝ × ℝ), C.A.s0 j + 3 / 8 ≤ p.1 → ∀ l,
    |crd l (secAt c.fold (C.A.node j) η (T.X.polar (C.A.hol j) p))| < r) ∧
  ∀ j l, |crd l (η (C.A.node j))| < r

variable {C} in
/-- **Target composition on the blocks under `MobSmallS`.** -/
theorem mcPhi_targetS {d : ℕ} (D : MobN C d) {Θ : (Fin d → ℝ) → T.X.S → E2 → E2} {r : ℝ}
    (hR : D.Reads Θ r) {w : Fin d → ℝ} (hw : ‖w‖ < r) {η : Section E2 T.X} {x : (mcB C) 0}
    (hx : IsRep (A := C.ntAtlas) η x) (hs : MobSmallS C r η) :
    IsRep (A := C.ntAtlas) (fun y => Θ w y (η y)) (mcPhi D (w, x)) :=
  mcPhi_rep D w hx
    (fun i q hμ => hR.1 i w q _ hw (mcMu_discD C hμ)
      (hs.1 i q ((mcMu_r2 C hμ).le.trans (le_max_left _ _))))
    (fun j p hp => hR.2.1 j w p _ hw (by linarith) (hs.2.1 j p hp))
    (fun j => hR.2.2 j w _ hw (hs.2.2 j))

end Small

/-! ## 2. The bound by the norm -/

section Norm

/-- The lower bound of `discCut` on `r² ≤ mmBD C`. -/
def mmCut : ℝ := Real.smoothTransition (2 - 16 * mmBD C)

lemma mmCut_pos : 0 < mmCut C :=
  Real.smoothTransition.pos_of_pos (by linarith [mmBD_lt C])

lemma mmCut_le {q : ℝ × ℝ} (hq : mcR2 q ≤ mmBD C) : mmCut C ≤ discCut q :=
  Real.smoothTransition.monotone (by
    change 2 - 16 * mmBD C ≤ 2 - 16 * mcR2 q
    linarith)

lemma mmB38_pos : 0 < Real.smoothTransition (3 / 8) :=
  Real.smoothTransition.pos_of_pos (by norm_num)

/-- **The constant of the bound**: `1 + 3/mmCut + 3/β(3/8)`. -/
def mmKs : ℝ := 1 + 3 / mmCut C + 3 / Real.smoothTransition (3 / 8)

lemma mmKs_pos : 0 < mmKs C := by
  have := mmCut_pos C
  have := mmB38_pos
  unfold mmKs
  positivity

variable {C}

lemma mm_norm_disc {x : (blocks C.A C.δ C.h0 C.hmono) 0} (i : Fin C.A.nd)
    (l : Fin (Module.finrank ℝ E2)) : ‖discBlock x i l‖ ≤ ‖x‖ :=
  (norm_le_pi_norm (x.1) (i, l)).trans (norm_fst_le x)

lemma mm_norm_neck {x : (blocks C.A C.δ C.h0 C.hmono) 0} (j : Fin C.A.nn)
    (l : Fin (Module.finrank ℝ E2)) : ‖neckBlock x j l‖ ≤ ‖x‖ :=
  (norm_le_pi_norm (x.2) (j, l)).trans (norm_snd_le x)

/-- **The sup bounds by the norm**, uniform up to the nodal points: for a continuous section `η`
with representative `x`, the coordinates of `η` are `≤ mmKs C · ‖x‖` on the discs `r² ≤ mmBD C`,
on the necks `s ≥ s₀ + 3/8` and at the nodal points. -/
theorem mm_bound {η : Section E2 T.X} {x : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hc : IsContSection c.fold η) (hx : IsRep (A := C.ntAtlas) η x) :
    (∀ i q, mcR2 q ≤ mmBD C → ∀ l, |crd l (secAt c.fold (C.A.center i) η
      (T.X.discPt (C.A.center i) (C.A.ε i) q))| ≤ mmKs C * ‖x‖) ∧
    (∀ j (p : ℝ × ℝ), C.A.s0 j + 3 / 8 ≤ p.1 → ∀ l,
      |crd l (secAt c.fold (C.A.node j) η (T.X.polar (C.A.hol j) p))| ≤ mmKs C * ‖x‖) ∧
    ∀ j l, |crd l (η (C.A.node j))| ≤ mmKs C * ‖x‖ := by
  have hcut := mmCut_pos C
  have hb := mmB38_pos
  have hxn := norm_nonneg x
  have hK1 : ‖x‖ ≤ mmKs C * ‖x‖ := by
    have : 1 ≤ mmKs C := by
      unfold mmKs
      have : 0 ≤ 3 / mmCut C := by positivity
      have : 0 ≤ 3 / Real.smoothTransition (3 / 8) := by positivity
      linarith
    nlinarith
  have hnode : ∀ j l, |crd l (η (C.A.node j))| ≤ ‖x‖ := fun j l => by
    have e : crd l (η (C.A.node j)) = (neckBlock x j l).1 := ((hx.2 j l).1).symm
    rw [e, ← Real.norm_eq_abs]
    exact (norm_fst_le _).trans (mm_norm_neck j l)
  refine ⟨fun i q hq l => ?_, fun j p hp l => ?_, fun j l => (hnode j l).trans hK1⟩
  · have hqD : q ∈ discD := lt_of_le_of_lt hq (mmBD_lt C)
    have h1 := abs_le_of_ae_eq_three (discBlock x i l) isOpen_discD discD_sub
      (continuousOn_discRep C.ntAtlas c.contMDiff_fold.continuous hc i l) (hx.1 i l) q hqD
    have e : discRep C.ntAtlas i l η q = discCut q *
        crd l (secAt c.fold (C.A.center i) η (T.X.discPt (C.A.center i) (C.A.ε i) q)) := rfl
    rw [e, abs_mul, abs_of_pos (discCut_pos hqD)] at h1
    have h2 := mm_norm_disc (x := x) i l
    have h3 : mmCut C * |crd l (secAt c.fold (C.A.center i) η
        (T.X.discPt (C.A.center i) (C.A.ε i) q))| ≤ 3 * ‖x‖ :=
      (mul_le_mul_of_nonneg_right (mmCut_le C hq) (abs_nonneg _)).trans (by linarith)
    have h4 : |crd l (secAt c.fold (C.A.center i) η
        (T.X.discPt (C.A.center i) (C.A.ε i) q))| ≤ 3 / mmCut C * ‖x‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcut]; linarith
    have h5 : 3 / mmCut C * ‖x‖ ≤ mmKs C * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ hxn
      unfold mmKs
      have : 0 ≤ 3 / Real.smoothTransition (3 / 8) := by positivity
      linarith
    linarith
  · have hp1 : (0 : ℝ) < p.1 - C.A.s0 j := by linarith
    have h1 := abs_le_of_ae_eq_half (neckBlock x j l).2
      (continuousOn_neckRep C.ntAtlas c.contMDiff_fold.continuous hc j l)
      (fun s t => neckRep_add_one C.ntAtlas j l η s t) ((hx.2 j l).2)
      (p := (p.1 - C.A.s0 j, p.2)) hp1
    set V := crd l (secAt c.fold (C.A.node j) η (T.X.polar (C.A.hol j) p))
    have e : neckRep C.ntAtlas j l η (p.1 - C.A.s0 j, p.2) =
        Real.smoothTransition (p.1 - C.A.s0 j) * (V - crd l (η (C.A.node j))) := by
      have hp' : (p.1 - C.A.s0 j + C.A.s0 j, p.2) = p := by
        rw [sub_add_cancel]
      change Real.smoothTransition (p.1 - C.A.s0 j) *
        (crd l (tangentCoordChange 𝓘(ℝ, E2)
          (c.fold (T.X.polar (C.A.hol j) (p.1 - C.A.s0 j + C.A.s0 j, p.2)))
          (c.fold (C.A.node j))
          (c.fold (T.X.polar (C.A.hol j) (p.1 - C.A.s0 j + C.A.s0 j, p.2)))
          (η (T.X.polar (C.A.hol j) (p.1 - C.A.s0 j + C.A.s0 j, p.2)))) -
          crd l (η (C.A.node j))) = _
      rw [hp']
    rw [e, abs_mul, abs_of_pos (Real.smoothTransition.pos_of_pos hp1)] at h1
    have hβ : Real.smoothTransition (3 / 8) ≤ Real.smoothTransition (p.1 - C.A.s0 j) :=
      Real.smoothTransition.monotone (by linarith)
    have h2 : ‖(neckBlock x j l).2‖ ≤ ‖x‖ := (norm_snd_le _).trans (mm_norm_neck j l)
    have h3 : Real.smoothTransition (3 / 8) * |V - crd l (η (C.A.node j))| ≤ 3 * ‖x‖ :=
      (mul_le_mul_of_nonneg_right hβ (abs_nonneg _)).trans (by linarith)
    have h4 : |V - crd l (η (C.A.node j))| ≤ 3 / Real.smoothTransition (3 / 8) * ‖x‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]; linarith
    have h5 := abs_sub_abs_le_abs_sub V (crd l (η (C.A.node j)))
    have h6 := hnode j l
    have h7 : ‖x‖ + 3 / Real.smoothTransition (3 / 8) * ‖x‖ ≤ mmKs C * ‖x‖ := by
      have : 0 ≤ 3 / mmCut C * ‖x‖ := by positivity
      unfold mmKs
      nlinarith
    linarith

/-- **Smallness from the norm**: `mmKs C · ‖x‖ < r` gives `MobSmallS C r η`. -/
theorem mobSmallS_of_norm {η : Section E2 T.X} {x : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hc : IsContSection c.fold η) (hx : IsRep (A := C.ntAtlas) η x) {r : ℝ}
    (hr : mmKs C * ‖x‖ < r) : MobSmallS C r η := by
  obtain ⟨h1, h2, h3⟩ := mm_bound hc hx
  exact ⟨fun i q hq l => (h1 i q hq l).trans_lt hr, fun j p hp l => (h2 j p hp l).trans_lt hr,
    fun j l => (h3 j l).trans_lt hr⟩

lemma mm_norm_small {x : (blocks C.A C.δ C.h0 C.hmono) 0} {r : ℝ} (hx : ‖x‖ < r / mmKs C) :
    mmKs C * ‖x‖ < r := by
  rw [lt_div_iff₀ (mmKs_pos C)] at hx
  linarith

end Norm

/-! ## 3. Target composition by a family of maps of `S²` -/

section Mob

variable {d : ℕ} (F : P1McFam d)

/-- **Target composition by `g_w` for `‖x‖` small**: for `‖w‖ < mmRad C F` and a continuous
section `η` with representative `x`, `‖x‖ < mmRad C F / mmKs C`, `mcPhi (mcMobN C F) (w, x)` holds
the blocks of `y ↦ Θ_w(y, η(y))`. -/
theorem mcMob_target_norm (hN : MobNeckIn C) {w : Fin d → ℝ} (hw : ‖w‖ < mmRad C F)
    {η : Section E2 T.X} {x : (mcB C) 0} (hc : IsContSection c.fold η)
    (hx : IsRep (A := C.ntAtlas) η x) (hxn : ‖x‖ < mmRad C F / mmKs C) :
    IsRep (A := C.ntAtlas) (fun y => mmTh F w (c.fold y) (η y)) (mcPhi (mcMobN C F) (w, x)) :=
  mcPhi_targetS (mcMobN C F) (mcMobN_reads C F hN) hw hx
    (mobSmallS_of_norm hc hx (mm_norm_small hxn))

end Mob

end GWMemoir
