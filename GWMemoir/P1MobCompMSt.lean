import GWMemoir.P1MobCompMSm

/-!
# Target composition on a tree chart: the spaces `H^{3,δ₀}_c` and `E_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (target
composition in the transitions between nodal charts), §3.1 (the spaces `H^{3,δ₀}_c(c*TS²)` and
`E_c`, the sections vanishing at the stabilization points `σ_l`).

For a chart `C : NTChart T c` whose necks are mapped into `|φ| < 1` (`MobNeckIn C`) and a smooth
family `g_w` of maps of `S²` (`P1McFam`), with `Θ_w(y, v) = ex_{c(y)}⁻¹(g_w(ex_{c(y)} v))`:

* `mm_img`: for `‖w‖ < mmRad C F` and `MobSmallS C (mmRad C F) η`, `g_w(ex_{c(y)} η(y))` lies in
  the image of `ex_{c(y)}` at every point `y` (cover of the atlas: cores of the discs, necks
  `s ≥ s₀ + 1`, nodal points);
* `mm_cont`, `mm_match`: then `y ↦ Θ_w(y, η(y))` is continuous along `c` and matching when `η`
  is (continuity from that of the chart reading `mmR` on its open domain);
* **`mcMob_mem_ntFu`**: `mcPhi (mcMobN C F)` maps
  `{‖w‖ < mmRad} × {x ∈ H^{3,δ₀}_c, ‖x‖ < mmRad/mmKs}` into `H^{3,δ₀}_c`;
* **`mcMob_mem_ntEu`** (the moved constraint): for `x` with section `η`, the image lies in `E_c`
  iff `g_w(ex_{c(σ_l)} η(σ_l)) = c(σ_l)` for all `l`; **`mcMob_mem_ntEu_fix`**: for `x ∈ E_c`
  and `g_w` fixing the points `c(σ_l)`, the image lies in `E_c`.

The family `mmFam` (`g_w = M_{(e₀, e₁, Q(w))}`, `Q(w) = φ⁻¹(w/√(1+w²) · b)` in the chart at `e₂`)
fixes `e₀` and `e₁` and moves `e₂` for `w ≠ 0`; on `sphTree2` at `ntCentre2` (`c(σ) = e₁`) and on
`chain3` at `ntCentre3` (`c(σ_l) = e₀, e₁`) it gives `mcPhi (mcMobN C mmFam)` mapping a
neighbourhood of `0` in `ℝ × E_c` into `E_c` (`mcMob_ntEu_sphTree2`, `mcMob_ntEu_chain3`).

For a transition between two nodal charts at different centres (Lemmas 3.14–3.17) the family
`g_w = M_{c'}⁻¹ M_c` moves the points `c(σ_l)`: then `mcMob_mem_ntEu` is the form of the
constraint that applies, and the transition has, in addition, to change the parameter `a` so
that the new stabilization points are hit, i.e. solve `ex_{c(σ'_l)}(η(σ'_l)) = g_w⁻¹(c'(σ'_l))`
(the implicit function `λ(a, η)` of the memoir); that step is not taken here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The image condition, continuity and matching -/

section Sec

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) {d : ℕ} (F : P1McFam d)

/-- **`g_w(ex_{c(y)} η(y))` lies in the image of `ex_{c(y)}` everywhere** for `‖w‖ < mmRad C F`
and `η` with coordinates `< mmRad C F` on the supports of the pieces. -/
theorem mm_img (hN : MobNeckIn C) {w : Fin d → ℝ} (hw : ‖w‖ < mmRad C F) {η : Section E2 T.X}
    (hs : MobSmallS C (mmRad C F) η) (y : T.X.S) :
    F.g (w, p1NLoc.ex ⟨c.fold y, η y⟩) ∈ p1NLocImg (c.fold y) := by
  rcases C.A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · have hp' : mcR2 p ≤ mmBD C := (show mcR2 p ≤ 1 / 16 from hp).trans (le_max_right _ _)
    obtain ⟨h1, h2⟩ := mmRad_disc C F i hw (hs.1 i p hp')
    have hK : p ∈ KP := by
      change p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16
      linarith
    exact mm_disc_img C F i hK (by linarith [mmEpsD_pos C F i])
      (h2.trans (by linarith [mmEpsD_pos C F i]))
  · obtain ⟨h1, h2⟩ := mmRad_cap C F hw (hs.2.2 j)
    have e : c.fold (C.A.node j) = pt 2 := C.fold_node j
    rw [e]
    have hs' : (pt 2 : S2) ∈ (φp).source := mem_extChartAt_source _
    have h0 : ‖φp (pt 2 : S2)‖ < 1 := by rw [gwIso_extChartAt_self, norm_zero]; exact one_pos
    have hid : tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (η (C.A.node j)) =
        η (C.A.node j) := tangentCoordChange_self (mem_extChartAt_source _)
    exact (mm_neck F hs' h0 h1 (by rw [hid]; exact h2)).2
  · have hp3 : C.A.s0 j + 3 / 8 ≤ p.1 := by linarith
    have hp0 : C.A.s0 j ≤ p.1 := by linarith
    obtain ⟨h1, h2⟩ := mmRad_cap C F hw (hs.2.1 j p hp3)
    have hx := C.fold_polar j p hp0
    have hφ := hN j p hp0
    set y := T.X.polar (C.A.hol j) p
    have e : c.fold (C.A.node j) = pt 2 := C.fold_node j
    change ‖tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (c.fold (C.A.node j)) (c.fold y) (η y)‖ ≤ 1
      at h2
    rw [e] at h2
    exact (mm_neck F hx hφ h1 h2).2

/-- **`y ↦ Θ_w(y, η(y))` is continuous along `c`** when `η` is and the image condition holds. -/
theorem mm_cont {w : Fin d → ℝ} {η : Section E2 T.X} (hc : IsContSection c.fold η)
    (himg : ∀ y, F.g (w, p1NLoc.ex ⟨c.fold y, η y⟩) ∈ p1NLocImg (c.fold y)) :
    IsContSection c.fold (fun y => mmTh F w (c.fold y) (η y)) := by
  intro x
  set z := c.fold x
  have hsrc : IsOpen (c.fold ⁻¹' (extChartAt 𝓘(ℝ, E2) z).source) :=
    c.contMDiff_fold.continuous.isOpen_preimage _ (isOpen_extChartAt_source _)
  have hxs : x ∈ c.fold ⁻¹' (extChartAt 𝓘(ℝ, E2) z).source := mem_extChartAt_source z
  set G : T.X.S → (Fin d → ℝ) × E2 × E2 := fun y =>
    (w, extChartAt 𝓘(ℝ, E2) z (c.fold y),
      tangentCoordChange 𝓘(ℝ, E2) (c.fold y) z (c.fold y) (η y))
  have hG : ContinuousAt G x := by
    refine continuousAt_const.prodMk (ContinuousAt.prodMk ?_ (hc x))
    have hc0 : ContinuousAt (extChartAt 𝓘(ℝ, E2) z) (c.fold x) := continuousAt_extChartAt z
    have hc1 : ContinuousAt c.fold x := c.contMDiff_fold.continuous.continuousAt
    exact ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E2) z) (f := c.fold) hc0 hc1
  have hz : z ∈ (extChartAt 𝓘(ℝ, E2) z).source := mem_extChartAt_source z
  have hGx : G x ∈ mmO F z := by
    rw [mem_mmO_iff]
    have h1 : lbq z (extChartAt 𝓘(ℝ, E2) z z) = z := (extChartAt 𝓘(ℝ, E2) z).left_inv hz
    have h2 : lbv z (extChartAt 𝓘(ℝ, E2) z z,
        tangentCoordChange 𝓘(ℝ, E2) z z z (η x)) = η x := by
      simp only [lbv]
      rw [h1]
      exact s2_tcc_inv z z hz (η x)
    change F.g (w, p1NLoc.ex ⟨lbq z (extChartAt 𝓘(ℝ, E2) z z), lbv z (extChartAt 𝓘(ℝ, E2) z z,
        tangentCoordChange 𝓘(ℝ, E2) z z z (η x))⟩) ∈ p1NLocImg (lbq z (extChartAt 𝓘(ℝ, E2) z z))
    rw [h2, h1]
    exact himg x
  have hR : ContinuousAt (mmR F z) (G x) :=
    (contDiffOn_mmR F z).continuousOn.continuousAt ((isOpen_mmO F z).mem_nhds hGx)
  refine (hR.comp hG).congr ?_
  filter_upwards [hsrc.mem_nhds hxs] with y hy
  exact mmR_read F z hy w (η y)

/-- `y ↦ Θ_w(y, η(y))` is matching when `η` is. -/
theorem mm_match {w : Fin d → ℝ} {η : Section E2 T.X} (hm : IsMatchingSection T.X η) :
    IsMatchingSection T.X (fun y => mmTh F w (c.fold y) (η y)) := by
  intro x y h
  change mmTh F w (c.fold x) (η x) = mmTh F w (c.fold y) (η y)
  rw [c.fold_matching h]
  exact congrArg _ (hm x y h)

end Sec

/-! ## 2. Into `H^{3,δ₀}_c` and `E_c` -/

section Spaces

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} {C : NTChart T c} {d : ℕ} (F : P1McFam d)

/-- **Into `H^{3,δ₀}_c`**: for `‖w‖ < mmRad C F` and `x ∈ H^{3,δ₀}_c` with
`‖x‖ < mmRad C F / mmKs C`, `mcPhi (mcMobN C F) (w, x) ∈ H^{3,δ₀}_c`. -/
theorem mcMob_mem_ntFu (hN : MobNeckIn C) {w : Fin d → ℝ} (hw : ‖w‖ < mmRad C F)
    {x : (mcB C) 0} (hx : x ∈ ntFu C) (hxn : ‖x‖ < mmRad C F / mmKs C) :
    mcPhi (mcMobN C F) (w, x) ∈ ntFu C := by
  obtain ⟨η, hc, hm, hr⟩ := (mem_ntFu_iff C).1 hx
  have hs := mobSmallS_of_norm hc hr (mm_norm_small hxn)
  exact mcPhi_mem_ntFu (mcMobN C F) (mcMob_target_norm C F hN hw hc hr hxn)
    (mm_cont F hc (mm_img C F hN hw hs)) (mm_match F hm)

/-- **The moved constraint**: for `x` with continuous matching section `η`, small as in
`mcMob_mem_ntFu`, `mcPhi (mcMobN C F) (w, x) ∈ E_c` as soon as
`g_w(ex_{c(σ_l)} η(σ_l)) = c(σ_l)` for all `l`; and the section `y ↦ Θ_w(y, η(y))` of the image
vanishes at `σ_l` exactly when `g_w(ex_{c(σ_l)} η(σ_l)) = c(σ_l)`. -/
theorem mcMob_mem_ntEu (hN : MobNeckIn C) {w : Fin d → ℝ} (hw : ‖w‖ < mmRad C F)
    {η : Section E2 T.X} {x : (mcB C) 0} (hc : IsContSection c.fold η)
    (hm : IsMatchingSection T.X η) (hr : IsRep (A := C.ntAtlas) η x)
    (hxn : ‖x‖ < mmRad C F / mmKs C) :
    (∀ l, mmTh F w (c.fold (C.σ l)) (η (C.σ l)) = 0 ↔
        F.g (w, p1NLoc.ex ⟨c.fold (C.σ l), η (C.σ l)⟩) = c.fold (C.σ l)) ∧
      ((∀ l, F.g (w, p1NLoc.ex ⟨c.fold (C.σ l), η (C.σ l)⟩) = c.fold (C.σ l)) →
        mcPhi (mcMobN C F) (w, x) ∈ ntEu C) := by
  have hs := mobSmallS_of_norm hc hr (mm_norm_small hxn)
  have himg := mm_img C F hN hw hs
  have hiff : ∀ l, mmTh F w (c.fold (C.σ l)) (η (C.σ l)) = 0 ↔
      F.g (w, p1NLoc.ex ⟨c.fold (C.σ l), η (C.σ l)⟩) = c.fold (C.σ l) :=
    fun l => mmTh_eq_zero_iff F (himg (C.σ l))
  refine ⟨hiff, fun hfix => ?_⟩
  exact mcPhi_mem_ntEu (mcMobN C F) (mcMob_target_norm C F hN hw hc hr hxn)
    (mm_cont F hc himg) (mm_match F hm) fun l => (hiff l).2 (hfix l)

/-- **Into `E_c` when `g_w` fixes the points `c(σ_l)`**: for `‖w‖ < mmRad C F` and `x ∈ E_c`
with `‖x‖ < mmRad C F / mmKs C`, `mcPhi (mcMobN C F) (w, x) ∈ E_c`. -/
theorem mcMob_mem_ntEu_fix (hN : MobNeckIn C) {w : Fin d → ℝ} (hw : ‖w‖ < mmRad C F)
    (hfix : ∀ l, F.g (w, c.fold (C.σ l)) = c.fold (C.σ l))
    {x : (mcB C) 0} (hx : x ∈ ntEu C) (hxn : ‖x‖ < mmRad C F / mmKs C) :
    mcPhi (mcMobN C F) (w, x) ∈ ntEu C := by
  obtain ⟨η, hc, hm, hr, hσ⟩ := (mem_ntEu_iff C).1 hx
  refine (mcMob_mem_ntEu F hN hw hc hm hr hxn).2 fun l => ?_
  have e : p1NLoc.ex ⟨c.fold (C.σ l), η (C.σ l)⟩ = c.fold (C.σ l) := by
    rw [hσ l]
    exact p1NLocEx_zero _
  rw [e]
  exact hfix l

end Spaces

/-! ## 3. A family fixing `e₀` and `e₁` -/

section Fam

/-- `w ↦ w/√(1 + w²)`, with values in `(-1, 1)`. -/
def mmT (w : Fin 1 → ℝ) : ℝ := w 0 / Real.sqrt (1 + w 0 ^ 2)

lemma mm_sqrt_pos (w : Fin 1 → ℝ) : 0 < Real.sqrt (1 + w 0 ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

lemma abs_mmT_lt (w : Fin 1 → ℝ) : |mmT w| < 1 := by
  rw [mmT, abs_div, abs_of_pos (mm_sqrt_pos w), div_lt_one (mm_sqrt_pos w)]
  rw [show |w 0| = Real.sqrt (w 0 ^ 2) from (Real.sqrt_sq_eq_abs _).symm]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

lemma contDiff_mmT : ContDiff ℝ ∞ mmT := by
  have h0 : ContDiff ℝ ∞ fun w : Fin 1 → ℝ => w 0 := contDiff_apply ℝ ℝ (0 : Fin 1)
  exact h0.div ((contDiff_const.add (h0.pow 2)).sqrt fun w => by positivity)
    fun w => (mm_sqrt_pos w).ne'

lemma mmT_ne_zero {w : Fin 1 → ℝ} (hw : w ≠ 0) : mmT w ≠ 0 := by
  have h0 : w 0 ≠ 0 := fun h => hw (funext fun i => by fin_cases i; exact h)
  exact div_ne_zero h0 (mm_sqrt_pos w).ne'

/-- The unit vector `b = (1, 0)` of `ℝ²`. -/
def mmBv : E2 := EuclideanSpace.single 0 1

lemma norm_mmBv : ‖mmBv‖ = 1 := by simp [mmBv]

/-- **The moving point** `Q(w) = φ⁻¹(w/√(1+w²) · b)` in the chart at `e₂`. -/
def mmQ (w : Fin 1 → ℝ) : S2 := (φp).symm (mmT w • mmBv)

lemma contMDiff_mmQ : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E2) ∞ mmQ := by
  have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (φp).symm := fun X =>
    (contMDiffOn_extChartAt_symm (n := ∞) (pt 2 : S2)).contMDiffAt
      ((isOpen_extChartAt_target _).mem_nhds (s2_mem_target _ X))
  exact h1.comp (contDiff_mmT.smul contDiff_const).contMDiff

lemma mmQ_zero : mmQ 0 = pt 2 := by
  have h : mmT 0 = 0 := by simp [mmT]
  rw [mmQ, h, zero_smul]
  have h0 := (φp).left_inv (mem_extChartAt_source (pt 2 : S2))
  rwa [gwIso_extChartAt_self] at h0

lemma mm_chart_mmQ (w : Fin 1 → ℝ) : φp (mmQ w) = mmT w • mmBv :=
  (φp).right_inv (s2_mem_target _ _)

lemma mmQ_ne {k : Fin 3} (hk : ((pt k : S2) : E3) 2 = 0) (w : Fin 1 → ℝ) : mmQ w ≠ pt k := by
  intro h
  have hs : (pt k : S2) ∈ (φp).source := h ▸ s2_symm_mem_source _ _
  have hφ : ‖φp (pt k : S2)‖ < 1 := by
    rw [← h, mm_chart_mmQ, norm_smul, norm_mmBv, mul_one, Real.norm_eq_abs]
    exact abs_mmT_lt w
  have h1 := mm_inner_ge hs hφ
  rw [real_inner_comm, p1ngA_inner_pt2, hk] at h1
  norm_num at h1

lemma pt0_two : ((pt 0 : S2) : E3) 2 = 0 := by simp [pt]
lemma pt1_two : ((pt 1 : S2) : E3) 2 = 0 := by simp [pt]

/-- **The path** `w ↦ (e₀, e₁, Q(w))` in `Conf₃`. -/
def mmPath (w : Fin 1 → ℝ) : p1Conf3 :=
  ⟨(pt 0, pt 1, mmQ w), fun h => absurd (pt_injective h) (by decide),
    fun h => mmQ_ne pt0_two w h.symm, fun h => mmQ_ne pt1_two w h.symm⟩

lemma contMDiff_mmPath : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) p1I3 ∞ mmPath := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_mmQ)

lemma mmPath_zero : mmPath 0 = p1Std := by
  apply Subtype.ext
  change (pt 0, pt 1, mmQ 0) = (pt 0, pt 1, pt 2)
  rw [mmQ_zero]

/-- **The Möbius family** `g_w = M_{(e₀, e₁, Q(w))}`. -/
def mmFam : P1McFam 1 := p1mcMob mmPath contMDiff_mmPath mmPath_zero

theorem mmFam_fix0 (w : Fin 1 → ℝ) : mmFam.g (w, pt 0) = pt 0 :=
  p1Mob_eval (mmPath w) 0

theorem mmFam_fix1 (w : Fin 1 → ℝ) : mmFam.g (w, pt 1) = pt 1 :=
  p1Mob_eval (mmPath w) 1

/-- **`g_w` moves `e₂` for `w ≠ 0`.** -/
theorem mmFam_move {w : Fin 1 → ℝ} (hw : w ≠ 0) : mmFam.g (w, pt 2) ≠ pt 2 := by
  have e : mmFam.g (w, pt 2) = mmQ w := p1Mob_eval (mmPath w) 2
  rw [e]
  intro h
  have h1 := mm_chart_mmQ w
  rw [h, gwIso_extChartAt_self] at h1
  have h2 : ‖mmT w • mmBv‖ = 0 := by rw [← h1, norm_zero]
  rw [norm_smul, norm_mmBv, mul_one, norm_eq_zero] at h2
  exact mmT_ne_zero hw h2

end Fam

/-! ## 4. On `sphTree2` and on `chain3` -/

section Ex

/-- **On `sphTree2`**: a chart at `ntCentre2` (local addition `p1NLoc`, stabilization point
`σ` with `c(σ) = e₁`) on which `mcPhi (mcMobN C mmFam)` maps
`{‖w‖ < mmRad} × {x ∈ E_c, ‖x‖ < mmRad/mmKs}` into `E_c`. -/
theorem mcMob_ntEu_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, C.L = p1NLoc ∧ MobNeckIn C ∧
      ∀ w : Fin 1 → ℝ, ‖w‖ < mmRad C mmFam → ∀ x : (mcB C) 0, x ∈ ntEu C →
        ‖x‖ < mmRad C mmFam / mmKs C → mcPhi (mcMobN C mmFam) (w, x) ∈ ntEu C := by
  obtain ⟨C, -, hL, -, -, e, hσ⟩ := nt_exists_chart_sphTree2
  have hN := mobNeckIn_std C
  refine ⟨C, hL, hN, fun w hw x hx hxn => mcMob_mem_ntEu_fix mmFam hN hw (fun l => ?_) hx hxn⟩
  have h1 : ntCentre2.fold (C.σ l) = pt 1 := by
    rw [hσ, comp_apply, ntSig2_eq, ntCentre2_fold, p1NFold_inl]
  change mmFam.g (w, ntCentre2.fold (C.σ l)) = ntCentre2.fold (C.σ l)
  rw [h1]
  exact mmFam_fix1 w

/-- **On `chain3`**: as `mcMob_ntEu_sphTree2`, at `ntCentre3`, whose stabilization points have
`c(σ_l) = e₀, e₁`. -/
theorem mcMob_ntEu_chain3 :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ MobNeckIn C ∧
      ∀ w : Fin 1 → ℝ, ‖w‖ < mmRad C mmFam → ∀ x : (mcB C) 0, x ∈ ntEu C →
        ‖x‖ < mmRad C mmFam / mmKs C → mcPhi (mcMobN C mmFam) (w, x) ∈ ntEu C := by
  obtain ⟨C, -, hL, -, -, e, hσ⟩ := nt_exists_chart_chain3
  have hN := mobNeckIn_std C
  refine ⟨C, hL, hN, fun w hw x hx hxn => mcMob_mem_ntEu_fix mmFam hN hw (fun l => ?_) hx hxn⟩
  have h1 : ntCentre3.fold (C.σ l) = pt (Fin.castSucc (Fin.cast e l)) := by
    have hu : ntCentre3.u 0 = id := NTCentre.std_u_main (Finset.mem_singleton_self 0)
    rw [hσ, comp_apply, ntSig3, NTCentre.fold_comp_apply, hu]
    rfl
  change mmFam.g (w, ntCentre3.fold (C.σ l)) = ntCentre3.fold (C.σ l)
  rw [h1]
  generalize Fin.cast e l = l'
  fin_cases l'
  · exact mmFam_fix0 w
  · exact mmFam_fix1 w

end Ex

end GWMemoir
