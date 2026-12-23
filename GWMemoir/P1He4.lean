import GWMemoir.P1He3
import GWMemoir.P1NCa10

/-!
# The neck part of a transition, for a target map given near the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorems 2.55, 2.57) and
Lemmas 3.14–3.17 (transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

`GWMemoir.p1tc1_neck` (`GWMemoir.P1TCa3`) asks that the target map `g` sends the values of the
source map on the whole second sphere into the domain of the chart at `e₂`.  For the centres
`y ↦ M_{c(y)}(u₀(y))` this holds only near the node.  Here the condition is asked at the node only:

* `p1he_exists_local`: a continuous map `g̃ : S² → S²` with values in the domain of the chart, equal
  to `g` near a given point;
* `p1he_exists_nbhd`: the readings near the node lie in a given neighbourhood of the nodal value,
  for all sections near a given one, also for the glued maps;
* **`p1he_neck`**: the statement of `p1tc1_neck` with this weaker condition; it follows from
  `p1tc1_neck` for `g̃`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. A map given near a point -/

lemma p1he_symm_zero : (φp).symm (0 : E2) = pt 2 := by
  rw [← p1ng_phi_pt2]; exact (φp).left_inv (mem_extChartAt_source _)

lemma p1he_symm_mem (v : E2) : (φp).symm v ∈ (φp).source :=
  (φp).map_target (by rw [S2_target]; exact mem_univ _)

/-- The point `c/z` for `z = e₂`. -/
lemma p1he_inv_pt2 (c : ℂ) : p1ng1Inv c (pt 2) = -pt 2 :=
  nodeSaMfd_mob_pole (pt_ne_neg 2) (by
    rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, neg_zero, zero_div])

/-- **A continuous map with values in the domain of the chart at `e₂`, equal to `g` near `q₀`**, if
`q₀` and `g(q₀)` lie in this domain. -/
theorem p1he_exists_local {g : S2 → S2} (hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) {q₀ : S2}
    (hq : q₀ ∈ (φp).source) (hgq : g q₀ ∈ (φp).source) :
    ∃ (O : Set E2) (g' : S2 → S2) (Ge : E2 → E2), IsOpen O ∧ φp q₀ ∈ O ∧ Continuous g' ∧
      ContDiff ℝ ∞ Ge ∧ (∀ v, g' ((φp).symm v) ∈ (φp).source) ∧
      (∀ v, Ge v = φp (g' ((φp).symm v))) ∧
      ∀ q ∈ (φp).source, φp q ∈ O → g' q = g q := by
  obtain ⟨O₁, G₁, hO₁, hKO, hG₁, hs₁, he₁⟩ := p1ng1_exists_ext hgs
    (isCompact_singleton (x := φp q₀)) (by
      intro v hv
      rw [mem_singleton_iff.1 hv, (φp).left_inv hq]; exact hgq)
  let f : ContDiffBump (φp q₀) := ⟨1, 2, one_pos, one_lt_two⟩
  set Ge : E2 → E2 := fun v => f v • G₁ v with hGe
  have hGes : ContDiff ℝ ∞ Ge := f.contDiff.smul hG₁
  set g' : S2 → S2 := fun q => if q = -pt 2 then pt 2 else (φp).symm (Ge (φp q)) with hg'
  have hne : ∀ q ∈ (φp).source, g' q = (φp).symm (Ge (φp q)) := fun q hq' =>
    if_neg fun e => p1ng_symm_ne (φp q) (((φp).left_inv hq').trans e)
  have hsy : ∀ v, g' ((φp).symm v) = (φp).symm (Ge v) := fun v => by
    rw [hne _ (p1he_symm_mem v), p1ng_phi_symm]
  set K : Set S2 := (φp).symm '' Metric.closedBall (φp q₀) 2 with hK
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image (p1nn_continuous_symm (pt 2))).isClosed
  have hKn : (-pt 2 : S2) ∈ Kᶜ := by
    rintro ⟨v, -, hv⟩
    exact p1ng_symm_ne v hv
  have hKv : ∀ q ∈ Kᶜ, g' q = pt 2 := by
    intro q hq'
    by_cases e : q = -pt 2
    · exact if_pos e
    · have hqs : q ∈ (φp).source := p1ng_mem_source e
      rw [hne q hqs]
      have h0 : f (φp q) = 0 := f.zero_of_le_dist (not_lt.1 fun h => hq'
        ⟨φp q, Metric.mem_closedBall.2 (le_of_lt h), (φp).left_inv hqs⟩)
      change (φp).symm (f (φp q) • G₁ (φp q)) = _
      rw [h0, zero_smul, p1he_symm_zero]
  refine ⟨O₁ ∩ Metric.ball (φp q₀) 1, g', Ge, hO₁.inter Metric.isOpen_ball,
    ⟨hKO rfl, Metric.mem_ball_self one_pos⟩, continuous_iff_continuousAt.2 fun q => ?_, hGes,
    fun v => by rw [hsy]; exact p1he_symm_mem _, fun v => by rw [hsy, p1ng_phi_symm],
    fun q hq' hqO => ?_⟩
  · by_cases e : q = -pt 2
    · subst e
      refine (continuousAt_const (y := (pt 2 : S2))).congr ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hKn] with q hq' using (hKv q hq').symm
    · have hqs : q ∈ (φp).source := p1ng_mem_source e
      have h : ContinuousAt (fun q => (φp).symm (Ge (φp q))) q :=
        ContinuousAt.comp (g := fun v : E2 => (φp).symm (Ge v))
          ((p1nn_continuous_symm (pt 2)).comp hGes.continuous).continuousAt
          (continuousAt_extChartAt' hqs)
      refine h.congr ?_
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hqs]
        with w hw using (hne w hw).symm
  · rw [hne q hq']
    have h1 : f (φp q) = 1 := f.one_of_mem_closedBall (Metric.ball_subset_closedBall hqO.2)
    have h2 := he₁ _ hqO.1
    have h3 := hs₁ _ hqO.1
    rw [(φp).left_inv hq'] at h2 h3
    change (φp).symm (f (φp q) • G₁ (φp q)) = _
    rw [h1, one_smul, h2, (φp).left_inv h3]

/-! ## 2. The readings near the node -/

section C0

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **Readings near the node in a neighbourhood of the nodal value**, for all `x` near `x₀`. -/
theorem p1he_exists_nbhd (hs0 : ∀ j, 1 ≤ A.s0 j) {O : Set E2} (hOo : IsOpen O) (x₀ : EU 0)
    (hOg : φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (pt 2))) ∈ O) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ᶠ x in 𝓝 x₀,
      (∀ y, p1nsHt (p1ng1Pt S 0) < p1nsHt y → φp (p1NPre p1NLoc (ηe x) (Sum.inr y)) ∈ O) ∧
      (∀ y, p1nsHt (p1ng1Pt S 0) < p1nsHt y → p1NPre p1NLoc (ηe x) (Sum.inl y) ∈ (φp).source ∧
        φp (p1NPre p1NLoc (ηe x) (Sum.inl y)) ∈ O) ∧
      ∀ (β : ℝ → ℝ), IsCutoff β → ∀ (a : ℂ) (d : ℝ) (ζ : twoSpheres.S → E2),
        P1NGluNeck 1 d (ηe x) ζ → ∀ s, S < s → s < glLength a - S → ∀ t,
          p1NGl β a (p1NPre p1NLoc (ηe x)) (p1ng1Pt s t) ∈ (φp).source ∧
          φp (p1NGl β a (p1NPre p1NLoc (ηe x)) (p1ng1Pt s t)) ∈ O := by
  obtain ⟨hc₀, hm₀, -, -⟩ := p1NEta_spec hA δ h0 hmono hD x₀
  have hpc := p1ng1_continuous_pre hc₀
  have hfr : Continuous fun y : S2 => φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp_continuous
      (hpc.comp continuous_inr) fun y => p1ng1_inr_source _ y
  set v₀ : E2 := φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (pt 2))) with hv₀
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hOo v₀ hOg
  have hbO : ∀ v : E2, ‖v - v₀‖ < ρ → v ∈ O := fun v hv => hρO (mem_ball_iff_norm.2 hv)
  -- the main sphere near `e₂`
  have h2 : (pt 2 : S2) ≠ -pt 2 := pt_ne_neg 2
  have h21 : ‖φp (pt 2 : S2)‖ < 1 := by rw [p1ng_phi_pt2, norm_zero]; exact one_pos
  have hsrc : p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2)) ∈ (φp).source := by
    have := p1NLoc_chart (p1ng_mem_source h2) (p1lCen_of_chart_lt (p1ng_mem_source h2) h21)
      (ηe x₀ (Sum.inl (pt 2)))
    change p1NLoc.ex ⟨pt 2, _⟩ ∈ _
    rw [this]
    exact (φp).map_target (by rw [S2_target]; exact mem_univ _)
  have hval : φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2))) = v₀ := by
    have e1 : φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2))) - φp (pt 2 : S2) = _ :=
      p1nf_chart_sub h2 h21 (ηe x₀ (Sum.inl (pt 2)))
    rw [p1ng_phi_pt2, sub_zero, tangentCoordChange_self (mem_extChartAt_source _)] at e1
    rw [e1, hv₀, p1ng1_loc_inr]
    exact hm₀ _ _ rfl
  have hU1 : ∀ᶠ y in 𝓝 (pt 2 : S2),
      ‖φp (p1NPre p1NLoc (ηe x₀) (Sum.inl y)) - v₀‖ < ρ / 2 := by
    have hcA : ContinuousAt (fun y : S2 => φp (p1NPre p1NLoc (ηe x₀) (Sum.inl y))) (pt 2) :=
      ContinuousAt.comp (f := fun y : S2 => p1NPre p1NLoc (ηe x₀) (Sum.inl y))
        (continuousAt_extChartAt' hsrc) (hpc.comp continuous_inl).continuousAt
    have h3 := (hcA.sub_const v₀).norm
    have h4 : ‖φp (p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2))) - v₀‖ < ρ / 2 := by
      rw [hval, sub_self, norm_zero]; positivity
    exact h3.eventually (gt_mem_nhds h4)
  have hU2 : ∀ᶠ y in 𝓝 (pt 2 : S2),
      ‖φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) - v₀‖ < ρ / 2 := by
    have h3 := (hfr.continuousAt (x := pt 2)).sub_const v₀ |>.norm
    have h4 : ‖φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (pt 2))) - v₀‖ < ρ / 2 := by
      rw [← hv₀, sub_self, norm_zero]; positivity
    exact h3.eventually (gt_mem_nhds h4)
  have hU3 : ∀ᶠ y in 𝓝 (pt 2 : S2), y ≠ -pt 2 ∧ ‖φp y‖ < 1 :=
    (eventually_ne_nhds h2).and
      ((continuousAt_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).norm.eventually (gt_mem_nhds h21))
  obtain ⟨H, hH1, hH⟩ := p1ng1_ht_nhds (hU1.and (hU2.and hU3))
  obtain ⟨b, hb⟩ := p1ng1_exists_ht_gt hH1
  set S : ℝ := max b 1 with hSdef
  have hS1 : 1 ≤ S := le_max_right _ _
  have hSH : H < p1nsHt (p1ng1Pt S 0) := by
    refine hb.trans_le (not_lt.1 fun h => ?_)
    exact absurd ((p1ng1_ht_pt_lt _ _).1 h) (not_lt.2 (le_max_left _ _))
  refine ⟨S, hS1, ?_⟩
  filter_upwards [p1ng1_near_sub hA δ h0 hmono hD hs0 (half_pos hρ) x₀] with x hx
  have hL : ∀ y, p1nsHt (p1ng1Pt S 0) < p1nsHt y → p1NPre p1NLoc (ηe x) (Sum.inl y) ∈ (φp).source ∧
      ‖φp (p1NPre p1NLoc (ηe x) (Sum.inl y)) - v₀‖ < ρ := fun y hy => by
    obtain ⟨e2, -, e4, e5⟩ := hH y (hSH.trans hy)
    have e1 := hx.1 y e4 e5
    have e3 := norm_add_le (φp (p1NPre p1NLoc (ηe x) (Sum.inl y)) -
      φp (p1NPre p1NLoc (ηe x₀) (Sum.inl y))) (φp (p1NPre p1NLoc (ηe x₀) (Sum.inl y)) - v₀)
    rw [sub_add_sub_cancel] at e3
    refine ⟨?_, by linarith⟩
    have := p1NLoc_chart (p1ng_mem_source e4) (p1lCen_of_chart_lt (p1ng_mem_source e4) e5)
      (ηe x (Sum.inl y))
    change p1NLoc.ex ⟨y, _⟩ ∈ _
    rw [this]
    exact p1he_symm_mem _
  have hR : ∀ y, p1nsHt (p1ng1Pt S 0) < p1nsHt y →
      ‖φp (p1NPre p1NLoc (ηe x) (Sum.inr y)) - v₀‖ < ρ := fun y hy => by
    have e1 := hx.2 y
    have e2 := (hH y (hSH.trans hy)).2.1
    have e3 := norm_add_le (φp (p1NPre p1NLoc (ηe x) (Sum.inr y)) -
      φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y))) (φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) - v₀)
    rw [sub_add_sub_cancel] at e3
    linarith
  refine ⟨fun y hy => hbO _ (hR y hy), fun y hy => ⟨(hL y hy).1, hbO _ (hL y hy).2⟩,
    fun β hβ a d ζ hN s hs hsR t => ?_⟩
  -- the convex combination of the two readings
  have hy := p1ng1_pt_ne s t
  have hy1 : ‖φp (p1ng1Pt s t)‖ < 1 := by linarith [p1ng1_norm_phi_pt (hS1.trans hs.le) t]
  have hχ : nodeU_chart (p1ng1Pt s t) = expPolar (s + 1, t) := by
    rw [p1ng1Pt, nodeSa_chi_chi_symm]
  have hne : nodeU_chart (p1ng1Pt s t) ≠ 0 := by rw [hχ]; exact expPolar_ne_zero _
  have hy' : nodeU_chart.symm (nodeSa_c a / nodeU_chart (p1ng1Pt s t)) =
      p1ng1Pt (glLength a - s) (glTwist a - t) := by
    rw [hχ, p1nez_c_div]; rfl
  rw [p1NGl_eq_neck p1NLoc_affine hN β a hy hy1]
  refine ⟨(φp).map_target (by rw [S2_target]; exact mem_univ _), hbO _ ?_⟩
  rw [(φp).right_inv (by rw [S2_target]; exact mem_univ _),
    nodeSec_G, if_neg hy, if_neg hne, hy']
  set c := nodeSec_b β (glLength a) (nodeU_chart (p1ng1Pt s t)) with hc
  have hc01 : 0 ≤ c ∧ c ≤ 1 := by
    rw [hc, nodeSec_b, if_neg hne]; exact ⟨(hβ.mem _).1, (hβ.mem _).2⟩
  have e1 := (hL (p1ng1Pt s t) ((p1ng1_ht_pt_lt _ _).2 hs)).2
  have e2 := hR (p1ng1Pt (glLength a - s) (glTwist a - t))
    ((p1ng1_ht_pt_lt _ _).2 (by linarith))
  rw [(p1ng_pre_inl p1NLoc_affine hN hy hy1).2] at e1
  rw [(p1ng_pre_inr p1NLoc_affine hN _).2] at e2
  have hcv := (convex_ball v₀ ρ) (mem_ball_iff_norm.2 e1) (mem_ball_iff_norm.2 e2) hc01.1
    (sub_nonneg.2 hc01.2) (add_sub_cancel c 1)
  have e3 := mem_ball_iff_norm.1 hcv
  rw [smul_add, add_assoc] at e3
  exact e3

end C0

/-! ## 3. The neck part -/

section Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

set_option maxHeartbeats 2000000 in
-- the statement contains the full data of the neck for two atlases
include hGC hσD hδ0 hδ hW hs1 hsB hβ in
/-- **The neck part of a transition near `a = 0`**, for general neck coefficients and a
target map `g` which maps the nodal value into the domain of the chart at `e₂`. -/
theorem p1he_neck {g : S2 → S2} (hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
    {w₀ : W} {bf k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
    (HC : P1tc1Coef w₀ bf k1 k2 dp dm M Vw)
    {S : ScBanach} {Us : Set (S 0)} (hUs : IsOpen Us)
    {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) Us a)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth Us x)
    {P : S 0 → ℂ × W} (hPs : IsScSmooth (F := ScBanach.const (ℂ × W)) Us P)
    (hPb : ∀ s ∈ Us, bf (P s) = a s) (hPz : ∀ s ∈ Us, a s = 0 ↔ (P s).1 = 0)
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (hP₀ : P s₀ = ((0 : ℂ), w₀))
    (hadm₁ : ∀ s ∈ Us, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hr₀' : x₀' ∈ N₂)
    (hgn : g (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr (pt 2))) ∈ (φp).source)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (σ₁ : ℝ) :
    ∃ σ, σ₁ ≤ σ ∧ ∀ {U₁ : Set (S 0)}, IsOpen U₁ → s₀ ∈ U₁ →
      ∀ {T : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0}, IsScSmooth U₁ T →
      (∀ s ∈ U₁, P1mxBand g (p1Mob (p1ttCf k1 k2 dp (P s))) (p1Mob (p1ttCg k1 k2 dm (P s)))
        (ηA (x s)) (ηB (T s)) σ) →
      P1mxLow (ηB x₀') (ηB (T s₀)) (σ + 1) →
      P1mxSidesC g (p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀))) (p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)))
        (ηA (x s₀)) (ηB x₀') σ →
      ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ Us ∩ U₁ ∧
        ∃ X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V X ∧ X s₀ = x₀' ∧
        P1tc1NeckForm bf k1 k2 dp dm M Vw P V ∧
        ∀ s ∈ V, X s ∈ N₂ ∧ ‖(P s).1‖ < η₀ ∧ P s ∈ p1ttLa k1 k2 ∧
          sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (dm (P s) - dp (P s))) * sdnl_cZ (P s).1 ∧
          P1mxLow (ηB (T s)) (ηB (X s)) (σ + 1) ∧
          (a s = 0 → P1mxSidesC g (p1Mob (p1ttCf k1 k2 dp (P s))) (p1Mob (p1ttCg k1 k2 dm (P s)))
            (ηA (x s)) (ηB (X s)) σ) ∧
          (a s ≠ 0 → ∀ s' ∈ Ioo σ (glLength (P s).1 - σ), ∀ t,
            p1NGl β (P s).1 (p1NPre p1NLoc (ηB (X s))) (p1ng1Pt s' t) =
              g (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s)))
                (p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Pt s' t)))) := by
  have hxc : ContinuousOn x Us := hxs.isSc1.isSc0.continuousOn_base
  have hPc : ContinuousOn P Us := hPs.isSc1.isSc0.continuousOn_base
  obtain ⟨O, g', Ge, hOo, hvO, hg'c, hGes, hOs, hO, heq⟩ := p1he_exists_local hgs
    (q₀ := p1NPre p1NLoc (ηA (x s₀)) (Sum.inr (pt 2))) (p1ng1_inr_source _ _) hgn
  obtain ⟨Sn, hSn1, hSn⟩ := p1he_exists_nbhd hA δ h0 hmono hD (fun j => (hs1 j).ge) hOo (x s₀) hvO
  obtain ⟨hΛo, hcf, hcg⟩ := p1tt_families HC.k1_smooth HC.k2_smooth HC.dp_smooth HC.dm_smooth
  have hκ : ((0 : ℂ), w₀) ∈ p1ttLa k1 k2 := p1ttLa_zero rfl
  have hcg2 : p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)) (pt 2) = pt 2 := by
    rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at rfl
  obtain ⟨h₁, hh₁, he₁⟩ := p1nc1_ht_near_ge hcf hκ (p1tt_cf_zero_at rfl) (p1ng1_ht_pt_lt_one Sn)
  obtain ⟨h₂, hh₂, he₂⟩ := p1nc1_ht_near_ge hcg hκ hcg2 (p1ng1_ht_pt_lt_one Sn)
  obtain ⟨b, hb⟩ := p1ng1_exists_ht_gt (max_lt hh₁ hh₂)
  -- the neighbourhood where the readings are near the nodal value
  have hxat : ContinuousAt x s₀ := hxc.continuousAt (hUs.mem_nhds hs₀)
  have hPat : Tendsto P (𝓝 s₀) (𝓝 ((0 : ℂ), w₀)) := by
    have := hPc.continuousAt (hUs.mem_nhds hs₀)
    rwa [ContinuousAt, hP₀] at this
  have hev := (hxat.eventually hSn).and ((hPat.eventually he₁).and (hPat.eventually he₂))
  obtain ⟨N, hN, hNo, hs₀N⟩ := _root_.eventually_nhds_iff.1 hev
  obtain ⟨σ, hσ, hneck⟩ := p1tc1_neck hA hD hs1 hB hDB hGC hσD hsB hδ0 hδ hW hβ hg'c
    (O := univ) isOpen_univ hGes (fun v _ => hOs v) (fun v _ => hO v) HC hUs has hxs hPs hPb hPz
    hs₀ hP₀ hadm₁ hN₂o hadm₂ hr₀' (fun _ => mem_univ _) hη₀ (max σ₁ (max b Sn))
  have hσ1 : σ₁ ≤ σ := (le_max_left _ _).trans hσ
  have hσb : b ≤ σ := ((le_max_left _ _).trans (le_max_right _ _)).trans hσ
  have hσS : Sn ≤ σ := ((le_max_right _ _).trans (le_max_right _ _)).trans hσ
  -- the heights of the points of the necks
  have hht : ∀ s', σ < s' → ∀ t, max h₁ h₂ ≤ p1nsHt (p1ng1Pt s' t) := fun s' hs' t =>
    (hb.trans ((p1ng1_ht_pt_lt _ _).2 (hσb.trans_lt hs'))).le
  have hDh : ∀ s ∈ N, ∀ s', σ < s' → ∀ t, p1nsHt (p1ng1Pt Sn 0) <
      p1nsHt (p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Pt s' t)) := fun s hs s' hs' t =>
    (hN s hs).2.1 _ ((le_max_left _ _).trans (hht s' hs' t))
  have hCh : ∀ s ∈ N, ∀ s', σ < s' → ∀ t, p1nsHt (p1ng1Pt Sn 0) <
      p1nsHt (p1Mob (p1ttCg k1 k2 dm (P s)) (p1ng1Pt s' t)) := fun s hs s' hs' t =>
    (hN s hs).2.2 _ ((le_max_right _ _).trans (hht s' hs' t))
  have hgl : ∀ s ∈ N, ∀ s', σ < s' → ∀ t,
      g' (p1NPre p1NLoc (ηA (x s)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Pt s' t)))) =
        g (p1NPre p1NLoc (ηA (x s)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Pt s' t)))) ∧
      g' (p1NPre p1NLoc (ηA (x s)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) (p1ng1Pt s' t)))) =
        g (p1NPre p1NLoc (ηA (x s)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) (p1ng1Pt s' t)))) :=
    fun s hs s' hs' t => by
      obtain ⟨q1, q2⟩ := (hN s hs).1.2.1 _ (hDh s hs s' hs' t)
      exact ⟨heq _ q1 q2, heq _ (p1ng1_inr_source _ _) ((hN s hs).1.1 _ (hCh s hs s' hs' t))⟩
  refine ⟨σ, hσ1, fun {U₁} hU₁ hs₀₁ {T} hTs hTb hTx hx' => ?_⟩
  obtain ⟨V, hVo, hsV, hVU, X, hXs, hX0, hNF, hX⟩ := hneck (hU₁.inter hNo) ⟨hs₀₁, hs₀N⟩
    (hTs.of_subset (p1nsi_isScDomain (hU₁.inter hNo)) inter_subset_left)
    (fun s hs s' hs' t => ⟨(hTb s hs.1 s' hs' t).1.trans (hgl s hs.2 s' hs'.1 t).1.symm,
      (hTb s hs.1 s' hs' t).2.trans (hgl s hs.2 s' hs'.1 t).2.symm⟩) hTx
    (fun s' hs' t => by
      have h := hgl s₀ hs₀N s' hs' t
      rw [hP₀] at h
      exact ⟨(hx' s' hs' t).1.trans h.1.symm, (hx' s' hs' t).2.trans h.2.symm⟩)
  refine ⟨V, hVo, hsV, fun s hs => ⟨(hVU hs).1, (hVU hs).2.1⟩, X, hXs, hX0, hNF, fun s hs => ?_⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hX s hs
  have hsN : s ∈ N := (hVU hs).2.2
  have hsU : s ∈ Us := (hVU hs).1
  refine ⟨n1, n2, n3, n4, n5, fun e s' hs' t => ?_, fun e s' hs' t => ?_⟩
  · have h := hgl s hsN s' hs' t
    exact ⟨(n6 e s' hs' t).1.trans h.1, (n6 e s' hs' t).2.trans h.2⟩
  · have ha' : (P s).1 ≠ 0 := fun h => e ((hPz s hsU).2 h)
    obtain ⟨ζ, hζ, -⟩ := hadm₁ s hsU
    refine (n7 e s' hs' t).trans ?_
    -- the point of the neck in the coordinates of the source
    have h1 := hDh s hsN s' hs'.1 t
    set y := p1ng1Pt s' t with hy
    set z := p1ng1Pt (glLength (P s).1 - s') (glTwist (P s).1 - t) with hz
    have hyz : y = p1ng1Inv (nodeSa_c (P s).1) z := by
      rw [hz, p1mx_inv_pt, sub_sub_cancel, sub_sub_cancel]
    have h2 := hCh s hsN (glLength (P s).1 - s') (by linarith [hs'.2]) (glTwist (P s).1 - t)
    rw [← hz] at h2
    have hconj : p1Mob (p1ttCf k1 k2 dp (P s)) y =
        p1ng1Inv (nodeSa_c (a s)) (p1Mob (p1ttCg k1 k2 dm (P s)) z) := by
      rw [hyz]; exact p1tt_conj n3 ha' e n4 z
    have hlt : p1nsHt (-pt 2) < p1nsHt (p1ng1Pt Sn 0) := p1ng1_ht_neg_lt Sn
    have hn1 : p1Mob (p1ttCg k1 k2 dm (P s)) z ≠ pt 2 := fun h => by
      rw [hconj, h, p1he_inv_pt2] at h1
      exact absurd h1 (not_lt.2 hlt.le)
    have hn2 : p1Mob (p1ttCg k1 k2 dm (P s)) z ≠ -pt 2 := fun h => by
      rw [h] at h2
      exact absurd h2 (not_lt.2 hlt.le)
    obtain ⟨r, t', hr⟩ := p1cc_exists_pt hn1 hn2
    rw [hr, p1mx_inv_pt] at hconj
    rw [hr] at h2
    rw [hconj] at h1 ⊢
    obtain ⟨q1, q2⟩ := (hN s hsN).1.2.2 β hβ (a s) _ ζ hζ _ ((p1ng1_ht_pt_lt _ _).1 h1)
      (by linarith [(p1ng1_ht_pt_lt _ _).1 h2]) (glTwist (a s) - t')
    exact heq _ q1 q2

end Neck

end GWMemoir
