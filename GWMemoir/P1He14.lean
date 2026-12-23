import GWMemoir.P1He13
import GWMemoir.P1Hf1

/-!
# Transition maps between two twisted nodal charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.  The maps of a
twisted nodal chart are `y ↦ M_{A(y)}(exp_{u₀}(η)(y))` over `a = 0` (`p1hfMap0`) and
`y ↦ M_{C_a(y)}(⊕_a exp_{u₀}(η)(y))` over `a ≠ 0` (`p1hfGl`).

* `p1he_exists_radius`: the domain maps near `κ₀` map a small disc at the node into a given disc;
* **`p1he_hf_rel`**: the relation of the glued maps with the target maps `p1hdG` on the two sides
  of the neck is the equality of the two twisted glued maps, for small gluing parameters;
* **`p1he_lift_hf`**: the lift near `a = 0` for two twisted nodal charts and the domain maps with
  general neck coefficients; `p1he_lift_hf_witness`: its hypotheses hold jointly.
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

/-! ## 1. Discs at the node -/

section Disc

lemma p1he_chi_pt2 : nodeU_chart (pt 2 : S2) = 0 := by
  rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm]

lemma p1he_chi_ne {w : S2} (h : w ≠ pt 2) (h' : w ≠ -pt 2) : nodeU_chart w ≠ 0 := fun e => h (by
  rw [← nodeSa_chi_symm_chi h', e, nodeSa_chi_symm_zero])

lemma p1he_norm_pt (s t : ℝ) :
    ‖nodeU_chart (p1ng1Pt s t)‖ = Real.exp (-2 * Real.pi * (s + 1)) := by
  rw [p1ng1Pt, nodeSa_chi_chi_symm, norm_expPolar]

/-- **The domain maps near `κ₀` map a small disc at the node into a given disc.** -/
theorem p1he_exists_radius {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa]
    {cf : Pa → p1Conf3} {κ₀ : Pa} (hcf : ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ₀)
    (hf : p1Mob (cf κ₀) (pt 2) = pt 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : Set Pa, IsOpen N ∧ κ₀ ∈ N ∧ ∃ r > 0, ∀ κ ∈ N, ∀ y : S2, y ≠ -pt 2 →
      ‖nodeU_chart y‖ ≤ r → p1Mob (cf κ) y ≠ -pt 2 ∧ ‖nodeU_chart (p1Mob (cf κ) y)‖ ≤ ρ := by
  obtain ⟨N, hN, hκ, h⟩ := p1he_ev_mob hcf hf (p := fun y => y ≠ -pt 2 ∧ ‖nodeU_chart y‖ < ρ)
    ((p1hf_isOpen_disc ρ).mem_nhds ⟨pt_ne_neg 2, by rw [p1he_chi_pt2, norm_zero]; exact hρ⟩)
  obtain ⟨r, hr, H⟩ := p1hf_exists_disc h
  exact ⟨N, hN, hκ, r, hr, fun κ hκ' y hy hyr =>
    ⟨(H y hy hyr κ hκ').1, (H y hy hyr κ hκ').2.le⟩⟩

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} {r : ℝ}

include hβ in
/-- The points which do not belong to the first sphere lie in a small disc. -/
lemma p1he_not_side_disc (hr : Real.exp (-Real.pi * glLength a) ≤ r) {y : S2}
    (h : ¬ p1heSide β a y) : y ≠ -pt 2 ∧ ‖nodeU_chart y‖ ≤ r := by
  have h' : y ≠ -pt 2 := fun e => h (Or.inl e)
  refine ⟨h', ?_⟩
  by_cases h2 : y = pt 2
  · rw [h2, p1he_chi_pt2, norm_zero]; exact (Real.exp_pos _).le.trans hr
  obtain ⟨s, t, rfl⟩ := p1cc_exists_pt h2 h'
  have h1 := p1he_not_side_pt hβ h
  rw [p1he_norm_pt]
  refine (Real.exp_le_exp.2 ?_).trans hr
  nlinarith [Real.pi_pos]

include hβ in
/-- The partner points of the points of the first sphere lie in a small disc. -/
lemma p1he_side_disc (hr : Real.exp (-Real.pi * glLength a) ≤ r) {y : S2}
    (h : p1heSide β a y) : p1ng1Inv (nodeSa_c a) y ≠ -pt 2 ∧
      ‖nodeU_chart (p1ng1Inv (nodeSa_c a) y)‖ ≤ r := by
  by_cases h' : y = -pt 2
  · rw [h', p1ng1_inv_neg, p1he_chi_pt2, norm_zero]
    exact ⟨pt_ne_neg 2, (Real.exp_pos _).le.trans hr⟩
  by_cases h2 : y = pt 2
  · rw [h2] at h; exact absurd h p1he_not_side_pt2
  obtain ⟨s, t, rfl⟩ := p1cc_exists_pt h2 h'
  have h1 := p1he_side_pt hβ h
  rw [p1mx_inv_pt]
  refine ⟨p1ng1_pt_ne _ _, ?_⟩
  rw [p1he_norm_pt]
  refine (Real.exp_le_exp.2 ?_).trans hr
  nlinarith [Real.pi_pos]

/-- The partner point `Θ_a(y)` is `c(a)/y`. -/
lemma p1he_theta (a : ℂ) (y : S2) : p1cgTheta a y = p1ng1Inv (nodeSa_c a) y :=
  (p1cc_inv_eq a y).symm

/-- The image of a small disc under `z ↦ c(a)/z` lies in the region of the first sphere. -/
lemma p1he_inv_far {ρ : ℝ} {w : S2} (hw : w ≠ -pt 2) (h : ‖nodeU_chart w‖ ≤ ρ) :
    p1ng1Inv (nodeSa_c a) w = -pt 2 ∨
      ‖nodeSa_c a‖ / ρ ≤ ‖nodeU_chart (p1ng1Inv (nodeSa_c a) w)‖ := by
  by_cases h2 : w = pt 2
  · left; rw [h2, p1he_inv_pt2]
  right
  have h0 := p1he_chi_ne h2 hw
  rw [p1ng1_inv_of _ hw h0, nodeSa_chi_chi_symm, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.2 h0) h

end Disc

/-! ## 2. The relation of the glued maps -/

section Rel

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **The relation with the target maps on the two sides of the neck is the equality of the twisted
glued maps.**  Here `D`, `D₂` are the domain maps of the main and of the ghost sphere, conjugate
through the gluing identifications, `v = ⊕_a(…)`, `v' = ⊕_{a'}(…)` the untwisted glued maps, and the
gluing parameters `a`, `a'` are small with respect to the discs where the twists are constant. -/
theorem p1he_hf_rel {A A' : P1hdTw twoSpheres} {ρ ρ' r : ℝ} (hA : P1hfFlat A ρ)
    (hA' : P1hfFlat A' ρ') {a a' : ℂ} (h : Real.exp (-Real.pi * glLength a) ≤ ρ)
    (h' : Real.exp (-Real.pi * glLength a') ≤ ρ') (hr : Real.exp (-Real.pi * glLength a') ≤ r)
    {D D₂ : S2 → S2}
    (hD : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r → D y ≠ -pt 2 ∧ ‖nodeU_chart (D y)‖ ≤ ρ)
    (hD₂ : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r → D₂ y ≠ -pt 2 ∧ ‖nodeU_chart (D₂ y)‖ ≤ ρ)
    (hc : ∀ y, D (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (D₂ y)) {v v' : S2 → S2}
    (h₁ : ∀ y, p1heSide β a' y →
      p1Mob (A'.c (Sum.inl y)) (v' y) = p1Mob (A.c (Sum.inl (D y))) (v (D y)))
    (h₂ : ∀ y, ¬ p1heSide β a' y → p1Mob (A'.c (Sum.inr (p1ng1Inv (nodeSa_c a') y))) (v' y) =
      p1Mob (A.c (Sum.inr (D₂ (p1ng1Inv (nodeSa_c a') y)))) (v (D y))) (y : S2) :
    p1Mob (p1hfC A' a' y) (v' y) = p1Mob (p1hfC A a (D y)) (v (D y)) := by
  set z : S2 := p1ng1Inv (nodeSa_c a') y with hz
  have hy : p1ng1Inv (nodeSa_c a') z = y := p1he_inv_inv a' y
  have hDy : D y = p1ng1Inv (nodeSa_c a) (D₂ z) := by rw [← hc, hy]
  by_cases hs : p1heSide β a' y
  · -- the first sphere
    obtain ⟨z1, z2⟩ := p1he_side_disc hβ h' hs
    obtain ⟨z3, z4⟩ := p1he_side_disc hβ hr hs
    obtain ⟨d1, d2⟩ := hD₂ _ z3 z4
    have e1 : p1hfC A' a' y = A'.c (Sum.inl y) := p1hfC_main hA' h' (by
      have := p1he_inv_far (a := a') z1 z2
      rwa [p1he_inv_inv] at this)
    have e2 : p1hfC A a (D y) = A.c (Sum.inl (D y)) := p1hfC_main hA h (by
      rw [hDy]; exact p1he_inv_far d1 d2)
    rw [e1, e2]; exact h₁ y hs
  · obtain ⟨y1, y2⟩ := p1he_not_side_disc hβ h' hs
    obtain ⟨y3, y4⟩ := p1he_not_side_disc hβ hr hs
    obtain ⟨d1, d2⟩ := hD _ y3 y4
    have e1 : p1hfC A' a' y = A'.c (Sum.inr z) := by
      rw [p1hfC_ghost hA' y1 y2, p1he_theta]
    have e2 : p1hfC A a (D y) = A.c (Sum.inr (D₂ z)) := by
      rw [p1hfC_ghost hA d1 d2, p1he_theta, hDy, p1he_inv_inv]
    rw [e1, e2]; exact h₂ y hs

end Rel

/-! ## 3. The lift -/

section Map0

variable {Pa : Type} {T T' : P1hdTw twoSpheres} {cf : Pa → p1Conf3} {κ : Pa}
  {η η' : Section E2 twoSpheres} {y : S2}

/-- The relation over `a = 0` on the main sphere, with the target map `p1hdG`. -/
lemma p1he_map0_inl : p1NPre p1NLoc η' (Sum.inl y) = p1hdG (fun y => T.c (Sum.inl y))
      (fun y => T'.c (Sum.inl y)) cf κ y (p1NPre p1NLoc η (Sum.inl (p1Mob (cf κ) y))) ↔
    p1hfMap0 T' η' (Sum.inl y) = p1hfMap0 T η (Sum.inl (p1Mob (cf κ) y)) := p1he_hdG_iff

/-- The relation over `a = 0` on the ghost sphere, with the target map `p1hdG`. -/
lemma p1he_map0_inr : p1NPre p1NLoc η' (Sum.inr y) = p1hdG (fun y => T.c (Sum.inr y))
      (fun y => T'.c (Sum.inr y)) cf κ y (p1NPre p1NLoc η (Sum.inr (p1Mob (cf κ) y))) ↔
    p1hfMap0 T' η' (Sum.inr y) = p1hfMap0 T η (Sum.inr (p1Mob (cf κ) y)) := p1he_hdG_iff

/-- The condition at the point `e₁` of the main sphere, with the target map `p1hdG`. -/
lemma p1he_map0_pt : p1hdG (fun y => T.c (Sum.inl y)) (fun y => T'.c (Sum.inl y)) cf κ y
      (p1NPre p1NLoc η (Sum.inl (p1Mob (cf κ) y))) = y ↔
    p1hfMap0 T η (Sum.inl (p1Mob (cf κ) y)) = p1Mob (T'.c (Sum.inl y)) y :=
  eq_comm.trans (p1he_hdG_iff.trans eq_comm)

end Map0

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGA : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

/-- For small gluing parameters the neck is thinner than a given disc. -/
lemma p1he_exists_thin {ρ : ℝ} (hρ : 0 < ρ) : ∃ e > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < e →
    Real.exp (-Real.pi * glLength a) ≤ ρ := by
  refine ⟨glSmall (-Real.log ρ / Real.pi), glSmall_pos _, fun a ha h => ?_⟩
  have h1 := lt_glLength ha h
  rw [← Real.le_log_iff_exp_le hρ]
  rw [div_lt_iff₀ Real.pi_pos] at h1
  linarith

set_option maxHeartbeats 1000000 in
-- the hypotheses of the lift for target maps depending on the point are collected
include hGA hGC hσD hδ0 hδ hW hs1 hsB hβ in
/-- **The lift near `a = 0` between two twisted nodal charts**, with the twists `T` (source) and
`T'` (target), and general neck coefficients.  The new section `X(s)` and the gluing parameter
`(P s).1` give the same twisted map as `x(s)`, `a(s)`, up to the domain maps. -/
theorem p1he_lift_hf (T T' : P1hdTw twoSpheres)
    {w₀ : W} {bf k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
    (HC : P1tc1Coef w₀ bf k1 k2 dp dm M Vw)
    {S : ScBanach} {Us : Set (S 0)} (hUs : IsOpen Us)
    {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) Us a)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth Us x)
    {P : S 0 → ℂ × W} (hPs : IsScSmooth (F := ScBanach.const (ℂ × W)) Us P)
    (hPb : ∀ s ∈ Us, bf (P s) = a s) (hPz : ∀ s ∈ Us, a s = 0 ↔ (P s).1 = 0)
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (hP₀ : P s₀ = ((0 : ℂ), w₀))
    (hpt : ∀ s ∈ Us, p1hfMap0 T (ηA (x s)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) (pt 1))) =
      p1Mob (T'.c (Sum.inl (pt 1))) (pt 1))
    (hadm₁ : ∀ s ∈ Us, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hr₀' : x₀' ∈ N₂)
    (hrel : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inl y) =
      p1hfMap0 T (ηA (x s₀)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀)) y)))
    (hrelg : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inr y) =
      p1hfMap0 T (ηA (x s₀)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)) y)))
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ Us ∧
      ∃ X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V X ∧ X s₀ = x₀' ∧
        P1tc1NeckForm bf k1 k2 dp dm M Vw P V ∧
        ∀ s ∈ V, X s ∈ N₂ ∧ ‖(P s).1‖ < η₀ ∧ P s ∈ p1ttLa k1 k2 ∧
          sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (dm (P s) - dp (P s))) * sdnl_cZ (P s).1 ∧
          (a s = 0 → ∀ y, p1hfMap0 T' (ηB (X s)) (Sum.inl y) =
              p1hfMap0 T (ηA (x s)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) y)) ∧
            p1hfMap0 T' (ηB (X s)) (Sum.inr y) =
              p1hfMap0 T (ηA (x s)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) y))) ∧
          (a s ≠ 0 →
            (∀ y, p1hfGl T' β (P s).1 (p1NPre p1NLoc (ηB (X s))) y =
              p1hfGl T β (a s) (p1NPre p1NLoc (ηA (x s))) (p1Mob (p1ttCf k1 k2 dp (P s)) y)) ∧
            ∀ y, p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Inv (nodeSa_c (P s).1) y) =
              p1ng1Inv (nodeSa_c (a s)) (p1Mob (p1ttCg k1 k2 dm (P s)) y)) := by
  obtain ⟨hΛo, hcf, hcg⟩ := p1tt_families HC.k1_smooth HC.k2_smooth HC.dp_smooth HC.dm_smooth
  have hκ : ((0 : ℂ), w₀) ∈ p1ttLa k1 k2 := p1ttLa_zero rfl
  have f2 : p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀)) (pt 2) = pt 2 := p1tt_cf_zero_at rfl
  have g2 : p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)) (pt 2) = pt 2 := by
    rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at rfl
  -- the target maps
  obtain ⟨c₀, hc₀⟩ := T.const _ p1hf_node_mem
  obtain ⟨c₀', hc₀'⟩ := T'.const _ p1hf_node_mem
  obtain ⟨Λ', hΛ', hκ', HG⟩ := p1he_near_hdG (p1hf_smooth_inl T) (p1hf_smooth_inr T)
    (p1hf_smooth_inl T') (p1hf_smooth_inr T')
    (continuous_inl.continuousAt.eventually (hc₀ _ (Sym2.mem_mk_left _ _)))
    (continuous_inr.continuousAt.eventually (hc₀ _ (Sym2.mem_mk_right _ _)))
    (continuous_inl.continuousAt.eventually (hc₀' _ (Sym2.mem_mk_left _ _)))
    (continuous_inr.continuousAt.eventually (hc₀' _ (Sym2.mem_mk_right _ _)))
    hΛo hcf hcg hκ f2 g2
  -- the discs
  obtain ⟨ρ, hT⟩ := p1hf_exists_flat T
  obtain ⟨ρ', hT'⟩ := p1hf_exists_flat T'
  obtain ⟨N₁, hN₁, h₁, r₁, hr₁, H₁⟩ := p1he_exists_radius (hcf _ hκ) f2 hT.pos
  obtain ⟨N₃, hN₃, h₃, r₂, hr₂, H₂⟩ := p1he_exists_radius (hcg _ hκ) g2 hT.pos
  obtain ⟨e₁, he₁, E₁⟩ := p1he_exists_thin hT.pos
  obtain ⟨e₂, he₂, E₂⟩ := p1he_exists_thin (lt_min hT'.pos (lt_min hr₁ hr₂))
  -- the smaller domain
  have hac : ContinuousOn (fun s => ‖a s‖) Us := has.isSc1.isSc0.continuousOn_base.norm
  have hPc : ContinuousOn P Us := hPs.isSc1.isSc0.continuousOn_base
  have ha₀ : a s₀ = 0 := (hPz s₀ hs₀).2 (by rw [hP₀])
  set U : Set (S 0) := (Us ∩ (fun s => ‖a s‖) ⁻¹' Iio e₁) ∩ (Us ∩ P ⁻¹' (N₁ ∩ N₃)) with hU
  have hUo : IsOpen U := (hac.isOpen_inter_preimage hUs isOpen_Iio).inter
    (hPc.isOpen_inter_preimage hUs (hN₁.inter hN₃))
  have hUU : U ⊆ Us := fun s hs => hs.1.1
  have hUd := p1nsi_isScDomain hUo
  have hs₀' : s₀ ∈ U := by
    refine ⟨⟨hs₀, ?_⟩, hs₀, ?_⟩
    · change ‖a s₀‖ < e₁; rw [ha₀, norm_zero]; exact he₁
    · change P s₀ ∈ N₁ ∩ N₃; rw [hP₀]; exact ⟨h₁, h₃⟩
  have k2' := fun y => (p1he_map0_inl (cf := p1ttCf k1 k2 dp) (κ := P s₀)).2 (by
    rw [hP₀]; exact hrel y)
  have k3' := fun y => (p1he_map0_inr (cf := p1ttCg k1 k2 dm) (κ := P s₀)).2 (by
    rw [hP₀]; exact hrelg y)
  rw [hP₀] at k2' k3'
  have k4 : P s₀ ∈ Λ' := by rw [hP₀]; exact hκ'
  obtain ⟨V, hVo, h0V, hVU, X, hX, hX0, hneck, hV⟩ := p1he_lift_core hA hD hGA hs1 hB hDB hGC hσD
    hsB hδ0 hδ hW hβ HG HC hUo (has.of_subset hUd hUU) (hxs.of_subset hUd hUU)
    (hPs.of_subset hUd hUU) (l := P) (hPs.of_subset hUd hUU) (fun s hs => hPb s (hUU hs))
    (fun s hs => hPz s (hUU hs)) hs₀' hP₀ k4 (fun s hs => p1he_map0_pt.2 (hpt s (hUU hs)))
    (fun s hs => hadm₁ s (hUU hs)) hN₂o
    hadm₂ hr₀' (fun y => (k2' y).trans (by rw [hP₀]))
    (fun y => (k3' y).trans (by rw [hP₀])) (lt_min hη₀ he₂)
  refine ⟨V, hVo, h0V, hVU.trans hUU, X, hX, hX0, hneck, fun s hs => ?_⟩
  obtain ⟨⟨b1, -⟩, b2, b3, b4, b5, b6⟩ := hV s hs
  refine ⟨b1, b2.trans_le (min_le_left _ _), b3, b4, fun h y => ?_, fun h => ?_⟩
  · exact ⟨p1he_map0_inl.1 (b5 h y).1, p1he_map0_inr.1 (b5 h y).2⟩
  · obtain ⟨c1, c2, c3⟩ := b6 h
    have hP : (P s).1 ≠ 0 := fun e => h ((hPz s (hUU (hVU hs))).2 e)
    have t1 := E₁ _ h (hVU hs).1.2
    have t2 := E₂ _ hP (b2.trans_le (min_le_right _ _))
    have q := (hVU hs).2.2
    have d1 := fun y hy => p1he_hdG_iff.1 (c1 y hy)
    have d2 := fun y hy => p1he_hdG_iff.1 (c2 y hy)
    refine ⟨fun y => ?_, c3⟩
    unfold p1hfGl
    exact p1he_hf_rel hβ hT hT' t1 (t2.trans (min_le_left _ _)) (t2.trans (min_le_right _ _))
      (fun y hy hr => H₁ _ q.1 y hy (hr.trans (min_le_left _ _)))
      (fun y hy hr => H₂ _ q.2 y hy (hr.trans (min_le_right _ _))) c3 d1 d2 y

/-- The domain maps for the zero coefficients are the identity. -/
lemma p1he_dom_id (a : ℂ) : (p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (a, (0 : P1tcW))) = id) ∧
    p1Mob (p1ttCg p1tcK1 p1tcK2 p1tcDm (a, (0 : P1tcW))) = id := by
  have h : ((a, (0 : P1tcW)) : ℂ × P1tcW) ∈ p1ttLa p1tcK1 p1tcK2 := by
    change 1 - (0 : ℂ) * 0 * _ ≠ 0; simp
  have e : ∀ c : p1Conf3, (∀ z : ℂ, p1Mob c (nodeU_chart.symm z) = nodeU_chart.symm z) →
      p1Mob c = id := fun c hc => by
    have h3 : p1Mob c = p1Mob p1Std := p1tt_mob_ext fun i => by
      rw [p1Mob_std, ← nodeSa_chi_symm_chi (pt_ne_neg i), hc]
    rw [h3]; exact funext fun y => p1Mob_std y
  refine ⟨e _ fun z => ?_, e _ fun z => ?_⟩
  · rw [p1tt_cf_chi h (by change 1 + (0 : ℂ) * z ≠ 0; simp)]
    simp [p1tcK1, p1tcK2, p1tcDp]
  · rw [p1tt_cg_chi h (by change 1 + (0 : ℂ) * z ≠ 0; simp)]
    simp [p1tcK1, p1tcK2, p1tcDm]

include hs1 in
/-- **Witness**: for every twist `T` and all small `x` the hypotheses of `p1he_lift_hf` hold
jointly with `T' = T`, `x(s) = x`, `a(s) = s ∈ ℂ`, the zero coefficients and `x₀' = x`. -/
theorem p1he_lift_hf_witness (T : P1hdTw twoSpheres) :
    ∃ N : Set ((p1NEuSc hA δ h0 hmono hD) 0), IsOpen N ∧ (0 : (p1NEuSc hA δ h0 hmono hD) 0) ∈ N ∧
      (∀ x ∈ N, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηA x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4) ∧
      P1tc1Coef (0 : P1tcW) p1tcB p1tcK1 p1tcK2 p1tcDp p1tcDm (‖(0 : P1tcW)‖ + 1)
        (Metric.ball 0 1) ∧
      ∀ s : ℂ, p1tcB (s, (0 : P1tcW)) = s ∧ ∀ x : (p1NEuSc hA δ h0 hmono hD) 0,
        p1hfMap0 T (ηA x) (Sum.inl (p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (s, (0 : P1tcW))) (pt 1))) =
          p1Mob (T.c (Sum.inl (pt 1))) (pt 1) ∧
        (∀ y, p1hfMap0 T (ηA x) (Sum.inl y) = p1hfMap0 T (ηA x)
          (Sum.inl (p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (s, (0 : P1tcW))) y))) ∧
        ∀ y, p1hfMap0 T (ηA x) (Sum.inr y) = p1hfMap0 T (ηA x)
          (Sum.inr (p1Mob (p1ttCg p1tcK1 p1tcK2 p1tcDm (s, (0 : P1tcW))) y)) := by
  obtain ⟨r, hr, H⟩ := p1ng1_exists_neck hA δ h0 hmono hD fun j => (hs1 j).ge
  refine ⟨Metric.ball 0 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    fun x hx => H x (mem_ball_zero_iff.1 hx), p1tc1_coef 0, fun s => ⟨?_, fun x => ?_⟩⟩
  · change p1pm (Complex.exp (2 * Real.pi * (0 - 0))) s = s
    rw [sub_zero, mul_zero, Complex.exp_zero, p1pm_one]
  · obtain ⟨e1, e2⟩ := p1he_dom_id s
    rw [e1, e2]
    refine ⟨?_, fun y => rfl, fun y => rfl⟩
    have h : p1NPre p1NLoc (ηA x) (Sum.inl (pt 1)) = pt 1 := by
      have h1 := (p1NEta_spec hA δ h0 hmono hD x).2.2.2
      have h2 : p1NPre p1NLoc (ηA x) (Sum.inl (pt 1)) = p1NPre p1NLoc 0 (Sum.inl (pt 1)) := by
        unfold p1NPre; rw [h1]; rfl
      rw [h2, p1NPre_zero]; rfl
    change p1Mob (T.c (Sum.inl (pt 1))) (p1NPre p1NLoc (ηA x) (Sum.inl (pt 1))) = _
    rw [h]

end Lift

end GWMemoir
