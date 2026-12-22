import GWMemoir.P1TCa4
import GWMemoir.P1MXa9
import GWMemoir.P1TTa7

/-!
# The lift near one neck, for two atlases and general coefficients

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and Lemmas 3.14–3.17
(transitions between the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

* `p1tc1_margin`: the margin of the moved section, for a relation `exp(v(y)) = g(exp(η)(M y))`;
* **`p1tc1_lift_core`**: for sc-smooth families `x(s)`, `a(s)` of source data and `P(s) = (a′, v)`
  of coefficients there is an sc-smooth `X(s)` with
  `⊕_{a′} exp(X) = g ∘ ⊕_a exp(x) ∘ D` for `a ≠ 0` and `exp(X) = g ∘ exp(x) ∘ (D ⊔ C)` for `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Manifold
open Set Function Filter Metric Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The margin -/

section Margin

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The margin of the moved section, uniformly in the cut-off height**, from
`exp_y(v(y)) = g(exp(η)(M y))` on the main sphere, `M(e₂) = e₂`. -/
theorem p1tc1_margin {cf : Pa → p1Conf3} {g : S2 → S2} (hg : Continuous g) {κ : Pa}
    {x₀ : EU 0} (hM2 : p1Mob (cf κ) (pt 2) = pt 2)
    (hrel : ∀ y, ∃ v : E2, p1NLoc.ex ⟨y, v⟩ =
      g (p1NPre p1NLoc (ηe x₀) (Sum.inl (p1Mob (cf κ) y)))) :
    ∃ m : ℝ, 0 < m ∧ ∃ Hm : ℝ, Hm < 1 ∧ ∀ H : ℝ, Hm ≤ H → H < 1 → ∀ y : S2,
      4 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
        ((g (retr (p1ng1Kq hA δ h0 hmono hD cf H
          ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) y)) : S2) : E3) := by
  set M : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := p1nf4Mu cf κ with hM
  have hMy : ∀ y, M y = p1Mob (cf κ) y := fun _ => rfl
  -- the bound on the whole sphere
  choose V' hV' using hrel
  set F' : S2 → S2 := fun y => p1NLoc.ex ⟨y, V' y⟩ with hF'
  have hrel : ∀ y, F' y = g (p1NPre p1NLoc (ηe x₀) (Sum.inl (p1Mob (cf κ) y))) := hV'
  have hc' : Continuous F' := by
    rw [show F' = fun y => g (p1NPre p1NLoc (ηe x₀) (Sum.inl (p1Mob (cf κ) y))) from funext hrel]
    exact hg.comp ((p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x₀).1).comp
      (continuous_inl.comp (contMDiff_p1Mob_left _).continuous))
  have hF : Continuous fun y : S2 => 1 + inner ℝ (p1lCen (y : E3))
      ((F' y : S2) : E3) :=
    continuous_const.add (p1ng1_continuous_cen.inner (continuous_subtype_val.comp hc'))
  obtain ⟨y₁, -, hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := S2)) hF.continuousOn
  set m₁ := 1 + inner ℝ (p1lCen (y₁ : E3)) ((F' y₁ : S2) : E3)
    with hm₁
  have hm₁0 : 0 < m₁ := p1ng1_cen_ex_pos y₁ _
  have hmin' : ∀ y : S2, m₁ ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((F' y : S2) : E3) := fun y => hmin (mem_univ y)
  -- near the node
  set ζ := p1nsZeta p1nsChit (ηe x₀) with hζ
  have hζc : Continuous fun y : S2 => ζ (Sum.inl y) :=
    (p1ns_zeta_continuous (contMDiff_p1nsCut _ _).continuous (fun y hy => p1nsChit_eq_zero hy)
      (p1NEta_spec hA δ h0 hmono hD x₀).1).comp continuous_inl
  set v₀ : E2 := ζ (Sum.inl (pt 2)) with hv₀
  have h2s : (pt 2 : S2) ∈ (φp).source := mem_extChartAt_source _
  have hK2 : (φp).symm v₀ = p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2)) := by
    have h := p1NLoc_chart h2s (p1lCen_of_chart_lt h2s
      (by rw [p1ng_phi_pt2, norm_zero]; exact one_pos)) (ηe x₀ (Sum.inl (pt 2)))
    have e1 : v₀ = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
        (ηe x₀ (Sum.inl (pt 2))) := by
      change p1nsChit (pt 2) • _ = _
      rw [p1nsChit_eq_one (by rw [p1nsHt_pt2]; norm_num), one_smul]
    rw [p1ng_phi_pt2, zero_add, ← e1] at h
    exact h.symm
  have hG : Continuous fun v : E2 => 1 + inner ℝ ((pt 2 : S2) : E3)
      ((g ((φp).symm v) : S2) : E3) :=
    continuous_const.add (continuous_const.inner
      (continuous_subtype_val.comp (hg.comp (p1nn_continuous_symm (pt 2)))))
  have hcen2 : p1lCen ((pt 2 : S2) : E3) = ((pt 2 : S2) : E3) :=
    p1ns_cen_eq (by rw [p1nsHt_pt2]; norm_num)
  have hG0 : m₁ ≤ 1 + inner ℝ ((pt 2 : S2) : E3) ((g ((φp).symm v₀) : S2) : E3) := by
    have h := hmin' (pt 2)
    rwa [hrel, hM2, ← hK2, hcen2] at h
  have hev : ∀ᶠ v in 𝓝 v₀, m₁ / 2 < 1 + inner ℝ ((pt 2 : S2) : E3)
      ((g ((φp).symm v) : S2) : E3) :=
    hG.continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hev
  have e1 : ∀ᶠ w in 𝓝 (pt 2 : S2), ‖φp w‖ < r / 2 := by
    have h := (continuousAt_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).norm
    have h2 : ‖φp (pt 2 : S2)‖ < r / 2 := by rw [p1ng_phi_pt2, norm_zero]; positivity
    exact h.eventually (gt_mem_nhds h2)
  have e2 : ∀ᶠ w in 𝓝 (pt 2 : S2), ‖ζ (Sum.inl w) - v₀‖ < r / 2 := by
    have h := ((hζc.continuousAt (x := pt 2)).sub_const v₀).norm
    have h2 : ‖ζ (Sum.inl (pt 2)) - v₀‖ < r / 2 := by rw [← hv₀, sub_self, norm_zero]; positivity
    exact h.eventually (gt_mem_nhds h2)
  have e3 : ∀ᶠ w in 𝓝 (pt 2 : S2), 1 / 2 < p1nsHt (M.symm w) := by
    have hs2 : M.symm (pt 2) = pt 2 := by
      have h := M.symm_apply_apply (pt 2)
      rwa [hMy, hM2] at h
    exact (contMDiff_p1nsHt.continuous.comp M.symm.continuous).continuousAt.eventually
      (lt_mem_nhds (by change 1 / 2 < p1nsHt (M.symm (pt 2)); rw [hs2, p1nsHt_pt2]; norm_num))
  obtain ⟨H₁, hH₁, hH₁'⟩ := p1ng1_ht_nhds (e1.and (e2.and e3))
  refine ⟨m₁ / 8, by positivity, max H₁ (4 / 5), max_lt hH₁ (by norm_num), fun H hH hH1 y => ?_⟩
  by_cases hy : p1nsHt (p1nf4Mu cf κ y) ≤ H
  · have hK := p1ng1KE_act hA δ h0 hmono hD (cf := cf) hH1
      ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) (y := y) hy
    have h := hmin' y
    rw [hrel] at h
    have h8 : 4 * (m₁ / 8) ≤ m₁ := by linarith
    rw [hK, retr_coe]
    exact h8.trans h
  · have hy' : H < p1nsHt (p1nf4Mu cf κ y) := not_le.1 hy
    obtain ⟨k1, k2, k3⟩ := hH₁' (M y) (lt_of_le_of_lt ((le_max_left _ _).trans hH) hy')
    rw [M.symm_apply_apply] at k3
    have hK := p1ng1Kq_near hA δ h0 hmono hD (cf := cf) (H := H)
      ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) (y := y)
      (((le_max_right H₁ (4 / 5)).trans hH).trans hy'.le)
    have hZv := (p1ng1Zq_near hA δ h0 hmono hD (cf := cf) (H := H)
      ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) y).trans_lt k2
    rw [hK, retr_coe, p1ns_cen_eq k3.le]
    refine le_trans (by linarith) (le_of_lt (hrb ?_))
    rw [dist_eq_norm, add_sub_assoc]
    exact (norm_add_le _ _).trans_lt (by linarith [k1, hZv])
end Margin

/-! ## 2. The far part where the cut-off is `1`, for two atlases -/

section Sec

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]
variable {cf cg : Pa → p1Conf3} {gf : S2 → S2}

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

lemma p1tc1_sec_main {χ : S2 → ℝ} {κ : Pa} {x : EU 0} {η' : Section E2 twoSpheres} {Gf : E2 → E2}
    (hT : η' = p1ng1Sec hA δ h0 hmono hD cf cg gf Gf χ κ x) {y : S2} (h1 : χ y = 1)
    (hy : p1ng1T hA δ h0 hmono hD cf gf κ x y ∈ p1NLocImg y) :
    p1NPre p1NLoc η' (Sum.inl y) =
      gf (p1NPre p1NLoc (ηe x) (Sum.inl (p1Mob (cf κ) y))) := by
  have e : η' (Sum.inl y) = p1NLocInv y (p1ng1T hA δ h0 hmono hD cf gf κ x y) := by
    rw [hT]
    change χ y • _ = _
    rw [h1, one_smul]
  exact (congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) e).trans (p1NLoc_ex_inv hy)

lemma p1tc1_sec_ghost {Ge : E2 → E2} {O : Set E2} (hO : ∀ v ∈ O, Ge v = φp (gf ((φp).symm v)))
    (hOs : ∀ v ∈ O, gf ((φp).symm v) ∈ (φp).source) {χ : S2 → ℝ} {κ : Pa} {x : EU 0}
    {η' : Section E2 twoSpheres}
    (hT : η' = p1ng1Sec hA δ h0 hmono hD cf cg gf Ge χ κ x) {y : S2} (h1 : χ y = 1)
    (hy : φp (p1NPre p1NLoc (ηe x) (Sum.inr (p1Mob (cg κ) y))) ∈ O) :
    p1NPre p1NLoc η' (Sum.inr y) =
      gf (p1NPre p1NLoc (ηe x) (Sum.inr (p1Mob (cg κ) y))) := by
  set y' := p1Mob (cg κ) y with hy'
  have r1 : p1NPre p1NLoc (ηe x) (Sum.inr y') ∈ (φp).source := p1ng1_inr_source _ _
  have e : η' (Sum.inr y) = φp (gf (p1NPre p1NLoc (ηe x) (Sum.inr y'))) := by
    rw [hT]
    change χ y • Ge (ηe x (Sum.inr y')) = _
    have e0 : (ηe x (Sum.inr y') : E2) = φp (p1NPre p1NLoc (ηe x) (Sum.inr y')) :=
      (p1ng1_loc_inr _ _).symm
    rw [h1, one_smul]
    exact (congrArg Ge e0).trans ((hO _ hy).trans
      (congrArg (fun q => φp (gf q)) ((φp).left_inv r1)))
  have hs := hOs _ hy
  rw [(φp).left_inv r1] at hs
  refine (φp).injOn (p1ng1_inr_source _ _) hs ?_
  rw [p1ng1_loc_inr, e]

end Sec

/-- A point above the height of `y(b, 0)` is `e₂` or `y(s, t)` with `s ≥ b`. -/
lemma p1tc1_pt_of_ht {y : S2} {b : ℝ} (hy : ¬ p1nsHt y < p1nsHt (p1ng1Pt b 0)) :
    y = pt 2 ∨ ∃ s t, b ≤ s ∧ y = p1ng1Pt s t := by
  by_cases h2 : y = pt 2
  · exact Or.inl h2
  have hn : y ≠ -pt 2 := fun e => hy (e ▸ p1ng1_ht_neg_lt b)
  have hne : nodeU_chart y ≠ 0 := fun h =>
    h2 (by rw [← nodeSa_chi_symm_chi hn, h, nodeSa_chi_symm_zero])
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq hne
  have e : y = p1ng1Pt (p.1 - 1) p.2 := by
    rw [p1ng1Pt, sub_add_cancel, Prod.mk.eta, hp, nodeSa_chi_symm_chi hn]
  refine Or.inr ⟨p.1 - 1, p.2, not_lt.1 fun h => hy ?_, e⟩
  rw [e]
  exact (p1ng1_ht_pt_lt _ _).2 h

/-! ## 3. The lift -/

section Core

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

set_option maxHeartbeats 2000000 in
-- the far part and the neck part are combined for two atlases
include hGA hGC hσD hδ0 hδ hW hs1 hsB hβ in
/-- **The lift near `a = 0` for two atlases and general neck coefficients.** -/
theorem p1tc1_lift_core {g : S2 → S2} (hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
    {O : Set E2} {Ge : E2 → E2} (hOo : IsOpen O) (hGes : ContDiff ℝ ∞ Ge)
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source)
    (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    {w₀ : W} {bf k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
    (HC : P1tc1Coef w₀ bf k1 k2 dp dm M Vw)
    {S : ScBanach} {Us : Set (S 0)} (hUs : IsOpen Us)
    {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) Us a)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth Us x)
    {P : S 0 → ℂ × W} (hPs : IsScSmooth (F := ScBanach.const (ℂ × W)) Us P)
    (hPb : ∀ s ∈ Us, bf (P s) = a s) (hPz : ∀ s ∈ Us, a s = 0 ↔ (P s).1 = 0)
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (hP₀ : P s₀ = ((0 : ℂ), w₀))
    (hpt : ∀ s ∈ Us, g (p1NPre p1NLoc (ηA (x s))
      (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) (pt 1)))) = pt 1)
    (hadm₁ : ∀ s ∈ Us, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hr₀' : x₀' ∈ N₂)
    (hOg : ∀ y, φp (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr y)) ∈ O)
    (hrel : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inl y) =
      g (p1NPre p1NLoc (ηA (x s₀)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀)) y))))
    (hrelg : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inr y) =
      g (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)) y))))
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ Us ∧
      ∃ X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V X ∧ X s₀ = x₀' ∧
        P1tc1NeckForm bf k1 k2 dp dm M Vw P V ∧
        ∀ s ∈ V, X s ∈ N₂ ∧ ‖(P s).1‖ < η₀ ∧ P s ∈ p1ttLa k1 k2 ∧
          sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (dm (P s) - dp (P s))) * sdnl_cZ (P s).1 ∧
          (a s = 0 → ∀ y, p1NPre p1NLoc (ηB (X s)) (Sum.inl y) =
              g (p1NPre p1NLoc (ηA (x s)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) y))) ∧
            p1NPre p1NLoc (ηB (X s)) (Sum.inr y) =
              g (p1NPre p1NLoc (ηA (x s)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) y)))) ∧
          (a s ≠ 0 → (∀ y, p1NGl β (P s).1 (p1NPre p1NLoc (ηB (X s))) y =
              g (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s))) (p1Mob (p1ttCf k1 k2 dp (P s)) y))) ∧
            ∀ y, p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Inv (nodeSa_c (P s).1) y) =
              p1ng1Inv (nodeSa_c (a s)) (p1Mob (p1ttCg k1 k2 dm (P s)) y)) := by
  have hUsd : IsScDomain S Us := p1nsi_isScDomain hUs
  have hκ : ((0 : ℂ), w₀) ∈ p1ttLa k1 k2 := p1ttLa_zero rfl
  have hcA : ∀ x, Continuous (p1NPre p1NLoc (ηA x)) := fun x =>
    p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x).1
  have hcB : ∀ x, Continuous (p1NPre p1NLoc (ηB x)) := fun x =>
    p1ng1_continuous_pre (p1NEta_spec hB δ h0 hmono hDB x).1
  obtain ⟨Sn, hSn1, hSn⟩ := p1ng1_exists_nbhd hA δ h0 hmono hD (fun j => (hs1 j).ge) hOo (x s₀)
    hOg
  obtain ⟨N₃, hN₃, hN₃o, h0N₃⟩ := _root_.eventually_nhds_iff.1 hSn
  -- the neck part
  obtain ⟨σ, -, hneck⟩ := p1tc1_neck hA hD hs1 hB hDB hGC hσD hsB hδ0 hδ hW hβ hgs.continuous hOo
    hGes hOs hO HC hUs has hxs hPs hPb hPz hs₀ hP₀ hadm₁ hN₂o hadm₂ hr₀' hOg hη₀ 0
  -- heights and the cut-off
  set Hs : ℝ := p1nsHt (p1ng1Pt (σ + 1) 0) with hHs
  have hHs1 : Hs < 1 := p1ng1_ht_pt_lt_one _
  set Ha : ℝ := max (19 / 20) Hs with hHa
  have hHa1 : Ha < 1 := max_lt (by norm_num) hHs1
  set H' : ℝ := (1 + Ha) / 2 with hH'
  have hH'1 : H' < 1 := by rw [hH']; linarith
  obtain ⟨hΛo, hcf, hcg⟩ := p1tt_families HC.k1_smooth HC.k2_smooth HC.dp_smooth HC.dm_smooth
  obtain ⟨H₁, hH₁1, hH₁⟩ := p1ng1_exists_height (f := p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀)))
    (p1nf4Mu (p1ttCf k1 k2 dp) ((0 : ℂ), w₀)).continuous
    (fun y hy => p1tt_cf_zero_pt2 rfl hy) hH'1
  obtain ⟨H₂, hH₂1, hH₂⟩ := p1ng1_exists_height (f := p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)))
    (p1nf4Mu (p1ttCg k1 k2 dm) ((0 : ℂ), w₀)).continuous
    (fun y hy => p1tc1_cg_zero_pt2 rfl hy) hH'1
  obtain ⟨m, hm, Hm, hHm1, hmar'⟩ := p1tc1_margin hA δ h0 hmono hD (cf := p1ttCf k1 k2 dp)
    (κ := ((0 : ℂ), w₀)) (x₀ := x s₀) hgs.continuous (p1tt_cf_zero_at rfl)
    (fun y => ⟨_, hrel y⟩)
  set Hh : ℝ := max (max H₁ H₂) (max (4 / 5) Hm) with hHh
  have hHh1 : Hh < 1 := max_lt (max_lt hH₁1 hH₂1) (max_lt (by norm_num) hHm1)
  have hHh4 : 4 / 5 ≤ Hh := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨b₂, hb₂⟩ := p1ng1_exists_ht_gt hHh1
  -- the far part
  have hxc : ContinuousOn x Us := hxs.isSc1.isSc0.continuousOn_base
  have hac : ContinuousOn a Us := has.isSc1.isSc0.continuousOn_base
  have hPc : ContinuousOn P Us := hPs.isSc1.isSc0.continuousOn_base
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨GB⟩ := exists_glueData (E := E3) sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨V₁, hV₁o, hs₀V, hV₁U, T, hTs, hT⟩ := p1mx_far (cf := p1ttCf k1 k2 dp)
    (cg := p1ttCg k1 k2 dm) (gf := g) (Gf := Ge) hA δ h0 hmono hD hGA hs1 hB hsB hDB As δ h0 hmono
    hΛo hΛo hcf hcg hHh1 hHh4 GB hgs hGes hm hUs hPc hPs hxc hxs hs₀
    (by rw [hP₀]; exact hκ) (by rw [hP₀]; exact hκ)
    (by rw [hP₀]; exact hmar' Hh ((le_max_right _ _).trans (le_max_right _ _)) hHh1) (H' := H')
    (p1ng1Phi Ha) (p1ng1Phi_near hHa1)
    (fun y hy => p1ng1Phi_eq_one hHa1 (hy.le.trans (le_max_left _ _)))
    (fun y hy => p1ng1Phi_supp hHa1 hy)
    (fun y hy => by
      rw [hP₀]; exact lt_of_lt_of_le (hH₁ y hy) ((le_max_left _ _).trans (le_max_left _ _)))
    (fun y hy => by
      rw [hP₀]; exact lt_of_lt_of_le (hH₂ y hy) ((le_max_right _ _).trans (le_max_left _ _)))
    (fun s _ => hcA _)
    (fun s hs => by rw [p1ng1T, p1nf4Mu_apply]; exact hpt s hs)
  -- a neighbourhood where the readings lie in `O`
  set V₂ : Set (S 0) := V₁ ∩ (Us ∩ x ⁻¹' N₃) with hV₂
  have hV₂o : IsOpen V₂ := hV₁o.inter (hxc.isOpen_inter_preimage hUs hN₃o)
  have hs₀2 : s₀ ∈ V₂ := ⟨hs₀V, hs₀, h0N₃⟩
  have hV₂d : IsScDomain S V₂ := p1nsi_isScDomain hV₂o
  have hlow : ∀ s ∈ V₂, ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NPre p1NLoc (ηB (T s)) (Sum.inl y) = g (p1NPre p1NLoc (ηA (x s))
        (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) y))) ∧
      p1NPre p1NLoc (ηB (T s)) (Sum.inr y) = g (p1NPre p1NLoc (ηA (x s))
        (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) y))) ∧
      p1nsHt (p1Mob (p1ttCf k1 k2 dp (P s)) y) < p1nsHt (p1ng1Pt b₂ 0) ∧
      p1nsHt (p1Mob (p1ttCg k1 k2 dm (P s)) y) < p1nsHt (p1ng1Pt b₂ 0) := by
    intro s hs y hy
    have hya : p1nsHt y ≤ Ha := hy.le.trans (le_max_right _ _)
    obtain ⟨-, hb1, hb2⟩ := hT s hs.1
    obtain ⟨c1, c2, c3⟩ := hb1 y (by rw [hH']; linarith)
    have hχ := p1ng1Phi_eq_one hHa1 hya
    exact ⟨p1tc1_sec_main hA δ h0 hmono hD hb2 hχ c3,
      p1tc1_sec_ghost hA δ h0 hmono hD hO hOs hb2 hχ ((hN₃ _ hs.2.2).1 _), c1.trans hb₂,
      c2.trans hb₂⟩
  have hbl : ∀ s' ∈ Ioo σ (σ + 1), ∀ t, p1nsHt (p1ng1Pt s' t) < p1nsHt (p1ng1Pt (σ + 1) 0) :=
    fun s' hs' t => (p1ng1_ht_pt_lt _ _).2 hs'.2
  have hlow0 := hlow s₀ hs₀2
  rw [hP₀] at hlow0
  obtain ⟨V, hVo, hsV, hVs, X, hXs, hX0, hNF, hX⟩ := hneck hV₂o hs₀2 (hTs.of_subset hV₂d
    fun s hs => hs.1) (fun s hs s' hs' t => ⟨(hlow s hs _ (hbl s' hs' t)).1,
      (hlow s hs _ (hbl s' hs' t)).2.1⟩)
    (fun y hy => ⟨p1ng1_ex_inj _ ((hlow0 y hy).1.trans (hrel y).symm),
      p1ng1_ex_inj _ ((hlow0 y hy).2.1.trans (hrelg y).symm)⟩)
    (fun s' _ t => ⟨hrel _, hrelg _⟩)
  -- the last neighbourhood
  set R₁ : ℝ := glSmall (2 * b₂ + 2) with hR₁
  set R₂ : ℝ := min (1 / 2) (glSmall (2 * σ + 5)) with hR₂
  have hR₂0 : 0 < R₂ := lt_min (by norm_num) (glSmall_pos _)
  set V' : Set (S 0) := (Us ∩ (fun s => ‖a s‖) ⁻¹' Iio R₁ ∩
    (Us ∩ (fun s => ‖(P s).1‖) ⁻¹' Iio R₂)) ∩ V with hV'
  have hV'o : IsOpen V' := ((hac.norm.isOpen_inter_preimage hUs isOpen_Iio).inter
    ((continuous_fst.comp_continuousOn hPc).norm.isOpen_inter_preimage hUs isOpen_Iio)).inter hVo
  have ha₀ : a s₀ = 0 := (hPz s₀ hs₀).2 (by rw [hP₀])
  have hs₀' : s₀ ∈ V' := by
    refine ⟨⟨⟨hs₀, ?_⟩, hs₀, ?_⟩, hsV⟩
    · change ‖a s₀‖ < R₁; rw [ha₀, norm_zero]; exact glSmall_pos _
    · change ‖(P s₀).1‖ < R₂; rw [hP₀, norm_zero]; exact hR₂0
  have hsub : V' ⊆ V := fun s hs => hs.2
  obtain ⟨ε, h₁, Hy, hdom⟩ := hNF
  refine ⟨V', hV'o, hs₀', fun s hs => hs.1.1.1, X, hXs.of_subset (p1nsi_isScDomain hV'o) hsub,
    hX0, ⟨ε, h₁, Hy, fun s hs => hdom s (hsub hs)⟩, fun s hs => ?_⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hX s hs.2
  have hs2 : s ∈ V₂ := (hVs hs.2).2
  have hL := hlow s hs2
  have hLm : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NPre p1NLoc (ηB (X s)) (Sum.inl y) = p1NPre p1NLoc (ηB (T s)) (Sum.inl y) ∧
      p1NPre p1NLoc (ηB (X s)) (Sum.inr y) = p1NPre p1NLoc (ηB (T s)) (Sum.inr y) := fun y hy =>
    ⟨congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) (n5 y hy).1,
      congrArg (fun v : E2 => p1NLoc.ex ⟨pt 2, v⟩) (n5 y hy).2⟩
  have hDc : Continuous (p1Mob (p1ttCf k1 k2 dp (P s))) :=
    (p1nf4Mu (p1ttCf k1 k2 dp) (P s)).continuous
  have hCc : Continuous (p1Mob (p1ttCg k1 k2 dm (P s))) :=
    (p1nf4Mu (p1ttCg k1 k2 dm) (P s)).continuous
  refine ⟨n1, n2, n3, n4, fun has0 => ?_, fun has0 => ?_⟩
  · -- `a = 0`
    have key : ∀ y, y ≠ pt 2 → p1NPre p1NLoc (ηB (X s)) (Sum.inl y) =
          g (p1NPre p1NLoc (ηA (x s)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) y))) ∧
        p1NPre p1NLoc (ηB (X s)) (Sum.inr y) =
          g (p1NPre p1NLoc (ηA (x s)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) y))) := by
      intro y hy2
      by_cases hy : p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0)
      · exact ⟨(hLm y hy).1.trans (hL y hy).1, (hLm y hy).2.trans (hL y hy).2.1⟩
      · obtain ⟨s', t, hs', rfl⟩ := (p1tc1_pt_of_ht hy).resolve_left hy2
        exact n6 has0 s' (by linarith) t
    have hdense : Dense ({pt 2}ᶜ : Set S2) := by
      have : Nontrivial S2 := ⟨⟨pt 0, pt 2, by simpa using pt_injective.ne (by decide)⟩⟩
      exact dense_compl_singleton _
    intro y
    exact ⟨congrFun (Continuous.ext_on hdense ((hcB (X s)).comp continuous_inl)
        (hgs.continuous.comp ((hcA (x s)).comp (continuous_inl.comp hDc)))
        fun z hz => (key z hz).1) y,
      congrFun (Continuous.ext_on hdense ((hcB (X s)).comp continuous_inr)
        (hgs.continuous.comp ((hcA (x s)).comp (continuous_inr.comp hCc)))
        fun z hz => (key z hz).2) y⟩
  · -- `a ≠ 0`
    have hsU := hV₁U hs2.1
    have ha' : (P s).1 ≠ 0 := fun e => has0 ((hPz s hsU).2 e)
    have hb0 : bf (P s) ≠ 0 := by rw [hPb s hsU]; exact has0
    have hconj : ∀ y, p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Inv (nodeSa_c (P s).1) y) =
        p1ng1Inv (nodeSa_c (a s)) (p1Mob (p1ttCg k1 k2 dm (P s)) y) := fun y => by
      have := p1tt_conj n3 ha' hb0 (Hy.cb _ (hdom s hs.2)) y
      rwa [hPb s hsU] at this
    refine ⟨fun y => ?_, hconj⟩
    have ha2 : ‖a s‖ < glSmall (2 * b₂ + 2) := hs.1.1.2
    have hP2 : ‖(P s).1‖ < R₂ := hs.1.2.2
    have hR1 := lt_glLength has0 ha2
    have hR2 := lt_glLength ha' (hP2.trans_le (min_le_right _ _))
    have hP12 : ‖(P s).1‖ < 1 / 2 := hP2.trans_le (min_le_left _ _)
    have ha12 : ‖a s‖ < 1 / 2 := ha2.trans_le (min_le_left _ _)
    obtain ⟨ζ, hN, -⟩ := hadm₁ s hsU
    obtain ⟨ζ', hN'⟩ := hadm₂ _ n1
    by_cases hy : p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0)
    · rw [p1ng1_gl_low hβ _ (b := σ + 1) (by linarith) hy,
        p1ng1_gl_low hβ _ (b := b₂) (by linarith) (hL y hy).2.2.1]
      exact (hLm y hy).1.trans (hL y hy).1
    -- the points on the ghost side
    have hgh : ∀ z, p1nsHt z < p1nsHt (p1ng1Pt (σ + 1) 0) →
        p1NGl β (P s).1 (p1NPre p1NLoc (ηB (X s))) (p1ng1Inv (nodeSa_c (P s).1) z) =
          g (p1NGl β (a s) (p1NPre p1NLoc (ηA (x s)))
            (p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Inv (nodeSa_c (P s).1) z))) := fun z hz => by
      rw [hconj, p1ng1_gl_ghost hβ p1NLoc_affine hN' ha' hP12 (b := σ + 1) (by linarith) hz,
        p1ng1_gl_ghost hβ p1NLoc_affine hN has0 ha12 (b := b₂) (by linarith) (hL z hz).2.2.2]
      exact (hLm z hz).2.trans (hL z hz).2.1
    rcases p1tc1_pt_of_ht hy with rfl | ⟨s', t, hs', rfl⟩
    · have := hgh (-pt 2) (p1ng1_ht_neg_lt _)
      rwa [p1ng1_inv_neg] at this
    · by_cases h5 : s' < glLength (P s).1 - σ
      · exact n7 has0 s' ⟨by linarith, h5⟩ t
      · have e : p1ng1Pt s' t = p1ng1Inv (nodeSa_c (P s).1)
            (p1ng1Pt (glLength (P s).1 - s') (glTwist (P s).1 - t)) := by
          rw [p1mx_inv_pt, sub_sub_cancel, sub_sub_cancel]
        rw [e]
        exact hgh _ ((p1ng1_ht_pt_lt _ _).2 (by linarith [not_lt.1 h5]))

end Core

end GWMemoir
