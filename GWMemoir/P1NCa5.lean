import GWMemoir.P1NCa4
import GWMemoir.P1MXa11
import GWMemoir.P1CCa18

/-!
# The new section on the first sphere, for maps known below every height

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56) and
Lemmas 3.14–3.17, for the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with
one node.

`GWMemoir.p1mx_far` gives the section of `g ∘ exp(η_x) ∘ D` for an sc-smooth `x(s) ∈ E_{u₀}`.  Near
a point `a₁ ≠ 0`, `a₂ = 0` of a corner chart the map on the first sphere is `V = ⊕_{a₁}(u_A, u_B)`,
and `V = exp(η_x)` at height `≤ H` only, for an `x` that depends on `H < 1`
(`GWMemoir.p1nc1_exists_glue`).

* **`p1nc1_margin`**: the margin of `p1mx_far` at the base point is bounded below for all such `x`,
  uniformly as `H → 1`;
* `P1ncFar`: the hypothesis on `V`; **`p1nc1_far`**: the new section for `V`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

section Margin

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- `exp` at a point of the upper half in the chart at `e₂`. -/
lemma p1nc1_ex_chart {y : S2} (hy : 1 / 2 ≤ p1nsHt y) (v : E2) :
    p1NLoc.ex ⟨y, v⟩ = (φp).symm (φp y + tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y v) :=
  p1NLoc_chart (p1ns_mem_source_pt2 (by linarith)) (p1lCen_eq_pt hy) v

lemma p1nc1_img_pos {y w : S2} (h : w ∈ p1NLocImg y) :
    0 < 1 + inner ℝ (p1lCen (y : E3)) (w : E3) := by
  have := p1ng1_cen_ex_pos y (p1NLocInv y w)
  rwa [p1NLoc_ex_inv h] at this

/-- **The margin at the base point, uniformly in the height.** -/
theorem p1nc1_margin {cf : Pa → p1Conf3} {g : S2 → S2} (hg : Continuous g) {κ : Pa}
    (hM2 : p1Mob (cf κ) (pt 2) = pt 2) {V : S2 → S2} (hV : Continuous V) (hV2 : V (pt 2) ≠ -pt 2)
    (hrel : ∀ y, g (V (p1Mob (cf κ) y)) ∈ p1NLocImg y) :
    ∃ m : ℝ, 0 < m ∧ ∃ Hm : ℝ, Hm < 1 ∧ ∀ H : ℝ, Hm ≤ H → H < 1 → ∀ x₀ : EU 0,
      (∀ y, p1nsHt y ≤ (1 + H) / 2 → p1NPre p1NLoc (ηe x₀) (Sum.inl y) = V y) →
      p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2)) = V (pt 2) → ∀ y : S2,
      4 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
        ((g (retr (p1ng1Kq hA δ h0 hmono hD cf H
          ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) y)) : S2) : E3) := by
  set M : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := p1nf4Mu cf κ with hM
  have hMy : ∀ y, M y = p1Mob (cf κ) y := fun _ => rfl
  have hc' : Continuous fun y : S2 => g (V (p1Mob (cf κ) y)) := hg.comp (hV.comp M.continuous)
  have hF : Continuous fun y : S2 => 1 + inner ℝ (p1lCen (y : E3))
      ((g (V (p1Mob (cf κ) y)) : S2) : E3) :=
    continuous_const.add (p1ng1_continuous_cen.inner (continuous_subtype_val.comp hc'))
  obtain ⟨y₁, -, hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := S2)) hF.continuousOn
  set m₁ := 1 + inner ℝ (p1lCen (y₁ : E3)) ((g (V (p1Mob (cf κ) y₁)) : S2) : E3) with hm₁
  have hm₁0 : 0 < m₁ := p1nc1_img_pos (hrel y₁)
  have hmin' : ∀ y : S2, m₁ ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((g (V (p1Mob (cf κ) y)) : S2) : E3) := fun y => hmin (mem_univ y)
  -- near the node
  set v₀ : E2 := φp (V (pt 2)) with hv₀
  have hK2 : (φp).symm v₀ = V (pt 2) := p1ng_symm_phi hV2
  have hG : Continuous fun v : E2 => 1 + inner ℝ ((pt 2 : S2) : E3)
      ((g ((φp).symm v) : S2) : E3) :=
    continuous_const.add (continuous_const.inner
      (continuous_subtype_val.comp (hg.comp (p1nn_continuous_symm (pt 2)))))
  have hcen2 : p1lCen ((pt 2 : S2) : E3) = ((pt 2 : S2) : E3) :=
    p1ns_cen_eq (by rw [p1nsHt_pt2]; norm_num)
  have hG0 : m₁ ≤ 1 + inner ℝ ((pt 2 : S2) : E3) ((g ((φp).symm v₀) : S2) : E3) := by
    have h := hmin' (pt 2)
    rwa [hM2, ← hK2, hcen2] at h
  have hev : ∀ᶠ v in 𝓝 v₀, m₁ / 2 < 1 + inner ℝ ((pt 2 : S2) : E3)
      ((g ((φp).symm v) : S2) : E3) :=
    hG.continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hev
  have e1 : ∀ᶠ w in 𝓝 (pt 2 : S2), ‖φp w‖ < r / 2 := by
    have h := (continuousAt_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).norm
    have h2 : ‖φp (pt 2 : S2)‖ < r / 2 := by rw [p1ng_phi_pt2, norm_zero]; positivity
    exact h.eventually (gt_mem_nhds h2)
  have e2 : ∀ᶠ w in 𝓝 (pt 2 : S2), ‖φp (V w) - v₀‖ < r / 2 := by
    have h : ContinuousAt (fun w => ‖φp (V w) - v₀‖) (pt 2) :=
      ((ContinuousAt.comp (g := fun y : S2 => φp y) (p1nc1_continuousAt_phi hV2)
        hV.continuousAt).sub_const v₀).norm
    have h2 : ‖φp (V (pt 2)) - v₀‖ < r / 2 := by rw [← hv₀, sub_self, norm_zero]; positivity
    exact h.eventually (gt_mem_nhds h2)
  have e3 : ∀ᶠ w in 𝓝 (pt 2 : S2), 1 / 2 < p1nsHt (M.symm w) := by
    have hs2 : M.symm (pt 2) = pt 2 := by
      have h := M.symm_apply_apply (pt 2)
      rwa [hMy, hM2] at h
    exact (contMDiff_p1nsHt.continuous.comp M.symm.continuous).continuousAt.eventually
      (lt_mem_nhds (by change 1 / 2 < p1nsHt (M.symm (pt 2)); rw [hs2, p1nsHt_pt2]; norm_num))
  obtain ⟨H₁, hH₁, hH₁'⟩ := p1ng1_ht_nhds (e1.and (e2.and e3))
  refine ⟨m₁ / 8, by positivity, max H₁ (4 / 5), max_lt hH₁ (by norm_num),
    fun H hH hH1 x₀ hx hx2 y => ?_⟩
  have h8 : 4 * (m₁ / 8) ≤ m₁ := by linarith
  by_cases hy : p1nsHt (p1nf4Mu cf κ y) ≤ H
  · have hK := p1ng1KE_act hA δ h0 hmono hD (cf := cf) hH1
      ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) (y := y) hy
    have h := hmin' y
    rw [hK, retr_coe]
    have e := hx (p1nf4Mu cf κ y) (by linarith)
    change p1NLoc.ex ⟨p1nf4Mu cf κ y, ηe x₀ (Sum.inl (p1nf4Mu cf κ y))⟩ = _ at e
    refine h8.trans ?_
    rw [e]
    exact h
  · have hy' : H < p1nsHt (p1nf4Mu cf κ y) := not_le.1 hy
    obtain ⟨k1, k2, k3⟩ := hH₁' (M y) (lt_of_le_of_lt ((le_max_left _ _).trans hH) hy')
    rw [M.symm_apply_apply] at k3
    have hh45 : 4 / 5 ≤ p1nsHt (p1nf4Mu cf κ y) := ((le_max_right H₁ (4 / 5)).trans hH).trans hy'.le
    have hK := p1ng1Kq_near hA δ h0 hmono hD (cf := cf) (H := H)
      ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) (y := y) hh45
    rw [hK, retr_coe, p1ns_cen_eq k3.le]
    refine le_trans (by linarith) (le_of_lt (hrb ?_))
    set w := p1nf4Mu cf κ y with hw
    have hv2 : p1nsZeta p1nsChit (ηe x₀) (Sum.inl (pt 2)) = v₀ := by
      have h := congrArg φp ((p1nc1_ex_chart (y := pt 2) (by rw [p1nsHt_pt2]; norm_num)
        (ηe x₀ (Sum.inl (pt 2)))).symm.trans hx2)
      rw [p1ng_phi_symm, p1ng_phi_pt2, zero_add] at h
      rw [p1nsZeta_neck _ (by rw [p1nsHt_pt2]; norm_num)]
      exact h
    have hZ : p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H)
        ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) y =
        p1ng1Phi H w • p1nsZeta p1nsChit (ηe x₀) (Sum.inl w) + (1 - p1ng1Phi H w) • v₀ := by
      rw [← hv2]; rfl
    have hΦ0 : 0 ≤ p1ng1Phi H w := by
      change 0 ≤ 1 - p1nsCut H ((1 + H) / 2) w
      have := Real.smoothTransition.le_one ((p1nsHt w - H) / ((1 + H) / 2 - H))
      change p1nsCut H ((1 + H) / 2) w ≤ 1 at this
      linarith
    have hΦ1 : p1ng1Phi H w ≤ 1 := by
      change 1 - p1nsCut H ((1 + H) / 2) w ≤ 1
      have := Real.smoothTransition.nonneg ((p1nsHt w - H) / ((1 + H) / 2 - H))
      change 0 ≤ p1nsCut H ((1 + H) / 2) w at this
      linarith
    have hsplit : ‖p1ng1Phi H w • (φp w + p1nsZeta p1nsChit (ηe x₀) (Sum.inl w) - v₀)‖ ≤
        p1ng1Phi H w * (r / 2) := by
      by_cases hΦ : p1ng1Phi H w = 0
      · rw [hΦ, zero_smul, zero_mul, norm_zero]
      · have hlt : p1nsHt w ≤ (1 + H) / 2 := by
          by_contra hc
          refine hΦ ?_
          change 1 - p1nsCut H ((1 + H) / 2) w = 0
          rw [p1nsCut_eq_one (by linarith) (le_of_lt (not_le.1 hc)), sub_self]
        have h := congrArg φp ((p1nc1_ex_chart (y := w) (by linarith)
          (ηe x₀ (Sum.inl w))).symm.trans (hx w hlt))
        rw [p1ng_phi_symm] at h
        rw [p1nsZeta_neck _ (by linarith), h, norm_smul, Real.norm_of_nonneg hΦ0]
        exact mul_le_mul_of_nonneg_left (le_of_lt k2) hΦ0
    rw [dist_eq_norm]
    have e4 : φp w + p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H)
        ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) y - v₀ =
        p1ng1Phi H w • (φp w + p1nsZeta p1nsChit (ηe x₀) (Sum.inl w) - v₀) +
          (1 - p1ng1Phi H w) • φp w := by
      rw [hZ]; module
    refine lt_of_le_of_lt (le_of_eq (congrArg norm e4)) ((norm_add_le _ _).trans_lt ?_)
    have e5 : ‖(1 - p1ng1Phi H w) • φp w‖ ≤ (1 - p1ng1Phi H w) * (r / 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (le_of_lt k1) (by linarith)
    have e6 : p1ng1Phi H w * (r / 2) + (1 - p1ng1Phi H w) * (r / 2) = r / 2 := by ring
    linarith

end Margin

/-! ## 2. The new section -/

section Far

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **Maps on the first sphere given by sections below every height**: for every `H < 1`, near `s₀`
there is an sc-smooth `X(s) ∈ E_{u₀}` with `exp(η_{X(s)}) = V(s)` on the first sphere at height
`≤ H`, and with the ghost part `θ(s)`. -/
structure P1ncFar {S : ScBanach} (U : Set (S 0)) (s₀ : S 0) (V : S 0 → S2 → S2)
    (θ : S 0 → S2 → E2) : Prop where
  isOpen : IsOpen U
  mem : s₀ ∈ U
  ex : ∀ H < 1, ∃ U' : Set (S 0), IsOpen U' ∧ s₀ ∈ U' ∧ U' ⊆ U ∧ ∃ X : S 0 → EU 0,
    IsScSmooth U' X ∧ ∀ s ∈ U',
      (∀ y, p1nsHt y ≤ H → p1NPre p1NLoc (ηe (X s)) (Sum.inl y) = V s y) ∧
      ∀ y, ηe (X s) (Sum.inr y) = θ s y
  cont : Continuous (V s₀)
  node : V s₀ (pt 2) = (φp).symm (θ s₀ (pt 2))

variable {hA δ h0 hmono hD}
variable (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (h1B : ∀ j, B.s0 j = 1) (hDB : P1NDense hB δ h0 hmono)
  {Λ Λg : Set Pa} (hΛ : IsOpen Λ) (hΛg : IsOpen Λg) {cf cg : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
  (hcg : ∀ κ ∈ Λg, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ)
  {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) {Gf : E2 → E2} (hGf : ContDiff ℝ ∞ Gf)

include hG h1 h1B hΛ hΛg hcf hcg hg hGf in
/-- **The new section on the first sphere** for maps `V(s)` given below every height: an sc-smooth
`F(s)` with `exp(η_{F(s)}) = g ∘ V(s) ∘ M_{cf(κ(s))}` at height `≤ τ`, value `0` at the node, and
the ghost part `G ∘ θ(s) ∘ M_{cg(κ(s))}` with a cut-off. -/
theorem p1nc1_far {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} (HV : P1ncFar hA δ h0 hmono hD U s₀ V θ)
    {κf : S 0 → Pa} (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) (hκ₀ : κf s₀ ∈ Λ)
    (hκg : κf s₀ ∈ Λg) (hf2 : ∀ y, p1Mob (cf (κf s₀)) y = pt 2 ↔ y = pt 2)
    (hg2 : ∀ y, p1Mob (cg (κf s₀)) y = pt 2 → y = pt 2)
    (himg : ∀ y, g (V s₀ (p1Mob (cf (κf s₀)) y)) ∈ p1NLocImg y)
    (hz : ∀ s ∈ U, g (V s (p1Mob (cf (κf s)) (pt 1))) = pt 1) {τ : ℝ} (hτ : τ < 1)
    (hτ1 : 19 / 20 ≤ τ) :
    ∃ V₁ : Set (S 0), IsOpen V₁ ∧ s₀ ∈ V₁ ∧ V₁ ⊆ U ∧
      ∃ F : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V₁ F ∧ ∀ s ∈ V₁,
        p1NEta hB δ h0 hmono hDB (F s) (Sum.inl (pt 2)) = 0 ∧
        (∀ y, p1nsHt y ≤ τ → p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB (F s)) (Sum.inl y) =
          g (V s (p1Mob (cf (κf s)) y))) ∧
        ∀ y, p1NEta hB δ h0 hmono hDB (F s) (Sum.inr y) =
          p1ccHi τ ((1 + τ) / 2) y • Gf (θ s (p1Mob (cg (κf s)) y)) := by
  set τ₂ := (1 + τ) / 2 with hτ₂
  have h12 : τ < τ₂ := by rw [hτ₂]; linarith
  have hτ₂1 : τ₂ < 1 := by rw [hτ₂]; linarith
  obtain ⟨H₁, hH₁1, hH₁⟩ := p1ng1_exists_height (f := p1Mob (cf (κf s₀)))
    (p1nf4Mu cf (κf s₀)).continuous (fun y hy => (hf2 y).1 hy) hτ₂1
  obtain ⟨H₂, hH₂1, hH₂⟩ := p1ng1_exists_height (f := p1Mob (cg (κf s₀)))
    (p1nf4Mu cg (κf s₀)).continuous (fun y hy => hg2 y hy) hτ₂1
  have hfix : p1Mob (cf (κf s₀)) (pt 2) = pt 2 := (hf2 _).2 rfl
  have hV2 : V s₀ (pt 2) ≠ -pt 2 := by rw [HV.node]; exact p1ng_symm_ne _
  obtain ⟨m, hm, Hm, hHm1, hmar⟩ := p1nc1_margin hA δ h0 hmono hD hg.continuous hfix HV.cont hV2
    himg
  obtain ⟨Hh, hHh, hHh1⟩ := exists_between (show max (max H₁ H₂) (max (4 / 5) Hm) < 1 from
    max_lt (max_lt hH₁1 hH₂1) (max_lt (by norm_num) hHm1))
  have hHh2 : H₁ < Hh := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hHh
  have hHh3 : H₂ < Hh := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hHh
  have hHh4 : 4 / 5 < Hh := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hHh
  have hHh5 : Hm < Hh := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hHh
  obtain ⟨U₁, hU₁o, hs₀U₁, hU₁U, X, hXs₁, hX₁⟩ := HV.ex ((1 + Hh) / 2) (by linarith)
  have hκat : ContinuousAt κf s₀ :=
    (hκs.isSc1.isSc0.continuousOn_base : ContinuousOn κf U).continuousAt
      (HV.isOpen.mem_nhds HV.mem)
  obtain ⟨U₂, hU₂s, hU₂o, hs₀U₂⟩ := mem_nhds_iff.1 (hκat.eventually
    (p1ng1_ht_near hcf hκ₀ (H' := τ₂) (H := Hh) fun y hy => (hH₁ y hy).trans hHh2))
  set U' := U₁ ∩ U₂ with hU'
  have hU'o : IsOpen U' := hU₁o.inter hU₂o
  have hs₀U' : s₀ ∈ U' := ⟨hs₀U₁, hs₀U₂⟩
  have hU'U : U' ⊆ U := inter_subset_left.trans hU₁U
  have hX := fun s (hs : s ∈ U') => hX₁ s hs.1
  have hU'd := p1nsi_isScDomain hU'o
  have hXs : IsScSmooth U' X := hXs₁.of_subset hU'd inter_subset_left
  have hκs' : IsScSmooth (F := ScBanach.const Pa) U' κf := hκs.of_subset hU'd hU'U
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨GB⟩ := exists_glueData (E := E3) sphere3_chartsOnto (p1nsCst E3 As) rfl
  have hnode : p1NPre p1NLoc (ηe (X s₀)) (Sum.inl (pt 2)) = V s₀ (pt 2) := by
    have hmt := (p1NEta_spec hA δ h0 hmono hD (X s₀)).2.1 (Sum.inl (pt 2)) (Sum.inr (pt 2))
      (mem_singleton _)
    have hmt' : ηe (X s₀) (Sum.inl (pt 2)) = ηe (X s₀) (Sum.inr (pt 2)) := hmt
    change p1NLoc.ex ⟨pt 2, ηe (X s₀) (Sum.inl (pt 2))⟩ = _
    rw [hmt', (hX s₀ hs₀U').2, p1cc_ex_pt2, HV.node]
  have hχH : ∀ y, p1ccHi τ τ₂ y ≠ 0 → p1nsHt y ≤ τ₂ := fun y hy => p1ccHi_ht h12 hy
  have hle : ∀ {y : S2}, p1nsHt y ≤ Hh → p1nsHt y ≤ (1 + Hh) / 2 := fun h => by linarith
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, F, hFs, hF⟩ := p1mx_far (cf := cf) (cg := cg) (gf := g)
    (Gf := Gf) hA δ h0 hmono hD hG h1 hB h1B hDB As δ h0 hmono
    hΛ hΛg hcf hcg hHh1 hHh4.le GB hg hGf hm hU'o hκs'.isSc1.isSc0.continuousOn_base hκs'
    hXs.isSc1.isSc0.continuousOn_base hXs hs₀U' hκ₀ hκg
    (hmar Hh hHh5.le hHh1 (X s₀) (fun y hy => (hX s₀ hs₀U').1 y hy) hnode) (H' := τ₂)
    (p1ccHi τ τ₂) (p1ccHi_near h12 hτ₂1)
    (fun y hy => p1ccHi_one h12 (hy.le.trans hτ1)) hχH
    (fun y hy => (hH₁ y hy).trans hHh2) (fun y hy => (hH₂ y hy).trans hHh3)
    (fun s _ => p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD (X s)).1)
    (fun s hs => by
      refine Eq.trans ?_ (hz s (hU'U hs))
      have h1' : p1nsHt (p1nf4Mu cf (κf s) (pt 1)) < Hh :=
        hU₂s hs.2 (pt 1) (by rw [p1nsHt_pt1]; linarith)
      exact congrArg g ((hX s hs).1 _ (by
        linarith)))
  refine ⟨V₁, hV₁o, hs₁, hV₁U.trans hU'U, F, hFs, fun s hs => ?_⟩
  obtain ⟨-, h2, h3⟩ := hF s hs
  have hs' := hV₁U hs
  refine ⟨?_, fun y hy => ?_, fun y => ?_⟩
  · refine (congrFun h3 _).trans ?_
    change p1ccHi τ τ₂ (pt 2) • _ = (0 : E2)
    rw [p1ccHi_zero h12 (by rw [p1nsHt_pt2]; exact hτ₂1.le), zero_smul]
  · have e : p1NEta hB δ h0 hmono hDB (F s) (Sum.inl y) =
        p1NLocInv y (p1ng1T hA δ h0 hmono hD cf g (κf s) (X s) y) := by
      refine (congrFun h3 _).trans ?_
      change p1ccHi τ τ₂ y • _ = _
      rw [p1ccHi_one h12 hy, one_smul]
    obtain ⟨k1, -, k3⟩ := h2 y (hy.trans h12.le)
    refine ((congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) e).trans (p1NLoc_ex_inv k3)).trans ?_
    exact congrArg g ((hX s hs').1 _ (hle k1.le))
  · refine (congrFun h3 _).trans ?_
    change p1ccHi τ τ₂ y • Gf (ηe (X s) (Sum.inr (p1nf4Mu cg (κf s) y))) = _
    rw [(hX s hs').2]
    rfl

end Far

end GWMemoir
