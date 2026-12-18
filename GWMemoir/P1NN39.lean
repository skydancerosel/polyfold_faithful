import GWMemoir.P1NN38

/-!
# Two ghost-bubble charts of one stratum: the overlap over `a = 0` near a base point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (the transitions between charts of the same type), for the
ghost-bubble charts `N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.p1nn_sec_zero_Eu` gives, near a base point `x₁`, an open `V ∋ x₁` and an sc-smooth
`v' : E_{u₀} → E_{u₀}` on `V` with `τ(0, x) = (0, v'(x))` on the overlap.  At every `x ∈ V` the
section of `v'(x)` is the formula section `η̃_x = p1nnTil c c' D_{Q(x)} x`
(`GWMemoir.p1nn_sec_zero_rep`), and the points `M_{c'}⁻¹ u_x(D y)` lie in the image of the local
addition at `u₀(y)` (on the main sphere by `GWMemoir.p1nn_til_margin`, on the ghost sphere by
the reading in the chart at `e₂`).  So `u_{v'(x)} = u_x ∘ D_{Q(x)}` at every `x ∈ V`
(**`p1nn_sec_zero_Eu_rel`**), and by `GWMemoir.p1nn_iso_zero_iff` the objects of `(0, x)` and
`(0, v'(x))` are isomorphic as soon as `‖v'(x)‖ < r'`.

**The overlap over `a = 0` is relatively open** (**`p1nn_zero_slice`**): if `(0, x₁)` lies in the
overlap, there is an open `V ∋ x₁` such that every point `(0, x)` of `N_s(c)` with `x ∈ V` lies in
the overlap, with `τ(0, x) = (0, v'(x))`.

## Main results

* `p1nn_rel_of_til`: `η_{x'} = η̃_x` and the image condition give `u_{x'} = u_x ∘ D`;
* `p1nn_ghost_img`: on the ghost sphere `M_{c'}⁻¹ u_x(inr y)` lies in the image of the local
  addition at `e₂` when `‖η_x(inr y)‖ ≤ 1/2`;
* **`p1nn_sec_zero_Eu_rel`**: `GWMemoir.p1nn_sec_zero_Eu` with `u_{v'(x)} = u_x ∘ D_{Q(x)}` at
  every `x ∈ V`;
* **`p1nn_zero_slice`**: the overlap over `a = 0` near a base point of it, and `τ` there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The maps of the formula section -/

section Rel

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {c c' : p1Conf3}

/-- **The map of a point whose section is the formula section**: if `η_{x'} = η̃_x` and every
`M_{c'}⁻¹ u_x(D y)` lies in the image of `ex_{u₀(y)}`, then `u_{x'} = u_x ∘ D`. -/
theorem p1nn_rel_of_til {Dm : S22 → S22} {x x' : (p1NEuSc hA δ h0 hmono hD) 0}
    (hη : p1NEta hA δ h0 hmono hD x' = p1nnTil c c' Dm x)
    (himg : ∀ y, p1MobInv c' (p1nnU0 c x (Dm y)) ∈ p1NLocImg (p1NFold y)) (y : S22) :
    p1nnU0 c' x' y = p1nnU0 c x (Dm y) := by
  change p1Mob c' (p1NLoc.ex ⟨p1NFold y, p1NEta hA δ h0 hmono hD x' y⟩) = _
  rw [hη]
  change p1Mob c' (p1NLoc.ex ⟨p1NFold y,
    p1NLocInv (p1NFold y) (p1MobInv c' (p1nnU0 c x (Dm y)))⟩) = _
  rw [p1NLoc_ex_inv (himg y), p1Mob_p1MobInv]

/-- **The image condition on the ghost sphere**: if `g = M_{c'}⁻¹ M_c` sends the disc `|φ| < 1`
of the chart at `e₂` into its domain and `‖η_x(inr y)‖ ≤ 1/2`, then `M_{c'}⁻¹ u_x(inr y)` lies in
the image of `ex_{e₂}`. -/
theorem p1nn_ghost_img
    (hg : ∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source)
    {x : (p1NEuSc hA δ h0 hmono hD) 0} {y : S2}
    (hb : ‖p1NEta hA δ h0 hmono hD x (Sum.inr y)‖ ≤ 1 / 2) :
    p1MobInv c' (p1nnU0 c x (Sum.inr y)) ∈ p1NLocImg (pt 2) := by
  have h00 : φ₂ (pt 2 : S2) = 0 := gwIso_extChartAt_self _
  have hGm : p1nnGm (Sum.inr y : S22) (p1NEta hA δ h0 hmono hD x (Sum.inr y)) =
      p1NEta hA δ h0 hmono hD x (Sum.inr y) :=
    tangentCoordChange_self p1nn_pt2_src
  have hF : p1NFold (Sum.inr y : S22) = pt 2 := rfl
  have hR := p1nn_readAt_of (gf := p1MobInv c' ∘ p1Mob c) hg (0 : Fin 0 → ℝ) (Dm := id)
    (η := p1NEta hA δ h0 hmono hD x) (y := Sum.inr y) (by rw [hF]; exact p1nn_pt2_src)
    (by rw [hF, h00, norm_zero]; exact one_pos) (by rw [id, hF]; exact p1nn_pt2_src)
    (by rw [id, hF, h00, norm_zero, zero_add, hGm]; exact hb)
  obtain ⟨-, -, -, -, h5, -⟩ := hR
  have hc : p1lCen (pt 2 : S2) = ((pt 2 : S2) : E3) :=
    p1lCen_of_chart_lt p1nn_pt2_src (by rw [h00, norm_zero]; exact one_pos)
  exact p1nn_mem_img hc h5

end Rel

/-! ## 2. The section part over `a = 0` with the relation of the maps -/

section Pair

variable {c c' : p1Conf3} {r r' : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i)

local notation "Φ₁" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φ₂" => p1nstN s h' hS' h1 hN' (haut := haut)
local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The section part of the transition over `a = 0` with the relation of the maps**:
`GWMemoir.p1nn_sec_zero_Eu`, where in addition at every `x ∈ V` (whether or not `(0, x)` lies in
the overlap) the moved point `Q(x) = ψ_z⁻¹(κ₀ + G x)` is not `e₀`, `e₂` and
`u_{v'(x)} = u_x ∘ D_{Q(x)}`. -/
theorem p1nn_sec_zero_Eu_rel (hδ : ∀ n, δ n < 2 * Real.pi) :
    ∃ rs : ℝ, 0 < rs ∧
      ∀ (_hg : ∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source)
        {r₀ : ℝ} {z : S2} {κ₀ : E2} {G : EU 0 → E2}
        (_hQe : ∀ x : EU 0, ‖x‖ < r₀ →
          p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x))) = p1Pt c' 1)
        (_hQ : ∀ x : EU 0, ‖x‖ < r₀ → ∀ y : S2,
          p1nnU0 c x (Sum.inl y) = p1Pt c' 1 → y = (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x))
        (_hGc : ContinuousOn G {x | ‖x‖ < r₀})
        (_hGs : IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r₀} G)
        {ρF : ℝ} {Λ dd : ℂ × E2 → ℂ} (_hd : ContDiff ℝ ∞ dd) (_hΛ : ContDiff ℝ ∞ Λ)
        (_hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (_hF : P1NNFam1 z κ₀ ρF Λ dd)
        {x₁ : EU 0} (_hx₁ : ‖x₁‖ < rs) (_hx₁' : ‖x₁‖ < r₀) (_hx₁r : ‖x₁‖ < r)
        (_hb₁ : κ₀ + G x₁ ∈ ball κ₀ ρF)
        {m : ℝ} (_hm : 0 < m)
        (_hmar₁ : ∀ y : S2, 4 * m ≤ p1nnIP (p1nnQc z) (p1MobInv c' ∘ p1Mob c)
          (t4zlR.symm (κ₀ + G x₁), y,
            p1nnAq hA δ h0 hmono hD (p1nnQc z) ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁) y,
            p1nnZq hA δ h0 hmono hD (p1nnQc z) p1nnPhiB ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁) y)),
      ∃ (V : Set (EU 0)) (v' : EU 0 → EU 0),
        IsOpen V ∧ x₁ ∈ V ∧ (∀ x ∈ V, ‖x‖ < r) ∧ IsScSmooth V v' ∧
        (∀ x ∈ V, ∃ (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 0)
          (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 2), ∀ y,
            p1nnU0 c' (v' x) y =
              p1nnU0 c x ((p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) hq0 hq2).φ y)) ∧
        ∀ q : (Φ₁).O, q ∈ p1nstV Φ₁ Φ₂ → q.down.1.1 = 0 → q.down.1.2 ∈ V →
          (p1nstTau Φ₁ Φ₂ q).down.1.2 = v' q.down.1.2 := by
  obtain ⟨rs₀, hrs₀, H⟩ := p1nn_sec_zero_rep s h hS h' hS' h1 hN hN' (haut := haut) hδ
  obtain ⟨rm, hrm, hM⟩ := p1nn_til_margin hA δ h0 hmono hD s h1
  obtain ⟨rg, hrg, hRg⟩ := p1nn_ghost_read_small_gen hA δ h0 hmono hD
  refine ⟨min rs₀ (min rm rg), lt_min hrs₀ (lt_min hrm hrg), fun hg r₀ z κ₀ G hQe hQ hGc hGs ρF
    Λ dd hd hΛ hΛb hF x₁ hx₁ hx₁' hx₁r hb₁ m hm hmar₁ => ?_⟩
  obtain ⟨V, v, hVo, hx₁V, hvs, hVp, hrep, hτ⟩ := H hg hQ hGc hGs hd hΛ hΛb hF
    (hx₁.trans_le (min_le_left _ _)) hx₁' hb₁ hm hmar₁
  set V' : Set (EU 0) := V ∩ {x | ‖x‖ < min rm rg ∧ ‖x‖ < r} with hV'
  have hV'o : IsOpen V' :=
    hVo.inter ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_norm continuous_const))
  have hV'V : V' ⊆ V := inter_subset_left
  have hEu := p1n_isScSubspace_Eu hA δ h0 hmono hD
  -- at every point of `V'`: the formula section, its continuity, matching, zero and image
  have key : ∀ x ∈ V', ∃ (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 0)
      (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 2),
      IsContSection p1NFold
        (p1nnTil c c' (p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) hq0 hq2).φ x) ∧
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
        (p1nnTil c c' (p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) hq0 hq2).φ x)
        (v x) ∧
      v x ∈ p1NEu hA δ h0 hmono ∧
      ∀ y, p1MobInv c' (p1nnU0 c x
        ((p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) hq0 hq2).φ y)) ∈
          p1NLocImg (p1NFold y) := by
    intro x hx
    obtain ⟨-, hxr₀, hxb, hxm⟩ := hVp x hx.1
    obtain ⟨hq0, hq2, hr⟩ := hrep x hx.1
    have hxrm : ‖x‖ < rm := lt_of_lt_of_le hx.2.1 (min_le_left _ _)
    have hxrg : ‖x‖ < rg := lt_of_lt_of_le hx.2.1 (min_le_right _ _)
    set q := (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) with hqdef
    set Dm := (p1nnDom s q hq0 hq2).φ with hDm
    have hmar := hM x hxrm hg hΛb hF hxb hm hxm hq0 hq2
    have hU : Continuous (p1nnU0 c x) := (p1NZeroObj s h.zero x hx.2.2).continuous
    have hτ' : ∀ y, p1nnTil c c' Dm x y =
        p1NLocInv (p1NFold y) (p1MobInv c' (p1nnU0 c x (Dm y))) := fun y => rfl
    have hgh : ∀ y, p1nnTil c c' Dm x (Sum.inr y) =
        p1nnGExt (p1MobInv c' ∘ p1Mob c) 0 ((0 : Fin 0 → ℝ),
          p1NEta hA δ h0 hmono hD x (Sum.inr y)) := fun y =>
      (hRg x (p1nnTil c c' Dm x) hxrg hg (fun y => p1nnDom_fix_inr s hq0 hq2 y) hτ' 0 0 y).1
    have hgb : ∀ y, ‖p1NEta hA δ h0 hmono hD x (Sum.inr y)‖ ≤ 1 / 2 := fun y =>
      (hRg x (p1nnTil c c' Dm x) hxrg hg (fun y => p1nnDom_fix_inr s hq0 hq2 y) hτ' 0 0 y).2
    have hGe : Continuous fun v : E2 => p1nnGExt (p1MobInv c' ∘ p1Mob c) 0 ((0 : Fin 0 → ℝ), v) :=
      (contDiff_p1nnGExt (p1nn_contMDiff_mobG c c') hg 0).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hc := p1nn_til_isContSection (μ := p1nnMu q hq0 hq2) (p1nnMuD q hq0 hq2).continuous
      (fun y => p1nnDom_inl y) hU hmar hGe hgh
    have hmt := p1nn_til_matching (c := c) (c' := c') (x := x)
      (Dm := Dm) (by rw [hDm, p1nnDom_inl, p1nnMu_e2]) (p1nnDom_fix_inr s hq0 hq2 (pt 2))
    have hz := p1nn_til_zero (c := c) (c' := c') (x := x) (Dm := Dm) (q := q)
      (by rw [hDm, p1nnDom_inl, p1nnMu_e1]) (hQe x hxr₀)
    refine ⟨hq0, hq2, hc, hr, p1nn_mem_Eu_of_til hc hmt hr hz, fun y => ?_⟩
    rcases y with y | y
    · exact hmar y
    · have e : Dm (Sum.inr y) = Sum.inr y := p1nnDom_fix_inr s hq0 hq2 y
      rw [e]
      exact p1nn_ghost_img hg (hgb y)
  have hmem : ∀ x ∈ V', v x ∈ p1NEu hA δ h0 hmono := fun x hx => by
    obtain ⟨-, -, -, -, hm', -⟩ := key x hx
    exact hm'
  have hvs' : IsScSmooth (E := EU) (F := blocks A δ h0 hmono) V' v :=
    hvs.of_subset (p1nsi_isScDomain hV'o) hV'V
  refine ⟨V', scCod hEu v, hV'o, ⟨hx₁V, ?_, hx₁r⟩, fun x hx => hx.2.2,
    isScSmooth_scCod hEu hV'o hvs' hmem, fun x hx => ?_, fun q hq ha hxV => ?_⟩
  · exact lt_min (hx₁.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (hx₁.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  · obtain ⟨hq0, hq2, hc, hr, hm', himg⟩ := key x hx
    refine ⟨hq0, hq2, p1nn_rel_of_til ?_ himg⟩
    have hr' : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
        (p1nnTil c c' (p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) hq0 hq2).φ x)
        (scCod hEu v x).1 := by
      rw [scCod_val hEu hm']
      exact hr
    exact p1NEta_eq hA δ h0 hmono hD hc hr'
  · apply Subtype.ext
    rw [scCod_val hEu (hmem _ hxV)]
    exact hτ q hq ha (hV'V hxV)

/-! ## 3. The overlap over `a = 0` is relatively open -/

/-- **The overlap over `a = 0` near a base point of it**: under the hypotheses of
`GWMemoir.p1nn_sec_zero_Eu`, if the base point `(0, x₁)` lies in the overlap, there are an open
`V ∋ x₁` and `v' : E_{u₀} → E_{u₀}` sc-smooth on `V` with `‖x‖ < r` and `‖v'(x)‖ < r'` on `V`,
such that every point `(0, x)` of `N_s(c)` with `x ∈ V` lies in the overlap and
`τ(0, x) = (0, v'(x))`. -/
theorem p1nn_zero_slice (hδ : ∀ n, δ n < 2 * Real.pi) :
    ∃ rs : ℝ, 0 < rs ∧
      ∀ (_hg : ∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source)
        {r₀ : ℝ} {z : S2} {κ₀ : E2} {G : EU 0 → E2}
        (_hQe : ∀ x : EU 0, ‖x‖ < r₀ →
          p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x))) = p1Pt c' 1)
        (_hQ : ∀ x : EU 0, ‖x‖ < r₀ → ∀ y : S2,
          p1nnU0 c x (Sum.inl y) = p1Pt c' 1 → y = (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x))
        (_hGc : ContinuousOn G {x | ‖x‖ < r₀})
        (_hGs : IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r₀} G)
        {ρF : ℝ} {Λ dd : ℂ × E2 → ℂ} (_hd : ContDiff ℝ ∞ dd) (_hΛ : ContDiff ℝ ∞ Λ)
        (_hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (_hF : P1NNFam1 z κ₀ ρF Λ dd)
        {q₁ : (Φ₁).O} (_hq₁ : q₁ ∈ p1nstV Φ₁ Φ₂) (_ha₁ : q₁.down.1.1 = 0)
        (_hx₁ : ‖q₁.down.1.2‖ < rs) (_hx₁' : ‖q₁.down.1.2‖ < r₀)
        (_hb₁ : κ₀ + G q₁.down.1.2 ∈ ball κ₀ ρF)
        {m : ℝ} (_hm : 0 < m)
        (_hmar₁ : ∀ y : S2, 4 * m ≤ p1nnIP (p1nnQc z) (p1MobInv c' ∘ p1Mob c)
          (t4zlR.symm (κ₀ + G q₁.down.1.2), y,
            p1nnAq hA δ h0 hmono hD (p1nnQc z)
              ((t4zlR.symm (κ₀ + G q₁.down.1.2) : ℂ), q₁.down.1.2) y,
            p1nnZq hA δ h0 hmono hD (p1nnQc z) p1nnPhiB
              ((t4zlR.symm (κ₀ + G q₁.down.1.2) : ℂ), q₁.down.1.2) y)),
      ∃ (V : Set (EU 0)) (v' : EU 0 → EU 0),
        IsOpen V ∧ q₁.down.1.2 ∈ V ∧ IsScSmooth V v' ∧ (∀ x ∈ V, ‖x‖ < r ∧ ‖v' x‖ < r') ∧
        ∀ q : (Φ₁).O, q.down.1.1 = 0 → q.down.1.2 ∈ V →
          q ∈ p1nstV Φ₁ Φ₂ ∧ (p1nstTau Φ₁ Φ₂ q).down.1.1 = 0 ∧
            (p1nstTau Φ₁ Φ₂ q).down.1.2 = v' q.down.1.2 := by
  obtain ⟨rs, hrs, H⟩ := p1nn_sec_zero_Eu_rel s h hS h' hS' h1 hN hN' (haut := haut) hδ
  refine ⟨rs, hrs, fun hg r₀ z κ₀ G hQe hQ hGc hGs ρF Λ dd hd hΛ hΛb hF q₁ hq₁ ha₁ hx₁ hx₁'
    hb₁ m hm hmar₁ => ?_⟩
  have hx₁r : ‖q₁.down.1.2‖ < r := ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 q₁.down.2).2.2
  obtain ⟨V, v', hVo, hx₁V, hVr, hvs, hrel, hτ⟩ := H hg hQe hQ hGc hGs hd hΛ hΛb hF hx₁ hx₁'
    hx₁r hb₁ hm hmar₁
  -- `‖v'(x₁)‖ < r'`
  have hv₁ : ‖v' q₁.down.1.2‖ < r' := by
    rw [← hτ q₁ hq₁ ha₁ hx₁V]
    exact ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 (p1nstTau Φ₁ Φ₂ q₁).down.2).2.2
  have hvc : ContinuousOn v' V := (isSck_zero_iff.1 (hvs.isSck 0)).continuousOn_base
  set W : Set (EU 0) := V ∩ v' ⁻¹' {w | ‖w‖ < r'} with hW
  have hWo : IsOpen W :=
    hvc.isOpen_inter_preimage hVo (isOpen_lt continuous_norm continuous_const)
  have hWV : W ⊆ V := inter_subset_left
  refine ⟨W, v', hWo, ⟨hx₁V, hv₁⟩, hvs.of_subset (p1nsi_isScDomain hWo) hWV,
    fun x hx => ⟨hVr x hx.1, hx.2⟩, fun q ha hxW => ?_⟩
  -- the point `(0, v'(x))` of `N_s(c')`
  have hz : (((0 : ℂ), v' q.down.1.2) : ((ScBanach.const ℂ).prod EU) 0) ∈
      p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r' :=
    (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2
      ⟨by simpa using saA1_pos hG, p1NProj_zero hA δ h0 hmono hD hG hσ hβ _, hxW.2⟩
  let w : (Φ₂).O := ULift.up ⟨((0 : ℂ), v' q.down.1.2), hz⟩
  obtain ⟨hq0, hq2, hr⟩ := hrel _ hxW.1
  have hiso : Nonempty ((p1nfObj s h q.down).Iso (p1nfObj s h' w.down)) :=
    (p1nn_iso_zero_iff s h h' q.down w.down ha rfl).2 ⟨_, hq0, hq2, hr⟩
  obtain ⟨f⟩ := hiso
  have hqV : q ∈ p1nstV Φ₁ Φ₂ := ⟨w, ⟨f⟩⟩
  have hw : w = p1nstTau Φ₁ Φ₂ q := p1nstTau_eq_of_iso (Φ := Φ₁) (Φ₀ := Φ₂) (q := q) (z := w) f
  refine ⟨hqV, ?_, ?_⟩
  · rw [← hw]
  · rw [← hw]

/-- **Witness for the base point of `p1nn_zero_slice`**: for the chart with itself the centre
`(0, 0)` lies in the overlap, over `a = 0`, with `‖0‖ = 0`. -/
theorem p1nn_zero_slice_witness :
    (ULift.up (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos) : (Φ₁).O) ∈ p1nstV Φ₁ Φ₁ ∧
      (ULift.up (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos) : (Φ₁).O).down.1.1 = 0 ∧
      ‖(ULift.up (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos) : (Φ₁).O).down.1.2‖ = 0 :=
  ⟨⟨_, ⟨StableMap.Iso.refl _⟩⟩, rfl, norm_zero⟩

end Pair

/-! ## 4. Witness -/

section Witness

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

/-- **Witness for `p1nn_rel_of_til`**: at `x = 0`, `c' = c`, `D = id`, the section `η_0 = 0` is
the formula section and the image condition holds (`ex_y⁻¹(y) = 0`). -/
theorem p1nn_rel_of_til_witness :
    p1NEta hA δ h0 hmono hD 0 = p1nnTil c c id (0 : (p1NEuSc hA δ h0 hmono hD) 0) ∧
      ∀ y, p1MobInv c (p1nnU0 c (0 : (p1NEuSc hA δ h0 hmono hD) 0) (id y)) ∈
        p1NLocImg (p1NFold y) := by
  have hU : ∀ y, p1MobInv c (p1nnU0 c (0 : (p1NEuSc hA δ h0 hmono hD) 0) y) = p1NFold y := by
    intro y
    change p1MobInv c (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD 0) y) = _
    rw [(p1NMap0_eta p1NLoc hA δ h0 hmono hD c 0).2.2]
    exact p1MobInv_p1Mob c _
  refine ⟨?_, fun y => ?_⟩
  · funext y
    rw [p1NEta_zero]
    change (0 : E2) = p1NLocInv (p1NFold y) (p1MobInv c (p1nnU0 c 0 y))
    rw [hU y, p1NLocInv_self]
  · change p1MobInv c (p1nnU0 c 0 y) ∈ _
    rw [hU y]
    exact p1lCen_ne (p1NFold y)

end Witness

end GWMemoir
