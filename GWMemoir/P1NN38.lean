import GWMemoir.P1NN37
import GWMemoir.P1NN34

/-!
# Two ghost-bubble charts of one stratum: the section part over `a = 0` as a map into `E_{u₀}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 and
Theorem 3.13 (the transitions between charts of the same type), for the ghost-bubble charts
`N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The formula section `η̃_x = p1nnTil c c' D_q x` is continuous along `u₀`
(`p1nn_til_isContSection`), has matching values at the node (`p1nn_til_matching`) and vanishes at
`e₁` when `u_x(q) = c'₁` (`p1nn_til_zero`).  With `GWMemoir.p1nn_sec_zero_rep` the map `v` of the
transition over `a = 0` takes values in `E_{u₀}` near the base point, and read in `E_{u₀}`
(`GWMemoir.isScSmooth_scCod`) it is an sc-smooth map `v'` into `E_{u₀}` with `τ(0, x) = (0, v' x)`
on the overlap (**`p1nn_sec_zero_Eu`**).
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

/-! ## 1. The formula section is a section of `E_{u₀}` -/

section Til

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {c c' : p1Conf3} {Dm : S22 → S22} {x : (p1NEuSc hA δ h0 hmono hD) 0}

/-- **The formula section is continuous along `u₀`**, for a domain map `μ ⊔ id` with `μ`
continuous, `u_x` continuous, `T(y) = M_{c'}⁻¹ u_x(D(inl y))` never opposite to `c(y)`, and the
ghost sphere given by a continuous function of `η_x`. -/
theorem p1nn_til_isContSection {μ : S2 → S2} (hμ : Continuous μ)
    (hDl : ∀ y, Dm (Sum.inl y) = Sum.inl (μ y)) (hU : Continuous (p1nnU0 c x))
    (hmar : ∀ y, p1MobInv c' (p1nnU0 c x (Dm (Sum.inl y))) ∈ p1NLocImg y)
    {Gf : E2 → E2} (hGf : Continuous Gf)
    (hgh : ∀ y, p1nnTil c c' Dm x (Sum.inr y) = Gf (p1NEta hA δ h0 hmono hD x (Sum.inr y))) :
    IsContSection p1NFold (p1nnTil c c' Dm x) := by
  intro p
  rcases p with y₀ | y₀
  · refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
    have hT : Continuous (fun y => p1MobInv c' (p1nnU0 c x (Dm (Sum.inl y)))) := by
      have e : (fun y => p1MobInv c' (p1nnU0 c x (Dm (Sum.inl y)))) =
          fun y => p1MobInv c' (p1nnU0 c x (Sum.inl (μ y))) := funext fun y => by rw [hDl]
      rw [e]
      exact (contMDiff_p1MobInv_left c').continuous.comp (hU.comp (continuous_inl.comp hμ))
    exact p1nn_contAt_locInv (T := fun y => p1MobInv c' (p1nnU0 c x (Dm (Sum.inl y))))
      hT.continuousAt (hmar y₀)
  · refine (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 ?_
    have hs2 : (pt 2 : S2) ∈ (φ₂).source := mem_extChartAt_source _
    have e : (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) (p1NFold (Sum.inr y))
        (p1NFold (Sum.inr y₀)) (p1NFold (Sum.inr y)) (p1nnTil c c' Dm x (Sum.inr y))) =
        fun y => Gf (p1NEta hA δ h0 hmono hD x (Sum.inr y)) := funext fun y => by
      rw [hgh]
      exact tangentCoordChange_self hs2
    change ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) (p1NFold (Sum.inr y))
        (p1NFold (Sum.inr y₀)) (p1NFold (Sum.inr y)) (p1nnTil c c' Dm x (Sum.inr y))) y₀
    rw [e]
    have hc := ((p1NEta_spec hA δ h0 hmono hD x).1 (Sum.inr y₀)).comp
      (continuous_inr : Continuous (Sum.inr : S2 → S22)).continuousAt
    have hc' : ContinuousAt (fun y => p1NEta hA δ h0 hmono hD x (Sum.inr y)) y₀ :=
      hc.congr (Filter.Eventually.of_forall fun y => tangentCoordChange_self hs2)
    exact hGf.continuousAt.comp hc'

/-- **The formula section has matching values at the node**, for a domain map fixing both
nodes. -/
theorem p1nn_til_matching (hDl : Dm (Sum.inl (pt 2)) = Sum.inl (pt 2))
    (hDr : Dm (Sum.inr (pt 2)) = Sum.inr (pt 2)) :
    IsMatchingSection twoSpheres (p1nnTil c c' Dm x) := by
  have hm := (p1NEta_spec hA δ h0 hmono hD x).2.1
  have e : p1nnTil c c' Dm x (Sum.inl (pt 2)) = p1nnTil c c' Dm x (Sum.inr (pt 2)) := by
    change p1NLocInv (p1NFold (Sum.inl (pt 2))) (p1MobInv c' (p1nnU0 c x (Dm (Sum.inl (pt 2))))) =
      p1NLocInv (p1NFold (Sum.inr (pt 2))) (p1MobInv c' (p1nnU0 c x (Dm (Sum.inr (pt 2)))))
    rw [hDl, hDr, p1NFold_inl, p1NFold_inr]
    exact congrArg (fun v => p1NLocInv (pt 2) (p1MobInv c' v)) (p1NMap0_matching p1NLoc c hm)
  intro a b hab
  have hab' : s(a, b) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hab
  rcases Sym2.eq_iff.1 hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact e
  · exact e.symm

/-- **The formula section vanishes at `e₁`** when `D(inl e₁) = inl q` and `u_x(inl q) = c'₁`. -/
theorem p1nn_til_zero {q : S2} (hD1 : Dm (Sum.inl (pt 1)) = Sum.inl q)
    (hu : p1nnU0 c x (Sum.inl q) = p1Pt c' 1) :
    p1nnTil c c' Dm x (Sum.inl (pt 1)) = 0 := by
  change p1NLocInv (p1NFold (Sum.inl (pt 1))) (p1MobInv c' (p1nnU0 c x (Dm (Sum.inl (pt 1))))) = 0
  rw [hD1, hu, ← p1Mob_eval c' 1, p1MobInv_p1Mob, p1NFold_inl, p1NLocInv_self]

/-- **The representative of the formula section lies in `E_{u₀}`.** -/
theorem p1nn_mem_Eu_of_til {v : (blocks (p1NAtlas A hA) δ h0 hmono) 0}
    (hc : IsContSection p1NFold (p1nnTil c c' Dm x))
    (hm : IsMatchingSection twoSpheres (p1nnTil c c' Dm x))
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1nnTil c c' Dm x) v)
    (hz : p1nnTil c c' Dm x (Sum.inl (pt 1)) = 0) :
    v ∈ p1NEu hA δ h0 hmono :=
  (mem_p1NEu_iff hA δ h0 hmono).2 ⟨_, hc, hm, hr, hz⟩

end Til

/-! ## 2. The section part over `a = 0` as a map into `E_{u₀}` -/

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

/-- **The section part of the transition over `a = 0` as an sc-smooth map into `E_{u₀}`**: under
the hypotheses of `GWMemoir.p1nn_sec_zero` (`r_s` smaller), with in addition `u_x(Q(x)) = c'₁` for
`‖x‖ < r₀` (`GWMemoir.p1nn_q0_fun`) and `‖x₁‖ < r` (the radius of `N_s(c)`), there are an open
`V ∋ x₁` of points with `‖x‖ < r` and `v' : E_{u₀} → E_{u₀}` sc-smooth on `V` with
`τ(0, x) = (0, v'(x))` for every point `(0, x)` of the overlap with `x ∈ V`. -/
theorem p1nn_sec_zero_Eu (hδ : ∀ n, δ n < 2 * Real.pi) :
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
  -- the values lie in `E_{u₀}`
  have hmem : ∀ x ∈ V', v x ∈ p1NEu hA δ h0 hmono := by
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
    have hGe : Continuous fun v : E2 => p1nnGExt (p1MobInv c' ∘ p1Mob c) 0 ((0 : Fin 0 → ℝ), v) :=
      (contDiff_p1nnGExt (p1nn_contMDiff_mobG c c') hg 0).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hc := p1nn_til_isContSection (μ := p1nnMu q hq0 hq2) (p1nnMuD q hq0 hq2).continuous
      (fun y => p1nnDom_inl y) hU hmar hGe hgh
    have hmt := p1nn_til_matching (c := c) (c' := c') (x := x)
      (Dm := Dm) (by rw [hDm, p1nnDom_inl, p1nnMu_e2]) (p1nnDom_fix_inr s hq0 hq2 (pt 2))
    have hz := p1nn_til_zero (c := c) (c' := c') (x := x) (Dm := Dm) (q := q)
      (by rw [hDm, p1nnDom_inl, p1nnMu_e1]) (hQe x hxr₀)
    exact p1nn_mem_Eu_of_til hc hmt hr hz
  have hvs' : IsScSmooth (E := EU) (F := blocks A δ h0 hmono) V' v :=
    hvs.of_subset (p1nsi_isScDomain hV'o) hV'V
  refine ⟨V', scCod hEu v, hV'o, ⟨hx₁V, ?_, hx₁r⟩, fun x hx => hx.2.2,
    isScSmooth_scCod hEu hV'o hvs' hmem, fun q hq ha hxV => ?_⟩
  · exact lt_min (hx₁.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (hx₁.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  · apply Subtype.ext
    rw [scCod_val hEu (hmem _ hxV)]
    exact hτ q hq ha (hV'V hxV)

end Pair

/-! ## 3. Witness -/

section Witness

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

local notation "κ₁" => extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1)

/-- **Witness for the hypotheses of `p1nn_sec_zero_Eu`**: for `c' = c` and the data of
`GWMemoir.p1nn_sec_zero_witness` (`Q(x) = e₁`, `G = 0`, `x₁ = 0`, `m = 1/4`), `u_x(e₁) = c₁` for
every `x` (`η_x(e₁) = 0`), `‖0‖ < r`, and the remaining hypotheses hold. -/
theorem p1nn_sec_zero_Eu_witness (h : P1NFRad hA δ h0 hmono hD c r)
    (hS : P1NPSig hA δ h0 hmono hD r) :
    (∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) (pt 1 : S2)).symm (κ₁ + (0 : E2)))) =
        p1Pt c 1) ∧
    ‖(0 : (p1NEuSc hA δ h0 hmono hD) 0)‖ < r ∧
    (∀ v : E2, ‖v‖ < 1 → (p1MobInv c ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source) ∧
    (∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ y : S2,
      p1nnU0 c x (Sum.inl y) = p1Pt c 1 →
        y = (extChartAt 𝓘(ℝ, E2) (pt 1 : S2)).symm (κ₁ + (0 : E2))) := by
  have hpt : (extChartAt 𝓘(ℝ, E2) (pt 1 : S2)).symm (κ₁ + (0 : E2)) = pt 1 := by
    rw [add_zero, (extChartAt 𝓘(ℝ, E2) (pt 1 : S2)).left_inv (mem_extChartAt_source _)]
  obtain ⟨hg, hQ, -⟩ := p1nn_sec_zero_witness (c := c) hS
  refine ⟨fun x _ => ?_, by rw [norm_zero]; exact h.pos, hg, hQ⟩
  rw [hpt]
  change p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x) (Sum.inl (pt 1)) = _
  rw [p1NMap0_of_zero p1NLoc c (p1NEta_spec hA δ h0 hmono hD x).2.2.2, p1Mob_eval]

end Witness

end GWMemoir
