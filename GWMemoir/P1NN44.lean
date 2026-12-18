import GWMemoir.P1NN43

/-!
# Two ghost-bubble charts of one stratum: the overlap over `a = 0`, radius free of the centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (the transitions between charts of the same type), for the
ghost-bubble charts `N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.p1nn_zero_slice` holds for base points `(0, x₁)` with `‖x₁‖ < r_s`, where `r_s > 0`
comes from an existential depending on the pair.  Its proof takes `r_s` from three smallness
statements (`GWMemoir.p1nn_ghost_read_small_gen`, `GWMemoir.p1nn_restNeck_tau_small_gen`,
`GWMemoir.p1nn_til_margin`) which do not involve the centres `c`, `c'` or the radii `r`, `r'`.
Here the radius is made explicit (`p1nlRs0`, `p1nlRsU`: they depend only on the atlas, the
weights and the stratum `s`), and the three statements are restated with it.  This is what a
chain of charts needs: one radius for all the pairs of the chain.

## Main results

* `p1nlRs0`, `p1nlRsU`, `p1nlRsU_pos`: the radius;
* `p1nl_sec_zero_rep_u`, `p1nl_sec_zero_Eu_rel_u`: `GWMemoir.p1nn_sec_zero_rep`,
  `GWMemoir.p1nn_sec_zero_Eu_rel` with this radius;
* **`p1nl_zero_slice_u`**: `GWMemoir.p1nn_zero_slice` with this radius;
* **`p1nl_zero_slice_unif`**: there is `r_s > 0` such that for all centres `c, c'`, all radii,
  all families, and all base points with `‖x₁‖ < r_s`, the conclusion of
  `GWMemoir.p1nn_zero_slice` holds under its remaining hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The radius -/

section Rad

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The radius of the representative over `a = 0`**: the minimum of the radii of
`GWMemoir.p1nn_ghost_read_small_gen` and `GWMemoir.p1nn_restNeck_tau_small_gen` (at the node
on the main sphere). -/
def p1nlRs0 (s : Fin 3) (h1 : ∀ j, A.s0 j = 1) : ℝ :=
  min (p1nn_ghost_read_small_gen hA δ h0 hmono hD).choose
    (p1nn_restNeck_tau_small_gen hA δ h0 hmono hD s h1 A.exists_node_inl.choose_spec).choose

/-- **The radius of the overlap over `a = 0`**: `p1nlRs0` and the radius of
`GWMemoir.p1nn_til_margin`. -/
def p1nlRsU (s : Fin 3) (h1 : ∀ j, A.s0 j = 1) : ℝ :=
  min (p1nlRs0 hA δ h0 hmono hD s h1)
    (min (p1nn_til_margin hA δ h0 hmono hD s h1).choose
      (p1nn_ghost_read_small_gen hA δ h0 hmono hD).choose)

theorem p1nlRs0_pos (s : Fin 3) (h1 : ∀ j, A.s0 j = 1) : 0 < p1nlRs0 hA δ h0 hmono hD s h1 :=
  lt_min (p1nn_ghost_read_small_gen hA δ h0 hmono hD).choose_spec.1
    (p1nn_restNeck_tau_small_gen hA δ h0 hmono hD s h1 A.exists_node_inl.choose_spec).choose_spec.1

/-- **The radius is positive.** -/
theorem p1nlRsU_pos (s : Fin 3) (h1 : ∀ j, A.s0 j = 1) : 0 < p1nlRsU hA δ h0 hmono hD s h1 :=
  lt_min (p1nlRs0_pos hA δ h0 hmono hD s h1)
    (lt_min (p1nn_til_margin hA δ h0 hmono hD s h1).choose_spec.1
      (p1nn_ghost_read_small_gen hA δ h0 hmono hD).choose_spec.1)

end Rad

/-! ## 2. The overlap over `a = 0` with the radius `p1nlRsU` -/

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

/-- **`GWMemoir.p1nn_sec_zero_rep` with the radius `p1nlRs0`**, which depends only on the atlas,
the weights and the stratum, not on the centres `c`, `c'` or the radii of the charts. -/
theorem p1nl_sec_zero_rep_u (hδ : ∀ n, δ n < 2 * Real.pi) :
    ∀ (_hg : ∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source)
      {r₀ : ℝ} {z : S2} {κ₀ : E2} {G : EU 0 → E2}
      (_hQ : ∀ x : EU 0, ‖x‖ < r₀ → ∀ y : S2,
        p1nnU0 c x (Sum.inl y) = p1Pt c' 1 → y = (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x))
      (_hGc : ContinuousOn G {x | ‖x‖ < r₀})
      (_hGs : IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r₀} G)
      {ρF : ℝ} {Λ dd : ℂ × E2 → ℂ} (_hd : ContDiff ℝ ∞ dd) (_hΛ : ContDiff ℝ ∞ Λ)
      (_hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (_hF : P1NNFam1 z κ₀ ρF Λ dd)
      {x₁ : EU 0} (_hx₁ : ‖x₁‖ < p1nlRs0 hA δ h0 hmono hD s h1) (_hx₁' : ‖x₁‖ < r₀)
      (_hb₁ : κ₀ + G x₁ ∈ ball κ₀ ρF)
      {m : ℝ} (_hm : 0 < m)
      (_hmar₁ : ∀ y : S2, 4 * m ≤ p1nnIP (p1nnQc z) (p1MobInv c' ∘ p1Mob c)
        (t4zlR.symm (κ₀ + G x₁), y,
          p1nnAq hA δ h0 hmono hD (p1nnQc z) ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁) y,
          p1nnZq hA δ h0 hmono hD (p1nnQc z) p1nnPhiB ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁) y)),
    ∃ (V : Set (EU 0)) (v : EU 0 → (blocks (p1NAtlas A hA) δ h0 hmono) 0),
      IsOpen V ∧ x₁ ∈ V ∧ IsScSmooth V v ∧
      (∀ x ∈ V, ‖x‖ < p1nlRs0 hA δ h0 hmono hD s h1 ∧ ‖x‖ < r₀ ∧ κ₀ + G x ∈ ball κ₀ ρF ∧
        ∀ y : S2, 2 * m ≤ p1nnIP (p1nnQc z) (p1MobInv c' ∘ p1Mob c)
          (t4zlR.symm (κ₀ + G x), y,
            p1nnAq hA δ h0 hmono hD (p1nnQc z) ((t4zlR.symm (κ₀ + G x) : ℂ), x) y,
            p1nnZq hA δ h0 hmono hD (p1nnQc z) p1nnPhiB ((t4zlR.symm (κ₀ + G x) : ℂ), x) y)) ∧
      (∀ x ∈ V, ∃ (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 0)
        (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 2),
        IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
          (p1nnTil c c' (p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) hq0 hq2).φ x)
          (v x)) ∧
      ∀ q : (Φ₁).O, q ∈ p1nstV Φ₁ Φ₂ → q.down.1.1 = 0 → q.down.1.2 ∈ V →
        (p1nstTau Φ₁ Φ₂ q).down.1.2.1 = v q.down.1.2 := by
  intro hg r₀ z κ₀ G hQ hGc hGs ρF Λ dd hd hΛ hΛb hF x₁ hx₁ hx₁' hb₁ m hm hmar₁
  set jl := A.exists_node_inl.choose with hjldef
  have hjl : A.node jl = Sum.inl (pt 2) := A.exists_node_inl.choose_spec
  obtain ⟨jr, hjr⟩ := A.exists_node_inr
  set rg := (p1nn_ghost_read_small_gen hA δ h0 hmono hD).choose with hrgdef
  have hRg := (p1nn_ghost_read_small_gen hA δ h0 hmono hD).choose_spec.2
  set rn := (p1nn_restNeck_tau_small_gen hA δ h0 hmono hD s h1 hjl).choose with hrndef
  have hRn := (p1nn_restNeck_tau_small_gen hA δ h0 hmono hD s h1 hjl).choose_spec.2
  replace hx₁ : ‖x₁‖ < min rg rn := hx₁
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- the smooth maps `g` and `G`
  have hgm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1MobInv c' ∘ p1Mob c) := p1nn_contMDiff_mobG c c'
  have hGe : ContDiff ℝ ∞ (p1nnGExt (p1MobInv c' ∘ p1Mob c) 0) := contDiff_p1nnGExt hgm hg 0
  set w0 : Fin 0 → ℝ := 0 with hw0
  have hGf : ContDiff ℝ ∞ (fun v : E2 => p1nnGExt (p1MobInv c' ∘ p1Mob c) 0 (w0, v)) :=
    hGe.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨F, hFs, hFr⟩ := p1nn_ghostFar hA hG δ h0 hmono As h1 hGf
  obtain ⟨T, hT⟩ := p1nn_asm_rep δ h0 hmono hA hG h1
  -- the parameter
  set U : Set (EU 0) := {x | ‖x‖ < r₀} with hUdef
  have hUo : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hUd : IsScDomain EU U := p1nsi_isScDomain hUo
  have hGx₁ : ContinuousAt G x₁ := hGc.continuousAt (hUo.mem_nhds hx₁')
  have hκc : ContinuousAt (fun x : EU 0 => t4zlR.symm (κ₀ + G x)) x₁ :=
    (t4zlR.symm : E2 →L[ℝ] ℂ).continuous.continuousAt.comp (continuousAt_const.add hGx₁)
  have hne₁ := p1nn_chU_ne (hF ((0 : ℂ), κ₀ + G x₁) hb₁).1
  have hx₀ : t4zlR.symm (κ₀ + G x₁) ∈ p1nnLamQ (p1nnQc z) := by
    rw [p1nnLamQ, mem_ofPred_eq, p1nnQc_symm]
    exact ⟨hne₁.2.1, hne₁.2.2⟩
  -- the bump `ρ`
  obtain ⟨ρ, hρ, hρs, hρ1⟩ := p1nn_exists_bump
    (isOpen_p1nnLamU (p1nnQc z) (contMDiff_p1nnQc z).continuous)
    (p := p1nnEnc (t4zlR.symm (κ₀ + G x₁))) (by
      change p1nnEnc.symm (p1nnEnc (t4zlR.symm (κ₀ + G x₁))) ∈ p1nnLamQ (p1nnQc z)
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hx₀)
  -- the main-sphere part `W`
  obtain ⟨BW, hBWo, hBW₁, W, -, hWs, hWr⟩ := p1nn_main_rep_new hA δ h0 hmono hD hG h1 δ h0 hmono
    GB z hgm hρ hρs hm κ₀ hGc hGs hx₀ p1nnChiN (p1nn_chiN_spec hA h1).1 (p1nn_chiN_spec hA h1).2.1
  -- the margin near `x₁`
  obtain ⟨BX, hBXo, hBX₁, hBXΛ, X, hXs, hXr⟩ := p1nn_exists_inputs hA δ h0 hmono hD hG h1 As δ h0
    hmono (contMDiff_p1nnQc z) hx₀
  have hmar := p1nn_moved_near hA δ h0 hmono hD (contMDiff_p1nnQc z) hgm.continuous hBXo hBXΛ
    ((hXs 0).continuousOn_base) (fun q hq => ⟨(hXr q hq).2.1, (hXr q hq).2.2.1⟩) κ₀ hGc hx₁'
    hBX₁ hm hmar₁ one_pos
  -- the open set `V`
  set S : Set (EU 0) := {x | ‖x‖ < min rg rn ∧ ‖x‖ < r₀ ∧ t4zlR.symm (κ₀ + G x) ∈ BW ∧
    κ₀ + G x ∈ ball κ₀ ρF ∧ ρ (p1nnEnc (t4zlR.symm (κ₀ + G x))) = 1 ∧
    ∀ y : S2, 2 * m ≤ p1nnIP (p1nnQc z) (p1MobInv c' ∘ p1Mob c)
      (t4zlR.symm (κ₀ + G x), y,
        p1nnAq hA δ h0 hmono hD (p1nnQc z) ((t4zlR.symm (κ₀ + G x) : ℂ), x) y,
        p1nnZq hA δ h0 hmono hD (p1nnQc z) p1nnPhiB ((t4zlR.symm (κ₀ + G x) : ℂ), x) y)}
    with hSdef
  have hS₁ : S ∈ 𝓝 x₁ := by
    have e1 : ∀ᶠ x in 𝓝 x₁, ‖x‖ < min rg rn :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hx₁
    have e2 : ∀ᶠ x in 𝓝 x₁, ‖x‖ < r₀ := hUo.mem_nhds hx₁'
    have e3 : ∀ᶠ x in 𝓝 x₁, t4zlR.symm (κ₀ + G x) ∈ BW := hκc.eventually_mem (hBWo.mem_nhds hBW₁)
    have e4 : ∀ᶠ x in 𝓝 x₁, κ₀ + G x ∈ ball κ₀ ρF :=
      (continuousAt_const.add hGx₁).eventually_mem (isOpen_ball.mem_nhds hb₁)
    have e5 : ∀ᶠ x in 𝓝 x₁, ρ (p1nnEnc (t4zlR.symm (κ₀ + G x))) = 1 :=
      (p1nnEnc.continuous.continuousAt.comp hκc).eventually hρ1
    filter_upwards [e1, e2, e3, e4, e5, hmar] with x a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6.2.2.1⟩
  set V := interior S with hVdef
  have hVo : IsOpen V := isOpen_interior
  have hVS : V ⊆ S := interior_subset
  have hVd : IsScDomain EU V := p1nsi_isScDomain hVo
  -- the pieces
  set g : EU 0 → (ScBanach.const E2) 0 := fun x => κ₀ + G x with hgdef
  set wf : EU 0 → (ScBanach.const (Fin 0 → ℝ)) 0 := fun _ => w0 with hwfdef
  set Ψ := Neck.Trans257.lift257_Ψ dd (p1nnRc Λ) with hΨ
  set Ub := p1nnBg hA δ h0 hmono hδ jl with hUb
  set yb : EU 0 → ((p1NEuSc hA δ h0 hmono hD).prod (p1mcNB δ h0 hmono)) 0 := fun x =>
    (x, p1nnOldB δ h0 hmono jl x.1) with hybdef
  set bl : EU 0 → (p1mcNB δ h0 hmono) 0 := fun x =>
    p1nnNPi δ h0 hmono 0 (p1nnFar δ h0 hmono hGe Ψ wf g Ub (yb x)) with hbldef
  set br : EU 0 → (p1mcNB δ h0 hmono) 0 := fun x =>
    p1nnNPi δ h0 hmono 0 (p1mcNeck hGe δ h0 hmono (w0, (p1nnOldB δ h0 hmono jr x.1, 0)))
    with hbrdef
  set Mt := p1nseMt hA δ h0 hmono contMDiff_p1nnTh p1nnTh_zero with hMt
  -- the representative at every point of `V`
  have hrepAll : ∀ x ∈ V, ∃ (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 0)
      (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 2),
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
        (p1nnTil c c' (p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) hq0 hq2).φ x)
        (W x + Mt 0 (p1nnAsm A δ h0 hmono T (bl x) (br x) + F x.1)) := by
    intro x hxV
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hVS hxV
    obtain ⟨hU', -, hΛ1, -⟩ := hF ((0 : ℂ), κ₀ + G x) a4
    have hne := p1nn_chU_ne hU'
    have hq0 : (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 0 := hne.2.1
    have hq2 : (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 2 := hne.2.2
    refine ⟨hq0, hq2, ?_⟩
    set Dm := (p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) hq0 hq2).φ with hDm
    set η' := p1nnTil c c' Dm x with hη'
    have hτ : ∀ y, η' y = p1NLocInv (p1NFold y) (p1MobInv c' (p1nnU0 c x (Dm y))) :=
      fun y => rfl
    have hT' : ∀ y, η' y = p1NLocInv (p1NFold y) ((p1MobInv c' ∘ p1Mob c)
        (p1NLoc.ex ⟨p1NFold (Dm y), p1NEta hA δ h0 hmono hD x (Dm y)⟩)) := fun y => rfl
    -- the ghost sphere
    have hgh : ∀ y, η' (Sum.inr y) = p1nnGExt (p1MobInv c' ∘ p1Mob c) 0
        (w0, p1NEta hA δ h0 hmono hD x (Sum.inr y)) := fun y =>
      (hRg x η' (lt_of_lt_of_le a1 (min_le_left _ _)) hg
        (fun y => p1nnDom_fix_inr s hq0 hq2 y) hτ 0 w0 y).1
    -- the height of the moved points
    have hlam : ‖p1nnLam (nodeU_chart ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x))) - 1‖ ≤
        1 / 8 := by
      have hb := hΛb ((0 : ℂ), κ₀ + G x)
      have hE : p1nnE ((1 : ℂ) - 1) = 1 := by simp [p1nnE]
      rw [hΛ1, hE, mul_one, add_sub_cancel_left] at hb
      exact hb
    have hχμ : ∀ y, p1nnChiN y ≠ 0 →
        Dm (Sum.inl y) = Sum.inl (p1nnMuQ (p1nnQc z) (t4zlR.symm (κ₀ + G x)) y) ∧
        p1nsHt (p1nnMuQ (p1nnQc z) (t4zlR.symm (κ₀ + G x)) y) ≤ p1nnH1 := by
      intro y hy
      have h0' : p1nnQc z (t4zlR.symm (κ₀ + G x)) ≠ pt 0 := by
        rw [p1nnQc_symm]; exact hq0
      have h2' : p1nnQc z (t4zlR.symm (κ₀ + G x)) ≠ pt 2 := by
        rw [p1nnQc_symm]; exact hq2
      have e : p1nnMuQ (p1nnQc z) (t4zlR.symm (κ₀ + G x)) y =
          p1nnMu ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) hq0 hq2 y := by
        rw [p1nnMuQ_eq h0' h2', p1nnMu_congr (p1nnQc_symm z _) h0' h2' hq0 hq2]
      rw [e, hDm, p1nnDom_inl]
      exact ⟨rfl, p1nn_mu_ht hq0 hq2 hne.1 hlam hy⟩
    have hW := hWr x a2 a3 a5 a6 η' Dm hT' hχμ
    -- the rest
    have hv := (p1NEta_spec hA δ h0 hmono hD x).2.2.1
    have hl : ∀ j, A.node j = Sum.inl (pt 2) → ∀ k : Fin p1mcN,
        (bl x k).1 = neckConst (p1nsCst E2 A) j k (p1nnRest p1nnChiN η') ∧
        (H.val (bl x k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep (p1nsCst E2 A) j k
          (p1nnRest p1nnChiN η') := by
      intro j hj k
      obtain ⟨e1, e2⟩ := hRn x η' (lt_of_lt_of_le a1 (min_le_right _ _)) hg (Y := EU) (g := g)
        (wf := wf) hd hΛ hΛb hF hδ (yb x) a4 hq0 hq2 hτ rfl k
      obtain ⟨n1, n2⟩ := p1nn_neck_eq_of_node hA h1 (hj.trans hjl.symm) k
        (p1nnRest p1nnChiN η')
      exact ⟨e1.trans n1.symm, by rw [n2]; exact e2⟩
    have hf := hFr (p1NEta hA δ h0 hmono hD x) η' x.1 hv hgh
    have hw := p1nn_rest_rep hA hG δ h0 hmono h1 T hT hGe w0 hgh hv hjr hl hf
    exact p1nn_new_rep hA δ h0 hmono h1 hW hw
  refine ⟨V, fun x => W x + Mt 0 (p1nnAsm A δ h0 hmono T (bl x) (br x) + F x.1), hVo,
    mem_interior_iff_mem_nhds.2 hS₁, ?_, fun x hx => ?_, hrepAll, fun q hq ha hxV => ?_⟩
  · -- sc-smoothness
    set iE := (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp with hiE
    have hi : IsScSmooth V (iE 0) := iE.isScSmooth hVd
    have hold : IsScSmooth V fun x : EU 0 => p1nnOldB δ h0 hmono jl x.1 :=
      IsScSmooth.comp hVd (isScDomain_univ _)
        (p1nn_oldB_isScSmooth (A := A) δ h0 hmono jl) hi (mapsTo_univ _ _)
    have hyb : IsScSmooth V yb :=
      ((isScSmooth_id hVd).scPair hVd hold).congr hVd fun _ _ => rfl
    have hgc : ContinuousOn g U := continuousOn_const.add hGc
    have hgs : IsScSmooth U g := by
      have hc : IsScSmooth (E := EU) (F := ScBanach.const E2) U fun _ => κ₀ :=
        isScSmooth_const_of_mem_smooth hUd
          ((ScScale.mem_smooth_iff _).2 fun m => ⟨κ₀, ScBanach.const_toBase _ m κ₀⟩)
      exact IsScSmooth.add hUd hc hGs
    have hws : IsScSmooth U wf :=
      isScSmooth_const_of_mem_smooth hUd
        ((ScScale.mem_smooth_iff _).2 fun m => ⟨w0, ScBanach.const_toBase _ m w0⟩)
    have hBo : IsOpen (univ ×ˢ ball κ₀ ρF : Set (ℂ × E2)) := isOpen_univ.prod isOpen_ball
    have hBs : ∀ p ∈ (univ ×ˢ ball κ₀ ρF : Set (ℂ × E2)),
        ‖Λ p - 1‖ ≤ Neck.Trans257.lift257_η / 2 := fun p hp => (hF p hp.2).2.1
    have hfar := p1nn_restNeck_isScSmooth δ h0 hmono hGe hUo hgc hgs hws hBo hd hΛ hΛb hBs
      (p1nnBg_mem_smooth hA δ h0 hmono hδ jl)
    have hFd : IsScDomain ((p1NEuSc hA δ h0 hmono hD).prod (p1mcNB δ h0 hmono))
        (p1nnFarDom δ h0 hmono U g (univ ×ˢ ball κ₀ ρF)) :=
      p1nsi_isScDomain (p1nn_isOpen_farDom δ h0 hmono hUo hgc hBo)
    have hbl0 := IsScSmooth.comp hVd hFd hfar hyb (f := yb) fun x hx =>
      (⟨(hVS hx).2.1, mem_univ _, (hVS hx).2.2.2.1⟩ :
        yb x ∈ p1nnFarDom δ h0 hmono U g (univ ×ˢ ball κ₀ ρF))
    have hbl : IsScSmooth V bl := hbl0
    have hbr0 := IsScSmooth.comp hVd (isScDomain_univ (blocks A δ h0 hmono))
      (p1nn_ghostNeck_isScSmooth (A := A) δ h0 hmono hGe w0 jr) hi (mapsTo_univ _ _)
    have hbr : IsScSmooth V br := hbr0
    have hFV0 := IsScSmooth.comp hVd (isScDomain_univ _) hFs hi (mapsTo_univ _ _)
    have hFV : IsScSmooth V fun x : EU 0 => F x.1 := hFV0
    have hasm := p1nn_asm_isScSmooth δ h0 hmono T hVd hbl hbr
    have hsum := IsScSmooth.add hVd hasm hFV
    have hMts := IsScSmooth.comp hVd (isScDomain_univ _) (Mt.isScSmooth (isScDomain_univ _)) hsum
      (mapsTo_univ _ _)
    have hWV : IsScSmooth V W := by
      refine IsScSmooth.of_subset hVd (fun x hx => ?_) hWs
      exact ⟨(hVS hx).2.1, (hVS hx).2.2.1⟩
    exact IsScSmooth.add hVd hWV hMts
  · obtain ⟨a1, a2, -, a4, -, a6⟩ := hVS hx
    exact ⟨a1, a2, a4, a6⟩
  · -- the overlap
    obtain ⟨hq0, hq2, hrep⟩ := hrepAll _ hxV
    obtain ⟨-, hq0', hq2', -, hτ⟩ := p1nn_tau_zero_q0 s h hS h' hS' h1 hN hN'
      (Q := fun x => (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x)) hQ hq ha (hVS hxV).2.1
    have e : p1NEta hA δ h0 hmono hD (p1nstTau Φ₁ Φ₂ q).down.1.2 =
        p1nnTil c c' (p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G q.down.1.2)) hq0 hq2).φ
          q.down.1.2 := funext fun y => hτ y
    have h2 := (p1NEta_spec hA δ h0 hmono hD (p1nstTau Φ₁ Φ₂ q).down.1.2).2.2.1
    rw [e] at h2
    exact (p1nn_isRep_eq hrep h2).symm

/-- **`GWMemoir.p1nn_sec_zero_Eu_rel` with the radius `p1nlRsU`**, independent of the
centres and radii. -/
theorem p1nl_sec_zero_Eu_rel_u (hδ : ∀ n, δ n < 2 * Real.pi) :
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
      {x₁ : EU 0} (_hx₁ : ‖x₁‖ < p1nlRsU hA δ h0 hmono hD s h1) (_hx₁' : ‖x₁‖ < r₀)
      (_hx₁r : ‖x₁‖ < r)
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
  intro hg r₀ z κ₀ G hQe hQ hGc hGs ρF Λ dd hd hΛ hΛb hF x₁ hx₁ hx₁' hx₁r hb₁ m hm hmar₁
  set rs₀ := p1nlRs0 hA δ h0 hmono hD s h1 with hrs₀def
  have H := p1nl_sec_zero_rep_u s h hS h' hS' h1 hN hN' (haut := haut) hδ
  set rm := (p1nn_til_margin hA δ h0 hmono hD s h1).choose with hrmdef
  have hM := (p1nn_til_margin hA δ h0 hmono hD s h1).choose_spec.2
  set rg := (p1nn_ghost_read_small_gen hA δ h0 hmono hD).choose with hrgdef
  have hRg := (p1nn_ghost_read_small_gen hA δ h0 hmono hD).choose_spec.2
  replace hx₁ : ‖x₁‖ < min rs₀ (min rm rg) := hx₁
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

/-- **`GWMemoir.p1nn_zero_slice` with the radius `p1nlRsU`**, independent of the centres and
radii: the overlap over `a = 0` near a base point `(0, x₁)` with `‖x₁‖ < p1nlRsU`. -/
theorem p1nl_zero_slice_u (hδ : ∀ n, δ n < 2 * Real.pi) :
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
      (_hx₁ : ‖q₁.down.1.2‖ < p1nlRsU hA δ h0 hmono hD s h1) (_hx₁' : ‖q₁.down.1.2‖ < r₀)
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
  intro hg r₀ z κ₀ G hQe hQ hGc hGs ρF Λ dd hd hΛ hΛb hF q₁ hq₁ ha₁ hx₁ hx₁' hb₁ m hm hmar₁
  have H := p1nl_sec_zero_Eu_rel_u s h hS h' hS' h1 hN hN' (haut := haut) hδ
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

end Pair

/-! ## 3. One radius for all pairs -/

section Unif

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **The overlap over `a = 0` with one radius for all pairs**: there is `r_s > 0` (depending
only on the atlas, the weights and the stratum) such that for all centres `c, c'`, all radii
`r, r'`, every family containing the two charts and every base point `(0, x₁)` of the overlap
with `‖x₁‖ < r_s`, the conclusion of `GWMemoir.p1nn_zero_slice` holds under its remaining
hypotheses. -/
theorem p1nl_zero_slice_unif (s : Fin 3) (h1 : ∀ j, A.s0 j = 1)
    (hδ : ∀ n, δ n < 2 * Real.pi) :
    ∃ rs : ℝ, 0 < rs ∧
      ∀ {c c' : p1Conf3} {r r' : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
        (hS : P1NPSig hA δ h0 hmono hD r) (h' : P1NFRad hA δ h0 hmono hD c' r')
        (hS' : P1NPSig hA δ h0 hmono hD r') {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
        {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
        (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
        (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i),
        ∀ (_hg : ∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source)
          {r₀ : ℝ} {z : S2} {κ₀ : E2} {G : (p1NEuSc hA δ h0 hmono hD) 0 → E2}
          (_hQe : ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r₀ →
            p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x))) = p1Pt c' 1)
          (_hQ : ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r₀ → ∀ y : S2,
            p1nnU0 c x (Sum.inl y) = p1Pt c' 1 → y = (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x))
          (_hGc : ContinuousOn G {x | ‖x‖ < r₀})
          (_hGs : IsScSmooth (F := ScBanach.const E2)
            {x : (p1NEuSc hA δ h0 hmono hD) 0 | ‖x‖ < r₀} G)
          {ρF : ℝ} {Λ dd : ℂ × E2 → ℂ} (_hd : ContDiff ℝ ∞ dd) (_hΛ : ContDiff ℝ ∞ Λ)
          (_hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (_hF : P1NNFam1 z κ₀ ρF Λ dd)
          {q₁ : (p1nstN s h hS h1 hN (haut := haut)).O}
          (_hq₁ : q₁ ∈ p1nstV (p1nstN s h hS h1 hN (haut := haut))
            (p1nstN s h' hS' h1 hN' (haut := haut))) (_ha₁ : q₁.down.1.1 = 0)
          (_hx₁ : ‖q₁.down.1.2‖ < rs) (_hx₁' : ‖q₁.down.1.2‖ < r₀)
          (_hb₁ : κ₀ + G q₁.down.1.2 ∈ ball κ₀ ρF)
          {m : ℝ} (_hm : 0 < m)
          (_hmar₁ : ∀ y : S2, 4 * m ≤ p1nnIP (p1nnQc z) (p1MobInv c' ∘ p1Mob c)
            (t4zlR.symm (κ₀ + G q₁.down.1.2), y,
              p1nnAq hA δ h0 hmono hD (p1nnQc z)
                ((t4zlR.symm (κ₀ + G q₁.down.1.2) : ℂ), q₁.down.1.2) y,
              p1nnZq hA δ h0 hmono hD (p1nnQc z) p1nnPhiB
                ((t4zlR.symm (κ₀ + G q₁.down.1.2) : ℂ), q₁.down.1.2) y)),
        ∃ (V : Set ((p1NEuSc hA δ h0 hmono hD) 0))
          (v' : (p1NEuSc hA δ h0 hmono hD) 0 → (p1NEuSc hA δ h0 hmono hD) 0),
          IsOpen V ∧ q₁.down.1.2 ∈ V ∧ IsScSmooth V v' ∧ (∀ x ∈ V, ‖x‖ < r ∧ ‖v' x‖ < r') ∧
          ∀ q : (p1nstN s h hS h1 hN (haut := haut)).O, q.down.1.1 = 0 → q.down.1.2 ∈ V →
            q ∈ p1nstV (p1nstN s h hS h1 hN (haut := haut))
                (p1nstN s h' hS' h1 hN' (haut := haut)) ∧
              (p1nstTau (p1nstN s h hS h1 hN (haut := haut))
                (p1nstN s h' hS' h1 hN' (haut := haut)) q).down.1.1 = 0 ∧
              (p1nstTau (p1nstN s h hS h1 hN (haut := haut))
                (p1nstN s h' hS' h1 hN' (haut := haut)) q).down.1.2 = v' q.down.1.2 :=
  ⟨p1nlRsU hA δ h0 hmono hD s h1, p1nlRsU_pos hA δ h0 hmono hD s h1,
    fun h hS h' hS' _ _ _ hN hN' => p1nl_zero_slice_u s h hS h' hS' h1 hN hN' hδ⟩

end Unif

end GWMemoir
