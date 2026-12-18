import GWMemoir.P1NN35

/-!
# Two ghost-bubble charts of one stratum: the representative over `a = 0` near a base point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 and
Theorem 3.13 (the transitions between charts of the same type), for the ghost-bubble charts
`N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.p1nn_sec_zero` gives, near a base point `x₁`, an sc-smooth `v` on an open `V ∋ x₁` with
`x' = v(x)` for the points `(0, x)` of the overlap, `τ(0, x) = (0, x')`.  To read `v` as a map into
`E_{u₀}` and to see that the overlap over `a = 0` is open, one needs `v(x)` at every `x ∈ V`.
Here `v(x)` is shown to represent, at every `x ∈ V`, the formula section

  `η̃_x(y) = ex_{u₀ y}⁻¹(M_{c'}⁻¹ u_x(D_{Q(x)} y))`  (`p1nnTil`),

`Q(x) = ψ_z⁻¹(κ₀ + G x)`, by the same construction with the readings of `GWMemoir.P1NN35`.

## Main results

* `p1nnTil`: the formula section; `p1nn_isRep_eq`: two block points representing one section in
  `p1NAtlas` are equal;
* **`p1nn_sec_zero_rep`**: `GWMemoir.p1nn_sec_zero` with, at every `x ∈ V`, `v(x)` representing
  `η̃_x`, and the bounds and the margin at the points of `V`.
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

section Til

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

/-- **The formula section of the transition over `a = 0`**:
`η̃(y) = ex_{u₀ y}⁻¹(M_{c'}⁻¹ u_x(D y))`. -/
def p1nnTil (c c' : p1Conf3) (Dm : S22 → S22) (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    Section E2 twoSpheres :=
  fun y => p1NLocInv (p1NFold y) (p1MobInv c' (p1nnU0 c x (Dm y)))

/-- **Two block points representing one section are equal.** -/
lemma p1nn_isRep_eq {η : Section E2 twoSpheres} {v w : (blocks (p1NAtlas A hA) δ h0 hmono) 0}
    (h1 : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
    (h2 : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η w) : v = w :=
  Prod.ext (funext fun ik => H_ext_ae ((h1.1 ik.1 ik.2).trans (h2.1 ik.1 ik.2).symm))
    (funext fun jk => Prod.ext ((h1.2 jk.1 jk.2).1.trans (h2.2 jk.1 jk.2).1.symm)
      (H_ext_ae (((h1.2 jk.1 jk.2).2).trans ((h2.2 jk.1 jk.2).2).symm)))

end Til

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

/-- **The section part of the transition over `a = 0`, with the representative at every point
near the base point**: `GWMemoir.p1nn_sec_zero`, where in addition, at every `x ∈ V` (whether or
not `(0, x)` lies in the overlap), the moved point `Q(x) = ψ_z⁻¹(κ₀ + G x)` is not `e₀, e₂` and
`v(x)` represents the formula section `η̃_x = p1nnTil c c' D_{Q(x)} x`; the points of `V` satisfy
`‖x‖ < r_s`, `‖x‖ < r₀`, `κ₀ + G x ∈ ball κ₀ ρ` and have margin `≥ 2m`. -/
theorem p1nn_sec_zero_rep (hδ : ∀ n, δ n < 2 * Real.pi) :
    ∃ rs : ℝ, 0 < rs ∧
      ∀ (_hg : ∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source)
        {r₀ : ℝ} {z : S2} {κ₀ : E2} {G : EU 0 → E2}
        (_hQ : ∀ x : EU 0, ‖x‖ < r₀ → ∀ y : S2,
          p1nnU0 c x (Sum.inl y) = p1Pt c' 1 → y = (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x))
        (_hGc : ContinuousOn G {x | ‖x‖ < r₀})
        (_hGs : IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r₀} G)
        {ρF : ℝ} {Λ dd : ℂ × E2 → ℂ} (_hd : ContDiff ℝ ∞ dd) (_hΛ : ContDiff ℝ ∞ Λ)
        (_hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (_hF : P1NNFam1 z κ₀ ρF Λ dd)
        {x₁ : EU 0} (_hx₁ : ‖x₁‖ < rs) (_hx₁' : ‖x₁‖ < r₀) (_hb₁ : κ₀ + G x₁ ∈ ball κ₀ ρF)
        {m : ℝ} (_hm : 0 < m)
        (_hmar₁ : ∀ y : S2, 4 * m ≤ p1nnIP (p1nnQc z) (p1MobInv c' ∘ p1Mob c)
          (t4zlR.symm (κ₀ + G x₁), y,
            p1nnAq hA δ h0 hmono hD (p1nnQc z) ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁) y,
            p1nnZq hA δ h0 hmono hD (p1nnQc z) p1nnPhiB ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁) y)),
      ∃ (V : Set (EU 0)) (v : EU 0 → (blocks (p1NAtlas A hA) δ h0 hmono) 0),
        IsOpen V ∧ x₁ ∈ V ∧ IsScSmooth V v ∧
        (∀ x ∈ V, ‖x‖ < rs ∧ ‖x‖ < r₀ ∧ κ₀ + G x ∈ ball κ₀ ρF ∧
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
  obtain ⟨jl, hjl⟩ := A.exists_node_inl
  obtain ⟨jr, hjr⟩ := A.exists_node_inr
  obtain ⟨rg, hrg, hRg⟩ := p1nn_ghost_read_small_gen hA δ h0 hmono hD
  obtain ⟨rn, hrn, hRn⟩ := p1nn_restNeck_tau_small_gen hA δ h0 hmono hD s h1 hjl
  refine ⟨min rg rn, lt_min hrg hrn, fun hg r₀ z κ₀ G hQ hGc hGs ρF Λ dd hd hΛ hΛb hF x₁ hx₁
    hx₁' hb₁ m hm hmar₁ => ?_⟩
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

end Pair

end GWMemoir
