import GWMemoir.P1Kv17
import GWMemoir.P1Kv11

/-!
# The memoir's charts with two nodes cover the stable maps with two nodes

* **`p1kvC_cover`**: every stable map whose domain is the chain of three spheres, with the area
  `∫ ω` on the first (type `C`), is isomorphic to a stable map over `(a₁, a₂) = (0, 0)` in one of
  the memoir's charts of `p1kjFamA`; the centre of this chart is `C^∞` on the three spheres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

local notation "𝐈" => 𝓘(ℝ, E2)

section Fam

variable {B : P1hiBase} {Q : P1hiExt B}

/-- **A chart of the type `C` from the coordinate change.** -/
theorem p1kvC_chart {D : P1hhDat} (h : P1hhOK B.CC D) {m : Fin 3} (hl : D.lab = p1cdTau m)
    (hCc : P1hiCc B D.r) (hq : Q.QC D) {L : LocalAddition E2 S2} {u : chain3.X.S → S2}
    {Θ : chain3.X.S → E2 →L[ℝ] E2} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s)
    (H : ∃ (τ : p1kjOC B (D.cut hr hs) → p1kjOC B D) (g : p1kjOC B D → p1kjOC B (D.cut hr hs)),
      (p1hhPoly B.CC isCutoff_stdCutoff (D.cut hr hs)).IsScDiffeoOn
        (p1hhPoly B.CC isCutoff_stdCutoff D) τ g univ (τ '' univ) ∧
      ∀ q, (τ q).down.1.1 = q.down.1.1 ∧ P1kjcSameMap D.A L u Θ ψ₁ ψ₂ q.down.1.1
        (ntocEta B.CC q.down.1.2) (p1ccUx (τ q).down.1.2)) :
    ∃ Ψ, P1kjChartC Q L u Θ ψ₁ ψ₂ (p1cdTau m) r s Ψ := by
  obtain ⟨τ, g, hd, hτ⟩ := H
  have hinj : Injective τ := fun x x' e => by
    rw [← hd.left_inv x (mem_univ _), e, hd.left_inv x' (mem_univ _)]
  have hU := fun x => p1hv2_U B.C_hL x
  refine ⟨_, D, h, ⟨m, hl⟩, hCc, hq, hr, hs, τ, hinj, rfl, ⟨g, hd⟩, fun q => ?_⟩
  obtain ⟨e0, k00, k10, k01, k11⟩ := hτ q
  have ea1 : (τ q).down.1.1.1 = q.down.1.1.1 := congrArg Prod.fst e0
  have ea2 : (τ q).down.1.1.2 = q.down.1.1.2 := congrArg Prod.snd e0
  refine ⟨fun a1 a2 => ?_, fun a1 a2 => ?_, fun a2 a1 => ?_, fun a1 a2 => ?_⟩
  · obtain ⟨k1, k2⟩ := p1hhObj_dom_u_00 (h := h) (q := (τ q).down) (ea1.trans a1) (ea2.trans a2)
    rw [hl] at k1
    refine ⟨k1, k2.trans (heq_of_eq ?_)⟩
    rw [hU]; exact k00 a1 a2
  · have a1' : (τ q).down.1.1.1 ≠ 0 := fun h => a1 (ea1.symm.trans h)
    obtain ⟨k1, k2⟩ := p1hhObj_dom_u_10 (h := h) (q := (τ q).down) a1' (ea2.trans a2)
    have hh := p1hh_half₁ (τ q).down
    rw [hl] at k1
    have key : ∀ (a' a : ℂ) (h1 : a' ≠ 0) (h2 : ‖a'‖ < 1 / 2) (h3 : a ≠ 0) (e : a' = a),
        ∃ ha : ‖a‖ < 1 / 2, p1CDom10F (p1cdTau m) a' h1 h2 = p1CDom10F (p1cdTau m) a h3 ha := by
      rintro a' _ h1 h2 h3 rfl; exact ⟨h2, rfl⟩
    obtain ⟨ha, k3⟩ := key _ _ a1' hh a1 ea1
    refine ⟨ha, k1.trans k3, k2.trans (heq_of_eq ?_)⟩
    rw [hU, ea1]; exact k10 a1 a2
  · have a2' : (τ q).down.1.1.2 ≠ 0 := fun h => a2 (ea2.symm.trans h)
    obtain ⟨k1, k2⟩ := p1hhObj_dom_u_01 (h := h) (q := (τ q).down) (ea1.trans a1) a2'
    have hh := p1hh_half₂ (τ q).down
    rw [hl] at k1
    have key : ∀ (a' a : ℂ) (h1 : a' ≠ 0) (h2 : ‖a'‖ < 1 / 2) (h3 : a ≠ 0) (e : a' = a),
        ∃ ha : ‖a‖ < 1 / 2, p1CDom01F (p1cdTau m) a' h1 h2 = p1CDom01F (p1cdTau m) a h3 ha := by
      rintro a' _ h1 h2 h3 rfl; exact ⟨h2, rfl⟩
    obtain ⟨ha, k3⟩ := key _ _ a2' hh a2 ea2
    refine ⟨ha, k1.trans k3, k2.trans (heq_of_eq ?_)⟩
    rw [hU, ea2]; exact k01 a1 a2
  · have a1' : (τ q).down.1.1.1 ≠ 0 := fun h => a1 (ea1.symm.trans h)
    have a2' : (τ q).down.1.1.2 ≠ 0 := fun h => a2 (ea2.symm.trans h)
    obtain ⟨k1, k2⟩ := p1hhObj_dom_u_11 (h := h) (q := (τ q).down) a1' a2'
    have hh := p1hh_half₁ (τ q).down
    have hh' := p1hh_half₂ (τ q).down
    rw [hl] at k1
    have key : ∀ (a' a c' c : ℂ) (h1 : a' ≠ 0) (h2 : ‖a'‖ < 1 / 2) (h1' : c' ≠ 0)
        (h2' : ‖c'‖ < 1 / 2) (h3 : a ≠ 0) (h3' : c ≠ 0) (e : a' = a) (e' : c' = c),
        ∃ (ha : ‖a‖ < 1 / 2) (hc : ‖c‖ < 1 / 2), p1CDom11F (p1cdTau m) a' c' h1 h2 h1' h2' =
          p1CDom11F (p1cdTau m) a c h3 ha h3' hc := by
      rintro a' _ c' _ h1 h2 h1' h2' h3 h3' rfl rfl; exact ⟨h2, h2', rfl⟩
    obtain ⟨ha, hc, k3⟩ := key _ _ _ _ a1' hh a2' hh' a1 a2 ea1 ea2
    refine ⟨ha, hc, k1.trans k3, k2.trans (heq_of_eq ?_)⟩
    rw [hU, ea1, ea2]; exact k11 a1 a2

/-- **The objects of a chart of the type `C` over `(0, 0)`** are determined by the centre. -/
theorem p1kvC_obj {L : LocalAddition E2 S2} {u : chain3.X.S → S2} {Θ : chain3.X.S → E2 →L[ℝ] E2}
    {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {lab : Equiv.Perm (Fin 3)} {r s : ℝ}
    {Ψ : p1hmZCat.Uniformizer} (h : P1kjChartC Q L u Θ ψ₁ ψ₂ lab r s Ψ) {x : (ntEuSc B.CC) 0}
    (hx : ‖x‖ < r) :
    ∃ q : Ψ.O, (Ψ.obj q).1.dom = chain3Dom lab ∧
      HEq (Ψ.obj q).1.u (p1kjMC L u Θ (ntocEta B.CC x)) := by
  obtain ⟨D, h, hl, hCc, hq, hr, hs, τ, hτ, rfl, -, H⟩ := h
  have hm := p1hi_memC isCutoff_stdCutoff (D.cut hr hs) hx
  exact ⟨ULift.up ⟨_, hm⟩, (H (ULift.up ⟨_, hm⟩)).1 rfl rfl⟩

/-- A stable map on the chain is isomorphic to a normalized one. -/
theorem p1kvC_norm {α : StableMap omS2 3 3 (B.CC.δ 0)} {m : Fin 3} (hα : P1hcForm (.chain m) α) :
    ∃ (w₀ w₁ : S2) (u' : C(chain3.X.S, S2)), u' ∈ p1hiGoodC (B.CC.δ 0) w₀ w₁ ∧
      ∀ γ : StableMap omS2 3 3 (B.CC.δ 0), γ.dom = chain3Dom (p1cdTau m) →
        HEq γ.u (fun z : chain3.X.S => u' z) → Nonempty (α.Iso γ) := by
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd
  have hgh : ∀ v : Fin (chain3.k + 1), v ≠ 0 →
      (chain3Dom (p1cdTau m)).area omS2 U.u (NTSph.comp chain3.k v (pt 0)) = 0 := fun v hv =>
    U.ghost _ fun e => by
      have h1 := p1soK_eq'.1 e
      have h2 : NTSph.comp chain3.k v (pt 0) ∈ connectedComponent (NTSph.comp chain3.k 0 (pt 2)) :=
        h1 ▸ mem_connectedComponent
      rw [ntoc_connectedComponent_eq (T := chain3)] at h2
      obtain ⟨z, hz⟩ := h2
      have h3 := congrArg (fun y => (NTSph.proj chain3.k y).1) hz
      have h4 : (0 : Fin (chain3.k + 1)) = v :=
        (congrArg Prod.fst (NTSph.proj_comp chain3.k 0 z)).symm.trans
          (h3.trans (congrArg Prod.fst (NTSph.proj_comp chain3.k v (pt 0))))
      exact hv h4.symm
  obtain ⟨w₀, -, w₁, -, u', hu', f, hf⟩ := p1hi_norm_chain B.CC.hδ0 (B.CC.hδ 0).le dense_univ
    (p1cdTau m) U.reg U.matching ((p1so_area_congr_comp (X := chain3Dom (p1cdTau m))
      (p1hh_comp_congr 0 _ _)).trans U.main) (hgh 1 (by decide)) (hgh 2 (by decide))
  refine ⟨w₀, w₁, u', hu', fun γ g1 g2 => ?_⟩
  obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl g1 g2 f hf
  exact ⟨F.trans G⟩

/-- **The memoir's charts of the type `C` cover the stable maps of the type `C`**, over
`(a₁, a₂) = (0, 0)`, with centres which are `C^∞` on the three spheres. -/
theorem p1kvC_cover (α : p1hmZCat.Obj) {m : Fin 3} (hα : P1hcForm (.chain m) α.1) :
    ∃ (L : LocalAddition E2 S2) (u : chain3.X.S → S2) (Θ : chain3.X.S → E2 →L[ℝ] E2)
      (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2) (_ : P1kjCenC L u Θ ψ₁ ψ₂) (r s : ℝ),
      (∃ Ψ, P1kjChartC Q L u Θ ψ₁ ψ₂ (p1cdTau m) r s Ψ) ∧
        ∀ Ψ, P1kjChartC Q L u Θ ψ₁ ψ₂ (p1cdTau m) r s Ψ →
          ∃ q : Ψ.O, Nonempty (StableMap.Iso α.1 (Ψ.obj q).1) := by
  obtain ⟨w₀, w₁, u', hu', hiso⟩ := p1kvC_norm (B := B) hα
  obtain ⟨D, h, hCc, hq, hl, y₀, hy₀, hDu, hP⟩ := p1kvc_exists_D B Q m hu'
  have hU := p1hv2_U B.C_hL y₀
  rw [hU] at hDu
  have hm := hu'.2.1
  have hm1 : u' (NTSph.comp chain3.k 0 (pt 2)) = u' (NTSph.comp chain3.k 1 (pt 2)) :=
    hm _ _ (by rw [chain3_nodes]; exact Or.inl rfl)
  have hm2 : u' (NTSph.comp chain3.k 1 (-pt 2)) = u' (NTSph.comp chain3.k 2 (pt 2)) :=
    hm _ _ (by rw [chain3_nodes]; exact Or.inr rfl)
  obtain ⟨L, e, he, r, hr, H⟩ := p1kvC_amb B.C_hσ B.C_h1 B.C_hL (D := D) hy₀ fun hz => hP (by
    have z0 : p1kvcU B.CC D.A y₀ (NTSph.comp chain3.k 0 (pt 2)) = _ := congrFun hDu _
    have z2 : p1kvcU B.CC D.A y₀ (NTSph.comp chain3.k 2 (pt 2)) = _ := congrFun hDu _
    exact hm1.symm.trans (z0.symm.trans (hz.trans (z2.trans hm2.symm))))
  obtain ⟨y, hy, hf⟩ := p1hi_dense_tree B.CC y₀ he
  have hys : P1kjSm ntCentre3.fold (ntocEta B.CC y) := (p1kj_flat_sm (p1hi_at_tree B.CC)
    ntCentre3.contMDiff_fold hf fun p hp z hz => ntCentre3.fold_nodal ⟨p, hp, hz⟩).1
  obtain ⟨hC, x₀, hx₀, s₁, hs₁, -, HL⟩ := H y hys (by rw [norm_sub_rev]; exact hy)
  obtain ⟨V, V', F, G, hV, hF, hV', hG', k1, k2, k3, k4, k5, k6, k7⟩ := HL s₁ hs₁ le_rfl
  obtain ⟨τ, g, hτ, hd⟩ := p1kj_emb
    (p1hh_isScRetract B.CC isCutoff_stdCutoff (D.cut hr hs₁))
    (p1hhO0 B.CC isCutoff_stdCutoff (D.cut hr hs₁))
    (p1hh_isScRetract B.CC isCutoff_stdCutoff D) (p1hhO0 B.CC isCutoff_stdCutoff D)
    univ_prod_univ univ_prod_univ hV hF hV' hG' k1 k2 k3 k4 k5
  refine ⟨L, _, _, _, _, hC, r, s₁, p1kvC_chart h hl hCc hq hr hs₁ ⟨τ, g, hd, fun q => ?_⟩,
    fun Ψ hΨ => ?_⟩
  · rw [hτ]; exact k7 _ q.down.2
  · obtain ⟨q, q1, q2⟩ := p1kvC_obj hΨ hx₀
    refine ⟨q, hiso _ q1 (q2.trans (heq_of_eq ?_))⟩
    obtain ⟨-, k8, -⟩ := k7 _ (p1hi_memC isCutoff_stdCutoff (D.cut hr hs₁) hx₀)
    have k9 := k8 rfl rfl
    have k10 : (F ((0 : ℂ × ℂ), x₀)).2 = y₀ := congrArg Prod.snd k6
    rw [← k9]
    exact (congrArg (fun x => D.A.act (p1ccUx x)) k10).trans hDu

end Fam

end GWMemoir
