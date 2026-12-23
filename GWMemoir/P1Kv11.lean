import GWMemoir.P1Kv10
import GWMemoir.P1Kj23

/-!
# The memoir's charts with one node cover the stable maps with one node

* **`p1kvN_cover`**: every stable map whose domain has one node and a sphere with three special
  points carrying the area `0` (type `N`) is isomorphic to a stable map over `a = 0` in one of the
  memoir's charts of `p1kjFam`; the centre of this chart is `C^∞` on both spheres.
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
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- A stable map is determined by its domain and its map. -/
lemma p1kv_stable_ext {d : ℝ} {α α' : StableMap omS2 3 3 d} (h : α.dom = α'.dom)
    (h' : HEq α.u α'.u) :
    α = α' := by
  cases α; cases α'
  dsimp only at h
  subst h
  dsimp only at h'
  obtain rfl := eq_of_heq h'
  rfl

section Fam

variable {B : P1hiBase} {Q : P1hiExt B}

local notation "EN" => p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
local notation "ηN" => p1NEta (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)

/-- **A chart of the type `N` from the coordinate change.** -/
theorem p1kvN_chart {D : P1hfDat} (h : P1hiNok B D) (hNc : P1hiNc B D.r) (hq : Q.QN D)
    {L : LocalAddition E2 S2} {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2}
    {ψ : OpenPartialHomeomorph S2 E2} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (H : ∃ (τ : p1kjON B (D.cut hr hs) → p1kjON B D) (g : p1kjON B D → p1kjON B (D.cut hr hs)),
      (p1kjPN B (D.cut hr hs)).IsScDiffeoOn (p1kjPN B D) τ g univ (τ '' univ) ∧
      ∀ q, (τ q).down.1.1 = q.down.1.1 ∧ P1kjSameMap D.A stdCutoff L u Θ ψ q.down.1.1
        (ηN q.down.1.2) (ηN (τ q).down.1.2)) :
    ∃ Ψ, P1kjChartN Q L u Θ ψ D.lab r s Ψ := by
  obtain ⟨τ, g, hd, hτ⟩ := H
  have hinj : Injective τ := fun x x' e => by
    rw [← hd.left_inv x (mem_univ _), e, hd.left_inv x' (mem_univ _)]
  refine ⟨_, D, h, hNc, hq, hr, hs, τ, hinj, rfl, ⟨g, hd⟩, fun q => ⟨fun a0 => ?_, fun a0 => ?_⟩⟩
  · obtain ⟨e1, e2, -⟩ := hτ q
    have a0' : (τ q).down.1.1 = 0 := e1.trans a0
    obtain ⟨k1, k2⟩ := p1hfObj_zero_dom_u h (τ q).down a0'
    exact ⟨k1, k2.trans (heq_of_eq (e2 a0))⟩
  · obtain ⟨e1, -, e2⟩ := hτ q
    have a0' : (τ q).down.1.1 ≠ 0 := fun h => a0 (e1.symm.trans h)
    obtain ⟨k1, k2⟩ := p1hfObj_ne_dom_u h (τ q).down a0'
    have hh := p1hf_a_half (τ q).down
    have key : ∀ (a' a : ℂ) (h1 : a' ≠ 0) (h2 : ‖a'‖ < 1 / 2) (h3 : a ≠ 0) (e : a' = a),
        ∃ ha : ‖a‖ < 1 / 2, p1NDomSa D.lab a' h1 h2 = p1NDomSa D.lab a h3 ha := by
      rintro a' _ h1 h2 h3 rfl; exact ⟨h2, rfl⟩
    obtain ⟨ha, k3⟩ := key _ _ a0' hh a0 e1
    refine ⟨ha, k1.trans k3, k2.trans (heq_of_eq (funext fun x => ?_))⟩
    have k4 := congrFun (e2 a0) (nodeSa_mobInv (nodeSa_c q.down.1.1) x)
    refine Eq.trans ?_ k4
    unfold p1hfMapSa
    rw [e1]

/-- **The objects of a chart of the type `N` over `a = 0`** are determined by the centre. -/
theorem p1kvN_obj {L : LocalAddition E2 S2} {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2}
    {ψ : OpenPartialHomeomorph S2 E2} {lab : Fin 3} {r s : ℝ} {Ψ : p1hmZCat.Uniformizer}
    (h : P1kjChartN Q L u Θ ψ lab r s Ψ) {x : (EN) 0} (hx : ‖x‖ < r) :
    ∃ q : Ψ.O, (Ψ.obj q).1.dom = p1NDom0 lab ∧ HEq (Ψ.obj q).1.u (p1kjM L u Θ (ηN x)) := by
  obtain ⟨D, h, hNc, hq, hr, hs, τ, hτ, rfl, -, H⟩ := h
  have hm : ((0 : ℂ), x) ∈ p1hfO (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
      (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff (D.cut hr hs) :=
    (mem_p1kjO _ _ _ _ _ _ _ _ _).2 ⟨by rw [norm_zero]; exact saA1_pos _,
      p1NProj_zero _ _ _ _ _ _ _ _ _, hx, by rw [norm_zero]; exact hs⟩
  exact ⟨ULift.up ⟨_, hm⟩, (H (ULift.up ⟨_, hm⟩)).1 rfl⟩

/-- **The memoir's charts of the type `N` cover the stable maps of the type `N`**, over `a = 0`,
with centres which are `C^∞` on both spheres. -/
theorem p1kvN_cover (α : p1hmZCat.Obj) {l : Fin 3} (hα : P1hcForm (.nod l) α.1) :
    ∃ (L : LocalAddition E2 S2) (u : twoSpheres.S → S2) (Θ : twoSpheres.S → E2 →L[ℝ] E2)
      (ψ : OpenPartialHomeomorph S2 E2) (_ : P1kjCen L u Θ ψ) (r s : ℝ),
      (∃ Ψ, P1kjChartN Q L u Θ ψ l r s Ψ) ∧ ∀ Ψ, P1kjChartN Q L u Θ ψ l r s Ψ →
        ∃ q : Ψ.O, Nonempty (StableMap.Iso α.1 (Ψ.obj q).1) := by
  obtain ⟨rN, hrN, hNc⟩ := p1hi_exists_Nc B
  have qN := (p1hiSmN_of_rad (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
    (Q := P1hiNc B) hrN fun r _ h => hNc r h).and _ _ _ _ _ Q.smN
  obtain ⟨TN, -, okN, covN⟩ := p1hi_countable_nod (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
    (p1nb_dense B.CN) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff
    (fun j => (B.N_h1 j).ge) (B.CN.hδ 0) qN
  obtain ⟨D, hD, h, x, rfl, hx0, ⟨f⟩⟩ := covN hα
  obtain ⟨-, hc, hq⟩ := okN D hD
  obtain ⟨-, -, hxr, -⟩ := (mem_p1kjO _ _ _ _ _ _ _ _ _).1 x.2
  obtain ⟨L, c₀, e, he, r, hr, H⟩ := p1kvN_amb (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
    (p1nb_dense B.CN) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.N_h1 B.CN.hδ0 B.CN.hδ
    isCutoff_stdCutoff hc.rad.neck le_rfl hxr
  obtain ⟨y, hy, hf⟩ := p1hi_dense_two (p1nb_isStdNeck B.CN) (p1nb_glueCharts B.CN) B.CN.δ B.CN.h0
    B.CN.hmono (p1nb_dense B.CN) (p1nb_sigDisc B.CN) x.1.2 he
  have hys : P1kjSm p1NFold (ηN y) := (p1kj_flat_sm (p1hi_at_two (p1nb_isStdNeck B.CN)
    (p1nb_glueCharts B.CN)) contMDiff_p1NFold hf fun p hp z hz => by
    have hp' : p = s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hp
    rw [hp'] at hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl <;> rfl).1
  obtain ⟨hC, x₀, hx₀, s₁, hs₁, HL⟩ := H y hys (by rw [norm_sub_rev]; exact hy)
  obtain ⟨V, V', F, G, hV, hF, hV', hG', k1, k2, k3, k4, k5, k6, k7, -⟩ := HL s₁ hs₁ le_rfl
  obtain ⟨τ, g, hτ, hd⟩ := p1kj_emb
    (p1hf_isScRetract _ _ _ _ _ _ _ _ _ (D.cut hr hs₁)) (p1hfO0 _ _ _ _ _ _ _ _ _ (D.cut hr hs₁))
    (p1hf_isScRetract _ _ _ _ _ _ _ _ _ D) (p1hfO0 _ _ _ _ _ _ _ _ _ D)
    univ_prod_univ univ_prod_univ hV hF hV' hG' k1 k2 k3 k4 k5
  refine ⟨L, _, _, _, hC, r, s₁, p1kvN_chart h hc hq hr hs₁ ⟨τ, g, hd, fun q => ?_⟩, fun Ψ hΨ => ?_⟩
  · rw [hτ]; exact k7 _ q.down.2
  · obtain ⟨q, q1, q2⟩ := p1kvN_obj hΨ hx₀
    have hm : ((0 : ℂ), x₀) ∈ p1hfO (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
        (p1nb_dense B.CN) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff
        (D.cut hr hs₁) :=
      (mem_p1kjO _ _ _ _ _ _ _ _ _).2 ⟨by rw [norm_zero]; exact saA1_pos _,
        p1NProj_zero _ _ _ _ _ _ _ _ _, hx₀, by rw [norm_zero]; exact hs₁⟩
    obtain ⟨-, k8, -⟩ := k7 _ hm
    have k9 := k8 rfl
    rw [k6] at k9
    obtain ⟨j1, j2⟩ := p1hfObj_zero_dom_u h x hx0
    have e : p1hfObj h x = (Ψ.obj q).1 :=
      p1kv_stable_ext (j1.trans q1.symm) (j2.trans ((heq_of_eq k9).trans q2.symm))
    exact ⟨q, ⟨e ▸ f⟩⟩

end Fam

end GWMemoir
