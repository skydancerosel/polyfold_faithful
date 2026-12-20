import GWMemoir.P1GlGl16

/-!
# The one-node chart into the model at a smooth centre: the forward half on the chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl16`.

## The glued point is the map of the object

At a point `x = (a, η)` of the ghost-bubble chart `N_s` with `a ≠ 0`, the object is
`(S², w(a)) → S²`, `u_x` (`p1nstU`), and its domain is identified with `sphere3` by
`M_{W(a)}⁻¹` (`p1nstDomIso`).  **`p1g14_Tx_eq`**: `T_x(y) = u_x(M_{W(a)}(y))`, from the closed
form of the normalized map (`p1nstNorm_eq_KE`).  Hence (**`p1g14_rep_N`**) the object is
represented at a smooth centre `C` at every point whose blocks represent the continuous section
`ex_{u_C}⁻¹ ∘ T_x`, when `T_x` lies in the hemispheres of `u_C`.

## The centre at a glued point

**`p1g14_exists_centre`**: for `x₀` with `0 < |a₀| < 1/2` there are a smooth `u` with `T_{x₀}(y)`
in the hemisphere of `u(y)` for every `y` (`p1g6_exists_smooth_hemi`) and an atlas `As` of
`sphere3` at `u = id` whose discs lie in the charts for `u` (`exists_atlas_two`).

## The forward half

* **`p1g14_fwd_N`**: for a point `q₀` of the chart `N_{s,j}` of the family (`p1g2Psi D (.N s j)`)
  with `a ≠ 0` and a centre `p1g14C u As` as above, there are a radius `R`, an open `W ∋ q₀` and
  a map `τ₀` into the ball model of radius `R` at the centre, sc-smooth on `W`, with
  `p1ggcRep C R (Ψ(q)) (τ₀ q)` for every `q ∈ W`;
* **`p1g14_fwd_N_exists`**: the same with the centre chosen at `q₀`.

This is the forward half of a local chart of `N_{s,j}` at `q₀` into the model at the centre
(`P1ggLocChart`); the inverse half is not part of this file.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The glued point and the representation -/

section Rep

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}

/-- **The glued point is the map of the object read on `sphere3`**: at `x = (a, η)`, `a ≠ 0`,
`T_x(y) = u_x(M_{W(a)}(y))`. -/
theorem p1g14_Tx_eq (s : Fin 3) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    (y : S2) :
    p1g14Tx c hA δ h0 hmono hD s x.1 y = p1nstU c stdCutoff x (p1Mob (p1nstWx s x ha0) y) := by
  have hΛ := p1ns_mem_t4kΛ x ha0
  set p := p1nstWx s x ha0
  have e := p1nstNorm_eq_KE (c := c) (hβ := hβ) s x ha0 p (fun y hy => p1nsZeta_neck _ hy)
    (fun z => rfl) (fun y hy => p1nsAf_far _ hy) y
  have e2 : p1nstU c stdCutoff x (p1Mob p y) = p1Mob p (p1nstNorm c stdCutoff s x ha0 p y) :=
    (p1Mob_p1MobInv p _).symm
  rw [e2, e, p1Mob_p1MobInv]
  change p1Mob c (retr (p1nsKE stdCutoff x.1.1 (p1nsThf s (x.1.1, y))
    (p1nsAq hA δ h0 hmono hD s x.1 y) (p1nsZq hA δ h0 hmono hD s x.1 y))) = _
  rw [← p1nsTh_eq_f s hΛ]
  rfl

/-- **The object of `N_s` at `x`, `a ≠ 0`, is represented at a centre `C` at every `z` whose
blocks represent the continuous section `ex_{u_C}⁻¹ ∘ T_x`.** -/
theorem p1g14_rep_N (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) {C : P1ggCentre} {R : ℝ}
    {z : p1ggcO C.W R} (hh : ∀ y, p1g14Tx c hA δ h0 hmono hD s x.1 y ∈ ncM_hemi (C.u y))
    (hc : IsContSection (X := sphere3) C.u (p1g6Eta C.u (p1g14Tx c hA δ h0 hmono hD s x.1)))
    (hr : IsRep (p1g6Eta C.u (p1g14Tx c hA δ h0 hmono hD s x.1)) (C.blk z)) :
    p1ggcRep C R (p1nfObj s h x) z := by
  have hW := p1Pt_p1nstW s ha0 (p1nst_half hA δ h0 hmono hD hG hσ hδ0 hβ x)
  rw [p1nfObj_of_ne s h x ha0]
  set W := p1nstWx s x ha0
  refine ⟨⟨_, hc, hr⟩, p1nstDomIso (w := nodeSa_marked x.1.1 ∘ p1NLab s) _ hW,
    fun η hc' hr' x' => ?_⟩
  have e : η = p1g6Eta C.u (p1g14Tx c hA δ h0 hmono hD s x.1) :=
    p1n_rep_unique C.δ C.h0 C.hmono C.hu.continuous C.A hc' hr' hc hr
  rw [e]
  refine (p1g6_ex_eta hh _).trans ?_
  change p1g14Tx c hA δ h0 hmono hD s x.1 (p1MobInv W x') = p1nstU c stdCutoff x x'
  rw [p1g14_Tx_eq s x ha0]
  exact congrArg (p1nstU c stdCutoff x) (p1Mob_p1MobInv W x')

/-- **A centre at a glued point**: a smooth `u` with `T_{x₀}(y)` in the hemisphere of `u(y)` for
every `y`, and an atlas of `sphere3` at `u = id` whose discs lie in the charts for `id` and `u`. -/
theorem p1g14_exists_centre (s : Fin 3)
    {x₀ : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0} (ha₀ : x₀.1 ∈ t4kΛ) :
    ∃ (u : sphere3.S → S2) (_ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
      (As : SectionAtlas (E := E2) sphere3 ncMU), DiscsInCharts As ∧ DiscsInChartsAt u As ∧
        ∀ y, p1g14Tx c hA δ h0 hmono hD s x₀ y ∈ ncM_hemi (u y) := by
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi (p1g14_continuous_Tx (c := c) s ha₀)
  obtain ⟨As, hAs, hDu⟩ := exists_atlas_two contMDiff_ncMU.continuous hu.continuous
  exact ⟨u, hu, As, hAs, hDu, hh⟩

end Rep

/-! ## 2. The forward half on the ghost-bubble charts of the family -/

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The forward half of a local chart of `N_{s,j}` into the model at a centre**: at a point
`q₀` with `a ≠ 0` and a centre `p1g14C u As` with `T_{q₀}(y)` in the hemisphere of `u(y)` for
every `y`, a radius `R`, an open `W ∋ q₀` and a map `τ₀` into the ball model, sc-smooth on `W`,
with `Ψ(q)` represented at `τ₀ q` for `q ∈ W`. -/
theorem p1g14_fwd_N (s : Fin 3) (j : Fin nN) (q₀ : (p1g2Psi D (.N s j)).O)
    (ha0 : p1g2NA D s j q₀ ≠ 0) {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt u As)
    (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ')
    (hh₀ : ∀ y, p1g14Tx (D.cN s j) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s q₀.down.1 y ∈
      ncM_hemi (u y)) :
    ∃ (R : ℝ) (hR : 0 < R) (W : Set (p1g2Psi D (.N s j)).O)
      (τ₀ : (p1g2Psi D (.N s j)).O → p1ggcO (p1g14C hu As hDu δ' h0' hmono').W R),
      IsOpen W ∧ q₀ ∈ W ∧
      (p1g2Psi D (.N s j)).P.IsScSmoothOn (p1ggcPoly (p1g14C hu As hDu δ' h0' hmono').W hR)
        τ₀ W ∧
      ∀ q ∈ W, p1ggcRep (p1g14C hu As hDu δ' h0' hmono') R ((p1g2Psi D (.N s j)).obj q).1
        (τ₀ q) := by
  set C := p1g14C hu As hDu δ' h0' hmono' with hCdef
  have ha₀ : q₀.down.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ q₀.down ha0
  obtain ⟨B, F, U, hBo, hBΛ, hFs, hUo, hx₀U, hUB, hU⟩ :=
    p1g14_fwd_raw D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG s D.h1 hu hDu δ' h0' hmono' ha₀ hh₀
  have hFc : ContinuousOn F (famDom (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN) B) :=
    (hFs 0).continuousOn_base
  set R := ‖F q₀.down.1‖ + 1 with hRdef
  have hR : 0 < R := by positivity
  have hπ : Continuous fun q : (p1g2Psi D (.N s j)).O =>
      (q.down.1 : ((ScBanach.const ℂ).prod (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  set W : Set (p1g2Psi D (.N s j)).O := {q | q.down.1 ∈ U ∧ ‖F q.down.1‖ < R} with hWdef
  have hWo : IsOpen W := by
    have h1 : IsOpen (U ∩ F ⁻¹' ball 0 R) := (hFc.mono hUB).isOpen_inter_preimage hUo isOpen_ball
    have e : W = (fun q : (p1g2Psi D (.N s j)).O => q.down.1) ⁻¹' (U ∩ F ⁻¹' ball 0 R) := by
      ext q
      simp only [hWdef, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_ball, dist_zero_right]
    rw [e]
    exact h1.preimage hπ
  set τ₀ : (p1g2Psi D (.N s j)).O → p1ggcO C.W R := fun q =>
    if hq : ‖F q.down.1‖ < R then ULift.up ⟨F q.down.1, mem_ball_zero_iff.2 hq⟩
    else ULift.up ⟨0, mem_ball_self hR⟩ with hτ₀def
  have hτ : ∀ q ∈ W, (τ₀ q).down.1 = F q.down.1 := fun q hq => by
    simp only [hτ₀def, dif_pos hq.2]
  refine ⟨R, hR, W, τ₀, hWo, ⟨hx₀U, by rw [hRdef]; linarith⟩, ?_, fun q hq => ?_⟩
  · exact saC_isScSmoothOn_retract _ _ _ _ hWo (isScDomain_famDom hBo) hFs
      (fun q hq => hUB hq.1) hτ
  · obtain ⟨hh, hc, hr⟩ := hU _ hq.1
    have ha : q.down.1.1 ≠ 0 := (hBΛ (hUB hq.1)).1
    have hb : C.blk (τ₀ q) = (F q.down.1).1 := by
      change (τ₀ q).down.1.1 = _
      rw [hτ q hq]
    have hr' : IsRep (p1g6Eta C.u (p1g14Tx (D.cN s j) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s
        q.down.1)) (C.blk (τ₀ q)) := by
      rw [hb]; exact hr
    exact p1g14_rep_N s (D.hRN s j) q.down ha hh hc hr'

/-- **The forward half at a glued point of `N_{s,j}`, with the centre chosen there.** -/
theorem p1g14_fwd_N_exists (s : Fin 3) (j : Fin nN) (q₀ : (p1g2Psi D (.N s j)).O)
    (ha0 : p1g2NA D s j q₀ ≠ 0) (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ') :
    ∃ (C : P1ggCentre) (R : ℝ) (hR : 0 < R) (W : Set (p1g2Psi D (.N s j)).O)
      (τ₀ : (p1g2Psi D (.N s j)).O → p1ggcO C.W R), C.δ = δ' ∧ IsOpen W ∧ q₀ ∈ W ∧
      (p1g2Psi D (.N s j)).P.IsScSmoothOn (p1ggcPoly C.W hR) τ₀ W ∧
      ∀ q ∈ W, p1ggcRep C R ((p1g2Psi D (.N s j)).obj q).1 (τ₀ q) := by
  obtain ⟨u, hu, As, -, hDu, hh⟩ :=
    p1g14_exists_centre (c := D.cN s j) (hA := D.hA) (hD := D.hDN) s
      (p1ns_mem_t4kΛ q₀.down ha0)
  obtain ⟨R, hR, W, τ₀, hWo, hq₀, hs, hr⟩ := p1g14_fwd_N D s j q₀ ha0 hu hDu δ' h0' hmono' hh
  exact ⟨_, R, hR, W, τ₀, rfl, hWo, hq₀, hs, hr⟩

end Glob

end GWMemoir
