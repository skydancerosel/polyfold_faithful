import GWMemoir.P1GlGl57

/-!
# The corner charts at glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl57`.

At a point `q₀` of a corner chart `C_{s,j}` represented in the model at some smooth centre, the
parameters `a₁`, `a₂` of `q₀` are nonzero (`p1g48_ne_of_rep`).  The centre is chosen by
`p1g6_exists_smooth_hemi` and `p1g26_exists_atlas`; the forward map is the one of
`p1g50_fwd_raw`, the local inverse is `p1g57_inv`, and `p1g30_locChart_of_inv` gives a local
sc-diffeomorphism onto an open piece of the model.

* **`p1g58_chartAt_C`**: for a corner chart with the constraints at `σ = (A e₀, A e₁)`, under the
  radius conditions `P1g52Rad` at `e₀` and `e₁` for the radius of `C_{s,j}`, at every point of
  `C_{s,j}` represented at some centre there is a centre `C` with
  `P1gcChartAt C (p1g2Psi D (.C s j)) q`;
* **`p1g58_cChartsOne_C`**: under the same conditions, `P1g10CChartsOne D (.C s j)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **A local chart of `C_{s,j}` into the model at a glued point.** -/
theorem p1g58_chartAt_C (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e)
    (s : Fin 3) (j : Fin nC)
    (hR0 : P1g52Rad D.CC (pt 0) (D.rC s j)) (hR1 : P1g52Rad D.CC (pt 1) (D.rC s j))
    (q₀ : (p1g2Psi D (.C s j)).O) (hrep : P1g2CRep D (.C s j) q₀) :
    ∃ C : P1ggCentre, P1gcChartAt C (p1g2Psi D (.C s j)) q₀ := by
  obtain ⟨C', R', z', hz'⟩ := hrep
  have ha0 := p1g48_ne_of_rep D s j q₀ hz'
  have ha := p1g51_mem D s j q₀ ha0
  obtain ⟨u, hu, hh₀⟩ := p1g6_exists_smooth_hemi
    (p1g49_continuous_Tx D.CC (p1cdTau s) (D.κC s j) ha)
  obtain ⟨As, hAs, hDu, hat⟩ := p1g26_exists_atlas hu.continuous
  set C := p1g14C hu As hDu D.CC.δ D.CC.h0 D.CC.hmono with hCdef
  -- the forward map
  obtain ⟨B, F, U, hBo, hBΛ, hFs, hUo, hx₀U, hUB, hU⟩ :=
    p1g50_fwd_raw D.CC (p1cdTau s) (D.κC s j) hu hDu D.CC.δ D.CC.h0 D.CC.hmono ha hh₀
  have hd := isScDomain_famDom (X := ntEuSc D.CC) hBo
  have hFc : ContinuousOn F (famDom (ntEuSc D.CC) B) := (hFs 0).continuousOn_base
  set R := ‖F q₀.down.1‖ + 1 with hRdef
  have hR0' : 0 < R := by positivity
  have hπ : Continuous fun q : (p1g2Psi D (.C s j)).O =>
      (q.down.1 : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  set W : Set (p1g2Psi D (.C s j)).O := {q | q.down.1 ∈ U ∧ ‖F q.down.1‖ < R} with hWdef
  have hWo : IsOpen W := by
    have h1 : IsOpen (U ∩ F ⁻¹' ball 0 R) := (hFc.mono hUB).isOpen_inter_preimage hUo isOpen_ball
    have e : W = (fun q : (p1g2Psi D (.C s j)).O => q.down.1) ⁻¹' (U ∩ F ⁻¹' ball 0 R) := by
      ext q
      simp only [hWdef, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_ball, dist_zero_right]
    rw [e]
    exact h1.preimage hπ
  set τ₀ : (p1g2Psi D (.C s j)).O → p1ggcO C.W R := fun q =>
    if hq : ‖F q.down.1‖ < R then ULift.up ⟨F q.down.1, mem_ball_zero_iff.2 hq⟩
    else ULift.up ⟨0, mem_ball_self hR0'⟩ with hτ₀def
  have hτ : ∀ q ∈ W, (τ₀ q).down.1 = F q.down.1 := fun q hq => by
    simp only [hτ₀def, dif_pos hq.2]
  have hq₀W : q₀ ∈ W := ⟨hx₀U, by rw [hRdef]; linarith⟩
  have hτs : (p1g2Psi D (.C s j)).P.IsScSmoothOn (p1ggcPoly C.W hR0') τ₀ W :=
    saC_isScSmoothOn_retract _ _ _ _ hWo hd hFs (fun q hq => hUB hq.1) hτ
  have hτr : ∀ q ∈ W, p1ggcRep C R ((p1g2Psi D (.C s j)).obj q).1 (τ₀ q) := fun q hq => by
    obtain ⟨hh, hc, hr⟩ := hU _ hq.1
    have haq : q.down.1.1.1 ≠ 0 ∧ q.down.1.1.2 ≠ 0 :=
      ⟨(hBΛ (hUB hq.1)).1.1, (hBΛ (hUB hq.1)).2.1⟩
    have hb : C.blk (τ₀ q) = (F q.down.1).1 := by
      change (τ₀ q).down.1.1 = _
      rw [hτ q hq]
    have hr' : IsRep (p1g6Eta C.u (p1g51Tx D s j q)) (C.blk (τ₀ q)) := by
      rw [hb]; exact hr
    exact p1g51_rep_C D s j q haq hh hc hr'
  -- the local inverse
  obtain ⟨-, hc₀, hr₀⟩ := hU _ hx₀U
  obtain ⟨O', Fm, hO'o, hv₀O', hFms, hFO, hinv⟩ :=
    p1g57_inv D hAs D.CC.δ D.CC.h0 D.CC.hmono hu hDu hσ hat s j q₀ ha0 hR0 hR1 hh₀ hc₀ hr₀
  set Z : Set (p1ggcO C.W R) := {z | z.down.1 ∈ O'} with hZdef
  have hZo : IsOpen Z :=
    hO'o.preimage (continuous_subtype_val.comp continuous_uliftDown)
  set G : p1ggcO C.W R → (p1g2Psi D (.C s j)).O := fun z =>
    ULift.up (p1g34Ext O' Fm hFO q₀.down z.down.1) with hGdef
  have hG : ∀ z ∈ Z, (G z).down.1 = Fm z.down.1 := fun z hz => p1g34Ext_eq hFO q₀.down hz
  have hGs : (p1ggcPoly C.W hR0').IsScSmoothOn (p1g2Psi D (.C s j)).P G Z :=
    saC_isScSmoothOn_retract _ _ _ _ hZo (p1nfi_isScDomain hO'o) hFms (fun z hz => hz) hG
  have hGr : ∀ z ∈ Z, p1ggcRep C R ((p1g2Psi D (.C s j)).obj (G z)).1 z := fun z hz => by
    obtain ⟨hΛ, hT⟩ := hinv _ hz
    have hGd : (G z).down.1 = Fm z.down.1 := hG z hz
    obtain ⟨hcv, hrv⟩ := p1g20Sec_spec C z.down.1
    have hT' : ∀ y, p1g51Tx D s j (G z) y =
        ncM_localAddition.ex ⟨C.u y, p1g20Sec C z.down.1 y⟩ := fun y => by
      change p1g49Tx D.CC (p1cdTau s) (D.κC s j) (G z).down.1 y = _
      rw [hGd]; exact hT y
    have hhz : ∀ y, p1g51Tx D s j (G z) y ∈ ncM_hemi (C.u y) := fun y => by
      rw [hT' y]; exact ncM_ex_mem_hemi _ _
    have he : p1g6Eta C.u (p1g51Tx D s j (G z)) = p1g20Sec C z.down.1 := by
      funext y
      change ncM_exInv (C.u y) (p1g51Tx D s j (G z) y) = _
      exact (congrArg (ncM_exInv (C.u y)) (hT' y)).trans (ncM_exInv_ex _ _)
    have ha' : (G z).down.1.1.1 ≠ 0 ∧ (G z).down.1.1.2 ≠ 0 := by
      rw [hGd]; exact ⟨hΛ.1.1, hΛ.2.1⟩
    refine p1g51_rep_C D s j (G z) ha' hhz ?_ ?_
    · rw [he]; exact hcv
    · rw [he]; exact hrv
  exact ⟨C, R, hR0', p1g30_locChart_of_inv (p1ggc_rep_uniq R) (p1ggc_rep_iso R) hq₀W hτs hτr
    (show τ₀ q₀ ∈ Z by change (τ₀ q₀).down.1 ∈ O'; rw [hτ q₀ hq₀W]; exact hv₀O') hGs hGr⟩

/-- **The corner charts at glued points, `P1g10CChartsOne D (.C s j)`**, for a corner chart with
the constraints at `σ = (A e₀, A e₁)`, under the radius conditions `P1g52Rad` at `e₀` and `e₁`
for the radius of `C_{s,j}`. -/
theorem p1g58_cChartsOne_C (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e)
    (s : Fin 3) (j : Fin nC)
    (hR0 : P1g52Rad D.CC (pt 0) (D.rC s j)) (hR1 : P1g52Rad D.CC (pt 1) (D.rC s j)) :
    P1g10CChartsOne D (.C s j) := fun q _ hrep => p1g58_chartAt_C D hσ s j hR0 hR1 q hrep

end Glob

end GWMemoir
