import GWMemoir.P1GlGl33

/-!
# The one-node charts at glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl33`.

At a glued point `q₀` of a one-node chart `N_{s,j}` (gluing parameter `a ≠ 0`) the centre is
chosen by `p1g27_exists_centre`; the forward map `q ↦ τ₀ q` is the one of `p1g14_fwd_N`, and the
local inverse `v ↦ (α v, η v)` is `p1g33_inv`. Both are sc-smooth and represent the same stable
maps, so `p1g30_locChart_of_inv` gives a local sc-diffeomorphism of the chart of `N_{s,j}` onto
an open piece of the model at the centre.

* **`p1g34_chartAt_N`**: at a point `q` of `N_{s,j}` represented in the model at some centre,
  if the radius of `N_{s,j}` satisfies `P1g18Rad`, there is a centre `C` with
  `P1gcChartAt C (p1g2Psi D (.N s j)) q`.
* **`p1g34_cChartsOne_N`**: under `P1g18Rad` for all radii, `P1g10CChartsOne D (.N s j)`.
* **`p1g34_exists_cover`**: the family of `p1g19_exists_cover` (which satisfies `P1g18Rad`)
  has `P1g10CChartsOne D (.N s j)` for every one-node chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- Extension of a map `O → P` by a constant point of `P`. -/
def p1g34Ext {X Y : Type*} (O : Set X) (f : X → Y) {P : Set Y} (hf : ∀ x ∈ O, f x ∈ P)
    (y₀ : P) (x : X) : P := by
  classical
  exact if h : x ∈ O then ⟨f x, hf x h⟩ else y₀

lemma p1g34Ext_eq {X Y : Type*} {O : Set X} {f : X → Y} {P : Set Y} (hf : ∀ x ∈ O, f x ∈ P)
    (y₀ : P) {x : X} (hx : x ∈ O) : (p1g34Ext O f hf y₀ x : Y) = f x := by
  unfold p1g34Ext
  rw [dif_pos hx]

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **A local chart of `N_{s,j}` into the model at a glued point.** At a point `q` of `N_{s,j}`
whose stable map is represented in the model at some centre, the gluing parameter of `q` is
nonzero; with the centre of `p1g27_exists_centre` at `q`, the forward map of `p1g14_fwd_raw` and
the local inverse of `p1g33_inv` give `P1gcChartAt C (p1g2Psi D (.N s j)) q`. -/
theorem p1g34_chartAt_N (s : Fin 3) (j : Fin nN)
    (hR : P1g18Rad D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (D.rN s j))
    (q₀ : (p1g2Psi D (.N s j)).O) (hrep : P1g2CRep D (.N s j) q₀) :
    ∃ C : P1ggCentre, P1gcChartAt C (p1g2Psi D (.N s j)) q₀ := by
  obtain ⟨C', R', z', hz'⟩ := hrep
  have ha0 : q₀.down.1.1 ≠ 0 := p1g30_ne_of_rep s (D.hRN s j) q₀.down hz'
  have ha₀ : q₀.down.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ q₀.down ha0
  obtain ⟨u, hu, As, hAs, hDu, hat, hh₀⟩ :=
    p1g27_exists_centre (c := D.cN s j) (hA := D.hA) (δ := D.CT.δ) (h0 := D.CT.h0)
      (hmono := D.CT.hmono) (hD := D.hDN) s ha₀
  set C := p1g14C hu As hDu D.CT.δ D.CT.h0 D.CT.hmono with hCdef
  -- the forward map
  obtain ⟨B, F, U, hBo, hBΛ, hFs, hUo, hx₀U, hUB, hU⟩ :=
    p1g14_fwd_raw D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG s D.h1 hu hDu D.CT.δ D.CT.h0
      D.CT.hmono ha₀ hh₀
  have hFc : ContinuousOn F (famDom (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN) B) :=
    (hFs 0).continuousOn_base
  set R := ‖F q₀.down.1‖ + 1 with hRdef
  have hR0 : 0 < R := by positivity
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
    else ULift.up ⟨0, mem_ball_self hR0⟩ with hτ₀def
  have hτ : ∀ q ∈ W, (τ₀ q).down.1 = F q.down.1 := fun q hq => by
    simp only [hτ₀def, dif_pos hq.2]
  have hq₀W : q₀ ∈ W := ⟨hx₀U, by rw [hRdef]; linarith⟩
  have hτs : (p1g2Psi D (.N s j)).P.IsScSmoothOn (p1ggcPoly C.W hR0) τ₀ W :=
    saC_isScSmoothOn_retract _ _ _ _ hWo (isScDomain_famDom hBo) hFs (fun q hq => hUB hq.1) hτ
  have hτr : ∀ q ∈ W, p1ggcRep C R ((p1g2Psi D (.N s j)).obj q).1 (τ₀ q) := fun q hq => by
    obtain ⟨hh, hc, hr⟩ := hU _ hq.1
    have ha : q.down.1.1 ≠ 0 := (hBΛ (hUB hq.1)).1
    have hb : C.blk (τ₀ q) = (F q.down.1).1 := by
      change (τ₀ q).down.1.1 = _
      rw [hτ q hq]
    have hr' : IsRep (p1g6Eta C.u (p1g14Tx (D.cN s j) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s
        q.down.1)) (C.blk (τ₀ q)) := by
      rw [hb]; exact hr
    exact p1g14_rep_N s (D.hRN s j) q.down ha hh hc hr'
  -- the local inverse
  obtain ⟨-, hc₀, hr₀⟩ := hU _ hx₀U
  obtain ⟨O', Fm, hO'o, hv₀O', hFms, hFO, hinv⟩ :=
    p1g33_inv hAs D.CT.δ D.CT.h0 D.CT.hmono hu hDu hat s D.h1 hR q₀.down ha0 hh₀ hc₀ hr₀
  set Z : Set (p1ggcO C.W R) := {z | z.down.1 ∈ O'} with hZdef
  have hZo : IsOpen Z :=
    hO'o.preimage (continuous_subtype_val.comp continuous_uliftDown)
  set G : p1ggcO C.W R → (p1g2Psi D (.N s j)).O := fun z =>
    ULift.up (p1g34Ext O' Fm hFO q₀.down z.down.1) with hGdef
  have hG : ∀ z ∈ Z, (G z).down.1 = Fm z.down.1 := fun z hz => p1g34Ext_eq hFO q₀.down hz
  have hGs : (p1ggcPoly C.W hR0).IsScSmoothOn (p1g2Psi D (.N s j)).P G Z :=
    saC_isScSmoothOn_retract _ _ _ _ hZo (p1nfi_isScDomain hO'o) hFms (fun z hz => hz) hG
  have hGr : ∀ z ∈ Z, p1ggcRep C R ((p1g2Psi D (.N s j)).obj (G z)).1 z := fun z hz => by
    obtain ⟨hne, hT⟩ := hinv _ hz
    have hGd : (G z).down.1 = Fm z.down.1 := hG z hz
    obtain ⟨hcv, hrv⟩ := p1g20Sec_spec C z.down.1
    have hT' : ∀ y, p1g14Tx (D.cN s j) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s (G z).down.1 y =
        ncM_localAddition.ex ⟨C.u y, p1g20Sec C z.down.1 y⟩ := fun y => by
      rw [hGd]; exact hT y
    have hhz : ∀ y, p1g14Tx (D.cN s j) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s (G z).down.1 y ∈
        ncM_hemi (C.u y) := fun y => by
      rw [hT' y]; exact ncM_ex_mem_hemi _ _
    have he : p1g6Eta C.u (p1g14Tx (D.cN s j) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s
        (G z).down.1) = p1g20Sec C z.down.1 := by
      funext y
      change ncM_exInv (C.u y) (p1g14Tx (D.cN s j) D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s
        (G z).down.1 y) = _
      exact (congrArg (ncM_exInv (C.u y)) (hT' y)).trans (ncM_exInv_ex _ _)
    have ha : (G z).down.1.1 ≠ 0 := by rw [hGd]; exact hne
    refine p1g14_rep_N s (D.hRN s j) (G z).down ha hhz ?_ ?_
    · rw [he]; exact hcv
    · rw [he]; exact hrv
  exact ⟨C, R, hR0, p1g30_locChart_of_inv (p1ggc_rep_uniq R) (p1ggc_rep_iso R) hq₀W hτs hτr
    (show τ₀ q₀ ∈ Z by change (τ₀ q₀).down.1 ∈ O'; rw [hτ q₀ hq₀W]; exact hv₀O') hGs hGr⟩

/-- **The one-node charts at glued points, `P1g10CChartsOne D (.N s j)`**, when the radius of
`N_{s,j}` satisfies `P1g18Rad`. -/
theorem p1g34_cChartsOne_N (s : Fin 3) (j : Fin nN)
    (hR : P1g18Rad D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (D.rN s j)) :
    P1g10CChartsOne D (.N s j) := fun q _ hrep => p1g34_chartAt_N D s j hR q hrep

end Glob

/-- **The covering family with the one-node charts at glued points.** The family of
`p1g19_exists_cover` covers `S² × S² × S²` and has `P1g10CChartsOne D (.N s j)` for every
one-node chart. -/
theorem p1g34_exists_cover (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      ∀ s j, P1g10CChartsOne D (.N s j) := by
  obtain ⟨nN, nC, D, hcov, -, -, -, -, hR⟩ := p1g19_exists_cover nT
  exact ⟨nN, nC, D, hcov, fun s j => p1g34_cChartsOne_N D s j (hR s j)⟩

end GWMemoir
