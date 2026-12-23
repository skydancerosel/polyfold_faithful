import GWMemoir.P1Hy1
import GWMemoir.P1TSmInv4

/-!
# Charts at twisted triple points with a fitting tree chart: existence for all small radii

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Theorem 3.13: small good
data) and Theorem 1.12, for the charts `p1hgUnif` of `GWMemoir.P1Hg4`.

* `P1hgRad.mono_t`, **`p1hy_ok_mono`**: the radius conditions pass to smaller radii of the
  sections, of the gluing parameter and of the modulus; `P1hyFit.mono`: so does the fit;
* `p1hy_fit_of`: the fit from the radii;
* **`p1hy_exists_fit`**: there is one tree chart such that, at every twisted centre with the areas
  of the class `[ℙ¹]` and at every modulus `κ₀ ∈ Λ_l`, the conditions on the radii and the fit hold
  together for all small radii, and the centre is the given one up to an automorphism of the nodal
  domain.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

/-- The data with smaller radii. -/
@[reducible] def p1hyDat (D : P1hgDat) {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    P1hgDat := { D with r := r, pos := hr, s := s, spos := hs, t := t, tpos := ht }

section Mono

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

/-- **The radius conditions pass to a smaller disc of moduli.** -/
theorem P1hgRad.mono_t {D : P1hgDat} {κ e ε : ℝ} (h : P1hgRad hA δ h0 hmono hD D κ e ε) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ D.t) :
    P1hgRad hA δ h0 hmono hD { D with t := t, tpos := ht } κ e ε where
  rad := h.rad
  wt := h.wt
  cls_main := h.cls_main
  cls_ghost := h.cls_ghost
  inj := h.inj
  len := h.len
  flat := h.flat
  thin := h.thin
  κpos := h.κpos
  κle := h.κle
  mod := h.mod
  clo0 := h.clo0
  clo := h.clo
  εpos := h.εpos
  far := h.far
  sig := h.sig
  sep0 := h.sep0
  sep a a' ha0 ha ha0' ha' k hk k' hk' :=
    h.sep a a' ha0 ha ha0' ha' k (ball_subset_ball ht' hk) k' (ball_subset_ball ht' hk')
  lam k hk := h.lam k (ball_subset_ball ht' hk)

/-- **The radius conditions pass to all smaller radii.** -/
theorem p1hy_ok_mono {D : P1hgDat} (h : P1hgOK hA δ h0 hmono hD D) {r s t : ℝ} (hr : 0 < r)
    (hs : 0 < s) (ht : 0 < t) (hr' : r ≤ D.r) (hs' : s ≤ D.s) (ht' : t ≤ D.t) :
    P1hgOK hA δ h0 hmono hD (p1hyDat D hr hs ht) := by
  obtain ⟨κ, e, ε, h⟩ := h
  exact ⟨κ, e, ε, (h.mono hr hs hr' hs').mono_t ht ht'⟩

end Mono

/-- The fit passes to all smaller radii. -/
theorem P1hyFit.mono {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D) {r s t : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hr' : r ≤ D.r) (ht' : t ≤ D.t) :
    P1hyFit C (p1hyDat D hr hs ht) where
  hL := F.hL
  hs0 := F.hs0
  hs := F.hs
  hrR := hr'.trans F.hrR
  hrz := hr'.trans F.hrz
  ht := ht'.trans F.ht

/-- **Charts at every twisted triple point with a fitting tree chart, for all small radii.** One
tree chart `C` serves every twist `T` with the areas of the class `[ℙ¹]`, every `l` and every modulus
`κ₀ ∈ Λ_l`. -/
theorem p1hy_exists_fit :
    ∃ C : NTChart sphTree2 ntCentre2, P1NBLe C ∧ P1TripObjE0 C ∧ P1TripEc C ∧
      (∀ j, (ntA2 C).s0 j = 1) ∧ NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      (∃ e : C.s = 2, C.σ = p1trcSig ∘ Fin.cast e) ∧
      ∀ (T : P1hdTw twoSpheres) {l κ₀ : ℂ} (hl : P1TripLam l κ₀),
        twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA →
        twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0 → ∀ {b : ℝ}, 0 < b →
        ∃ (D : P1hgDat) (f : (p1TripDom0F l κ₀ hl).Iso (p1TripDom0F l κ₀ hl)),
          D.l = l ∧ D.κ₀ = κ₀ ∧ D.r ≤ b ∧ D.s ≤ b ∧ D.t ≤ b ∧
          (∀ y : S22, p1hfV D.A y = p1hfV T (f.φ y)) ∧
          ∀ {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t), r ≤ D.r → s ≤ D.s → t ≤ D.t →
            P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1hyDat D hr hs ht) ∧
              P1hyFit C (p1hyDat D hr hs ht) := by
  obtain ⟨C, h1, hN, hL, -, hδ, hσ, hle, hiff, -, -⟩ := p1nb_D123
  have hs0 : ∀ o, C.A.s0 o = 1 := fun o => h1 o
  refine ⟨C, hle, fun v hv => ((hiff v).1 hv).2, fun v hv hη => (hiff v).2 ⟨hv, hη⟩, h1, hN, hL,
    hδ, hσ, fun T {l κ₀} hl hm hg {b} hb => ?_⟩
  have hR := ntIdxRad_pos C ntNodeDiscs_centre2
  have hz := p1bzRad_pos C hL hs0
  obtain ⟨D, f, hO, hDl, hDk, hr, hs, hV⟩ := p1hg_exists_chart_at (p1nb_isStdNeck C) C.δ C.h0
    C.hmono (p1nb_dense C) (fun j => (h1 j).ge) C.hδ0 (C.hδ 0) T hl hm hg
    (lt_min hb (lt_min hR hz))
  have ht0 : 0 < min D.t (min 1 b) := lt_min D.tpos (lt_min one_pos hb)
  have hF : P1hyFit C (p1hyDat D D.pos D.spos ht0) :=
    ⟨hL, hs0, hσ.1, hr.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hr.trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_left _ _)⟩
  refine ⟨p1hyDat D D.pos D.spos ht0, f, hDl, hDk, hr.trans (min_le_left _ _),
    hs.trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _), hV,
    fun hr0 hs0' ht0' hr' hs' ht' => ⟨?_, hF.mono hr0 hs0' ht0' hr' ht'⟩⟩
  exact p1hy_ok_mono hO hr0 hs0' ht0' hr' hs' (ht'.trans (min_le_left _ _))

end GWMemoir
