import GWMemoir.LocAddBlkSec

/-!
# The section maps `Φ` and `Ψ` represent `τ ∘ η` and `τ⁻¹ ∘ η`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`sphere3`, `Q = S²`, at `u = id`, for `ex' = φ_l^*ex`.  `Φ = lbSF lbcT` and `Ψ = lbSF lbcTI`
(the section blocks of the chart readings of `τ`, `τ⁻¹`, cut off at `lbE0`, followed by the
projection onto the section space).

* **`lbPhi_rep`**: if `x` represents a continuous small `η`, `Φ x` represents `τ ∘ η`;
* **`lbPsi_rep`**: if `x` represents a continuous small `η`, `Ψ x` represents `τ⁻¹ ∘ η`;
* `lbPhi_zero`, `lbPsi_zero`: `Φ 0 = 0`, `Ψ 0 = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {l : ℝ} (hl : 0 < l) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hD : DiscsInChartsAt (mobAut hl).φ A) (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `Φ = lbSF lbcT`. -/
abbrev lbPhi : (s2SecSc hA δ h0 hmono) 0 → (s2SecSc hA δ h0 hmono) 0 :=
  lbSF hA G δ h0 hmono (lbcT hl hD)

/-- `Ψ = lbSF lbcTI`. -/
abbrev lbPsi : (s2SecSc hA δ h0 hmono) 0 → (s2SecSc hA δ h0 hmono) 0 :=
  lbSF hA G δ h0 hmono (lbcTI hl hD)

lemma lb_matching (ζ : Section E2 sphere3) : IsMatchingSection sphere3 ζ :=
  fun _ _ h => absurd h (Set.notMem_empty _)

variable {hl hD hA G δ h0 hmono}

/-- If the section blocks represent a continuous section, so does `lbSF`. -/
lemma lbSF_rep (g : LbCoef A (Fin (Module.finrank ℝ E2))) {x : (s2SecSc hA δ h0 hmono) 0}
    {ζ : Section E2 sphere3} (hc : IsContSection ncMU ζ)
    (hr : IsRep ζ (lbSB hA G δ h0 hmono g 0 x.1)) : IsRep ζ (lbSF hA G δ h0 hmono g x).1 := by
  have key : ∀ w, IsRep ζ w → w ∈ sectionSpace A δ h0 hmono := fun w hw => by
    rw [s2_sectionSpace_eq A δ h0 hmono]; exact ⟨ζ, hc, lb_matching ζ, hw⟩
  have hm := key _ hr
  change IsRep ζ (lbPr hA δ h0 hmono 0 (lbSB hA G δ h0 hmono g 0 x.1))
  rw [lbPr_fix hA δ h0 hmono hm]
  exact hr

/-- The section blocks of `lbcT` represent `τ ∘ η` for a small `η`. -/
lemma lbSB_T_rep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hs : LbSmall hl hD η) :
    IsRep (fun y => lacTau (mobL hl) y (η y)) (lbSB hA G δ h0 hmono (lbcT hl hD) 0 v) := by
  refine lb_isRep_SB (lbcT hl hD) (fun y v => lacTau (mobL hl) y v) hr fun i p hp k => ?_
  obtain ⟨h1, h2⟩ := lb_s2pt_cv i η hp
  have hp' := closedDisc_sub_KP hp
  have hm := hs.mem i hp'
  have hcut : s2cut (lbE0 hl hD) (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p) = 1 :=
    s2cut_eq_one (lbE0_pos hl hD) (by rw [h1]; exact hp) (by rw [h2]; exact hs.le_half i hp')
  have hxc : s2xc (A.center i) (A.ε i) (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p) =
      (sphere3.place (A.center i) (A.ε i) p,
        s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) := by
    change (sphere3.place (A.center i) (A.ε i) (s2pt _), s2cv _) = _
    rw [h1, h2]
  change s2cut (lbE0 hl hD) (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p) *
    crd k (lbT (A.center i) l (s2xc (A.center i) (A.ε i)
      (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p))) = _
  have hv := lb_hemi hl (A.center i) hm
  have e := lbT_s2C hl (A.center i) η (sphere3.place (A.center i) (A.ε i) p) hv
  rw [hcut, one_mul, hxc, e]

/-- The section blocks of `lbcTI` represent `τ⁻¹ ∘ η` for a small `η`. -/
lemma lbSB_TI_rep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hs : LbSmall hl hD η) :
    IsRep (fun y => (mobAut hl).lbTauI y (η y)) (lbSB hA G δ h0 hmono (lbcTI hl hD) 0 v) := by
  refine lb_isRep_SB (lbcTI hl hD) (fun y v => (mobAut hl).lbTauI y v) hr fun i p hp k => ?_
  obtain ⟨h1, h2⟩ := lb_s2pt_cv i η hp
  have hp' := closedDisc_sub_KP hp
  have hm := hs.mem i hp'
  have hcut : s2cut (lbE0 hl hD) (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p) = 1 :=
    s2cut_eq_one (lbE0_pos hl hD) (by rw [h1]; exact hp) (by rw [h2]; exact hs.le_half i hp')
  have hxc : s2xc (A.center i) (A.ε i) (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p) =
      (sphere3.place (A.center i) (A.ε i) p,
        s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) := by
    change (sphere3.place (A.center i) (A.ε i) (s2pt _), s2cv _) = _
    rw [h1, h2]
  change s2cut (lbE0 hl hD) (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p) *
    crd k (lbTI (A.center i) l (s2xc (A.center i) (A.ε i)
      (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p))) = _
  have hw := lb_hw hl (A.center i) hm
  have e := lbTI_s2C hl (A.center i) η (sphere3.place (A.center i) (A.ε i) p) hw
  rw [hcut, one_mul, hxc, e]

/-- **`Φ x` represents `τ ∘ η`** for `x` representing a continuous small `η`. -/
theorem lbPhi_rep {x : (s2SecSc hA δ h0 hmono) 0} {η : Section E2 sphere3}
    (hc : IsContSection ncMU η) (hr : IsRep η x.1) (hs : LbSmall hl hD η) :
    IsRep (fun y => lacTau (mobL hl) y (η y)) (lbPhi hl hD hA G δ h0 hmono x).1 :=
  lbSF_rep _ (lb_isCont_tau hl hc (lbSmall_hemi hs)) (lbSB_T_rep hr hs)

/-- **`Ψ x` represents `τ⁻¹ ∘ η`** for `x` representing a continuous small `η`. -/
theorem lbPsi_rep {x : (s2SecSc hA δ h0 hmono) 0} {η : Section E2 sphere3}
    (hc : IsContSection ncMU η) (hr : IsRep η x.1) (hs : LbSmall hl hD η) :
    IsRep (fun y => (mobAut hl).lbTauI y (η y)) (lbPsi hl hD hA G δ h0 hmono x).1 :=
  lbSF_rep _ (lb_isCont_tauI hl hc (lbSmall_hw hs)) (lbSB_TI_rep hr hs)

lemma lbSmall_zero : LbSmall hl hD (0 : Section E2 sphere3) := by
  intro i p _
  have e : s2C (A.center i) (0 : Section E2 sphere3) (sphere3.place (A.center i) (A.ε i) p) = 0 :=
    map_zero _
  rw [e, norm_zero]
  exact (lbEs_pos hl hD).le

lemma lbTauI_zero (q : S2) : (mobAut hl).lbTauI q 0 = 0 := by
  have e1 : ncM_ex ⟨q, (0 : E2)⟩ = q := ncM_ex_zero q
  have e2 : ncM_exInv ((mobAut hl).φ q) ((mobAut hl).φ q) = 0 := by
    have e3 : ncM_ex ⟨(mobAut hl).φ q, (0 : E2)⟩ = (mobAut hl).φ q := ncM_ex_zero _
    have := ncM_exInv_ex ((mobAut hl).φ q) 0
    rwa [e3] at this
  unfold HolAutS2.lbTauI
  rw [e1, e2, map_zero]

variable (hl hD hA G δ h0 hmono)

lemma lbPhi_zero : lbPhi hl hD hA G δ h0 hmono 0 = 0 := by
  have h := lbPhi_rep (x := (0 : (s2SecSc hA δ h0 hmono) 0)) (hD := hD) (G := G)
    (isContSection_zero (u := ncMU)) isRep_zero lbSmall_zero
  have e : (fun y => lacTau (mobL hl) y ((0 : Section E2 sphere3) y)) = 0 :=
    funext fun y => lacTau_zero (mobL hl) y
  have h' : IsRep (0 : Section E2 sphere3) (lbPhi hl hD hA G δ h0 hmono 0).1 := by
    exact e ▸ h
  exact Subtype.ext (secRep_unique h' isRep_zero)

lemma lbPsi_zero : lbPsi hl hD hA G δ h0 hmono 0 = 0 := by
  have h := lbPsi_rep (x := (0 : (s2SecSc hA δ h0 hmono) 0)) (hD := hD) (G := G)
    (isContSection_zero (u := ncMU)) isRep_zero lbSmall_zero
  have e : (fun y => (mobAut hl).lbTauI y ((0 : Section E2 sphere3) y)) = 0 :=
    funext fun y => lbTauI_zero (hl := hl) y
  have h' : IsRep (0 : Section E2 sphere3) (lbPsi hl hD hA G δ h0 hmono 0).1 := by
    exact e ▸ h
  exact Subtype.ext (secRep_unique h' isRep_zero)

end GWMemoir
