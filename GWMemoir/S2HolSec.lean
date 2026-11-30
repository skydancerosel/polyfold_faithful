import GWMemoir.S2HolBlk

/-!
# Small sections and the section maps `Φ`, `Ψ` at a holomorphic automorphism

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`sphere3`, `Q = S²`, at `u = id`, for `ex' = φ^*ex` with `φ` a holomorphic automorphism of `S²`.
As in `GWMemoir.LocAddBlkSec` and `GWMemoir.LocAddBlkSecRep`:

* `LbSmall`, `lbSmall_of_norm`, `lbSmall_hemi`, `lbSmall_hw`, `lbSmall_unit`, `lbSmall_bump`;
* **`lb_isCont_tau`**, **`lb_isCont_tauI`**: `τ ∘ η` and `τ⁻¹ ∘ η` are continuous;
* `lbPhi = lbSF lbcT`, `lbPsi = lbSF lbcTI`; **`lbPhi_rep`**, **`lbPsi_rep`**: for `x`
  representing a continuous small `η`, `Φ x` represents `τ ∘ η` and `Ψ x` represents `τ⁻¹ ∘ η`;
* `lbPhi_zero`, `lbPsi_zero`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Hol

section Sec


variable (Φ : HolAutS2)

/-! ## 1. Chart readings at a disc point -/

section Disc

variable (z : S2)

/-- `lbT` reads `τ ∘ η`. -/
lemma lbT_s2C (η : Section E2 sphere3) (x : E2)
    (hv : (mobL Φ).ex ⟨lbq z x, lbv z (x, s2C z η x)⟩ ∈ ncM_hemi (lbq z x)) :
    lbT z Φ (x, s2C z η x) = s2C z (fun y => lacTau (mobL Φ) y (η y)) x := by
  have e := lbT_eq Φ z (x, s2C z η x) hv
  rw [lbv_s2C] at e
  rw [e]
  rfl

/-- `lbTI` reads `τ⁻¹ ∘ η`. -/
lemma lbTI_s2C (η : Section E2 sphere3) (x : E2)
    (hw : Φ.φ (ncM_ex ⟨lbq z x, lbv z (x, s2C z η x)⟩) ∈
      ncM_hemi (Φ.φ (lbq z x))) :
    lbTI z Φ (x, s2C z η x) = s2C z (fun y => Φ.lbTauI y (η y)) x := by
  have e := lbTI_eq Φ z (x, s2C z η x) hw
  rw [lbv_s2C] at e
  rw [e]
  rfl

/-- On the good set `φ(ex(q, v))` lies in the hemisphere of `φ(q)`. -/
lemma lb_hw {xc : E2 × E2} (h : xc ∈ lbU Φ z) :
    Φ.φ (ncM_ex ⟨lbq z xc.1, lbv z xc⟩) ∈ ncM_hemi (Φ.φ (lbq z xc.1)) := by
  have h5 := h.2.2.2.2
  rw [lbY2_eq Φ, s2Inc_eq, ← mobAut_φ_coe Φ] at h5
  exact h5

end Disc

/-! ## 2. Small sections -/

section Small

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hD : DiscsInChartsAt Φ.φ A)

/-- The smallness bound. -/
def lbEs : ℝ := min (lbE0 Φ hD / 2) (lbE1 Φ hD)

lemma lbEs_pos : 0 < lbEs Φ hD := lt_min (by linarith [lbE0_pos Φ hD]) (lbE1_pos Φ hD)

/-- The radius of the ball. -/
def lbR : ℝ := lbEs Φ hD / (s2SupK A + 1)

lemma lbR_pos : 0 < lbR Φ hD :=
  div_pos (lbEs_pos Φ hD) (by linarith [s2SupK_nonneg A])

/-- **`η` is small**: `‖c̃_i(place p)‖ ≤ min(lbE0 / 2, lbE1)` on `KP`. -/
def LbSmall (η : Section E2 sphere3) : Prop :=
  ∀ i, ∀ p ∈ KP, ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ lbEs Φ hD

/-- **A section represented by `v` with `‖v‖ < lbR` is small.** -/
lemma lbSmall_of_norm {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {η : Section E2 sphere3} (hc : IsContSection ncMU η) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) (hv : ‖v‖ < lbR Φ hD) : LbSmall Φ hD η := by
  intro i p hp
  have hK := s2SupK_nonneg A
  have h1 : ‖v‖ * (s2SupK A + 1) < lbEs Φ hD := (lt_div_iff₀ (by linarith)).1 hv
  refine (s2_sup_bound hc hr i hp).trans ?_
  nlinarith [norm_nonneg v]

variable {Φ hD}

lemma LbSmall.mem {η : Section E2 sphere3} (h : LbSmall Φ hD η) (i : Fin A.nd) {p : ℝ × ℝ}
    (hp : p ∈ KP) :
    (sphere3.place (A.center i) (A.ε i) p,
      s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) ∈ lbU Φ (A.center i) :=
  lbE0_spec Φ hD hp ((h i p hp).trans ((min_le_left _ _).trans
    (by linarith [lbE0_pos Φ hD])))

lemma LbSmall.le_half {η : Section E2 sphere3} (h : LbSmall Φ hD η) (i : Fin A.nd)
    {p : ℝ × ℝ} (hp : p ∈ KP) :
    ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ lbE0 Φ hD / 2 :=
  (h i p hp).trans (min_le_left _ _)

/-- For a small `η`, `ex'(y, η y)` lies in the hemisphere of `y`. -/
lemma lbSmall_hemi {η : Section E2 sphere3} (h : LbSmall Φ hD η) (y : sphere3.S) :
    (mobL Φ).ex ⟨y, η y⟩ ∈ ncM_hemi y := by
  obtain ⟨i, p, hp, rfl⟩ := lb_cover A y
  have h1 := lb_hemi Φ (A.center i) (h.mem i (discD_sub_KP hp))
  rw [lbv_s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)] at h1
  exact h1

/-- For a small `η`, `φ(ex(y, η y))` lies in the hemisphere of `φ(y)`. -/
lemma lbSmall_hw {η : Section E2 sphere3} (h : LbSmall Φ hD η) (y : sphere3.S) :
    Φ.φ (ncM_ex ⟨y, η y⟩) ∈ ncM_hemi (Φ.φ y) := by
  obtain ⟨i, p, hp, rfl⟩ := lb_cover A y
  have h1 := lb_hw Φ (A.center i) (h.mem i (discD_sub_KP hp))
  rw [lbv_s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)] at h1
  exact h1

/-- For a small `η`, the transport at `τ_y(η y)` is invertible. -/
lemma lbSmall_unit {η : Section E2 sphere3} (h : LbSmall Φ hD η) (y : sphere3.S) :
    IsUnit (ncM_localAddition.transport jStd y (lacTau (mobL Φ) y (η y))) := by
  obtain ⟨i, p, hp, rfl⟩ := lb_cover A y
  have hm := h.mem i (discD_sub_KP hp)
  have hv := lb_hemi Φ (A.center i) hm
  have hG := hm.2.1
  rw [lbT_s2C Φ (A.center i) η (sphere3.place (A.center i) (A.ε i) p) hv] at hG
  exact isUnit_transport_of_s2Gam jStd (A.center i) (fun y => lacTau (mobL Φ) y (η y))
    (x := sphere3.place (A.center i) (A.ε i) p) hG.1 hG.2

/-- For a small `η`, the bump of length `lbEN` is `1` at `η y`. -/
lemma lbSmall_bump {η : Section E2 sphere3} (h : LbSmall Φ hD η) (y : sphere3.S) :
    ‖incD y (η y)‖ ≤ lbEN Φ hD / 2 := by
  obtain ⟨i, p, hp, rfl⟩ := lb_cover A y
  have h1 := lbE1_spec Φ hD (i := i) (discD_sub_KP hp) ((h i p (discD_sub_KP hp)).trans
    (min_le_right _ _))
  have e := fderiv_s2Inc_apply (A.center i)
    (sphere3.place (A.center i) (A.ε i) p,
      s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p))
  rw [lbv_s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)] at e
  change ‖fderiv ℝ (s2Inc (A.center i)) (sphere3.place (A.center i) (A.ε i) p)
    (s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p))‖ < _ at h1
  rw [e] at h1
  exact h1.le

end Small

/-! ## 3. Continuity -/

section Cont

/-- **`τ ∘ η` is continuous** where `ex'(y, η y)` lies in the hemisphere of `y` for all `y`. -/
theorem lb_isCont_tau {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    (hv : ∀ y, (mobL Φ).ex ⟨y, η y⟩ ∈ ncM_hemi y) :
    IsContSection ncMU (fun y => lacTau (mobL Φ) y (η y)) := by
  refine lb_isCont_of_chart hc (lacTau (mobL Φ)) (fun z => lbT z Φ) (fun x y hy => ?_)
    fun x => ?_
  · rw [lbT_eq Φ x (extChartAt 𝓘(ℝ, E2) x y, tangentCoordChange 𝓘(ℝ, E2) y x y (η y))
      (lb_chart_pt η x y hy (fun q v => (mobL Φ).ex ⟨q, v⟩ ∈ ncM_hemi q)
      (hv y))]
    exact lb_chart_pt η x y hy (fun q v => tangentCoordChange 𝓘(ℝ, E2) q x q
      (lacTau (mobL Φ) q v) = tangentCoordChange 𝓘(ℝ, E2) y x y (lacTau (mobL Φ) y (η y)))
      rfl
  · refine (contDiffAt_lbT Φ x (xc := (extChartAt 𝓘(ℝ, E2) x x,
      tangentCoordChange 𝓘(ℝ, E2) x x x (η x))) ?_).continuousAt
    rw [lbY_eq Φ, s2Inc_eq]
    exact lb_chart_pt η x x (mem_extChartAt_source x)
      (fun q v => (mobL Φ).ex ⟨q, v⟩ ∈ ncM_hemi q) (hv x)

/-- `τ⁻¹ ∘ η` is continuous where `φ(ex(y, η y))` lies in the hemisphere of `φ(y)`. -/
theorem lb_isCont_tauI {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    (hw : ∀ y, Φ.φ (ncM_ex ⟨y, η y⟩) ∈ ncM_hemi (Φ.φ y)) :
    IsContSection ncMU (fun y => Φ.lbTauI y (η y)) := by
  refine lb_isCont_of_chart hc Φ.lbTauI (fun z => lbTI z Φ) (fun x y hy => ?_)
    fun x => ?_
  · rw [lbTI_eq Φ x (extChartAt 𝓘(ℝ, E2) x y, tangentCoordChange 𝓘(ℝ, E2) y x y (η y))
      (lb_chart_pt η x y hy
      (fun q v => Φ.φ (ncM_ex ⟨q, v⟩) ∈ ncM_hemi (Φ.φ q)) (hw y))]
    exact lb_chart_pt η x y hy (fun q v => tangentCoordChange 𝓘(ℝ, E2) q x q
      (Φ.lbTauI q v) = tangentCoordChange 𝓘(ℝ, E2) y x y (Φ.lbTauI y (η y)))
      rfl
  · refine (contDiffAt_lbTI Φ x (xc := (extChartAt 𝓘(ℝ, E2) x x,
      tangentCoordChange 𝓘(ℝ, E2) x x x (η x))) ?_).continuousAt
    rw [lbY2_eq Φ, s2Inc_eq, ← mobAut_φ_coe Φ]
    exact lb_chart_pt η x x (mem_extChartAt_source x)
      (fun q v => Φ.φ (ncM_ex ⟨q, v⟩) ∈ ncM_hemi (Φ.φ q)) (hw x)

end Cont

end Sec

section SecRep


variable (Φ : HolAutS2) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hD : DiscsInChartsAt Φ.φ A) (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `Φ = lbSF lbcT`. -/
abbrev lbPhi : (s2SecSc hA δ h0 hmono) 0 → (s2SecSc hA δ h0 hmono) 0 :=
  lbSF hA G δ h0 hmono (lbcT Φ hD)

/-- `Ψ = lbSF lbcTI`. -/
abbrev lbPsi : (s2SecSc hA δ h0 hmono) 0 → (s2SecSc hA δ h0 hmono) 0 :=
  lbSF hA G δ h0 hmono (lbcTI Φ hD)

variable {Φ hD hA G δ h0 hmono}

/-- The section blocks of `lbcT` represent `τ ∘ η` for a small `η`. -/
lemma lbSB_T_rep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hs : LbSmall Φ hD η) :
    IsRep (fun y => lacTau (mobL Φ) y (η y)) (lbSB hA G δ h0 hmono (lbcT Φ hD) 0 v) := by
  refine lb_isRep_SB (lbcT Φ hD) (fun y v => lacTau (mobL Φ) y v) hr fun i p hp k => ?_
  obtain ⟨h1, h2⟩ := lb_s2pt_cv i η hp
  have hp' := closedDisc_sub_KP hp
  have hm := hs.mem i hp'
  have hcut : s2cut (lbE0 Φ hD) (Sum.elim (fun m => s2aPt m p) fun j => cU A i j η p) = 1 :=
    s2cut_eq_one (lbE0_pos Φ hD) (by rw [h1]; exact hp) (by rw [h2]; exact hs.le_half i hp')
  have hxc : s2xc (A.center i) (A.ε i) (Sum.elim (fun m => s2aPt m p) fun j => cU A i j η p) =
      (sphere3.place (A.center i) (A.ε i) p,
        s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) := by
    change (sphere3.place (A.center i) (A.ε i) (s2pt _), s2cv _) = _
    rw [h1, h2]
  change s2cut (lbE0 Φ hD) (Sum.elim (fun m => s2aPt m p) fun j => cU A i j η p) *
    crd k (lbT (A.center i) Φ (s2xc (A.center i) (A.ε i)
      (Sum.elim (fun m => s2aPt m p) fun j => cU A i j η p))) = _
  have hv := lb_hemi Φ (A.center i) hm
  have e := lbT_s2C Φ (A.center i) η (sphere3.place (A.center i) (A.ε i) p) hv
  rw [hcut, one_mul, hxc, e]

/-- The section blocks of `lbcTI` represent `τ⁻¹ ∘ η` for a small `η`. -/
lemma lbSB_TI_rep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hs : LbSmall Φ hD η) :
    IsRep (fun y => Φ.lbTauI y (η y)) (lbSB hA G δ h0 hmono (lbcTI Φ hD) 0 v) := by
  refine lb_isRep_SB (lbcTI Φ hD) (fun y v => Φ.lbTauI y v) hr fun i p hp k => ?_
  obtain ⟨h1, h2⟩ := lb_s2pt_cv i η hp
  have hp' := closedDisc_sub_KP hp
  have hm := hs.mem i hp'
  have hcut : s2cut (lbE0 Φ hD) (Sum.elim (fun m => s2aPt m p) fun j => cU A i j η p) = 1 :=
    s2cut_eq_one (lbE0_pos Φ hD) (by rw [h1]; exact hp) (by rw [h2]; exact hs.le_half i hp')
  have hxc : s2xc (A.center i) (A.ε i) (Sum.elim (fun m => s2aPt m p) fun j => cU A i j η p) =
      (sphere3.place (A.center i) (A.ε i) p,
        s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) := by
    change (sphere3.place (A.center i) (A.ε i) (s2pt _), s2cv _) = _
    rw [h1, h2]
  change s2cut (lbE0 Φ hD) (Sum.elim (fun m => s2aPt m p) fun j => cU A i j η p) *
    crd k (lbTI (A.center i) Φ (s2xc (A.center i) (A.ε i)
      (Sum.elim (fun m => s2aPt m p) fun j => cU A i j η p))) = _
  have hw := lb_hw Φ (A.center i) hm
  have e := lbTI_s2C Φ (A.center i) η (sphere3.place (A.center i) (A.ε i) p) hw
  rw [hcut, one_mul, hxc, e]

/-- **`Φ x` represents `τ ∘ η`** for `x` representing a continuous small `η`. -/
theorem lbPhi_rep {x : (s2SecSc hA δ h0 hmono) 0} {η : Section E2 sphere3}
    (hc : IsContSection ncMU η) (hr : IsRep η x.1) (hs : LbSmall Φ hD η) :
    IsRep (fun y => lacTau (mobL Φ) y (η y)) (lbPhi Φ hD hA G δ h0 hmono x).1 :=
  lbSF_rep _ (lb_isCont_tau Φ hc (lbSmall_hemi hs)) (lbSB_T_rep hr hs)

/-- **`Ψ x` represents `τ⁻¹ ∘ η`** for `x` representing a continuous small `η`. -/
theorem lbPsi_rep {x : (s2SecSc hA δ h0 hmono) 0} {η : Section E2 sphere3}
    (hc : IsContSection ncMU η) (hr : IsRep η x.1) (hs : LbSmall Φ hD η) :
    IsRep (fun y => Φ.lbTauI y (η y)) (lbPsi Φ hD hA G δ h0 hmono x).1 :=
  lbSF_rep _ (lb_isCont_tauI Φ hc (lbSmall_hw hs)) (lbSB_TI_rep hr hs)

lemma lbSmall_zero : LbSmall Φ hD (0 : Section E2 sphere3) := by
  intro i p _
  have e : s2C (A.center i) (0 : Section E2 sphere3) (sphere3.place (A.center i) (A.ε i) p) = 0 :=
    map_zero _
  rw [e, norm_zero]
  exact (lbEs_pos Φ hD).le

lemma lbTauI_zero (q : S2) : Φ.lbTauI q 0 = 0 := by
  have e1 : ncM_ex ⟨q, (0 : E2)⟩ = q := ncM_ex_zero q
  have e2 : ncM_exInv (Φ.φ q) (Φ.φ q) = 0 := by
    have e3 : ncM_ex ⟨Φ.φ q, (0 : E2)⟩ = Φ.φ q := ncM_ex_zero _
    have := ncM_exInv_ex (Φ.φ q) 0
    rwa [e3] at this
  unfold HolAutS2.lbTauI
  rw [e1, e2, map_zero]

variable (Φ hD hA G δ h0 hmono)

lemma lbPhi_zero : lbPhi Φ hD hA G δ h0 hmono 0 = 0 := by
  have h := lbPhi_rep (x := (0 : (s2SecSc hA δ h0 hmono) 0)) (hD := hD) (G := G)
    (isContSection_zero (u := ncMU)) isRep_zero lbSmall_zero
  have e : (fun y => lacTau (mobL Φ) y ((0 : Section E2 sphere3) y)) = 0 :=
    funext fun y => lacTau_zero (mobL Φ) y
  have h' : IsRep (0 : Section E2 sphere3) (lbPhi Φ hD hA G δ h0 hmono 0).1 := by
    exact e ▸ h
  exact Subtype.ext (secRep_unique h' isRep_zero)

lemma lbPsi_zero : lbPsi Φ hD hA G δ h0 hmono 0 = 0 := by
  have h := lbPsi_rep (x := (0 : (s2SecSc hA δ h0 hmono) 0)) (hD := hD) (G := G)
    (isContSection_zero (u := ncMU)) isRep_zero lbSmall_zero
  have e : (fun y => Φ.lbTauI y ((0 : Section E2 sphere3) y)) = 0 :=
    funext fun y => lbTauI_zero (Φ := Φ) y
  have h' : IsRep (0 : Section E2 sphere3) (lbPsi Φ hD hA G δ h0 hmono 0).1 := by
    exact e ▸ h
  exact Subtype.ext (secRep_unique h' isRep_zero)

end SecRep

end S2Hol

end GWMemoir
