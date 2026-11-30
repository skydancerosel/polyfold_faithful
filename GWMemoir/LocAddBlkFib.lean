import GWMemoir.LocAddBlkInv

/-!
# The multiplier represents `Γ̃` and preserves the fibre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`sphere3`, `Q = S²`, at `u = id`.  For a section `η` let `Γ̃_y = Γ(y, ρ(|η y|) η y)`
(`lbGt`), with `ρ` the bump of length `lbEN` applied to the length of `η y` in `ℝ³`.

* `lb_disc_Gt`: on every closed disc `M_i` reads `Γ̃`;
* `lb_hemi_Gt`, `lbGt_comm`: `ex'(y, ρ η y)` lies in the hemisphere of `y`, so `Γ̃_y` commutes
  with `J(y)`;
* **`lb_isFormRep_N`**, `lb_isFormRep_N'`: for `v` representing `η`, `N(v)` and `N'(v)` map the
  representative of `ξ` to those of `Γ̃ ∘ ξ` and `Γ̃⁻¹ ∘ ξ`;
* **`lbN_fibreSpace`**, `lbN'_fibreSpace`: for `v` in the section space both preserve the fibre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {l : ℝ} (hl : 0 < l) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hD : DiscsInChartsAt (mobAut hl).φ A)

/-- Every point lies in the core of a disc. -/
lemma lb_cover (A : SectionAtlas (E := E2) sphere3 ncMU) (y : sphere3.S) :
    ∃ i, ∃ p ∈ discD, y = sphere3.discPt (A.center i) (A.ε i) p := by
  rcases A.cover y with ⟨j, q, hq, hyq⟩ | ⟨j, -⟩
  · exact ⟨j, q, mem_discD_of_core hq, hyq⟩
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j

/-- `Γ̃_y = Γ(y, ρ(|η y|) η y)`. -/
def lbGt (η : Section E2 sphere3) (y : sphere3.S) : E2 →L[ℝ] E2 :=
  lacGam (mobL hl) jStd y (lbBump (lbEN hl hD) (incD y (η y)) • η y)

lemma lbMf_disc (i : Fin A.nd) (η : Section E2 sphere3) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    lbMf hl hD i (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p) =
      lbG hl (A.center i) (sphere3.place (A.center i) (A.ε i) p,
        lbS (lbEN hl hD) (A.center i) (sphere3.place (A.center i) (A.ε i) p,
          s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p))) := by
  obtain ⟨h1, h2⟩ := lb_s2pt_cv i η hp
  simp only [lbMf, lbMt, h1, h2, chiP_eq_one hp, one_smul, add_sub_cancel]

variable {hl} in
lemma lbv_disc (z : S2) (ε ε₀ : ℝ) (η : Section E2 sphere3) (p : ℝ × ℝ) :
    lbv z (sphere3.place z ε p, lbS ε₀ z (sphere3.place z ε p, s2C z η (sphere3.place z ε p))) =
      lbBump ε₀ (incD (sphere3.discPt z ε p) (η (sphere3.discPt z ε p))) •
        η (sphere3.discPt z ε p) := by
  have e := lbv_lbS z ε₀ (sphere3.place z ε p, s2C z η (sphere3.place z ε p))
  have hv : lbv z (sphere3.place z ε p, s2C z η (sphere3.place z ε p)) =
      η (sphere3.discPt z ε p) := s2C_tcc z η _
  rw [hv] at e
  exact e

/-- **On every closed disc `M_i` reads `Γ̃`.** -/
theorem lb_disc_Gt (i : Fin A.nd) (η : Section E2 sphere3) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p) (A.center i)
        (sphere3.discPt (A.center i) (A.ε i) p)
        (lbGt hl hD η (sphere3.discPt (A.center i) (A.ε i) p) w) =
      lbMf hl hD i (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p)
        (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p) (A.center i)
          (sphere3.discPt (A.center i) (A.ε i) p) w) := by
  rw [lbMf_disc hl hD i η hp]
  have h := lbG_tcc hl (A.center i) (lbS_mem_lbU hl hD (closedDisc_sub_KP hp)
    (s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p))) w
  rw [lbv_disc (A.center i) (A.ε i) (lbEN hl hD) η p] at h
  have e1 : lbq (A.center i) (sphere3.place (A.center i) (A.ε i) p,
      lbS (lbEN hl hD) (A.center i) (sphere3.place (A.center i) (A.ε i) p,
        s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p))).1 =
      sphere3.discPt (A.center i) (A.ε i) p := rfl
  simp only [e1] at h
  rw [lbGt]
  set_option maxRecDepth 20000 in exact h.symm

/-- `ex'(y, ρ η y)` lies in the hemisphere of `y`. -/
lemma lb_hemi_Gt (η : Section E2 sphere3) (y : sphere3.S) :
    (mobL hl).ex ⟨y, lbBump (lbEN hl hD) (incD y (η y)) • η y⟩ ∈ ncM_hemi y := by
  obtain ⟨i, p, hp, rfl⟩ := lb_cover A y
  have h := lb_hemi hl (A.center i) (lbS_mem_lbU hl hD (discD_sub_KP hp)
    (s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)))
  rw [lbv_disc (A.center i) (A.ε i) (lbEN hl hD) η p] at h
  exact h

lemma lbGt_comm (η : Section E2 sphere3) (y : sphere3.S) :
    (jStd.J y).comp (lbGt hl hD η y) = (lbGt hl hD η y).comp (jStd.J y) :=
  lacGam_comm_J (mobL hl) (lb_hemi_Gt hl hD η y)

lemma lbGt_comm' (η : Section E2 sphere3) (y : sphere3.S) :
    (jStd.J y).comp (Ring.inverse (lbGt hl hD η y)) =
      (Ring.inverse (lbGt hl hD η y)).comp (jStd.J y) :=
  inverse_comm (lbGt_comm hl hD η y)

/-- On every closed disc `M_i⁻¹` reads `Γ̃⁻¹`. -/
theorem lb_disc_Gt' (i : Fin A.nd) (η : Section E2 sphere3) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p) (A.center i)
        (sphere3.discPt (A.center i) (A.ε i) p)
        (Ring.inverse (lbGt hl hD η (sphere3.discPt (A.center i) (A.ε i) p)) w) =
      Ring.inverse (lbMf hl hD i (Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p))
        (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p) (A.center i)
          (sphere3.discPt (A.center i) (A.ε i) p) w) := by
  have hy : sphere3.discPt (A.center i) (A.ε i) p ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source :=
    discPt_mem_source sphere3_chartsOnto _ _ _
  set y := sphere3.discPt (A.center i) (A.ε i) p
  set Y := Sum.elim (fun m => s2aPt m p) fun l => cU A i l η p
  set T : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) y (A.center i) y
  have hT : IsUnit T := (s2TccUnit (A.center i) y hy).isUnit
  have hc : T * lbGt hl hD η y = lbMf hl hD i Y * T := by
    ext1 w
    set_option maxRecDepth 20000 in exact lb_disc_Gt hl hD i η hp w
  have h := lb_inv_conj hT (isUnit_lbMf hl hD i Y) hc
  exact congrArg (fun L : E2 →L[ℝ] E2 => L w) h

/-- Composition with maps commuting with `J` preserves the anti-linear forms. -/
lemma lb_anti {Γ : sphere3.S → E2 →L[ℝ] E2}
    (hΓ : ∀ y, (jStd.J y).comp (Γ y) = (Γ y).comp (jStd.J y)) {ξ : Form E2 sphere3}
    (hξ : IsAntiOff jStd sphere3 ncMU ξ) :
    IsAntiOff jStd sphere3 ncMU (fun y => (Γ y).comp (ξ y)) := by
  intro x hx
  have h : (jStd.J x).comp (ξ x) = -((ξ x).comp (sphere3.j.J x)) := hξ x hx
  change (jStd.J x).comp ((Γ x).comp (ξ x)) = -(((Γ x).comp (ξ x)).comp (sphere3.j.J x))
  rw [← ContinuousLinearMap.comp_assoc, hΓ x, ContinuousLinearMap.comp_assoc, h,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc]

variable (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- A continuous linear map preserving `formsSub` preserves the fibre. -/
lemma lb_fib_pres (T : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0)
    (h : ∀ w ∈ formsSub jStd A δ h0 hmono, T w ∈ formsSub jStd A δ h0 hmono)
    {w : (fibreBlocks A δ h0 hmono) 0} (hw : w ∈ fibreSpace jStd A δ h0 hmono) :
    T w ∈ fibreSpace jStd A δ h0 hmono := by
  have hle : formsSub jStd A δ h0 hmono ≤
      (fibreSpace jStd A δ h0 hmono).comap (T : _ →ₗ[ℝ] (fibreBlocks A δ h0 hmono) 0) := by
    intro w hw
    change T w ∈ fibreSpace jStd A δ h0 hmono
    exact formsSub_le jStd A δ h0 hmono (h w hw)
  have hcl := (isClosed_fibreSpace jStd A δ h0 hmono).preimage T.continuous
  have := Submodule.topologicalClosure_minimal _ hle hcl hw
  exact this

variable {hA G δ h0 hmono}

set_option maxRecDepth 20000 in
/-- **`N(v)` maps the representative of `ξ` to that of `Γ̃ ∘ ξ`.** -/
theorem lb_isFormRep_N {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    {ξ' : Form E2 sphere3} {ξ : (fibreBlocks A δ h0 hmono) 0} (hξ : IsFormRep ξ' ξ) :
    IsFormRep (fun y => (lbGt hl hD η y).comp (ξ' y))
      (lbFB hA G δ h0 hmono (lbcN hl hD) 0 v ξ) :=
  lb_isFormRep_FB (lbcN hl hD) hr (lbMf hl hD) (fun _ _ _ _ => rfl) (lbGt hl hD η)
    (fun i _ hp w => lb_disc_Gt hl hD i η hp w) hξ

set_option maxRecDepth 20000 in
/-- `N'(v)` maps the representative of `ξ` to that of `Γ̃⁻¹ ∘ ξ`. -/
theorem lb_isFormRep_N' {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    {ξ' : Form E2 sphere3} {ξ : (fibreBlocks A δ h0 hmono) 0} (hξ : IsFormRep ξ' ξ) :
    IsFormRep (fun y => (Ring.inverse (lbGt hl hD η y)).comp (ξ' y))
      (lbFB hA G δ h0 hmono (lbcN' hl hD) 0 v ξ) :=
  lb_isFormRep_FB (lbcN' hl hD) hr (fun i y => Ring.inverse (lbMf hl hD i y))
    (fun _ _ _ _ => rfl) (fun y => Ring.inverse (lbGt hl hD η y))
    (fun i _ hp w => lb_disc_Gt' hl hD i η hp w) hξ

variable (hA G δ h0 hmono)

/-- **For `v` in the section space `N(v)` preserves the fibre.** -/
theorem lbN_fibreSpace {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    {w : (fibreBlocks A δ h0 hmono) 0} (hw : w ∈ fibreSpace jStd A δ h0 hmono) :
    lbFB hA G δ h0 hmono (lbcN hl hD) 0 v w ∈ fibreSpace jStd A δ h0 hmono := by
  rw [s2_sectionSpace_eq A δ h0 hmono] at hv
  obtain ⟨η, -, -, hr⟩ := hv
  refine lb_fib_pres δ h0 hmono _ (fun w hw => ?_) hw
  obtain ⟨ξ, ha, hξ⟩ := hw
  exact ⟨_, lb_anti (lbGt_comm hl hD η) ha, lb_isFormRep_N hl hD hr hξ⟩

/-- For `v` in the section space `N'(v)` preserves the fibre. -/
theorem lbN'_fibreSpace {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    {w : (fibreBlocks A δ h0 hmono) 0} (hw : w ∈ fibreSpace jStd A δ h0 hmono) :
    lbFB hA G δ h0 hmono (lbcN' hl hD) 0 v w ∈ fibreSpace jStd A δ h0 hmono := by
  rw [s2_sectionSpace_eq A δ h0 hmono] at hv
  obtain ⟨η, -, -, hr⟩ := hv
  refine lb_fib_pres δ h0 hmono _ (fun w hw => ?_) hw
  obtain ⟨ξ, ha, hξ⟩ := hw
  exact ⟨_, lb_anti (lbGt_comm' hl hD η) ha, lb_isFormRep_N' hl hD hr hξ⟩

/-- Where the bump is `1`, `Γ̃ = Γ(η)`. -/
lemma lbGt_eq {η : Section E2 sphere3} {y : sphere3.S}
    (h : ‖incD y (η y)‖ ≤ lbEN hl hD / 2) :
    lbGt hl hD η y = lacGam (mobL hl) jStd y (η y) := by
  rw [lbGt, lbBump_eq_one (lbEN_pos hl hD) h, one_smul]

end GWMemoir
