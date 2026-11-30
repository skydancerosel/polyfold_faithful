import GWMemoir.S2HolCoef

/-!
# The block maps at a holomorphic automorphism: `τ`, `Γ`, and the multipliers

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`sphere3`, `Q = S²`, at `u = id`, for `ex' = φ^*ex` with `φ` a holomorphic automorphism of `S²`.
As in `GWMemoir.LocAddBlkRep`, `LocAddBlkInv`, `LocAddBlkFib` and `LocAddBlkMul`:

* `lb_hemi`, **`lbG_tcc`**: on the good set `ex'(q, v)` lies in the hemisphere of `q` and `lbG`
  reads `Γ`;
* `lbcT`, `lbcTI`, `lbcN`, `lbcN'`: the coefficient families; **`lbN'_lbN`**, `lbN_lbN'`;
* `lbGt`, **`lb_isFormRep_N`**, `lb_isFormRep_N'`, **`lbN_fibreSpace`**, `lbN'_fibreSpace`;
* **`lbMulN`**, **`lbMulN'`**, **`lbMulN_inv`**, `lbMulN_inv'`: the multipliers on the levels.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Hol

section Rep

variable (Φ : HolAutS2) (z : S2)

/-- On the good set `ex'(q, v)` lies in the hemisphere of `q`. -/
lemma lb_hemi {xc : E2 × E2} (h : xc ∈ lbU Φ z) :
    (mobL Φ).ex ⟨lbq z xc.1, lbv z xc⟩ ∈ ncM_hemi (lbq z xc.1) := by
  refine hemi_of_inner_pos ?_
  rw [← lbY_eq Φ, ← s2Inc_eq]; exact h.1

/-- **On the good set `lbG` reads `Γ`.** -/
theorem lbG_tcc {xc : E2 × E2} (h : xc ∈ lbU Φ z) (w : E2) :
    lbG Φ z xc (tangentCoordChange 𝓘(ℝ, E2) (lbq z xc.1) z (lbq z xc.1) w) =
      tangentCoordChange 𝓘(ℝ, E2) (lbq z xc.1) z (lbq z xc.1)
        (lacGam (mobL Φ) jStd (lbq z xc.1) (lbv z xc) w) := by
  have hv := lb_hemi Φ z h
  obtain ⟨-, h2, ⟨-, h3b, h3c, -, -⟩, -, -⟩ := h
  have hT := lbT_eq Φ z xc hv
  have hE : s2Ex z (xc.1, lbT z Φ xc) =
      ncM_ex ⟨lbq z xc.1, lacTau (mobL Φ) (lbq z xc.1) (lbv z xc)⟩ := by
    rw [s2Ex_eq]
    change ncM_ex ⟨lbq z xc.1, tangentCoordChange 𝓘(ℝ, E2) z (lbq z xc.1) (lbq z xc.1)
      (lbT z Φ xc)⟩ = _
    rw [hT, s2_tcc_inv z _ (s2_symm_mem_source z xc.1)]
  have he : ncM_ex ⟨lbq z xc.1, lacTau (mobL Φ) (lbq z xc.1) (lbv z xc)⟩ ∈
      (extChartAt 𝓘(ℝ, E2) z).source := by rw [← hE]; exact h2.1
  have hq : Φ.φ (lbq z xc.1) ∈ (extChartAt 𝓘(ℝ, E2) (Φ.φ z)).source := by
    rw [extChartAt_source]; exact h3b
  have he' : Φ.φ (ncM_ex ⟨lbq z xc.1, lacTau (mobL Φ) (lbq z xc.1) (lbv z xc)⟩) ∈
      (extChartAt 𝓘(ℝ, E2) (Φ.φ z)).source := by
    rw [extChartAt_source, ← hE]; exact h3c
  have hG := HolAutS2.lbGam_eq xc.1 xc.2 hv he hq he'
  have e : lbG Φ z xc = Φ.lbGam z xc.1 xc.2 (tangentCoordChange 𝓘(ℝ, E2)
      (lbq z xc.1) z (lbq z xc.1) (lacTau (mobL Φ) (lbq z xc.1) (lbv z xc))) := by
    rw [lbG, hT]
  rw [e, hG]
  simp only [ContinuousLinearMap.comp_apply]
  rw [s2_tcc_inv z _ (s2_symm_mem_source z xc.1)]

end Rep

section Inst

variable (Φ : HolAutS2) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hD : DiscsInChartsAt Φ.φ A)

/-- The coefficients of `τ`. -/
def lbcT : LbCoef A (Fin (Module.finrank ℝ E2)) where
  g i k := lbgT (A.center i) (A.ε i) (lbE0 Φ hD) k (Φ := Φ)
  cd _ k := contDiff_lbgT Φ (lbE0_pos Φ hD) (fun _ hp _ hc => lbE0_spec Φ hD hp hc) k
  g0 _ k := lbgT_zero Φ _ _ _ k

/-- The coefficients of `τ⁻¹`. -/
def lbcTI : LbCoef A (Fin (Module.finrank ℝ E2)) where
  g i k := lbgTI (A.center i) (A.ε i) (lbE0 Φ hD) k (Φ := Φ)
  cd _ k := contDiff_lbgTI Φ (lbE0_pos Φ hD) (fun _ hp _ hc => lbE0_spec Φ hD hp hc) k
  g0 _ k := lbgTI_zero Φ _ _ _ k

/-- The pointwise matrices of the disc `i`. -/
abbrev lbMf (i : Fin A.nd) : (Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) → E2 →L[ℝ] E2 :=
  lbMt Φ (A.center i) (A.ε i) (lbEN Φ hD)

lemma lbMf_hW (i : Fin A.nd) : ∀ p ∈ KP, ∀ c : E2,
    (sphere3.place (A.center i) (A.ε i) p,
      lbS (lbEN Φ hD) (A.center i) (sphere3.place (A.center i) (A.ε i) p, c)) ∈
        lbU Φ (A.center i) :=
  fun _ hp c => lbS_mem_lbU Φ hD hp c

/-- The coefficients of `M − 1`. -/
def lbcN : LbCoef A (Fin (Module.finrank ℝ E2) × Fin (Module.finrank ℝ E2)) where
  g i kk := lbgN Φ (A.center i) (A.ε i) (lbEN Φ hD) kk.1 kk.2
  cd i kk := contDiff_lbgN Φ (lbMf_hW Φ hD i) kk.1 kk.2
  g0 _ kk := lbgN_zero Φ _ _ _ kk.1 kk.2

/-- The coefficients of `M⁻¹ − 1`. -/
def lbcN' : LbCoef A (Fin (Module.finrank ℝ E2) × Fin (Module.finrank ℝ E2)) where
  g i kk := lbgN' Φ (A.center i) (A.ε i) (lbEN Φ hD) kk.1 kk.2
  cd i kk := contDiff_lbgN' Φ (lbMf_hW Φ hD i) kk.1 kk.2
  g0 _ kk := lbgN'_zero Φ _ _ _ kk.1 kk.2

lemma isUnit_lbMf (i : Fin A.nd) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    IsUnit (lbMf Φ hD i y) :=
  isUnit_lbMt Φ (lbMf_hW Φ hD i) y

lemma lbMf_inv (i : Fin A.nd) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    (Ring.inverse (lbMf Φ hD i y)).comp (lbMf Φ hD i y) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_lbMf Φ hD i y)

lemma lbMf_inv' (i : Fin A.nd) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    (lbMf Φ hD i y).comp (Ring.inverse (lbMf Φ hD i y)) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_lbMf Φ hD i y)

variable (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **`N' N = 1`.** -/
theorem lbN'_lbN (v : (blocks A δ h0 hmono) 0) (ξ : (fibreBlocks A δ h0 hmono) 0) :
    lbFB hA G δ h0 hmono (lbcN' Φ hD) 0 v (lbFB hA G δ h0 hmono (lbcN Φ hD) 0 v ξ) = ξ :=
  lb_FB_inv hA G δ h0 hmono _ _ (lbMf Φ hD) (fun i y => Ring.inverse (lbMf Φ hD i y))
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (lbMf_inv Φ hD) v ξ

/-- **`N N' = 1`.** -/
theorem lbN_lbN' (v : (blocks A δ h0 hmono) 0) (ξ : (fibreBlocks A δ h0 hmono) 0) :
    lbFB hA G δ h0 hmono (lbcN Φ hD) 0 v (lbFB hA G δ h0 hmono (lbcN' Φ hD) 0 v ξ) = ξ :=
  lb_FB_inv hA G δ h0 hmono _ _ (fun i y => Ring.inverse (lbMf Φ hD i y)) (lbMf Φ hD)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (lbMf_inv' Φ hD) v ξ

end Inst

section Fib

variable (Φ : HolAutS2) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hD : DiscsInChartsAt Φ.φ A)

/-- `Γ̃_y = Γ(y, ρ(|η y|) η y)`. -/
def lbGt (η : Section E2 sphere3) (y : sphere3.S) : E2 →L[ℝ] E2 :=
  lacGam (mobL Φ) jStd y (lbBump (lbEN Φ hD) (incD y (η y)) • η y)

lemma lbMf_disc (i : Fin A.nd) (η : Section E2 sphere3) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    lbMf Φ hD i (Sum.elim (fun m => s2aPt m p) fun j => cU A i j η p) =
      lbG Φ (A.center i) (sphere3.place (A.center i) (A.ε i) p,
        lbS (lbEN Φ hD) (A.center i) (sphere3.place (A.center i) (A.ε i) p,
          s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p))) := by
  obtain ⟨h1, h2⟩ := lb_s2pt_cv i η hp
  simp only [lbMf, lbMt, h1, h2, chiP_eq_one hp, one_smul, add_sub_cancel]

/-- **On every closed disc `M_i` reads `Γ̃`.** -/
theorem lb_disc_Gt (i : Fin A.nd) (η : Section E2 sphere3) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p) (A.center i)
        (sphere3.discPt (A.center i) (A.ε i) p)
        (lbGt Φ hD η (sphere3.discPt (A.center i) (A.ε i) p) w) =
      lbMf Φ hD i (Sum.elim (fun m => s2aPt m p) fun j => cU A i j η p)
        (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p) (A.center i)
          (sphere3.discPt (A.center i) (A.ε i) p) w) := by
  rw [lbMf_disc Φ hD i η hp]
  have h := lbG_tcc Φ (A.center i) (lbS_mem_lbU Φ hD (closedDisc_sub_KP hp)
    (s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p))) w
  rw [lbv_disc (A.center i) (A.ε i) (lbEN Φ hD) η p] at h
  have e1 : lbq (A.center i) (sphere3.place (A.center i) (A.ε i) p,
      lbS (lbEN Φ hD) (A.center i) (sphere3.place (A.center i) (A.ε i) p,
        s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p))).1 =
      sphere3.discPt (A.center i) (A.ε i) p := rfl
  simp only [e1] at h
  rw [lbGt]
  set_option maxRecDepth 20000 in exact h.symm

/-- `ex'(y, ρ η y)` lies in the hemisphere of `y`. -/
lemma lb_hemi_Gt (η : Section E2 sphere3) (y : sphere3.S) :
    (mobL Φ).ex ⟨y, lbBump (lbEN Φ hD) (incD y (η y)) • η y⟩ ∈ ncM_hemi y := by
  obtain ⟨i, p, hp, rfl⟩ := lb_cover A y
  have h := lb_hemi Φ (A.center i) (lbS_mem_lbU Φ hD (discD_sub_KP hp)
    (s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)))
  rw [lbv_disc (A.center i) (A.ε i) (lbEN Φ hD) η p] at h
  exact h

lemma lbGt_comm (η : Section E2 sphere3) (y : sphere3.S) :
    (jStd.J y).comp (lbGt Φ hD η y) = (lbGt Φ hD η y).comp (jStd.J y) :=
  lacGam_comm_J (mobL Φ) (lb_hemi_Gt Φ hD η y)

lemma lbGt_comm' (η : Section E2 sphere3) (y : sphere3.S) :
    (jStd.J y).comp (Ring.inverse (lbGt Φ hD η y)) =
      (Ring.inverse (lbGt Φ hD η y)).comp (jStd.J y) :=
  inverse_comm (lbGt_comm Φ hD η y)

/-- On every closed disc `M_i⁻¹` reads `Γ̃⁻¹`. -/
theorem lb_disc_Gt' (i : Fin A.nd) (η : Section E2 sphere3) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p) (A.center i)
        (sphere3.discPt (A.center i) (A.ε i) p)
        (Ring.inverse (lbGt Φ hD η (sphere3.discPt (A.center i) (A.ε i) p)) w) =
      Ring.inverse (lbMf Φ hD i (Sum.elim (fun m => s2aPt m p) fun j => cU A i j η p))
        (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p) (A.center i)
          (sphere3.discPt (A.center i) (A.ε i) p) w) := by
  have hy : sphere3.discPt (A.center i) (A.ε i) p ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source :=
    discPt_mem_source sphere3_chartsOnto _ _ _
  set y := sphere3.discPt (A.center i) (A.ε i) p
  set Y := Sum.elim (fun m => s2aPt m p) fun j => cU A i j η p
  set T : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) y (A.center i) y
  have hT : IsUnit T := (s2TccUnit (A.center i) y hy).isUnit
  have hc : T * lbGt Φ hD η y = lbMf Φ hD i Y * T := by
    ext1 w
    set_option maxRecDepth 20000 in exact lb_disc_Gt Φ hD i η hp w
  have h := lb_inv_conj hT (isUnit_lbMf Φ hD i Y) hc
  exact congrArg (fun L : E2 →L[ℝ] E2 => L w) h

variable (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

variable {hA G δ h0 hmono}

set_option maxRecDepth 20000 in
/-- **`N(v)` maps the representative of `ξ` to that of `Γ̃ ∘ ξ`.** -/
theorem lb_isFormRep_N {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    {ξ' : Form E2 sphere3} {ξ : (fibreBlocks A δ h0 hmono) 0} (hξ : IsFormRep ξ' ξ) :
    IsFormRep (fun y => (lbGt Φ hD η y).comp (ξ' y))
      (lbFB hA G δ h0 hmono (lbcN Φ hD) 0 v ξ) :=
  lb_isFormRep_FB (lbcN Φ hD) hr (lbMf Φ hD) (fun _ _ _ _ => rfl) (lbGt Φ hD η)
    (fun i _ hp w => lb_disc_Gt Φ hD i η hp w) hξ

set_option maxRecDepth 20000 in
/-- `N'(v)` maps the representative of `ξ` to that of `Γ̃⁻¹ ∘ ξ`. -/
theorem lb_isFormRep_N' {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    {ξ' : Form E2 sphere3} {ξ : (fibreBlocks A δ h0 hmono) 0} (hξ : IsFormRep ξ' ξ) :
    IsFormRep (fun y => (Ring.inverse (lbGt Φ hD η y)).comp (ξ' y))
      (lbFB hA G δ h0 hmono (lbcN' Φ hD) 0 v ξ) :=
  lb_isFormRep_FB (lbcN' Φ hD) hr (fun i y => Ring.inverse (lbMf Φ hD i y))
    (fun _ _ _ _ => rfl) (fun y => Ring.inverse (lbGt Φ hD η y))
    (fun i _ hp w => lb_disc_Gt' Φ hD i η hp w) hξ

variable (hA G δ h0 hmono)

/-- **For `v` in the section space `N(v)` preserves the fibre.** -/
theorem lbN_fibreSpace {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    {w : (fibreBlocks A δ h0 hmono) 0} (hw : w ∈ fibreSpace jStd A δ h0 hmono) :
    lbFB hA G δ h0 hmono (lbcN Φ hD) 0 v w ∈ fibreSpace jStd A δ h0 hmono := by
  rw [s2_sectionSpace_eq A δ h0 hmono] at hv
  obtain ⟨η, -, -, hr⟩ := hv
  refine lb_fib_pres δ h0 hmono _ (fun w hw => ?_) hw
  obtain ⟨ξ, ha, hξ⟩ := hw
  exact ⟨_, lb_anti (lbGt_comm Φ hD η) ha, lb_isFormRep_N Φ hD hr hξ⟩

/-- For `v` in the section space `N'(v)` preserves the fibre. -/
theorem lbN'_fibreSpace {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    {w : (fibreBlocks A δ h0 hmono) 0} (hw : w ∈ fibreSpace jStd A δ h0 hmono) :
    lbFB hA G δ h0 hmono (lbcN' Φ hD) 0 v w ∈ fibreSpace jStd A δ h0 hmono := by
  rw [s2_sectionSpace_eq A δ h0 hmono] at hv
  obtain ⟨η, -, -, hr⟩ := hv
  refine lb_fib_pres δ h0 hmono _ (fun w hw => ?_) hw
  obtain ⟨ξ, ha, hξ⟩ := hw
  exact ⟨_, lb_anti (lbGt_comm' Φ hD η) ha, lb_isFormRep_N' Φ hD hr hξ⟩

/-- Where the bump is `1`, `Γ̃ = Γ(η)`. -/
lemma lbGt_eq {η : Section E2 sphere3} {y : sphere3.S}
    (h : ‖incD y (η y)‖ ≤ lbEN Φ hD / 2) :
    lbGt Φ hD η y = lacGam (mobL Φ) jStd y (η y) := by
  rw [lbGt, lbBump_eq_one (lbEN_pos Φ hD) h, one_smul]

end Fib

section Mul

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable (Φ : HolAutS2) (hD : DiscsInChartsAt Φ.φ A)

/-- **The multiplier `N` of `M`.** -/
def lbMulN : LacMul (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) :=
  lbMulOf hA G δ h0 hmono (lbcN Φ hD) fun hv _ hw => lbN_fibreSpace Φ hD hA G δ h0 hmono hv hw

/-- The multiplier `N'` of `M⁻¹`. -/
def lbMulN' : LacMul (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) :=
  lbMulOf hA G δ h0 hmono (lbcN' Φ hD) fun hv _ hw =>
    lbN'_fibreSpace Φ hD hA G δ h0 hmono hv hw

lemma lbMulN_coe (x : (s2SecSc hA δ h0 hmono) 0) (ξ : (s2FibSc jStd hA δ h0 hmono) 0) :
    ((lbMulN hA G δ h0 hmono Φ hD).NL 0 x ξ).1 = lbFB hA G δ h0 hmono (lbcN Φ hD) 0 x.1 ξ.1 :=
  rfl

/-- **`N' N = 1`** on level `0`. -/
theorem lbMulN_inv (x : (s2SecSc hA δ h0 hmono) 0) (ξ : (s2FibSc jStd hA δ h0 hmono) 0) :
    (lbMulN' hA G δ h0 hmono Φ hD).NL 0 x ((lbMulN hA G δ h0 hmono Φ hD).NL 0 x ξ) = ξ :=
  Subtype.ext (lbN'_lbN Φ hD hA G δ h0 hmono x.1 ξ.1)

/-- `N N' = 1` on level `0`. -/
theorem lbMulN_inv' (x : (s2SecSc hA δ h0 hmono) 0) (ξ : (s2FibSc jStd hA δ h0 hmono) 0) :
    (lbMulN hA G δ h0 hmono Φ hD).NL 0 x ((lbMulN' hA G δ h0 hmono Φ hD).NL 0 x ξ) = ξ :=
  Subtype.ext (lbN_lbN' Φ hD hA G δ h0 hmono x.1 ξ.1)

end Mul

end S2Hol

end GWMemoir
