import GWMemoir.P1BunV5

/-!
# The data of the glued points for one and for two gluing parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (pp. 14–15) and
Lemma 3.17 (pp. 72–74).

* **`p1bvg_pt_one`**: `P1bvgPt` for a gluing through one node with parameters `(a, Θ, η)`;
* **`p1bvg_pt_two`**: `P1bvgPt` for a gluing of the chain of three spheres with parameters
  `a₁, a₂ ≠ 0`;
* **`p1bvgN_exists_ops`**: the operator families of the gluing for `Θ_a = M_a⁻¹ M_{W(a)}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. One gluing parameter -/

section One

variable (C : NTChart sphTree2 ntCentre2) {c : p1Conf3} {a : ℂ} {Θ : S2D}
  {η : Section E2 twoSpheres} {d : ℝ} {α : StableMap omS2 3 3 d} {L : Type 1}
  {rd : L → (ntFib C) 0} {RpR : L → Form E2 α.dom → Prop}

/-- **The data of a glued point for one gluing parameter.** -/
theorem p1bvg_pt_one (ha : a ∈ t4kΛ) (hol : P1BvgHol Θ) (h1 : ∀ o, C.A.s0 o = 1)
    (hs : ‖a‖ < ntSpA1 C) (dom : Nonempty (α.dom.Iso sphere3))
    (hφ : ∀ (φ : α.dom.Iso sphere3) y, α.u (φ.symm.φ y) = p1Mob c (p1bu1G a η (Θ y)))
    (out : ∀ (φ : α.dom.Iso sphere3) v ζ, RpR v ζ → ∃ ζ₀ : Form E2 sphere3,
      (∀ y : S2, ζ₀ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η (p1MobAut c) y) y) ∧
      p1bvgRpN C ((p1bu1TrN ha η (p1bu1_hU η)).B (p1bz12Pl η (p1MobAut c) a ζ₀) :
        Form E2 sphTree2.X) (rd v) ∧
      (φ.symm.pullbackForm ζ : Form E2 sphere3) = zwPull (p1bvtMh a Θ) ζ₀)
    (into : ∀ (φ : α.dom.Iso sphere3) v ζ, (∀ y : S2, (φ.symm.pullbackForm ζ : Form E2 sphere3) y ∈
        sphere3.antiLinearForms jStd (α.u (φ.symm.φ y)) y) →
      (∀ ζ₀ : Form E2 sphere3,
        (∀ y : S2, ζ₀ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η (p1MobAut c) y) y) →
        zwPull (p1bvtMh a Θ) ζ₀ = (φ.symm.pullbackForm ζ : Form E2 sphere3) →
        p1bvgRpN C ((p1bu1TrN ha η (p1bu1_hU η)).B (p1bz12Pl η (p1MobAut c) a ζ₀) :
          Form E2 sphTree2.X) (rd v)) → RpR v ζ) :
    P1bvgPt (X := sphTree2.X) (Y := ntFib C) (p1bvgRpN C)
      (IsAntiOff jStd sphTree2.X ntCentre2.fold) (fun F => F) (fun F => F)
      (fun w => p1b3Rho C (fun _ => a) 0 w) c a Θ η α rd RpR (p1bvtMh a Θ)
      (fun ζ₀ => ((p1bu1TrN ha η (p1bu1_hU η)).B (p1bz12Pl η (p1MobAut c) a ζ₀) :
        Form E2 sphTree2.X))
      (fun ζ₀ => ∀ y : S2, ζ₀ y ∈ sphere3.antiLinearForms jStd
        (p1bz12U a η (p1MobAut c) y) y) where
  ha := ha
  hol := hol
  dom := dom
  u_eq := hφ
  out := out
  into := into
  anti ζ₀ h y := by
    have e : p1bz12U a η (p1MobAut c) (p1bvtMh a Θ y) = p1Mob c (p1bu1G a η (Θ y)) := by
      change p1Mob c (p1bu1G a η ((t4kM a).symm (t4kM a (Θ y)))) = _
      rw [(t4kM a).symm_apply_apply]
    rw [← e]
    exact zy_anti_pull jStd _ (p1bvtMh a Θ) (p1bvtMh_holo hol) (h _)
  Fm_anti {χ p ξ} H ζ₀ h := by
    obtain ⟨Ki, hK, hK'⟩ := p1bvg_exists_Ki p ξ
    exact (p1bvt_geo_out H hK hK' h).1
  na {χ p ξ} H Ki hK ζ₀ := by
    have h := p1bvt_geo_core H hK ζ₀
    have e : zwPull (p1bvtMh a (χ.symm.trans Θ)) ζ₀ =
        zwPull χ.symm (zwPull (p1bvtMh a Θ) ζ₀) := zwPull_trans χ.symm (p1bvtMh a Θ) ζ₀
    rw [e] at h
    exact (congrArg (p1bvtNA H) h.symm).trans (p1bvt_NAB H _)
  nb {χ p ξ} H Ki hK ζ₀ := by
    have h := p1bvt_geo_core H hK ζ₀
    have e : zwPull (p1bvtMh a (χ.symm.trans Θ)) ζ₀ =
        zwPull χ.symm (zwPull (p1bvtMh a Θ) ζ₀) := zwPull_trans χ.symm (p1bvtMh a Θ) ζ₀
    rw [e] at h
    exact h
  proj {χ p ξ} H ϖ w hw := by
    have h := p1bz11_BH_rep ha η H.hU C h1 hs hw
    have e : (p1bu1TrN ha η H.hU).B ((p1bu1TrN ha η H.hU).H (p1bvtNB H ϖ)) = p1bvtNB H ϖ :=
      congrArg (p1bu1TrN ha η H.hU).B (P1Bu1Tr.HB _ ha _)
    rw [e] at h
    exact Subtype.ext (h.unique hw)

end One

/-! ## 2. Two gluing parameters -/

section Two

variable (C : NTChart chain3 ntCentre3) {κ : p1Conf3} {a₁ a₂ : ℂ} {W : S2D}
  {η : Section E2 chain3.X} {d : ℝ} {α : StableMap omS2 3 3 d} {L : Type 1}
  {rd : L → (ntFib C) 0} {RpR : L → Form E2 α.dom → Prop} {PY : (ntFib C) 0 → (ntFib C) 0}

/-- The representatives of the fibre of the corner chart. -/
abbrev p1bvgRpC (F : Form E2 chain3.X) (w : (ntFib C) 0) : Prop :=
  IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F w.1

/-- **The data of a glued point for two gluing parameters.** -/
theorem p1bvg_pt_two (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) (hη : ∀ y, IsUnit (p1byLg η y))
    (hW : P1BvgHol W) (dom : Nonempty (α.dom.Iso sphere3))
    (hφ : ∀ (φ : α.dom.Iso sphere3) y, α.u (φ.symm.φ y) =
      p1Mob κ (p1cgGl11 (p1byU η) stdCutoff a₁ a₂ (W y)))
    (out : ∀ (φ : α.dom.Iso sphere3) v ζ, RpR v ζ → ∃ ζ₀ : Form E2 sphere3,
      P1bvcAnti κ a₁ a₂ η ζ₀ ∧
      p1bvgRpC C (p1byB11 hη ha₁ ha₂ (p1byDi (X := sphere3) (p1MobAut κ)
        (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) ζ₀)) (rd v) ∧
      (φ.symm.pullbackForm ζ : Form E2 sphere3) = zwPull W ζ₀)
    (into : ∀ (φ : α.dom.Iso sphere3) v ζ, (∀ y : S2, (φ.symm.pullbackForm ζ : Form E2 sphere3) y ∈
        sphere3.antiLinearForms jStd (α.u (φ.symm.φ y)) y) →
      (∀ ζ₀ : Form E2 sphere3, P1bvcAnti κ a₁ a₂ η ζ₀ →
        zwPull W ζ₀ = (φ.symm.pullbackForm ζ : Form E2 sphere3) →
        p1bvgRpC C (p1byB11 hη ha₁ ha₂ (p1byDi (X := sphere3) (p1MobAut κ)
          (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) ζ₀)) (rd v)) → RpR v ζ)
    (hPY : ∀ (F : Form E2 chain3.X) (w : (ntFib C) 0), p1bvgRpC C F w →
      p1bvgRpC C (p1byB11 hη ha₁ ha₂ (p1byH11 hη ha₁ ha₂ F)) (PY w)) :
    P1bvgPt (X := chain3.X) (Y := ntFib C) (p1bvgRpC C)
      (IsAntiOff jStd chain3.X ntCentre3.fold) (p1bvcDn a₂) (p1bvcUp a₂)
      PY κ a₁ (W.trans (p1tsS a₁)) (p1bvcEta a₂ η) α rd RpR W
      (fun ζ₀ => p1byB11 hη ha₁ ha₂ (p1byDi (X := sphere3) (p1MobAut κ)
        (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) ζ₀)) (P1bvcAnti κ a₁ a₂ η) where
  ha := ha₁
  hol := p1bv_holo_trans hW (p1bv_holo_S ha₁)
  dom := dom
  u_eq φ y := by
    rw [hφ φ y]
    change _ = p1Mob κ (p1bu1G a₁ (p1bvcEta a₂ η) (p1tsS a₁ (W y)))
    rw [p1bvc_S_eq ha₁]
    exact congrArg (p1Mob κ) (p1bvc_gl η ha₁ ha₂ (W y)).symm
  out := out
  into := into
  anti ζ₀ h y := by
    have e : p1Mob κ (p1bu1G a₁ (p1bvcEta a₂ η) ((W.trans (p1tsS a₁)) y)) =
        p1Mob κ (p1cgGl11 (p1byU η) stdCutoff a₁ a₂ (W y)) := by
      change p1Mob κ (p1bu1G a₁ (p1bvcEta a₂ η) (p1tsS a₁ (W y))) = _
      rw [p1bvc_S_eq ha₁]
      exact congrArg (p1Mob κ) (p1bvc_gl η ha₁ ha₂ (W y))
    rw [e]
    exact zy_anti_pull jStd _ W hW (h _)
  Fm_anti {χ p ξ} H ζ₀ h := by
    obtain ⟨Ki, hK, hK'⟩ := p1bvg_exists_Ki p ξ
    exact p1bvc_geo_antiB (W := χ.symm.trans W) hη ha₁ ha₂ H hK hK' h
  na {χ p ξ} H Ki hK ζ₀ :=
    (p1bvc_geo_NA (W := χ.symm.trans W) hη ha₁ ha₂ H hK ζ₀).trans
      (congrArg (p1bu1Mz Ki) (zwPull_trans χ.symm W ζ₀))
  nb {χ p ξ} H Ki hK ζ₀ := by
    have h := p1bvc_geo_NB (W := χ.symm.trans W) hη ha₁ ha₂ H hK ζ₀
    rw [zwPull_trans] at h
    exact h
  proj {χ p ξ} H ϖ w hw := by
    obtain ⟨h₀, rfl⟩ := p1bvc_ex_F H ϖ
    rw [p1bvc_up_NB hη ha₁ ha₂] at hw
    have h' := hPY _ _ hw
    rw [p1by_HB11] at h'
    exact Subtype.ext (h'.unique hw)

end Two

/-! ## 3. The operator families of the ghost-bubble charts -/

section Ops

variable (C : NTChart sphTree2 ntCentre2) (As : SectionAtlas (E := E2) sphere3 ncMU)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- **The families of the hat gluing, the splitting and the pull-backs for `Θ_a`.** -/
theorem p1bvgN_exists_ops (s : Fin 3) (h1 : ∀ o, C.A.s0 o = 1) {v₀ : ℂ} (ha₀ : v₀ ∈ t4kΛ) :
    Nonempty (P1BvtOps C (As := As) δs h0s hmonos (fun v => v) (fun v => p1nsTh s v) v₀) := by
  obtain ⟨b₁, o₁, m₁, -, T, fT, rT⟩ := zq_exists_formFam (X := sphere3) rfl sphere3_chartsOnto
    (fun _ => rfl) isOpen_t4kΛ (N := p1nsTh s) (fun _ h y => contMDiffAt_p1nsThf s h y)
    (fun _ h y => p1nsTh_eq_f s h y) (p1nsCst E3 As) δs h0s hmonos ha₀
  obtain ⟨b₂, o₂, m₂, -, Ti, fTi, rTi⟩ := zq_exists_formFam (X := sphere3) rfl sphere3_chartsOnto
    (fun _ => rfl) isOpen_t4kΛ (N := p1nseThi s) (fun _ h y => contMDiffAt_p1nseThif s h y)
    (fun _ h y => p1nseThi_eq_f s h y) (p1nsCst E3 As) δs h0s hmonos ha₀
  obtain ⟨Bf, hBfo, hBf, hBfΛ, Fa, Ra, hFa, hRa, hFR⟩ := p1bu1_exists_fibFam
    (J₀ := p1ncJ0) (c0 := (0 : E2)) (c0' := (0 : E2)) (ContinuousLinearMap.ext fun v => p1ncJ0_sq v)
    (p1nsCst E2 As) δs h0s hmonos (p1bvA0 C) C.δ C.h0 C.hmono s (p1bvA0_std C)
    (fun j => h1 j) (p1bvA0_glue C) ha₀
  have hBo : IsOpen (Bf ∩ (b₁ ∩ b₂)) := hBfo.inter (o₁.inter o₂)
  have hRr : ∀ v ∈ Bf ∩ (b₁ ∩ b₂), ∀ (φ : Form E2 sphere3)
      (x : (fibreBlocks (p1nsCst E2 As) δs h0s hmonos) 0), IsFormRep (A := p1nsCst E2 As) φ x →
        IsFormRep (A := p1bvA0 C) (p1bvtSpl v (p1nsTh s v) φ) (Ra v 0 x) := by
    intro v hv φ x hx
    have h := (hFR _ hv.1).2.1 _ _ hx
    rw [p1bu1Spl_eq_cut] at h
    exact h
  refine ⟨{
    B := Bf ∩ (b₁ ∩ b₂)
    open_B := hBo
    mem := ⟨hBf, m₁, m₂⟩
    Fa := Fa
    Ra := Ra
    Th := T
    Ti := Ti
    hFa := fun n => (hFa n).mono fun _ h => h.1
    hRa := fun n => (hRa n).mono fun _ h => h.1
    hTh := fun n => (fT n).mono fun _ h => h.2.1
    hTi := fun n => (fTi n).mono fun _ h => h.2.2
    rFa := fun v hv ν x hν hx => ?_
    rRa := hRr
    mRa := fun v hv x hx => ?_
    rTh := fun v hv ξ x hx => rT v hv.2.1 ξ x hx
    rTi := fun v hv ξ x hx => rTi v hv.2.2 ξ x hx }⟩
  · have h := (hFR _ hv.1).1 ν x hν hx
    rw [p1bu1Hat_eq_glu] at h
    exact h
  · rw [fibreSpace_eq_formsSub] at hx ⊢
    obtain ⟨φ, hφ, hr⟩ := hx
    exact ⟨_, p1bvtSpl_anti (p1bu1_holo_Th s v) hφ, hRr v hv φ x hr⟩

end Ops

end GWMemoir
