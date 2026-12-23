import GWMemoir.G1YD3
import GWMemoir.P1Jc3
import GWMemoir.GwIsoMixLReg
import GWMemoir.GwIsoUnif

/-!
# The maps of class `(3, δ₀)` on the nodal sphere are the sections `η_v`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3) and the
space `H^{3,δ₀}_c(S, u*TQ)` (p. 66), at the nodal sphere with one self-node.

* `g1yd_chg`, **`g1yd_class_chart`**: on every noded surface the class `(k, δ)` at a point, for a
  continuous map into `E`, does not depend on the holomorphic chart.
* `g1ydS_disc`, `g1ydS_neck`: for a continuous `η : S² → E`, locally `H³` off the nodal points and
  of class `(3, δ₀)` there, the disc and neck representatives of `η` in an atlas with stereographic
  neck charts lie in `H^{3,δ₀}`.
* **`g1ydS_exists_eta`**: such an `η` with equal values at `±e₂` is `η_v` for some
  `v ∈ H^{3,δ₀}_c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck AreaR

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The class at a point in two holomorphic charts -/

section Chart

variable {m : ℕ} {X : NodalSurface m} {φ φ' : OpenPartialHomeomorph X.S ℂ} {x : X.S}

/-- **The change of two holomorphic charts at `x`** is holomorphic near `0`, vanishes at `0` and has
nonzero derivative there. -/
theorem g1yd_chg (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) :
    AnalyticAt ℂ (fun z => φ (φ'.symm z)) 0 ∧ φ (φ'.symm 0) = 0 ∧
      deriv (fun z => φ (φ'.symm z)) 0 ≠ 0 := by
  have hψ := p1jc_holChart hφ'
  set e : OpenPartialHomeomorph ℂ ℂ := φ'.symm.trans φ with he
  have hes : e.source = φ'.target ∩ φ'.symm ⁻¹' φ.source := by
    rw [he, OpenPartialHomeomorph.trans_source]; rfl
  have h0t : (0 : ℂ) ∈ φ'.target := by rw [← hφ'.2.1]; exact φ'.map_source hφ'.1
  have hs0 : φ'.symm 0 = x := by rw [← hφ'.2.1]; exact φ'.left_inv hφ'.1
  have h0e : (0 : ℂ) ∈ e.source := by
    rw [hes]; exact ⟨h0t, by rw [mem_preimage, hs0]; exact hφ.1⟩
  have hd : ∀ z ∈ e.source, DifferentiableAt ℂ e z := by
    intro z hz
    rw [hes] at hz
    have h1 := (hφ.2.2 _ hz.2).1.hasMFDerivAt
    have h2 := (hψ.mdiff_symm hz.1).hasMFDerivAt
    have h3 : HasFDerivAt (fun w => φ (φ'.symm w))
        ((X.areaMD φ (φ'.symm z)).comp (P1soHolChart.Dsymm φ' z)) z :=
      (HasMFDerivAt.comp z h1 h2).hasFDerivAt
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h3.differentiableAt, ?_⟩
    change fderiv ℝ (fun w => φ (φ'.symm w)) z Complex.I =
      Complex.I • fderiv ℝ (fun w => φ (φ'.symm w)) z 1
    rw [h3.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h4 := hψ.Dsymm_I hz.1 1
    rw [mul_one] at h4
    rw [h4, smul_eq_mul]
    exact (hφ.2.2 _ hz.2).2 _
  have han : AnalyticAt ℂ e 0 :=
    DifferentiableOn.analyticAt (fun w hw => (hd w hw).differentiableWithinAt)
      (e.open_source.mem_nhds h0e)
  exact ⟨han, by rw [hs0]; exact hφ.2.1,
    areaQ_deriv_ne_zero han (e.open_source.mem_nhds h0e) e.injOn⟩

/-- **The class `(k, δ)` at `x` in the chart `φ` gives the class in the chart `φ'`**, for a
continuous map into `E` and `δ ≥ 0`. -/
theorem g1yd_class_chart {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hφ : X.IsHolChart φ x)
    (hφ' : X.IsHolChart φ' x) {η : X.S → E} (hη : Continuous η) {s₀ : ℝ}
    (hs : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ φ.target)
    (hH : ∀ ℓ : E →L[ℝ] ℝ, MemH k δ fun p =>
      Real.smoothTransition (p.1 - s₀) * ℓ (η (X.polar φ p) - η x)) (S : ℝ) :
    ∃ s, S ≤ s ∧ (∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ φ'.target) ∧
      ∀ ℓ : E →L[ℝ] ℝ, MemH k δ fun p =>
        Real.smoothTransition (p.1 - s) * ℓ (η (X.polar φ' p) - η x) := by
  obtain ⟨ha, hψ0, hd⟩ := g1yd_chg hφ hφ'
  obtain ⟨D, hD⟩ := areaR_exists_chg ha hψ0 hd
  have h0t : (0 : ℂ) ∈ φ'.target := by rw [← hφ'.2.1]; exact φ'.map_source hφ'.1
  have hs0 : φ'.symm 0 = x := by rw [← hφ'.2.1]; exact φ'.left_inv hφ'.1
  have hU : φ'.target ∩ φ'.symm ⁻¹' φ.source ∈ 𝓝 (0 : ℂ) :=
    (φ'.symm.isOpen_inter_preimage φ.open_source).mem_nhds
      ⟨h0t, by rw [mem_preimage, hs0]; exact hφ.1⟩
  obtain ⟨s₃, hs₃⟩ := areaR_exists_s_mem hU
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := η) hη.continuousOn
  set s := max (max (max D.s₁ (s₀ + 1 + D.M)) s₃) S
  have h1 : D.s₁ ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h2 : s₀ + 1 + D.M ≤ s :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h3 : s₃ ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨s, le_max_right _ _, fun p hp => (hs₃ p (h3.trans hp)).1, fun ℓ => ?_⟩
  have hT := areaR_transfer D (ψ := fun z => φ (φ'.symm z)) hD hδ
    (F := fun w => ℓ (η (φ.symm w) - η x))
    (areaRRd_continuous φ.open_target (ℓ.continuous.comp_continuousOn
      ((hη.comp_continuousOn φ.continuousOn_symm).sub continuousOn_const)) hs)
    (areaRRd_bdd (M := ‖ℓ‖ * (C + C)) (fun w => by
      rw [← Real.norm_eq_abs]
      refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (norm_sub_le _ _).trans (add_le_add (hC _ (mem_univ _)) (hC _ (mem_univ _)))) s₀)
    (hH ℓ) h1 h2
  rw [areaRRd_congr (F' := fun w => ℓ (η (φ'.symm w) - η x)) (s₃ := s₃) (fun p hp => ?_)
    h3] at hT
  · exact hT
  · simp only [Function.comp]
    rw [φ.left_inv (hs₃ p hp).2]

end Chart

/-! ## 2. The blocks of a map of class `(3, δ₀)` on the nodal sphere -/

section Sphere

variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} {η : S2 → E} {k : ℕ}

/-- **The disc representatives** of a section which is locally `H^k` off the nodal points lie in
`H^{k,δ}`, for an atlas whose closed discs avoid the nodal points. -/
theorem g1ydS_disc (hF : gwIsoKI_Far A) (hη : ∀ y, (∀ j, y ≠ A.node j) → SobInvHloc k η y)
    (i : Fin A.nd) (l : Fin (Module.finrank ℝ E)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ u : H k hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] discRep A i l η := by
  set c : S2 := A.center i
  set ε := A.ε i
  set e := extChartAt 𝓘(ℝ, E2) c
  set z := e c
  have hε : ε ≠ 0 := (A.ε_pos i).ne'
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  have hG : ∀ p ∈ closedDisc,
      SobInvAt saGL k (fun p => η (e.symm (sobInv_pl sobInv_LE2 z ε p))) p := by
    intro p hp
    set v := sobInv_pl sobInv_LE2 z ε p
    have hv : v ∈ e.target := by rw [S2_target]; trivial
    have hy : e.symm v ∈ (chartAt E2 c).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact e.map_target hv
    have h1 := (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy η).1
      (hη _ (hF.avoid i p hp))
    rw [gwIsoU_chart_coe, gwIsoU_chart_symm_coe, e.right_inv hv] at h1
    exact h1.comp (ψ := sobInv_pl sobInv_LE2 z ε) (φ := sobInv_plInv sobInv_LE2 z ε) rfl
      (Eventually.of_forall fun q => ⟨(sobInv_contDiff_pl sobInv_LE2 z ε).contDiffAt,
        sobInv_plInv_pl sobInv_LE2 z hε q,
        (sobInv_contDiff_plInv sobInv_LE2 z ε).differentiable (by simp) _⟩)
  set F : ℝ × ℝ → ℝ := fun p => discCut p *
    crdL l (η (e.symm (sobInv_pl sobInv_LE2 z ε p))) with hFdef
  have hFs : ∀ p ∈ closedDisc, SobInvAt saGL k F p := fun p hp =>
    (gwIsoIR_sobInvAt_clm (hG p hp) (crdL l)).smul (h := discCut)
      (Eventually.of_forall fun _ => contDiff_discCut.contDiffAt)
  have hFe : discRep A i l η = F := by
    funext p
    simp only [discRep, gwIso_tcc, hFdef, crdL_apply, NodalSurface.discPt, sobInv_place_eq]
    rfl
  obtain ⟨u, hu⟩ := gwIsoIL_good (k := k) isCompact_closedDisc closedDisc_sub
    (fun x hx => by rw [hFdef]; simp only [discCut_eq_zero hx, zero_mul]) hFs hδ
  exact ⟨u, hu.trans (EventuallyEq.of_eq hFe.symm)⟩

/-- In the neck chart of a nodal point, only `0` is a nodal point. -/
lemma g1ydS_symm_ne (hF : gwIsoKI_Far A) (j : Fin A.nn) {w : ℂ} (hw : w ≠ 0) (j' : Fin A.nn) :
    (A.hol j).symm w ≠ A.node j' := by
  have ht : w ∈ (A.hol j).target := by rw [hF.target]; trivial
  intro h
  by_cases hj : j' = j
  · subst hj
    refine hw ?_
    rw [← (A.hol j').right_inv ht, h]
    exact (A.isHol j').2.1
  · exact hF.apart j j' hj (h ▸ (A.hol j).map_target ht)

/-- **The neck representatives** of a continuous section which is locally `H^k` off the nodal points
and of class `(k, δ)` at the nodal point `j` lie in `H^{k,δ}`, for stereographic neck charts with
`s₀ = 0`. -/
theorem g1ydS_neck (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (hc : Continuous η)
    (hη : ∀ y, (∀ j, y ≠ A.node j) → SobInvHloc k η y) (j : Fin A.nn) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcl : sphereNode.IsClassNear (E := E) k δ η (A.node j)) (l : Fin (Module.finrank ℝ E)) :
    ∃ u : H k hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep A j l η := by
  obtain ⟨φ₀, hφ₀, s₀, hs₀, hH₀⟩ := hcl
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at hH₀
  obtain ⟨s₁, hs₁, -, hH⟩ := g1yd_class_chart hδ hφ₀ (A.isHol j) hc (fun p hp => (hs₀ p hp).1)
    hH₀ 1
  obtain ⟨⟨s, hs, hh⟩, h0⟩ := hS j
  set φ := A.hol j with hφdef
  have hφc : Continuous φ.symm := gwIsoKI_continuous_symm hF j
  have hg : ∀ w : ℂ, w ≠ 0 → SobInvAt sobInv_Lℂ k (η ∘ φ.symm) w := fun w hw => by
    have h1 := hη _ (g1ydS_symm_ne hF j hw)
    rw [← hφdef, show φ = holChart s hs from hh] at h1
    have hy : (holChart s hs).symm w ∈ (holChart s hs).source :=
      (holChart s hs).map_target (mem_univ w)
    have h2 := (sobInvHloc_iff_hol s hs hy η).1 h1
    rw [(holChart s hs).right_inv (mem_univ w)] at h2
    rw [show φ = holChart s hs from hh]
    exact h2
  have hgP : ∀ p, SobInvAt saGL k (fun p => η (φ.symm (expPolar p))) p := fun p =>
    gwIsoIR_sobInvAt_expPolar (hg (expPolar p) (Complex.exp_ne_zero _))
  set q := crd l (η (A.node j))
  set G : ℝ × ℝ → ℝ := fun p => crdL l (η (φ.symm (expPolar p))) - q with hGdef
  have hGs : ∀ p, SobInvAt saGL k G p := fun p =>
    ((gwIsoIR_sobInvAt_clm (hgP p) (crdL l)).add (sobInvAt_const saGL (-q) p)).congr
      (Eventually.of_forall fun _ => by simp [hGdef, sub_eq_add_neg])
  have hGc : Continuous G :=
    ((crdL l).continuous.comp (hc.comp (hφc.comp continuous_expPolar))).sub continuous_const
  have hFe : neckRep A j l η = fun p => Real.smoothTransition p.1 * G p := by
    funext p
    simp only [neckRep, neckConst, gwIso_tcc, h0, add_zero, hGdef, crdL_apply]
    rfl
  -- the end of the neck
  have hG₁ : MemH k δ fun p => Real.smoothTransition (p.1 - s₁) * G p := by
    have := hH (crdL l)
    simp only [map_sub] at this
    exact this
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := η) hc.continuousOn
  have hb : ∀ p, |Real.smoothTransition (p.1 - s₁) * G p| ≤ ‖crdL (E := E) l‖ * (C + C) :=
    fun p => by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      have h1 : |G p| ≤ ‖crdL (E := E) l‖ * (C + C) := by
        have e : G p = crdL l (η (φ.symm (expPolar p)) - η (A.node j)) := by
          rw [map_sub]; rfl
        rw [e, ← Real.norm_eq_abs]
        refine ((crdL l).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (norm_sub_le _ _).trans (add_le_add (hC _ (mem_univ _)) (hC _ (mem_univ _)))
      calc _ ≤ 1 * |G p| :=
            mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (abs_nonneg _)
        _ = |G p| := one_mul _
        _ ≤ _ := h1
  have hL := areaR_memLp hδ (((Real.smoothTransition.continuous.comp
    (continuous_fst.sub continuous_const)).mul hGc)) hb hG₁
  set u₁ : H k hδ := ⟨hL.toLp _, memH_congr hG₁ hL.coeFn_toLp.symm⟩
  have hu₁ : (H.val u₁ : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => Real.smoothTransition (p.1 - s₁) * G p := hL.coeFn_toLp
  -- the compact part of the neck
  set F₂ : ℝ × ℝ → ℝ := fun p =>
    (Real.smoothTransition p.1 * (1 - Real.smoothTransition (p.1 - s₁))) * G p with hF₂
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      Real.smoothTransition p.1 * (1 - Real.smoothTransition (p.1 - s₁)) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)))
  have hF₂s : ∀ p, SobInvAt saGL k F₂ p := fun p =>
    (hGs p).smul (Eventually.of_forall fun _ => hsm.contDiffAt)
  have hF₂0 : ∀ x : ℝ × ℝ, x.1 ∉ Icc 0 (s₁ + 1) → F₂ x = 0 := by
    intro x hx
    rcases lt_or_ge x.1 0 with h | h
    · simp only [hF₂, Real.smoothTransition.zero_of_nonpos h.le, zero_mul]
    · have hx1 : s₁ + 1 < x.1 := by
        by_contra hcon; exact hx ⟨h, not_lt.1 hcon⟩
      simp only [hF₂, Real.smoothTransition.one_of_one_le (show 1 ≤ x.1 - s₁ by linarith),
        sub_self, mul_zero, zero_mul]
  have hper : ∀ s t (n : ℤ), F₂ (s, t + n) = F₂ (s, t) := fun s t n => by
    simp only [hF₂, hGdef, expPolar_add_int]
  obtain ⟨u₂, hu₂⟩ := gwIsoIL_good_per hper hF₂0 hF₂s hδ
  refine ⟨u₁ + u₂, ?_⟩
  rw [hFe]
  filter_upwards [val_add_ae u₁ u₂, hu₁, hu₂] with p e₀ e₁ e₂
  rw [e₀, e₁, e₂]
  simp only [hF₂]
  by_cases hp : p.1 ≤ s₁
  · rw [Real.smoothTransition.zero_of_nonpos (show p.1 - s₁ ≤ 0 by linarith)]; ring
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 by linarith)]; ring

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : SectionsDense A δ h0 hmono)

/-- The blocks of a map of class `(3, δ₀)`. -/
def g1ydS_blocks (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (hc : Continuous η)
    (hη : ∀ y, (∀ j, y ≠ A.node j) → SobInvHloc (3 + 0) η y)
    (hcl : ∀ j, sphereNode.IsClassNear (E := E) (3 + 0) (δ 0) η (A.node j)) :
    (blocks A δ h0 hmono) 0 :=
  (fun il => (g1ydS_disc hF hη il.1 il.2 (Neck.δ_nonneg δ h0 hmono 0)).choose,
    fun jl => (crd jl.2 (η (A.node jl.1)), (g1ydS_neck hS hF hc hη jl.1
      (Neck.δ_nonneg δ h0 hmono 0) (hcl jl.1) jl.2).choose))

theorem g1ydS_isRep (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (hc : Continuous η)
    (hη : ∀ y, (∀ j, y ≠ A.node j) → SobInvHloc (3 + 0) η y)
    (hcl : ∀ j, sphereNode.IsClassNear (E := E) (3 + 0) (δ 0) η (A.node j)) :
    IsRep (A := A) η (g1ydS_blocks (h0 := h0) (hmono := hmono) hS hF hc hη hcl) := by
  refine ⟨fun i l => ?_, fun j l => ⟨rfl, ?_⟩⟩
  · exact (g1ydS_disc hF hη i l (Neck.δ_nonneg δ h0 hmono 0)).choose_spec
  · exact (g1ydS_neck hS hF hc hη j (Neck.δ_nonneg δ h0 hmono 0) (hcl j) l).choose_spec

/-- A continuous section with matching values which is represented by a tuple of blocks is `η_v`. -/
theorem g1ydS_exists_of_rep {b : (blocks A δ h0 hmono) 0} (hc : Continuous η)
    (hm : IsMatchingSection sphereNode η) (hb : IsRep (A := A) η b) :
    ∃ v : (sectionSc A δ h0 hmono hD) 0, gwIsoU_eta hD v = η := by
  have hcs : IsContSection (X := sphereNode) (fun _ => (0 : E)) η :=
    (nodeQ_isContSection_const (0 : E) _).2 hc
  have hs : b ∈ sectionsSub A δ h0 hmono := ⟨η, hcs, hm, hb⟩
  have hu : Continuous fun _ : sphereNode.S => (0 : E) := continuous_const
  have hmem : b ∈ sectionSpace A δ h0 hmono :=
    (sectionSpace_eq_sectionsSub hu A δ h0 hmono).symm ▸ hs
  exact ⟨⟨b, (ScBanach.mem_levelSub _).2 hmem⟩,
    gwIsoU_eq_of_isRep (gwIsoU_eta_spec hD _).1 hcs (gwIsoU_eta_spec hD _).2.2 hb⟩

/-- **Every map of class `(3, δ₀)` on the nodal sphere is a section `η_v`**: for a continuous
`η : S² → E` with equal values at the two nodal points, locally `H³` at the other points and of
class `(3, δ₀)` at the nodal points, there is `v ∈ H^{3,δ₀}_c` with `η = η_v`; it is unique by
`gwIsoU_eta_inj`. -/
theorem g1ydS_exists_eta (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (hc : Continuous η)
    (hη : ∀ y, (∀ p ∈ sphereNode.nodes, y ∉ p) → SobInvHloc 3 η y)
    (hcl : ∀ p ∈ sphereNode.nodes, ∀ x ∈ p, sphereNode.IsClassNear (E := E) 3 (δ 0) η x)
    (hm : IsMatchingSection sphereNode η) :
    ∃ v : (sectionSc A δ h0 hmono hD) 0, gwIsoU_eta hD v = η := by
  have hη' : ∀ y, (∀ j, y ≠ A.node j) → SobInvHloc (3 + 0) η y := fun y hy =>
    hη y fun p hp hyp => by
      obtain ⟨j, hj⟩ := A.nodal_node p hp y hyp
      exact hy j hj.symm
  have hcl' : ∀ j, sphereNode.IsClassNear (E := E) (3 + 0) (δ 0) η (A.node j) := fun j => by
    obtain ⟨p, hp, hj⟩ := A.node_nodal j
    exact hcl p hp _ hj
  exact g1ydS_exists_of_rep hD hc hm (g1ydS_isRep hS hF hc hη' hcl')

end Sphere

end GWMemoir
