import GWMemoir.S2EtaBlk

/-!
# The change of frame `C = Γ⁻¹ D ex` at a small smooth section of `TS²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at a smooth point `η` of the ball, `u = id` on `sphere3`.  The first-order part of
`D f_u(η)` is `ξ ↦ Γ⁻¹ ½ (D ex_q(η) dξ + J D ex_q(η) dξ j)`.  With

  `C(q) = Γ(ex(q, η q), q)⁻¹ ∘ D ex_q(η q)`  (`s2Cg`),

a bundle endomorphism of `TS²` (complex transport: `Γ⁻¹ J(ex) = J(q) Γ⁻¹`), this is
`½ (C dξ + J C dξ j)`, the first-order part of `D f_u(0)` applied to `C ξ`.  Here:

* `s2CT`: `C` read in the chart at `z`, `Γ̃⁻¹ D₂ s2E`; **`s2CT_eq`**: it is
  `T_{q → z} ∘ C(q) ∘ T_{z → q}`;
* `s2Good2`, `exists_s2_eps2`: the transport and `D₂ s2E` are invertible near the zero section,
  uniformly on the discs; `S2EtaSmall` asks the section to stay there on `KP`;
* `s2KM`, `s2KMi`: `Ψ C Ψ⁻¹ + P₂` and `Ψ C⁻¹ Ψ⁻¹ + P₂` on `ℂ²`, inverse to each other and smooth
  for a smooth small `η` (`isSmoothMat_s2KM`, `isSmoothMat_s2KMi`);
* **`s2MIso`**: `ξ ↦ C ξ` as an sc-isomorphism of `H^{3,δ₀}_c(S², TS²)`, `Ψ⁻¹ M_K Ψ`, with
  `s2MIso_isRep`: it maps the representatives of `ξ` to those of `C ξ`;
* **`s2_smooth_rep`**: a smooth point of the section space represents `Ψ⁻¹ ζ` for a smooth
  `ζ : S² → ℂ²`, whose chart readings are smooth (`contDiff_s2C_psi`);
* `s2EtaRad`, **`s2_small_of_etaRad`**: on the ball of radius `s2EtaRad` the represented sections
  are small in this sense.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The endomorphism `C` and its chart readings -/

section Cg

variable (J : AlmostComplexStructure E2 S2)

/-- **`C(q) = Γ(ex(q, η q), q)⁻¹ ∘ D ex_q(η q)`.** -/
def s2Cg (η : Section E2 sphere3) (q : S2) : E2 →L[ℝ] E2 :=
  Ring.inverse (ncM_localAddition.transport J q (η q)) ∘L ncM_localAddition.dex q (η q)

/-- `C` read in the chart at `z`: `Γ̃(x, c̃ x)⁻¹ ∘ D₂ s2E (x, c̃ x)`. -/
def s2CT (z : S2) (η : Section E2 sphere3) (x : E2) : E2 →L[ℝ] E2 :=
  Ring.inverse (s2Gam J z (x, s2C z η x)) ∘L s2D2 z (x, s2C z η x)

/-- **The chart reading of `C`**: `C̃_z(x) = T_{q → z} ∘ C(q) ∘ T_{z → q}`, `q = ψ⁻¹ x`. -/
theorem s2CT_eq (z : S2) (η : Section E2 sphere3) {x : E2}
    (hdom : (x, s2C z η x) ∈ s2Dom z) :
    s2CT J z η x = tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
        ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L s2Cg J η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
      tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
        ((extChartAt 𝓘(ℝ, E2) z).symm x) := by
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x
  have hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source := s2_symm_mem_source z x
  have he : s2Ex z (x, s2C z η x) = ncM_localAddition.ex ⟨q, η q⟩ := s2Ex_s2C z η x
  have hes : ncM_localAddition.ex ⟨q, η q⟩ ∈ (extChartAt 𝓘(ℝ, E2) z).source := by
    rw [← he]; exact hdom
  set UB := s2TccUnit z (ncM_localAddition.ex ⟨q, η q⟩) hes
  set UT := s2TccUnit z q hq
  have hG : s2Gam J z (x, s2C z η x) =
      (UB : E2 →L[ℝ] E2) * ncM_localAddition.transport J q (η q) * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) := by
    rw [s2Gam_eq J z hdom]
    change _ = (tangentCoordChange 𝓘(ℝ, E2) (ncM_localAddition.ex ⟨q, η q⟩) z
      (ncM_localAddition.ex ⟨q, η q⟩)).comp ((ncM_localAddition.transport J q (η q)).comp
        (tangentCoordChange 𝓘(ℝ, E2) z q q))
    simp only [s2C_tcc, he]
    rfl
  have hD : s2D2 z (x, s2C z η x) =
      (UB : E2 →L[ℝ] E2) * ncM_localAddition.dex q (η q) * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) := by
    rw [s2D2_eq z hdom]
    change _ = (tangentCoordChange 𝓘(ℝ, E2) (ncM_localAddition.ex ⟨q, η q⟩) z
      (ncM_localAddition.ex ⟨q, η q⟩)).comp ((ncM_localAddition.dex q (η q)).comp
        (tangentCoordChange 𝓘(ℝ, E2) z q q))
    simp only [s2C_tcc, he]
    rfl
  have e : s2CT J z η x = (UT : E2 →L[ℝ] E2) *
      (Ring.inverse (ncM_localAddition.transport J q (η q)) * ncM_localAddition.dex q (η q)) *
        ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) := by
    rw [s2CT, hG, hD, s2_inverse_conj UB (UT⁻¹), inv_inv]
    change (UT : E2 →L[ℝ] E2) * Ring.inverse (ncM_localAddition.transport J q (η q)) *
      ((UB⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) *
        ((UB : E2 →L[ℝ] E2) * ncM_localAddition.dex q (η q) * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ))) = _
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [e]
  rfl

/-- The inverse of the chart reading is the chart reading of the inverse. -/
theorem s2CT_inv_eq (z : S2) (η : Section E2 sphere3) {x : E2}
    (hdom : (x, s2C z η x) ∈ s2Dom z) :
    Ring.inverse (s2CT J z η x) = tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
        ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
        Ring.inverse (s2Cg J η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
        ((extChartAt 𝓘(ℝ, E2) z).symm x) := by
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x
  have hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source := s2_symm_mem_source z x
  set UT := s2TccUnit z q hq
  have e : s2CT J z η x = (UT : E2 →L[ℝ] E2) * s2Cg J η q * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) := by
    rw [s2CT_eq J z η hdom]; rfl
  rw [e, s2_inverse_conj UT (UT⁻¹), inv_inv]
  rfl

end Cg

/-! ## 2. A neighbourhood of the zero section -/

section Good

variable (J : AlmostComplexStructure E2 S2) (z : S2)

/-- Where the transport and `D₂ s2E` are invertible. -/
def s2Good2 : Set (E2 × E2) := s2Good J z ∩ s2D2 z ⁻¹' {L | IsUnit L}

lemma isOpen_s2Good2 : IsOpen (s2Good2 J z) :=
  ((contDiffOn_s2D2 z).continuousOn.mono (s2Good_sub J z)).isOpen_inter_preimage
    isOpen_s2Good Units.isOpen

lemma zero_mem_s2Good2 (x : E2) : (x, (0 : E2)) ∈ s2Good2 J z := by
  refine ⟨⟨zero_mem_s2Dom z x, ?_⟩, ?_⟩
  · change IsUnit (s2Gam J z (x, 0)); rw [s2Gam_zero]; exact isUnit_one
  · change IsUnit (s2D2 z (x, 0)); rw [s2_D2_zero]; exact isUnit_one

lemma exists_s2Good2 {K : Set E2} (hK : IsCompact K) :
    ∃ ε₀ > 0, ∀ x ∈ K, ∀ c : E2, ‖c‖ ≤ ε₀ → (x, c) ∈ s2Good2 J z := by
  have hKW : K ×ˢ ({0} : Set E2) ⊆ s2Good2 J z := by
    rintro ⟨x, c⟩ ⟨-, hc⟩
    rw [mem_singleton_iff] at hc
    subst hc
    exact zero_mem_s2Good2 J z x
  obtain ⟨δ, hδ, hsub⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open
    (isOpen_s2Good2 J z) hKW
  refine ⟨δ, hδ, fun x hx c hc => hsub ?_⟩
  refine mem_cthickening_of_dist_le (x, c) (x, 0) δ _ ⟨hx, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self, dist_zero_right]
  exact max_le hδ.le hc

variable (A : SectionAtlas (E := E2) sphere3 ncMU)

/-- **One size for all discs.** -/
theorem exists_s2_eps2 :
    ∃ ε₀ > 0, ∀ i, ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ →
      (sphere3.place (A.center i) (A.ε i) p, c) ∈ s2Good2 J (A.center i) := by
  have hK : ∀ i, IsCompact (sphere3.place (A.center i) (A.ε i) '' KP) := fun i =>
    isCompact_KP.image (continuous_place (A.center i) (A.ε i))
  choose e he h using fun i => exists_s2Good2 J (A.center i) (hK i)
  rcases isEmpty_or_nonempty (Fin A.nd) with hn | hn
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min e
    exact ⟨e i₀, he i₀, fun i p hp c hc => h i _ (mem_image_of_mem _ hp) c (hc.trans (hi₀ i))⟩

/-- The size used on the ball: below `ε₀/2` and inside `s2Good2`. -/
def s2EtaEps : ℝ := min (exists_s2_eps2 J A).choose (s2BlkEps J A / 2)

lemma s2EtaEps_pos : 0 < s2EtaEps J A :=
  lt_min (exists_s2_eps2 J A).choose_spec.1 (half_pos (s2BlkEps_pos J A))

/-- **The radius of the ball on which Proposition 4.23 is proved.** -/
def s2EtaRad : ℝ := s2EtaEps J A / (s2SupK A + 1)

lemma s2EtaRad_pos : 0 < s2EtaRad J A :=
  div_pos (s2EtaEps_pos J A) (by linarith [s2SupK_nonneg A])

lemma s2EtaRad_le : s2EtaRad J A ≤ s2Rad J A :=
  div_le_div_of_nonneg_right (min_le_right _ _) (by linarith [s2SupK_nonneg A])

variable {A}

/-- **`η` is small on the discs**: on `KP` its chart readings stay in `s2Good2` and below
`ε₀/2`. -/
def S2EtaSmall (η : Section E2 sphere3) : Prop :=
  ∀ i, ∀ p ∈ KP, (sphere3.place (A.center i) (A.ε i) p,
      s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) ∈ s2Good2 J (A.center i) ∧
    ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J A / 2

/-- **Sections in the ball of radius `s2EtaRad` are small.** -/
theorem s2_small_of_etaRad {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {η : Section E2 sphere3} (hc : IsContSection ncMU η) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) (hv : ‖v‖ < s2EtaRad J A) : S2EtaSmall J (A := A) η := by
  intro i p hp
  have hK := s2SupK_nonneg A
  have h1 := s2_sup_bound hc hr i hp
  have h2 : s2SupK A * ‖v‖ ≤ s2EtaEps J A := by
    have h3 : ‖v‖ * (s2SupK A + 1) < s2EtaEps J A := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < s2SupK A + 1)).1 hv
      linarith
    nlinarith [norm_nonneg v]
  have h4 := h1.trans h2
  refine ⟨(exists_s2_eps2 J A).choose_spec.2 i p hp _ (h4.trans (min_le_left _ _)),
    h4.trans (min_le_right _ _)⟩

end Good

/-! ## 3. The fields on `ℂ²` -/

section Fields

variable {η : Section E2 sphere3}

/-- `Ψ C Ψ⁻¹ + P₂` on `ℂ²`. -/
def s2KM (η : Section E2 sphere3) (y : sphere3.S) : C2 →L[ℝ] C2 :=
  s2Psi y ∘L s2Cg jStd η y ∘L s2PsiInv y + P2 y

/-- `Ψ C⁻¹ Ψ⁻¹ + P₂` on `ℂ²`. -/
def s2KMi (η : Section E2 sphere3) (y : sphere3.S) : C2 →L[ℝ] C2 :=
  s2Psi y ∘L Ring.inverse (s2Cg jStd η y) ∘L s2PsiInv y + P2 y

lemma s2PsiInv_s2Psi_S (y : sphere3.S) (v : E2) : s2PsiInv y (s2Psi y v) = v :=
  s2PsiInv_s2Psi y v

lemma P2_s2Psi_S (y : sphere3.S) (v : E2) : P2 y (s2Psi y v) = 0 := P2_s2Psi y v

lemma s2PsiInv_P2_S (y : sphere3.S) (w : C2) : s2PsiInv y (P2 y w) = 0 := s2PsiInv_P2 y w

lemma s2Psi_s2PsiInv_S (y : sphere3.S) (w : C2) : s2Psi y (s2PsiInv y w) = w - P2 y w := by
  rw [s2Psi_s2PsiInv' y w]; rfl

lemma s2PsiInv_s2KM (y : sphere3.S) (v : E2) :
    s2PsiInv y (s2KM η y (s2Psi y v)) = s2Cg jStd η y v := by
  simp only [s2KM, _root_.add_apply, ContinuousLinearMap.comp_apply, s2PsiInv_s2Psi_S,
    P2_s2Psi_S, add_zero]

lemma s2PsiInv_s2KMi (y : sphere3.S) (v : E2) :
    s2PsiInv y (s2KMi η y (s2Psi y v)) = Ring.inverse (s2Cg jStd η y) v := by
  simp only [s2KMi, _root_.add_apply, ContinuousLinearMap.comp_apply, s2PsiInv_s2Psi_S,
    P2_s2Psi_S, add_zero]

lemma s2_P2_idem (y : sphere3.S) (w : C2) : P2 y (P2 y w) = P2 y w :=
  (isHoloProj_projK 2).idem_apply y w

lemma s2_KM_mul {B B' : sphere3.S → E2 →L[ℝ] E2} (y : sphere3.S)
    (h : (B' y).comp (B y) = ContinuousLinearMap.id ℝ E2) :
    (s2Psi y ∘L B' y ∘L s2PsiInv y + P2 y).comp (s2Psi y ∘L B y ∘L s2PsiInv y + P2 y) =
      ContinuousLinearMap.id ℝ C2 := by
  refine ContinuousLinearMap.ext fun w => ?_
  have hB : ∀ v, B' y (B y v) = v := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) h
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, map_add, s2PsiInv_s2Psi_S,
    P2_s2Psi_S, s2PsiInv_P2_S, map_zero, add_zero, zero_add, hB, s2_P2_idem,
    ContinuousLinearMap.id_apply, s2Psi_s2PsiInv_S]
  abel

end Fields

/-! ## 4. Smoothness of the fields -/

section Smooth

/-- A map on `S²` whose chart expression is smooth at `x₀` is smooth at `ψ⁻¹ x₀`. -/
lemma s2_contMDiffAt_of_chart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : S2 → F}
    (z : S2) {x₀ : E2}
    (h : ContDiffAt ℝ ∞ (fun x => f ((extChartAt 𝓘(ℝ, E2) z).symm x)) x₀) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f ((extChartAt 𝓘(ℝ, E2) z).symm x₀) := by
  set y := (extChartAt 𝓘(ℝ, E2) z).symm x₀
  have hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source := s2_symm_mem_source z x₀
  have hxy : extChartAt 𝓘(ℝ, E2) z y = x₀ :=
    (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z x₀)
  have hy' : y ∈ (chartAt E2 z).source := by rwa [extChartAt_source] at hy
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞
      ((fun x => f ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘ extChartAt 𝓘(ℝ, E2) z) y := by
    refine ContMDiffAt.comp y ?_ (contMDiffAt_extChartAt' hy')
    rw [hxy]; exact h.contMDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source z).mem_nhds hy] with y' hy''
  simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E2) z).left_inv hy'']

variable {A : SectionAtlas (E := E2) sphere3 ncMU} {η : Section E2 sphere3}

lemma s2_cover_chart (y : sphere3.S) : ∃ i, ∃ p ∈ KP,
    y = (extChartAt 𝓘(ℝ, E2) (A.center i : S2)).symm (sphere3.place (A.center i) (A.ε i) p) := by
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · exact ⟨i, p, discD_sub_KP (mem_discD_of_core hp), rfl⟩
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j

lemma s2_contDiffAt_CT (hη : ∀ z : S2, ContDiff ℝ ∞ (s2C z η)) (z : S2) {x₀ : E2}
    (h : (x₀, s2C z η x₀) ∈ s2Good J z) : ContDiffAt ℝ ∞ (s2CT J z η) x₀ := by
  have hg : ContDiff ℝ ∞ fun x : E2 => (x, s2C z η x) := contDiff_id.prodMk (hη z)
  have h1 : ContDiffAt ℝ ∞ (fun x => Ring.inverse (s2Gam J z (x, s2C z η x))) x₀ :=
    ((contDiffOn_s2GamInv J z).contDiffAt (isOpen_s2Good.mem_nhds h)).comp
      (g := fun xc => Ring.inverse (s2Gam J z xc)) x₀ hg.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun x => s2D2 z (x, s2C z η x)) x₀ :=
    ((contDiffOn_s2D2 z).contDiffAt ((isOpen_s2Dom z).mem_nhds (s2Good_sub J z h))).comp
      (g := s2D2 z) x₀ hg.contDiffAt
  exact h1.clm_comp h2

lemma isUnit_s2CT {z : S2} {x : E2} (h : (x, s2C z η x) ∈ s2Good2 J z) :
    IsUnit (s2CT J z η x) := by
  have h1 : IsUnit (s2Gam J z (x, s2C z η x)) := h.1.2
  exact (h1.ringInverse).mul h.2

lemma s2_eventually_dom (hη : ∀ z : S2, ContDiff ℝ ∞ (s2C z η)) (z : S2) {x₀ : E2}
    (h : (x₀, s2C z η x₀) ∈ s2Dom z) : ∀ᶠ x in 𝓝 x₀, (x, s2C z η x) ∈ s2Dom z :=
  (continuous_id.prodMk (hη z).continuous).continuousAt.preimage_mem_nhds
    ((isOpen_s2Dom z).mem_nhds h)

lemma s2KM_chart (z : S2) {x : E2} (hdom : (x, s2C z η x) ∈ s2Dom z) :
    s2Psi ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L s2Cg jStd η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
      s2PsiInv ((extChartAt 𝓘(ℝ, E2) z).symm x) =
      s2PsiC z x ∘L s2CT jStd z η x ∘L s2PsiInvC z x := by
  have hq := s2_symm_mem_source z x
  rw [s2CT_eq jStd z η hdom]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [s2PsiC, s2PsiInvC, ContinuousLinearMap.comp_apply, s2ci_eq, s2_tcc_inv z _ hq]

lemma s2KMi_chart (z : S2) {x : E2} (hdom : (x, s2C z η x) ∈ s2Dom z) :
    s2Psi ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
      Ring.inverse (s2Cg jStd η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      s2PsiInv ((extChartAt 𝓘(ℝ, E2) z).symm x) =
      s2PsiC z x ∘L Ring.inverse (s2CT jStd z η x) ∘L s2PsiInvC z x := by
  have hq := s2_symm_mem_source z x
  rw [s2CT_inv_eq jStd z η hdom]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [s2PsiC, s2PsiInvC, ContinuousLinearMap.comp_apply, s2ci_eq, s2_tcc_inv z _ hq]

variable (hη : ∀ z : S2, ContDiff ℝ ∞ (s2C z η)) (hs : S2EtaSmall jStd (A := A) η)

include hη hs in
/-- **`Ψ C Ψ⁻¹ + P₂` is smooth.** -/
theorem isSmoothMat_s2KM : IsSmoothMat (s2KM η) := by
  intro y
  obtain ⟨i, p, hp, rfl⟩ := s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg := (hs i p hp).1
  have hc : ContDiffAt ℝ ∞ (fun x => s2PsiC z x ∘L s2CT jStd z η x ∘L s2PsiInvC z x) x₀ :=
    (contDiff_s2PsiC z).contDiffAt.clm_comp ((s2_contDiffAt_CT hη z hg.1).clm_comp
      (contDiff_s2PsiInvC z).contDiffAt)
  have h1 : ContDiffAt ℝ ∞ (fun x => s2Psi ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
      s2Cg jStd η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
        s2PsiInv ((extChartAt 𝓘(ℝ, E2) z).symm x)) x₀ := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [s2_eventually_dom hη z (s2Good_sub jStd z hg.1)] with x hx
    exact s2KM_chart z hx
  have h2 := s2_contMDiffAt_of_chart
    (f := fun y => s2Psi y ∘L s2Cg jStd η y ∘L s2PsiInv y) z h1
  exact h2.add ((isHoloProj_projK 2).smooth _)

include hη hs in
/-- **`Ψ C⁻¹ Ψ⁻¹ + P₂` is smooth.** -/
theorem isSmoothMat_s2KMi : IsSmoothMat (s2KMi η) := by
  intro y
  obtain ⟨i, p, hp, rfl⟩ := s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg := (hs i p hp).1
  obtain ⟨u, hu⟩ := isUnit_s2CT hg
  have hinv : ContDiffAt ℝ ∞ (fun x => Ring.inverse (s2CT jStd z η x)) x₀ := by
    have h2 : ContDiffAt ℝ ∞ Ring.inverse (s2CT jStd z η x₀) := by
      rw [← hu]; exact contDiffAt_ringInverse ℝ (n := ∞) u
    exact h2.comp (f := s2CT jStd z η) x₀ (s2_contDiffAt_CT hη z hg.1)
  have hc : ContDiffAt ℝ ∞
      (fun x => s2PsiC z x ∘L Ring.inverse (s2CT jStd z η x) ∘L s2PsiInvC z x) x₀ :=
    (contDiff_s2PsiC z).contDiffAt.clm_comp (hinv.clm_comp (contDiff_s2PsiInvC z).contDiffAt)
  have h1 : ContDiffAt ℝ ∞ (fun x => s2Psi ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
      Ring.inverse (s2Cg jStd η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        s2PsiInv ((extChartAt 𝓘(ℝ, E2) z).symm x)) x₀ := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [s2_eventually_dom hη z (s2Good_sub jStd z hg.1)] with x hx
    exact s2KMi_chart z hx
  have h2 := s2_contMDiffAt_of_chart
    (f := fun y => s2Psi y ∘L Ring.inverse (s2Cg jStd η y) ∘L s2PsiInv y) z h1
  exact h2.add ((isHoloProj_projK 2).smooth _)

include hs in
/-- **`C(y)` is invertible at every point.** -/
theorem isUnit_s2Cg (y : sphere3.S) : IsUnit (s2Cg jStd η y) := by
  obtain ⟨i, p, hp, rfl⟩ := s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg := (hs i p hp).1
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x₀
  have hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source := s2_symm_mem_source z x₀
  set UT := s2TccUnit z q hq
  have e : s2Cg jStd η q = ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) * s2CT jStd z η x₀ * UT := by
    rw [s2CT_eq jStd z η (s2Good_sub jStd z hg.1)]
    change _ = ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) *
      ((UT : E2 →L[ℝ] E2) * s2Cg jStd η q * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ))) * UT
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  change IsUnit (s2Cg jStd η q)
  rw [e]
  exact ((UT⁻¹).isUnit.mul (isUnit_s2CT hg)).mul UT.isUnit

include hs in
lemma s2KMi_s2KM (y : sphere3.S) :
    (s2KMi η y).comp (s2KM η y) = ContinuousLinearMap.id ℝ C2 :=
  s2_KM_mul (B := s2Cg jStd η) (B' := fun y => Ring.inverse (s2Cg jStd η y)) y
    (Ring.inverse_mul_cancel _ (isUnit_s2Cg hs y))

include hs in
lemma s2KM_s2KMi (y : sphere3.S) :
    (s2KM η y).comp (s2KMi η y) = ContinuousLinearMap.id ℝ C2 :=
  s2_KM_mul (B := fun y => Ring.inverse (s2Cg jStd η y)) (B' := s2Cg jStd η) y
    (Ring.mul_inverse_cancel _ (isUnit_s2Cg hs y))

end Smooth

/-! ## 5. The sc-isomorphism `ξ ↦ C ξ` -/

section Iso

lemma s2_inv_apply {L : E2 →L[ℝ] E2} (h : IsUnit L) (v : E2) : Ring.inverse L (L v) = v :=
  congrArg (fun T : E2 →L[ℝ] E2 => T v) (Ring.inverse_mul_cancel L h)

lemma s2_apply_inv {L : E2 →L[ℝ] E2} (h : IsUnit L) (v : E2) : L (Ring.inverse L v) = v :=
  congrArg (fun T : E2 →L[ℝ] E2 => T v) (Ring.mul_inverse_cancel L h)

/-- Two sc-operators of `E` inverse to each other on level `0` give an sc-isomorphism. -/
def s2EtaIsoOf {E : ScBanach} (T S : ScOperator E E) (hST : ∀ x, S 0 (T 0 x) = x)
    (hTS : ∀ y, T 0 (S 0 y) = y) : ScIso E E where
  lvl m := ContinuousLinearEquiv.equivOfInverse (T m) (S m)
    (fun x => E.toBase_injective m (by
      rw [S.toBase_comm, T.toBase_comm]
      exact hST _))
    (fun y => E.toBase_injective m (by
      rw [T.toBase_comm, S.toBase_comm]
      exact hTS _))
  incl_comm m x := T.incl_comm m x

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {η : Section E2 sphere3}
  (hη : ∀ z : S2, ContDiff ℝ ∞ (s2C z η)) (hs : S2EtaSmall jStd (A := A) η)

/-- `ξ ↦ Ψ⁻¹ K Ψ ξ` as an sc-operator, for a smooth field `K` on `ℂ²` with smooth inverse. -/
def s2MOp {K K' : sphere3.S → C2 →L[ℝ] C2} (hK : IsSmoothMat K) (hK' : IsSmoothMat K')
    (h : ∀ y, (K' y).comp (K y) = ContinuousLinearMap.id ℝ C2)
    (h' : ∀ y, (K y).comp (K' y) = ContinuousLinearMap.id ℝ C2) :
    ScOperator (s2SecSc hA δ h0 hmono) (s2SecSc hA δ h0 hmono) :=
  (s2SSc hA δ h0 hmono).comp
    ((mulSc (s2AtlasC A) δ h0 hmono hK hK' h h').toScOperator.comp (s2TSc hA δ h0 hmono))

lemma s2MOp_isRep {K K' : sphere3.S → C2 →L[ℝ] C2} (hK : IsSmoothMat K)
    (hK' : IsSmoothMat K') (h : ∀ y, (K' y).comp (K y) = ContinuousLinearMap.id ℝ C2)
    (h' : ∀ y, (K y).comp (K' y) = ContinuousLinearMap.id ℝ C2) {ξ : Section E2 sphere3}
    {v : (s2SecSc hA δ h0 hmono) 0} (hr : IsRep ξ v.1) :
    IsRep (fun y => s2PsiInv y (K y (s2Psi y (ξ y)))) (s2MOp hA δ h0 hmono hK hK' h h' 0 v).1 :=
  s2S_isRep A δ h0 hmono (isRep_mulSec (s2AtlasC A) δ h0 hmono hK
    (s2T_isRep A δ h0 hmono hr))

include hs in
lemma s2MOp_inv (x : (s2SecSc hA δ h0 hmono) 0) :
    s2MOp hA δ h0 hmono (isSmoothMat_s2KMi hη hs) (isSmoothMat_s2KM hη hs) (s2KM_s2KMi hs)
        (s2KMi_s2KM hs) 0
      (s2MOp hA δ h0 hmono (isSmoothMat_s2KM hη hs) (isSmoothMat_s2KMi hη hs) (s2KMi_s2KM hs)
        (s2KM_s2KMi hs) 0 x) = x := by
  obtain ⟨ξ, -, hr⟩ := s2_exists_rep hA δ h0 hmono x
  have h1 := s2MOp_isRep hA δ h0 hmono (isSmoothMat_s2KMi hη hs) (isSmoothMat_s2KM hη hs)
    (s2KM_s2KMi hs) (s2KMi_s2KM hs) (s2MOp_isRep hA δ h0 hmono (isSmoothMat_s2KM hη hs)
      (isSmoothMat_s2KMi hη hs) (s2KMi_s2KM hs) (s2KM_s2KMi hs) hr)
  have e : (fun y : sphere3.S => s2PsiInv y (s2KMi η y (s2Psi y
      (s2PsiInv y (s2KM η y (s2Psi y (ξ y))))))) = ξ := funext fun y => by
    rw [s2PsiInv_s2KM, s2PsiInv_s2KMi, s2_inv_apply (isUnit_s2Cg hs y)]
  rw [e] at h1
  exact Subtype.ext (isRep_unique rfl h1 hr)

include hs in
lemma s2MOp_inv' (x : (s2SecSc hA δ h0 hmono) 0) :
    s2MOp hA δ h0 hmono (isSmoothMat_s2KM hη hs) (isSmoothMat_s2KMi hη hs) (s2KMi_s2KM hs)
        (s2KM_s2KMi hs) 0
      (s2MOp hA δ h0 hmono (isSmoothMat_s2KMi hη hs) (isSmoothMat_s2KM hη hs) (s2KM_s2KMi hs)
        (s2KMi_s2KM hs) 0 x) = x := by
  obtain ⟨ξ, -, hr⟩ := s2_exists_rep hA δ h0 hmono x
  have h1 := s2MOp_isRep hA δ h0 hmono (isSmoothMat_s2KM hη hs) (isSmoothMat_s2KMi hη hs)
    (s2KMi_s2KM hs) (s2KM_s2KMi hs) (s2MOp_isRep hA δ h0 hmono (isSmoothMat_s2KMi hη hs)
      (isSmoothMat_s2KM hη hs) (s2KM_s2KMi hs) (s2KMi_s2KM hs) hr)
  have e : (fun y : sphere3.S => s2PsiInv y (s2KM η y (s2Psi y
      (s2PsiInv y (s2KMi η y (s2Psi y (ξ y))))))) = ξ := funext fun y => by
    rw [s2PsiInv_s2KMi, s2PsiInv_s2KM, s2_apply_inv (isUnit_s2Cg hs y)]
  rw [e] at h1
  exact Subtype.ext (isRep_unique rfl h1 hr)

/-- **`ξ ↦ C ξ` is an sc-isomorphism of the section space at `u = id`.** -/
def s2MIso : ScIso (s2SecSc hA δ h0 hmono) (s2SecSc hA δ h0 hmono) :=
  s2EtaIsoOf (s2MOp hA δ h0 hmono (isSmoothMat_s2KM hη hs) (isSmoothMat_s2KMi hη hs)
      (s2KMi_s2KM hs) (s2KM_s2KMi hs))
    (s2MOp hA δ h0 hmono (isSmoothMat_s2KMi hη hs) (isSmoothMat_s2KM hη hs) (s2KM_s2KMi hs)
      (s2KMi_s2KM hs))
    (s2MOp_inv hA δ h0 hmono hη hs) (s2MOp_inv' hA δ h0 hmono hη hs)

/-- **`s2MIso` maps the representatives of `ξ` to those of `C ξ`.** -/
theorem s2MIso_isRep {ξ : Section E2 sphere3} {v : (s2SecSc hA δ h0 hmono) 0}
    (hr : IsRep ξ v.1) :
    IsRep (fun y => s2Cg jStd η y (ξ y)) (s2MIso hA δ h0 hmono hη hs 0 v).1 := by
  have h1 := s2MOp_isRep hA δ h0 hmono (isSmoothMat_s2KM hη hs) (isSmoothMat_s2KMi hη hs)
    (s2KMi_s2KM hs) (s2KM_s2KMi hs) hr
  have e : (fun y : sphere3.S => s2PsiInv y (s2KM η y (s2Psi y (ξ y)))) =
      fun y => s2Cg jStd η y (ξ y) := funext fun y => s2PsiInv_s2KM y (ξ y)
  rw [e] at h1
  exact h1

end Iso

/-! ## 6. Smooth points -/

section SmoothPts

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **A smooth point of the section space at `u = id` represents `Ψ⁻¹ ζ`** for a smooth
`ζ : S² → ℂ²`. -/
theorem s2_smooth_rep (x : (s2SecSc hA δ h0 hmono) 0) (hx : x ∈ (s2SecSc hA δ h0 hmono).smooth) :
    ∃ ζ : sphere3.S → C2, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, C2) ∞ ζ ∧
      IsRep (fun y => s2PsiInv y (ζ y)) x.1 := by
  have h1 := (s2SecIso hA δ h0 hmono).toScOperator.map_smooth hx
  set y := (s2SecIso hA δ h0 hmono).toScOperator 0 x
  have h2 : y.1 ∈ (secSc (s2AtlasC A) δ h0 hmono).smooth := by
    rw [ScScale.mem_smooth_iff] at h1 ⊢
    intro m
    obtain ⟨u, hu⟩ := h1 m
    refine ⟨u.1, ?_⟩
    rw [← hu]
    exact (ScBanach.ofSubspace_toBase_coe _ m u).symm
  obtain ⟨ζ, hζ, he⟩ := ncJ_smoothPts (A := s2AtlasC A) δ h0 hmono y.1 h2
  refine ⟨ζ, hζ, ?_⟩
  have h3 := s2S_isRep A δ h0 hmono (isRep_smoothBlocks (s2AtlasC A) δ h0 hmono hζ)
  have h4 : s2SSc hA δ h0 hmono 0 y.1 = x := s2ST hA δ h0 hmono x
  have h5 : (s2SSc hA δ h0 hmono 0 y.1).1 = s2SL A δ h0 hmono 0
      (smoothBlocks (s2AtlasC A) δ h0 hmono hζ) := by
    rw [he]; rfl
  rw [← h4, h5]
  exact h3

/-- The chart readings of `Ψ⁻¹ ζ` are smooth for a smooth `ζ`. -/
theorem contDiff_s2C_psi {ζ : sphere3.S → C2} (hζ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, C2) ∞ ζ) (z : S2) :
    ContDiff ℝ ∞ (s2C z fun y => s2PsiInv y (ζ y)) := by
  have h1 : ContDiff ℝ ∞ fun x => ζ (s2ci z x) :=
    contMDiff_iff_contDiff.1 (hζ.comp (contMDiff_s2ci z))
  exact (contDiff_s2PsiInvC z).clm_apply h1

/-- `Ψ⁻¹ ζ` is continuous for a smooth `ζ`. -/
lemma isContSection_psi {ζ : sphere3.S → C2} (hζ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, C2) ∞ ζ) :
    IsContSection ncMU fun y => s2PsiInv y (ζ y) :=
  s2_isCont_S (ncJ_isContSection hζ.continuous)

end SmoothPts

end GWMemoir
