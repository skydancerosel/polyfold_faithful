import GWMemoir.S2DegEtaBlk
import GWMemoir.S2EtaMul

/-!
# The change of frame `C = Γ⁻¹ D ex` at a small smooth section of `u*TS²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at a smooth point `η` of the ball, at a smooth centre `u` on `sphere3`.  With

  `C(q) = Γ(ex(u q, η q), u q)⁻¹ ∘ D ex_{u q}(η q)`  (`s2Cg`),

an endomorphism of `T_{u q}S²`, the first-order part of `D f_u(η)` is the first-order part of
`D f_u(0)` applied to `C ξ`.  Here, with the point read in the chart at `z` and the value in the
chart at `u(z)`:

* `s2CT`: `C` read in the two charts, `Γ̃⁻¹ D₂ s2E` at `(U x, c̃ x)`; **`s2CT_eq`**: it is
  `T_{u q → u z} ∘ C(q) ∘ T_{u z → u q}` (from `GWMemoir.s2CT_eq` at the constant section);
* `s2Good2`, `exists_s2_eps2`, `S2EtaSmall`, `s2EtaRad`, **`s2_small_of_etaRad`**;
* `s2KM`, `s2KMi`: `Ψ_u C Ψ_u⁻¹ + P₂ ∘ u` and `Ψ_u C⁻¹ Ψ_u⁻¹ + P₂ ∘ u` on `ℂ²`, inverse to each
  other and smooth for a small `η` with smooth chart readings (`isSmoothMat_s2KM`);
* **`s2MIso`**: `ξ ↦ C ξ` as an sc-isomorphism of `H^{3,δ₀}_c(S², u*TS²)`, `Ψ_u⁻¹ M_K Ψ_u`;
  `s2MIso_isRep`;
* **`s2_smooth_rep`**: a smooth point of the section space represents `Ψ_u⁻¹ ζ` for a smooth
  `ζ : S² → ℂ²`, whose chart readings are smooth on the domain of `U` (`contDiffOn_s2C_psi`).

At `u = id` this is `GWMemoir.S2EtaMul`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

namespace S2DegLin

/-! ## 1. The endomorphism `C` and its chart readings -/

section Cg

variable (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2)

/-- **`C(q) = Γ(ex(u q, η q), u q)⁻¹ ∘ D ex_{u q}(η q)`.** -/
def s2Cg (η : Section E2 sphere3) (q : S2) : E2 →L[ℝ] E2 :=
  Ring.inverse (ncM_localAddition.transport J (u q) (η q)) ∘L ncM_localAddition.dex (u q) (η q)

/-- `C` read in two charts: `Γ̃(U x, c̃ x)⁻¹ ∘ D₂ s2E (U x, c̃ x)`. -/
def s2CT (z : S2) (η : Section E2 sphere3) (x : E2) : E2 →L[ℝ] E2 :=
  Ring.inverse (s2Gam J (u z) (s2Y u z (x, s2C u z η x))) ∘L
    s2D2 (u z) (s2Y u z (x, s2C u z η x))

variable {u}

/-- The chart reading at the centre `u z` of the constant section `η q`. -/
lemma s2C_const {z : S2} (η : Section E2 sphere3) {x : E2} (hx : x ∈ s2UDom u z) :
    GWMemoir.s2C (u z) (fun _ => η ((extChartAt 𝓘(ℝ, E2) z).symm x)) (s2U u z x) =
      s2C u z η x := by
  simp only [GWMemoir.s2C, s2C]
  rw [s2U_symm hx]

lemma s2CT_const {z : S2} (η : Section E2 sphere3) {x : E2} (hx : x ∈ s2UDom u z) :
    GWMemoir.s2CT J (u z) (fun _ => η ((extChartAt 𝓘(ℝ, E2) z).symm x)) (s2U u z x) =
      s2CT J u z η x := by
  simp only [GWMemoir.s2CT, s2CT, s2Y]
  rw [s2C_const η hx]

/-- **The chart reading of `C`**: `C̃(x) = T_{u q → u z} ∘ C(q) ∘ T_{u z → u q}`,
`q = φ_z⁻¹ x`. -/
theorem s2CT_eq {z : S2} (η : Section E2 sphere3) {x : E2} (hx : x ∈ s2UDom u z)
    (hdom : s2Y u z (x, s2C u z η x) ∈ s2Dom (u z)) :
    s2CT J u z η x = tangentCoordChange 𝓘(ℝ, E2) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u z)
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        s2Cg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
      tangentCoordChange 𝓘(ℝ, E2) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x))
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) := by
  have hd : (s2U u z x, GWMemoir.s2C (u z) (fun _ => η ((extChartAt 𝓘(ℝ, E2) z).symm x))
      (s2U u z x)) ∈ s2Dom (u z) := by rw [s2C_const η hx]; exact hdom
  have h := GWMemoir.s2CT_eq J (u z) (fun _ => η ((extChartAt 𝓘(ℝ, E2) z).symm x)) hd
  rw [s2CT_const J η hx, s2U_symm hx] at h
  exact h

/-- The inverse of the chart reading is the chart reading of the inverse. -/
theorem s2CT_inv_eq {z : S2} (η : Section E2 sphere3) {x : E2} (hx : x ∈ s2UDom u z)
    (hdom : s2Y u z (x, s2C u z η x) ∈ s2Dom (u z)) :
    Ring.inverse (s2CT J u z η x) =
      tangentCoordChange 𝓘(ℝ, E2) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u z)
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        Ring.inverse (s2Cg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      tangentCoordChange 𝓘(ℝ, E2) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x))
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) := by
  have hd : (s2U u z x, GWMemoir.s2C (u z) (fun _ => η ((extChartAt 𝓘(ℝ, E2) z).symm x))
      (s2U u z x)) ∈ s2Dom (u z) := by rw [s2C_const η hx]; exact hdom
  have h := GWMemoir.s2CT_inv_eq J (u z) (fun _ => η ((extChartAt 𝓘(ℝ, E2) z).symm x)) hd
  rw [s2CT_const J η hx, s2U_symm hx] at h
  exact h

end Cg

/-! ## 2. A neighbourhood of the zero section -/

section Good

variable (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2) (z : S2)

/-- Where `U` is defined and the transport and `D₂ s2E` at `(U x, c)` are invertible. -/
def s2Good2 : Set (E2 × E2) := (s2UDom u z ×ˢ univ) ∩ s2Y u z ⁻¹' GWMemoir.s2Good2 J (u z)

variable {J u z}

lemma isOpen_s2Good2 (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) : IsOpen (s2Good2 J u z) :=
  (contDiffOn_s2Y hu z).continuousOn.isOpen_inter_preimage
    ((isOpen_s2UDom hu.continuous z).prod isOpen_univ) (GWMemoir.isOpen_s2Good2 J (u z))

lemma s2Good2_sub {xc : E2 × E2} (h : xc ∈ s2Good2 J u z) : xc ∈ s2Good J u z :=
  ⟨h.1, h.2.1⟩

variable (J)

/-- **One size for all discs.** -/
theorem exists_s2_eps2 {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) :
    ∃ ε₀ > 0, ∀ i, ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ →
      (sphere3.place (A.center i) (A.ε i) p, c) ∈ s2Good2 J u (A.center i) := by
  have hK : ∀ i, IsCompact (s2U u (A.center i) ''
      (sphere3.place (A.center i) (A.ε i) '' KP)) :=
    fun i => (isCompact_KP.image (continuous_place (A.center i) (A.ε i))).image_of_continuousOn
      ((contDiffOn_s2U hu (A.center i)).continuousOn.mono (by
        rintro _ ⟨p, hp, rfl⟩; exact place_mem_s2UDom hA i hp))
  choose e he h using fun i => GWMemoir.exists_s2Good2 J (u (A.center i)) (hK i)
  rcases isEmpty_or_nonempty (Fin A.nd) with hn | hn
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min e
    refine ⟨e i₀, he i₀, fun i p hp c hc => ⟨⟨place_mem_s2UDom hA i hp, trivial⟩, ?_⟩⟩
    exact h i _ (mem_image_of_mem _ (mem_image_of_mem _ hp)) c (hc.trans (hi₀ i))

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A)

/-- The size used on the ball: below `ε₀/2` and inside `s2Good2`. -/
def s2EtaEps : ℝ := min (exists_s2_eps2 J hu hA).choose (s2BlkEps J hu hA / 2)

lemma s2EtaEps_pos : 0 < s2EtaEps J hu hA :=
  lt_min (exists_s2_eps2 J hu hA).choose_spec.1 (half_pos (s2BlkEps_pos J hu hA))

/-- **The radius of the ball on which Proposition 4.23 is proved.** -/
def s2EtaRad : ℝ := s2EtaEps J hu hA / (s2SupK hu A hA + 1)

lemma s2EtaRad_pos : 0 < s2EtaRad J hu hA :=
  div_pos (s2EtaEps_pos J hu hA) (by linarith [s2SupK_nonneg hu A hA])

lemma s2EtaRad_le : s2EtaRad J hu hA ≤ s2Rad hu hA J :=
  div_le_div_of_nonneg_right (min_le_right _ _) (by linarith [s2SupK_nonneg hu A hA])

/-- **`η` is small on the discs**: on `KP` its chart readings stay in `s2Good2` and below
`ε₀/2`. -/
def S2EtaSmall (η : Section E2 sphere3) : Prop :=
  ∀ i, ∀ p ∈ KP, (sphere3.place (A.center i) (A.ε i) p,
      s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) ∈
        s2Good2 J u (A.center i) ∧
    ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J hu hA / 2

/-- **Sections in the ball of radius `s2EtaRad` are small.** -/
theorem s2_small_of_etaRad {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {η : Section E2 sphere3} (hc : IsContSection u η) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) (hv : ‖v‖ < s2EtaRad J hu hA) : S2EtaSmall J hu hA η := by
  intro i p hp
  have hK := s2SupK_nonneg hu A hA
  have h1 := s2_sup_bound hu hA hc hr i hp
  have h2 : s2SupK hu A hA * ‖v‖ ≤ s2EtaEps J hu hA := by
    have h3 : ‖v‖ * (s2SupK hu A hA + 1) < s2EtaEps J hu hA := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < s2SupK hu A hA + 1)).1 hv
      linarith
    nlinarith [norm_nonneg v]
  have h4 := h1.trans h2
  exact ⟨(exists_s2_eps2 J hu hA).choose_spec.2 i p hp _ (h4.trans (min_le_left _ _)),
    h4.trans (min_le_right _ _)⟩

end Good

/-! ## 3. The fields on `ℂ²` -/

section Fields

variable (u : sphere3.S → S2)

/-- `Ψ_u C Ψ_u⁻¹ + P₂ ∘ u` on `ℂ²`. -/
def s2KM (η : Section E2 sphere3) (y : sphere3.S) : C2 →L[ℝ] C2 :=
  s2Psi (u y) ∘L s2Cg jStd u η y ∘L s2PsiInv (u y) + P2 (u y)

/-- `Ψ_u C⁻¹ Ψ_u⁻¹ + P₂ ∘ u` on `ℂ²`. -/
def s2KMi (η : Section E2 sphere3) (y : sphere3.S) : C2 →L[ℝ] C2 :=
  s2Psi (u y) ∘L Ring.inverse (s2Cg jStd u η y) ∘L s2PsiInv (u y) + P2 (u y)

variable {u} {η : Section E2 sphere3}

lemma s2PsiInv_s2KM (y : sphere3.S) (v : E2) :
    s2PsiInv (u y) (s2KM u η y (s2Psi (u y) v)) = s2Cg jStd u η y v := by
  simp only [s2KM, _root_.add_apply, ContinuousLinearMap.comp_apply, s2PsiInv_s2Psi,
    P2_s2Psi, add_zero]

lemma s2PsiInv_s2KMi (y : sphere3.S) (v : E2) :
    s2PsiInv (u y) (s2KMi u η y (s2Psi (u y) v)) = Ring.inverse (s2Cg jStd u η y) v := by
  simp only [s2KMi, _root_.add_apply, ContinuousLinearMap.comp_apply, s2PsiInv_s2Psi,
    P2_s2Psi, add_zero]

end Fields

/-! ## 4. Smoothness of the fields -/

section Smooth

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) {η : Section E2 sphere3}

lemma s2_cover_chart (y : sphere3.S) : ∃ i, ∃ p ∈ KP,
    y = (extChartAt 𝓘(ℝ, E2) (A.center i : S2)).symm (sphere3.place (A.center i) (A.ε i) p) := by
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · exact ⟨i, p, discD_sub_KP (mem_discD_of_core hp), rfl⟩
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j

variable (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η) (s2UDom u z))

include hu hη in
lemma s2_contDiffAt_CT (J : AlmostComplexStructure E2 S2) (z : S2) {x₀ : E2}
    (h : (x₀, s2C u z η x₀) ∈ s2Good J u z) : ContDiffAt ℝ ∞ (s2CT J u z η) x₀ := by
  have hx₀ := s2Good_fst h
  have hn := (isOpen_s2UDom hu.continuous z).mem_nhds hx₀
  have hg : ContDiffAt ℝ ∞ (fun x : E2 => s2Y u z (x, s2C u z η x)) x₀ :=
    ((contDiffOn_s2U hu z).contDiffAt hn).prodMk ((hη z).contDiffAt hn)
  have hY := s2Good_Y h
  have h1 : ContDiffAt ℝ ∞ (fun x => Ring.inverse (s2Gam J (u z) (s2Y u z (x, s2C u z η x))))
      x₀ :=
    ((contDiffOn_s2GamInv J (u z)).contDiffAt (GWMemoir.isOpen_s2Good.mem_nhds hY)).comp
      (g := fun xc => Ring.inverse (s2Gam J (u z) xc)) x₀ hg
  have h2 : ContDiffAt ℝ ∞ (fun x => s2D2 (u z) (s2Y u z (x, s2C u z η x))) x₀ :=
    ((contDiffOn_s2D2 (u z)).contDiffAt ((isOpen_s2Dom (u z)).mem_nhds
      (s2Good_sub J (u z) hY))).comp (g := s2D2 (u z)) x₀ hg
  exact h1.clm_comp h2

lemma isUnit_s2CT (J : AlmostComplexStructure E2 S2) {z : S2} {x : E2}
    (h : (x, s2C u z η x) ∈ s2Good2 J u z) : IsUnit (s2CT J u z η x) := by
  have h1 : IsUnit (s2Gam J (u z) (s2Y u z (x, s2C u z η x))) := h.2.1.2
  exact (h1.ringInverse).mul h.2.2

include hu hη in
lemma s2_eventually_good (J : AlmostComplexStructure E2 S2) (z : S2) {x₀ : E2}
    (h : (x₀, s2C u z η x₀) ∈ s2Good J u z) : ∀ᶠ x in 𝓝 x₀, (x, s2C u z η x) ∈ s2Good J u z := by
  have hn := (isOpen_s2UDom hu.continuous z).mem_nhds (s2Good_fst h)
  exact (continuousAt_id.prodMk ((hη z).continuousOn.continuousAt hn)).preimage_mem_nhds
    ((isOpen_s2Good hu).mem_nhds h)

lemma s2KM_chart (z : S2) {x : E2} (h : (x, s2C u z η x) ∈ s2Good jStd u z) :
    s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      s2Cg jStd u η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
      s2PsiU u z x ∘L s2CT jStd u z η x ∘L s2PsiInvC (u z) (s2U u z x) := by
  have hx := s2Good_fst h
  have hq : u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  rw [s2CT_eq jStd η hx (s2Good_sub jStd (u z) (s2Good_Y h))]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [s2PsiU, s2PsiC, s2PsiInvC, ContinuousLinearMap.comp_apply, s2ci_eq, s2U_symm hx,
    s2_tcc_inv (u z) _ hq]

lemma s2KMi_chart (z : S2) {x : E2} (h : (x, s2C u z η x) ∈ s2Good jStd u z) :
    s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      Ring.inverse (s2Cg jStd u η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
      s2PsiU u z x ∘L Ring.inverse (s2CT jStd u z η x) ∘L s2PsiInvC (u z) (s2U u z x) := by
  have hx := s2Good_fst h
  have hq : u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  rw [s2CT_inv_eq jStd η hx (s2Good_sub jStd (u z) (s2Good_Y h))]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [s2PsiU, s2PsiC, s2PsiInvC, ContinuousLinearMap.comp_apply, s2ci_eq, s2U_symm hx,
    s2_tcc_inv (u z) _ hq]

include hu in
lemma isSmoothMat_P2u : IsSmoothMat fun y : sphere3.S => P2 (u y) := fun y =>
  ((isHoloProj_projK 2).smooth (u y)).comp y (hu y)

variable (hs : S2EtaSmall jStd hu hA η)

include hη hs in
/-- **`Ψ_u C Ψ_u⁻¹ + P₂ ∘ u` is smooth.** -/
theorem isSmoothMat_s2KM : IsSmoothMat (s2KM u η) := by
  intro y
  obtain ⟨i, p, hp, rfl⟩ := s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg := s2Good2_sub (hs i p hp).1
  have hn := (isOpen_s2UDom hu.continuous z).mem_nhds (s2Good_fst hg)
  have hc : ContDiffAt ℝ ∞ (fun x => s2PsiU u z x ∘L s2CT jStd u z η x ∘L
      s2PsiInvC (u z) (s2U u z x)) x₀ :=
    ((contDiffOn_s2PsiU hu z).contDiffAt hn).clm_comp ((s2_contDiffAt_CT hu hη jStd z hg).clm_comp
      ((contDiffOn_s2PsiInvU hu z).contDiffAt hn))
  have h1 : ContDiffAt ℝ ∞ (fun x => s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      s2Cg jStd u η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x))) x₀ := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [s2_eventually_good hu hη jStd z hg] with x hx
    exact s2KM_chart z hx
  have h2 := s2_contMDiffAt_of_chart
    (f := fun y => s2Psi (u y) ∘L s2Cg jStd u η y ∘L s2PsiInv (u y)) z h1
  exact h2.add (isSmoothMat_P2u hu _)

include hη hs in
/-- **`Ψ_u C⁻¹ Ψ_u⁻¹ + P₂ ∘ u` is smooth.** -/
theorem isSmoothMat_s2KMi : IsSmoothMat (s2KMi u η) := by
  intro y
  obtain ⟨i, p, hp, rfl⟩ := s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg2 := (hs i p hp).1
  have hg := s2Good2_sub hg2
  have hn := (isOpen_s2UDom hu.continuous z).mem_nhds (s2Good_fst hg)
  obtain ⟨w, hw⟩ := isUnit_s2CT jStd hg2
  have hinv : ContDiffAt ℝ ∞ (fun x => Ring.inverse (s2CT jStd u z η x)) x₀ := by
    have h2 : ContDiffAt ℝ ∞ Ring.inverse (s2CT jStd u z η x₀) := by
      rw [← hw]; exact contDiffAt_ringInverse ℝ (n := ∞) w
    exact h2.comp (f := s2CT jStd u z η) x₀ (s2_contDiffAt_CT hu hη jStd z hg)
  have hc : ContDiffAt ℝ ∞ (fun x => s2PsiU u z x ∘L Ring.inverse (s2CT jStd u z η x) ∘L
      s2PsiInvC (u z) (s2U u z x)) x₀ :=
    ((contDiffOn_s2PsiU hu z).contDiffAt hn).clm_comp
      (hinv.clm_comp ((contDiffOn_s2PsiInvU hu z).contDiffAt hn))
  have h1 : ContDiffAt ℝ ∞ (fun x => s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      Ring.inverse (s2Cg jStd u η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x))) x₀ := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [s2_eventually_good hu hη jStd z hg] with x hx
    exact s2KMi_chart z hx
  have h2 := s2_contMDiffAt_of_chart
    (f := fun y => s2Psi (u y) ∘L Ring.inverse (s2Cg jStd u η y) ∘L s2PsiInv (u y)) z h1
  exact h2.add (isSmoothMat_P2u hu _)

include hs in
/-- **`C(y)` is invertible at every point.** -/
theorem isUnit_s2Cg (y : sphere3.S) : IsUnit (s2Cg jStd u η y) := by
  obtain ⟨i, p, hp, rfl⟩ := s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg2 := (hs i p hp).1
  have hg := s2Good2_sub hg2
  have hx := s2Good_fst hg
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x₀
  have hq : u q ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  set UT := s2TccUnit (u z) (u q) hq
  have e : s2Cg jStd u η q = ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) *
      ((UT : E2 →L[ℝ] E2) * s2Cg jStd u η q * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ))) * UT := by
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have e2 : (UT : E2 →L[ℝ] E2) * s2Cg jStd u η q * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) =
      s2CT jStd u z η x₀ := by
    rw [s2CT_eq jStd η hx (s2Good_sub jStd (u z) (s2Good_Y hg))]
    have h1 : (UT : E2 →L[ℝ] E2) = tangentCoordChange 𝓘(ℝ, E2) (u q) (u z) (u q) := rfl
    have h2 : ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) =
        tangentCoordChange 𝓘(ℝ, E2) (u z) (u q) (u q) := rfl
    rw [h1, h2, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]
  rw [e2] at e
  change IsUnit (s2Cg jStd u η q)
  rw [e]
  exact ((UT⁻¹).isUnit.mul (isUnit_s2CT jStd hg2)).mul UT.isUnit

include hs in
lemma s2KMi_s2KM (y : sphere3.S) :
    (s2KMi u η y).comp (s2KM u η y) = ContinuousLinearMap.id ℝ C2 :=
  s2_KM_mul (B := fun _ => s2Cg jStd u η y)
    (B' := fun _ => Ring.inverse (s2Cg jStd u η y)) (u y)
    (Ring.inverse_mul_cancel _ (isUnit_s2Cg hu hA hs y))

include hs in
lemma s2KM_s2KMi (y : sphere3.S) :
    (s2KM u η y).comp (s2KMi u η y) = ContinuousLinearMap.id ℝ C2 :=
  s2_KM_mul (B := fun _ => Ring.inverse (s2Cg jStd u η y))
    (B' := fun _ => s2Cg jStd u η y) (u y)
    (Ring.mul_inverse_cancel _ (isUnit_s2Cg hu hA hs y))

end Smooth

/-! ## 5. The sc-isomorphism `ξ ↦ C ξ` -/

section Iso

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {η : Section E2 sphere3}
  (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η) (s2UDom u z)) (hs : S2EtaSmall jStd hu hA η)

/-- `ξ ↦ Ψ_u⁻¹ K Ψ_u ξ` as an sc-operator, for a smooth field `K` on `ℂ²` with smooth
inverse. -/
def s2MOp {K K' : sphere3.S → C2 →L[ℝ] C2} (hK : IsSmoothMat K) (hK' : IsSmoothMat K')
    (h : ∀ y, (K' y).comp (K y) = ContinuousLinearMap.id ℝ C2)
    (h' : ∀ y, (K y).comp (K' y) = ContinuousLinearMap.id ℝ C2) :
    ScOperator (s2SecSc hu hA δ h0 hmono) (s2SecSc hu hA δ h0 hmono) :=
  (S2Deg.degSSc hu hA δ h0 hmono).comp
    ((mulSc (S2Deg.cAtlas A) δ h0 hmono hK hK' h h').toScOperator.comp
      (S2Deg.degTSc hu hA δ h0 hmono))

lemma s2MOp_isRep {K K' : sphere3.S → C2 →L[ℝ] C2} (hK : IsSmoothMat K)
    (hK' : IsSmoothMat K') (h : ∀ y, (K' y).comp (K y) = ContinuousLinearMap.id ℝ C2)
    (h' : ∀ y, (K y).comp (K' y) = ContinuousLinearMap.id ℝ C2) {ξ : Section E2 sphere3}
    {v : (s2SecSc hu hA δ h0 hmono) 0} (hr : IsRep ξ v.1) :
    IsRep (fun y => s2PsiInv (u y) (K y (s2Psi (u y) (ξ y))))
      (s2MOp hu hA δ h0 hmono hK hK' h h' 0 v).1 :=
  S2Deg.degS_isRep hu A hA δ h0 hmono (isRep_mulSec (S2Deg.cAtlas A) δ h0 hmono hK
    (S2Deg.degT_isRep hu A hA δ h0 hmono hr))

include hs in
lemma s2MOp_inv (x : (s2SecSc hu hA δ h0 hmono) 0) :
    s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMi hu hA hη hs) (isSmoothMat_s2KM hu hA hη hs)
        (s2KM_s2KMi hu hA hs) (s2KMi_s2KM hu hA hs) 0
      (s2MOp hu hA δ h0 hmono (isSmoothMat_s2KM hu hA hη hs) (isSmoothMat_s2KMi hu hA hη hs)
        (s2KMi_s2KM hu hA hs) (s2KM_s2KMi hu hA hs) 0 x) = x := by
  obtain ⟨ξ, -, hr⟩ := s2_exists_rep hu hA δ h0 hmono x
  have h1 := s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KMi hu hA hη hs)
    (isSmoothMat_s2KM hu hA hη hs) (s2KM_s2KMi hu hA hs) (s2KMi_s2KM hu hA hs)
    (s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KM hu hA hη hs)
      (isSmoothMat_s2KMi hu hA hη hs) (s2KMi_s2KM hu hA hs) (s2KM_s2KMi hu hA hs) hr)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2KMi u η y (s2Psi (u y)
      (s2PsiInv (u y) (s2KM u η y (s2Psi (u y) (ξ y))))))) = ξ := funext fun y => by
    rw [s2PsiInv_s2KM, s2PsiInv_s2KMi, s2_inv_apply (isUnit_s2Cg hu hA hs y)]
  rw [e] at h1
  exact Subtype.ext (isRep_unique rfl h1 hr)

include hs in
lemma s2MOp_inv' (x : (s2SecSc hu hA δ h0 hmono) 0) :
    s2MOp hu hA δ h0 hmono (isSmoothMat_s2KM hu hA hη hs) (isSmoothMat_s2KMi hu hA hη hs)
        (s2KMi_s2KM hu hA hs) (s2KM_s2KMi hu hA hs) 0
      (s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMi hu hA hη hs) (isSmoothMat_s2KM hu hA hη hs)
        (s2KM_s2KMi hu hA hs) (s2KMi_s2KM hu hA hs) 0 x) = x := by
  obtain ⟨ξ, -, hr⟩ := s2_exists_rep hu hA δ h0 hmono x
  have h1 := s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KM hu hA hη hs)
    (isSmoothMat_s2KMi hu hA hη hs) (s2KMi_s2KM hu hA hs) (s2KM_s2KMi hu hA hs)
    (s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KMi hu hA hη hs)
      (isSmoothMat_s2KM hu hA hη hs) (s2KM_s2KMi hu hA hs) (s2KMi_s2KM hu hA hs) hr)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2KM u η y (s2Psi (u y)
      (s2PsiInv (u y) (s2KMi u η y (s2Psi (u y) (ξ y))))))) = ξ := funext fun y => by
    rw [s2PsiInv_s2KMi, s2PsiInv_s2KM, s2_apply_inv (isUnit_s2Cg hu hA hs y)]
  rw [e] at h1
  exact Subtype.ext (isRep_unique rfl h1 hr)

/-- **`ξ ↦ C ξ` is an sc-isomorphism of the section space at `u`.** -/
def s2MIso : ScIso (s2SecSc hu hA δ h0 hmono) (s2SecSc hu hA δ h0 hmono) :=
  s2EtaIsoOf (s2MOp hu hA δ h0 hmono (isSmoothMat_s2KM hu hA hη hs)
      (isSmoothMat_s2KMi hu hA hη hs) (s2KMi_s2KM hu hA hs) (s2KM_s2KMi hu hA hs))
    (s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMi hu hA hη hs) (isSmoothMat_s2KM hu hA hη hs)
      (s2KM_s2KMi hu hA hs) (s2KMi_s2KM hu hA hs))
    (s2MOp_inv hu hA δ h0 hmono hη hs) (s2MOp_inv' hu hA δ h0 hmono hη hs)

/-- **`s2MIso` maps the representatives of `ξ` to those of `C ξ`.** -/
theorem s2MIso_isRep {ξ : Section E2 sphere3} {v : (s2SecSc hu hA δ h0 hmono) 0}
    (hr : IsRep ξ v.1) :
    IsRep (fun y => s2Cg jStd u η y (ξ y)) (s2MIso hu hA δ h0 hmono hη hs 0 v).1 := by
  have h1 := s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KM hu hA hη hs)
    (isSmoothMat_s2KMi hu hA hη hs) (s2KMi_s2KM hu hA hs) (s2KM_s2KMi hu hA hs) hr
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2KM u η y (s2Psi (u y) (ξ y)))) =
      fun y => s2Cg jStd u η y (ξ y) := funext fun y => s2PsiInv_s2KM y (ξ y)
  rw [e] at h1
  exact h1

end Iso

/-! ## 6. Smooth points -/

section SmoothPts

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **A smooth point of the section space at `u` represents `Ψ_u⁻¹ ζ`** for a smooth
`ζ : S² → ℂ²`. -/
theorem s2_smooth_rep (x : (s2SecSc hu hA δ h0 hmono) 0)
    (hx : x ∈ (s2SecSc hu hA δ h0 hmono).smooth) :
    ∃ ζ : sphere3.S → C2, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, C2) ∞ ζ ∧
      IsRep (fun y => s2PsiInv (u y) (ζ y)) x.1 := by
  have h1 := (S2Deg.degTSc hu hA δ h0 hmono).map_smooth hx
  set y := S2Deg.degTSc hu hA δ h0 hmono 0 x
  obtain ⟨ζ, hζ, he⟩ := ncJ_smoothPts (A := S2Deg.cAtlas A) δ h0 hmono y h1
  refine ⟨ζ, hζ, ?_⟩
  have h3 := S2Deg.degS_isRep hu A hA δ h0 hmono
    (isRep_smoothBlocks (S2Deg.cAtlas A) δ h0 hmono hζ)
  have h4 : S2Deg.degSSc hu hA δ h0 hmono 0 y = x := S2Deg.degST hu hA δ h0 hmono x
  have h5 : (S2Deg.degSSc hu hA δ h0 hmono 0 y).1 = S2Deg.degSL hu A hA δ h0 hmono 0
      (smoothBlocks (S2Deg.cAtlas A) δ h0 hmono hζ) := by
    rw [he]; rfl
  rw [← h4, h5]
  exact h3

include hu in
/-- The chart readings of `Ψ_u⁻¹ ζ` are smooth on the domain of `U` for a smooth `ζ`. -/
theorem contDiffOn_s2C_psi {ζ : sphere3.S → C2} (hζ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, C2) ∞ ζ)
    (z : S2) :
    ContDiffOn ℝ ∞ (s2C u z fun y => s2PsiInv (u y) (ζ y)) (s2UDom u z) := by
  have h1 : ContDiff ℝ ∞ fun x => ζ (s2ci z x) :=
    contMDiff_iff_contDiff.1 (hζ.comp (contMDiff_s2ci z))
  refine ((contDiffOn_s2PsiInvU hu z).clm_apply h1.contDiffOn).congr fun x hx => ?_
  exact (s2PsiInvU_eq hx (ζ (s2ci z x))).symm

include hu in
/-- `Ψ_u⁻¹ ζ` is continuous for a smooth `ζ`. -/
lemma isContSection_psi {ζ : sphere3.S → C2} (hζ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, C2) ∞ ζ) :
    IsContSection u fun y => s2PsiInv (u y) (ζ y) :=
  S2Deg.isCont_S hu (ncJ_isContSection hζ.continuous)

end SmoothPts

end S2DegLin

end GWMemoir
