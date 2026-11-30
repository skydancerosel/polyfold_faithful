import GWMemoir.S2JPullRep
import GWMemoir.S2JFredIdx

/-!
# Proposition 4.23 (1) for `J = Ψ^* j`, through the frame `dΨ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 4.6 (p. 101) for `f_u` (`GWMemoir.S2DegLin.s2F`, (4.2), p. 102) at a smooth
centre `u : S² → S²`, `Q = S²` with the structure `J = Ψ^* j` of a diffeomorphism `Ψ` of `S²`
(`GWMemoir.nodeKT_pullJ`), when the second centre `v = Ψ ∘ u` satisfies `P_k = P₂ ∘ v`.  For
`u = Ψ⁻¹ ∘ v` with `v` holomorphic for `j` the centre `u` is `J`-holomorphic; this covers the
centres `Ψ⁻¹` (`v = id`, `k = 2`), where `P₂ ∘ u` is not of the form `P_k`.  At a smooth point
`η₀` of the ball of radius `s2EtaRad`

  `D f_u(η₀) = K ∘ D_Z ∘ I ∘ M + S`,

with `M` the sc-isomorphism `ξ ↦ C ξ` of the section space at `u` (`s2MIsoC`), `I` the
sc-isomorphism `ξ ↦ dΨ ∘ ξ` to the section space at `v` (`exists_s2PSec`), `D_Z` the real
Cauchy–Riemann operator on `O(k)` at `v` for `j` (`GWMemoir.S2Deg.degCR`), `K` the
sc-isomorphism `ζ ↦ dΨ⁻¹ ∘ ζ` from the fibre for `j` at `v` to the fibre for `J` at `u`
(`s2PFib`) and `S` an sc⁺-operator (`s2EtaScP`).  So `D f_u(η₀)` is sc-Fredholm of index
`2 + 2k`, the index of `D_Z` at `v`.

The comparison is made on the linearizations only: the two sections `f_u` (for `J`, with the
radial local addition at `u`) and `f_v` (for `j`) are not compared as nonlinear maps, so no
comparison of local additions enters.

* **`s2DFvP_eq_add`**, `s2EtaBP_mem`, `s2EtaScP`;
* **`s2_derivOpAt_etaP`**: index `2 + 2k`;
* `s2_fderiv_isFredholm_etaP`, **`prop_4_23_s2F_etaP`**, `prop_4_25_s2F_etaP`,
  **`prop_4_8_s2F_etaP`**: Propositions 4.23, 4.25 and 4.8 on the ball.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

namespace S2J

/-! ## Composition with an sc-isomorphism between two spaces -/

section CompIso

variable {E E' F : ScBanach}

/-- **An sc-isomorphism `E' ≅ E` before an sc-Fredholm operator on `E`**: `T ∘ S` is sc-Fredholm
and `ind(T ∘ S) = ind(T)`. -/
theorem isScFredholm_comp_scIso' {T : ScOperator E F} (hT : IsScFredholm T) (S : ScIso E' E) :
    IsScFredholm (T.comp S.toScOperator) ∧ scIndex (T.comp S.toScOperator) = scIndex T := by
  obtain ⟨hF, hreg⟩ := isScFredholm_iff.1 hT
  have hu := IsFredholm.hasFiniteIndex hF
  have hv := HasFiniteIndex.equiv (S 0).toLinearEquiv
  have hc := hv.comp_and_linIndex hu
  have e0 : ((T.comp S.toScOperator) 0 : E' 0 →ₗ[ℝ] F 0) =
      (T 0 : E 0 →ₗ[ℝ] F 0) ∘ₗ ((S 0).toLinearEquiv : E' 0 →ₗ[ℝ] E 0) := rfl
  have hr : (LinearMap.range ((T.comp S.toScOperator) 0 : E' 0 →ₗ[ℝ] F 0) : Set (F 0)) =
      LinearMap.range (T 0 : E 0 →ₗ[ℝ] F 0) := by
    ext y
    simp only [LinearMap.coe_range, ContinuousLinearMap.coe_coe, mem_range]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨S 0 x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨(S 0).symm x, by simp⟩
  have hF' : ((T.comp S.toScOperator) 0).IsFredholm := by
    refine isFredholm_of_banach _ ?_ ?_ ?_
    · have := hc.1.finite_ker
      change FiniteDimensional ℝ (LinearMap.ker ((T.comp S.toScOperator) 0 : E' 0 →ₗ[ℝ] F 0))
      rw [e0]; exact this
    · rw [hr]; exact hF.isClosed_range
    · have := hc.1.finite_coker
      change (LinearMap.range ((T.comp S.toScOperator) 0 : E' 0 →ₗ[ℝ] F 0)).CoFG
      rw [e0]; exact this
  refine ⟨isScFredholm_of_isRegularizing hF' fun m e he => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hreg m (S 0 e) he
    refine ⟨(S m).symm y, ?_⟩
    rw [ScIso.symm_toBase_comm, hy]
    exact (S 0).symm_apply_apply e
  · change linIndex ((T.comp S.toScOperator) 0 : E' 0 →ₗ[ℝ] F 0) =
      linIndex (T 0 : E 0 →ₗ[ℝ] F 0)
    rw [e0, hc.2, linIndex_equiv, zero_add]

end CompIso

section Eta

variable {Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (hD : DiscsInChartsAt (s2Pv Ψ u) A) (G' : GlueData (reAtlasD (s2Pv Ψ u) A hD))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (s2Pv Ψ u y))
  {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀) (hZa : IsAntiZ (jC2.J 0) Z₀)
  {η₀ : Section E2 sphere3} (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η₀) (s2UDom u z))
  (hs : S2EtaSmall (nodeKT_pullJ Ψ jStd) hu hA η₀)

include hk hZa in
/-- **`D f_u(η₀) w = K (D_Z (I (M w))) + S w`** on level `0`, for `η₀` smooth and small,
continuous and represented by `x₀`, and `I` the sc-isomorphism `ξ ↦ dΨ ∘ ξ`. -/
theorem s2DFvP_eq_add (I : ScIso (s2SecSc hu hA δ h0 hmono)
      (s2SecSc (contMDiff_s2Pv hu) (discsInCharts_reAtlasD (hD := hD)) δ h0 hmono))
    (hI : ∀ (η : Section E2 sphere3) (v : (s2SecSc hu hA δ h0 hmono) 0),
      IsRep η v.1 → IsRep (A := reAtlasD (s2Pv Ψ u) A hD) (fun y => s2PL Ψ u y (η y))
        (I 0 v).1)
    {x₀ : (s2SecSc hu hA δ h0 hmono) 0} (hb : x₀ ∈ ball 0 (s2Rad hu hA (nodeKT_pullJ Ψ jStd)))
    (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1) (w : (s2SecSc hu hA δ h0 hmono) 0) :
    (s2DFv (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono hb w).1 =
      (s2PFib hu hA hD δ h0 hmono 0 (S2Deg.degCR (contMDiff_s2Pv hu)
        (discsInCharts_reAtlasD (hD := hD)) G' δ h0 hmono hk hZ hZa 0
          (I 0 (s2MIsoC hu hA δ h0 hmono hη hs 0 w)))).1 +
        s2EtaBP hu hA G δ h0 hmono hZ hη hD hs w.1 := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hu hA δ h0 hmono w
  have hr1 := s2MIsoC_isRep hu hA δ h0 hmono hη hs hr
  have hr2 := hI _ _ hr1
  have hc2 := isCont_bunD hu.continuous (bunSmoothD_PL (Ψ := Ψ) hu)
    (s2_isCont_CgJ hu hA hη hs hc)
  have h1 := s2CR_isFormRep (contMDiff_s2Pv hu) (discsInCharts_reAtlasD (hD := hD)) G' δ h0
    hmono hk hZ hZa hc2 hr2
  have h2 := s2PFib_isFormRep hu hA hD δ h0 hmono h1
  have h := isFormRep_unique δ h0 hmono
    (s2_isFormRep_DFvP_sub hu hA G δ h0 hmono hZ hη hD hs hb hc₀ hr₀ hc hr) h2
  rw [← h, sub_add_cancel]

include hk hZa G' in
lemma s2EtaBP_mem {x₀ : (s2SecSc hu hA δ h0 hmono) 0}
    (hb : x₀ ∈ ball 0 (s2Rad hu hA (nodeKT_pullJ Ψ jStd)))
    (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1) (w : (s2SecSc hu hA δ h0 hmono) 0) :
    s2EtaBP hu hA G δ h0 hmono hZ hη hD hs w.1 ∈
      fibreSpace (nodeKT_pullJ Ψ jStd) A δ h0 hmono := by
  obtain ⟨I, hI⟩ := exists_s2PSec hu hA hD δ h0 hmono
  have h := s2DFvP_eq_add hu hA G hD G' δ h0 hmono hk hZ hZa hη hs I hI hb hc₀ hr₀ w
  have e : s2EtaBP hu hA G δ h0 hmono hZ hη hD hs w.1 =
      (s2DFv (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono hb w).1 -
      (s2PFib hu hA hD δ h0 hmono 0 (S2Deg.degCR (contMDiff_s2Pv hu)
        (discsInCharts_reAtlasD (hD := hD)) G' δ h0 hmono hk hZ hZa 0
          (I 0 (s2MIsoC hu hA δ h0 hmono hη hs 0 w)))).1 := by
    rw [h]; abel
  rw [e]
  exact sub_mem (s2DFv (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono hb w).2
    (s2PFib hu hA hD δ h0 hmono 0 (S2Deg.degCR (contMDiff_s2Pv hu)
      (discsInCharts_reAtlasD (hD := hD)) G' δ h0 hmono hk hZ hZa 0
        (I 0 (s2MIsoC hu hA δ h0 hmono hη hs 0 w)))).2

variable {x₀ : (s2SecSc hu hA δ h0 hmono) 0}
  (hb : x₀ ∈ ball 0 (s2Rad hu hA (nodeKT_pullJ Ψ jStd)))
  (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1)

include hk hZa hb hc₀ hr₀ G' in
/-- `S` on level `m`, into level `m + 1` of the fibre for `J`. -/
def s2EtaLvlP (m : ℕ) :
    (s2SecSc hu hA δ h0 hmono) m →L[ℝ] (s2FibSc (nodeKT_pullJ Ψ jStd) hu hA δ h0 hmono) (m + 1) :=
  ((s2MulL hu hA G δ h0 hmono
      (contDiff_s2EtaCoefP (nodeKT_pullJ Ψ jStd) Ψ hu hA hZ hη hD hs)
      (tsupport_s2EtaCoefP (nodeKT_pullJ Ψ jStd) Ψ hu hA) m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace (nodeKT_pullJ Ψ jStd) A δ h0 hmono) (m + 1))
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2MulL hu hA G δ h0 hmono
          (contDiff_s2EtaCoefP (nodeKT_pullJ Ψ jStd) Ψ hu hA hZ hη hD hs)
          (tsupport_s2EtaCoefP (nodeKT_pullJ Ψ jStd) Ψ hu hA) m x.1) ∈
        fibreSpace (nodeKT_pullJ Ψ jStd) A δ h0 hmono
      rw [toBase_s2MulL, ← s2Sec_coe_toBase hu hA δ h0 hmono m x]
      exact s2EtaBP_mem hu hA G hD G' δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ _

lemma toBase_s2EtaLvlP (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m) :
    (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2EtaLvlP hu hA G hD G' δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ m x).1 =
      s2EtaBP hu hA G δ h0 hmono hZ hη hD hs ((blocks A δ h0 hmono).toBase m x.1) :=
  toBase_s2MulL hu hA G δ h0 hmono _ _ m x.1

/-- **`S` is an sc⁺-operator.** -/
def s2EtaScP :
    ScPlus (s2SecSc hu hA δ h0 hmono) (s2FibSc (nodeKT_pullJ Ψ jStd) hu hA δ h0 hmono) where
  lvl m := s2EtaLvlP hu hA G hD G' δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ m
  incl_comm m x := (s2FibSc (nodeKT_pullJ Ψ jStd) hu hA δ h0 hmono).toBase_injective (m + 1)
    (Subtype.ext (by
    rw [s2Fib_coe_toBase, s2Fib_coe_toBase]
    change (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1)
        (s2EtaLvlP hu hA G hD G' δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ (m + 1) x).1 =
      (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2EtaLvlP hu hA G hD G' δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀ m
          ((s2SecSc hu hA δ h0 hmono).incl m x)).1
    rw [toBase_s2EtaLvlP, toBase_s2EtaLvlP]
    rfl))

/-- **`D f_u(η₀) = K ∘ D_Z ∘ I ∘ M + S`** on level `0`. -/
theorem s2DFvP_eq_add' (I : ScIso (s2SecSc hu hA δ h0 hmono)
      (s2SecSc (contMDiff_s2Pv hu) (discsInCharts_reAtlasD (hD := hD)) δ h0 hmono))
    (hI : ∀ (η : Section E2 sphere3) (v : (s2SecSc hu hA δ h0 hmono) 0),
      IsRep η v.1 → IsRep (A := reAtlasD (s2Pv Ψ u) A hD) (fun y => s2PL Ψ u y (η y))
        (I 0 v).1)
    (w : (s2SecSc hu hA δ h0 hmono) 0) :
    s2DFv (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono hb w =
      (((((s2PFib hu hA hD δ h0 hmono).toScOperator.comp
          (S2Deg.degCR (contMDiff_s2Pv hu) (discsInCharts_reAtlasD (hD := hD)) G' δ h0 hmono hk
            hZ hZa)).comp I.toScOperator).comp
          (s2MIsoC hu hA δ h0 hmono hη hs).toScOperator) +
        (s2EtaScP hu hA G hD G' δ h0 hmono hk hZ hZa hη hs hb hc₀ hr₀).toScOperator) 0 w :=
  Subtype.ext (s2DFvP_eq_add hu hA G hD G' δ h0 hmono hk hZ hZa hη hs I hI hb hc₀ hr₀ w)

end Eta

/-! ## The ball -/

section Ball

variable (Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (hD : DiscsInChartsAt (s2Pv Ψ u) A) (G' : GlueData (reAtlasD (s2Pv Ψ u) A hD))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (s2Pv Ψ u y))

include hk G' in
/-- **Proposition 4.23 (1) on the ball, for `J = Ψ^* j`**: at every smooth point of the ball of
radius `s2EtaRad`, the linearization of `f_u` is sc-Fredholm of index `2 + 2k`
(`P_k = P₂ ∘ Ψ ∘ u`). -/
theorem s2_derivOpAt_etaP (hδ : 0 < δ 0) {x : (s2SecSc hu hA δ h0 hmono) 1}
    (hx : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet
      (ball 0 (s2EtaRad (nodeKT_pullJ Ψ jStd) hu hA)) 1)
    (hsm : x ∈ (s2SecSc hu hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_s2F_etaJ (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono)
        hx hsm) ∧
      scIndex (derivOpAt (isScSmooth_s2F_etaJ (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono)
        hx hsm) = 2 + 2 * k := by
  set J := nodeKT_pullJ Ψ jStd
  have hZ := iok_isDiscSmooth_Z jC2 (isHoloProj_projK k)
  have hZa := iok_isAntiZ_Z jC2 (isHoloProj_projK k)
  set x₀ := (s2SecSc hu hA δ h0 hmono).toBase 1 x
  have hx₀ : x₀ ∈ ball 0 (s2EtaRad J hu hA) := hx
  have hb : x₀ ∈ ball 0 (s2Rad hu hA J) := ball_subset_ball (s2EtaRad_le J hu hA) hx₀
  have hsm0 : x₀ ∈ (s2SecSc hu hA δ h0 hmono).smooth := hsm
  obtain ⟨ζ, hζ, hrep⟩ := s2_smooth_rep hu hA δ h0 hmono x₀ hsm0
  have hη := contDiffOn_s2C_psi hu hζ
  have hc₀ := isContSection_psi hu hζ
  have hv : ‖x₀.1‖ < s2EtaRad J hu hA := by
    rw [mem_ball_zero_iff] at hx₀; exact hx₀
  have hs := s2_small_of_etaRad J hu hA hc₀ hrep hv
  have hx' : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet univ 1 := mem_univ _
  have e1 := ncLoc_derivOpAt (mapsTo_level_s2F J hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F J hu hA G δ h0 hmono) isOpen_ball
    (isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) (isScSmooth_s2F J hu hA G δ h0 hmono) hx hx' hsm
  have e2 := derivOpAt_s2F_at J hu hA G δ h0 hmono hx' hsm hb
  obtain ⟨I, hI⟩ := exists_s2PSec hu hA hD δ h0 hmono
  have e : derivOpAt (isScSmooth_s2F_etaJ J hu hA G δ h0 hmono) hx hsm =
      ((((s2PFib hu hA hD δ h0 hmono).toScOperator.comp
          (S2Deg.degCR (contMDiff_s2Pv hu) (discsInCharts_reAtlasD (hD := hD)) G' δ h0 hmono hk
            hZ hZa)).comp I.toScOperator).comp
          (s2MIsoC hu hA δ h0 hmono hη hs).toScOperator) +
        (s2EtaScP hu hA G hD G' δ h0 hmono hk hZ hZa hη hs hb hc₀ hrep).toScOperator := by
    refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
    rw [e1, e2]
    exact s2DFvP_eq_add' hu hA G hD G' δ h0 hmono hk hZ hZa hη hs hb hc₀ hrep I hI v
  obtain ⟨h1, h2⟩ := S2Deg.degCR_index (contMDiff_s2Pv hu) (discsInCharts_reAtlasD (hD := hD))
    G' δ h0 hmono hk hZ hZa hδ
  obtain ⟨h3, h4⟩ := isScFredholm_scIso_comp h1 (s2PFib hu hA hD δ h0 hmono)
  obtain ⟨h5, h6⟩ := isScFredholm_comp_scIso' h3 I
  obtain ⟨h7, h8⟩ := isScFredholm_comp_scIso h5 (s2MIsoC hu hA δ h0 hmono hη hs)
  rw [e]
  exact ⟨proposition_1_1_11_preprint h7 _,
    (proposition_1_1_11_index h7 _).trans (h8.trans (h6.trans (h4.trans h2)))⟩

include hk G' in
/-- The level derivatives of `f_u` are Fredholm at the smooth points of the ball. -/
theorem s2_fderiv_isFredholm_etaP (hδ : 0 < δ 0) (m : ℕ) (p₀ : (s2SecSc hu hA δ h0 hmono) m)
    (hp : (s2SecSc hu hA δ h0 hmono).toBase m p₀ ∈
      ball 0 (s2EtaRad (nodeKT_pullJ Ψ jStd) hu hA))
    (hsm : (s2SecSc hu hA δ h0 hmono).toBase m p₀ ∈ (s2SecSc hu hA δ h0 hmono).smooth) :
    (fderiv ℝ (levelMap (s2F (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono) m) p₀).IsFredholm := by
  obtain ⟨x, hx1⟩ := ((s2SecSc hu hA δ h0 hmono).mem_smooth_iff.1 hsm) 1
  have hx : x ∈ (s2SecSc hu hA δ h0 hmono).lvlSet
      (ball 0 (s2EtaRad (nodeKT_pullJ Ψ jStd) hu hA)) 1 := by
    rw [ScBanach.mem_lvlSet, hx1]; exact hp
  have hs : x ∈ (s2SecSc hu hA δ h0 hmono).smoothLvl 1 := by
    change (s2SecSc hu hA δ h0 hmono).toBase 1 x ∈
      ((s2SecSc hu hA δ h0 hmono).smooth : Set ((s2SecSc hu hA δ h0 hmono) 0))
    rw [hx1]; exact hsm
  rw [ncLoc_fderiv_levelMap (mapsTo_level_s2F (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono) isOpen_ball
    (isScSmooth_s2F_etaJ (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono) hx hs m hx1.symm]
  obtain ⟨s⟩ := (s2_derivOpAt_etaP Ψ hu hA G hD G' δ h0 hmono hk hδ hx hs).1
  exact s.isFredholm m

include hk G' in
/-- **Memoir Proposition 4.23, p. 118, on the ball, for `J = Ψ^* j`** (`A = 0`, `H` the
section space); the index in bullet (1) is `2 + 2k`. -/
theorem prop_4_23_s2F_etaP (hδ : 0 < δ 0) :
    Prop_4_23 (ball 0 (s2EtaRad (nodeKT_pullJ Ψ jStd) hu hA))
      (s2F (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono) ⊥ ⊤
      (isScSmooth_s2F_etaJ (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono) := by
  refine ⟨⟨fun x hx hs => (s2_derivOpAt_etaP Ψ hu hA G hD G' δ h0 hmono hk hδ hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 (contDiff_levelMap_s2F (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono),
    ncLoc_prop_4_23_3_of (mapsTo_level_s2F (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono)
      (contDiff_levelMap_s2F (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono) isOpen_ball
      (s2_fderiv_isFredholm_etaP Ψ hu hA G hD G' δ h0 hmono hk hδ)⟩
  rw [(s2_derivOpAt_etaP Ψ hu hA G hD G' δ h0 hmono hk hδ hx hs).2,
    (s2_derivOpAt_etaP Ψ hu hA G hD G' δ h0 hmono hk hδ hx' hs').2]

include hk G' in
/-- **Memoir Proposition 4.8, p. 104, on the ball, for `J = Ψ^* j`**, through memoir
Proposition 4.26. -/
theorem prop_4_8_s2F_etaP (hδ : 0 < δ 0) :
    Prop_4_8 (ball 0 (s2EtaRad (nodeKT_pullJ Ψ jStd) hu hA))
      (s2F (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono) :=
  ncLoc_prop_4_8 isOpen_ball (mem_ball_self (s2EtaRad_pos (nodeKT_pullJ Ψ jStd) hu hA))
    (isScSmooth_s2F_etaJ (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono)
    (prop_4_23_s2F_etaP Ψ hu hA G hD G' δ h0 hmono hk hδ)
    (prop_4_25_s2F_etaJ (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono)

end Ball

end S2J

end S2DegLin

end GWMemoir
