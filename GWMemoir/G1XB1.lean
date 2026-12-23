import GWMemoir.NTTreeSB
import GWMemoir.NTGlueFar
import GWMemoir.NTGlueSmOps
import GWMemoir.GwIsoFormDense

/-!
# Gluing data and the data at the node pair of the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2, §3.1 (pp. 66–68) and
(4.4)–(4.6) (pp. 103–104), at a constant map `u ≡ q`, `q ∈ Q` any manifold with an almost complex
structure, from the sphere with one nodal pair `{e₂, -e₂}` (`sphereNode`, arithmetic genus one).

The atlases are those of `gwIsoKW_exists_atlas`, read along `u ≡ q`: stereographic neck charts at
`±e₂` with `s₀ = 0`, the closed discs off the nodal points.  The two closed caps `s ≥ 0` meet in the
equator, so `NTGlueCharts` does not apply; the separation `gwIsoKD_Charts` holds, and it is all that
the gluing data and the far bound use.

* `g1xb_nonempty_glueDataN`: gluing data `GlueDataN A` exist under `gwIsoKD_Charts A`, on any
  nodal surface (the construction of `GWMemoir.NTGlueData`).
* `g1xb_exists_farBound`, `g1xb_mem_fibreSpace_of_isFar`: the far bound and the far support lemma
  under `gwIsoKD_Charts A` (`GWMemoir.NTGlueFar`).
* `g1xbStd`, `g1xbFar`: the conditions `gwIso2_IsStd`, `gwIsoKI_Far` along `u ≡ q ∈ Q`; for `Q = E`
  they are these conditions (`g1xbStd_iff`, `g1xbFar_iff`).
* `g1xbTr`: an atlas read along another constant map; **`g1xb_exists_atlas`**.
* `g1xb_charts`, `g1xb_neckSmooth`, `g1xb_neckSymmSmooth`, `g1xb_polar_offNode`.
* `g1xb_sectionsDense`, `g1xb_formsDense`: the smooth sections and the smooth forms are dense.
* `g1xbJx`, `g1xbJy`: the necks at `e₂` and `-e₂`; **`g1xbNode : NTSmNode J A δ h0 hmono`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Gluing data under `gwIsoKD_Charts` -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (H : gwIsoKD_Charts A) (hT : ChartsOnto X)
include H hT

lemma g1xb_contDiff_cNf (d : Fin 2) (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) :
    ContDiff ℝ ∞ (cNf A d i j a) := by
  set y := X.discPt (A.center i) (A.ε i)
  set V : Set (ℝ × ℝ) := y ⁻¹' ((A.hol j).source ∩
    A.hol j ⁻¹' {ζ | ζ ≠ 0 ∧ ‖ζ‖ < Real.exp (-2 * Real.pi * A.s0 j)})
  have hVo : IsOpen V := ((A.hol j).isOpen_inter_preimage (isOpen_ne.inter
    (isOpen_lt continuous_norm continuous_const))).preimage (continuous_discPt hT _ _)
  set W : Set (ℝ × ℝ) := (tsupport (dCut d) ∩ y ⁻¹' tsupport (chiSN (A.hol j) (A.s0 j)))ᶜ
  have hWo : IsOpen W := ((isClosed_tsupport _).inter
    ((isClosed_tsupport _).preimage (continuous_discPt hT _ _))).isOpen_compl
  refine contDiff_of_open_cover hVo hWo (fun p => ?_) ?_ ?_
  · by_cases hp : p ∈ W
    · exact Or.inr hp
    · left
      rw [mem_compl_iff, not_not] at hp
      obtain ⟨h1, h2, h3⟩ := gwIsoKD_lamN_pos_of_mem' H hT (tsupport_dCut_sub d hp.1) hp.2
      exact ⟨h1, h2, h3⟩
  · intro p hp
    obtain ⟨hsrc, hne, hlt⟩ := hp
    have hw := gwIsoKD_contDiffAt_wN H hT i j hsrc
    have hpos := lamN_pos hne hlt
    refine ContDiffAt.contDiffWithinAt ?_
    have hden : ContDiffAt ℝ ∞
        (fun p => Real.smoothTransition (lamN (A.s0 j) (wN A i j p))) p :=
      Real.smoothTransition.contDiff.contDiffAt.comp p
        ((contDiffAt_lamN (A.s0 j) (ζ := wN A i j p) hne).comp p hw)
    have htau : ContDiffAt ℝ ∞ (fun p => tauAng a (wN A i j p)) p :=
      (contDiffAt_tauW a (ζ := wN A i j p) hne).comp p hw
    exact ((contDiff_dCut d).contDiffAt.mul (gwIsoKD_contDiff_chiSN_discPt H hT i j).contDiffAt).mul
      (htau.div hden (Real.smoothTransition.pos_of_pos hpos).ne')
  · intro p hp
    rw [mem_compl_iff, mem_inter_iff, not_and_or] at hp
    rcases hp with hp | hp
    · simp [cNf, image_eq_zero_of_notMem_tsupport hp]
    · simp [cNf, y, image_eq_zero_of_notMem_tsupport hp]

lemma g1xb_tsupport_cNf_sub (d : Fin 2) (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) :
    tsupport (cNf A d i j a) ⊆ KDn A i j a := by
  refine closure_minimal (fun p hp => mem_KDn_of_ne (d := d) ?_)
    (gwIsoKD_isCompact_KDn H hT i j a).isClosed
  intro h
  apply hp
  rcases mul_eq_zero.1 h with h' | h'
  · simp [cNf, h']
  · simp [cNf, h']

lemma g1xb_cNf_mul {d : Fin 2} {i : Fin A.nd} {j : Fin A.nn} {a : Fin 2} {D : ChartChange}
    (hDK : D.K = KDn A i j a) (hDψ : ∀ p ∈ D.K, D.ψ p = fDn A i j a p) (p : ℝ × ℝ) :
    cNf A d i j a p * Real.smoothTransition (D.ψ p).1 =
      dCut d p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) *
        tauAng a (wN A i j p) := by
  by_cases h : dCut d p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) *
      tauAng a (wN A i j p) = 0
  · rw [h]
    rcases mul_eq_zero.1 h with h' | h'
    · simp [cNf, h']
    · simp [cNf, h']
  · have hK := mem_KDn_of_ne h
    obtain ⟨h12, -⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
    obtain ⟨-, hne, hlt⟩ := gwIsoKD_lamN_pos_of_mem' H hT
      (tsupport_dCut_sub d (subset_tsupport _ h1)) (subset_tsupport _ h2)
    have hpos := Real.smoothTransition.pos_of_pos (lamN_pos hne hlt)
    rw [hDψ p (hDK ▸ hK), gwIsoKD_fDn_fst H, cNf, mul_assoc, div_mul_cancel₀ _ hpos.ne']

lemma g1xb_contDiff_cDf (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2)
    (ρ : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯)
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) : ContDiff ℝ ∞ (cDf A j i a ρ) := by
  set V : Set (ℝ × ℝ) := polarSh A j 0 (thetaN a) ⁻¹' discSet (A.center i) (A.ε i)
  have hVo : IsOpen V := (isOpen_discSet _ _).preimage (gwIsoKD_continuous_polarSh H j 0 _)
  set W : Set (ℝ × ℝ) := (polarSh A j 0 (thetaN a) ⁻¹' tsupport ρ)ᶜ
  have hWo : IsOpen W :=
    ((isClosed_tsupport _).preimage (gwIsoKD_continuous_polarSh H j 0 _)).isOpen_compl
  have hN : ContDiff ℝ ∞ (nDd A j a ρ) := by
    have hρc : ContDiff ℝ ∞ fun y => ρ (polarSh A j 0 (thetaN a) y) :=
      contMDiff_iff_contDiff.1 (ρ.contMDiff.comp (gwIsoKD_contMDiff_polarSh H j 0 _))
    exact (((contDiff_cutT.comp contDiff_snd).mul
      ((contDiff_tauT a).comp (contDiff_snd.add contDiff_const))).mul
      (contDiff_dTr.comp (contDiff_fst.sub contDiff_const))).mul hρc
  refine contDiff_of_open_cover hVo hWo (fun y => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · by_cases h : y ∈ W
    · exact Or.inr h
    · exact Or.inl (hρ (not_not.1 h))
  · have hf := gwIsoKD_contDiffAt_chart_polarSh H (A.center i) (A.ε i) j 0 (thetaN a) hy.1
    have hpos : 0 < discCut (fDd A j i a y) := discCut_pos hy.2
    exact (hN.contDiffAt.div (contDiff_discCut.contDiffAt.comp y hf) hpos.ne').contDiffWithinAt
  · simp [cDf, nDd, image_eq_zero_of_notMem_tsupport hy]

lemma g1xb_tsupport_cDf_sub (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2) (ρ : X.S → ℝ) :
    tsupport (cDf A j i a ρ) ⊆ KDd A j a ρ := by
  refine closure_minimal (fun y hy => mem_KDd_of_ne A ?_)
    ((gwIsoKD_isCompact_KDd H hT j a ρ).isClosed)
  intro h
  exact hy (by simp [cDf, h])

omit H hT in
lemma g1xb_cDf_mul {j : Fin A.nn} {i : Fin A.nd} {a : Fin 2} {ρ : X.S → ℝ}
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) {D : ChartChange}
    (hDK : D.K = KDd A j a ρ) (hDψ : ∀ y ∈ D.K, D.ψ y = fDd A j i a y) (y : ℝ × ℝ) :
    cDf A j i a ρ y * discCut (D.ψ y) = nDd A j a ρ y := by
  by_cases h : nDd A j a ρ y = 0
  · simp [cDf, h]
  · have hK := mem_KDd_of_ne A h
    have hpos : 0 < discCut (fDd A j i a y) := discCut_pos (hρ hK.2).2
    rw [hDψ y (hDK ▸ hK), cDf, div_mul_cancel₀ _ hpos.ne']

/-- **Gluing data with necks exist on every atlas satisfying `gwIsoKD_Charts`**, with the changes
of charts from the necks to the discs living in `s ≤ s₀ + 1`. -/
theorem g1xb_exists_glueDataN :
    ∃ G : GlueDataN A, ∀ j i a, ∀ p ∈ (G.Dd j i a).K, p.1 ≤ A.s0 j + 1 := by
  obtain ⟨ρ, hρ, hsum, -⟩ := gwIsoKD_exists_rho H hT
  choose D hDK hDψ using fun i j : Fin A.nd =>
    exists_chartChange hT (ρ := ρ j) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ j)
  choose Dn hDnK hDnψ using fun i j a => gwIsoKD_exists_Dn H hT i j a
  choose Dd hDdK hDdψ using fun j i a => gwIsoKD_exists_Dd H hT j i a (hρ i)
  refine ⟨{
    ρ := ρ
    hρ := hρ
    D := D
    hDK := hDK
    hDψ := hDψ
    χ := fun j => chiN (A.s0 j)
    χ_smooth := fun j => contDiff_chiN _
    χ_zero := fun j s hs => chiN_zero hs
    χ_one := fun j s hs => chiN_one hs
    χS := gwIsoKD_chiSb H
    χS_polar := fun j j' p hp _ => gwIsoKD_chiSN_polar_cross H j j' hp
    sum_one := hsum
    θ := thetaN
    Dn := Dn
    cN := fun d i j a => cNf A d i j a
    cN_smooth := fun d i j a => g1xb_contDiff_cNf H hT d i j a
    cN_supp := fun d i j a => (hDnK i j a).symm ▸ g1xb_tsupport_cNf_sub H hT d i j a
    Dn_pt := fun i j a p hp => ?_
    cN_sum := fun d i j p => ?_
    Dd := Dd
    cD := fun j i a => cDf A j i a (ρ i)
    cD_smooth := fun j i a => g1xb_contDiff_cDf H hT j i a (ρ i) (hρ i)
    cD_supp := fun j i a => (hDdK j i a).symm ▸ g1xb_tsupport_cDf_sub H hT j i a (ρ i)
    Dd_pt := fun j i a y hy => ?_
    cD_sum := fun j i x => ?_ }, fun j i a p hp => ?_⟩
  · have hU := gwIsoKD_KDn_sub_UDn H hT i j a (hDnK i j a ▸ hp)
    have h2 : cSgn a * wN A i j p ∈ Complex.slitPlane := hU.2
    have hw : wN A i j p ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2)
    have := gwIsoKD_polarSh_fDn H a hU.1 hw
    rw [hDnψ i j a p hp]
    simpa [polarSh, sub_eq_add_neg] using this
  · change ∑ a, cNf A d i j a p * Real.smoothTransition ((Dn i j a).ψ p).1 =
      dCut d p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p)
    rw [Finset.sum_congr rfl fun a _ => g1xb_cNf_mul H hT (hDnK i j a) (hDnψ i j a) p,
      ← Finset.mul_sum, sum_tauW, mul_one]
  · have hU := gwIsoKD_KDd_sub_UDd H hT a (hρ i) (hDdK j i a ▸ hy)
    rw [hDdψ j i a y hy, gwIsoKD_discPt_fDd H a hU.2, polarSh, add_zero]
  · change ∑ a, cDf A j i a (ρ i) (Neck.shT 0 (thetaN a) x) *
        discCut ((Dd j i a).ψ (Neck.shT 0 (thetaN a) x)) =
      dTr (x.1 - A.s0 j) * ρ i (X.polar (A.hol j) x)
    rw [Finset.sum_congr rfl fun a _ => g1xb_cDf_mul (hρ i) (hDdK j i a) (hDdψ j i a) _]
    simp only [nDd, gwIsoKD_polarSh_shT H]
    simp only [Neck.shT, sub_zero]
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_cutT_tauT, one_mul]
  · have hp' : p ∈ (Dd j i a).K := hp
    rw [hDdK j i a] at hp'
    exact hp'.1.1.2

/-- **Gluing data with necks exist on every atlas satisfying `gwIsoKD_Charts`.** -/
theorem g1xb_nonempty_glueDataN : Nonempty (GlueDataN A) :=
  ⟨(g1xb_exists_glueDataN H hT).choose⟩

end Glue

/-! ## 2. The far bound under `gwIsoKD_Charts` -/

section Far

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

/-- **A far bound exists** under `gwIsoKD_Charts` (`ntExists_farBound`). -/
theorem g1xb_exists_farBound (hX : ChartsOnto X) (H : gwIsoKD_Charts A) :
    ∃ σ, ntFarBound A σ := by
  have hb : ∀ i j a, BddAbove ((fun p => -Real.log ‖wN A i j p‖ / (2 * Real.pi)) ''
      KDn A i j a) := by
    intro i j a
    refine (gwIsoKD_isCompact_KDn H hX i j a).bddAbove_image ?_
    have hsub : KDn A i j a ⊆ X.discPt (A.center i) (A.ε i) ⁻¹' (A.hol j).source := fun p hp =>
      zSet_sub (H.target j) (tsupport_chiSN_sub (H.smooth_symm j).continuous hp.2.1)
    have hw := (gwIsoKD_continuousOn_wN hX i j).mono hsub
    exact ((hw.norm.log fun p hp =>
      norm_ne_zero_iff.2 (gwIsoKD_wN_ne_zero H hX hp.1 (hsub hp))).neg.div_const _)
  choose B hB using hb
  refine ⟨(∑ i, ∑ j, ∑ a, |B i j a|) + ∑ j, |A.s0 j| + 1, fun j => ?_, fun i j a p hp => ?_⟩
  · have h1 : A.s0 j ≤ ∑ j, |A.s0 j| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    have h2 : 0 ≤ ∑ i, ∑ j, ∑ a, |B i j a| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        abs_nonneg _
    linarith
  · have h1 : -Real.log ‖wN A i j p‖ / (2 * Real.pi) ≤ B i j a := hB i j a ⟨p, hp, rfl⟩
    have h2 : B i j a ≤ ∑ i, ∑ j, ∑ a, |B i j a| := by
      refine (le_abs_self _).trans ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ∑ a, |B i j a|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ a, |B i j a|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      exact Finset.single_le_sum (f := fun a => |B i j a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)
    have h3 : 0 ≤ ∑ j, |A.s0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

/-- **The far support lemma** under `gwIsoKD_Charts` (`ntMem_fibreSpace_of_isFar`). -/
theorem g1xb_mem_fibreSpace_of_isFar (J : AlmostComplexStructure E Q) {δ : ℕ → ℝ}
    {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hX : ChartsOnto X) (hC : gwIsoKD_Charts A) {σ : ℝ}
    (hσ : ntFarBound A σ) {y : (fibreBlocks A δ h0 hmono) 0} (hy : ntIsFar σ y) :
    y ∈ fibreSpace J A δ h0 hmono := by
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue hC hX
  rw [← ntPhi_of_isFar hX hC F (J.J q) hσ hy]
  exact gwIsoFD_phi_mem δ h0 hmono hX hC J F y

end Far

/-! ## 3. Density of the forms under `gwIsoKD_Charts` -/

section Dense

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

/-- **The smooth forms are dense in the fibre** (`gwIsoFD_formsDense`), on any nodal surface with
charts onto `ℝ²`, for an atlas with `gwIsoKD_Charts` whose polar coordinates avoid the nodal
points. -/
theorem g1xb_formsDense_of (J : AlmostComplexStructure E Q) (hT : ChartsOnto X)
    (hC : gwIsoKD_Charts A)
    (hpn : ∀ j (x : ℝ × ℝ), ∀ p ∈ X.nodes, X.polar (A.hol j) x ∉ p)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : FormsDense J A δ h0 hmono := by
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue hC hT
  refine (formsDense_iff A δ h0 hmono J).2 fun M y hy => ?_
  set ΦM := gwIsoFD_phiL hT hC F (J.J q) δ h0 hmono M
  have hyfix : ΦM y = y := (fibreBlocks A δ h0 hmono).toBase_injective M (by
    rw [gwIsoFD_toBase_phiL]
    exact gwIsoFD_phi_eq_self_fibre hT hC F J hpn hy)
  have hsub : ΦM '' gwIsoFD_tests A δ h0 hmono M ⊆
      ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) M ∩
      (fibreBlocks A δ h0 hmono).smoothLvl M : Set _) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨φ, hφ, γ, hγ, rfl⟩ := gwIsoFD_eq_tuple δ h0 hmono hw
    refine ⟨?_, (fibreBlocks A δ h0 hmono).mem_smoothLvl_iff.2 fun k =>
      ⟨gwIsoFD_phiL hT hC F (J.J q) δ h0 hmono k (gwIsoFD_tuple δ h0 hmono k φ hφ γ hγ),
        ?_⟩⟩
    · change (fibreBlocks A δ h0 hmono).toBase M (ΦM (gwIsoFD_tuple δ h0 hmono M φ hφ γ hγ)) ∈
        fibreSpace J A δ h0 hmono
      rw [gwIsoFD_toBase_phiL, gwIsoFD_toBase_tuple]
      exact formsSub_le J A δ h0 hmono
        (gwIsoFD_phi_test_mem δ h0 hmono hT hC J F φ hφ γ hγ)
    · rw [gwIsoFD_toBase_phiL, gwIsoFD_toBase_phiL, gwIsoFD_toBase_tuple, gwIsoFD_toBase_tuple]
  rw [← hyfix]
  exact closure_mono hsub (image_closure_subset_closure_image ΦM.continuous
    ⟨y, gwIsoFD_dense_tests δ h0 hmono M y, rfl⟩)

end Dense

/-! ## 4. The atlases at the self-node along `u ≡ q` -/

section Atlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q']

/-- **The neck charts are stereographic charts `σ_s` of `S²`, with `s₀ = 0`** (`gwIso2_IsStd`),
for an atlas along `u ≡ q ∈ Q`. -/
def g1xbStd {q : Q} (A : SectionAtlas (E := E) sphereNode (fun _ => q)) : Prop :=
  ∀ j, (∃ s : ℝ, ∃ hs : s ^ 2 = 1, A.hol j = holChart s hs) ∧ A.s0 j = 0

/-- **The conditions on the atlas at the self-node** (`gwIsoKI_Far`), for an atlas along
`u ≡ q ∈ Q`: the neck charts are onto `ℂ`, the closed discs avoid the nodal points, and the nodal
point of a neck is not in the source of the chart of another neck. -/
structure g1xbFar {q : Q} (A : SectionAtlas (E := E) sphereNode (fun _ => q)) : Prop where
  target : ∀ j, (A.hol j).target = univ
  avoid : ∀ i, ∀ p ∈ closedDisc, ∀ j, sphereNode.discPt (A.center i) (A.ε i) p ≠ A.node j
  apart : ∀ j j', j' ≠ j → A.node j' ∉ (A.hol j).source

/-- An atlas along `u ≡ q ∈ Q` **read along** `u ≡ q' ∈ Q'`. -/
def g1xbTr {q : Q} (A : SectionAtlas (E := E) sphereNode (fun _ => q)) (q' : Q') :
    SectionAtlas (E := E) sphereNode (fun _ => q') where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p hp := ⟨(A.disc_chart i p hp).1, mem_extChartAt_source q'⟩
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart j p hp := ⟨(A.neck_chart j p hp).1, mem_extChartAt_source q'⟩
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

/-- For `Q = E` the condition is `gwIso2_IsStd`. -/
theorem g1xbStd_iff {q : E} (A : SectionAtlas (E := E) sphereNode (fun _ => q)) :
    g1xbStd A ↔ gwIso2_IsStd A := Iff.rfl

/-- For `Q = E` the condition is `gwIsoKI_Far`. -/
theorem g1xbFar_iff {q : E} (A : SectionAtlas (E := E) sphereNode (fun _ => q)) :
    g1xbFar A ↔ gwIsoKI_Far A :=
  ⟨fun h => ⟨h.target, h.avoid, h.apart⟩, fun h => ⟨h.target, h.avoid, h.apart⟩⟩

/-- **Atlases with the stereographic neck charts and the separation exist along every constant
map** `u ≡ q ∈ Q` (from `gwIsoKW_exists_atlas`). -/
theorem g1xb_exists_atlas (q : Q) :
    ∃ A : SectionAtlas (E := E) sphereNode (fun _ => q), A.nn = 2 ∧ g1xbStd A ∧ g1xbFar A := by
  obtain ⟨A, h2, -, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  exact ⟨g1xbTr A q, h2, hS, hF.target, hF.avoid, hF.apart⟩

variable {q : Q} {A : SectionAtlas (E := E) sphereNode (fun _ => q)}

/-- The charts of `sphereNode` are onto `ℝ²`. -/
theorem g1xb_chartsOnto : ChartsOnto sphereNode := S2_target

/-- A nodal point of the atlas is `e₂` or `-e₂`. -/
lemma g1xb_node_cases (j : Fin A.nn) : A.node j = pt 2 ∨ A.node j = -pt 2 := by
  obtain ⟨r, hr, hx⟩ := A.node_nodal j
  rw [show r = s(pt 2, -pt 2) from hr] at hx
  exact Sym2.mem_iff.1 hx

lemma g1xb_nodes (j j' : Fin A.nn) :
    A.node j = A.node j' ∨ s(A.node j, A.node j') ∈ sphereNode.nodes :=
  gwIsoKD_nodes_of_std (g1xbTr A (0 : E)) j j'

variable [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The stereographic neck charts satisfy `gwIsoKD_Charts`** (`gwIsoKD_charts_of_std`). -/
theorem g1xb_charts (hS : g1xbStd A) (hF : g1xbFar A) : gwIsoKD_Charts A := by
  have h := gwIsoKD_charts_of_std (A := g1xbTr A (0 : E)) ⟨hF.target, hF.avoid, hF.apart⟩ hS
  exact ⟨h.target, h.smooth, h.smooth_symm, h.avoid, h.sep, h.sepN⟩

theorem g1xb_neckSymmSmooth (hS : g1xbStd A) : NTNeckSymmSmooth A := fun j => by
  obtain ⟨⟨s, hs, hj⟩, -⟩ := hS j
  rw [hj]
  exact contMDiff_holChart_symm s hs

theorem g1xb_neckSmooth (hS : g1xbStd A) : NeckSmooth A := fun j ζ _ =>
  (g1xb_neckSymmSmooth hS j).mdifferentiable (by simp) ζ

/-- **The polar coordinates of the necks avoid the nodal points.** -/
lemma g1xb_polar_offNode (hF : g1xbFar A) (j : Fin A.nn) (x : ℝ × ℝ) :
    ∀ p ∈ sphereNode.nodes, sphereNode.polar (A.hol j) x ∉ p :=
  gwIsoFD_polar_offNode (A := g1xbTr A (0 : E)) ⟨hF.target, hF.avoid, hF.apart⟩ j x

/-- **The smooth sections are dense** at the self-node, along `u ≡ q ∈ Q`. -/
theorem g1xb_sectionsDense (hS : g1xbStd A) (hF : g1xbFar A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) : SectionsDense A δ h0 hmono :=
  gwIsoKD_sectionsDense_of (g1xb_charts hS hF) g1xb_chartsOnto g1xb_nodes δ h0 hmono

/-- **The smooth forms are dense** at the self-node, along `u ≡ q ∈ Q`. -/
theorem g1xb_formsDense (J : AlmostComplexStructure E Q) (hS : g1xbStd A) (hF : g1xbFar A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : FormsDense J A δ h0 hmono :=
  g1xb_formsDense_of J g1xb_chartsOnto (g1xb_charts hS hF) (g1xb_polar_offNode hF) δ h0 hmono

/-- **Gluing data exist** at the self-node, along `u ≡ q ∈ Q`. -/
theorem g1xb_nonempty_glue (hS : g1xbStd A) (hF : g1xbFar A) : Nonempty (GlueDataN A) :=
  g1xb_nonempty_glueDataN (g1xb_charts hS hF) g1xb_chartsOnto

end Atlas

/-! ## 5. The data at the node pair `{e₂, -e₂}` -/

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
variable {q : Q} (A : SectionAtlas (E := E) sphereNode (fun _ => q))

/-- The neck at `e₂`. -/
def g1xbJx : Fin A.nn :=
  (A.nodal_node s(pt 2, -pt 2) rfl (pt 2) (Sym2.mem_mk_left _ _)).choose

/-- The neck at `-e₂`. -/
def g1xbJy : Fin A.nn :=
  (A.nodal_node s(pt 2, -pt 2) rfl (-pt 2) (Sym2.mem_mk_right _ _)).choose

lemma g1xb_node_jx : A.node (g1xbJx A) = pt 2 :=
  (A.nodal_node s(pt 2, -pt 2) rfl (pt 2) (Sym2.mem_mk_left _ _)).choose_spec

lemma g1xb_node_jy : A.node (g1xbJy A) = -pt 2 :=
  (A.nodal_node s(pt 2, -pt 2) rfl (-pt 2) (Sym2.mem_mk_right _ _)).choose_spec

lemma g1xb_jx_ne_jy : g1xbJx A ≠ g1xbJy A := fun h =>
  pt_ne_neg 2 ((g1xb_node_jx A).symm.trans ((congrArg A.node h).trans (g1xb_node_jy A)))

variable {A} [IsManifold 𝓘(ℝ, E) ∞ Q] (J : AlmostComplexStructure E Q)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The data of the gluing at the node pair `{e₂, -e₂}` of `sphereNode`** along `u ≡ q ∈ Q`, for
an atlas with the stereographic neck charts and `g1xbFar`, gluing data `G`, and weights
`0 < δ₀ < δ₁ < ⋯ < 2π`. -/
def g1xbNode (G : GlueDataN A) (hS : g1xbStd A) (hF : g1xbFar A) (hδ0 : 0 < δ 0)
    (hδ : ∀ n, δ n < 2 * Real.pi) : NTSmNode J A δ h0 hmono where
  jx := g1xbJx A
  jy := g1xbJy A
  hxy := g1xb_jx_ne_jy A
  hX := g1xb_chartsOnto
  hsm := g1xb_neckSmooth hS
  G := G
  hdS := g1xb_sectionsDense hS hF δ h0 hmono
  hdF := g1xb_formsDense J hS hF δ h0 hmono
  σ := (g1xb_exists_farBound g1xb_chartsOnto (g1xb_charts hS hF)).choose
  hσ := (g1xb_exists_farBound g1xb_chartsOnto (g1xb_charts hS hF)).choose_spec.1
  far := fun _ hy => g1xb_mem_fibreSpace_of_isFar J g1xb_chartsOnto (g1xb_charts hS hF)
    (g1xb_exists_farBound g1xb_chartsOnto (g1xb_charts hS hF)).choose_spec hy
  hδ0 := hδ0
  hδ := hδ

end Node

end GWMemoir
