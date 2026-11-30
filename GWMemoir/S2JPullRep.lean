import GWMemoir.S2JPullOp
import GWMemoir.S2JFredRep

/-!
# `D f_u(η₀) = dΨ⁻¹ D_Z ∘ dΨ ∘ C + S` on representatives, for `J = Ψ^* j`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at a smooth point `η₀` of the ball, at a smooth centre `u` on `sphere3`, `Q = S²` with
the structure `J = Ψ^* j` of a diffeomorphism `Ψ` (`GWMemoir.nodeKT_pullJ`), and the second
centre `v = Ψ ∘ u`.

* `s2C_PB`, `hasFDerivAt_s2C_PB`: the chart reading at `v` of `dΨ C ξ` is `B̃ c̃`, and its
  derivative;
* `formAt_PLi`: the chart reading at `u` of `dΨ⁻¹ ∘ ζ` is `Ψ̃⁻¹` applied to the one of `ζ` at
  `v`;
* **`s2_isFormRep_DFvP_sub`**: `D f_u(η₀) ξ − S ξ` represents
  `dΨ⁻¹ Ψ_v⁻¹ (½ (dξ' + i dξ' j) + Z ξ')`, `ξ' = Ψ_v dΨ C η`, for `η` continuous represented by
  `ξ`, `S` the block multiplier with the coefficients `s2EtaCoefP`.  In the chart this is
  `Ψ̃⁻¹ Q_j^v(x, 0)(Ψ̃ C̃ Dc̃) = Q_J^u(x, c̃₀)(Dc̃)` (`GWMemoir.S2DegLin.S2J.s2_PT_Qm`).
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

/-! ## 1. Chart readings -/

section Read

variable {J : AlmostComplexStructure E2 S2} {Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
  {u : sphere3.S → S2} {η₀ η : Section E2 sphere3}

/-- **The chart reading at `Ψ ∘ u` of `dΨ C ξ`** is `B̃ c̃`. -/
lemma s2C_PB (z : S2) {x : E2} (hx : x ∈ s2UDom u z)
    (hdom : s2Y u z (x, s2C u z η₀ x) ∈ s2Dom (u z)) :
    s2C (s2Pv Ψ u) z (fun y => s2PL Ψ u y (s2Cg J u η₀ y (η y))) x =
      s2PBT J Ψ u η₀ z x (s2C u z η x) := by
  have hq : u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  rw [s2PBT, ContinuousLinearMap.comp_apply, s2CT_eq J η₀ hx hdom, s2PT_U hx]
  simp only [ContinuousLinearMap.comp_apply]
  rw [s2C_tcc η hx]
  set y := (extChartAt 𝓘(ℝ, E2) z).symm x
  change _ = tangentCoordChange 𝓘(ℝ, E2) (Ψ (u y)) (Ψ (u z)) (Ψ (u y)) (nodeKT_d Ψ (u y)
    (tangentCoordChange 𝓘(ℝ, E2) (u z) (u y) (u y)
      (tangentCoordChange 𝓘(ℝ, E2) (u y) (u z) (u y) (s2Cg J u η₀ y (η y)))))
  rw [s2_tcc_inv (u z) _ hq]
  rfl

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η₀) (s2UDom u z))

include hu hη in
lemma s2C_PB_eventually (z : S2) {x : E2} (hg : (x, s2C u z η₀ x) ∈ s2Good J u z) :
    s2C (s2Pv Ψ u) z (fun y => s2PL Ψ u y (s2Cg J u η₀ y (η y))) =ᶠ[𝓝 x]
      fun x' => s2PBT J Ψ u η₀ z x' (s2C u z η x') := by
  filter_upwards [s2_eventually_good hu hη J z hg] with x' hx1
  exact s2C_PB z (s2Good_UDom hx1) (s2Good_Dom hx1)

include hu hη in
/-- **The derivative of the chart reading of `dΨ C ξ`**: `B̃ ∘ Dc̃ + (w ↦ DB̃ w c̃)`. -/
theorem hasFDerivAt_s2C_PB (z : S2) {x : E2} (hg : (x, s2C u z η₀ x) ∈ s2Good J u z)
    (hx' : x ∈ s2UDom (s2Pv Ψ u) z) (hd : DifferentiableAt ℝ (s2C u z η) x) :
    HasFDerivAt (s2C (s2Pv Ψ u) z fun y => s2PL Ψ u y (s2Cg J u η₀ y (η y)))
      ((s2PBT J Ψ u η₀ z x).comp (fderiv ℝ (s2C u z η) x) +
        (fderiv ℝ (s2PBT J Ψ u η₀ z) x).flip (s2C u z η x)) x := by
  have hCT : DifferentiableAt ℝ (s2PBT J Ψ u η₀ z) x :=
    (s2_contDiffAt_PBT J Ψ hu hη z hg hx').differentiableAt (by simp)
  have h1 := hCT.hasFDerivAt.clm_apply hd.hasFDerivAt
  exact h1.congr_of_eventuallyEq (s2C_PB_eventually (Ψ := Ψ) hu hη z hg)

end Read

/-- **The chart reading at `u` of `dΨ⁻¹ ∘ ζ`**: `Ψ̃⁻¹` applied to the chart reading at `Ψ ∘ u`
of `ζ`. -/
lemma formAt_PLi {Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} {u : sphere3.S → S2} {z : S2}
    {x : E2} (hx : x ∈ s2UDom u z) (hx' : x ∈ s2UDom (s2Pv Ψ u) z) (F : Form E2 sphere3)
    (w : E2) :
    formAt u z (fun y => (s2PLi Ψ u y).comp (F y)) ((extChartAt 𝓘(ℝ, E2) z).symm x) w =
      Ring.inverse (s2PT Ψ (u z) (s2U u z x))
        (formAt (s2Pv Ψ u) z F ((extChartAt 𝓘(ℝ, E2) z).symm x) w) := by
  rw [← bunMat_PLi_inv hx hx']
  simp only [formAt, ContinuousLinearMap.comp_apply]
  rw [bunMat_tcc u (s2PLi Ψ u) hx']

/-! ## 2. `D f_u(η₀) − S` -/

variable {Ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀)
  {η₀ : Section E2 sphere3} (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η₀) (s2UDom u z))
  (hD : DiscsInChartsAt (s2Pv Ψ u) A) (hs : S2EtaSmall (nodeKT_pullJ Ψ jStd) hu hA η₀)

/-- **The zeroth-order part `S` at `η₀`** on level `0`, through `dΨ`. -/
def s2EtaBP : (blocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  s2MulB hu hA G δ h0 hmono (contDiff_s2EtaCoefP (nodeKT_pullJ Ψ jStd) Ψ hu hA hZ hη hD hs)
    (tsupport_s2EtaCoefP (nodeKT_pullJ Ψ jStd) Ψ hu hA)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- the block computation unfolds the chart readings at both centres
include hη hs hD in
/-- **`D f_u(η₀) ξ − S ξ` represents `dΨ⁻¹ Ψ_v⁻¹ (½ (dξ' + i dξ' j) + Z ξ')`**,
`ξ' = Ψ_v dΨ C η`, for `η` continuous represented by `ξ`, and `η₀` continuous represented by
`x₀`. -/
theorem s2_isFormRep_DFvP_sub {x₀ : (s2SecSc hu hA δ h0 hmono) 0}
    (hb : x₀ ∈ ball 0 (s2Rad hu hA (nodeKT_pullJ Ψ jStd)))
    (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ x₀.1) {η : Section E2 sphere3}
    (hc : IsContSection u η) {v : (s2SecSc hu hA δ h0 hmono) 0} (hr : IsRep η v.1) :
    IsFormRep (fun y => (s2PLi Ψ u y).comp ((s2PsiInv (s2Pv Ψ u y)).comp
        (s2CRForm Z₀ (fun y => s2Psi (s2Pv Ψ u y)
          (s2PL Ψ u y (s2Cg (nodeKT_pullJ Ψ jStd) u η₀ y (η y)))) y)))
      ((s2DFv (nodeKT_pullJ Ψ jStd) hu hA G δ h0 hmono hb v).1 -
        s2EtaBP hu hA G δ h0 hmono hZ hη hD hs v.1) := by
  set J := nodeKT_pullJ Ψ jStd with hJdef
  have hv' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (s2Pv Ψ u) := contMDiff_s2Pv hu
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  have hR : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      (H.val (s2ruL hu hA G δ h0 hmono 0 (i, t.1, t.2) v.1) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) := fun t => by
    rw [val_s2ruL_zero]
    exact ruBlock_rep sphere3_chartsOnto hu hA G δ h0 hmono hc hr i t.1 t.2
  have hR₀ : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      (H.val (s2ruL hu hA G δ h0 hmono 0 (i, t.1, t.2) x₀.1) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        discCut x * s2EtaR A η₀ i t x := fun t => by
    rw [val_s2ruL_zero]
    exact ruBlock_rep sphere3_chartsOnto hu hA G δ h0 hmono hc₀ hr₀ i t.1 t.2
  filter_upwards [val_sub_ae ((s2DFv J hu hA G δ h0 hmono hb v).1.1 (i, d, k))
      ((s2EtaBP hu hA G δ h0 hmono hZ hη hD hs v.1).1 (i, d, k)),
    coeFn_s2DBlkv J hu hA G δ h0 hmono 0 x₀.1 v.1 (i, d, k),
    coeFn_s2MulB hu hA G δ h0 hmono (contDiff_s2EtaCoefP J Ψ hu hA hZ hη hD hs)
        (tsupport_s2EtaCoefP J Ψ hu hA) v.1 (i, d, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr i l,
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr₀ i l,
    ae_all_iff.2 hR, ae_all_iff.2 hR₀, ae_disc_or_ext] with x h1 h2 h3 h4 h5 h6 h7 h8
  change H.val ((s2DFv J hu hA G δ h0 hmono hb v).1.1 (i, d, k) -
    (s2EtaBP hu hA G δ h0 hmono hZ hη hD hs v.1).1 (i, d, k)) x = _
  have h2' : H.val ((s2DFv J hu hA G δ h0 hmono hb v).1.1 (i, d, k)) x = _ := h2
  have h3' : H.val ((s2EtaBP hu hA G δ h0 hmono hZ hη hD hs v.1).1 (i, d, k)) x = _ := h3
  refine h1.trans ?_
  rw [h2', h3']
  simp only [h6, h7]
  rcases h8 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hxK : x ∈ KP := discD_sub_KP hxD
    have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
    have hY : s2yPt hu hA G δ h0 hmono 0 x₀.1 i x = s2EtaY A η₀ i x := by
      funext m
      cases m with
      | inl m => rfl
      | inr l => exact h5 l
    set z : S2 := A.center i
    set p := sphere3.place (A.center i) (A.ε i) x
    set c := s2C u z η p
    set c₀ := s2C u z η₀ p
    set η' : Section E2 sphere3 := fun y => s2PL Ψ u y (s2Cg J u η₀ y (η y))
    obtain ⟨hg2, hsm⟩ := hs i x hxK
    have hg : (p, c₀) ∈ s2Good J u z := s2Good2_sub hg2
    have hp1 : p ∈ s2UDom u z := place_mem_s2UDom hA i hxK
    have hp1' : p ∈ s2UDom (s2Pv Ψ u) z := hD i x hxK
    have hrec : ∀ l, H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono 0
        v.1).1 (i, l)) x = crd l c := fun l => by
      rw [h4 l, chiP_eq_one hxc, one_mul]; rfl
    have hrec' : ∀ l, H.val (s2recT hu hA G δ h0 hmono 0 v.1 i l) x = crd l c := fun l => hrec l
    have hY' : s2EtaY A η₀ i x = Sum.elim (fun m => s2aPt m x) fun l => crd l c₀ := by
      funext m
      cases m with
      | inl m => rfl
      | inr l => simp only [s2EtaY, Sum.elim_inr, chiP_eq_one hxc, one_mul]; rfl
    simp only [hrec, hrec', hY]
    have D := fun l => (exists_discC1U sphere3_chartsOnto hu hA δ h0 hmono hc hr i
      l).some
    have hd : ∀ l, DifferentiableAt ℝ (cU A i l η) x := fun l => ((D l).cU_deriv hxD).1
    obtain ⟨hdiff, hder⟩ := s2C_hasFDerivAt A i η hε hd
    have hL : fderiv ℝ (s2C u z η) p = ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
        ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) • s2Bm t.1 t.2 := by
      refine s2_fderiv_decomp _ (fun d' l => (A.ε i)⁻¹ * fderiv ℝ (cU A i l η) x (dir2 d'))
        fun d' => ?_
      rw [hder d', Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]
    have hF := hasFDerivAt_s2C_PB hu (η := η) hη z hg hp1' hdiff
    have hval : s2C (s2Pv Ψ u) z η' p = s2PBT J Ψ u η₀ z p c :=
      s2C_PB z (s2Good_UDom hg) (s2Good_Dom hg)
    -- the right-hand side in the chart
    have hrhs : formDiscRep A i d k (fun y => (s2PLi Ψ u y).comp ((s2PsiInv (s2Pv Ψ u y)).comp
        (s2CRForm Z₀ (fun y => s2Psi (s2Pv Ψ u y) (η' y)) y))) x =
        discCut x * crd k (Ring.inverse (s2PT Ψ (u z) (s2U u z p))
          (s2Qm jStd (s2Pv Ψ u) z (p, 0) (fderiv ℝ (s2C (s2Pv Ψ u) z η') p)
            (EuclideanSpace.single d 1) +
            s2RCL Z₀ (s2Pv Ψ u) z p (EuclideanSpace.single d 1) (s2C (s2Pv Ψ u) z η' p))) := by
      change discCut x * crd k (formAt u z _ ((extChartAt 𝓘(ℝ, E2) z).symm p)
        (EuclideanSpace.single d 1)) = _
      rw [formAt_PLi hp1 hp1', s2_formAt_CR hv' Z₀ z η' p _ hp1' hF.differentiableAt]
    rw [hrhs, hF.fderiv, hval]
    -- the coefficients `Q(Y)`
    have hQ : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
        s2gQ J u z (A.ε i) (s2BlkEps J hu hA) k d t.1 t.2 (s2EtaY A η₀ i x) =
          crd k (s2Qm J u z (p, c₀) (s2Bm t.1 t.2) (EuclideanSpace.single d 1)) := fun t => by
      have hp' : s2pt (s2EtaY A η₀ i x) = x := by rw [hY']; exact s2pt_aPt hxc _
      have hcv : s2cv (s2EtaY A η₀ i x) = c₀ := by
        rw [hY']; exact ncAny_vec_crd c₀
      have hx : s2xc z (A.ε i) (s2EtaY A η₀ i x) = (p, c₀) := by
        unfold s2xc; rw [hp', hcv]
      refine (s2gQ_eq (J := J) (u := u) (z := z) (ε := A.ε i) (s2BlkEps_pos J hu hA)
        (by rw [hp']; exact hxc) (by rw [hcv]; exact hsm) k d t.1 t.2).trans ?_
      rw [hx]
    simp only [hQ]
    -- the right-hand side
    set T := s2PT Ψ (u z) (s2U u z p)
    set e := (EuclideanSpace.single d 1 : E2)
    have hA1 : Ring.inverse T (s2Qm jStd (s2Pv Ψ u) z (p, 0)
        ((s2PBT J Ψ u η₀ z p).comp (fderiv ℝ (s2C u z η) p)) e) =
        s2Qm J u z (p, c₀) (fderiv ℝ (s2C u z η) p) e := by
      have e1 : (s2PBT J Ψ u η₀ z p).comp (fderiv ℝ (s2C u z η) p) =
          T ∘L ((Ring.inverse (s2Gam J (u z) (s2Y u z (p, c₀))) ∘L s2D2 (u z) (s2Y u z (p, c₀)))
            ∘L fderiv ℝ (s2C u z η) p) := rfl
      rw [e1, ← s2Qm_comp_CT J z hg, hJdef, ← s2_PT_Qm hp1 hp1']
      rfl
    have e2 : (fderiv ℝ (s2PBT J Ψ u η₀ z) p).flip c = ∑ l, crd l c •
        (ContinuousLinearMap.apply ℝ E2 (Module.finBasis ℝ E2 l)).comp
          (fderiv ℝ (s2PBT J Ψ u η₀ z) p) := by
      conv_lhs => rw [← crd_basis_sum c]
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_smul]; rfl
    have e3 : s2RCL Z₀ (s2Pv Ψ u) z p e (s2PBT J Ψ u η₀ z p c) =
        ∑ l, crd l c • s2RCL Z₀ (s2Pv Ψ u) z p e (s2PBT J Ψ u η₀ z p (Module.finBasis ℝ E2 l)) := by
      conv_lhs => rw [← crd_basis_sum c]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_smul, map_smul]
    have hA2 : Ring.inverse T (s2Qm jStd (s2Pv Ψ u) z (p, 0)
        ((fderiv ℝ (s2PBT J Ψ u η₀ z) p).flip c) e +
        s2RCL Z₀ (s2Pv Ψ u) z p e (s2PBT J Ψ u η₀ z p c)) =
        ∑ l, crd l c • s2EtaWP J Ψ u Z₀ η₀ z l p e := by
      rw [e2, e3, s2Qm_sum]
      simp only [_root_.sum_apply, _root_.smul_apply]
      rw [← Finset.sum_add_distrib, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← smul_add, map_smul]
      rfl
    have hRHS : crd k (Ring.inverse T (s2Qm jStd (s2Pv Ψ u) z (p, 0)
          ((s2PBT J Ψ u η₀ z p).comp (fderiv ℝ (s2C u z η) p) +
            (fderiv ℝ (s2PBT J Ψ u η₀ z) p).flip c) e +
          s2RCL Z₀ (s2Pv Ψ u) z p e (s2PBT J Ψ u η₀ z p c))) =
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) *
            crd k (s2Qm J u z (p, c₀) (s2Bm t.1 t.2) e) +
        ∑ l, crd l c * crd k (s2EtaWP J Ψ u Z₀ η₀ z l p e) := by
      rw [s2Qm_add, _root_.add_apply, add_assoc, map_add, hA1, hA2, hL, s2Qm_sum]
      simp only [_root_.sum_apply, _root_.smul_apply, map_add, map_sum, map_smul, smul_eq_mul]
    rw [hRHS]
    simp only [s2EtaCoefP]
    exact s2_eta_alg _ _ _ _ _ _ _ _
  · have hcl := not_mem_closedDisc_of_extD hxE
    simp only [formDiscRep, s2EtaCoefP, discCut_eq_zero hcl, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, sub_zero]

end S2J

end S2DegLin

end GWMemoir
