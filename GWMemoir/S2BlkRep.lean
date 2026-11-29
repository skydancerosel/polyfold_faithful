import GWMemoir.S2BlkMap

/-!
# The block map represents the section at `u = id` for small sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102): on
`sphere3`, `Q = S²` with the radial local addition and an almost complex structure `J`, at the
centre `u = id`.  Let `v` be the blocks of a continuous section `η` whose coordinates in the
discs are small: `‖c̃_i(place p)‖ ≤ ε₀/2` on the closed discs, `ε₀ = s2BlkEps`.  Then on the
closed discs the cut-off coefficients of `GWMemoir.S2BlkMap` are the true ones, and

* **`isFormRep_s2BlkL`**: `s2BlkL 0 v` is the tuple of local representatives of
  `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`;
* **`s2Fu_isAntiOff_of_small`**: if moreover `‖c̃_i(place p)‖ ≤ ε₀` on the discs `r² ≤ 3/16`, then
  `f_u(η)` is anti-linear at every point, so `s2BlkL 0 v` lies in the fibre over `u`
  (`s2BlkL_mem_formsSub`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable (J : AlmostComplexStructure E2 S2) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The pointwise identity behind `isFormRep_s2BlkL`, at a point `x` of the open disc. -/
lemma s2_block_pt (η : Section E2 sphere3) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) {x : ℝ × ℝ} (hx : x ∈ discD)
    (hsm : ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) x)‖ ≤ s2BlkEps J A / 2)
    (hd : ∀ l, DifferentiableAt ℝ (cU A i l η) x) :
    let y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
      Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x
    discCut x * s2gP J (A.center i) (A.ε i) (s2BlkEps J A) k d y +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          s2gQ J (A.center i) (A.ε i) (s2BlkEps J A) k d t.1 t.2 y *
            (discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1))) =
      formDiscRep A i d k (s2Fu J ncMU η) x := by
  intro y
  have hε₀ := s2BlkEps_pos J A
  have hxc : x ∈ closedDisc := discD_sub_closedDisc hx
  have hpt : s2pt y = x := s2pt_aPt hxc _
  have hcv : s2cv y = s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) x) := by
    rw [s2cv_elim]
    simp only [cU_eq_s2C]
    exact ncAny_vec_crd _
  have hxy : s2xc (A.center i) (A.ε i) y = (sphere3.place (A.center i) (A.ε i) x,
      s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) x)) := by
    change (sphere3.place (A.center i) (A.ε i) (s2pt y), s2cv y) = _
    rw [hpt, hcv]
  have hsm' : ‖s2cv y‖ ≤ s2BlkEps J A / 2 := by rw [hcv]; exact hsm
  have hpy : s2pt y ∈ closedDisc := by rw [hpt]; exact hxc
  have hdom := (s2BlkEps_spec J A i x (discD_sub_KP hx) _ (hsm.trans (by linarith))).1
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  obtain ⟨hdiff, hder⟩ := s2C_hasFDerivAt A i η hε hd
  obtain ⟨-, hW⟩ := fderiv_s2W (A.center i) η hdom hdiff
  -- the derivative of `c̃` in the elementary matrices
  have hL : fderiv ℝ (s2C (A.center i) η) (sphere3.place (A.center i) (A.ε i) x) =
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
        ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) • s2Bm t.1 t.2 := by
    refine s2_fderiv_decomp _ (fun d' l => (A.ε i)⁻¹ * fderiv ℝ (cU A i l η) x (dir2 d'))
      fun d' => ?_
    rw [hder d', Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]
  -- the representative
  rw [s2_formDiscRep_eq J A i d k η hε hdom hd]
  have hWx : s2W (A.center i) η (sphere3.place (A.center i) (A.ε i) x) =
      s2E (A.center i) (sphere3.place (A.center i) (A.ε i) x,
        s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) x)) := rfl
  rw [hWx, hW]
  erw [s2_form_decomp_xc]
  erw [hL, s2Qm_sum]
  erw [s2gP_eq hε₀ hpy hsm', hxy]
  have hQ : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      s2gQ J (A.center i) (A.ε i) (s2BlkEps J A) k d t.1 t.2 y =
        crd k (s2Qm J (A.center i) (sphere3.place (A.center i) (A.ε i) x,
          s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) x)) (s2Bm t.1 t.2)
          (EuclideanSpace.single d 1)) := fun t => by
    erw [s2gQ_eq hε₀ hpy hsm', hxy]
  simp only [hQ]
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, map_add, map_sum, map_smul,
    smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

variable {J hA G δ h0 hmono}

/-- **The block map represents `f_u(η)` for small `η`**: if `v` represents a continuous section
`η` with `‖c̃_i(place p)‖ ≤ ε₀/2` on the closed discs, then `s2BlkL 0 v` is the tuple of local
representatives of `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`. -/
theorem isFormRep_s2BlkL {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hsmall : ∀ i, ∀ p ∈ closedDisc,
      ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J A / 2) :
    IsFormRep (s2Fu J ncMU η) (s2BlkL J hA G δ h0 hmono 0 v) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  have hR : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      (H.val (s2ruL hA G δ h0 hmono 0 (i, t.1, t.2) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) := fun t => by
    rw [val_s2ruL_zero]
    exact ruBlock_rep sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hc hr i t.1 t.2
  filter_upwards [coeFn_s2blk J hA G δ h0 hmono 0 v (i, d, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hr i l,
    ae_all_iff.2 hR, ae_disc_or_ext] with x h1 h2 h3 h4
  change (H.val (s2blk J hA G δ h0 hmono 0 v (i, d, k)) : ℝ × ℝ → ℝ) x = _
  rw [h1]
  simp only [h3]
  rcases h4 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hy : s2yPt hA G δ h0 hmono 0 v i x =
        Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x := by
      simp only [s2yPt, h2, chiP_eq_one hxc, one_mul]
      rfl
    rw [hy]
    have D := fun l => (exists_discC1U sphere3_chartsOnto contMDiff_ncMU hA δ h0 hmono hc hr i
      l).some
    exact s2_block_pt J η i d k hxD (hsmall i x hxc) fun l => ((D l).cU_deriv hxD).1
  · have hcl := not_mem_closedDisc_of_extD hxE
    simp only [formDiscRep, discCut_eq_zero hcl, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]

variable (J A) in
/-- **`f_u(η)` is anti-linear for small `η`**: with `ε₀ = s2BlkEps`, if `‖c̃_i(place p)‖ ≤ ε₀` on
every disc `i` and `p ∈ KP`, then `f_u(η)` lies pointwise in the fibre at `u = id`. -/
theorem s2Fu_isAntiOff_of_small (η : Section E2 sphere3)
    (hη : ∀ i, ∀ p ∈ KP,
      ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J A) :
    IsAntiOff J sphere3 ncMU (s2Fu J ncMU η) := by
  refine s2Fu_isAntiOff J ncMU η fun y => ?_
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · have hpK : p ∈ KP := discD_sub_KP (mem_discD_of_core hp)
    obtain ⟨hdom, hu⟩ := s2BlkEps_spec J A i p hpK _ (hη i p hpK)
    exact isUnit_transport_of_s2Gam J (A.center i) η hdom hu
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j

/-- **For small `η` the block map takes values in the representatives of anti-linear forms.** -/
theorem s2BlkL_mem_formsSub {η : Section E2 sphere3} (hc : IsContSection ncMU η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hsmall : ∀ i, ∀ p ∈ KP,
      ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J A / 2) :
    s2BlkL J hA G δ h0 hmono 0 v ∈ formsSub J A δ h0 hmono :=
  ⟨s2Fu J ncMU η, s2Fu_isAntiOff_of_small J A η fun i p hp =>
      (hsmall i p hp).trans (by linarith [s2BlkEps_pos J A]),
    isFormRep_s2BlkL hc hr fun i p hp => hsmall i p (closedDisc_sub_KP hp)⟩

end GWMemoir
