import GWMemoir.P1Hs9

/-!
# The section `∂̄` over the smooth charts, for every radius

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), §4.3 with
Propositions 4.23 and 4.25, at a smooth map `u : S² → S²`.

In `GWMemoir.S2DegLinBlk` the blocks of `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J ex(u, η)` are computed for
the sections with `‖η‖ ≤ ε₀` in the discs, `ε₀` a small constant.  The computation uses of `ε₀` only
that `(place p, c)` lies in the good set `s2Good` for `‖c‖ ≤ ε₀` (`P1hsEps`).  Here `ε₀` is any
constant with this property.

* `P1hsEps J u A e`: the property;
* `p1hsBlkL`, **`p1hsF`**: the block map and the section, for such a constant;
  **`isScSmooth_p1hsF`**, `prop_4_25_p1hsF`;
* **`isFormRep_p1hsBlkL`**, **`p1hsF_rep`**: it represents `f_u(η)` for `‖η‖ ≤ e/2` in the discs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

/-! ## 1. The size of the sections -/

/-- **`(place p, c)` is good for `‖c‖ ≤ e`**, on every disc. -/
def P1hsEps (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2)
    (A : SectionAtlas (E := E2) sphere3 u) (e : ℝ) : Prop :=
  ∀ i, ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ e →
    (sphere3.place (A.center i) (A.ε i) p, c) ∈ s2Good J u (A.center i)

/-! ## 2. The blocks -/

section Pieces

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A) {e : ℝ} (he : 0 < e) (hs : P1hsEps J u A e) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The coefficient `P_{kd}(p, rec_i v)` on level `n`. -/
def p1hscP (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (d : Fin 2) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J u (A.center i) (A.ε i) _ hu (he)
      (hs i) k d)
    (s2gP_zero J u (A.center i) (A.ε i) _ k d) (s2aT δ h0 hmono n) (s2recT hu hA G δ h0 hmono n v i)

/-- The coefficient `Q_{kdd'l}(p, rec_i v)` on level `n`. -/
def p1hscQ (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (d d' : Fin 2) (l : Fin (Module.finrank ℝ E2)) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gQ J u (A.center i) (A.ε i) _ hu (he)
      (hs i) k d d' l)
    (s2gQ_zero J u (A.center i) (A.ε i) _ k d d' l) (s2aT δ h0 hmono n)
    (s2recT hu hA G δ h0 hmono n v i)

/-- **The disc block `o = (i, d, k)` of the section on level `n`.** -/
def p1hsblk (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  s2cutL δ h0 hmono n (p1hscP J hu hA he hs G δ h0 hmono n v o.1 o.2.2 o.2.1) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ncBlock_mulL δ h0 hmono n
      (p1hscQ J hu hA he hs G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v)

/-- **The section at `u` on the blocks of level `n`** (`0` on the neck blocks, of which there
are none on `sphere3`). -/
def p1hsBlkL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  ((fun o : Ix A => p1hsblk J hu hA he hs G δ h0 hmono n v o),
    (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) =>
      Neck.scCylOff 2 δ h0 hmono) n))

lemma contDiff_p1hscP (n : ℕ) (i k d) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => p1hscP J hu hA he hs G δ h0 hmono n v i k d :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_s2recT hu hA G δ h0 hmono n i)

lemma contDiff_p1hscQ (n : ℕ) (i k d d' l) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n =>
      p1hscQ J hu hA he hs G δ h0 hmono n v i k d d' l :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_s2recT hu hA G δ h0 hmono n i)

lemma contDiff_p1hsblk (n : ℕ) (o : Ix A) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => p1hsblk J hu hA he hs G δ h0 hmono n v o := by
  refine ((s2cutL δ h0 hmono n).contDiff.comp
    (contDiff_p1hscP J hu hA he hs G δ h0 hmono n _ _ _)).add
    (ContDiff.sum fun t _ => ?_)
  exact ((ncBlock_mulL δ h0 hmono n).contDiff.comp
    (contDiff_p1hscQ J hu hA he hs G δ h0 hmono n _ _ _ _ _)).clm_apply
    (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2)).contDiff

/-- **Every level of the block map is `C^∞`.** -/
theorem contDiff_p1hsBlkL (n : ℕ) : ContDiff ℝ ∞ (p1hsBlkL J hu hA he hs G δ h0 hmono n) :=
  (contDiff_pi.2 fun o => contDiff_p1hsblk J hu hA he hs G δ h0 hmono n o).prodMk contDiff_const

lemma coeFn_p1hscP (n : ℕ) (v : (blocks A δ h0 hmono) n) (i k d) :
    (H.val (p1hscP J hu hA he hs G δ h0 hmono n v i k d) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gP J u (A.center i) (A.ε i) e k d (s2yPt hu hA G δ h0 hmono n v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J u (A.center i) (A.ε i) _ hu (he)
      (hs i) k d)
    (s2gP_zero J u (A.center i) (A.ε i) _ k d) (s2aT δ h0 hmono n)
    (s2recT hu hA G δ h0 hmono n v i), coeFn_s2aT δ h0 hmono n] with x h1 h2
  rw [p1hscP, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

lemma coeFn_p1hscQ (n : ℕ) (v : (blocks A δ h0 hmono) n) (i k d d' l) :
    (H.val (p1hscQ J hu hA he hs G δ h0 hmono n v i k d d' l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gQ J u (A.center i) (A.ε i) e k d d' l
        (s2yPt hu hA G δ h0 hmono n v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gQ J u (A.center i) (A.ε i) _ hu (he)
      (hs i) k d d' l)
    (s2gQ_zero J u (A.center i) (A.ε i) _ k d d' l) (s2aT δ h0 hmono n)
    (s2recT hu hA G δ h0 hmono n v i), coeFn_s2aT δ h0 hmono n] with x h1 h2
  rw [p1hscQ, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

/-- **The disc block `(i, d, k)` pointwise.** -/
lemma coeFn_p1hsblk (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    (H.val (p1hsblk J hu hA he hs G δ h0 hmono n v o) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * s2gP J u (A.center o.1) (A.ε o.1) e o.2.2 o.2.1
          (s2yPt hu hA G δ h0 hmono n v o.1 x) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          s2gQ J u (A.center o.1) (A.ε o.1) e o.2.2 o.2.1 t.1 t.2
            (s2yPt hu hA G δ h0 hmono n v o.1 x) *
          H.val (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v) x := by
  filter_upwards [val_add_ae
    (s2cutL δ h0 hmono n (p1hscP J hu hA he hs G δ h0 hmono n v o.1 o.2.2 o.2.1))
      (∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ncBlock_mulL δ h0 hmono n
        (p1hscQ J hu hA he hs G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
        (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v)),
    coeFn_s2cutL δ h0 hmono n (p1hscP J hu hA he hs G δ h0 hmono n v o.1 o.2.2 o.2.1),
    coeFn_p1hscP J hu hA he hs G δ h0 hmono n v o.1 o.2.2 o.2.1,
    s2_coeFn_sumH fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_mulL δ h0 hmono n
      (p1hscQ J hu hA he hs G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_val_mulL δ h0 hmono n
      (p1hscQ J hu hA he hs G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      coeFn_p1hscQ J hu hA he hs G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2] with x h1 h2 h3 h4 h5 h6
  rw [p1hsblk, h1, h2, h3, h4]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h5 t, h6 t]

/-- **The block map on level `n` agrees with level `0` along the inclusions.** -/
theorem toBase_p1hsBlkL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (p1hsBlkL J hu hA he hs G δ h0 hmono n v) =
      p1hsBlkL J hu hA he hs G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_fibre_toBase n _ o).trans (Lp.ext ?_)
  filter_upwards [coeFn_p1hsblk J hu hA he hs G δ h0 hmono n v o,
    coeFn_p1hsblk J hu hA he hs G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) o] with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  have e : s2yPt hu hA G δ h0 hmono n v o.1 x =
      s2yPt hu hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) o.1 x := by
    simp only [s2yPt, val_recOp_toBase n v]
  simp only [e, val_s2ruL_toBase hu hA G δ h0 hmono n _ v]

include hu he hs in
/-- The pointwise identity behind `isFormRep_p1hsBlkL`, at a point `x` of the open disc. -/
lemma p1hs_block_pt (η : Section E2 sphere3) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) {x : ℝ × ℝ} (hx : x ∈ discD)
    (hsm : ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) x)‖ ≤ e / 2)
    (hd : ∀ l, DifferentiableAt ℝ (cU A i l η) x) :
    let y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
      Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x
    discCut x * s2gP J u (A.center i) (A.ε i) e k d y +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          s2gQ J u (A.center i) (A.ε i) e k d t.1 t.2 y *
            (discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1))) =
      formDiscRep A i d k (s2Fu J u η) x := by
  intro y
  have hε₀ := he
  have hxc : x ∈ closedDisc := discD_sub_closedDisc hx
  have hpt : s2pt y = x := s2pt_aPt hxc _
  have hcv : s2cv y = s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) x) := by
    rw [s2cv_elim]
    simp only [cU_eq_s2C]
    exact ncAny_vec_crd _
  have hxy : s2xc (A.center i) (A.ε i) y = (sphere3.place (A.center i) (A.ε i) x,
      s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) x)) := by
    change (sphere3.place (A.center i) (A.ε i) (s2pt y), s2cv y) = _
    rw [hpt, hcv]
  have hsm' : ‖s2cv y‖ ≤ e / 2 := by rw [hcv]; exact hsm
  have hpy : s2pt y ∈ closedDisc := by rw [hpt]; exact hxc
  have hg := hs i x (discD_sub_KP hx) _ (hsm.trans (by linarith))
  have hU := s2Good_fst hg
  have hdom := (s2Good_Y hg).1
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  obtain ⟨hdiff, hder⟩ := s2C_hasFDerivAt A i η hε hd
  obtain ⟨-, hW⟩ := fderiv_s2W η hdom (differentiableAt_s2U hu hU) hdiff
  -- the derivative of `c̃` in the elementary matrices
  have hL : fderiv ℝ (s2C u (A.center i) η) (sphere3.place (A.center i) (A.ε i) x) =
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
        ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) • s2Bm t.1 t.2 := by
    refine s2_fderiv_decomp _ (fun d' l => (A.ε i)⁻¹ * fderiv ℝ (cU A i l η) x (dir2 d'))
      fun d' => ?_
    rw [hder d', Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]
  -- the representative
  rw [s2_formDiscRep_eq J A hu i d k η hε hU hdom hd]
  have hWx : s2W u (A.center i) η (sphere3.place (A.center i) (A.ε i) x) =
      s2E (u (A.center i)) (s2U u (A.center i) (sphere3.place (A.center i) (A.ε i) x),
        s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) x)) := rfl
  rw [hWx, hW]
  erw [s2_form_decomp]
  erw [hL, s2Qm_sum]
  erw [s2gP_eq hε₀ hpy hsm', hxy]
  have hQ : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      s2gQ J u (A.center i) (A.ε i) e k d t.1 t.2 y =
        crd k (s2Qm J u (A.center i) (sphere3.place (A.center i) (A.ε i) x,
          s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) x)) (s2Bm t.1 t.2)
          (EuclideanSpace.single d 1)) := fun t => by
    erw [s2gQ_eq hε₀ hpy hsm', hxy]
  simp only [hQ]
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, map_add, map_sum, map_smul,
    smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

variable {J hu hA he hs G δ h0 hmono}

/-- **The block map represents `f_u(η)` for small `η`**: if `v` represents a continuous section
`η` with `‖c̃_i(place p)‖ ≤ ε₀/2` on the closed discs, then `p1hsBlkL 0 v` is the tuple of local
representatives of `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`. -/
theorem isFormRep_p1hsBlkL {η : Section E2 sphere3} (hc : IsContSection u η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hsmall : ∀ i, ∀ p ∈ closedDisc,
      ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ e / 2) :
    IsFormRep (s2Fu J u η) (p1hsBlkL J hu hA he hs G δ h0 hmono 0 v) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  have hR : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      (H.val (s2ruL hu hA G δ h0 hmono 0 (i, t.1, t.2) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) := fun t => by
    rw [val_s2ruL_zero]
    exact ruBlock_rep sphere3_chartsOnto hu hA G δ h0 hmono hc hr i t.1 t.2
  filter_upwards [coeFn_p1hsblk J hu hA he hs G δ h0 hmono 0 v (i, d, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr i l,
    ae_all_iff.2 hR, ae_disc_or_ext] with x h1 h2 h3 h4
  change (H.val (p1hsblk J hu hA he hs G δ h0 hmono 0 v (i, d, k)) : ℝ × ℝ → ℝ) x = _
  rw [h1]
  simp only [h3]
  rcases h4 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hy : s2yPt hu hA G δ h0 hmono 0 v i x =
        Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x := by
      simp only [s2yPt, h2, chiP_eq_one hxc, one_mul]
      rfl
    rw [hy]
    have D := fun l => (exists_discC1U sphere3_chartsOnto hu hA δ h0 hmono hc hr i
      l).some
    exact p1hs_block_pt J hu he hs η i d k hxD (hsmall i x hxc) fun l => ((D l).cU_deriv hxD).1
  · have hcl := not_mem_closedDisc_of_extD hxE
    simp only [formDiscRep, discCut_eq_zero hcl, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]

variable (J hu hs) in
include hu hs in
/-- **`f_u(η)` is anti-linear for small `η`**: if `‖c̃_i(place p)‖ ≤ e` on
every disc `i` and `p ∈ KP`, then `f_u(η)` lies pointwise in the fibre at `u`. -/
theorem p1hsFu_isAntiOff_of_small (η : Section E2 sphere3)
    (hη : ∀ i, ∀ p ∈ KP,
      ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ e) :
    IsAntiOff J sphere3 u (s2Fu J u η) := by
  refine s2Fu_isAntiOff J u η fun y => ?_
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · have hpK : p ∈ KP := discD_sub_KP (mem_discD_of_core hp)
    have hg := hs i p hpK _ (hη i p hpK)
    have hU := s2Good_fst hg
    have hY := s2Good_Y hg
    have h1 := isUnit_transport_of_s2Gam' J (u (A.center i)) hY.1 hY.2
    have h2 := s2_isUnit_transport_base J (u (A.center i)) (s2U_symm hU) _ h1
    rw [s2C_tcc η hU] at h2
    exact h2
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j

/-- **For small `η` the block map takes values in the representatives of anti-linear forms.** -/
theorem p1hsBlkL_mem_formsSub {η : Section E2 sphere3} (hc : IsContSection u η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hsmall : ∀ i, ∀ p ∈ KP,
      ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ e / 2) :
    p1hsBlkL J hu hA he hs G δ h0 hmono 0 v ∈ formsSub J A δ h0 hmono :=
  ⟨s2Fu J u η, p1hsFu_isAntiOff_of_small J hu hs η fun i p hp =>
      (hsmall i p hp).trans (by linarith [he]),
    isFormRep_p1hsBlkL hc hr fun i p hp => hsmall i p (closedDisc_sub_KP hp)⟩

end Pieces

/-! ## 3. The section -/

section Sc

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A) {e : ℝ} (he : 0 < e) (hs : P1hsEps J u A e) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- Level `n` of the map on the blocks: `Φ ∘ p1hsBlkL`. -/
def p1hsFL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  s2Phi J hu hA δ h0 hmono n (p1hsBlkL J hu hA he hs G δ h0 hmono n v)

lemma toBase_p1hsFL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (p1hsFL J hu hA he hs G δ h0 hmono n v) =
      p1hsFL J hu hA he hs G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  rw [p1hsFL, toBase_s2Phi, toBase_p1hsBlkL]; rfl

lemma p1hsFL_mem_level (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    p1hsFL J hu hA he hs G δ h0 hmono n v ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, toBase_p1hsFL]
  exact s2Phi_mem J hu hA δ h0 hmono _

/-- `f_u` on level `n`. -/
def p1hsFn (n : ℕ) (x : (s2SecSc hu hA δ h0 hmono) n) : (s2FibSc J hu hA δ h0 hmono) n :=
  ⟨p1hsFL J hu hA he hs G δ h0 hmono n x.1, p1hsFL_mem_level J hu hA he hs G δ h0 hmono n x.1⟩

/-- **The section `f_u` at `u`**, from `H^{3,δ₀}_c(S², u*TS²)` to the fibre over `u`. -/
def p1hsF : (s2SecSc hu hA δ h0 hmono) 0 → (s2FibSc J hu hA δ h0 hmono) 0 :=
  p1hsFn J hu hA he hs G δ h0 hmono 0

lemma toBase_p1hsFn (n : ℕ) (x : (s2SecSc hu hA δ h0 hmono) n) :
    (s2FibSc J hu hA δ h0 hmono).toBase n (p1hsFn J hu hA he hs G δ h0 hmono n x) =
      p1hsF J hu hA he hs G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase n x) := by
  apply Subtype.ext
  rw [s2Fib_coe_toBase]
  change (fibreBlocks A δ h0 hmono).toBase n (p1hsFL J hu hA he hs G δ h0 hmono n x.1) =
    p1hsFL J hu hA he hs G δ h0 hmono 0 ((s2SecSc hu hA δ h0 hmono).toBase n x).1
  rw [toBase_p1hsFL, s2Sec_coe_toBase]

lemma levelMap_eq_p1hsF (n : ℕ) (x : (s2SecSc hu hA δ h0 hmono) n) :
    levelMap (p1hsF J hu hA he hs G δ h0 hmono) n x = p1hsFn J hu hA he hs G δ h0 hmono n x :=
  levelMap_eq_of_toBase_eq (toBase_p1hsFn J hu hA he hs G δ h0 hmono n x)

/-- **`f_u` maps level `m` to level `m`**: sections of class `(3+m, δ_m)` to forms of class
`(2+m, δ_m)`. -/
theorem mapsTo_level_p1hsF (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m) :
    p1hsF J hu hA he hs G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((s2FibSc J hu hA δ h0 hmono).toBase m) :=
  ⟨p1hsFn J hu hA he hs G δ h0 hmono m x, toBase_p1hsFn J hu hA he hs G δ h0 hmono m x⟩

theorem contDiff_p1hsFn (n : ℕ) : ContDiff ℝ ∞ (p1hsFn J hu hA he hs G δ h0 hmono n) := by
  have : CompleteSpace ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n) :=
    ((fibreBlocks A δ h0 hmono).isClosed_levelSub (isClosed_fibreSpace J A δ h0 hmono)
      n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n).subtypeₗᵢ ?_
  exact ((s2Phi J hu hA δ h0 hmono n).contDiff.comp
    (contDiff_p1hsBlkL J hu hA he hs G δ h0 hmono n)).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL.contDiff

/-- **Every level map of `f_u` is `C^∞`.** -/
theorem contDiff_levelMap_p1hsF (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (p1hsF J hu hA he hs G δ h0 hmono) m) := by
  rw [funext (levelMap_eq_p1hsF J hu hA he hs G δ h0 hmono m)]
  exact contDiff_p1hsFn J hu hA he hs G δ h0 hmono m

/-- **`p1hsF` is sc-smooth** on the whole section space. -/
theorem isScSmooth_p1hsF : IsScSmooth univ (p1hsF J hu hA he hs G δ h0 hmono) :=
  ncMap_isScSmooth_of (mapsTo_level_p1hsF J hu hA he hs G δ h0 hmono)
    (contDiff_levelMap_p1hsF J hu hA he hs G δ h0 hmono)

/-- Proposition 4.25 for `p1hsF` on the whole section space. -/
theorem prop_4_25_p1hsF : Prop_4_25 univ (p1hsF J hu hA he hs G δ h0 hmono) ⊥ ⊤ := by
  have h := ncMap_prop_4_25_shift (s2SecSc hu hA δ h0 hmono).smooth.zero_mem
    (mapsTo_level_p1hsF J hu hA he hs G δ h0 hmono)
    (contDiff_levelMap_p1hsF J hu hA he hs G δ h0 hmono)
  have e : ncMap_shift (p1hsF J hu hA he hs G δ h0 hmono) 0 = p1hsF J hu hA he hs G δ h0 hmono :=
    funext fun x => by simp only [ncMap_shift, add_zero]
  rwa [e] at h

/-- **`p1hsF` represents `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`** when `‖η‖ ≤ e/2` in the
discs. -/
theorem p1hsF_rep {η : Section E2 sphere3} (hc : IsContSection u η)
    {x : (s2SecSc hu hA δ h0 hmono) 0} (hr : IsRep η x.1)
    (hsm : ∀ i, ∀ p ∈ KP,
      ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ e / 2) :
    IsFormRep (s2Fu J u η) (p1hsF J hu hA he hs G δ h0 hmono x).1 := by
  have e1 : (p1hsF J hu hA he hs G δ h0 hmono x).1 = p1hsBlkL J hu hA he hs G δ h0 hmono 0 x.1 :=
    s2Phi_fix J hu hA δ h0 hmono (formsSub_le J A δ h0 hmono
      (p1hsBlkL_mem_formsSub (hA := hA) (he := he) (hs := hs) (G := G) hc hr hsm))
  rw [e1]
  exact isFormRep_p1hsBlkL hc hr fun i p hp => hsm i p (closedDisc_sub_KP hp)

end Sc

end S2DegLin

end GWMemoir
