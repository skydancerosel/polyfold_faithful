import GWMemoir.P1Hs14

/-!
# The section `∂̄` over the smooth charts is regularizing, for every radius

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102), for
`p1hsF` (`GWMemoir.P1Hs10`) at a smooth centre `u` on `sphere3`, `J = j`: if `η` is of class
`(3+m, δ_m)` and `Γ(ex(u, η), u)⁻¹ ∂̄ ex(u, η)` of class `(3+m, δ_{m+1})`, then `η` is of class
`(4+m, δ_{m+1})`.  The bound `e/2` on the readings of `η` is arbitrary.

* `p1hsReg_pt`, `p1hsRF`, `p1hsReg_blockEq`: the equation
  `(1 + T) ∂_s w + R (1 + T) ∂_t w = F` for the block `w` of a disc;
* `p1hsReg_disc_up`, **`p1hsReg_regularizing`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

/-! ## 1. The pointwise identity in the open disc -/

/-- **In the open disc the frozen operator is the first-order part of `f_u`**: with `1 + T = C̃`
and `2 Q_{a0d'l}` the entries of `C̃` and `R C̃`. -/
theorem p1hsReg_pt {u : sphere3.S → S2} (z : S2) (ε ε₀ e : ℝ) (he : 0 < e) (hle : e ≤ ε₀)
    {Y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ} (hp : s2pt Y ∈ closedDisc)
    (hc : ‖s2cv Y‖ ≤ e / 2) (hgood : (sphere3.place z ε (s2pt Y), s2cv Y) ∈ s2Good jStd u z)
    (D : Fin 2 → Fin (Module.finrank ℝ E2) → ℝ) (a : Fin (Module.finrank ℝ E2)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + p1hsgT u z ε e a l Y) * D 0 l +
        ∑ l, (∑ j, s2Sgn u z * Jc s2Rot a j *
            ((if j = l then (1 : ℝ) else 0) + p1hsgT u z ε e j l Y)) *
          D 1 l =
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
        2 * s2gQ jStd u z ε ε₀ a 0 t.1 t.2 Y * D t.1 t.2 := by
  have hε₀ : 0 < ε₀ := he.trans_le hle
  have hc0 : ‖s2cv Y‖ ≤ ε₀ / 2 := hc.trans (by linarith)
  have hxc : s2xc z ε Y = (sphere3.place z ε (s2pt Y), s2cv Y) := rfl
  have hQ : ∀ (d' : Fin 2) (l : Fin (Module.finrank ℝ E2)), 2 * s2gQ jStd u z ε ε₀ a 0 d' l Y =
      if d' = 0 then Jc (s2Ct u z (sphere3.place z ε (s2pt Y), s2cv Y)) a l
        else ∑ j, s2Sgn u z * Jc s2Rot a j *
          Jc (s2Ct u z (sphere3.place z ε (s2pt Y), s2cv Y)) j l :=
    fun d' l => by
      rw [s2gQ_eq hε₀ hp hc0, hxc]
      exact s2_crd_Qm z hgood d' a l
  have hT : ∀ j l, (if j = l then (1 : ℝ) else 0) + p1hsgT u z ε e j l Y =
      Jc (s2Ct u z (sphere3.place z ε (s2pt Y), s2cv Y)) j l := fun j l => by
    rw [p1hsgT_eq he hp hc j l, hxc]
  simp only [hT]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two (f := fun d' : Fin 2 =>
    ∑ l : Fin (Module.finrank ℝ E2), 2 * s2gQ jStd u z ε ε₀ a 0 d' l Y * D d' l)]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [hQ]; simp
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [hQ]; simp

/-! ## 2. The right side -/

section F

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) {e : ℝ} (he : 0 < e)
  (hs : P1hsEps jStd u A e) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `β P_{a0}(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def p1hsRP (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  incT δ h0 hmono m (idCC.op (3 + m) (Neck.δ_nonneg δ h0 hmono m) contDiff_discCut
    tsupport_discCut_KP (Neck.δ_nonneg δ h0 hmono m)
    (p1hscP jStd hu hA he hs G δ h0 hmono m v i a 0))

/-- `Q_{a0d'l}(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def p1hsRQ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a : Fin (Module.finrank ℝ E2)) (t : Fin 2 × Fin (Module.finrank ℝ E2)) :
    H (2 + m + 1) (le_refl (0 : ℝ)) :=
  incT δ h0 hmono m (p1hscQ jStd hu hA he hs G δ h0 hmono m v i a 0 t.1 t.2)

/-- The right side `2ε y_a − 2ε β P_{a0} + ∑ 2 Q_{a0d'l} ∂_{d'} β rec_l`. -/
def p1hsRF (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (y : Fin (Module.finrank ℝ E2) → H (2 + m + 1) (le_refl (0 : ℝ)))
    (a : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  ((2 * A.ε i) • y a - (2 * A.ε i) • p1hsRP hu hA he hs G δ h0 hmono m v i a) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), (2 : ℝ) •
      ncFR_mulL (by omega) (by omega) le_rfl (p1hsRQ hu hA he hs G δ h0 hmono m v i a t)
        (s2RegZ hu hA G δ h0 hmono m v i t)

lemma coeFn_p1hsRP (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a : Fin (Module.finrank ℝ E2)) :
    (H.val (p1hsRP hu hA he hs G δ h0 hmono m v i a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p *
      s2gP jStd u (A.center i) (A.ε i) e a 0
        (s2yPt hu hA G δ h0 hmono m v i p) := by
  filter_upwards [ChartChange.coeFn_op (D := idCC) contDiff_discCut tsupport_discCut_KP
      (Neck.δ_nonneg δ h0 hmono m) (p1hscP jStd hu hA he hs G δ h0 hmono m v i a 0),
    coeFn_p1hscP jStd hu hA he hs G δ h0 hmono m v i a 0] with p h1 h2
  exact h1.trans (congrArg (discCut p * ·) h2)

lemma coeFn_p1hsRF (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (y : Fin (Module.finrank ℝ E2) → H (2 + m + 1) (le_refl (0 : ℝ)))
    (a : Fin (Module.finrank ℝ E2)) :
    (H.val (p1hsRF hu hA he hs G δ h0 hmono m v i y a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      2 * A.ε i * H.val (y a) p - 2 * A.ε i * (discCut p *
        s2gP jStd u (A.center i) (A.ε i) e a 0
          (s2yPt hu hA G δ h0 hmono m v i p)) +
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), 2 *
        (s2gQ jStd u (A.center i) (A.ε i) e a 0 t.1 t.2
            (s2yPt hu hA G δ h0 hmono m v i p) *
          (dCut t.1 p *
            H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, t.2))
              p)) := by
  set P := p1hsRP hu hA he hs G δ h0 hmono m v i a
  set W : Fin 2 × Fin (Module.finrank ℝ E2) → H (2 + m + 1) (le_refl (0 : ℝ)) := fun t =>
    ncFR_mulL (by omega) (by omega) le_rfl (p1hsRQ hu hA he hs G δ h0 hmono m v i a t)
      (s2RegZ hu hA G δ h0 hmono m v i t) with hW
  have e : p1hsRF hu hA he hs G δ h0 hmono m v i y a =
      ((2 * A.ε i) • y a - (2 * A.ε i) • P) + ∑ t, (2 : ℝ) • W t := rfl
  rw [e]
  filter_upwards [val_add_ae ((2 * A.ε i) • y a - (2 * A.ε i) • P) (∑ t, (2 : ℝ) • W t),
    val_sub_ae ((2 * A.ε i) • y a) ((2 * A.ε i) • P), val_smul_ae (2 * A.ε i) (y a),
    val_smul_ae (2 * A.ε i) P, coeFn_p1hsRP hu hA he hs G δ h0 hmono m v i a,
    s2_coeFn_sumH fun t => (2 : ℝ) • W t,
    ae_all_iff.2 fun t => val_smul_ae (2 : ℝ) (W t),
    ae_all_iff.2 fun t => ncFR_val_mulL (by omega : 3 ≤ 2 + m + 1) (by omega : 2 ≤ 2 + m + 1)
      le_rfl (p1hsRQ hu hA he hs G δ h0 hmono m v i a t) (s2RegZ hu hA G δ h0 hmono m v i t),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      coeFn_p1hscQ jStd hu hA he hs G δ h0 hmono m v i a 0 t.1 t.2,
    ae_all_iff.2 fun t => coeFn_s2RegZ hu hA G δ h0 hmono m v i t]
    with p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [h1, h2, h3, h4, h5, h6, smul_eq_mul, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h7 t, smul_eq_mul]
  congr 1
  rw [hW]
  dsimp only
  rw [h8 t]
  change H.val (p1hscQ jStd hu hA he hs G δ h0 hmono m v i a 0 t.1 t.2) p *
    H.val (s2RegZ hu hA G δ h0 hmono m v i t) p = _
  rw [h9 t, h10 t]

end F

/-! ## 3. The equation in a disc -/

section Eq

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) {e : ℝ} (he : 0 < e)
  (hs : P1hsEps jStd u A e) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The frozen equation in the disc `i`**: for `x` of class `(3+m, δ_m)` with `K ‖x‖ ≤ e/2`,
`K` the bound of `s2_sup_bound`, and `f_u(x)` of class `(3+m, δ_{m+1})`, the block `w = x_i` solves
`(1 + T) ∂_s w + R (1 + T) ∂_t w = F` with `F` of class `H^{(2+m)+1,0}`. -/
theorem p1hsReg_blockEq (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m)
    (hxU : s2SupK hu A hA * ‖(s2SecSc hu hA δ h0 hmono).toBase m x‖ ≤ e / 2)
    (hfx : p1hsF jStd hu hA he hs G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((s2FibSc jStd hu hA δ h0 hmono).toBase (m + 1)))
    (i : Fin A.nd) :
    ∃ F : Fin (Module.finrank ℝ E2) → H (2 + m + 1) (le_refl (0 : ℝ)), ∀ a, ∀ᵐ p ∂cyl,
      ∑ l, ((if a = l then (1 : ℝ) else 0) +
        H.val (p1hsRG hu hA he hs G δ h0 hmono m x.1 i a l) p) *
          H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (x.1.1 (i, l)))) p +
        ∑ l, (∑ j, s2Sgn u (A.center i) * Jc s2Rot a j *
            ((if j = l then (1 : ℝ) else 0) +
              H.val (p1hsRG hu hA he hs G δ h0 hmono m x.1 i j l) p)) *
          H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (x.1.1 (i, l)))) p =
        H.val (F a) p := by
  obtain ⟨f', hf'⟩ := hfx
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 = (blocks A δ h0 hmono).toBase m x.1 := ⟨_, rfl⟩
  have hx0 : ((s2SecSc hu hA δ h0 hmono).toBase m x).1 = v0 :=
    (s2Sec_coe_toBase hu hA δ h0 hmono m x).trans hv0.symm
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hu hA δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x)
  rw [hx0] at hr
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  -- the coordinates are bounded on `KP`
  have hsmall : ∀ i, ∀ p ∈ KP,
      ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ e / 2 := fun i p hp => by
    refine (s2_sup_bound hu hA hc hr i hp).trans ?_
    rw [← hx0]; exact hxU
  have hfix : (p1hsF jStd hu hA he hs G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x)).1 =
      p1hsBlkL jStd hu hA he hs G δ h0 hmono 0 ((s2SecSc hu hA δ h0 hmono).toBase m x).1 :=
    s2Phi_fix jStd hu hA δ h0 hmono (formsSub_le jStd A δ h0 hmono (by
      rw [hx0]
      exact p1hsBlkL_mem_formsSub (hA := hA) (he := he) (hs := hs) (G := G) hc hr hsmall))
  -- the block of `f_u(x)` on level `m + 1`
  have hblk : ∀ a, H.val (f'.1.1 (i, 0, a)) =
      H.val (p1hsblk jStd hu hA he hs G δ h0 hmono m x.1 (i, 0, a)) := fun a => by
    have e1 := congrArg Subtype.val hf'
    rw [s2Fib_coe_toBase, hfix, hx0, hv0,
      ← toBase_p1hsBlkL] at e1
    rw [← val_fibre_toBase (m + 1) f'.1 (i, 0, a), e1, val_fibre_toBase]
    rfl
  refine ⟨p1hsRF hu hA he hs G δ h0 hmono m x.1 i fun a => inclH (le_refl 0)
    (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega) (Neck.δ_nonneg δ h0 hmono (m + 1))
      (f'.1.1 (i, 0, a)), fun a => ?_⟩
  -- the derivatives
  have Dl := fun l => (exists_discC1U sphere3_chartsOnto hu hA δ h0 hmono hc hr i
    l).some
  have hDs : ∀ l, H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (x.1.1 (i, l)))) =
      H.val (dH δ h0 hmono 0 (v0.1 (i, l))) := fun l =>
    val_dsH_eq _ _ (by rw [hv0, val_blocks_toBase]; rfl)
  have hDt : ∀ l, H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (x.1.1 (i, l)))) =
      H.val (dH δ h0 hmono 1 (v0.1 (i, l))) := fun l =>
    val_dtH_eq _ _ (by rw [hv0, val_blocks_toBase]; rfl)
  have hDL : ∀ d l, H.val (dHL δ h0 hmono m d (x.1.1 (i, l))) =
      H.val (dH δ h0 hmono d (v0.1 (i, l))) := fun d l =>
    val_dHL δ h0 hmono m d _ _ (by rw [hv0, val_blocks_toBase])
  have hrec : ∀ l,
      H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m x.1).1 (i, l)) =
        H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono 0 v0).1 (i, l)) :=
    fun l => by rw [hv0]; exact val_recOp_toBase m x.1 (i, l)
  filter_upwards [coeFn_p1hsRF hu hA he hs G δ h0 hmono m x.1 i (fun a => inclH (le_refl 0)
      (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega) (Neck.δ_nonneg δ h0 hmono (m + 1))
        (f'.1.1 (i, 0, a))) a,
    coeFn_p1hsblk jStd hu hA he hs G δ h0 hmono m x.1 (i, 0, a),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      coeFn_s2ruL_pt hu hA G δ h0 hmono m x.1 i t.1 t.2,
    ae_all_iff.2 fun l => (Dl l).ae_gd 0, ae_all_iff.2 fun l => (Dl l).ae_gd 1,
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr i l,
    ae_all_iff.2 fun j => ae_all_iff.2 fun l => coeFn_p1hsRG hu hA he hs G δ h0 hmono m x.1 i j l,
    ae_disc_or_ext] with p hF hB hR hg0 hg1 hrc hG hde
  set Y := s2yPt hu hA G δ h0 hmono m x.1 i p with hYdef
  -- the left side is `∑ 2 Q_{a0d'l} ∂_{d'} w_l`
  have hkey : ∑ l, ((if a = l then (1 : ℝ) else 0) +
        p1hsgT u (A.center i) (A.ε i) e a l Y) *
        H.val (dH δ h0 hmono 0 (v0.1 (i, l))) p +
      ∑ l, (∑ j, s2Sgn u (A.center i) * Jc s2Rot a j * ((if j = l then (1 : ℝ) else 0) +
        p1hsgT u (A.center i) (A.ε i) e j l Y)) *
        H.val (dH δ h0 hmono 1 (v0.1 (i, l))) p =
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
        2 * s2gQ jStd u (A.center i) (A.ε i) e a 0 t.1 t.2 Y *
          H.val (dH δ h0 hmono t.1 (v0.1 (i, t.2))) p := by
    rcases hde with ⟨hxS, hxD | hxE⟩
    · have hpc : p ∈ closedDisc := discD_sub_closedDisc hxD
      have hY : Y = Sum.elim (fun m => s2aPt m p) fun l =>
          crd l (s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) := by
        rw [hYdef]
        simp only [s2yPt, hrec, hrc, chiP_eq_one hpc, one_mul]
        rfl
      have hYpt : s2pt Y = p := by rw [hY]; exact s2pt_aPt hpc _
      have hYcv : s2cv Y = s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p) := by
        rw [hY, s2cv_elim]; exact ncAny_vec_crd _
      have hc1 : ‖s2cv Y‖ ≤ e / 2 := by
        rw [hYcv]; exact hsmall i p (discD_sub_KP hxD)
      have hgood := hs i (s2pt Y) (by rw [hYpt]; exact discD_sub_KP hxD)
        (s2cv Y) (hc1.trans (by linarith))
      exact p1hsReg_pt (A.center i) (A.ε i) e e he le_rfl
        (by rw [hYpt]; exact hpc) hc1 hgood
        (fun d l => H.val (dH δ h0 hmono d (v0.1 (i, l))) p) a
    · have hz : ∀ d l, H.val (dH δ h0 hmono d (v0.1 (i, l))) p = 0 := fun d l => by
        fin_cases d
        · exact (hg0 l).trans ((Dl l).gd_eq_zero sphere3_chartsOnto hxS hxE 0)
        · exact (hg1 l).trans ((Dl l).gd_eq_zero sphere3_chartsOnto hxS hxE 1)
      simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
  simp only [hDs, hDt, hG]
  rw [hkey, hF]
  change _ = 2 * A.ε i * H.val (f'.1.1 (i, 0, a)) p - _ + _
  rw [hblk, hB]
  simp only [hR, hDL]
  rw [mul_add, add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact s2Reg_alg1 _ _ _ _ hε

end Eq

/-! ## 4. The regularizing clause -/

section Reg

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) {e : ℝ} (he : 0 < e)
  (hs : P1hsEps jStd u A e) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Each disc block is of class `H^{4+m,0}`** when `f_u(x)` is on level `m + 1`. -/
theorem p1hsReg_disc_up (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m)
    (hxU : s2SupK hu A hA * ‖(s2SecSc hu hA δ h0 hmono).toBase m x‖ ≤ e / 2)
    (hfx : p1hsF jStd hu hA he hs G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((s2FibSc jStd hu hA δ h0 hmono).toBase (m + 1)))
    (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2)) :
    ∃ w : H (2 + m + 2) (le_refl (0 : ℝ)), H.val w = H.val (x.1.1 (i, l)) := by
  obtain ⟨F, hF⟩ := p1hsReg_blockEq hu hA he hs G δ h0 hmono m x hxU hfx i
  obtain ⟨w, hw⟩ := ncFR_core (k := 2 + m) (by omega) (ncFR_hasMul m)
    (fun a j => s2Sgn u (A.center i) * Jc s2Rot a j)
    (isCxMat_sgnRot u (A.center i)) (p1hsRG hu hA he hs G δ h0 hmono m x.1 i)
    (p1hsRGI hu hA he hs G δ h0 hmono m x.1 i) (p1hsRG_inv hu hA he hs G δ h0 hmono m x.1 i)
    (p1hsRG_inv' hu hA he hs G δ h0 hmono m x.1 i)
    (fun l => incT δ h0 hmono m (x.1.1 (i, l))) F hF l
  exact ⟨w, hw⟩

/-- **The regularizing clause of Proposition 4.7 for sections of every size**: if `K ‖x‖ ≤ e/2`
and `f_u(x)` is of class `(3+m, δ_{m+1})` for `x` of class `(3+m, δ_m)`, then `x` is of class
`(4+m, δ_{m+1})`. -/
theorem p1hsReg_regularizing (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m)
    (hxU : s2SupK hu A hA * ‖(s2SecSc hu hA δ h0 hmono).toBase m x‖ ≤ e / 2)
    (hfx : p1hsF jStd hu hA he hs G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((s2FibSc jStd hu hA δ h0 hmono).toBase (m + 1))) :
    (s2SecSc hu hA δ h0 hmono).toBase m x ∈ range ((s2SecSc hu hA δ h0 hmono).toBase (m + 1)) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  choose w hw using fun il : Fin A.nd × Fin (Module.finrank ℝ E2) =>
    p1hsReg_disc_up hu hA he hs G δ h0 hmono m x hxU hfx il.1 il.2
  set hd := Neck.δ_nonneg δ h0 hmono (m + 1)
  set chiT : H (2 + m + 2) (le_refl (0 : ℝ)) →L[ℝ] H (3 + (m + 1)) hd :=
    (inclH hd hd (by omega : 3 + (m + 1) ≤ 2 + m + 2) le_rfl).comp
      (idCC.op (2 + m + 2) (le_refl 0) contDiff_chiP tsupport_chiP hd) with hchiT
  let z : (blocks A δ h0 hmono) (m + 1) :=
    ⟨fun il => chiT (w il), fun jk => hnn.elim jk.1⟩
  have hξ0 : (blocks A δ h0 hmono).toBase m x.1 ∈ sectionSpace A δ h0 hmono := x.2
  have hz : (blocks A δ h0 hmono).toBase (m + 1) z = (blocks A δ h0 hmono).toBase m x.1 := by
    refine Prod.ext (funext fun il => ?_) (funext fun jk => hnn.elim jk.1)
    apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    change H.val (((blocks A δ h0 hmono).toBase (m + 1) z).1 il) =
      H.val (((blocks A δ h0 hmono).toBase m x.1).1 il)
    obtain ⟨i, l⟩ := il
    have hc := s2_chiP_mul_of_mem hu hξ0 (i, l)
    rw [val_blocks_toBase] at hc
    rw [val_blocks_toBase, val_blocks_toBase, ← hc]
    change H.val (idCC.op (2 + m + 2) (le_refl 0) contDiff_chiP tsupport_chiP hd (w (i, l))) = _
    rw [ChartChange.val_op contDiff_chiP tsupport_chiP hd _, hw (i, l)]
  refine (mem_range_toBase_ofSubspace (blocks A δ h0 hmono)
    (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto hu A hA δ h0 hmono) (m + 1) _).2 ⟨z, ?_⟩
  rw [hz, s2Sec_coe_toBase]

end Reg

end S2DegLin

end GWMemoir
