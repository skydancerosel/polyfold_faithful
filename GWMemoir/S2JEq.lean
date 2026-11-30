import GWMemoir.S2JFrame

/-!
# The frozen equation of `f_u` in a disc, for a general almost complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
on `sphere3`, `Q = S²` with a smooth almost complex structure `J`, at a smooth centre `u`.  Let
`x` be a section of class `(3+m, δ_m)` in the ball of radius `s2RegRad` with `f_u(x)` of class
`(3+m, δ_{m+1})`.  In the disc `i`, the block `w = x_i` satisfies
`C̃ ∂_s w + b K C̃ ∂_t w = F` with `F` of class `H^{(2+m)+1,0}` (the right side `s2RegF` of
`GWMemoir.S2DegLin.S2DegRegEq`, for `J`), where `K = J̃(U(place p))` varies with `p`.  Multiplying
by the frame change `Ψ` of `GWMemoir.S2DegLin.S2J.S2JFrame` gives

  `(1 + G) ∂_s w + (b K_c) (1 + G) ∂_t w = F'`,  `F' = (1 + (Ψ − 1)) F`,

(**`s2Reg_blockEq`**), the shape of `GWMemoir.ncFR_core` with the constant complex matrix
`J₀ = b K_c`.

* `s2RegRad`: the radius, below `s2Rad`;
* `s2Reg_pt`: the pointwise identity in the open disc;
* `s2RegP`, `s2RegQ`, `s2RegZ`, `s2RegF`, `coeFn_s2RegF`: the right side;
* `s2RegGJ`, `s2RegGJI`, `s2RegFJ`: the entries of `G`, `(1 + G)⁻¹ − 1`, `Ψ − 1` in
  `H^{(2+m)+1,0}`, `s2RegGJ_inv`, `s2RegGJ_inv'`;
* **`s2Reg_blockEq`**.

At `J = jStd` the frame change is not needed (`GWMemoir.S2DegLin.S2DegRegEq`).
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

/-! ## 1. The radius -/

section Rad

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A)

/-- **The radius of the ball on which Proposition 4.7 is proved.** -/
def s2RegRad : ℝ := min (s2Rad hu hA J) ((s2RegEps J hu hA / 2) / (s2SupK hu A hA + 1))

lemma s2RegRad_pos : 0 < s2RegRad J hu hA :=
  lt_min (s2Rad_pos hu hA J)
    (div_pos (half_pos (s2RegEps_pos J hu hA)) (by linarith [s2SupK_nonneg hu A hA]))

lemma s2RegRad_le_rad : s2RegRad J hu hA ≤ s2Rad hu hA J := min_le_left _ _

end Rad

/-! ## 2. The pointwise identity in the open disc -/

/-- **In the open disc the frame-changed frozen operator is `Ψ` times the first-order part of
`f_u`**: with `1 + G = Ψ C̃`, `1 + (Ψ − 1) = Ψ` and `2 Q_{b0d'l}` the entries of `C̃` and
`b K C̃`. -/
theorem s2Reg_pt {u : sphere3.S → S2} (J : AlmostComplexStructure E2 S2) (z : S2)
    (ε ε₀ ε₁ : ℝ) (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₀)
    {Y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ} (hp : s2pt Y ∈ closedDisc)
    (hc : ‖s2cv Y‖ ≤ ε₁ / 2) (hgood : (sphere3.place z ε (s2pt Y), s2cv Y) ∈ s2Good J u z)
    (D : Fin 2 → Fin (Module.finrank ℝ E2) → ℝ) (a : Fin (Module.finrank ℝ E2)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + s2gG J u z ε ε₁ a l Y) * D 0 l +
        ∑ l, (∑ j, s2ChSgn z * Jc (s2Kc J u z ε) a j *
            ((if j = l then (1 : ℝ) else 0) + s2gG J u z ε ε₁ j l Y)) * D 1 l =
      ∑ b, ((if a = b then (1 : ℝ) else 0) + s2gF J u z ε ε₁ a b Y) *
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), 2 * s2gQ J u z ε ε₀ b 0 t.1 t.2 Y * D t.1 t.2 := by
  have hε₀ : 0 < ε₀ := hε₁.trans_le hle
  have hc0 : ‖s2cv Y‖ ≤ ε₀ / 2 := hc.trans (by linarith)
  have hxc : s2xc z ε Y = (sphere3.place z ε (s2pt Y), s2cv Y) := rfl
  have hQ : ∀ (b : Fin (Module.finrank ℝ E2)) (d' : Fin 2) (l : Fin (Module.finrank ℝ E2)),
      2 * s2gQ J u z ε ε₀ b 0 d' l Y =
      if d' = 0 then Jc (s2Ct J u z (s2xc z ε Y)) b l
        else ∑ j, s2ChSgn z * Jc (s2Kf J u z ε Y) b j * Jc (s2Ct J u z (s2xc z ε Y)) j l :=
    fun b d' l => by
      rw [s2gQ_eq hε₀ hp hc0, hxc]
      exact s2_crd_Qm J z hgood d' b l
  have hin : ∀ b : Fin (Module.finrank ℝ E2),
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), 2 * s2gQ J u z ε ε₀ b 0 t.1 t.2 Y * D t.1 t.2 =
      ∑ l, Jc (s2Ct J u z (s2xc z ε Y)) b l * D 0 l +
        ∑ l, (∑ j, s2ChSgn z * Jc (s2Kf J u z ε Y) b j * Jc (s2Ct J u z (s2xc z ε Y)) j l) *
          D 1 l := fun b => by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two (f := fun d' : Fin 2 =>
      ∑ l : Fin (Module.finrank ℝ E2), 2 * s2gQ J u z ε ε₀ b 0 d' l Y * D d' l)]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [hQ]; simp
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [hQ]; simp
  simp only [s2gG_core hε₁ hp hc, s2gF_core hε₁ hp hc, hin]
  exact s2_frame_alg _ _ _ _ (s2Fm_comm Y) _ D a

/-! ## 3. The right side -/

section F

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `β P_{a0}(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def s2RegP (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  incT δ h0 hmono m (idCC.op (3 + m) (Neck.δ_nonneg δ h0 hmono m) contDiff_discCut
    tsupport_discCut_KP (Neck.δ_nonneg δ h0 hmono m) (s2cP J hu hA G δ h0 hmono m v i a 0))

/-- `Q_{a0d'l}(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def s2RegQ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a : Fin (Module.finrank ℝ E2)) (t : Fin 2 × Fin (Module.finrank ℝ E2)) :
    H (2 + m + 1) (le_refl (0 : ℝ)) :=
  incT δ h0 hmono m (s2cQ J hu hA G δ h0 hmono m v i a 0 t.1 t.2)

/-- `∂_{d'} β · rec_{i,l} v` on level `m`, read in `H^{(2+m)+1,0}`. -/
def s2RegZ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (t : Fin 2 × Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  incT δ h0 hmono m (idCC.op (3 + m) (Neck.δ_nonneg δ h0 hmono m) (contDiff_dCut t.1)
    (tsupport_dCut_KP t.1) (Neck.δ_nonneg δ h0 hmono m)
    ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, t.2)))

/-- The right side `2ε y_a − 2ε β P_{a0} + ∑ 2 Q_{a0d'l} ∂_{d'} β rec_l`. -/
def s2RegF (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (y : Fin (Module.finrank ℝ E2) → H (2 + m + 1) (le_refl (0 : ℝ)))
    (a : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  ((2 * A.ε i) • y a - (2 * A.ε i) • s2RegP J hu hA G δ h0 hmono m v i a) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), (2 : ℝ) •
      ncFR_mulL (by omega) (by omega) le_rfl (s2RegQ J hu hA G δ h0 hmono m v i a t)
        (s2RegZ hu hA G δ h0 hmono m v i t)

lemma coeFn_s2RegP (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a : Fin (Module.finrank ℝ E2)) :
    (H.val (s2RegP J hu hA G δ h0 hmono m v i a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p *
      s2gP J u (A.center i) (A.ε i) (s2BlkEps J hu hA) a 0
        (s2yPt hu hA G δ h0 hmono m v i p) := by
  filter_upwards [ChartChange.coeFn_op (D := idCC) contDiff_discCut tsupport_discCut_KP
      (Neck.δ_nonneg δ h0 hmono m) (s2cP J hu hA G δ h0 hmono m v i a 0),
    coeFn_s2cP J hu hA G δ h0 hmono m v i a 0] with p h1 h2
  exact h1.trans (congrArg (discCut p * ·) h2)

lemma coeFn_s2RegZ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (t : Fin 2 × Fin (Module.finrank ℝ E2)) :
    (H.val (s2RegZ hu hA G δ h0 hmono m v i t) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => dCut t.1 p *
      H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, t.2)) p :=
  ChartChange.coeFn_op (D := idCC) (contDiff_dCut t.1) (tsupport_dCut_KP t.1)
    (Neck.δ_nonneg δ h0 hmono m)
    ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, t.2))

lemma coeFn_s2RegF (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (y : Fin (Module.finrank ℝ E2) → H (2 + m + 1) (le_refl (0 : ℝ)))
    (a : Fin (Module.finrank ℝ E2)) :
    (H.val (s2RegF J hu hA G δ h0 hmono m v i y a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      2 * A.ε i * H.val (y a) p - 2 * A.ε i * (discCut p *
        s2gP J u (A.center i) (A.ε i) (s2BlkEps J hu hA) a 0
          (s2yPt hu hA G δ h0 hmono m v i p)) +
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), 2 *
        (s2gQ J u (A.center i) (A.ε i) (s2BlkEps J hu hA) a 0 t.1 t.2
            (s2yPt hu hA G δ h0 hmono m v i p) *
          (dCut t.1 p *
            H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, t.2))
              p)) := by
  set P := s2RegP J hu hA G δ h0 hmono m v i a
  set W : Fin 2 × Fin (Module.finrank ℝ E2) → H (2 + m + 1) (le_refl (0 : ℝ)) := fun t =>
    ncFR_mulL (by omega) (by omega) le_rfl (s2RegQ J hu hA G δ h0 hmono m v i a t)
      (s2RegZ hu hA G δ h0 hmono m v i t) with hW
  have e : s2RegF J hu hA G δ h0 hmono m v i y a =
      ((2 * A.ε i) • y a - (2 * A.ε i) • P) + ∑ t, (2 : ℝ) • W t := rfl
  rw [e]
  filter_upwards [val_add_ae ((2 * A.ε i) • y a - (2 * A.ε i) • P) (∑ t, (2 : ℝ) • W t),
    val_sub_ae ((2 * A.ε i) • y a) ((2 * A.ε i) • P), val_smul_ae (2 * A.ε i) (y a),
    val_smul_ae (2 * A.ε i) P, coeFn_s2RegP J hu hA G δ h0 hmono m v i a,
    s2_coeFn_sumH fun t => (2 : ℝ) • W t,
    ae_all_iff.2 fun t => val_smul_ae (2 : ℝ) (W t),
    ae_all_iff.2 fun t => ncFR_val_mulL (by omega : 3 ≤ 2 + m + 1) (by omega : 2 ≤ 2 + m + 1)
      le_rfl (s2RegQ J hu hA G δ h0 hmono m v i a t) (s2RegZ hu hA G δ h0 hmono m v i t),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      coeFn_s2cQ J hu hA G δ h0 hmono m v i a 0 t.1 t.2,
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
  change H.val (s2cQ J hu hA G δ h0 hmono m v i a 0 t.1 t.2) p *
    H.val (s2RegZ hu hA G δ h0 hmono m v i t) p = _
  rw [h9 t, h10 t]

/-- `s2ruL` pointwise on level `m`. -/
lemma coeFn_s2ruL_pt (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd) (d : Fin 2)
    (l : Fin (Module.finrank ℝ E2)) :
    (H.val (s2ruL hu hA G δ h0 hmono m (i, d, l) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      (A.ε i)⁻¹ * (H.val (dHL δ h0 hmono m d (v.1 (i, l))) p - dCut d p *
        H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, l)) p) := by
  rw [val_s2ruL]
  dsimp only
  filter_upwards [Lp.coeFn_smul (A.ε i)⁻¹ (H.val (dHL δ h0 hmono m d (v.1 (i, l))) -
      idCC.compMul (dCut d)
        (H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, l)))),
    Lp.coeFn_sub (H.val (dHL δ h0 hmono m d (v.1 (i, l))))
      (idCC.compMul (dCut d)
        (H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, l)))),
    idCC.coeFn_compMul (contDiff_dCut d).continuous (tsupport_dCut_KP d)
      (H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, l)))]
    with p h1 h2 h3
  rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, smul_eq_mul]
  rfl

end F

/-! ## 4. The frame entries in `H^{(2+m)+1,0}` -/

section H

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The entry `G_{al}``(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def s2RegGJ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (NcAny.compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
      (contDiff_s2gG hu (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) a l) (s2gG_zero a l)
      (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i))

lemma coeFn_s2RegGJ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) :
    (H.val (s2RegGJ J hu hA G δ h0 hmono m v i a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gG J u (A.center i) (A.ε i) (s2RegEps J hu hA) a l
        (s2yPt hu hA G δ h0 hmono m v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_s2gG hu (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) a l) (s2gG_zero a l)
    (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i), coeFn_s2aT δ h0 hmono m]
    with x h1 h2
  refine Eq.trans h1 ?_
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

/-- The entry `((1 + G)⁻¹ − 1)_{al}``(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def s2RegGJI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (NcAny.compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
      (contDiff_s2gGI hu (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) a l) (s2gGI_zero a l)
      (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i))

lemma coeFn_s2RegGJI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) :
    (H.val (s2RegGJI J hu hA G δ h0 hmono m v i a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gGI J u (A.center i) (A.ε i) (s2RegEps J hu hA) a l
        (s2yPt hu hA G δ h0 hmono m v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_s2gGI hu (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) a l) (s2gGI_zero a l)
    (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i), coeFn_s2aT δ h0 hmono m]
    with x h1 h2
  refine Eq.trans h1 ?_
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

/-- The entry `(Ψ − 1)_{al}``(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def s2RegFJ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (NcAny.compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
      (contDiff_s2gF hu (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) a l) (s2gF_zero a l)
      (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i))

lemma coeFn_s2RegFJ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E2)) :
    (H.val (s2RegFJ J hu hA G δ h0 hmono m v i a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gF J u (A.center i) (A.ε i) (s2RegEps J hu hA) a l
        (s2yPt hu hA G δ h0 hmono m v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_s2gF hu (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) a l) (s2gF_zero a l)
    (s2aT δ h0 hmono m) (s2recT hu hA G δ h0 hmono m v i), coeFn_s2aT δ h0 hmono m]
    with x h1 h2
  refine Eq.trans h1 ?_
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

theorem s2RegGJ_inv (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E2)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (s2RegGJ J hu hA G δ h0 hmono m v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (s2RegGJI J hu hA G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => coeFn_s2RegGJ J hu hA G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => coeFn_s2RegGJI J hu hA G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  exact s2gG_inv (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) _ a c

theorem s2RegGJ_inv' (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E2)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (s2RegGJI J hu hA G δ h0 hmono m v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (s2RegGJ J hu hA G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => coeFn_s2RegGJI J hu hA G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => coeFn_s2RegGJ J hu hA G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  exact s2gG_inv' (s2RegEps_pos J hu hA) (s2RegEps_spec J hu hA i) _ a c

end H

/-! ## 5. The equation in a disc -/

section Eq

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The frozen equation in the disc `i`**: for `x` of class `(3+m, δ_m)` in the ball of radius
`s2RegRad` with `f_u(x)` of class `(3+m, δ_{m+1})`, the block `w = x_i` solves
`(1 + G) ∂_s w + (b K_c) (1 + G) ∂_t w = F'` with `F'` of class `H^{(2+m)+1,0}`. -/
theorem s2Reg_blockEq (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m)
    (hxU : ‖(s2SecSc hu hA δ h0 hmono).toBase m x‖ < s2RegRad J hu hA)
    (hfx : s2F J hu hA G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((s2FibSc J hu hA δ h0 hmono).toBase (m + 1)))
    (i : Fin A.nd) :
    ∃ F : Fin (Module.finrank ℝ E2) → H (2 + m + 1) (le_refl (0 : ℝ)), ∀ a, ∀ᵐ p ∂cyl,
      ∑ l, ((if a = l then (1 : ℝ) else 0) +
            H.val (s2RegGJ J hu hA G δ h0 hmono m x.1 i a l) p) *
          H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (x.1.1 (i, l)))) p +
        ∑ l, (∑ j, s2ChSgn (A.center i) * Jc (s2Kc J u (A.center i) (A.ε i)) a j *
            ((if j = l then (1 : ℝ) else 0) +
              H.val (s2RegGJ J hu hA G δ h0 hmono m x.1 i j l) p)) *
          H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (x.1.1 (i, l)))) p =
        H.val (F a) p := by
  obtain ⟨f', hf'⟩ := hfx
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 = (blocks A δ h0 hmono).toBase m x.1 := ⟨_, rfl⟩
  have hx0 : ((s2SecSc hu hA δ h0 hmono).toBase m x).1 = v0 :=
    (s2Sec_coe_toBase hu hA δ h0 hmono m x).trans hv0.symm
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hu hA δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x)
  rw [hx0] at hr
  have hball : (s2SecSc hu hA δ h0 hmono).toBase m x ∈ ball 0 (s2Rad hu hA J) := by
    rw [mem_ball, dist_zero_right]; exact hxU.trans_le (s2RegRad_le_rad J hu hA)
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  -- the block of `f_u(x)` on level `m + 1`
  have hblk : ∀ a, H.val (f'.1.1 (i, 0, a)) =
      H.val (s2blk J hu hA G δ h0 hmono m x.1 (i, 0, a)) := fun a => by
    have e1 := congrArg Subtype.val hf'
    rw [s2Fib_coe_toBase, s2F_eq_ball J hu hA G δ h0 hmono hball, hx0, hv0,
      ← toBase_s2BlkL] at e1
    rw [← val_fibre_toBase (m + 1) f'.1 (i, 0, a), e1, val_fibre_toBase]
    rfl
  set y0 : Fin (Module.finrank ℝ E2) → H (2 + m + 1) (le_refl (0 : ℝ)) := fun a => inclH (le_refl 0)
    (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega) (Neck.δ_nonneg δ h0 hmono (m + 1))
      (f'.1.1 (i, 0, a)) with hy0
  set F0 := s2RegF J hu hA G δ h0 hmono m x.1 i y0 with hF0
  set W : Fin (Module.finrank ℝ E2) → Fin (Module.finrank ℝ E2) → H (2 + m + 1) (le_refl (0 : ℝ)) :=
    fun a b =>
    ncFR_mulL (by omega) (by omega) le_rfl (s2RegFJ J hu hA G δ h0 hmono m x.1 i a b) (F0 b)
    with hW
  refine ⟨fun a => F0 a + ∑ b, W a b, fun a => ?_⟩
  -- the coordinates are small on `KP`
  have hsmall : ∀ p ∈ KP,
      ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2RegEps J hu hA / 2 :=
    fun p hp => by
      have h1 := s2_sup_bound hu hA hc hr i hp
      have hK := s2SupK_nonneg hu A hA
      have hv' : ‖v0‖ < (s2RegEps J hu hA / 2) / (s2SupK hu A hA + 1) := by
        rw [← hx0]; exact hxU.trans_le (min_le_right _ _)
      have h2 := (lt_div_iff₀ (by linarith : (0 : ℝ) < s2SupK hu A hA + 1)).1 hv'
      nlinarith [norm_nonneg v0]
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
  -- the right side `F` is `∑ 2 Q_{b0d'l} ∂_{d'} w_l`, for every `b`
  have hFb : ∀ b, ∀ᵐ p ∂cyl, ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
      2 * s2gQ J u (A.center i) (A.ε i) (s2BlkEps J hu hA) b 0 t.1 t.2
          (s2yPt hu hA G δ h0 hmono m x.1 i p) *
        H.val (dH δ h0 hmono t.1 (v0.1 (i, t.2))) p = H.val (F0 b) p := by
    intro b
    filter_upwards [coeFn_s2RegF J hu hA G δ h0 hmono m x.1 i y0 b,
      coeFn_s2blk J hu hA G δ h0 hmono m x.1 (i, 0, b),
      ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
        coeFn_s2ruL_pt hu hA G δ h0 hmono m x.1 i t.1 t.2] with p hF hB hR
    rw [hF]
    change _ = 2 * A.ε i * H.val (f'.1.1 (i, 0, b)) p - _ + _
    rw [hblk, hB]
    simp only [hR, hDL]
    rw [mul_add, add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact s2Reg_alg1 _ _ _ _ hε
  filter_upwards [val_add_ae (F0 a) (∑ b, W a b), s2_coeFn_sumH fun b => W a b,
    ae_all_iff.2 fun b => ncFR_val_mulL (by omega : 3 ≤ 2 + m + 1) (by omega : 2 ≤ 2 + m + 1)
      le_rfl (s2RegFJ J hu hA G δ h0 hmono m x.1 i a b) (F0 b),
    ae_all_iff.2 fun b => coeFn_s2RegFJ J hu hA G δ h0 hmono m x.1 i a b,
    ae_all_iff.2 hFb,
    ae_all_iff.2 fun l => (Dl l).ae_gd 0, ae_all_iff.2 fun l => (Dl l).ae_gd 1,
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr i l,
    ae_all_iff.2 fun j => ae_all_iff.2 fun l => coeFn_s2RegGJ J hu hA G δ h0 hmono m x.1 i j l,
    ae_disc_or_ext] with p hA1 hA2 hA3 hA4 hA5 hg0 hg1 hrc hG hde
  set Y := s2yPt hu hA G δ h0 hmono m x.1 i p with hYdef
  -- the left side is `∑_b Ψ_{ab} ∑ 2 Q_{b0d'l} ∂_{d'} w_l`
  have hkey : ∑ l, ((if a = l then (1 : ℝ) else 0) +
        s2gG J u (A.center i) (A.ε i) (s2RegEps J hu hA) a l Y) *
        H.val (dH δ h0 hmono 0 (v0.1 (i, l))) p +
      ∑ l, (∑ j, s2ChSgn (A.center i) * Jc (s2Kc J u (A.center i) (A.ε i)) a j *
        ((if j = l then (1 : ℝ) else 0) +
          s2gG J u (A.center i) (A.ε i) (s2RegEps J hu hA) j l Y)) *
        H.val (dH δ h0 hmono 1 (v0.1 (i, l))) p =
      ∑ b, ((if a = b then (1 : ℝ) else 0) +
          s2gF J u (A.center i) (A.ε i) (s2RegEps J hu hA) a b Y) *
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          2 * s2gQ J u (A.center i) (A.ε i) (s2BlkEps J hu hA) b 0 t.1 t.2 Y *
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
      have hc1 : ‖s2cv Y‖ ≤ s2RegEps J hu hA / 2 := by
        rw [hYcv]; exact hsmall p (discD_sub_KP hxD)
      have hgood := s2BlkEps_spec J hu hA i (s2pt Y) (by rw [hYpt]; exact discD_sub_KP hxD)
        (s2cv Y) (hc1.trans (by linarith [s2RegEps_le J hu hA, s2RegEps_pos J hu hA]))
      exact s2Reg_pt J (A.center i) (A.ε i) (s2BlkEps J hu hA) (s2RegEps J hu hA)
        (s2RegEps_pos J hu hA)
        (s2RegEps_le J hu hA) (by rw [hYpt]; exact hpc) hc1 hgood
        (fun d l => H.val (dH δ h0 hmono d (v0.1 (i, l))) p) a
    · have hz : ∀ d l, H.val (dH δ h0 hmono d (v0.1 (i, l))) p = 0 := fun d l => by
        fin_cases d
        · exact (hg0 l).trans ((Dl l).gd_eq_zero sphere3_chartsOnto hxS hxE 0)
        · exact (hg1 l).trans ((Dl l).gd_eq_zero sphere3_chartsOnto hxS hxE 1)
      simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
  simp only [hDs, hDt, hG]
  rw [hkey, hA1, hA2]
  simp only [hA5]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hW]
  exact ((hA3 b).trans (by rw [hA4 b])).symm

end Eq

end S2J

end S2DegLin

end GWMemoir
