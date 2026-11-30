import GWMemoir.S2QRegFrame

/-!
# The frozen equation of `f_u` in a disc, for a general `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
on `sphere3`, for a finite-dimensional target `Q` with an almost complex structure `J` and a local
addition `L`, at a smooth centre `u`.  Let `x` be a section of class `(3+m, δ_m)` in the ball of
radius `qRegRad` with `f_u(x)` of class `(3+m, δ_{m+1})`.  In the disc `i`, the block `w = x_i`
satisfies `C̃ ∂_s w + b K C̃ ∂_t w = F` with `F` of class `H^{(2+m)+1,0}`, where
`K = J̃(U(place p))` varies with `p`.  Multiplying by the frame change `Ψ = ½ (1 − K_c K)` of
`GWMemoir.S2Q.qFm` gives

  `(1 + G) ∂_s w + (b K_c) (1 + G) ∂_t w = F'`,  `F' = (1 + (Ψ − 1)) F`,

(**`q_reg_blockEq`**), the shape of `GWMemoir.ncFR_core` with the constant complex matrix
`J₀ = b K_c`.  The invertibility of `1 + G` uses the condition `QFrameGood` on the atlas.

* `qRegRad`: the radius, below `qRad`;
* `q_reg_pt`: the pointwise identity in the open disc;
* `qRegP`, `qRegQ`, `qRegZ`, `qRegF`, `coeFn_qRegF`: the right side;
* `qRegGJ`, `qRegGJI`, `qRegFJ`: the entries of `G`, `(1 + G)⁻¹ − 1`, `Ψ − 1` in
  `H^{(2+m)+1,0}`, `qRegGJ_inv`, `qRegGJ_inv'`;
* **`q_reg_blockEq`**.

For `Q = S²` this is `GWMemoir.S2DegLin.S2J.S2JEq`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

open S2DegLin (s2ChSgn s2aT coeFn_s2aT s2_coeFn_sumH)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The radius -/

section Rad

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {u : sphere3.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {A : SectionAtlas (E := E) sphere3 u}
  (hA : DiscsInCharts A)

/-- **The radius of the ball on which Proposition 4.7 is proved.** -/
def qRegRad : ℝ := min (qRad hu hA J L) ((qRegEps J L hu hA / 2) / (qSupK hu A hA + 1))

lemma qRegRad_pos : 0 < qRegRad J L hu hA :=
  lt_min (qRad_pos hu hA J L)
    (div_pos (half_pos (qRegEps_pos J L hu hA)) (by linarith [qSupK_nonneg hu A hA]))

lemma qRegRad_le_rad : qRegRad J L hu hA ≤ qRad hu hA J L := min_le_left _ _

end Rad

/-! ## 2. The pointwise identity in the open disc -/

lemma q_reg_alg1 (ε q D c : ℝ) (hε : ε ≠ 0) :
    2 * q * D = 2 * ε * (q * (ε⁻¹ * (D - c))) + 2 * (q * c) := by
  field_simp
  ring

/-- **In the open disc the frame-changed frozen operator is `Ψ` times the first-order part of
`f_u`**: with `1 + G = Ψ C̃`, `1 + (Ψ − 1) = Ψ` and `2 Q_{b0d'l}` the entries of `C̃` and
`b K C̃`. -/
theorem q_reg_pt {u : sphere3.S → Q} (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)
    (z : S2) (ε ε₀ ε₁ : ℝ) (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₀)
    (hW : ∀ p ∈ KP, ∀ c : E, ‖c‖ ≤ ε₁ → (sphere3.place z ε p, c) ∈ qRegSet J L u z)
    {Y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ} (hp : qpt E Y ∈ closedDisc)
    (hc : ‖qcv Y‖ ≤ ε₁ / 2)
    (D : Fin 2 → Fin (Module.finrank ℝ E) → ℝ) (a : Fin (Module.finrank ℝ E)) :
    ∑ l, ((if a = l then (1 : ℝ) else 0) + qgG J L u z ε ε₁ a l Y) * D 0 l +
        ∑ l, (∑ j, s2ChSgn z * Jc (qKc J u z ε) a j *
            ((if j = l then (1 : ℝ) else 0) + qgG J L u z ε ε₁ j l Y)) * D 1 l =
      ∑ b, ((if a = b then (1 : ℝ) else 0) + qgF J u z ε ε₁ a b Y) *
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E), 2 * qgQ J L u z ε ε₀ b 0 t.1 t.2 Y * D t.1 t.2 := by
  have hε₀ : 0 < ε₀ := hε₁.trans_le hle
  have hc0 : ‖qcv Y‖ ≤ ε₀ / 2 := hc.trans (by linarith)
  have hpK : qpt E Y ∈ KP := closedDisc_sub_KP hp
  have hgood : (sphere3.place z ε (qpt E Y), qcv Y) ∈ qGoodU J L u z :=
    qRegSet_good (hW _ hpK _ (hc.trans (by linarith)))
  have hxc : qxc z ε Y = (sphere3.place z ε (qpt E Y), qcv Y) := rfl
  have hQ : ∀ (b : Fin (Module.finrank ℝ E)) (d' : Fin 2) (l : Fin (Module.finrank ℝ E)),
      2 * qgQ J L u z ε ε₀ b 0 d' l Y =
      if d' = 0 then Jc (qCt J L u z (qxc z ε Y)) b l
        else ∑ j, s2ChSgn z * Jc (qKf J u z ε Y) b j * Jc (qCt J L u z (qxc z ε Y)) j l :=
    fun b d' l => by
      rw [qgQ_eq hε₀ hp hc0, hxc]
      exact q_crd_Qm J L z hgood d' b l
  have hin : ∀ b : Fin (Module.finrank ℝ E),
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E), 2 * qgQ J L u z ε ε₀ b 0 t.1 t.2 Y * D t.1 t.2 =
      ∑ l, Jc (qCt J L u z (qxc z ε Y)) b l * D 0 l +
        ∑ l, (∑ j, s2ChSgn z * Jc (qKf J u z ε Y) b j * Jc (qCt J L u z (qxc z ε Y)) j l) *
          D 1 l := fun b => by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two (f := fun d' : Fin 2 =>
      ∑ l : Fin (Module.finrank ℝ E), 2 * qgQ J L u z ε ε₀ b 0 d' l Y * D d' l)]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [hQ]; simp
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [hQ]; simp
  simp only [qgG_core hε₁ hp hc, qgF_core hε₁ hp hc, hin]
  exact q_frame_alg _ _ _ _ (qFm_comm hε₁ hW hpK) _ D a

/-! ## 3. The right side -/

section F

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {u : sphere3.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  {A : SectionAtlas (E := E) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `β P_{a0}(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def qRegP (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  incT δ h0 hmono m (idCC.op (3 + m) (Neck.δ_nonneg δ h0 hmono m) contDiff_discCut
    tsupport_discCut_KP (Neck.δ_nonneg δ h0 hmono m) (qcP J L hu hA G δ h0 hmono m v i a 0))

/-- `Q_{a0d'l}(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def qRegQ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a : Fin (Module.finrank ℝ E)) (t : Fin 2 × Fin (Module.finrank ℝ E)) :
    H (2 + m + 1) (le_refl (0 : ℝ)) :=
  incT δ h0 hmono m (qcQ J L hu hA G δ h0 hmono m v i a 0 t.1 t.2)

/-- `∂_{d'} β · rec_{i,l} v` on level `m`, read in `H^{(2+m)+1,0}`. -/
def qRegZ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (t : Fin 2 × Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  incT δ h0 hmono m (idCC.op (3 + m) (Neck.δ_nonneg δ h0 hmono m) (contDiff_dCut t.1)
    (tsupport_dCut_KP t.1) (Neck.δ_nonneg δ h0 hmono m)
    ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, t.2)))

/-- The right side `2ε y_a − 2ε β P_{a0} + ∑ 2 Q_{a0d'l} ∂_{d'} β rec_l`. -/
def qRegF (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (y : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0 : ℝ)))
    (a : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  ((2 * A.ε i) • y a - (2 * A.ε i) • qRegP J L hu hA G δ h0 hmono m v i a) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E), (2 : ℝ) •
      ncFR_mulL (by omega) (by omega) le_rfl (qRegQ J L hu hA G δ h0 hmono m v i a t)
        (qRegZ hu hA G δ h0 hmono m v i t)

lemma coeFn_qRegP (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a : Fin (Module.finrank ℝ E)) :
    (H.val (qRegP J L hu hA G δ h0 hmono m v i a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p *
      qgP J L u (A.center i) (A.ε i) (qBlkEps J L hu hA) a 0
        (qyPt hu hA G δ h0 hmono m v i p) := by
  filter_upwards [ChartChange.coeFn_op (D := idCC) contDiff_discCut tsupport_discCut_KP
      (Neck.δ_nonneg δ h0 hmono m) (qcP J L hu hA G δ h0 hmono m v i a 0),
    coeFn_qcP J L hu hA G δ h0 hmono m v i a 0] with p h1 h2
  exact h1.trans (congrArg (discCut p * ·) h2)

lemma coeFn_qRegZ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (t : Fin 2 × Fin (Module.finrank ℝ E)) :
    (H.val (qRegZ hu hA G δ h0 hmono m v i t) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => dCut t.1 p *
      H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, t.2)) p :=
  ChartChange.coeFn_op (D := idCC) (contDiff_dCut t.1) (tsupport_dCut_KP t.1)
    (Neck.δ_nonneg δ h0 hmono m)
    ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, t.2))

lemma coeFn_qRegF (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (y : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0 : ℝ)))
    (a : Fin (Module.finrank ℝ E)) :
    (H.val (qRegF J L hu hA G δ h0 hmono m v i y a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      2 * A.ε i * H.val (y a) p - 2 * A.ε i * (discCut p *
        qgP J L u (A.center i) (A.ε i) (qBlkEps J L hu hA) a 0
          (qyPt hu hA G δ h0 hmono m v i p)) +
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E), 2 *
        (qgQ J L u (A.center i) (A.ε i) (qBlkEps J L hu hA) a 0 t.1 t.2
            (qyPt hu hA G δ h0 hmono m v i p) *
          (dCut t.1 p *
            H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, t.2))
              p)) := by
  set P := qRegP J L hu hA G δ h0 hmono m v i a
  set W : Fin 2 × Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0 : ℝ)) := fun t =>
    ncFR_mulL (by omega) (by omega) le_rfl (qRegQ J L hu hA G δ h0 hmono m v i a t)
      (qRegZ hu hA G δ h0 hmono m v i t) with hW
  have e : qRegF J L hu hA G δ h0 hmono m v i y a =
      ((2 * A.ε i) • y a - (2 * A.ε i) • P) + ∑ t, (2 : ℝ) • W t := rfl
  rw [e]
  filter_upwards [val_add_ae ((2 * A.ε i) • y a - (2 * A.ε i) • P) (∑ t, (2 : ℝ) • W t),
    val_sub_ae ((2 * A.ε i) • y a) ((2 * A.ε i) • P), val_smul_ae (2 * A.ε i) (y a),
    val_smul_ae (2 * A.ε i) P, coeFn_qRegP J L hu hA G δ h0 hmono m v i a,
    s2_coeFn_sumH fun t => (2 : ℝ) • W t,
    ae_all_iff.2 fun t => val_smul_ae (2 : ℝ) (W t),
    ae_all_iff.2 fun t => ncFR_val_mulL (by omega : 3 ≤ 2 + m + 1) (by omega : 2 ≤ 2 + m + 1)
      le_rfl (qRegQ J L hu hA G δ h0 hmono m v i a t) (qRegZ hu hA G δ h0 hmono m v i t),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E) =>
      coeFn_qcQ J L hu hA G δ h0 hmono m v i a 0 t.1 t.2,
    ae_all_iff.2 fun t => coeFn_qRegZ hu hA G δ h0 hmono m v i t]
    with p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [h1, h2, h3, h4, h5, h6, smul_eq_mul, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h7 t, smul_eq_mul]
  congr 1
  rw [hW]
  dsimp only
  rw [h8 t]
  change H.val (qcQ J L hu hA G δ h0 hmono m v i a 0 t.1 t.2) p *
    H.val (qRegZ hu hA G δ h0 hmono m v i t) p = _
  rw [h9 t, h10 t]

/-- `qruL` pointwise on level `m`. -/
lemma coeFn_qruL_pt (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd) (d : Fin 2)
    (l : Fin (Module.finrank ℝ E)) :
    (H.val (qruL hu hA G δ h0 hmono m (i, d, l) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      (A.ε i)⁻¹ * (H.val (dHL δ h0 hmono m d (v.1 (i, l))) p - dCut d p *
        H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono m v).1 (i, l)) p) := by
  rw [val_qruL]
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

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {u : sphere3.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  {A : SectionAtlas (E := E) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hF : QFrameGood J u A)

/-- The entry `G_{al}``(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def qRegGJ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (NcAny.compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
      (contDiff_qgG hu (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) a l)
      (qgG_zero (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) a l)
      (s2aT δ h0 hmono m) (qrecT hu hA G δ h0 hmono m v i))

lemma coeFn_qRegGJ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) :
    (H.val (qRegGJ J L hu hA G δ h0 hmono m v i a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      qgG J L u (A.center i) (A.ε i) (qRegEps J L hu hA) a l
        (qyPt hu hA G δ h0 hmono m v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_qgG hu (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) a l)
    (qgG_zero (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) a l)
    (s2aT δ h0 hmono m) (qrecT hu hA G δ h0 hmono m v i), coeFn_s2aT δ h0 hmono m]
    with x h1 h2
  refine Eq.trans h1 ?_
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

/-- The entry `((1 + G)⁻¹ − 1)_{al}``(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def qRegGJI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (NcAny.compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
      (contDiff_qgGI hu (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) (hF i) a l)
      (qgGI_zero (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) a l)
      (s2aT δ h0 hmono m) (qrecT hu hA G δ h0 hmono m v i))

lemma coeFn_qRegGJI (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) :
    (H.val (qRegGJI J L hu hA G δ h0 hmono hF m v i a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      qgGI J L u (A.center i) (A.ε i) (qRegEps J L hu hA) a l
        (qyPt hu hA G δ h0 hmono m v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_qgGI hu (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) (hF i) a l)
    (qgGI_zero (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) a l)
    (s2aT δ h0 hmono m) (qrecT hu hA G δ h0 hmono m v i), coeFn_s2aT δ h0 hmono m]
    with x h1 h2
  refine Eq.trans h1 ?_
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

/-- The entry `(Ψ − 1)_{al}``(χ p, rec_i v)` on level `m`, read in `H^{(2+m)+1,0}`. -/
def qRegFJ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) : H (2 + m + 1) (le_refl (0 : ℝ)) :=
  inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono m) (by omega) (Neck.δ_nonneg δ h0 hmono m)
    (NcAny.compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
      (contDiff_qgF hu (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) a l)
      (qgF_zero (L := L) (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) a l)
      (s2aT δ h0 hmono m) (qrecT hu hA G δ h0 hmono m v i))

lemma coeFn_qRegFJ (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a l : Fin (Module.finrank ℝ E)) :
    (H.val (qRegFJ J L hu hA G δ h0 hmono m v i a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      qgF J u (A.center i) (A.ε i) (qRegEps J L hu hA) a l
        (qyPt hu hA G δ h0 hmono m v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
    (contDiff_qgF hu (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) a l)
    (qgF_zero (L := L) (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) a l)
    (s2aT δ h0 hmono m) (qrecT hu hA G δ h0 hmono m v i), coeFn_s2aT δ h0 hmono m]
    with x h1 h2
  refine Eq.trans h1 ?_
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

theorem qRegGJ_inv (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (qRegGJ J L hu hA G δ h0 hmono m v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) +
        H.val (qRegGJI J L hu hA G δ h0 hmono hF m v i l c) x) = if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => coeFn_qRegGJ J L hu hA G δ h0 hmono m v i a l,
    ae_all_iff.2 fun l => coeFn_qRegGJI J L hu hA G δ h0 hmono hF m v i l c] with x h1 h2
  simp only [h1, h2]
  exact qgG_inv (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) (hF i) _ a c

theorem qRegGJ_inv' (m : ℕ) (v : (blocks A δ h0 hmono) m) (i : Fin A.nd)
    (a c : Fin (Module.finrank ℝ E)) : ∀ᵐ x ∂cyl,
    ∑ l, ((if a = l then (1 : ℝ) else 0) +
        H.val (qRegGJI J L hu hA G δ h0 hmono hF m v i a l) x) *
      ((if l = c then (1 : ℝ) else 0) + H.val (qRegGJ J L hu hA G δ h0 hmono m v i l c) x) =
        if a = c then 1 else 0 := by
  filter_upwards [ae_all_iff.2 fun l => coeFn_qRegGJI J L hu hA G δ h0 hmono hF m v i a l,
    ae_all_iff.2 fun l => coeFn_qRegGJ J L hu hA G δ h0 hmono m v i l c] with x h1 h2
  simp only [h1, h2]
  exact qgG_inv' (qRegEps_pos J L hu hA) (qRegEps_spec J L hu hA i) (hF i) _ a c

end H

/-! ## 5. The equation in a disc -/

section Eq

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {u : sphere3.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  {A : SectionAtlas (E := E) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The frozen equation in the disc `i`**: for `x` of class `(3+m, δ_m)` in the ball of radius
`qRegRad` with `f_u(x)` of class `(3+m, δ_{m+1})`, the block `w = x_i` solves
`(1 + G) ∂_s w + (b K_c) (1 + G) ∂_t w = F'` with `F'` of class `H^{(2+m)+1,0}`. -/
theorem q_reg_blockEq (m : ℕ) (x : (qSecSc hu hA δ h0 hmono) m)
    (hxU : ‖(qSecSc hu hA δ h0 hmono).toBase m x‖ < qRegRad J L hu hA)
    (hfx : qF J L hu hA G δ h0 hmono ((qSecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((qFibSc J hu hA δ h0 hmono).toBase (m + 1)))
    (i : Fin A.nd) :
    ∃ F : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0 : ℝ)), ∀ a, ∀ᵐ p ∂cyl,
      ∑ l, ((if a = l then (1 : ℝ) else 0) +
            H.val (qRegGJ J L hu hA G δ h0 hmono m x.1 i a l) p) *
          H.val (dsH (2 + m) (le_refl 0) (incT δ h0 hmono m (x.1.1 (i, l)))) p +
        ∑ l, (∑ j, s2ChSgn (A.center i) * Jc (qKc J u (A.center i) (A.ε i)) a j *
            ((if j = l then (1 : ℝ) else 0) +
              H.val (qRegGJ J L hu hA G δ h0 hmono m x.1 i j l) p)) *
          H.val (dtH (2 + m) (le_refl 0) (incT δ h0 hmono m (x.1.1 (i, l)))) p =
        H.val (F a) p := by
  obtain ⟨f', hf'⟩ := hfx
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 = (blocks A δ h0 hmono).toBase m x.1 := ⟨_, rfl⟩
  have hx0 : ((qSecSc hu hA δ h0 hmono).toBase m x).1 = v0 :=
    (qSec_coe_toBase hu hA δ h0 hmono m x).trans hv0.symm
  obtain ⟨η, hc, hr⟩ := q_exists_rep hu hA δ h0 hmono ((qSecSc hu hA δ h0 hmono).toBase m x)
  rw [hx0] at hr
  have hball : (qSecSc hu hA δ h0 hmono).toBase m x ∈ ball 0 (qRad hu hA J L) := by
    rw [mem_ball, dist_zero_right]; exact hxU.trans_le (qRegRad_le_rad J L hu hA)
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  -- the block of `f_u(x)` on level `m + 1`
  have hblk : ∀ a, H.val (f'.1.1 (i, 0, a)) =
      H.val (qblk J L hu hA G δ h0 hmono m x.1 (i, 0, a)) := fun a => by
    have e1 := congrArg Subtype.val hf'
    rw [qFib_coe_toBase, qF_eq_ball J L hu hA G δ h0 hmono hball, hx0, hv0,
      ← toBase_qBlkL] at e1
    rw [← val_fibre_toBase (m + 1) f'.1 (i, 0, a), e1, val_fibre_toBase]
    rfl
  set y0 : Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0 : ℝ)) := fun a => inclH (le_refl 0)
    (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega) (Neck.δ_nonneg δ h0 hmono (m + 1))
      (f'.1.1 (i, 0, a)) with hy0
  set F0 := qRegF J L hu hA G δ h0 hmono m x.1 i y0 with hF0
  set W : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → H (2 + m + 1) (le_refl (0 : ℝ)) :=
    fun a b =>
    ncFR_mulL (by omega) (by omega) le_rfl (qRegFJ J L hu hA G δ h0 hmono m x.1 i a b) (F0 b)
    with hW
  refine ⟨fun a => F0 a + ∑ b, W a b, fun a => ?_⟩
  -- the coordinates are small on `KP`
  have hsmall : ∀ p ∈ KP,
      ‖qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ qRegEps J L hu hA / 2 :=
    fun p hp => by
      have h1 := q_sup_bound hu hA hc hr i hp
      have hK := qSupK_nonneg hu A hA
      have hv' : ‖v0‖ < (qRegEps J L hu hA / 2) / (qSupK hu A hA + 1) := by
        rw [← hx0]; exact hxU.trans_le (min_le_right _ _)
      have h2 := (lt_div_iff₀ (by linarith : (0 : ℝ) < qSupK hu A hA + 1)).1 hv'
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
  have hFb : ∀ b, ∀ᵐ p ∂cyl, ∑ t : Fin 2 × Fin (Module.finrank ℝ E),
      2 * qgQ J L u (A.center i) (A.ε i) (qBlkEps J L hu hA) b 0 t.1 t.2
          (qyPt hu hA G δ h0 hmono m x.1 i p) *
        H.val (dH δ h0 hmono t.1 (v0.1 (i, t.2))) p = H.val (F0 b) p := by
    intro b
    filter_upwards [coeFn_qRegF J L hu hA G δ h0 hmono m x.1 i y0 b,
      coeFn_qblk J L hu hA G δ h0 hmono m x.1 (i, 0, b),
      ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E) =>
        coeFn_qruL_pt hu hA G δ h0 hmono m x.1 i t.1 t.2] with p hF hB hR
    rw [hF]
    change _ = 2 * A.ε i * H.val (f'.1.1 (i, 0, b)) p - _ + _
    rw [hblk, hB]
    simp only [hR, hDL]
    rw [mul_add, add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact q_reg_alg1 _ _ _ _ hε
  filter_upwards [val_add_ae (F0 a) (∑ b, W a b), s2_coeFn_sumH fun b => W a b,
    ae_all_iff.2 fun b => ncFR_val_mulL (by omega : 3 ≤ 2 + m + 1) (by omega : 2 ≤ 2 + m + 1)
      le_rfl (qRegFJ J L hu hA G δ h0 hmono m x.1 i a b) (F0 b),
    ae_all_iff.2 fun b => coeFn_qRegFJ J L hu hA G δ h0 hmono m x.1 i a b,
    ae_all_iff.2 hFb,
    ae_all_iff.2 fun l => (Dl l).ae_gd 0, ae_all_iff.2 fun l => (Dl l).ae_gd 1,
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr i l,
    ae_all_iff.2 fun j => ae_all_iff.2 fun l => coeFn_qRegGJ J L hu hA G δ h0 hmono m x.1 i j l,
    ae_disc_or_ext] with p hA1 hA2 hA3 hA4 hA5 hg0 hg1 hrc hG hde
  set Y := qyPt hu hA G δ h0 hmono m x.1 i p with hYdef
  -- the left side is `∑_b Ψ_{ab} ∑ 2 Q_{b0d'l} ∂_{d'} w_l`
  have hkey : ∑ l, ((if a = l then (1 : ℝ) else 0) +
        qgG J L u (A.center i) (A.ε i) (qRegEps J L hu hA) a l Y) *
        H.val (dH δ h0 hmono 0 (v0.1 (i, l))) p +
      ∑ l, (∑ j, s2ChSgn (A.center i) * Jc (qKc J u (A.center i) (A.ε i)) a j *
        ((if j = l then (1 : ℝ) else 0) +
          qgG J L u (A.center i) (A.ε i) (qRegEps J L hu hA) j l Y)) *
        H.val (dH δ h0 hmono 1 (v0.1 (i, l))) p =
      ∑ b, ((if a = b then (1 : ℝ) else 0) +
          qgF J u (A.center i) (A.ε i) (qRegEps J L hu hA) a b Y) *
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E),
          2 * qgQ J L u (A.center i) (A.ε i) (qBlkEps J L hu hA) b 0 t.1 t.2 Y *
            H.val (dH δ h0 hmono t.1 (v0.1 (i, t.2))) p := by
    rcases hde with ⟨hxS, hxD | hxE⟩
    · have hpc : p ∈ closedDisc := discD_sub_closedDisc hxD
      have hY : Y = Sum.elim (fun m => s2aPt m p) fun l =>
          crd l (qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) := by
        rw [hYdef]
        simp only [qyPt, hrec, hrc, chiP_eq_one hpc, one_mul]
        rfl
      have hYpt : qpt E Y = p := by rw [hY]; exact qpt_aPt hpc _
      have hYcv : qcv Y = qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p) := by
        rw [hY, qcv_elim]; exact ncAny_vec_crd _
      have hc1 : ‖qcv Y‖ ≤ qRegEps J L hu hA / 2 := by
        rw [hYcv]; exact hsmall p (discD_sub_KP hxD)
      exact q_reg_pt J L (A.center i) (A.ε i) (qBlkEps J L hu hA) (qRegEps J L hu hA)
        (qRegEps_pos J L hu hA) (qRegEps_le J L hu hA) (qRegEps_spec J L hu hA i)
        (by rw [hYpt]; exact hpc) hc1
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

end S2Q

end GWMemoir
