import GWMemoir.S2QForm
import GWMemoir.S2DegLinBlk

/-!
# The block map of the section at a smooth centre `u : S² → Q`, on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), §4.3:
on `sphere3`, a finite-dimensional target `Q` with a local addition `L` and an almost complex
structure `J`, at a smooth centre `u`, for a section atlas `A` of `u` with discs in the charts
of `Q` (`DiscsInCharts`) and gluing data `G`.  By `GWMemoir.S2Q.q_formDiscRep_eq` and
`GWMemoir.S2Q.q_form_decomp`, the disc block `(i, d, k)` of `f_u(η)` is

  `β · P_{kd}(p, c) + ∑_{d', l} Q_{kdd'l}(p, c) · (β ε_i⁻¹ ∂_{d'} c_l)`,

with `c` the coordinates of `η` in the chart of `Q` at `u(z_i)`, `l` running over a basis of `E`.
On the blocks `v` of level `n`, `c` is rebuilt by `recOp n` and `β ε⁻¹ ∂_{d'} c_l` is `qruL n`.

* `qBlkEps`: one size `ε₀ > 0` for all discs (`GWMemoir.S2Q.exists_q_eps`);
* **`qBlkL n`**: the block map on level `n`; **`contDiff_qBlkL`**: it is `C^∞`;
* `coeFn_qblk`: the blocks pointwise; **`toBase_qBlkL`**: the levels agree along the
  inclusions; `val_qruL_zero`: on level `0`, `qruL` is `ruBlock`;
* **`isFormRep_qBlkL`**: for a continuous section `η` with `‖c̃_i(place p)‖ ≤ ε₀/2` on the closed
  discs, `qBlkL 0 v` represents `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`;
* **`qBlkL_mem_formsSub`**: for `‖c̃_i‖ ≤ ε₀/2` on `KP` it lies in the fibre over `u`.

For `Q = S²` with the radial local addition this is `GWMemoir.S2DegLinBlk`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

open S2DegLin (s2aT s2cutL coeFn_s2cutL coeFn_s2aT s2_coeFn_sumH s2_val_smul_sub)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. One size for all discs -/

section Eps

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {u : sphere3.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  {A : SectionAtlas (E := E) sphere3 u} (hA : DiscsInCharts A)

/-- The size `ε₀` of `exists_q_eps`. -/
def qBlkEps : ℝ := (exists_q_eps J L hu hA).choose

lemma qBlkEps_pos : 0 < qBlkEps J L hu hA := (exists_q_eps J L hu hA).choose_spec.1

lemma qBlkEps_spec (i : Fin A.nd) : ∀ p ∈ KP, ∀ c : E, ‖c‖ ≤ qBlkEps J L hu hA →
    (sphere3.place (A.center i) (A.ε i) p, c) ∈ qGoodU J L u (A.center i) := fun p hp c hc =>
  (exists_q_eps J L hu hA).choose_spec.2 i p hp c hc

end Eps

/-! ## 2. The pieces on level `n` -/

section Pieces

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {u : sphere3.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  {A : SectionAtlas (E := E) sphere3 u}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The coordinates rebuilt in the disc `i`, on level `n`. -/
def qrecT (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) :
    Fin (Module.finrank ℝ E) → H (3 + n) (Neck.δ_nonneg δ h0 hmono n) := fun l =>
  secProjL δ h0 hmono n (i, l) (recOp sphere3_chartsOnto hu hA G δ h0 hmono n v)

/-- The coefficient `P_{kd}(p, rec_i v)` on level `n`. -/
def qcP (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E))
    (d : Fin 2) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_qgP J L u (A.center i) (A.ε i) _ hu (qBlkEps_pos J L hu hA)
      (qBlkEps_spec J L hu hA i) k d)
    (qgP_zero J L u (A.center i) (A.ε i) _ k d) (s2aT δ h0 hmono n) (qrecT hu hA G δ h0 hmono n v i)

/-- The coefficient `Q_{kdd'l}(p, rec_i v)` on level `n`. -/
def qcQ (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E))
    (d d' : Fin 2) (l : Fin (Module.finrank ℝ E)) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_qgQ J L u (A.center i) (A.ε i) _ hu (qBlkEps_pos J L hu hA)
      (qBlkEps_spec J L hu hA i) k d d' l)
    (qgQ_zero J L u (A.center i) (A.ε i) _ k d d' l) (s2aT δ h0 hmono n)
    (qrecT hu hA G δ h0 hmono n v i)

/-- **`ruBlock` on level `n`**: `ε_i⁻¹ (∂_d v_{i,k} - ∂_d β · rec_{i,k} v)`. -/
def qruL (n : ℕ) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (A.ε o.1)⁻¹ • ((dHL δ h0 hmono n o.2.1).comp (secProjL δ h0 hmono n (o.1, o.2.2)) -
    (idCC.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_dCut o.2.1) (tsupport_dCut_KP o.2.1)
      (Neck.δ_nonneg δ h0 hmono n)).comp ((inclH _ _ (by omega : 2 + n ≤ 3 + n) le_rfl).comp
        ((secProjL δ h0 hmono n (o.1, o.2.2)).comp
          (recOp sphere3_chartsOnto hu hA G δ h0 hmono n))))

/-- **The disc block `o = (i, d, k)` of the section on level `n`.** -/
def qblk (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  s2cutL δ h0 hmono n (qcP J L hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E), ncBlock_mulL δ h0 hmono n
      (qcQ J L hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
      (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v)

/-- **The section at `u` on the blocks of level `n`** (`0` on the neck blocks, of which there
are none on `sphere3`). -/
def qBlkL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  ((fun o : Ix A => qblk J L hu hA G δ h0 hmono n v o),
    (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
      Neck.scCylOff 2 δ h0 hmono) n))

/-! ## 3. Smoothness -/

lemma contDiff_qrecT (n : ℕ) (i : Fin A.nd) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => qrecT hu hA G δ h0 hmono n v i :=
  contDiff_pi.2 fun l => ((secProjL δ h0 hmono n (i, l)).comp
    (recOp sphere3_chartsOnto hu hA G δ h0 hmono n)).contDiff

lemma contDiff_qcP (n : ℕ) (i k d) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => qcP J L hu hA G δ h0 hmono n v i k d :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_qrecT hu hA G δ h0 hmono n i)

lemma contDiff_qcQ (n : ℕ) (i k d d' l) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => qcQ J L hu hA G δ h0 hmono n v i k d d' l :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_qrecT hu hA G δ h0 hmono n i)

lemma contDiff_qblk (n : ℕ) (o : Ix A) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => qblk J L hu hA G δ h0 hmono n v o := by
  refine ((s2cutL δ h0 hmono n).contDiff.comp (contDiff_qcP J L hu hA G δ h0 hmono n _ _ _)).add
    (ContDiff.sum fun t _ => ?_)
  exact ((ncBlock_mulL δ h0 hmono n).contDiff.comp
    (contDiff_qcQ J L hu hA G δ h0 hmono n _ _ _ _ _)).clm_apply
    (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2)).contDiff

/-- **Every level of the block map is `C^∞`.** -/
theorem contDiff_qBlkL (n : ℕ) : ContDiff ℝ ∞ (qBlkL J L hu hA G δ h0 hmono n) :=
  (contDiff_pi.2 fun o => contDiff_qblk J L hu hA G δ h0 hmono n o).prodMk contDiff_const

/-! ## 4. The blocks pointwise -/

/-- The point `(a(x), rec(x))` at which the coefficients are evaluated. -/
def qyPt (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) (x : ℝ × ℝ) :
    Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ :=
  Sum.elim (fun m => s2aPt m x) fun l =>
    H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono n v).1 (i, l)) x

lemma coeFn_qcP (n : ℕ) (v : (blocks A δ h0 hmono) n) (i k d) :
    (H.val (qcP J L hu hA G δ h0 hmono n v i k d) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      qgP J L u (A.center i) (A.ε i) (qBlkEps J L hu hA) k d (qyPt hu hA G δ h0 hmono n v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_qgP J L u (A.center i) (A.ε i) _ hu (qBlkEps_pos J L hu hA)
      (qBlkEps_spec J L hu hA i) k d)
    (qgP_zero J L u (A.center i) (A.ε i) _ k d) (s2aT δ h0 hmono n)
    (qrecT hu hA G δ h0 hmono n v i), coeFn_s2aT δ h0 hmono n] with x h1 h2
  rw [qcP, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

lemma coeFn_qcQ (n : ℕ) (v : (blocks A δ h0 hmono) n) (i k d d' l) :
    (H.val (qcQ J L hu hA G δ h0 hmono n v i k d d' l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      qgQ J L u (A.center i) (A.ε i) (qBlkEps J L hu hA) k d d' l
        (qyPt hu hA G δ h0 hmono n v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_qgQ J L u (A.center i) (A.ε i) _ hu (qBlkEps_pos J L hu hA)
      (qBlkEps_spec J L hu hA i) k d d' l)
    (qgQ_zero J L u (A.center i) (A.ε i) _ k d d' l) (s2aT δ h0 hmono n)
    (qrecT hu hA G δ h0 hmono n v i), coeFn_s2aT δ h0 hmono n] with x h1 h2
  rw [qcQ, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

/-- **The disc block `(i, d, k)` pointwise.** -/
lemma coeFn_qblk (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    (H.val (qblk J L hu hA G δ h0 hmono n v o) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * qgP J L u (A.center o.1) (A.ε o.1) (qBlkEps J L hu hA) o.2.2 o.2.1
          (qyPt hu hA G δ h0 hmono n v o.1 x) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E),
          qgQ J L u (A.center o.1) (A.ε o.1) (qBlkEps J L hu hA) o.2.2 o.2.1 t.1 t.2
            (qyPt hu hA G δ h0 hmono n v o.1 x) *
          H.val (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v) x := by
  filter_upwards [val_add_ae (s2cutL δ h0 hmono n (qcP J L hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1))
      (∑ t : Fin 2 × Fin (Module.finrank ℝ E), ncBlock_mulL δ h0 hmono n
        (qcQ J L hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
        (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v)),
    coeFn_s2cutL δ h0 hmono n (qcP J L hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1),
    coeFn_qcP J L hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1,
    s2_coeFn_sumH fun t : Fin 2 × Fin (Module.finrank ℝ E) => ncBlock_mulL δ h0 hmono n
      (qcQ J L hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
      (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E) => ncBlock_val_mulL δ h0 hmono n
      (qcQ J L hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
      (qruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E) =>
      coeFn_qcQ J L hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2] with x h1 h2 h3 h4 h5 h6
  rw [qblk, h1, h2, h3, h4]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h5 t, h6 t]

/-! ## 5. The levels -/

variable {hu hA G δ h0 hmono} in
lemma val_recOp_toBase (n : ℕ) (v : (blocks A δ h0 hmono) n) (il) :
    H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono n v).1 il) =
      H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono 0
        ((blocks A δ h0 hmono).toBase n v)).1 il) := by
  rw [← toBase_recOp sphere3_chartsOnto hu hA G δ h0 hmono
    (isEmpty_neck_of_nodes_empty rfl A), val_blocks_toBase]

/-- `qruL` on the underlying `L²` classes. -/
lemma val_qruL (n : ℕ) (o : Ix A) (v : (blocks A δ h0 hmono) n) :
    H.val (qruL hu hA G δ h0 hmono n o v) = (A.ε o.1)⁻¹ •
      (H.val (dHL δ h0 hmono n o.2.1 (v.1 (o.1, o.2.2))) - idCC.compMul (dCut o.2.1)
        (H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono n v).1
          (o.1, o.2.2)))) := by
  have e : qruL hu hA G δ h0 hmono n o v = (A.ε o.1)⁻¹ •
      (dHL δ h0 hmono n o.2.1 (v.1 (o.1, o.2.2)) -
        idCC.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_dCut o.2.1)
          (tsupport_dCut_KP o.2.1) (Neck.δ_nonneg δ h0 hmono n)
          (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
            (by omega : 2 + n ≤ 3 + n) le_rfl
            ((recOp sphere3_chartsOnto hu hA G δ h0 hmono n v).1 (o.1, o.2.2)))) :=
    rfl
  rw [e, s2_val_smul_sub, ChartChange.val_op]
  rfl

lemma val_qruL_toBase (n : ℕ) (o : Ix A) (v : (blocks A δ h0 hmono) n) :
    H.val (qruL hu hA G δ h0 hmono n o v) =
      H.val (qruL hu hA G δ h0 hmono 0 o ((blocks A δ h0 hmono).toBase n v)) := by
  rw [val_qruL, val_qruL, val_recOp_toBase n v (o.1, o.2.2)]
  congr 2
  exact (val_dHL δ h0 hmono n _ _ (((blocks A δ h0 hmono).toBase n v).1 (o.1, o.2.2))
    (val_blocks_toBase n v (o.1, o.2.2)).symm).trans (val_dHL δ h0 hmono 0 _ _ _ rfl).symm

/-- **The block map on level `n` agrees with level `0` along the inclusions.** -/
theorem toBase_qBlkL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (qBlkL J L hu hA G δ h0 hmono n v) =
      qBlkL J L hu hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_fibre_toBase n _ o).trans (Lp.ext ?_)
  filter_upwards [coeFn_qblk J L hu hA G δ h0 hmono n v o,
    coeFn_qblk J L hu hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) o] with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  have e : qyPt hu hA G δ h0 hmono n v o.1 x =
      qyPt hu hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) o.1 x := by
    simp only [qyPt, val_recOp_toBase n v]
  simp only [e, val_qruL_toBase hu hA G δ h0 hmono n _ v]

/-- On level `0`, `qruL` is `ruBlock` of `GWMemoir.S2SecDeriv`. -/
lemma val_qruL_zero (o : Ix A) (v : (blocks A δ h0 hmono) 0) :
    H.val (qruL hu hA G δ h0 hmono 0 o v) =
      H.val (ruBlock sphere3_chartsOnto hu hA G δ h0 hmono o v) := by
  have e : ruBlock sphere3_chartsOnto hu hA G δ h0 hmono o v = (A.ε o.1)⁻¹ •
      (dH δ h0 hmono o.2.1 (v.1 (o.1, o.2.2)) -
        idCC.op 2 (Neck.δ_nonneg δ h0 hmono 0) (contDiff_dCut o.2.1) (tsupport_dCut_KP o.2.1)
          (Neck.δ_nonneg δ h0 hmono 0) (incl32 δ h0 hmono
            ((recOp sphere3_chartsOnto hu hA G δ h0 hmono 0 v).1 (o.1, o.2.2)))) :=
    rfl
  rw [val_qruL, e, s2_val_smul_sub, ChartChange.val_op]
  congr 2

end Pieces


/-! ## 6. The block map represents the section for small sections -/

section Rep

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {u : sphere3.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  {A : SectionAtlas (E := E) sphere3 u}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The pointwise identity behind `isFormRep_qBlkL`, at a point `x` of the open disc. -/
lemma q_block_pt (η : Section E sphere3) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) {x : ℝ × ℝ} (hx : x ∈ discD)
    (hsm : ‖qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) x)‖ ≤ qBlkEps J L hu hA / 2)
    (hd : ∀ l, DifferentiableAt ℝ (cU A i l η) x) :
    let y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ :=
      Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x
    discCut x * qgP J L u (A.center i) (A.ε i) (qBlkEps J L hu hA) k d y +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E),
          qgQ J L u (A.center i) (A.ε i) (qBlkEps J L hu hA) k d t.1 t.2 y *
            (discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1))) =
      formDiscRep A i d k (qFu J L u η) x := by
  intro y
  have hε₀ := qBlkEps_pos J L hu hA
  have hxc : x ∈ closedDisc := discD_sub_closedDisc hx
  have hpt : qpt E y = x := qpt_aPt hxc _
  have hcv : qcv y = qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) x) := by
    rw [qcv_elim]
    simp only [cU_eq_qC]
    exact ncAny_vec_crd _
  have hxy : qxc (A.center i) (A.ε i) y = (sphere3.place (A.center i) (A.ε i) x,
      qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) x)) := by
    change (sphere3.place (A.center i) (A.ε i) (qpt E y), qcv y) = _
    rw [hpt, hcv]
  have hsm' : ‖qcv y‖ ≤ qBlkEps J L hu hA / 2 := by rw [hcv]; exact hsm
  have hpy : qpt E y ∈ closedDisc := by rw [hpt]; exact hxc
  have hg := qBlkEps_spec J L hu hA i x (discD_sub_KP hx) _ (hsm.trans (by linarith))
  have hU := qGoodU_fst hg
  have hdom := (qGoodU_Y hg).1
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  obtain ⟨hdiff, hder⟩ := qC_hasFDerivAt A i η hε hd
  obtain ⟨-, hW⟩ := fderiv_qW L η hdom (differentiableAt_qU hu hU) hdiff
  -- the derivative of `c̃` in the elementary matrices
  have hL : fderiv ℝ (qC u (A.center i) η) (sphere3.place (A.center i) (A.ε i) x) =
      ∑ t : Fin 2 × Fin (Module.finrank ℝ E),
        ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) • qBm t.1 t.2 := by
    refine q_fderiv_decomp _ (fun d' l => (A.ε i)⁻¹ * fderiv ℝ (cU A i l η) x (dir2 d'))
      fun d' => ?_
    rw [hder d', Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]
  -- the representative
  rw [q_formDiscRep_eq J L A hu i d k η hε hU hdom hd]
  have hWx : qW L u (A.center i) η (sphere3.place (A.center i) (A.ε i) x) =
      qE L (u (A.center i)) (qU u (A.center i) (sphere3.place (A.center i) (A.ε i) x),
        qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) x)) := rfl
  rw [hWx, hW]
  erw [q_form_decomp]
  erw [hL, qQm_sum]
  erw [qgP_eq hε₀ hpy hsm', hxy]
  have hQ : ∀ t : Fin 2 × Fin (Module.finrank ℝ E),
      qgQ J L u (A.center i) (A.ε i) (qBlkEps J L hu hA) k d t.1 t.2 y =
        crd k (qQm J L u (A.center i) (sphere3.place (A.center i) (A.ε i) x,
          qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) x)) (qBm t.1 t.2)
          (EuclideanSpace.single d 1)) := fun t => by
    erw [qgQ_eq hε₀ hpy hsm', hxy]
  simp only [hQ]
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, map_add, map_sum, map_smul,
    smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

variable {J L hu hA G δ h0 hmono}

/-- **The block map represents `f_u(η)` for small `η`**: if `v` represents a continuous section
`η` with `‖c̃_i(place p)‖ ≤ ε₀/2` on the closed discs, then `qBlkL 0 v` is the tuple of local
representatives of `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`. -/
theorem isFormRep_qBlkL {η : Section E sphere3} (hc : IsContSection u η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hsmall : ∀ i, ∀ p ∈ closedDisc,
      ‖qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ qBlkEps J L hu hA / 2) :
    IsFormRep (qFu J L u η) (qBlkL J L hu hA G δ h0 hmono 0 v) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  have hR : ∀ t : Fin 2 × Fin (Module.finrank ℝ E),
      (H.val (qruL hu hA G δ h0 hmono 0 (i, t.1, t.2) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) := fun t => by
    rw [val_qruL_zero]
    exact ruBlock_rep sphere3_chartsOnto hu hA G δ h0 hmono hc hr i t.1 t.2
  filter_upwards [coeFn_qblk J L hu hA G δ h0 hmono 0 v (i, d, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr i l,
    ae_all_iff.2 hR, ae_disc_or_ext] with x h1 h2 h3 h4
  change (H.val (qblk J L hu hA G δ h0 hmono 0 v (i, d, k)) : ℝ × ℝ → ℝ) x = _
  rw [h1]
  simp only [h3]
  rcases h4 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hy : qyPt hu hA G δ h0 hmono 0 v i x =
        Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x := by
      simp only [qyPt, h2, chiP_eq_one hxc, one_mul]
      rfl
    rw [hy]
    have D := fun l => (exists_discC1U sphere3_chartsOnto hu hA δ h0 hmono hc hr i
      l).some
    exact q_block_pt J L hu hA η i d k hxD (hsmall i x hxc) fun l => ((D l).cU_deriv hxD).1
  · have hcl := not_mem_closedDisc_of_extD hxE
    simp only [formDiscRep, discCut_eq_zero hcl, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]

variable (J L hu hA) in
/-- **`f_u(η)` is anti-linear for small `η`**: with `ε₀ = qBlkEps`, if `‖c̃_i(place p)‖ ≤ ε₀` on
every disc `i` and `p ∈ KP`, then `f_u(η)` lies pointwise in the fibre at `u`. -/
theorem qFu_isAntiOff_of_small (η : Section E sphere3)
    (hη : ∀ i, ∀ p ∈ KP,
      ‖qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ qBlkEps J L hu hA) :
    IsAntiOff J sphere3 u (qFu J L u η) := by
  refine qFu_isAntiOff J L u η fun y => ?_
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · have hpK : p ∈ KP := discD_sub_KP (mem_discD_of_core hp)
    have hg := qBlkEps_spec J L hu hA i p hpK _ (hη i p hpK)
    have hU := qGoodU_fst hg
    have hY := qGoodU_Y hg
    have h1 := isUnit_transport_of_qGam J L (u (A.center i)) hY.1 hY.2
    have h2 := q_isUnit_transport_base L J (u (A.center i)) (qU_symm hU) _ h1
    rw [qC_tcc η hU] at h2
    exact h2
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j

/-- **For small `η` the block map takes values in the representatives of anti-linear forms.** -/
theorem qBlkL_mem_formsSub {η : Section E sphere3} (hc : IsContSection u η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hsmall : ∀ i, ∀ p ∈ KP,
      ‖qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ qBlkEps J L hu hA / 2) :
    qBlkL J L hu hA G δ h0 hmono 0 v ∈ formsSub J A δ h0 hmono :=
  ⟨qFu J L u η, qFu_isAntiOff_of_small J L hu hA η fun i p hp =>
      (hsmall i p hp).trans (by linarith [qBlkEps_pos J L hu hA]),
    isFormRep_qBlkL hc hr fun i p hp => hsmall i p (closedDisc_sub_KP hp)⟩


end Rep

end S2Q

end GWMemoir
