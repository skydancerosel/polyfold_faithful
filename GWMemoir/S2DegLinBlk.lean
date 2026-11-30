import GWMemoir.S2DegLinChart

/-!
# The block map of the section at a smooth centre `u : S² → S²`, on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), §4.3:
on `sphere3`, `Q = S²` with the radial local addition and an almost complex structure `J`, at a
smooth centre `u`, for a section atlas `A` of `u` with discs in the charts (`DiscsInCharts`) and
gluing data `G`.  By `GWMemoir.S2DegLin.s2_formDiscRep_eq` and
`GWMemoir.S2DegLin.s2_form_decomp`, the disc block `(i, d, k)` of `f_u(η)` is

  `β · P_{kd}(p, c) + ∑_{d', l} Q_{kdd'l}(p, c) · (β ε_i⁻¹ ∂_{d'} c_l)`,

with `c` the coordinates of `η` in the chart of `S²` at `u(z_i)`; now `P` and `Q` read the point
in the chart at `z_i` and the value in the chart at `u(z_i)`.  On the blocks `v` of level `n`,
`c` is rebuilt by `recOp n` and `β ε⁻¹ ∂_{d'} c_l` is `s2ruL n`, as at `u = id`.

* `s2BlkEps`: one size `ε₀ > 0` for all discs (`GWMemoir.S2DegLin.exists_s2_eps`);
* **`s2BlkL n`**: the block map on level `n`; **`contDiff_s2BlkL`**: it is `C^∞`;
* `coeFn_s2blk`: the blocks pointwise; **`toBase_s2BlkL`**: the levels agree along the
  inclusions; `val_s2ruL_zero`: on level `0`, `s2ruL` is `ruBlock`;
* **`isFormRep_s2BlkL`**: for a continuous section `η` with `‖c̃_i(place p)‖ ≤ ε₀/2` on the closed
  discs, `s2BlkL 0 v` represents `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`;
* **`s2BlkL_mem_formsSub`**: for `‖c̃_i‖ ≤ ε₀/2` on `KP` it lies in the fibre over `u`.

At `u = id` this is `GWMemoir.S2BlkMap` and `GWMemoir.S2BlkRep`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

/-! ## 1. One size for all discs -/

section Eps

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A)

/-- The size `ε₀` of `exists_s2_eps`. -/
def s2BlkEps : ℝ := (exists_s2_eps J hu hA).choose

lemma s2BlkEps_pos : 0 < s2BlkEps J hu hA := (exists_s2_eps J hu hA).choose_spec.1

lemma s2BlkEps_spec (i : Fin A.nd) : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ s2BlkEps J hu hA →
    (sphere3.place (A.center i) (A.ε i) p, c) ∈ s2Good J u (A.center i) := fun p hp c hc =>
  (exists_s2_eps J hu hA).choose_spec.2 i p hp c hc

end Eps

/-! ## 2. The pieces on level `n` -/

section Pieces

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma tsupport_discCut_KP : tsupport discCut ⊆ KP := tsupport_discCut.trans closedDisc_sub_KP

/-- The constant tuple `(χ p₁, χ p₂)` on level `n`. -/
def s2aT (n : ℕ) (m : Fin 2) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  toHK (contDiff_s2aPt m) (tsupport_s2aPt m) (3 + n) (Neck.δ_nonneg δ h0 hmono n)

/-- The coordinates rebuilt in the disc `i`, on level `n`. -/
def s2recT (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) :
    Fin (Module.finrank ℝ E2) → H (3 + n) (Neck.δ_nonneg δ h0 hmono n) := fun l =>
  secProjL δ h0 hmono n (i, l) (recOp sphere3_chartsOnto hu hA G δ h0 hmono n v)

/-- The coefficient `P_{kd}(p, rec_i v)` on level `n`. -/
def s2cP (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (d : Fin 2) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
      (s2BlkEps_spec J hu hA i) k d)
    (s2gP_zero J u (A.center i) (A.ε i) _ k d) (s2aT δ h0 hmono n) (s2recT hu hA G δ h0 hmono n v i)

/-- The coefficient `Q_{kdd'l}(p, rec_i v)` on level `n`. -/
def s2cQ (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (d d' : Fin 2) (l : Fin (Module.finrank ℝ E2)) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gQ J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
      (s2BlkEps_spec J hu hA i) k d d' l)
    (s2gQ_zero J u (A.center i) (A.ε i) _ k d d' l) (s2aT δ h0 hmono n)
    (s2recT hu hA G δ h0 hmono n v i)

/-- Multiplication by `β`, `H^{3+n,δ_n} → H^{2+n,δ_n}`. -/
def s2cutL (n : ℕ) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ]
    H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (idCC.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) contDiff_discCut tsupport_discCut_KP
    (Neck.δ_nonneg δ h0 hmono n)).comp
      (inclH _ _ (by omega : 2 + n ≤ 3 + n) le_rfl)

/-- **`ruBlock` on level `n`**: `ε_i⁻¹ (∂_d v_{i,k} - ∂_d β · rec_{i,k} v)`. -/
def s2ruL (n : ℕ) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (A.ε o.1)⁻¹ • ((dHL δ h0 hmono n o.2.1).comp (secProjL δ h0 hmono n (o.1, o.2.2)) -
    (idCC.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_dCut o.2.1) (tsupport_dCut_KP o.2.1)
      (Neck.δ_nonneg δ h0 hmono n)).comp ((inclH _ _ (by omega : 2 + n ≤ 3 + n) le_rfl).comp
        ((secProjL δ h0 hmono n (o.1, o.2.2)).comp
          (recOp sphere3_chartsOnto hu hA G δ h0 hmono n))))

/-- **The disc block `o = (i, d, k)` of the section on level `n`.** -/
def s2blk (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  s2cutL δ h0 hmono n (s2cP J hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ncBlock_mulL δ h0 hmono n
      (s2cQ J hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v)

/-- **The section at `u` on the blocks of level `n`** (`0` on the neck blocks, of which there
are none on `sphere3`). -/
def s2BlkL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  ((fun o : Ix A => s2blk J hu hA G δ h0 hmono n v o),
    (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) =>
      Neck.scCylOff 2 δ h0 hmono) n))

/-! ## 3. Smoothness -/

lemma contDiff_s2recT (n : ℕ) (i : Fin A.nd) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => s2recT hu hA G δ h0 hmono n v i :=
  contDiff_pi.2 fun l => ((secProjL δ h0 hmono n (i, l)).comp
    (recOp sphere3_chartsOnto hu hA G δ h0 hmono n)).contDiff

lemma contDiff_s2cP (n : ℕ) (i k d) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => s2cP J hu hA G δ h0 hmono n v i k d :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_s2recT hu hA G δ h0 hmono n i)

lemma contDiff_s2cQ (n : ℕ) (i k d d' l) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => s2cQ J hu hA G δ h0 hmono n v i k d d' l :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_s2recT hu hA G δ h0 hmono n i)

lemma contDiff_s2blk (n : ℕ) (o : Ix A) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => s2blk J hu hA G δ h0 hmono n v o := by
  refine ((s2cutL δ h0 hmono n).contDiff.comp (contDiff_s2cP J hu hA G δ h0 hmono n _ _ _)).add
    (ContDiff.sum fun t _ => ?_)
  exact ((ncBlock_mulL δ h0 hmono n).contDiff.comp
    (contDiff_s2cQ J hu hA G δ h0 hmono n _ _ _ _ _)).clm_apply
    (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2)).contDiff

/-- **Every level of the block map is `C^∞`.** -/
theorem contDiff_s2BlkL (n : ℕ) : ContDiff ℝ ∞ (s2BlkL J hu hA G δ h0 hmono n) :=
  (contDiff_pi.2 fun o => contDiff_s2blk J hu hA G δ h0 hmono n o).prodMk contDiff_const

/-! ## 4. The blocks pointwise -/

lemma coeFn_s2cutL (n : ℕ) (w : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    (H.val (s2cutL δ h0 hmono n w) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => discCut x * H.val w x := by
  have h := ChartChange.coeFn_op (D := idCC) (k := 2 + n) (hδ := Neck.δ_nonneg δ h0 hmono n)
    contDiff_discCut tsupport_discCut_KP (Neck.δ_nonneg δ h0 hmono n)
    (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
      (by omega : 2 + n ≤ 3 + n) le_rfl w)
  exact h

lemma coeFn_s2aT (n : ℕ) : ∀ᵐ x ∂cyl, ∀ m : Fin 2,
    (H.val (s2aT δ h0 hmono n m) : ℝ × ℝ → ℝ) x = s2aPt m x :=
  ae_all_iff.2 fun m => val_toHK (contDiff_s2aPt m) (tsupport_s2aPt m) _ _

/-- The point `(a(x), rec(x))` at which the coefficients are evaluated. -/
def s2yPt (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) (x : ℝ × ℝ) :
    Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
  Sum.elim (fun m => s2aPt m x) fun l =>
    H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono n v).1 (i, l)) x

lemma coeFn_s2cP (n : ℕ) (v : (blocks A δ h0 hmono) n) (i k d) :
    (H.val (s2cP J hu hA G δ h0 hmono n v i k d) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gP J u (A.center i) (A.ε i) (s2BlkEps J hu hA) k d (s2yPt hu hA G δ h0 hmono n v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
      (s2BlkEps_spec J hu hA i) k d)
    (s2gP_zero J u (A.center i) (A.ε i) _ k d) (s2aT δ h0 hmono n)
    (s2recT hu hA G δ h0 hmono n v i), coeFn_s2aT δ h0 hmono n] with x h1 h2
  rw [s2cP, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

lemma coeFn_s2cQ (n : ℕ) (v : (blocks A δ h0 hmono) n) (i k d d' l) :
    (H.val (s2cQ J hu hA G δ h0 hmono n v i k d d' l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gQ J u (A.center i) (A.ε i) (s2BlkEps J hu hA) k d d' l
        (s2yPt hu hA G δ h0 hmono n v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gQ J u (A.center i) (A.ε i) _ hu (s2BlkEps_pos J hu hA)
      (s2BlkEps_spec J hu hA i) k d d' l)
    (s2gQ_zero J u (A.center i) (A.ε i) _ k d d' l) (s2aT δ h0 hmono n)
    (s2recT hu hA G δ h0 hmono n v i), coeFn_s2aT δ h0 hmono n] with x h1 h2
  rw [s2cQ, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

lemma s2_coeFn_sumH {κ : Type} [Fintype κ] {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (w : κ → H k hd) :
    (H.val (∑ t, w t) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ t, H.val (w t) x := by
  have e : H.val (∑ t, w t) = ∑ t, H.val (w t) := map_sum (valCLM k hd) _ _
  rw [e]
  exact Lp.coeFn_fun_finsetSum Finset.univ fun t => H.val (w t)

/-- **The disc block `(i, d, k)` pointwise.** -/
lemma coeFn_s2blk (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    (H.val (s2blk J hu hA G δ h0 hmono n v o) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * s2gP J u (A.center o.1) (A.ε o.1) (s2BlkEps J hu hA) o.2.2 o.2.1
          (s2yPt hu hA G δ h0 hmono n v o.1 x) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          s2gQ J u (A.center o.1) (A.ε o.1) (s2BlkEps J hu hA) o.2.2 o.2.1 t.1 t.2
            (s2yPt hu hA G δ h0 hmono n v o.1 x) *
          H.val (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v) x := by
  filter_upwards [val_add_ae (s2cutL δ h0 hmono n (s2cP J hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1))
      (∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ncBlock_mulL δ h0 hmono n
        (s2cQ J hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
        (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v)),
    coeFn_s2cutL δ h0 hmono n (s2cP J hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1),
    coeFn_s2cP J hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1,
    s2_coeFn_sumH fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_mulL δ h0 hmono n
      (s2cQ J hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_val_mulL δ h0 hmono n
      (s2cQ J hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hu hA G δ h0 hmono n (o.1, t.1, t.2) v),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      coeFn_s2cQ J hu hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2] with x h1 h2 h3 h4 h5 h6
  rw [s2blk, h1, h2, h3, h4]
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

lemma s2_val_smul_sub {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (c : ℝ) (a b : H k hd) :
    H.val (c • (a - b)) = c • (H.val a - H.val b) := by
  change valCLM k hd (c • (a - b)) = _
  rw [map_smul, map_sub]
  rfl

/-- `s2ruL` on the underlying `L²` classes. -/
lemma val_s2ruL (n : ℕ) (o : Ix A) (v : (blocks A δ h0 hmono) n) :
    H.val (s2ruL hu hA G δ h0 hmono n o v) = (A.ε o.1)⁻¹ •
      (H.val (dHL δ h0 hmono n o.2.1 (v.1 (o.1, o.2.2))) - idCC.compMul (dCut o.2.1)
        (H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono n v).1
          (o.1, o.2.2)))) := by
  have e : s2ruL hu hA G δ h0 hmono n o v = (A.ε o.1)⁻¹ •
      (dHL δ h0 hmono n o.2.1 (v.1 (o.1, o.2.2)) -
        idCC.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_dCut o.2.1)
          (tsupport_dCut_KP o.2.1) (Neck.δ_nonneg δ h0 hmono n)
          (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
            (by omega : 2 + n ≤ 3 + n) le_rfl
            ((recOp sphere3_chartsOnto hu hA G δ h0 hmono n v).1 (o.1, o.2.2)))) :=
    rfl
  rw [e, s2_val_smul_sub, ChartChange.val_op]
  rfl

lemma val_s2ruL_toBase (n : ℕ) (o : Ix A) (v : (blocks A δ h0 hmono) n) :
    H.val (s2ruL hu hA G δ h0 hmono n o v) =
      H.val (s2ruL hu hA G δ h0 hmono 0 o ((blocks A δ h0 hmono).toBase n v)) := by
  rw [val_s2ruL, val_s2ruL, val_recOp_toBase n v (o.1, o.2.2)]
  congr 2
  exact (val_dHL δ h0 hmono n _ _ (((blocks A δ h0 hmono).toBase n v).1 (o.1, o.2.2))
    (val_blocks_toBase n v (o.1, o.2.2)).symm).trans (val_dHL δ h0 hmono 0 _ _ _ rfl).symm

/-- **The block map on level `n` agrees with level `0` along the inclusions.** -/
theorem toBase_s2BlkL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (s2BlkL J hu hA G δ h0 hmono n v) =
      s2BlkL J hu hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_fibre_toBase n _ o).trans (Lp.ext ?_)
  filter_upwards [coeFn_s2blk J hu hA G δ h0 hmono n v o,
    coeFn_s2blk J hu hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) o] with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  have e : s2yPt hu hA G δ h0 hmono n v o.1 x =
      s2yPt hu hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) o.1 x := by
    simp only [s2yPt, val_recOp_toBase n v]
  simp only [e, val_s2ruL_toBase hu hA G δ h0 hmono n _ v]

/-- On level `0`, `s2ruL` is `ruBlock` of `GWMemoir.S2SecDeriv`. -/
lemma val_s2ruL_zero (o : Ix A) (v : (blocks A δ h0 hmono) 0) :
    H.val (s2ruL hu hA G δ h0 hmono 0 o v) =
      H.val (ruBlock sphere3_chartsOnto hu hA G δ h0 hmono o v) := by
  have e : ruBlock sphere3_chartsOnto hu hA G δ h0 hmono o v = (A.ε o.1)⁻¹ •
      (dH δ h0 hmono o.2.1 (v.1 (o.1, o.2.2)) -
        idCC.op 2 (Neck.δ_nonneg δ h0 hmono 0) (contDiff_dCut o.2.1) (tsupport_dCut_KP o.2.1)
          (Neck.δ_nonneg δ h0 hmono 0) (incl32 δ h0 hmono
            ((recOp sphere3_chartsOnto hu hA G δ h0 hmono 0 v).1 (o.1, o.2.2)))) :=
    rfl
  rw [val_s2ruL, e, s2_val_smul_sub, ChartChange.val_op]
  congr 2

end Pieces


/-! ## 6. The block map represents the section for small sections -/

section Rep

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The pointwise identity behind `isFormRep_s2BlkL`, at a point `x` of the open disc. -/
lemma s2_block_pt (η : Section E2 sphere3) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) {x : ℝ × ℝ} (hx : x ∈ discD)
    (hsm : ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) x)‖ ≤ s2BlkEps J hu hA / 2)
    (hd : ∀ l, DifferentiableAt ℝ (cU A i l η) x) :
    let y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
      Sum.elim (fun m => s2aPt m x) fun l => cU A i l η x
    discCut x * s2gP J u (A.center i) (A.ε i) (s2BlkEps J hu hA) k d y +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          s2gQ J u (A.center i) (A.ε i) (s2BlkEps J hu hA) k d t.1 t.2 y *
            (discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1))) =
      formDiscRep A i d k (s2Fu J u η) x := by
  intro y
  have hε₀ := s2BlkEps_pos J hu hA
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
  have hsm' : ‖s2cv y‖ ≤ s2BlkEps J hu hA / 2 := by rw [hcv]; exact hsm
  have hpy : s2pt y ∈ closedDisc := by rw [hpt]; exact hxc
  have hg := s2BlkEps_spec J hu hA i x (discD_sub_KP hx) _ (hsm.trans (by linarith))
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
      s2gQ J u (A.center i) (A.ε i) (s2BlkEps J hu hA) k d t.1 t.2 y =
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

variable {J hu hA G δ h0 hmono}

/-- **The block map represents `f_u(η)` for small `η`**: if `v` represents a continuous section
`η` with `‖c̃_i(place p)‖ ≤ ε₀/2` on the closed discs, then `s2BlkL 0 v` is the tuple of local
representatives of `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`. -/
theorem isFormRep_s2BlkL {η : Section E2 sphere3} (hc : IsContSection u η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hsmall : ∀ i, ∀ p ∈ closedDisc,
      ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J hu hA / 2) :
    IsFormRep (s2Fu J u η) (s2BlkL J hu hA G δ h0 hmono 0 v) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  have hR : ∀ t : Fin 2 × Fin (Module.finrank ℝ E2),
      (H.val (s2ruL hu hA G δ h0 hmono 0 (i, t.1, t.2) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i t.2 η) x (dir2 t.1)) := fun t => by
    rw [val_s2ruL_zero]
    exact ruBlock_rep sphere3_chartsOnto hu hA G δ h0 hmono hc hr i t.1 t.2
  filter_upwards [coeFn_s2blk J hu hA G δ h0 hmono 0 v (i, d, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr i l,
    ae_all_iff.2 hR, ae_disc_or_ext] with x h1 h2 h3 h4
  change (H.val (s2blk J hu hA G δ h0 hmono 0 v (i, d, k)) : ℝ × ℝ → ℝ) x = _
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
    exact s2_block_pt J hu hA η i d k hxD (hsmall i x hxc) fun l => ((D l).cU_deriv hxD).1
  · have hcl := not_mem_closedDisc_of_extD hxE
    simp only [formDiscRep, discCut_eq_zero hcl, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]

variable (J hu hA) in
/-- **`f_u(η)` is anti-linear for small `η`**: with `ε₀ = s2BlkEps`, if `‖c̃_i(place p)‖ ≤ ε₀` on
every disc `i` and `p ∈ KP`, then `f_u(η)` lies pointwise in the fibre at `u`. -/
theorem s2Fu_isAntiOff_of_small (η : Section E2 sphere3)
    (hη : ∀ i, ∀ p ∈ KP,
      ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J hu hA) :
    IsAntiOff J sphere3 u (s2Fu J u η) := by
  refine s2Fu_isAntiOff J u η fun y => ?_
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · have hpK : p ∈ KP := discD_sub_KP (mem_discD_of_core hp)
    have hg := s2BlkEps_spec J hu hA i p hpK _ (hη i p hpK)
    have hU := s2Good_fst hg
    have hY := s2Good_Y hg
    have h1 := isUnit_transport_of_s2Gam' J (u (A.center i)) hY.1 hY.2
    have h2 := s2_isUnit_transport_base J (u (A.center i)) (s2U_symm hU) _ h1
    rw [s2C_tcc η hU] at h2
    exact h2
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j

/-- **For small `η` the block map takes values in the representatives of anti-linear forms.** -/
theorem s2BlkL_mem_formsSub {η : Section E2 sphere3} (hc : IsContSection u η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hsmall : ∀ i, ∀ p ∈ KP,
      ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J hu hA / 2) :
    s2BlkL J hu hA G δ h0 hmono 0 v ∈ formsSub J A δ h0 hmono :=
  ⟨s2Fu J u η, s2Fu_isAntiOff_of_small J hu hA η fun i p hp =>
      (hsmall i p hp).trans (by linarith [s2BlkEps_pos J hu hA]),
    isFormRep_s2BlkL hc hr fun i p hp => hsmall i p (closedDisc_sub_KP hp)⟩


end Rep

end S2DegLin

end GWMemoir
