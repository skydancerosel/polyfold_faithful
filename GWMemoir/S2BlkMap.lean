import GWMemoir.S2BlkCoef

/-!
# The block map of the section at `u = id` on `S²`, on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), §4.3:
on `sphere3`, `Q = S²` with the radial local addition and an almost complex structure `J`, at the
centre `u = id`, for a section atlas `A` with discs in the charts (`DiscsInCharts`) and gluing
data `G`.  By `GWMemoir.s2_formDiscRep_eq` and `GWMemoir.s2_form_decomp`, the disc block
`(i, d, k)` of `f_u(η)` is

  `β · P_{kd}(p, c) + ∑_{d', l} Q_{kdd'l}(p, c) · (β ε_i⁻¹ ∂_{d'} c_l)`,

with `c` the coordinates of `η` in the chart of `S²` at `z_i`.  On the blocks `v` of level `n`:

* `c` is rebuilt by `recOp n` (`GWMemoir.S2SecRec`), `β ε⁻¹ ∂_{d'} c_l` is `s2ruL n`, the level-`n`
  version of `ruBlock` (`GWMemoir.S2SecDeriv`);
* the point `p` enters through the fixed tuple `(χ p₁, χ p₂) ∈ H^{3+n,δ_n}` (`s2aT`);
* the coefficients are the compositions `NcAny.compHVP` with the cut-off functions `s2gP`,
  `s2gQ` of `GWMemoir.S2BlkCoef` (`s2cP`, `s2cQ`), multiplied by `β` and by `s2ruL`
  (`H^{3+n} · H^{2+n} ⊂ H^{2+n}`).

## Main results

* `s2BlkEps`: one size `ε₀ > 0` for all discs (`exists_s2_eps`);
* **`s2BlkL n`**: the block map on level `n`; **`contDiff_s2BlkL`**: it is `C^∞`;
* `coeFn_s2blk`: the blocks pointwise;
* **`toBase_s2BlkL`**: level `n` agrees with level `0` along the inclusions;
* `val_s2ruL_zero`: on level `0`, `s2ruL` is `ruBlock`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. One size for all discs -/

section Eps

variable (J : AlmostComplexStructure E2 S2) (A : SectionAtlas (E := E2) sphere3 ncMU)

/-- The size `ε₀` of `exists_s2_eps`. -/
def s2BlkEps : ℝ := (exists_s2_eps J A).choose

lemma s2BlkEps_pos : 0 < s2BlkEps J A := (exists_s2_eps J A).choose_spec.1

lemma s2BlkEps_spec (i : Fin A.nd) : ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ s2BlkEps J A →
    (sphere3.place (A.center i) (A.ε i) p, c) ∈ s2Good J (A.center i) := fun p hp c hc =>
  (exists_s2_eps J A).choose_spec.2 i p hp c hc

end Eps

/-! ## 2. The pieces on level `n` -/

section Pieces

variable (J : AlmostComplexStructure E2 S2) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma tsupport_discCut_KP : tsupport discCut ⊆ KP := tsupport_discCut.trans closedDisc_sub_KP

/-- The fixed tuple `(χ p₁, χ p₂)` on level `n`. -/
def s2aT (n : ℕ) (m : Fin 2) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  toHK (contDiff_s2aPt m) (tsupport_s2aPt m) (3 + n) (Neck.δ_nonneg δ h0 hmono n)

/-- The coordinates rebuilt in the disc `i`, on level `n`. -/
def s2recT (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) :
    Fin (Module.finrank ℝ E2) → H (3 + n) (Neck.δ_nonneg δ h0 hmono n) := fun l =>
  secProjL δ h0 hmono n (i, l) (recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono n v)

/-- The coefficient `P_{kd}(p, rec_i v)` on level `n`. -/
def s2cP (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (d : Fin 2) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J (A.center i) (A.ε i) _ (s2BlkEps_pos J A) (s2BlkEps_spec J A i) k d)
    (s2gP_zero J (A.center i) (A.ε i) _ k d) (s2aT δ h0 hmono n) (s2recT hA G δ h0 hmono n v i)

/-- The coefficient `Q_{kdd'l}(p, rec_i v)` on level `n`. -/
def s2cQ (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2))
    (d d' : Fin 2) (l : Fin (Module.finrank ℝ E2)) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gQ J (A.center i) (A.ε i) _ (s2BlkEps_pos J A) (s2BlkEps_spec J A i) k d d' l)
    (s2gQ_zero J (A.center i) (A.ε i) _ k d d' l) (s2aT δ h0 hmono n)
    (s2recT hA G δ h0 hmono n v i)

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
          (recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono n))))

/-- **The disc block `o = (i, d, k)` of the section on level `n`.** -/
def s2blk (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  s2cutL δ h0 hmono n (s2cP J hA G δ h0 hmono n v o.1 o.2.2 o.2.1) +
    ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ncBlock_mulL δ h0 hmono n
      (s2cQ J hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2) v)

/-- **The section at `u = id` on the blocks of level `n`** (`0` on the neck blocks, of which there
are none on `sphere3`). -/
def s2BlkL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  ((fun o : Ix A => s2blk J hA G δ h0 hmono n v o),
    (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) =>
      Neck.scCylOff 2 δ h0 hmono) n))

/-! ## 3. Smoothness -/

lemma contDiff_s2recT (n : ℕ) (i : Fin A.nd) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => s2recT hA G δ h0 hmono n v i :=
  contDiff_pi.2 fun l => ((secProjL δ h0 hmono n (i, l)).comp
    (recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono n)).contDiff

lemma contDiff_s2cP (n : ℕ) (i k d) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => s2cP J hA G δ h0 hmono n v i k d :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_s2recT hA G δ h0 hmono n i)

lemma contDiff_s2cQ (n : ℕ) (i k d d' l) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => s2cQ J hA G δ h0 hmono n v i k d d' l :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_s2recT hA G δ h0 hmono n i)

lemma contDiff_s2blk (n : ℕ) (o : Ix A) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => s2blk J hA G δ h0 hmono n v o := by
  refine ((s2cutL δ h0 hmono n).contDiff.comp (contDiff_s2cP J hA G δ h0 hmono n _ _ _)).add
    (ContDiff.sum fun t _ => ?_)
  exact ((ncBlock_mulL δ h0 hmono n).contDiff.comp
    (contDiff_s2cQ J hA G δ h0 hmono n _ _ _ _ _)).clm_apply
    (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2)).contDiff

/-- **Every level of the block map is `C^∞`.** -/
theorem contDiff_s2BlkL (n : ℕ) : ContDiff ℝ ∞ (s2BlkL J hA G δ h0 hmono n) :=
  (contDiff_pi.2 fun o => contDiff_s2blk J hA G δ h0 hmono n o).prodMk contDiff_const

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
    H.val ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono n v).1 (i, l)) x

lemma coeFn_s2cP (n : ℕ) (v : (blocks A δ h0 hmono) n) (i k d) :
    (H.val (s2cP J hA G δ h0 hmono n v i k d) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gP J (A.center i) (A.ε i) (s2BlkEps J A) k d (s2yPt hA G δ h0 hmono n v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gP J (A.center i) (A.ε i) _ (s2BlkEps_pos J A) (s2BlkEps_spec J A i) k d)
    (s2gP_zero J (A.center i) (A.ε i) _ k d) (s2aT δ h0 hmono n)
    (s2recT hA G δ h0 hmono n v i), coeFn_s2aT δ h0 hmono n] with x h1 h2
  rw [s2cP, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

lemma coeFn_s2cQ (n : ℕ) (v : (blocks A δ h0 hmono) n) (i k d d' l) :
    (H.val (s2cQ J hA G δ h0 hmono n v i k d d' l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      s2gQ J (A.center i) (A.ε i) (s2BlkEps J A) k d d' l (s2yPt hA G δ h0 hmono n v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (contDiff_s2gQ J (A.center i) (A.ε i) _ (s2BlkEps_pos J A) (s2BlkEps_spec J A i) k d d' l)
    (s2gQ_zero J (A.center i) (A.ε i) _ k d d' l) (s2aT δ h0 hmono n)
    (s2recT hA G δ h0 hmono n v i), coeFn_s2aT δ h0 hmono n] with x h1 h2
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
    (H.val (s2blk J hA G δ h0 hmono n v o) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * s2gP J (A.center o.1) (A.ε o.1) (s2BlkEps J A) o.2.2 o.2.1
          (s2yPt hA G δ h0 hmono n v o.1 x) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2),
          s2gQ J (A.center o.1) (A.ε o.1) (s2BlkEps J A) o.2.2 o.2.1 t.1 t.2
            (s2yPt hA G δ h0 hmono n v o.1 x) *
          H.val (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2) v) x := by
  filter_upwards [val_add_ae (s2cutL δ h0 hmono n (s2cP J hA G δ h0 hmono n v o.1 o.2.2 o.2.1))
      (∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ncBlock_mulL δ h0 hmono n
        (s2cQ J hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
        (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2) v)),
    coeFn_s2cutL δ h0 hmono n (s2cP J hA G δ h0 hmono n v o.1 o.2.2 o.2.1),
    coeFn_s2cP J hA G δ h0 hmono n v o.1 o.2.2 o.2.1,
    s2_coeFn_sumH fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_mulL δ h0 hmono n
      (s2cQ J hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2) v),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => ncBlock_val_mulL δ h0 hmono n
      (s2cQ J hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2)
      (s2ruL hA G δ h0 hmono n (o.1, t.1, t.2) v),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      coeFn_s2cQ J hA G δ h0 hmono n v o.1 o.2.2 o.2.1 t.1 t.2] with x h1 h2 h3 h4 h5 h6
  rw [s2blk, h1, h2, h3, h4]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h5 t, h6 t]

/-! ## 5. The levels -/

variable {hA G δ h0 hmono} in
lemma val_recOp_toBase (n : ℕ) (v : (blocks A δ h0 hmono) n) (il) :
    H.val ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono n v).1 il) =
      H.val ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono 0
        ((blocks A δ h0 hmono).toBase n v)).1 il) := by
  rw [← toBase_recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono
    (isEmpty_neck_of_nodes_empty rfl A), val_blocks_toBase]

lemma s2_val_smul_sub {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (c : ℝ) (a b : H k hd) :
    H.val (c • (a - b)) = c • (H.val a - H.val b) := by
  change valCLM k hd (c • (a - b)) = _
  rw [map_smul, map_sub]
  rfl

/-- `s2ruL` on the underlying `L²` classes. -/
lemma val_s2ruL (n : ℕ) (o : Ix A) (v : (blocks A δ h0 hmono) n) :
    H.val (s2ruL hA G δ h0 hmono n o v) = (A.ε o.1)⁻¹ •
      (H.val (dHL δ h0 hmono n o.2.1 (v.1 (o.1, o.2.2))) - idCC.compMul (dCut o.2.1)
        (H.val ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono n v).1
          (o.1, o.2.2)))) := by
  have e : s2ruL hA G δ h0 hmono n o v = (A.ε o.1)⁻¹ •
      (dHL δ h0 hmono n o.2.1 (v.1 (o.1, o.2.2)) -
        idCC.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_dCut o.2.1)
          (tsupport_dCut_KP o.2.1) (Neck.δ_nonneg δ h0 hmono n)
          (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
            (by omega : 2 + n ≤ 3 + n) le_rfl
            ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono n v).1 (o.1, o.2.2)))) :=
    rfl
  rw [e, s2_val_smul_sub, ChartChange.val_op]
  rfl

lemma val_s2ruL_toBase (n : ℕ) (o : Ix A) (v : (blocks A δ h0 hmono) n) :
    H.val (s2ruL hA G δ h0 hmono n o v) =
      H.val (s2ruL hA G δ h0 hmono 0 o ((blocks A δ h0 hmono).toBase n v)) := by
  rw [val_s2ruL, val_s2ruL, val_recOp_toBase n v (o.1, o.2.2)]
  congr 2
  exact (val_dHL δ h0 hmono n _ _ (((blocks A δ h0 hmono).toBase n v).1 (o.1, o.2.2))
    (val_blocks_toBase n v (o.1, o.2.2)).symm).trans (val_dHL δ h0 hmono 0 _ _ _ rfl).symm

/-- **The block map on level `n` agrees with level `0` along the inclusions.** -/
theorem toBase_s2BlkL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (s2BlkL J hA G δ h0 hmono n v) =
      s2BlkL J hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_fibre_toBase n _ o).trans (Lp.ext ?_)
  filter_upwards [coeFn_s2blk J hA G δ h0 hmono n v o,
    coeFn_s2blk J hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) o] with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  have e : s2yPt hA G δ h0 hmono n v o.1 x =
      s2yPt hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) o.1 x := by
    simp only [s2yPt, val_recOp_toBase n v]
  simp only [e, val_s2ruL_toBase hA G δ h0 hmono n _ v]

/-- On level `0`, `s2ruL` is `ruBlock` of `GWMemoir.S2SecDeriv`. -/
lemma val_s2ruL_zero (o : Ix A) (v : (blocks A δ h0 hmono) 0) :
    H.val (s2ruL hA G δ h0 hmono 0 o v) =
      H.val (ruBlock sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono o v) := by
  have e : ruBlock sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono o v = (A.ε o.1)⁻¹ •
      (dH δ h0 hmono o.2.1 (v.1 (o.1, o.2.2)) -
        idCC.op 2 (Neck.δ_nonneg δ h0 hmono 0) (contDiff_dCut o.2.1) (tsupport_dCut_KP o.2.1)
          (Neck.δ_nonneg δ h0 hmono 0) (incl32 δ h0 hmono
            ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono 0 v).1 (o.1, o.2.2)))) :=
    rfl
  rw [val_s2ruL, e, s2_val_smul_sub, ChartChange.val_op]
  congr 2

end Pieces

end GWMemoir
