import GWMemoir.LocAddBlkCoef
import GWMemoir.LocAddBlkProj

/-!
# Block maps of the change of coordinates on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`sphere3`, `Q = S²`, at `u = id`.  For coefficient functions `g_{i,k}` of the `2 + 2` variables
`(p, c)` vanishing at `0`, as in `GWMemoir.S2BlkMap`:

* **`lbSB g n`**: the section blocks `(i, k) ↦ β · g_{i,k}(χ p, rec_i v)` on level `n`, `C^∞`
  (`contDiff_lbSB`) and compatible with the inclusions (`toBase_lbSB`); followed by the projection
  onto the section space (`GWMemoir.exists_secProj`) it gives **`lbSF g`**, a map of the section
  space with `C^∞` level maps (**`lvl_lbSF`**);
* **`lbFB c n v`**: the fibre blocks
  `ξ ↦ ξ_{(i,d,k)} + ∑_{k'} c_{i,k,k'}(χ p, rec_i v) ξ_{(i,d,k')}` on level `n`, and
  **`lbFSB c n v`** on level `n + 1` for `v` of level `n`; both are `C^∞` in `v`
  (`contDiff_lbFB`, `contDiff_lbFSB`) and compatible with the inclusions (`toBase_lbFB`,
  `toBase_lbFSB`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The coefficient families: smooth and vanishing at `0`. -/
structure LbCoef (A : SectionAtlas (E := E2) sphere3 ncMU) (κ : Type) where
  g : Fin A.nd → κ → (Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) → ℝ
  cd : ∀ i k, ContDiff ℝ ∞ (g i k)
  g0 : ∀ i k, g i k 0 = 0

/-- The composition `g(χ p, rec_i v)` on level `n`. -/
def lbComp {κ : Type} (g : LbCoef A κ) (n : ℕ) (v : (blocks A δ h0 hmono) n) (i : Fin A.nd)
    (k : κ) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n) (g.cd i k) (g.g0 i k)
    (s2aT δ h0 hmono n) (s2recT hA G δ h0 hmono n v i)

lemma contDiff_lbComp {κ : Type} (g : LbCoef A κ) (n : ℕ) (i : Fin A.nd) (k : κ) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n => lbComp hA G δ h0 hmono g n v i k :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_s2recT hA G δ h0 hmono n i)

lemma coeFn_lbComp {κ : Type} (g : LbCoef A κ) (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (i : Fin A.nd) (k : κ) :
    (H.val (lbComp hA G δ h0 hmono g n v i k) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      g.g i k (s2yPt hA G δ h0 hmono n v i x) := by
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (g.cd i k) (g.g0 i k) (s2aT δ h0 hmono n) (s2recT hA G δ h0 hmono n v i),
    coeFn_s2aT δ h0 hmono n] with x h1 h2
  rw [lbComp, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr l => rfl

lemma val_lbComp_toBase {κ : Type} (g : LbCoef A κ) (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (i : Fin A.nd) (k : κ) :
    H.val (lbComp hA G δ h0 hmono g n v i k) =
      H.val (lbComp hA G δ h0 hmono g 0 ((blocks A δ h0 hmono).toBase n v) i k) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lbComp hA G δ h0 hmono g n v i k,
    coeFn_lbComp hA G δ h0 hmono g 0 ((blocks A δ h0 hmono).toBase n v) i k] with x h1 h2
  rw [h1, h2]
  simp only [s2yPt, val_recOp_toBase n v]

/-! ## 1. The section blocks -/

section Sec

/-- Multiplication by `β` on `H^{3+n,δ_n}`. -/
def lbBeta (n : ℕ) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ]
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) contDiff_discCut tsupport_discCut_KP
    (Neck.δ_nonneg δ h0 hmono n)

lemma coeFn_lbBeta (n : ℕ) (w : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    (H.val (lbBeta δ h0 hmono n w) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => discCut x * H.val w x :=
  ChartChange.coeFn_op (D := idCC) contDiff_discCut tsupport_discCut_KP _ w

/-- **The section blocks of `g`** on level `n`. -/
def lbSB (g : LbCoef A (Fin (Module.finrank ℝ E2))) (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono) n :=
  ((fun ik : SIx A => lbBeta δ h0 hmono n (lbComp hA G δ h0 hmono g n v ik.1 ik.2)), 0)

lemma contDiff_lbSBk (g : LbCoef A (Fin (Module.finrank ℝ E2))) (n : ℕ) (ik : SIx A) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n =>
      lbBeta δ h0 hmono n (lbComp hA G δ h0 hmono g n v ik.1 ik.2) :=
  (lbBeta δ h0 hmono n).contDiff.comp (contDiff_lbComp hA G δ h0 hmono g n ik.1 ik.2)

lemma contDiff_lbSB (g : LbCoef A (Fin (Module.finrank ℝ E2))) (n : ℕ) :
    ContDiff ℝ ∞ (lbSB hA G δ h0 hmono g n) :=
  (contDiff_pi.2 fun ik => contDiff_lbSBk hA G δ h0 hmono g n ik).prodMk contDiff_const

lemma coeFn_lbSB (g : LbCoef A (Fin (Module.finrank ℝ E2))) (n : ℕ)
    (v : (blocks A δ h0 hmono) n) (ik : SIx A) :
    (H.val ((lbSB hA G δ h0 hmono g n v).1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * g.g ik.1 ik.2 (s2yPt hA G δ h0 hmono n v ik.1 x) := by
  filter_upwards [coeFn_lbBeta δ h0 hmono n (lbComp hA G δ h0 hmono g n v ik.1 ik.2),
    coeFn_lbComp hA G δ h0 hmono g n v ik.1 ik.2] with x h1 h2
  change (H.val (lbBeta δ h0 hmono n (lbComp hA G δ h0 hmono g n v ik.1 ik.2)) :
    ℝ × ℝ → ℝ) x = _
  rw [h1, h2]

lemma toBase_lbSB (g : LbCoef A (Fin (Module.finrank ℝ E2))) (n : ℕ)
    (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (lbSB hA G δ h0 hmono g n v) =
      lbSB hA G δ h0 hmono g 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_blocks_toBase n _ ik).trans (Lp.ext ?_)
  filter_upwards [coeFn_lbSB hA G δ h0 hmono g n v ik,
    coeFn_lbSB hA G δ h0 hmono g 0 ((blocks A δ h0 hmono).toBase n v) ik] with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  simp only [s2yPt, val_recOp_toBase n v]

/-- The projection onto the section space. -/
def lbPr (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (exists_secProj rfl sphere3_chartsOnto contMDiff_ncMU A hA δ h0 hmono).choose n

lemma toBase_lbPr (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (lbPr hA δ h0 hmono n v) =
      lbPr hA δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) :=
  (exists_secProj rfl sphere3_chartsOnto contMDiff_ncMU A hA δ h0 hmono).choose_spec.1 n v

lemma lbPr_mem (w : (blocks A δ h0 hmono) 0) :
    lbPr hA δ h0 hmono 0 w ∈ sectionSpace A δ h0 hmono :=
  (exists_secProj rfl sphere3_chartsOnto contMDiff_ncMU A hA δ h0 hmono).choose_spec.2.1 w

lemma lbPr_fix {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    lbPr hA δ h0 hmono 0 v = v :=
  (exists_secProj rfl sphere3_chartsOnto contMDiff_ncMU A hA δ h0 hmono).choose_spec.2.2 v hv

/-- Level `n` of the map, on the blocks. -/
def lbSL (g : LbCoef A (Fin (Module.finrank ℝ E2))) (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono) n :=
  lbPr hA δ h0 hmono n (lbSB hA G δ h0 hmono g n v)

lemma toBase_lbSL (g : LbCoef A (Fin (Module.finrank ℝ E2))) (n : ℕ)
    (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (lbSL hA G δ h0 hmono g n v) =
      lbSL hA G δ h0 hmono g 0 ((blocks A δ h0 hmono).toBase n v) := by
  rw [lbSL, toBase_lbPr, toBase_lbSB]; rfl

lemma lbSL_mem_level (g : LbCoef A (Fin (Module.finrank ℝ E2))) (n : ℕ)
    (v : (blocks A δ h0 hmono) n) :
    lbSL hA G δ h0 hmono g n v ∈ (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, toBase_lbSL]
  exact lbPr_mem hA δ h0 hmono _

/-- Level `n` of the map of the section space. -/
def lbSN (g : LbCoef A (Fin (Module.finrank ℝ E2))) (n : ℕ) (x : (s2SecSc hA δ h0 hmono) n) :
    (s2SecSc hA δ h0 hmono) n :=
  ⟨lbSL hA G δ h0 hmono g n x.1, lbSL_mem_level hA G δ h0 hmono g n x.1⟩

/-- **The map of the section space given by `g`.** -/
def lbSF (g : LbCoef A (Fin (Module.finrank ℝ E2))) :
    (s2SecSc hA δ h0 hmono) 0 → (s2SecSc hA δ h0 hmono) 0 :=
  lbSN hA G δ h0 hmono g 0

lemma toBase_lbSN (g : LbCoef A (Fin (Module.finrank ℝ E2))) (n : ℕ)
    (x : (s2SecSc hA δ h0 hmono) n) :
    (s2SecSc hA δ h0 hmono).toBase n (lbSN hA G δ h0 hmono g n x) =
      lbSF hA G δ h0 hmono g ((s2SecSc hA δ h0 hmono).toBase n x) := by
  apply Subtype.ext
  rw [s2Sec_coe_toBase]
  change (blocks A δ h0 hmono).toBase n (lbSL hA G δ h0 hmono g n x.1) =
    lbSL hA G δ h0 hmono g 0 ((s2SecSc hA δ h0 hmono).toBase n x).1
  rw [toBase_lbSL, s2Sec_coe_toBase]

theorem contDiff_lbSN (g : LbCoef A (Fin (Module.finrank ℝ E2))) (n : ℕ) :
    ContDiff ℝ ∞ (lbSN hA G δ h0 hmono g n) := by
  have : CompleteSpace ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n) :=
    ((blocks A δ h0 hmono).isClosed_levelSub (isClosed_sectionSpace A δ h0 hmono)
      n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeₗᵢ ?_
  exact ((lbPr hA δ h0 hmono n).contDiff.comp (contDiff_lbSB hA G δ h0 hmono g n)).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL.contDiff

/-- **`lbSF g` has `C^∞` level maps.** -/
theorem lvl_lbSF (g : LbCoef A (Fin (Module.finrank ℝ E2))) :
    LacLvl (F := s2SecSc hA δ h0 hmono) (lbSF hA G δ h0 hmono g) where
  mem m x := ⟨lbSN hA G δ h0 hmono g m x, toBase_lbSN hA G δ h0 hmono g m x⟩
  cd m := by
    have e : levelMap (lbSF hA G δ h0 hmono g) m = lbSN hA G δ h0 hmono g m :=
      funext fun x => levelMap_eq_of_toBase_eq (toBase_lbSN hA G δ h0 hmono g m x)
    rw [e]
    exact contDiff_lbSN hA G δ h0 hmono g m

end Sec

/-! ## 2. The fibre blocks -/

section Fib

/-- The block `o` of the fibre blocks on level `n`. -/
def lbPrj (n : ℕ) (o : Ix A) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (ContinuousLinearMap.proj o).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The inclusion of the block `o` on level `n`. -/
def lbInj (n : ℕ) (o : Ix A) :
    H (2 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.inl ℝ _ _).comp
    (ContinuousLinearMap.single ℝ (fun _ : Ix A => H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) o)

lemma lb_sum_inj (n : ℕ) (a : Ix A → H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) (o : Ix A) :
    lbPrj δ h0 hmono n o (∑ o', lbInj δ h0 hmono n o' (a o')) = a o := by
  rw [map_sum]
  have e : ∀ o', lbPrj δ h0 hmono n o (lbInj δ h0 hmono n o' (a o')) =
      Pi.single (M := fun _ : Ix A => H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) o' (a o') o :=
    fun _ => rfl
  simp only [e, Pi.single_apply]
  rw [Finset.sum_eq_single o (fun b _ hb => by rw [if_neg (Ne.symm hb)])
    (fun h => absurd (Finset.mem_univ o) h), if_pos rfl]

lemma val_lbPrj_toBase (n : ℕ) (ξ : (fibreBlocks A δ h0 hmono) n) (o : Ix A) :
    H.val (lbPrj δ h0 hmono 0 o ((fibreBlocks A δ h0 hmono).toBase n ξ)) =
      H.val (lbPrj δ h0 hmono n o ξ) :=
  val_fibre_toBase n ξ o

/-- `H^{3+n,δ_n} · H^{3+n,δ_{n+1}} ⊂ H^{3+n,δ_{n+1}}`. -/
def lbMulS (n : ℕ) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ]
    H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) →L[ℝ]
      H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  (ContinuousLinearMap.compL ℝ _ _ _ (inclH (Neck.δ_nonneg δ h0 hmono (n + 1))
    (add_nonneg (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono (n + 1))) le_rfl
    (le_add_of_nonneg_left (Neck.δ_nonneg δ h0 hmono n)))).comp
      (SobAlg.mulL (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 2 + (n + 1))
        (by omega : 2 + (n + 1) ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
        (Neck.δ_nonneg δ h0 hmono (n + 1)))

lemma val_lbMulS (n : ℕ) (a : H (3 + n) (Neck.δ_nonneg δ h0 hmono n))
    (b : H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))) :
    (H.val (lbMulS δ h0 hmono n a b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val a x * H.val b x :=
  SobAlg.val_mulH (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 2 + (n + 1))
    (by omega : 2 + (n + 1) ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (Neck.δ_nonneg δ h0 hmono (n + 1)) a b

variable (c : LbCoef A (Fin (Module.finrank ℝ E2) × Fin (Module.finrank ℝ E2)))

/-- **The multiplier on level `n`**: `ξ ↦ ξ + ∑ c(χ p, rec v) ξ`. -/
def lbFB (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  ContinuousLinearMap.id ℝ _ + ∑ o : Ix A, ∑ k' : Fin (Module.finrank ℝ E2),
    (lbInj δ h0 hmono n o).comp ((ncBlock_mulL δ h0 hmono n
      (lbComp hA G δ h0 hmono c n v o.1 (o.2.2, k'))).comp (lbPrj δ h0 hmono n (o.1, o.2.1, k')))

/-- **The multiplier on level `n + 1`**, for `v` of level `n`. -/
def lbFSB (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono) (n + 1) →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1) :=
  ContinuousLinearMap.id ℝ _ + ∑ o : Ix A, ∑ k' : Fin (Module.finrank ℝ E2),
    (lbInj δ h0 hmono (n + 1) o).comp ((lbMulS δ h0 hmono n
      (lbComp hA G δ h0 hmono c n v o.1 (o.2.2, k'))).comp
        (lbPrj δ h0 hmono (n + 1) (o.1, o.2.1, k')))

theorem contDiff_lbFB (n : ℕ) : ContDiff ℝ ∞ (lbFB hA G δ h0 hmono c n) :=
  contDiff_const.add (ContDiff.sum fun o _ => ContDiff.sum fun k' _ =>
    contDiff_const.clm_comp (((ncBlock_mulL δ h0 hmono n).contDiff.comp
      (contDiff_lbComp hA G δ h0 hmono c n o.1 (o.2.2, k'))).clm_comp contDiff_const))

theorem contDiff_lbFSB (n : ℕ) : ContDiff ℝ ∞ (lbFSB hA G δ h0 hmono c n) :=
  contDiff_const.add (ContDiff.sum fun o _ => ContDiff.sum fun k' _ =>
    contDiff_const.clm_comp (((lbMulS δ h0 hmono n).contDiff.comp
      (contDiff_lbComp hA G δ h0 hmono c n o.1 (o.2.2, k'))).clm_comp contDiff_const))

lemma lbFB_fst (n : ℕ) (v : (blocks A δ h0 hmono) n) (ξ : (fibreBlocks A δ h0 hmono) n)
    (o : Ix A) : lbPrj δ h0 hmono n o (lbFB hA G δ h0 hmono c n v ξ) =
      lbPrj δ h0 hmono n o ξ + ∑ k' : Fin (Module.finrank ℝ E2),
        ncBlock_mulL δ h0 hmono n (lbComp hA G δ h0 hmono c n v o.1 (o.2.2, k'))
          (lbPrj δ h0 hmono n (o.1, o.2.1, k') ξ) := by
  have e : (∑ o' : Ix A, ∑ k' : Fin (Module.finrank ℝ E2),
      (lbInj δ h0 hmono n o').comp ((ncBlock_mulL δ h0 hmono n
        (lbComp hA G δ h0 hmono c n v o'.1 (o'.2.2, k'))).comp
          (lbPrj δ h0 hmono n (o'.1, o'.2.1, k')))) ξ =
      ∑ o' : Ix A, lbInj δ h0 hmono n o' (∑ k' : Fin (Module.finrank ℝ E2),
        ncBlock_mulL δ h0 hmono n (lbComp hA G δ h0 hmono c n v o'.1 (o'.2.2, k'))
          (lbPrj δ h0 hmono n (o'.1, o'.2.1, k') ξ)) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      map_sum]
  rw [lbFB, add_apply, ContinuousLinearMap.id_apply, e, map_add,
    lb_sum_inj]

lemma lbFSB_fst (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (ξ : (fibreBlocks A δ h0 hmono) (n + 1)) (o : Ix A) :
    lbPrj δ h0 hmono (n + 1) o (lbFSB hA G δ h0 hmono c n v ξ) =
      lbPrj δ h0 hmono (n + 1) o ξ + ∑ k' : Fin (Module.finrank ℝ E2),
        lbMulS δ h0 hmono n (lbComp hA G δ h0 hmono c n v o.1 (o.2.2, k'))
          (lbPrj δ h0 hmono (n + 1) (o.1, o.2.1, k') ξ) := by
  have e : (∑ o' : Ix A, ∑ k' : Fin (Module.finrank ℝ E2),
      (lbInj δ h0 hmono (n + 1) o').comp ((lbMulS δ h0 hmono n
        (lbComp hA G δ h0 hmono c n v o'.1 (o'.2.2, k'))).comp
          (lbPrj δ h0 hmono (n + 1) (o'.1, o'.2.1, k')))) ξ =
      ∑ o' : Ix A, lbInj δ h0 hmono (n + 1) o' (∑ k' : Fin (Module.finrank ℝ E2),
        lbMulS δ h0 hmono n (lbComp hA G δ h0 hmono c n v o'.1 (o'.2.2, k'))
          (lbPrj δ h0 hmono (n + 1) (o'.1, o'.2.1, k') ξ)) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      map_sum]
  rw [lbFSB, add_apply, ContinuousLinearMap.id_apply, e, map_add,
    lb_sum_inj]

/-- The blocks of the multiplier pointwise. -/
lemma coeFn_lbFB (n : ℕ) (v : (blocks A δ h0 hmono) n) (ξ : (fibreBlocks A δ h0 hmono) n)
    (o : Ix A) :
    (H.val (lbPrj δ h0 hmono n o (lbFB hA G δ h0 hmono c n v ξ)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      H.val (lbPrj δ h0 hmono n o ξ) x + ∑ k' : Fin (Module.finrank ℝ E2),
        c.g o.1 (o.2.2, k') (s2yPt hA G δ h0 hmono n v o.1 x) *
          H.val (lbPrj δ h0 hmono n (o.1, o.2.1, k') ξ) x := by
  rw [lbFB_fst]
  filter_upwards [val_add_ae (lbPrj δ h0 hmono n o ξ) (∑ k' : Fin (Module.finrank ℝ E2),
      ncBlock_mulL δ h0 hmono n (lbComp hA G δ h0 hmono c n v o.1 (o.2.2, k'))
        (lbPrj δ h0 hmono n (o.1, o.2.1, k') ξ)),
    s2_coeFn_sumH fun k' : Fin (Module.finrank ℝ E2) =>
      ncBlock_mulL δ h0 hmono n (lbComp hA G δ h0 hmono c n v o.1 (o.2.2, k'))
        (lbPrj δ h0 hmono n (o.1, o.2.1, k') ξ),
    ae_all_iff.2 fun k' : Fin (Module.finrank ℝ E2) => ncBlock_val_mulL δ h0 hmono n
      (lbComp hA G δ h0 hmono c n v o.1 (o.2.2, k')) (lbPrj δ h0 hmono n (o.1, o.2.1, k') ξ),
    ae_all_iff.2 fun k' : Fin (Module.finrank ℝ E2) =>
      coeFn_lbComp hA G δ h0 hmono c n v o.1 (o.2.2, k')] with x h1 h2 h3 h4
  rw [h1, h2]
  congr 1
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [h3 k', h4 k']

lemma coeFn_lbFSB (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (ξ : (fibreBlocks A δ h0 hmono) (n + 1)) (o : Ix A) :
    (H.val (lbPrj δ h0 hmono (n + 1) o (lbFSB hA G δ h0 hmono c n v ξ)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => H.val (lbPrj δ h0 hmono (n + 1) o ξ) x + ∑ k' : Fin (Module.finrank ℝ E2),
        c.g o.1 (o.2.2, k') (s2yPt hA G δ h0 hmono n v o.1 x) *
          H.val (lbPrj δ h0 hmono (n + 1) (o.1, o.2.1, k') ξ) x := by
  rw [lbFSB_fst]
  filter_upwards [val_add_ae (lbPrj δ h0 hmono (n + 1) o ξ) (∑ k' : Fin (Module.finrank ℝ E2),
      lbMulS δ h0 hmono n (lbComp hA G δ h0 hmono c n v o.1 (o.2.2, k'))
        (lbPrj δ h0 hmono (n + 1) (o.1, o.2.1, k') ξ)),
    s2_coeFn_sumH fun k' : Fin (Module.finrank ℝ E2) =>
      lbMulS δ h0 hmono n (lbComp hA G δ h0 hmono c n v o.1 (o.2.2, k'))
        (lbPrj δ h0 hmono (n + 1) (o.1, o.2.1, k') ξ),
    ae_all_iff.2 fun k' : Fin (Module.finrank ℝ E2) => val_lbMulS δ h0 hmono n
      (lbComp hA G δ h0 hmono c n v o.1 (o.2.2, k'))
        (lbPrj δ h0 hmono (n + 1) (o.1, o.2.1, k') ξ),
    ae_all_iff.2 fun k' : Fin (Module.finrank ℝ E2) =>
      coeFn_lbComp hA G δ h0 hmono c n v o.1 (o.2.2, k')] with x h1 h2 h3 h4
  rw [h1, h2]
  congr 1
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [h3 k', h4 k']

lemma lb_fibre_ext {w w' : (fibreBlocks A δ h0 hmono) 0}
    (h : ∀ o, (H.val (lbPrj δ h0 hmono 0 o w) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      H.val (lbPrj δ h0 hmono 0 o w')) : w = w' := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  exact Prod.ext (funext fun o => H_ext_ae (h o)) (funext fun jk => isEmptyElim jk.1)

/-- **The multiplier commutes with the inclusions.** -/
theorem toBase_lbFB (n : ℕ) (v : (blocks A δ h0 hmono) n) (ξ : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (lbFB hA G δ h0 hmono c n v ξ) =
      lbFB hA G δ h0 hmono c 0 ((blocks A δ h0 hmono).toBase n v)
        ((fibreBlocks A δ h0 hmono).toBase n ξ) := by
  refine lb_fibre_ext δ h0 hmono fun o => ?_
  rw [val_lbPrj_toBase]
  refine (coeFn_lbFB hA G δ h0 hmono c n v ξ o).trans (EventuallyEq.trans
    (Eventually.of_forall fun x => ?_) (coeFn_lbFB hA G δ h0 hmono c 0
      ((blocks A δ h0 hmono).toBase n v) ((fibreBlocks A δ h0 hmono).toBase n ξ) o).symm)
  simp only [s2yPt, val_recOp_toBase n v, val_lbPrj_toBase]

theorem toBase_lbFSB (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (ξ : (fibreBlocks A δ h0 hmono) (n + 1)) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (lbFSB hA G δ h0 hmono c n v ξ) =
      lbFB hA G δ h0 hmono c 0 ((blocks A δ h0 hmono).toBase n v)
        ((fibreBlocks A δ h0 hmono).toBase (n + 1) ξ) := by
  refine lb_fibre_ext δ h0 hmono fun o => ?_
  rw [val_lbPrj_toBase]
  refine (coeFn_lbFSB hA G δ h0 hmono c n v ξ o).trans (EventuallyEq.trans
    (Eventually.of_forall fun x => ?_) (coeFn_lbFB hA G δ h0 hmono c 0
      ((blocks A δ h0 hmono).toBase n v) ((fibreBlocks A δ h0 hmono).toBase (n + 1) ξ) o).symm)
  simp only [s2yPt, val_recOp_toBase n v, val_lbPrj_toBase]

end Fib

end GWMemoir
