import GWMemoir.P1GlGl10

/-!
# The change of centre as an sc-smooth map of the section spaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the section
spaces `H^{3,δ₀}(S², u*TS²)` and the change of atlas), Proposition 4.12 and Theorem 5.7
(pp. 107, 164–169) and Lemmas 3.14–3.17 (pp. 72–75), for genus `0`, three marked points and
`Q = S²` with the radial local addition; continued from `GWMemoir.P1GlGl10`.

## The block map with a change of weight

`p1g10SB g n` is the block map `p1g9SB` of `GWMemoir.P1GlGl9` with the cut-off `β` taken into
the weight `δ'_n` (`p1g10Cut`, a `ChartChange.op` of the identity chart change); `C^∞`
(`contDiff_p1g10SB`), compatible with the inclusions (`toBase_p1g10SB`), and it represents the
change of centre (**`p1g10SB_isRep`**).

## The map between two centres

For centres `C`, `C'` and a margin `m > 0`:

* `p1g10A C C'`: an atlas of `C.u` whose discs lie in the charts for `C.u` and `C'.u`;
* `p1g10T1`, `p1g10T2`: the changes of atlas `C.A → p1g10A` (weight `C.δ`) and
  `p1g10A` (read at `C'.u`) `→ C'.A` (weight `C'.δ`); `p1g10Pr`: the projection onto the section
  space at `C'`;
* `p1g10L n = Pr ∘ T₂ ∘ SB ∘ T₁` on level `n`; `p1g10Fn n`, **`p1g10F C C' hm`** on the section
  spaces;
* **`isScSmooth_p1g10F`**: `p1g10F` is sc-smooth on the whole section space at `C`;
* **`p1g10F_isRep`**: if `x` represents a continuous `η` along `C.u` with
  `⟪u'(y), u(y) + ι η(y)⟫ ≥ m` for all `y`, then `p1g10F x` represents `ex_{u'}⁻¹ ∘ ex(u, η)`,
  and this section is continuous along `C'.u`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The block map with a change of weight -/

section Blk

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ')

/-- Multiplication by the cut-off `β`, from the weight `δ_n` to the weight `δ'_n`. -/
def p1g10Cut (n : ℕ) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ]
    H (3 + n) (Neck.δ_nonneg δ' h0' hmono' n) :=
  idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) contDiff_discCut tsupport_discCut_KP
    (Neck.δ_nonneg δ' h0' hmono' n)

lemma coeFn_p1g10Cut (n : ℕ) (w : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    (H.val (p1g10Cut δ h0 hmono δ' h0' hmono' n w) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => discCut x * H.val w x :=
  ChartChange.coeFn_op (D := idCC) contDiff_discCut tsupport_discCut_KP _ w

/-- **The output blocks of `g`** on level `n`, in the weight `δ'`. -/
def p1g10SB (g : P1g9Coef A.nd) (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ' h0' hmono') n :=
  ((fun ik : SIx A => p1g10Cut δ h0 hmono δ' h0' hmono' n
    (p1g9Comp hu hA G δ h0 hmono g n v ik.1 ik.2)), 0)

lemma contDiff_p1g10SBk (g : P1g9Coef A.nd) (n : ℕ) (ik : SIx A) :
    ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n =>
      p1g10Cut δ h0 hmono δ' h0' hmono' n (p1g9Comp hu hA G δ h0 hmono g n v ik.1 ik.2) :=
  (p1g10Cut δ h0 hmono δ' h0' hmono' n).contDiff.comp
    (contDiff_p1g9Comp hu hA G δ h0 hmono g n ik.1 ik.2)

lemma contDiff_p1g10SB (g : P1g9Coef A.nd) (n : ℕ) :
    ContDiff ℝ ∞ (p1g10SB hu hA G δ h0 hmono δ' h0' hmono' g n) :=
  (contDiff_pi.2 fun ik => contDiff_p1g10SBk hu hA G δ h0 hmono δ' h0' hmono' g n ik).prodMk
    contDiff_const

lemma coeFn_p1g10SB (g : P1g9Coef A.nd) (n : ℕ) (v : (blocks A δ h0 hmono) n) (ik : SIx A) :
    (H.val ((p1g10SB hu hA G δ h0 hmono δ' h0' hmono' g n v).1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => discCut x * g.g ik.1 ik.2 (S2DegLin.s2yPt hu hA G δ h0 hmono n v ik.1 x) := by
  filter_upwards [coeFn_p1g10Cut δ h0 hmono δ' h0' hmono' n
      (p1g9Comp hu hA G δ h0 hmono g n v ik.1 ik.2),
    coeFn_p1g9Comp hu hA G δ h0 hmono g n v ik.1 ik.2] with x h1 h2
  change (H.val (p1g10Cut δ h0 hmono δ' h0' hmono' n
    (p1g9Comp hu hA G δ h0 hmono g n v ik.1 ik.2)) : ℝ × ℝ → ℝ) x = _
  rw [h1, h2]

/-- **The levels of the output blocks agree along the inclusions.** -/
lemma toBase_p1g10SB (g : P1g9Coef A.nd) (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ' h0' hmono').toBase n (p1g10SB hu hA G δ h0 hmono δ' h0' hmono' g n v) =
      p1g10SB hu hA G δ h0 hmono δ' h0' hmono' g 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ' h0' hmono' 0)
  refine (val_blocks_toBase n _ ik).trans (Lp.ext ?_)
  filter_upwards [coeFn_p1g10SB hu hA G δ h0 hmono δ' h0' hmono' g n v ik,
    coeFn_p1g10SB hu hA G δ h0 hmono δ' h0' hmono' g 0 ((blocks A δ h0 hmono).toBase n v) ik]
    with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  simp only [S2DegLin.s2yPt, S2DegLin.val_recOp_toBase n v]

variable {u' : sphere3.S → S2} (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u')
  (hD : DiscsInChartsAt u' A) {m : ℝ} (hm : 0 < m)

/-- **The output blocks represent the change of centre** (in the weight `δ'`): if `v` represents
a continuous `η` along `u` with `⟪u'(y), u(y) + ι η(y)⟫ ≥ m` for all `y`, then
`p1g10SB 0 v` represents `ex_{u'}⁻¹ ∘ ex(u, η)` in `A` read as an atlas of `u'`. -/
theorem p1g10SB_isRep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hin : ∀ y, m ≤ inner ℝ ((u' y : S2) : E3) (((u y : S2) : E3) + incD (u y) (η y))) :
    IsRep (A := reAtlasD u' A hD) (δ := δ') (h0 := h0') (hmono := hmono') (p1g9Sec u u' η)
      (p1g10SB hu hA G δ h0 hmono δ' h0' hmono' (p1g9Coef hu hu' hA hD hm) 0 v) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  filter_upwards [coeFn_p1g10SB hu hA G δ h0 hmono δ' h0' hmono' (p1g9Coef hu hu' hA hD hm) 0 v
      (i, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr i l,
    ae_disc_or_ext] with x h1 h2 h4
  change (H.val ((p1g10SB hu hA G δ h0 hmono δ' h0' hmono' (p1g9Coef hu hu' hA hD hm) 0 v).1
    (i, k)) : ℝ × ℝ → ℝ) x = _
  rw [h1]
  rcases h4 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hy : S2DegLin.s2yPt hu hA G δ h0 hmono 0 v i x =
        Sum.elim (fun j => s2aPt j x) fun l =>
          crd l (tangentCoordChange 𝓘(ℝ, E2) (u (sphere3.discPt (A.center i) (A.ε i) x))
            (u (A.center i)) (u (sphere3.discPt (A.center i) (A.ε i) x))
            (η (sphere3.discPt (A.center i) (A.ε i) x))) := by
      simp only [S2DegLin.s2yPt, h2, chiP_eq_one hxc, one_mul]
    change discCut x * p1g9G u u' (A.center i) (A.ε i) m k _ = _
    rw [hy, p1g9G_eq hm hxc _ (hA i x (closedDisc_sub_KP hxc)) (hD i x (closedDisc_sub_KP hxc))
      (hin _) k]
    rfl
  · have hcl := not_mem_closedDisc_of_extD hxE
    change discCut x * _ = discCut x * _
    rw [discCut_eq_zero hcl, zero_mul, zero_mul]

end Blk

/-! ## 2. The map between two centres -/

section Chg

variable (C C' : P1ggCentre)

/-- **An atlas of `C.u` whose discs lie in the charts for `C.u` and for `C'.u`.** -/
def p1g10A : SectionAtlas (E := E2) sphere3 C.u :=
  (exists_atlas_two C.hu.continuous C'.hu.continuous).choose

lemma p1g10_hA : DiscsInCharts (p1g10A C C') :=
  (exists_atlas_two C.hu.continuous C'.hu.continuous).choose_spec.1

lemma p1g10_hD : DiscsInChartsAt C'.u (p1g10A C C') :=
  (exists_atlas_two C.hu.continuous C'.hu.continuous).choose_spec.2

/-- Gluing data of `p1g10A`. -/
def p1g10G : GlueData (p1g10A C C') :=
  (exists_glueData sphere3_chartsOnto (p1g10A C C') rfl).some

/-- `p1g10A`, read as an atlas of `C'.u`. -/
abbrev p1g10A' : SectionAtlas (E := E2) sphere3 C'.u := reAtlasD C'.u (p1g10A C C') (p1g10_hD C C')

/-- The change of atlas `C.A → p1g10A` (weight `C.δ`). -/
def p1g10T1 : ScOperator (blocks C.A C.δ C.h0 C.hmono) (blocks (p1g10A C C') C.δ C.h0 C.hmono) :=
  (exists_secTransfer rfl sphere3_chartsOnto C.hu (p1g10A C C') C.A (p1g10_hA C C') C.δ C.h0
    C.hmono).choose

lemma p1g10T1_isRep {η : Section E2 sphere3} {v : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hr : IsRep η v) : IsRep (A := p1g10A C C') η (p1g10T1 C C' 0 v) :=
  (exists_secTransfer rfl sphere3_chartsOnto C.hu (p1g10A C C') C.A (p1g10_hA C C') C.δ C.h0
    C.hmono).choose_spec η v hr

/-- The change of atlas `p1g10A' → C'.A` (weight `C'.δ`). -/
def p1g10T2 :
    ScOperator (blocks (p1g10A' C C') C'.δ C'.h0 C'.hmono) (blocks C'.A C'.δ C'.h0 C'.hmono) :=
  (exists_secTransfer rfl sphere3_chartsOnto C'.hu C'.A (p1g10A' C C') C'.hA C'.δ C'.h0
    C'.hmono).choose

lemma p1g10T2_isRep {η : Section E2 sphere3} {v : (blocks (p1g10A' C C') C'.δ C'.h0 C'.hmono) 0}
    (hr : IsRep η v) : IsRep (A := C'.A) η (p1g10T2 C C' 0 v) :=
  (exists_secTransfer rfl sphere3_chartsOnto C'.hu C'.A (p1g10A' C C') C'.hA C'.δ C'.h0
    C'.hmono).choose_spec η v hr

/-- The projection onto the section space at `C'`. -/
def p1g10Pr (n : ℕ) : (blocks C'.A C'.δ C'.h0 C'.hmono) n →L[ℝ] (blocks C'.A C'.δ C'.h0 C'.hmono) n :=
  (exists_secProj rfl sphere3_chartsOnto C'.hu C'.A C'.hA C'.δ C'.h0 C'.hmono).choose n

lemma toBase_p1g10Pr (n : ℕ) (v : (blocks C'.A C'.δ C'.h0 C'.hmono) n) :
    (blocks C'.A C'.δ C'.h0 C'.hmono).toBase n (p1g10Pr C' n v) =
      p1g10Pr C' 0 ((blocks C'.A C'.δ C'.h0 C'.hmono).toBase n v) :=
  (exists_secProj rfl sphere3_chartsOnto C'.hu C'.A C'.hA C'.δ C'.h0 C'.hmono).choose_spec.1 n v

lemma p1g10Pr_mem (w : (blocks C'.A C'.δ C'.h0 C'.hmono) 0) :
    p1g10Pr C' 0 w ∈ sectionSpace C'.A C'.δ C'.h0 C'.hmono :=
  (exists_secProj rfl sphere3_chartsOnto C'.hu C'.A C'.hA C'.δ C'.h0 C'.hmono).choose_spec.2.1 w

lemma p1g10Pr_fix {v : (blocks C'.A C'.δ C'.h0 C'.hmono) 0}
    (hv : v ∈ sectionSpace C'.A C'.δ C'.h0 C'.hmono) : p1g10Pr C' 0 v = v :=
  (exists_secProj rfl sphere3_chartsOnto C'.hu C'.A C'.hA C'.δ C'.h0 C'.hmono).choose_spec.2.2 v hv

variable {m : ℝ} (hm : 0 < m)

/-- The coefficients of the change of centre on `p1g10A`. -/
def p1g10Coef : P1g9Coef (p1g10A C C').nd :=
  p1g9Coef C.hu C'.hu (p1g10_hA C C') (p1g10_hD C C') hm

/-- The block map on level `n`, from `p1g10A` (weight `C.δ`) to `p1g10A'` (weight `C'.δ`). -/
def p1g10SB' (n : ℕ) (v : (blocks (p1g10A C C') C.δ C.h0 C.hmono) n) :
    (blocks (p1g10A' C C') C'.δ C'.h0 C'.hmono) n :=
  p1g10SB C.hu (p1g10_hA C C') (p1g10G C C') C.δ C.h0 C.hmono C'.δ C'.h0 C'.hmono
    (p1g10Coef C C' hm) n v

lemma toBase_p1g10SB' (n : ℕ) (v : (blocks (p1g10A C C') C.δ C.h0 C.hmono) n) :
    (blocks (p1g10A' C C') C'.δ C'.h0 C'.hmono).toBase n (p1g10SB' C C' hm n v) =
      p1g10SB' C C' hm 0 ((blocks (p1g10A C C') C.δ C.h0 C.hmono).toBase n v) :=
  toBase_p1g10SB C.hu (p1g10_hA C C') (p1g10G C C') C.δ C.h0 C.hmono C'.δ C'.h0 C'.hmono
    (p1g10Coef C C' hm) n v

lemma contDiff_p1g10SB' (n : ℕ) : ContDiff ℝ ∞ (p1g10SB' C C' hm n) :=
  contDiff_p1g10SB C.hu (p1g10_hA C C') (p1g10G C C') C.δ C.h0 C.hmono C'.δ C'.h0 C'.hmono
    (p1g10Coef C C' hm) n

/-- **The change of centre on level `n` of the blocks**: `Pr ∘ T₂ ∘ SB ∘ T₁`. -/
def p1g10L (n : ℕ) (v : (blocks C.A C.δ C.h0 C.hmono) n) : (blocks C'.A C'.δ C'.h0 C'.hmono) n :=
  p1g10Pr C' n (p1g10T2 C C' n (p1g10SB' C C' hm n (p1g10T1 C C' n v)))

lemma toBase_p1g10L (n : ℕ) (v : (blocks C.A C.δ C.h0 C.hmono) n) :
    (blocks C'.A C'.δ C'.h0 C'.hmono).toBase n (p1g10L C C' hm n v) =
      p1g10L C C' hm 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n v) := by
  rw [p1g10L, toBase_p1g10Pr, ScOperator.toBase_comm, toBase_p1g10SB', ScOperator.toBase_comm]
  rfl

lemma contDiff_p1g10L (n : ℕ) : ContDiff ℝ ∞ (p1g10L C C' hm n) :=
  (p1g10Pr C' n).contDiff.comp ((p1g10T2 C C' n).contDiff.comp
    ((contDiff_p1g10SB' C C' hm n).comp (p1g10T1 C C' n).contDiff))

lemma p1g10L_mem_level (n : ℕ) (v : (blocks C.A C.δ C.h0 C.hmono) n) :
    p1g10L C C' hm n v ∈
      (blocks C'.A C'.δ C'.h0 C'.hmono).levelSub (sectionSpace C'.A C'.δ C'.h0 C'.hmono) n := by
  rw [ScBanach.mem_levelSub, toBase_p1g10L, p1g10L]
  exact p1g10Pr_mem C' _

/-- **The change of centre on level `n` of the section spaces.** -/
def p1g10Fn (n : ℕ) (x : C.W n) : C'.W n :=
  ⟨p1g10L C C' hm n x.1, p1g10L_mem_level C C' hm n x.1⟩

/-- **The change of centre** `H^{3,δ₀}(S², u*TS²) → H^{3,δ'₀}(S², u'*TS²)` with margin `m`. -/
def p1g10F : C.W 0 → C'.W 0 := p1g10Fn C C' hm 0

lemma p1g10F_val (x : C.W 0) : (p1g10F C C' hm x).1 = p1g10L C C' hm 0 x.1 := rfl

lemma toBase_p1g10Fn (n : ℕ) (x : C.W n) :
    C'.W.toBase n (p1g10Fn C C' hm n x) = p1g10F C C' hm (C.W.toBase n x) := by
  apply Subtype.ext
  rw [S2DegLin.s2Sec_coe_toBase]
  change (blocks C'.A C'.δ C'.h0 C'.hmono).toBase n (p1g10L C C' hm n x.1) =
    p1g10L C C' hm 0 (C.W.toBase n x).1
  rw [toBase_p1g10L, S2DegLin.s2Sec_coe_toBase]

theorem contDiff_p1g10Fn (n : ℕ) : ContDiff ℝ ∞ (p1g10Fn C C' hm n) := by
  have : CompleteSpace ((blocks C'.A C'.δ C'.h0 C'.hmono).levelSub
      (sectionSpace C'.A C'.δ C'.h0 C'.hmono) n) :=
    ((blocks C'.A C'.δ C'.h0 C'.hmono).isClosed_levelSub
      (isClosed_sectionSpace C'.A C'.δ C'.h0 C'.hmono) n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((blocks C'.A C'.δ C'.h0 C'.hmono).levelSub (sectionSpace C'.A C'.δ C'.h0 C'.hmono)
      n).subtypeₗᵢ ?_
  exact (contDiff_p1g10L C C' hm n).comp
    ((blocks C.A C.δ C.h0 C.hmono).levelSub (sectionSpace C.A C.δ C.h0 C.hmono) n).subtypeL.contDiff

/-- **The change of centre is sc-smooth** on the whole section space. -/
theorem isScSmooth_p1g10F : IsScSmooth univ (p1g10F C C' hm) := by
  refine ncMap_isScSmooth_of (fun n x => ⟨p1g10Fn C C' hm n x, toBase_p1g10Fn C C' hm n x⟩)
    fun n => ?_
  have e : levelMap (p1g10F C C' hm) n = p1g10Fn C C' hm n :=
    funext fun x => levelMap_eq_of_toBase_eq (toBase_p1g10Fn C C' hm n x)
  rw [e]
  exact contDiff_p1g10Fn C C' hm n

/-- **The change of centre represents `ex_{u'}⁻¹ ∘ ex(u, η)`** when the margin holds. -/
theorem p1g10F_isRep {x : C.W 0} {η : Section E2 sphere3} (hc : IsContSection C.u η)
    (hr : IsRep η x.1)
    (hin : ∀ y, m ≤ inner ℝ ((C'.u y : S2) : E3) (((C.u y : S2) : E3) + incD (C.u y) (η y))) :
    IsContSection (X := sphere3) C'.u (p1g9Sec C.u C'.u η) ∧
      IsRep (A := C'.A) (p1g9Sec C.u C'.u η) (p1g10F C C' hm x).1 := by
  have hh : ∀ y, ncM_localAddition.ex ⟨C.u y, η y⟩ ∈ ncM_hemi (C'.u y) := fun y =>
    p1g9_hemi_of_inner (lt_of_lt_of_le hm (hin y))
  have hc' := p1g10_isCont_chg C.hu.continuous C'.hu.continuous hc hh
  have h1 := p1g10T1_isRep C C' hr
  have h2 : IsRep (A := p1g10A' C C') (p1g9Sec C.u C'.u η)
      (p1g10SB' C C' hm 0 (p1g10T1 C C' 0 x.1)) :=
    p1g10SB_isRep C.hu (p1g10_hA C C') (p1g10G C C') C.δ C.h0 C.hmono C'.δ C'.h0 C'.hmono
      C'.hu (p1g10_hD C C') hm h1 hin
  have h3 := p1g10T2_isRep C C' h2
  have hmem : p1g10T2 C C' 0 (p1g10SB' C C' hm 0 (p1g10T1 C C' 0 x.1)) ∈
      sectionSpace C'.A C'.δ C'.h0 C'.hmono :=
    Submodule.le_topologicalClosure _ ⟨_, hc', fun _ _ hxy => absurd hxy (notMem_empty _), h3⟩
  refine ⟨hc', ?_⟩
  rw [p1g10F_val, p1g10L, p1g10Pr_fix C' hmem]
  exact h3

end Chg

end GWMemoir
