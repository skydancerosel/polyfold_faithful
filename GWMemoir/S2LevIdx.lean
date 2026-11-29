import GWMemoir.S2LevRep

/-!
# Proposition 4.23 (1) at `η = 0`: `D f_u(0)` is sc-Fredholm of index `6`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 4.6 (p. 101) at the point `η = 0` of `f_u` (`GWMemoir.s2F`, (4.2),
p. 102), `u = id` on `sphere3`, `J = jStd`.

* `s2DfSc hZ hZa`: the difference `S = D f_u(0) − D_Z` as an sc⁺-operator (level `m` of the
  sections to level `m + 1` of the fibre, `GWMemoir.s2DfL`);
* `s2DF_eq_add`: `D f_u(0) = D_Z + S` on level `0`;
* **`prop_4_23_1_s2F_zero`**: for every admissible `Z`, and in particular without any
  hypothesis beyond `0 < δ₀`, the linearization operator of Proposition 4.23 at `η = 0` is
  sc-Fredholm of index `6 = 2 + 2 c₁(TS²)`;
* `prop_4_23_1_s2F_zero_witness`: an atlas and glue data exist (`δ_n = n + 1`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀) (hZa : IsAntiZ (jC2.J 0) Z₀)

include hZa in
/-- `S v` lies in the fibre for `v` in the section space. -/
lemma s2DfB_mem (w : (s2SecSc hA δ h0 hmono) 0) :
    s2DfB hA G δ h0 hmono hZ w.1 ∈ fibreSpace jStd A δ h0 hmono := by
  have h := s2DF_eq_s2CR_add hA G δ h0 hmono hZ hZa w
  have e : s2DfB hA G δ h0 hmono hZ w.1 =
      (s2DF jStd hA G δ h0 hmono w).1 - (s2CR hA G δ h0 hmono hZ hZa 0 w).1 := by
    rw [h]; abel
  have h2 : (s2CR hA G δ h0 hmono hZ hZa 0 w).1 ∈ fibreSpace jStd A δ h0 hmono := by
    exact (s2CR hA G δ h0 hmono hZ hZa 0 w).2
  rw [e]
  exact sub_mem (s2DL_mem_fibreSpace jStd hA G δ h0 hmono w) h2

include hZa in
/-- `S` on level `m`, into level `m + 1` of the fibre. -/
def s2DfLvl (m : ℕ) : (s2SecSc hA δ h0 hmono) m →L[ℝ] (s2FibSc jStd hA δ h0 hmono) (m + 1) :=
  ((s2DfL hA G δ h0 hmono hZ m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) (m + 1))
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1) (s2DfL hA G δ h0 hmono hZ m x.1) ∈
        fibreSpace jStd A δ h0 hmono
      rw [toBase_s2DfL, ← s2Sec_coe_toBase hA δ h0 hmono m x]
      exact s2DfB_mem hA G δ h0 hmono hZ hZa _

lemma toBase_s2DfLvl (m : ℕ) (x : (s2SecSc hA δ h0 hmono) m) :
    (fibreBlocks A δ h0 hmono).toBase (m + 1) (s2DfLvl hA G δ h0 hmono hZ hZa m x).1 =
      s2DfB hA G δ h0 hmono hZ ((blocks A δ h0 hmono).toBase m x.1) :=
  toBase_s2DfL hA G δ h0 hmono hZ m x.1

/-- **`S = D f_u(0) − D_Z` is an sc⁺-operator.** -/
def s2DfSc : ScPlus (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) where
  lvl m := s2DfLvl hA G δ h0 hmono hZ hZa m
  incl_comm m x := (s2FibSc jStd hA δ h0 hmono).toBase_injective (m + 1) (Subtype.ext (by
    rw [s2Fib_coe_toBase, s2Fib_coe_toBase]
    change (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1)
        (s2DfLvl hA G δ h0 hmono hZ hZa (m + 1) x).1 =
      (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2DfLvl hA G δ h0 hmono hZ hZa m ((s2SecSc hA δ h0 hmono).incl m x)).1
    rw [toBase_s2DfLvl, toBase_s2DfLvl]
    rfl))

lemma s2DfSc_zero_val (v : (s2SecSc hA δ h0 hmono) 0) :
    ((s2DfSc hA G δ h0 hmono hZ hZa).toScOperator 0 v).1 = s2DfB hA G δ h0 hmono hZ v.1 := rfl

/-- **`D f_u(0) = D_Z + S`** on level `0`. -/
theorem s2DF_eq_add (v : (s2SecSc hA δ h0 hmono) 0) :
    s2DF jStd hA G δ h0 hmono v =
      s2CR hA G δ h0 hmono hZ hZa 0 v + (s2DfSc hA G δ h0 hmono hZ hZa).toScOperator 0 v :=
  Subtype.ext (s2DF_eq_s2CR_add hA G δ h0 hmono hZ hZa v)

/-- **Proposition 4.23 (1) at `η = 0`, p. 118**: for `0 < δ₀`, the linearization operator of
`f_u` at `0` is sc-Fredholm of index `6`. -/
theorem prop_4_23_1_s2F_zero (hδ : 0 < δ 0) :
    IsScFredholm (s2LinOp hA G δ h0 hmono) ∧ scIndex (s2LinOp hA G δ h0 hmono) = 6 :=
  s2_index_of_scPlus hA G δ h0 hmono (iok_isDiscSmooth_Z jC2 (isHoloProj_projK 2))
    (iok_isAntiZ_Z jC2 (isHoloProj_projK 2)) hδ
    (s2DfSc hA G δ h0 hmono (iok_isDiscSmooth_Z jC2 (isHoloProj_projK 2))
      (iok_isAntiZ_Z jC2 (isHoloProj_projK 2)))
    (s2DF_eq_add hA G δ h0 hmono _ _)

/-- **Proposition 4.23 (1) at `η = 0` in the form of the memoir's statement**: for every proof
that `0` is a smooth point of the domain, `derivOpAt` at `0` is sc-Fredholm of index `6`. -/
theorem prop_4_23_1_s2F_zero' (hδ : 0 < δ 0)
    (hx : (0 : (s2SecSc hA δ h0 hmono) 1) ∈ (s2SecSc hA δ h0 hmono).lvlSet univ 1)
    (hs : (0 : (s2SecSc hA δ h0 hmono) 1) ∈ (s2SecSc hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_s2F jStd hA G δ h0 hmono) hx hs) ∧
      scIndex (derivOpAt (isScSmooth_s2F jStd hA G δ h0 hmono) hx hs) = 6 :=
  prop_4_23_1_s2F_zero hA G δ h0 hmono hδ

/-- **The statement is not vacuous**: an atlas with discs in the charts and glue data exist, and
with `δ_n = n + 1` the linearization at `0` is sc-Fredholm of index `6`. -/
theorem prop_4_23_1_s2F_zero_witness :
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A) (G : GlueData A),
      IsScFredholm (s2LinOp hA G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h)) ∧
      scIndex (s2LinOp hA G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h)) = 6 := by
  obtain ⟨A, hA⟩ := ncM_discsInCharts_atlas
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨A, hA, G, prop_4_23_1_s2F_zero hA G _ _ _ (by norm_num)⟩

end GWMemoir
