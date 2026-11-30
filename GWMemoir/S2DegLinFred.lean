import GWMemoir.S2DegLinRep

/-!
# Proposition 4.23 (1) at `η = 0` at a smooth centre: index `2 + 2k`; at `u_d`, `2 + 4d`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 4.6 (p. 101) on `sphere3`, `J = jStd`.  At a smooth centre `u` with
`P_k = P₂ ∘ u`, the difference `S = D f_u(0) − D_Z` (`GWMemoir.S2DegLin.s2DfB`) maps level `m`
into level `m + 1`, so it is an sc⁺-operator (`s2DfSc`), and `D f_u(0) = D_Z + S`
(`s2DF_eq_add`).  Hence:

* **`prop_4_23_1_s2F_zero`**: the linearization of `f_u` at `0` is sc-Fredholm of index `2 + 2k`
  (`0 < δ₀`);
* **`s2DF_powS_eq_add`**, **`s2LinOp_powS_eq`**: at `u_d(z) = z^d`, `D f_{u_d}(0)` is an
  operator of `GWMemoir.S2Deg.powCR` plus an sc⁺-operator;
* **`prop_4_23_1_powS_zero`**: at the degree-`d` centre `u_d(z) = z^d` (`d ≥ 1`), index
  `2 + 4d = 2 + 2 c₁(u_d*TS²)`; `0` is a zero of `f_{u_d}` (`s2F_powS_zero`);
* **`prop_4_23_1_powS_zero_witness`**: for every `d ≥ 1` an atlas of `u_d` with discs in the
  charts and glue data exist, so the statement is not vacuous.

At `u = id` this is `GWMemoir.S2LevIdx`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

section Fred

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))
  {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀) (hZa : IsAntiZ (jC2.J 0) Z₀)

include hk hZa in
/-- `S v` lies in the fibre for `v` in the section space. -/
lemma s2DfB_mem (w : (s2SecSc hu hA δ h0 hmono) 0) :
    s2DfB hu hA G δ h0 hmono hZ w.1 ∈ fibreSpace jStd A δ h0 hmono := by
  have h := s2DF_eq_s2CR_add hu hA G δ h0 hmono hk hZ hZa w
  have e : s2DfB hu hA G δ h0 hmono hZ w.1 =
      (s2DF jStd hu hA G δ h0 hmono w).1 -
        (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 w).1 := by
    rw [h]; abel
  rw [e]
  exact sub_mem (s2DL_mem_fibreSpace jStd hu hA G δ h0 hmono w)
    (S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 w).2

include hk hZa in
/-- `S` on level `m`, into level `m + 1` of the fibre. -/
def s2DfLvl (m : ℕ) :
    (s2SecSc hu hA δ h0 hmono) m →L[ℝ] (s2FibSc jStd hu hA δ h0 hmono) (m + 1) :=
  ((s2DfL hu hA G δ h0 hmono hZ m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) (m + 1))
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1) (s2DfL hu hA G δ h0 hmono hZ m x.1) ∈
        fibreSpace jStd A δ h0 hmono
      rw [toBase_s2DfL, ← s2Sec_coe_toBase hu hA δ h0 hmono m x]
      exact s2DfB_mem hu hA G δ h0 hmono hk hZ hZa _

lemma toBase_s2DfLvl (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m) :
    (fibreBlocks A δ h0 hmono).toBase (m + 1) (s2DfLvl hu hA G δ h0 hmono hk hZ hZa m x).1 =
      s2DfB hu hA G δ h0 hmono hZ ((blocks A δ h0 hmono).toBase m x.1) :=
  toBase_s2DfL hu hA G δ h0 hmono hZ m x.1

/-- **`S = D f_u(0) − D_Z` is an sc⁺-operator.** -/
def s2DfSc : ScPlus (s2SecSc hu hA δ h0 hmono) (s2FibSc jStd hu hA δ h0 hmono) where
  lvl m := s2DfLvl hu hA G δ h0 hmono hk hZ hZa m
  incl_comm m x := (s2FibSc jStd hu hA δ h0 hmono).toBase_injective (m + 1) (Subtype.ext (by
    rw [s2Fib_coe_toBase, s2Fib_coe_toBase]
    change (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1)
        (s2DfLvl hu hA G δ h0 hmono hk hZ hZa (m + 1) x).1 =
      (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (s2DfLvl hu hA G δ h0 hmono hk hZ hZa m ((s2SecSc hu hA δ h0 hmono).incl m x)).1
    rw [toBase_s2DfLvl, toBase_s2DfLvl]
    rfl))

lemma s2DfSc_zero_val (v : (s2SecSc hu hA δ h0 hmono) 0) :
    ((s2DfSc hu hA G δ h0 hmono hk hZ hZa).toScOperator 0 v).1 =
      s2DfB hu hA G δ h0 hmono hZ v.1 := rfl

/-- **`D f_u(0) = D_Z + S`** on level `0`. -/
theorem s2DF_eq_add (v : (s2SecSc hu hA δ h0 hmono) 0) :
    s2DF jStd hu hA G δ h0 hmono v =
      S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa 0 v +
        (s2DfSc hu hA G δ h0 hmono hk hZ hZa).toScOperator 0 v :=
  Subtype.ext (s2DF_eq_s2CR_add hu hA G δ h0 hmono hk hZ hZa v)

/-- **The linearization of `f_u` at `0` is `D_Z + S`** as sc-operators. -/
theorem s2LinOp_eq :
    s2LinOp hu hA G δ h0 hmono = S2Deg.degCR hu hA G δ h0 hmono hk hZ hZa +
      (s2DfSc hu hA G δ h0 hmono hk hZ hZa).toScOperator :=
  ScOperator.ext_base (ContinuousLinearMap.ext fun v => by
    rw [derivOpAt_s2F_zero]; exact s2DF_eq_add hu hA G δ h0 hmono hk hZ hZa v)

include hk in
/-- **Proposition 4.23 (1) at `η = 0`, p. 118, at a smooth centre**: if `P_k = P₂ ∘ u` and
`0 < δ₀`, the linearization operator of `f_u` at `0` is sc-Fredholm of index `2 + 2k`. -/
theorem prop_4_23_1_s2F_zero (hδ : 0 < δ 0) :
    IsScFredholm (s2LinOp hu hA G δ h0 hmono) ∧
      scIndex (s2LinOp hu hA G δ h0 hmono) = 2 + 2 * k :=
  s2_index_of_scPlus hu hA G δ h0 hmono hk (iok_isDiscSmooth_Z jC2 (isHoloProj_projK k))
    (iok_isAntiZ_Z jC2 (isHoloProj_projK k)) hδ
    (s2DfSc hu hA G δ h0 hmono hk (iok_isDiscSmooth_Z jC2 (isHoloProj_projK k))
      (iok_isAntiZ_Z jC2 (isHoloProj_projK k)))
    (s2DF_eq_add hu hA G δ h0 hmono hk _ _)

include hk in
/-- **Proposition 4.23 (1) at `η = 0` in the form of the memoir's statement**: for every proof
that `0` is a smooth point of the domain, `derivOpAt` at `0` is sc-Fredholm of index `2 + 2k`. -/
theorem prop_4_23_1_s2F_zero' (hδ : 0 < δ 0)
    (hx : (0 : (s2SecSc hu hA δ h0 hmono) 1) ∈ (s2SecSc hu hA δ h0 hmono).lvlSet univ 1)
    (hs : (0 : (s2SecSc hu hA δ h0 hmono) 1) ∈ (s2SecSc hu hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_s2F jStd hu hA G δ h0 hmono) hx hs) ∧
      scIndex (derivOpAt (isScSmooth_s2F jStd hu hA G δ h0 hmono) hx hs) = 2 + 2 * k :=
  prop_4_23_1_s2F_zero hu hA G δ h0 hmono hk hδ

end Fred

section Pow

variable {d : ℕ} (hd : d ≠ 0) {A : SectionAtlas (E := E2) sphere3 (S2Deg.powS d)}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **`0` is a zero of `f_{u_d}`**: `u_d` is holomorphic. -/
theorem s2F_powS_zero : s2F jStd (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono 0 = 0 :=
  s2F_zero (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono (S2Deg.dbar_powS d hd)

variable {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀)
  (hZa : IsAntiZ (jC2.J 0) Z₀) in
/-- **`D f_{u_d}(0) = D_Z + S` on level `0`**, `D_Z` the operator `GWMemoir.S2Deg.powCR` of
`O(2d) = u_d*TS²` and `S` an sc⁺-operator. -/
theorem s2DF_powS_eq_add (v : (s2SecSc (S2Deg.contMDiff_powS d hd) hA δ h0 hmono) 0) :
    s2DF jStd (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono v =
      S2Deg.powCR hd hA G δ h0 hmono hZ hZa 0 v +
        (s2DfSc (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono (S2Deg.projK_powS d hd) hZ
          hZa).toScOperator 0 v :=
  s2DF_eq_add _ hA G δ h0 hmono _ hZ hZa v

variable {Z₀ : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z₀)
  (hZa : IsAntiZ (jC2.J 0) Z₀) in
/-- **The linearization of `f_{u_d}` at `0` is `D_Z + S`** as sc-operators: an operator of
`GWMemoir.S2Deg.powCR` plus an sc⁺-operator. -/
theorem s2LinOp_powS_eq :
    s2LinOp (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono =
      S2Deg.powCR hd hA G δ h0 hmono hZ hZa +
        (s2DfSc (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono (S2Deg.projK_powS d hd) hZ
          hZa).toScOperator :=
  s2LinOp_eq _ hA G δ h0 hmono _ hZ hZa

/-- **Proposition 4.23 (1) at the zero `η = 0` of `f_{u_d}`, p. 118**: for `0 < δ₀`, the
linearization operator of `f_{u_d}` at `0` is sc-Fredholm of index `2 + 4d`
(Theorem 4.6: `n = 1`, `g = 0`, `c₁(u_d*TS²) = 2d`). -/
theorem prop_4_23_1_powS_zero (hδ : 0 < δ 0) :
    IsScFredholm (s2LinOp (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono) ∧
      scIndex (s2LinOp (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono) = 2 + 4 * d := by
  obtain ⟨h1, h2⟩ := prop_4_23_1_s2F_zero (S2Deg.contMDiff_powS d hd) hA G δ h0 hmono
    (S2Deg.projK_powS d hd) hδ
  refine ⟨h1, h2.trans ?_⟩
  push_cast
  ring

/-- **The statement is not vacuous**: for every `d ≥ 1` there are an atlas of `u_d` with discs
in the charts and glue data, and with `δ_n = n + 1`, `0` is a zero of `f_{u_d}` at which the
linearization is sc-Fredholm of index `2 + 4d`. -/
theorem prop_4_23_1_powS_zero_witness (d : ℕ) (hd : d ≠ 0) :
    ∃ (A : SectionAtlas (E := E2) sphere3 (S2Deg.powS d)) (hA : DiscsInCharts A)
      (G : GlueData A),
      s2F jStd (S2Deg.contMDiff_powS d hd) hA G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
          (fun a b h => by simpa using h) 0 = 0 ∧
        IsScFredholm (s2LinOp (S2Deg.contMDiff_powS d hd) hA G (fun n : ℕ => (n : ℝ) + 1)
          (by norm_num) (fun a b h => by simpa using h)) ∧
        scIndex (s2LinOp (S2Deg.contMDiff_powS d hd) hA G (fun n : ℕ => (n : ℝ) + 1)
          (by norm_num) (fun a b h => by simpa using h)) = 2 + 4 * d := by
  obtain ⟨A, hA⟩ := S2Deg.exists_powAtlas hd
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨A, hA, G, s2F_powS_zero hd hA G _ _ _,
    prop_4_23_1_powS_zero hd hA G _ _ _ (by norm_num)⟩

end Pow

end S2DegLin

end GWMemoir
