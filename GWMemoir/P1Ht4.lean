import GWMemoir.P1Ht3
import GWMemoir.NTFillDisc

/-!
# The twist term on the tree chart `S² ∪ S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 49–52), Theorem 5.7
(p. 164) and §4.3 (pp. 83–84), for genus `0`, `Q = ℙ¹ = S²`.

Let `C` be a tree chart over `u₀ = (id, e₂)` on `S² ∪ S²` and `A` a smooth family of Möbius maps,
constant near the node.  The term `s_A(η) = Γ(u₀, η)⁻¹ z_A(·, ex(u₀, η))` is zero near the node.  It
is the sum of three terms, each of order zero:
`(1 - χ²) s_A` on the first sphere, from the section cut off near the node; `χ² s_A` on the first
sphere, and `s_A` on the second, both read in `T_{e₂}S²`.  No bound on `η` is needed.

* `p1ht_S_side`: `s_A` on one of the spheres; `p1ht_exists_cut`: a cut-off which is `1` where `A`
  is not constant;
* **`p1ht_exists_term1`**, **`p1ht_exists_term2`**: the parts;
* **`p1ht_exists_twist`**: there is `s : E_c → F_c` which represents `η ↦ s_A(η)`, and which on
  every level is `C^∞` into the next level.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "e2" => (pt 2 : S2)

/-! ## 1. The term on one of the spheres -/

section Point

/-- The derivative on the sphere `b`. -/
lemma p1htD_side (c : twoSpheres.S → p1Conf3) (b : Bool) (y q : S2) :
    p1htD (X := twoSpheres) c (t4kkι b y) q = p1htD (X := sphere3) (c ∘ t4kkι b) y q := by
  cases b
  · exact mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M := S2) (M' := S2) _ y
  · exact mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M := S2) (M' := S2) _ y

lemma p1htZ_side (c : twoSpheres.S → p1Conf3) (b : Bool) (y q : S2) :
    p1htZ twoSpheres c (t4kkι b y) q = p1htZ sphere3 (c ∘ t4kkι b) y q := by
  have hj : twoSpheres.j.J (t4kkι b y) = sphere3.j.J y := by cases b <;> rfl
  change (1 / 2 : ℝ) • (p1htD (X := twoSpheres) c (t4kkι b y) q + (jStd.J q).comp
    ((p1htD (X := twoSpheres) c (t4kkι b y) q).comp (twoSpheres.j.J (t4kkι b y)))) = _
  rw [p1htD_side, hj]
  rfl

/-- **`s_A` on the sphere `b`.** -/
theorem p1ht_S_side (L : LocalAddition E2 S2) (c : twoSpheres.S → p1Conf3) (u : twoSpheres.S → S2)
    (η : Section E2 twoSpheres) (b : Bool) (y : S2) :
    p1htS (X := twoSpheres) L c u η (t4kkι b y) =
      p1htS (X := sphere3) L (c ∘ t4kkι b) (u ∘ t4kkι b) (η ∘ t4kkι b) y :=
  congrArg (fun T : E2 →L[ℝ] E2 =>
    (Ring.inverse (L.transport jStd (u (t4kkι b y)) (η (t4kkι b y)))).comp T)
    (p1htZ_side c b y (L.ex ⟨u (t4kkι b y), η (t4kkι b y)⟩))

/-- `s_c(η)(y)` depends on `η(y)` only. -/
lemma p1htS_congr (L : LocalAddition E2 S2) (c : S2 → p1Conf3) (u : S2 → S2)
    {η η' : Section E2 sphere3} {y : S2} (h : η y = η' y) :
    p1htS (X := sphere3) L c u η y = p1htS (X := sphere3) L c u η' y :=
  congrArg (fun e : E2 => (Ring.inverse (L.transport jStd (u y) e)).comp
    (p1htZ sphere3 c y (L.ex ⟨u y, e⟩))) h

/-- **A cut-off vanishing near `e₂` and equal to `1` where the family is not constant.** -/
theorem p1ht_exists_cut (A : P1hdTw twoSpheres) : ∃ φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯,
    (∀ᶠ y in 𝓝 e2, φ y = 0) ∧
      ∀ y : S2, φ y ≠ 1 → ∀ b, ∃ c₀, ∀ᶠ y' in 𝓝 y, (A.c ∘ t4kkι b) y' = c₀ := by
  obtain ⟨c₀, h⟩ := A.const _ (mem_singleton _ : s(Sum.inl e2, Sum.inr e2) ∈ twoSpheres.nodes)
  have hι : ∀ b, Continuous (t4kkι b) := fun b => by
    cases b
    exacts [continuous_inr, continuous_inl]
  have h1 : ∀ b, ∀ᶠ y in 𝓝 e2, (A.c ∘ t4kkι b) y = c₀ := fun b => by
    have hm : t4kkι b e2 ∈ s((Sum.inl e2 : twoSpheres.S), Sum.inr e2) := by
      cases b
      exacts [Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _]
    exact (hι b).continuousAt.eventually (h _ hm)
  have h2 : ∀ᶠ y in 𝓝 e2, ∀ b, (A.c ∘ t4kkι b) y = c₀ := eventually_all.2 h1
  obtain ⟨V, hV, hVo, hV2⟩ := eventually_nhds_iff.1 h2
  obtain ⟨φ, h0, h1', -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E2) (n := ⊤)
    (isClosed_singleton (x := e2)) hVo.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (singleton_subset_iff.2 hV2))
  refine ⟨φ, by rwa [nhdsSet_singleton] at h0, fun y hy b => ⟨c₀, ?_⟩⟩
  have hyV : y ∈ V := by
    by_contra hc
    exact hy (h1'.self_of_nhdsSet y hc)
  filter_upwards [hVo.mem_nhds hyV] with y' hy'
  exact hV y' hy' b

lemma p1ht_smooth_side (A : P1hdTw twoSpheres) (b : Bool) :
    ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (A.c ∘ t4kkι b) := by
  cases b
  exacts [A.smooth.comp ContMDiff.inr, A.smooth.comp ContMDiff.inl]

end Point

/-! ## 2. Sections along the constant maps `e₂` and `0` -/

section Cst

variable (C : NTChart sphTree2 ntCentre2)

/-- The representatives of sections along the constant maps `e₂ ∈ S²` and `0 ∈ ℝ²` agree. -/
theorem p1ht_cst_isRep {ζ : Section E2 twoSpheres} {v : (blocks C.A C.δ C.h0 C.hmono) 0}
    (h : IsRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ζ : Section E2 sphTree2.X) v) :
    IsRep (A := p1bvA0 C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ζ v := by
  have e1 : ∀ i k, discRep C.A i k (ζ : Section E2 sphTree2.X) = discRep (p1bvA0 C) i k ζ :=
    fun i k => funext fun p => by
      refine congrArg (fun r : E2 => discCut p * crd k r) ?_
      refine (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := e2) (z := e2)
        (mem_extChartAt_source _)).trans ?_
      exact (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (0 : E2)) (z := (0 : E2))
        (mem_extChartAt_source _)).symm
  have e2' : ∀ j k, neckRep C.A j k (ζ : Section E2 sphTree2.X) = neckRep (p1bvA0 C) j k ζ :=
    fun j k => funext fun p => by
      refine congrArg (fun r : E2 => Real.smoothTransition p.1 * (crd k r -
        crd k (ζ (C.A.node j)))) ?_
      refine (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := e2) (z := e2)
        (mem_extChartAt_source _)).trans ?_
      exact (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (0 : E2)) (z := (0 : E2))
        (mem_extChartAt_source _)).symm
  exact ⟨fun i k => (h.1 i k).trans (EventuallyEq.of_eq (e1 i k)),
    fun j k => ⟨(h.2 j k).1, (h.2 j k).2.trans (EventuallyEq.of_eq (e2' j k))⟩⟩

end Cst

/-! ## 3. The parts of the term -/

section Parts

variable (C : NTChart sphTree2 ntCentre2) (A : P1hdTw twoSpheres)

/-- The part `(1 - χ²) s_A` on the first sphere. -/
def p1htT1 (η : Section E2 twoSpheres) : Form E2 twoSpheres :=
  p1bu1Ext true (zwM (fun z => 1 - p1bu1Chi z ^ 2)
    (p1htS (X := sphere3) p1NLoc (A.c ∘ t4kkι true) (p1NFold ∘ t4kkι true) (η ∘ t4kkι true)))

lemma p1ht_u0 : ntCentre2.u 0 = p1NFold ∘ t4kkι true := p1bv_u0

/-- **The part `(1 - χ²) s_A` on the first sphere is of order zero.** -/
theorem p1ht_exists_term1 :
    ∃ s : (blocks C.A C.δ C.h0 C.hmono) 0 → (fibreBlocks C.A C.δ C.h0 C.hmono) 0,
      P1hoLvl (E := blocks C.A C.δ C.h0 C.hmono) (F := fibreBlocks C.A C.δ C.h0 C.hmono) univ s ∧
      ∀ (η : Section E2 twoSpheres) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (η : Section E2 sphTree2.X) v →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (p1htT1 A η : Form E2 sphTree2.X) (s v) := by
  obtain ⟨s, h1, h2⟩ := p1ht_exists_side (ntCentre2.contMDiff_u 0)
    (ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre2 0
      (ntPart_discsInCharts C)) C.δ C.h0 C.hmono (p1ht_smooth_side A true)
  set R := ntFiRB (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre2 0 C.δ C.h0 C.hmono
    (ntFiMul_smooth 0)
  set Q := ntRFB (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre2 0 C.δ C.h0 C.hmono
  refine ⟨fun v => Q 0 (s (R 0 v)), h1.comp_op R Q, fun η v hr => ?_⟩
  have h3 := ntFiRB_rep (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre2 0 C.δ C.h0 C.hmono
    (ntFiMul_smooth 0) (fun _ hb _ hp => ntFiMul_disc hb hp) hr
  have h4 := ntRFB_rep (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre2 0 C.δ C.h0 C.hmono
    (h2 _ _ h3)
  have e : (p1htT1 A η : Form E2 sphTree2.X) = ntExtForm sphTree2 0 (ntCompMulSq sphTree2 0)
      (p1htS (X := sphere3) p1NLoc (A.c ∘ t4kkι true) (ntCentre2.u 0)
        (ntFiSec sphTree2 0 (ntFiMul sphTree2 0) (η : Section E2 sphTree2.X))) := by
    rw [p1bv_extForm, p1htT1]
    refine congrArg (p1bu1Ext true) (funext fun z : S2 => ?_)
    change (1 - p1bu1Chi z ^ 2) • (_ : E2 →L[ℝ] E2) = (1 - p1bu1Chi z ^ 2) • (_ : E2 →L[ℝ] E2)
    by_cases h0 : ntCompMulSq sphTree2 0 (NTSph.comp sphTree2.k 0 z) = 0
    · have h0' : 1 - p1bu1Chi z ^ 2 = 0 := by
        have h := congrArg (fun f : Form E2 twoSpheres => f (Sum.inl z))
          (p1bv_extForm (fun _ => ContinuousLinearMap.id ℝ E2))
        have h' := (ntExtForm_comp (T := sphTree2) 0 (ntCompMulSq sphTree2 0)
          (fun _ => ContinuousLinearMap.id ℝ E2) z).symm.trans h
        rw [h0, zero_smul] at h'
        have h'' : (0 : E2) = (1 - p1bu1Chi z ^ 2) • EuclideanSpace.single 0 1 :=
          congrArg (fun T : E2 →L[ℝ] E2 => T (EuclideanSpace.single 0 1)) h'
        have h5 := congrArg (fun x : E2 => x 0) h''
        simpa using h5.symm
      rw [h0', zero_smul, zero_smul]
    · refine congrArg (fun T : E2 →L[ℝ] E2 => (1 - p1bu1Chi z ^ 2) • T) ?_
      rw [p1ht_u0]
      refine p1htS_congr _ _ _ ?_
      have h5 : ntFiMul sphTree2 0 (NTSph.comp sphTree2.k 0 z) = 1 :=
        (ntFiMul_comp 0 z).trans (ntFiMul_eventually_one h0).self_of_nhds
      change η (Sum.inl z) = ntFiMul sphTree2 0 (NTSph.comp sphTree2.k 0 z) • η (Sum.inl z)
      rw [h5, one_smul]
  rw [e]
  exact h4

/-- The cut-offs on the two spheres: `χ²` on the first, `1` on the second. -/
def p1htK : Bool → S2 → ℝ
  | true => fun y => p1bu1Chi y ^ 2
  | false => fun _ => 1

lemma p1htK_smooth (b : Bool) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1htK b) := by
  cases b
  · exact contMDiff_const
  · exact (contMDiff_p1nsCut _ _).pow 2

lemma p1htK_supp (b : Bool) : ∀ y ∈ tsupport (p1htK b),
    (p1NFold ∘ t4kkι b) y ∈ (extChartAt 𝓘(ℝ, E2) e2).source := by
  cases b
  · exact fun y _ => mem_extChartAt_source _
  · intro y hy
    refine p1ns_mem_source_pt2 ?_
    have hcl : IsClosed {y : S2 | 21 / 25 ≤ p1nsHt y} :=
      isClosed_le continuous_const contMDiff_p1nsHt.continuous
    have hsub : tsupport (p1htK true) ⊆ {y : S2 | 21 / 25 ≤ p1nsHt y} :=
      closure_minimal (fun y hy => (p1bu1Chi_ht fun h => hy (by
        change p1bu1Chi y ^ 2 = 0
        rw [h]; norm_num)).le) hcl
    have h := hsub hy
    change -1 < p1nsHt y
    have h' : 21 / 25 ≤ p1nsHt y := h
    linarith

/-- The part `κ s_A` on the sphere `b`. -/
def p1htT2 (b : Bool) (η : Section E2 twoSpheres) : Form E2 twoSpheres :=
  p1bu1Ext b (zwM (p1htK b)
    (p1htS (X := sphere3) p1NLoc (A.c ∘ t4kkι b) (p1NFold ∘ t4kkι b) (η ∘ t4kkι b)))

/-- The section `χ₃ Γ η` read on the sphere `b`. -/
lemma p1ht_down_side (η : Section E2 twoSpheres) (b : Bool) (y : S2) (hy : p1htK b y ≠ 0) :
    ntDown ntCentre2 (p1bvCut (19 / 25) (39 / 50)) (η : Section E2 sphTree2.X) (t4kkι b y) =
      tangentCoordChange 𝓘(ℝ, E2) ((p1NFold ∘ t4kkι b) y) e2 ((p1NFold ∘ t4kkι b) y)
        (η (t4kkι b y)) := by
  cases b
  · change (1 : ℝ) • tangentCoordChange 𝓘(ℝ, E2) (ntCentre2.fold (Sum.inr y)) e2
      (ntCentre2.fold (Sum.inr y)) (η (Sum.inr y)) = _
    rw [one_smul, ntg4_fold_inr]
    rfl
  · have h : p1bu1Chi y ≠ 0 := fun h => hy (by
      change p1bu1Chi y ^ 2 = 0
      rw [h]; norm_num)
    change p1bu1Chi3 y • tangentCoordChange 𝓘(ℝ, E2) (ntCentre2.fold (Sum.inl y)) e2
      (ntCentre2.fold (Sum.inl y)) (η (Sum.inl y)) = _
    rw [p1bu1Chi3_eq h, one_smul, ntg4_fold_inl]
    rfl

/-- `U` undoes the change to `T_{e₂}S²`. -/
lemma p1ht_up_side (b : Bool) (y : S2) (T : E2 →L[ℝ] E2) (ν : Form E2 sphere3)
    (hν : ν y = p1htK b y • (tangentCoordChange 𝓘(ℝ, E2) ((p1NFold ∘ t4kkι b) y) e2
      ((p1NFold ∘ t4kkι b) y)).comp T) :
    p1bvUf (p1bu1Ext b ν) (t4kkι b y) = p1htK b y • T := by
  cases b
  · change ν y = _
    rw [hν]
    refine congrArg (fun T : E2 →L[ℝ] E2 => p1htK false y • T) (ContinuousLinearMap.ext fun v => ?_)
    exact tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := e2) (z := e2) (mem_extChartAt_source _)
  · change p1bu1Chi3 y • (tangentCoordChange 𝓘(ℝ, E2) e2 y y).comp (ν y) = _
    rw [hν]
    by_cases h : p1htK true y = 0
    · rw [h, zero_smul, zero_smul, ContinuousLinearMap.comp_zero, smul_zero]
    have h' : p1bu1Chi y ≠ 0 := fun h' => h (by
      change p1bu1Chi y ^ 2 = 0
      rw [h']; norm_num)
    rw [p1bu1Chi3_eq h', one_smul, ContinuousLinearMap.comp_smul]
    refine congrArg (fun T : E2 →L[ℝ] E2 => p1htK true y • T) (ContinuousLinearMap.ext fun v => ?_)
    exact s2_tcc_inv e2 y (p1htK_supp true y (subset_tsupport _ h)) (T v)

lemma p1ht_up_other {b b' : Bool} (h : b' ≠ b) (ν : Form E2 sphere3) (y : S2) :
    p1bvUf (p1bu1Ext b ν) (t4kkι b' y) = 0 := by
  have h0 := p1bu1Ext_other h ν y
  cases b'
  · exact h0
  · change p1bu1Chi3 y • (tangentCoordChange 𝓘(ℝ, E2) e2 y y).comp
      (p1bu1Ext b ν (Sum.inl y)) = 0
    rw [show p1bu1Ext b ν (Sum.inl y) = 0 from h0, ContinuousLinearMap.comp_zero, smul_zero]

/-- **The part `κ s_A` on the sphere `b` is of order zero.** -/
theorem p1ht_exists_term2 (b : Bool) :
    ∃ s : (blocks C.A C.δ C.h0 C.hmono) 0 → (fibreBlocks C.A C.δ C.h0 C.hmono) 0,
      P1hoLvl (E := blocks C.A C.δ C.h0 C.hmono) (F := fibreBlocks C.A C.δ C.h0 C.hmono) univ s ∧
      ∀ (η : Section E2 twoSpheres) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (η : Section E2 sphTree2.X) v →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (p1htT2 A b η : Form E2 sphTree2.X) (s v) := by
  obtain ⟨φ, hφ0, hφ1⟩ := p1ht_exists_cut A
  -- an atlas along the constant map `e₂`
  set As : SectionAtlas (E := E2) sphere3 (fun _ => e2) := ntCompAtlas (ntPart_hA C) (ntPart_hs0 C)
    ntNodeDiscs_centre2 1 with hAs
  obtain ⟨T, hT⟩ := t4kk_transOut_side (As := As) (δs := C.δ) (h0s := C.h0) (hmonos := C.hmono)
    (A := p1bvA0 C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (p1bvA0_std C) (p1bvA0_glue C) b
    φ hφ0
  have hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1NFold ∘ t4kkι b) := by
    cases b
    exacts [contMDiff_const, contMDiff_id]
  obtain ⟨s, h1, h2⟩ := p1ht_exists_flat (p1htK_smooth b) hu (p1htK_supp b)
    (p1ht_smooth_side A b) As C.δ C.h0 C.hmono
  obtain ⟨R, hR⟩ := p1bu1_transIn_side (As := p1nsCst E2 As) (δs := C.δ) (h0s := C.h0)
    (hmonos := C.hmono) (A := p1bvA0 C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
    (p1bvA0_std C) b φ hφ0
  let I : ScOperator (blocks C.A C.δ C.h0 C.hmono) (blocks As C.δ C.h0 C.hmono) :=
    T.comp (ntDnB C (p1bvCut3_for C) :)
  let O : ScOperator (fibreBlocks (p1nsCst E2 As) C.δ C.h0 C.hmono)
      (fibreBlocks C.A C.δ C.h0 C.hmono) := (ntUpFB C (p1bvCut3_for C)).comp (R :)
  refine ⟨fun v => O 0 (s (I 0 v)), h1.comp_op I O, fun η v hr => ?_⟩
  have h3 := ntDown_isRep C (p1bvCut3_for C) hr
  rw [← ntDnB_zero] at h3
  have h4 := hR _ _ (h2 _ _ (hT _ _ (p1ht_cst_isRep C h3)))
  have h5 := ntUpF_isFormRep C (p1bvCut3_for C) ((p1bv_cst_rep C).2 h4)
  rw [← ntUpFB_zero] at h5
  refine Eq.mp (congrArg (fun ξ : Form E2 twoSpheres => IsFormRep (A := C.ntAtlas) (δ := C.δ)
    (h0 := C.h0) (hmono := C.hmono) (ξ : Form E2 sphTree2.X) (O 0 (s (I 0 v)))) ?_) h5
  refine (p1bvUf_up _).symm.trans ?_
  have key : ∀ (b' : Bool) (y : S2), p1bvUf (p1bu1Ext b (zwMul φ (p1htG (p1htK b) (A.c ∘ t4kkι b)
      (p1NFold ∘ t4kkι b) (fun y : S2 => φ y • ntDown ntCentre2 (p1bvCut (19 / 25) (39 / 50))
        (η : Section E2 sphTree2.X) (t4kkι b y) + (1 - φ y) • ntDown ntCentre2
          (p1bvCut (19 / 25) (39 / 50)) (η : Section E2 sphTree2.X) (t4kkι b e2))))) (t4kkι b' y) =
        p1htT2 A b η (t4kkι b' y) := by
    intro b' y
    by_cases hb : b' = b
    · subst hb
      rw [p1htT2, p1bu1Ext_same]
      refine p1ht_up_side b' y _ _ ?_
      change φ y • (p1htK b' y • (tangentCoordChange 𝓘(ℝ, E2) ((p1NFold ∘ t4kkι b') y) e2
        ((p1NFold ∘ t4kkι b') y)).comp _) = _
      by_cases hφ : φ y = 1
      · rw [hφ, one_smul]
        by_cases hk : p1htK b' y = 0
        · rw [hk, zero_smul, zero_smul]
        refine congrArg (fun T : E2 →L[ℝ] E2 => p1htK b' y • (tangentCoordChange 𝓘(ℝ, E2)
          ((p1NFold ∘ t4kkι b') y) e2 ((p1NFold ∘ t4kkι b') y)).comp T) ?_
        refine p1htS_congr _ _ _ ?_
        change tangentCoordChange 𝓘(ℝ, E2) e2 ((p1NFold ∘ t4kkι b') y) ((p1NFold ∘ t4kkι b') y)
          (φ y • _ + (1 - φ y) • _) = η (t4kkι b' y)
        rw [hφ, one_smul, sub_self, zero_smul, add_zero, p1ht_down_side η b' y hk]
        exact s2_tcc_inv e2 _ (p1htK_supp b' y (subset_tsupport _ hk)) _
      · obtain ⟨c₀, hc₀⟩ := hφ1 y hφ b'
        have hz : ∀ ζ : Section E2 sphere3, p1htS (X := sphere3) p1NLoc (A.c ∘ t4kkι b')
            (p1NFold ∘ t4kkι b') ζ y = 0 := fun ζ =>
          p1htS_of_const (X := sphere3) p1NLoc _ ζ hc₀
        set G := tangentCoordChange 𝓘(ℝ, E2) ((p1NFold ∘ t4kkι b') y) e2
          ((p1NFold ∘ t4kkι b') y)
        refine (congrArg (fun T : E2 →L[ℝ] E2 => φ y • (p1htK b' y • G.comp T)) (hz _)).trans ?_
        refine Eq.trans ?_ (congrArg (fun T : E2 →L[ℝ] E2 => p1htK b' y • G.comp T) (hz _)).symm
        change φ y • (p1htK b' y • G.comp 0) = p1htK b' y • G.comp 0
        rw [ContinuousLinearMap.comp_zero, smul_zero, smul_zero]
    · rw [p1ht_up_other hb, p1htT2, p1bu1Ext_other hb]
  funext x
  rcases x with y | y
  exacts [key true y, key false y]

end Parts

end GWMemoir
