import GWMemoir.General.LinearCRParametrix
import Polyfold.Chapter1.FredholmIndex

/-!
# The linearized Cauchy–Riemann operator is sc-Fredholm

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 (pp. 105–117), the linear
theory behind Theorem 4.6: for an arbitrary nodal surface with any number of nodes, an arbitrary
smooth map `u : S → Q` and weights `0 < δ₀ < δ₁ < … < 2π`, every operator `D` of Cauchy–Riemann type
along `u` is sc-Fredholm
`H^{3+n,δ_n}_c(S, u^*TQ) → H^{2+n,δ_n}(S, Λ^{0,1} ⊗ u^*TQ)`.

* **`CROperator.isScFredholm`**: sc-Fredholm, Fredholm on every level with the same index.
* **`CROperator.elliptic_regularity`**: `D η` of class `(2 + n, δ_n)` implies `η` of class
  `(3 + n, δ_n)`.
* **`CROperator.kernel_smooth`**, **`CROperator.exists_smooth_cokernel`**: the kernel and a complement
  of the range are finite-dimensional and consist of elements of all classes.
* `CROperator.index`; **`CROperator.index_eq`**: two operators of Cauchy–Riemann type for the same
  complex structure differ by a compact operator and have the same index.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}

namespace CROperator

variable (D D' : CROperator JJ) {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ)

/-- **`D` is sc-Fredholm**; on every level it is Fredholm, with the index of level `0`, and it is
regularizing. -/
theorem isScFredholm_and_index : IsScFredholm (D.op h) ∧
    (∀ n, (D.op h n).IsFredholm ∧ fredholmIndex (D.op h n) = fredholmIndex (D.op h 0)) ∧
      (D.op h).IsRegularizing := by
  obtain ⟨C⟩ := exists_crCover h.smooth.continuous JJ
  refine (D.op h).isScFredholm_of_parametrix (param h C) (fun v => ?_) fun n v hv => ?_
  · rw [h.mem_forms_level, map_sub, D.op_spec]
    exact D.right_remainder h C v
  · rw [h.mem_sections_level, map_sub]
    exact D.left_remainder h C v (h.mem_sections_level.1 hv)

/-- **The linearized Cauchy–Riemann operator is sc-Fredholm.** -/
theorem isScFredholm : IsScFredholm (D.op h) := (D.isScFredholm_and_index h).1

theorem isFredholm (n : ℕ) : (D.op h n).IsFredholm := ((D.isScFredholm_and_index h).2.1 n).1

/-- The Fredholm index of `D`. -/
def index : ℤ := fredholmIndex (D.op h 0)

/-- **The index is the same on every level.** -/
theorem index_level (n : ℕ) : fredholmIndex (D.op h n) = D.index h :=
  ((D.isScFredholm_and_index h).2.1 n).2

include h in
/-- **Elliptic regularity**: a section of class `(3, δ₀)` for which `D η` is of class `(2 + n, δ_n)` is
of class `(3 + n, δ_n)`. -/
theorem elliptic_regularity {n : ℕ} {η : Section E X} (hm : IsMatchingSection X η)
    (hη : SecClass 3 (δ 0) u η) (hD : FormClass u (2 + n) (δ n) (D.toFun η)) :
    SecClass (3 + n) (δ n) u η := by
  obtain ⟨v, rfl⟩ := h.exists_sec_eq hm hη
  rw [← D.op_spec h] at hD
  exact h.mem_sections_level.1
    ((D.isScFredholm_and_index h).2.2 n v (h.mem_forms_level.2 hD))

include h in
/-- **The kernel of `D`** is finite-dimensional and consists of sections of all classes. -/
theorem kernel_smooth {η : Section E X} (hm : IsMatchingSection X η)
    (hη : SecClass 3 (δ 0) u η) (hD : D.toFun η = 0) (n : ℕ) : SecClass (3 + n) (δ n) u η := by
  refine D.elliptic_regularity h hm hη ?_
  have := (h.formClass_toBase (JJ := JJ) (n := n) 0)
  rwa [map_zero, map_zero, ← hD] at this

theorem finite_ker (n : ℕ) : FiniteDimensional ℝ 
    (LinearMap.ker (D.op h n : h.sections n →ₗ[ℝ] h.forms JJ n)) :=
  (D.isFredholm h n).finite_ker

/-- **The cokernel of `D` is spanned by forms of all classes**: a finite-dimensional space of such
forms is complementary to the range on level `0`. -/
theorem exists_smooth_cokernel : ∃ C : Submodule ℝ (h.forms JJ 0), FiniteDimensional ℝ C ∧
    (∀ v ∈ C, ∀ n, FormClass u (2 + n) (δ n) (h.form JJ v)) ∧
      IsCompl (LinearMap.range (D.op h 0 : h.sections 0 →ₗ[ℝ] h.forms JJ 0)) C := by
  obtain ⟨C, h1, h2, h3⟩ := ScOperator.exists_smooth_cokernel (D.isScFredholm h)
  refine ⟨C, h1, fun v hv n => h.mem_forms_level.1 ?_, h3⟩
  have := (h.forms JJ).mem_smooth_iff.1 (h2 hv)
  exact this n

/-- **The range of `D` is closed.** -/
theorem isClosed_range (n : ℕ) :
    IsClosed (LinearMap.range (D.op h n : h.sections n →ₗ[ℝ] h.forms JJ n) : Set (h.forms JJ n)) :=
  (D.isFredholm h n).isClosed_range

/-! ## The difference of two operators -/

include h in
/-- **Two operators of Cauchy–Riemann type for the same complex structure** differ by an operator
from the class `(3 + n, δ_n)` to the class `(3 + n, δ_{n+1})`. -/
theorem formClass_sub {n : ℕ} {η : Section E X} (hη : SecClass (3 + n) (δ n) u η) :
    FormClass u (3 + n) (δ (n + 1)) (D'.toFun η - D.toFun η) := by
  have hu := h.smooth.continuous
  have key : ∀ (a : Patch E u), ∀ y ∈ a.κ.source,
      a.PtAt (3 + n) (δ (n + 1)) (a.formFun (D'.toFun η - D.toFun η)) y := fun a y hy => by
    obtain ⟨N, hN, hN0, hD⟩ := D.formFun_eq hu a
    obtain ⟨N', hN', hN0', hD'⟩ := D'.formFun_eq hu a
    obtain ⟨c, -, hc⟩ := Patch.exists_ptAt_sub (a := a) (Nat.le_add_right 3 n)
      (MapClass.of_contMDiff h.smooth (Nat.le_add_right 3 n) (h.nonneg n) (h.lt n)) hη
    have hs : SmoothNear (fun z => N' z - N z) y := by
      filter_upwards [hN y hy, hN' y hy] with z h1 h2 using h2.sub h1
    have h0 : y ∈ nodalPts X → N' y - N y = 0 := fun hyn => by
      rw [hN0 y hy hyn, hN0' y hy hyn, sub_zero]
    have h1 := ((hc y hy).mul_zero hy hs h0).mono le_rfl (h.nonneg (n + 1))
      (by linarith [h.lt (n + 1), h.nonneg n] : δ (n + 1) ≤ δ n + 2 * π)
    have h2 : a.PtAt (3 + n) (δ (n + 1)) (fun z => (N' z - N z) c) y := Patch.PtAt.of_smooth hy
      (hs.mono fun _ hz => hz.clm_apply contMDiffAt_const)
      (fun hyn => by rw [h0 hyn, zero_apply]) (h.nonneg _) (h.lt _)
    refine (h1.add h2).congr hy ?_
    filter_upwards [a.κ.open_source.mem_nhds hy] with z hz hzn
    have hd := diffAt_secRead h.smooth (h.nonneg 0) (h.lt 0) (hη.mono (Nat.le_add_right 3 n)
      (h.nonneg 0) (h.mono.monotone (Nat.zero_le n))) (a := a) hz hzn
    have e : a.formFun (D'.toFun η - D.toFun η) z =
        a.formFun (D'.toFun η) z - a.formFun (D.toFun η) z := by
      simp only [Patch.formFun, Pi.sub_apply, sub_apply, _root_.map_sub]
    rw [e, hD η z hz hzn hd, hD' η z hz hzn hd]
    simp only [_root_.map_sub, sub_apply]
    abel
  have hanti : ∀ y ∉ nodalPts X, JJ.IsAnti (D'.toFun η - D.toFun η) y := fun y hy v => by
    simp only [Pi.sub_apply, sub_apply, D.anti η y hy v, D'.anti η y hy v, _root_.map_sub]
    abel
  refine ⟨fun y hyn => ?_, fun y hyn => ?_⟩ <;>
    obtain ⟨a, hy, -⟩ := exists_patch (E := E) hu y univ_mem
  · exact Patch.formReg_of_ptAt hu hanti hy hyn (key a y hy)
  · exact Patch.formEnd_of_ptAt hy hyn (key a y hy)

/-- **The difference is compact.** -/
theorem isCompact_sub : IsCompactOperator (D'.op h 0 - D.op h 0) :=
  ScOperator.isCompact_of_raise fun v => by
    rw [h.mem_forms_level, sub_apply, map_sub, D.op_spec, D'.op_spec]
    exact D.formClass_sub D' h (n := 0) (h.secClass_sec v)

/-- **The index does not depend on the terms of order zero.** -/
theorem index_eq : D'.index h = D.index h := by
  have := fredholmIndex_add_isCompactOperator (D.isFredholm h 0) (D.isCompact_sub D' h)
  rwa [add_sub_cancel] at this

end CROperator

end GWMemoir.General
