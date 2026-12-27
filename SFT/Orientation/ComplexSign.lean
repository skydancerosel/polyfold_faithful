import SFT.Orientation.StabLocal
import GWMemoir.General.MemoirOrientation

/-!
# Complex linear isomorphisms have no sign

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.4: complex linear Fredholm operators have a canonical orientation, which is constant along complex linear families.

* `p1ohDet_isIso`: the complex orientation of a complex linear isomorphism is `1 ⊗ 1*`.
* **`UnitTr.of_complex`**: two complex linear isomorphisms which differ by a compact operator have the same orientation `1 ⊗ 1*` under the transport along compact perturbations. No path of isomorphisms between them is needed.
* `Stab.unitTr_of_complex`: the same for stabilized operators, if the parameters and the conditions are complex.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- **The complex orientation of an isomorphism** is `1 ⊗ 1*`. -/
theorem p1ohDet_isIso {S : FredholmOp E F} (h : IsIso S) {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hS : ∀ v, S.1 (JE v) = JF (S.1 v)) : (GWMemoir.p1ohDet hJE hJF S.2 hS : Or S) = unitOr h := by
  have : IsEmpty (Fin (0 * 2)) := inferInstanceAs (IsEmpty (Fin 0))
  have b1 : GWMemoir.P1orcBasis (GWMemoir.p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F)) (S.1 : E →ₗ[ℝ] F) hS) (Fin.elim0 : Fin 0 → Ker S) := ⟨linearIndependent_empty_type (R := ℝ), h.ker⟩
  have b2 : GWMemoir.P1orcBasis (GWMemoir.p1orcCokJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F)) (S.1 : E →ₗ[ℝ] F) hS) (Fin.elim0 : Fin 0 → Coker S) := ⟨linearIndependent_empty_type (R := ℝ), h.coker⟩
  have e := GWMemoir.p1ordDet_eq hJE hJF S.1 hS b1 b2
  refine Eq.trans (show _ from e) (ray_congr ?_ _ _)
  exact vec_congr (T := S) (funext fun i => i.elim0) (funext fun i => i.elim0) _ _ _ _

/-- **Complex linear isomorphisms which differ by a compact operator** have the same sign. -/
theorem UnitTr.of_complex {S S' : FredholmOp E F} (h : IsIso S) (h' : IsIso S') (k : Cpt S S') {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hS : ∀ v, S.1 (JE v) = JF (S.1 v)) (hS' : ∀ v, S'.1 (JE v) = JF (S'.1 v)) :
    UnitTr S S' := by
  let C : Set (E →L[ℝ] F) := {T | T ∈ GWMemoir.General.compactClass S.1 ∧ ∀ v, T (JE v) = JF (T v)}
  have hC : ∀ T ∈ C, T.IsFredholm := fun T hT => GWMemoir.General.isFredholm_of_mem_compactClass S.2 T hT.1
  have hCc : Convex ℝ C := fun T hT T' hT' a b ha hb hab => ⟨GWMemoir.General.convex_compactClass S.1 hT.1 hT'.1 ha hb hab, fun v => by
    simp only [_root_.add_apply, _root_.smul_apply, hT.2, hT'.2, map_add, map_smul]⟩
  have m0 : S.1 ∈ C := ⟨GWMemoir.General.self_mem_compactClass S.1, hS⟩
  have m1 : S'.1 ∈ C := ⟨k, hS'⟩
  have : PreconnectedSpace C := Subtype.preconnectedSpace hCc.isPreconnected
  let o := GWMemoir.p1ordLineOri hJE hJF C hC fun T hT => hT.2
  have ho : IsOrn (fredholmIncl hC) o.1 := (isOrn_iff (fredholmIncl hC) o.1).1 o.2
  have key := tr_eq_of_isOrn (f := fredholmIncl hC) (fredholmIncl hC).continuous ho ⟨S.1, m0⟩ ⟨S'.1, m1⟩ fun T => T.2.1
  refine ⟨h, h', k, ?_⟩
  rw [← p1ohDet_isIso h hJE hJF hS, ← p1ohDet_isIso h' hJE hJF hS']
  exact key

variable {C K : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- **Stabilized complex linear operators have no sign**, if the parameters and the conditions are complex linear. -/
theorem Stab.unitTr_of_complex {𝒮 : Stab E F C K} {T S : FredholmOp E F} (h : 𝒮.Good T) (h' : 𝒮.Good S) (k : Cpt T S) {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} {JC : C →L[ℝ] C} {JK : K →L[ℝ] K} (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v)
    (hJC : ∀ v, JC (JC v) = -v) (hJK : ∀ v, JK (JK v) = -v) (hT : ∀ v, T.1 (JE v) = JF (T.1 v)) (hS : ∀ v, S.1 (JE v) = JF (S.1 v)) (hc : ∀ v, 𝒮.c (JC v) = JF (𝒮.c v)) (hπ : ∀ v, 𝒮.π (JE v) = JK (𝒮.π v)) : UnitTr (𝒮.op T) (𝒮.op S) := by
  have key : ∀ {R : FredholmOp E F}, (∀ v, R.1 (JE v) = JF (R.1 v)) → ∀ v, (𝒮.op R).1 (JE.prodMap JC v) = JF.prodMap JK ((𝒮.op R).1 v) := fun {R} hR v => by
    refine Prod.ext ?_ (hπ v.1)
    change R.1 (JE v.1) + 𝒮.c (JC v.2) = JF (R.1 v.1 + 𝒮.c v.2)
    rw [hR, hc, map_add]
  exact UnitTr.of_complex h h' (Stab.cpt_op_op k) (JE := JE.prodMap JC) (JF := JF.prodMap JK) (fun v => Prod.ext (hJE v.1) (hJC v.2)) (fun v => Prod.ext (hJF v.1) (hJK v.2)) (key hT) (key hS)

end SFT.Orientation
