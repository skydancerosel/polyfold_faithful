import GWMemoir.P1NN85

/-!
# The composition operator with a general value function

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and
Theorem 5.7 (the composition with smooth functions, pp. 107, 164–169), for the sections of
`sphere3`.

The composition operator `p1nsSB` of `GWMemoir.P1NSmTo5` takes parameters `λ ∈ ℝ^d` and three
sections with values in `ℝ³`.  Here its coefficients are written for a general value function: for
a finite-dimensional space `Pa` and, for every centre `z`, a `C^∞` map
`h z : Pa × ℝ² × (ℝ³)³ → ℝ²`, the coefficients `p1nc1Coef h` give on inputs `(κ, V)` the output
`y ↦ h_z(κ, ψ_z y, V(y))` in the disc of centre `z`.

* `p1nc1W`, `p1nc1Dat`: the readings of a point of the coefficients;
* **`p1nc1Coef`**: the coefficients; **`p1nc1_SB_rep`**: the output blocks, pointwise;
* **`p1nc1_SB_cst`**: if `h_z(κ, ψ_z y, V(y)) = w(y)` for all `z`, the output represents `w` in the
  constant atlas with values in `ℝ²`;
* **`p1nc1_SB_tan`**: if `h_z(κ, ψ_z y, V(y)) = Γ_{y → z} v(y)`, the output represents the vector
  field `v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

/-! ## 1. Readings -/

section Read

/-- The value of the section `r`, read in `ℝ³`. -/
def p1nc1W (r : Fin 3) : P1nf4PS Pa →L[ℝ] E3 :=
  ∑ l : Fin (Module.finrank ℝ E3),
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ⊕ P1nsIx (Module.finrank ℝ Pa) => ℝ)
      (Sum.inr (Sum.inr (r, l)))).smulRight (Module.finBasis ℝ E3 l)

lemma p1nc1W_eq (r : Fin 3) (P : P1nf4PS Pa) {A : E3}
    (h : ∀ l, P (Sum.inr (Sum.inr (r, l))) = crd l A) : p1nc1W r P = A := by
  simp only [p1nc1W, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, h]
  exact (Module.finBasis ℝ E3).sum_repr A

/-- The point `(κ, x, w)` read in the disc of centre `z` and scale `ε`. -/
def p1nc1Dat (z : S2) (ε : ℝ) (P : P1nf4PS Pa) : Pa × E2 × (Fin 3 → E3) :=
  (p1nf4Enc.symm (p1nf4LamOf P), p1nsPl z ε (p1nf4PtOf P), fun r => p1nc1W r P)

lemma contDiff_p1nc1Dat (z : S2) (ε : ℝ) : ContDiff ℝ ∞ (p1nc1Dat (Pa := Pa) z ε) :=
  (p1nf4Enc.symm.contDiff.comp p1nf4LamOf.contDiff).prodMk
    (((contDiff_p1nsPl z ε).comp p1nf4PtOf.contDiff).prodMk
      (contDiff_pi.2 fun r => (p1nc1W r).contDiff))

end Read

/-! ## 2. The coefficients -/

section Coef

variable (As : SectionAtlas (E := E2) sphere3 ncMU)
  (h : S2 → Pa × E2 × (Fin 3 → E3) → E2) (hh : ∀ z, ContDiff ℝ ∞ (h z))

/-- **The coefficients of a value function** `h`. -/
def p1nc1Coef : P1nsCoef As (Module.finrank ℝ Pa) where
  g i k P := chiP (p1nf4PtOf P) * crd k (h (As.center i) (p1nc1Dat (As.center i) (As.ε i) P))
  cd i k := (contDiff_chiP.comp p1nf4PtOf.contDiff).mul
    ((LinearMap.toContinuousLinearMap (crd k)).contDiff.comp
      ((hh (As.center i)).comp (contDiff_p1nc1Dat _ _)))
  g0 i k := by rw [map_zero, chiP_zero, zero_mul]

end Coef

/-! ## 3. The output -/

section Rep

variable {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {h : S2 → Pa × E2 × (Fin 3 → E3) → E2}
  (hh : ∀ z, ContDiff ℝ ∞ (h z)) (GB : GlueData (p1nsCst E3 As))
  {X : (p1nsX (Module.finrank ℝ Pa) As δs h0s hmonos) 0} {κ : Pa} {V : Fin 3 → S2 → E3}
  (hXl : (X.1 : Fin (Module.finrank ℝ Pa) → ℝ) = p1nf4Enc κ)
  (hX : ∀ r, IsRep (A := p1nsCst E3 As) (V r) (p1nsV X r))

include hXl hX in
/-- **The output blocks, pointwise.** -/
theorem p1nc1_SB_rep (i : Fin As.nd) (k : Fin (Module.finrank ℝ E2)) {R : ℝ × ℝ → ℝ}
    (hR : ∀ p : ℝ × ℝ, discCut p ≠ 0 →
      crd k (h (As.center i) (κ, p1nsPl (As.center i) (As.ε i) p,
        fun r => V r (sphere3.discPt (As.center i) (As.ε i) p))) = R p) :
    (H.val ((p1nsSB GB δs h0s hmonos (p1nc1Coef As h hh) 0 X).1 (i, k)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * R p := by
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1nc1Coef As h hh) 0 X (i, k),
    ae_all_iff.2 fun r : Fin 3 => ae_all_iff.2 fun l => p1ns_rec_rep GB (hX r) i l] with p hp h1p
  rw [hp]
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set z := As.center i
  set ε := As.ε i
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin (Module.finrank ℝ Pa) → ℝ) (p1nsV X) i p with hP
  have hlam : p1nf4LamOf P = p1nf4Enc κ := by
    funext j
    change (X.1 : Fin (Module.finrank ℝ Pa) → ℝ) j * chiP p = _
    rw [hchi, mul_one, hXl]
  have hpt : p1nf4PtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hWv : ∀ r, p1nc1W r P = V r (sphere3.discPt z ε p) := fun r => by
    refine p1nc1W_eq r P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 (p1nsV X r)).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h1p r l, hchi, one_mul]
  have hdata : p1nc1Dat z ε P = (κ, p1nsPl z ε p, fun r => V r (sphere3.discPt z ε p)) := by
    unfold p1nc1Dat
    rw [hlam, hpt, ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg (fun f => (κ, p1nsPl z ε p, f)) (funext hWv)
  change discCut p * (chiP (p1nf4PtOf P) * crd k (h z (p1nc1Dat z ε P))) = discCut p * R p
  rw [hpt, hchi, hdata, one_mul, hR p hdc]

include hXl hX in
/-- **The output represents the function `w`** in the constant atlas with values in `ℝ²`, if
`h_z(κ, x, V(ψ_z⁻¹ x)) = w(ψ_z⁻¹ x)`. -/
theorem p1nc1_SB_cst {w : S2 → E2}
    (hw : ∀ z x, h z (κ, x, fun r => V r (lbq z x)) = w (lbq z x)) :
    IsRep (A := p1nsCst E2 As) w (p1nsSB GB δs h0s hmonos (p1nc1Coef As h hh) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (p1nsCst E2 As)).elim j⟩
  refine (p1nc1_SB_rep hh GB hXl hX i k (R := fun p => crd k
    (w (sphere3.discPt (As.center i) (As.ε i) p))) fun p _ => congrArg (crd k) (hw _ _)).trans
      (Eventually.of_forall fun p => ?_)
  exact (p1ns_discRep_cst3 i k _ p).symm

include hXl hX in
/-- **The output represents the vector field `v`**, if
`h_z(κ, x, V(ψ_z⁻¹ x)) = Γ_{ψ_z⁻¹ x → z} v(ψ_z⁻¹ x)`. -/
theorem p1nc1_SB_tan {v : Section E2 sphere3}
    (hv : ∀ z x, h z (κ, x, fun r => V r (lbq z x)) =
      tangentCoordChange 𝓘(ℝ, E2) (lbq z x) z (lbq z x) (v (lbq z x))) :
    IsRep (A := As) v (p1nsSB GB δs h0s hmonos (p1nc1Coef As h hh) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  exact p1nc1_SB_rep hh GB hXl hX i k (R := fun p => crd k
    (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (As.center i) (As.ε i) p) (As.center i)
      (sphere3.discPt (As.center i) (As.ε i) p) (v (sphere3.discPt (As.center i) (As.ε i) p))))
    fun p _ => congrArg (crd k) (hv _ _)

end Rep

end GWMemoir
