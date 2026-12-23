import GWMemoir.G1WF5
import GWMemoir.G1WD10
import GWMemoir.TorusUnitFormBase

/-!
# The integral over `T² = ℝ²/ℤ²` is normalized

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 9.5.6 (p. 439) and Theorem 16.6.6
(p. 739), for the integral `g1wTInt` over the torus `ℝ²/ℤ²`.

* **`volume_torusDomain_stdLattice`**: the fundamental domain `torusDomain` of the integer lattice of
  `ℝ^{2n}` has Lebesgue measure `1`; it is compared with the unit cube, a fundamental domain of the
  same lattice.
* `g1wInvForm b`: the translation-invariant form on a torus `E/Λ` with value `det_b` at every point;
  it is smooth (`contMDiffForm_g1wInvForm`).
* `g1wDxDy`: **the form `dx ∧ dy` on `T²`** (`g1wDxDy_apply`), and **`g1wTInt_g1wDxDy`**:
  `∫_{T²} dx ∧ dy = 1`; `g1wTInt_g1wInvForm`: for orthonormal bases `b`, `b'` of `ℝ²` the integral of
  `det_b` in the orientation of `b'` is `det_b(b'₁, b'₂)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold

/-! ### The volume of the fundamental domain -/

/-- The integer lattice of `ℝ^{2n}` is spanned over `ℤ` by the standard basis. -/
theorem span_basisFun_stdLattice (n : ℕ) :
    Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin n × Fin 2) ℝ).toBasis) =
      torusZ (stdLattice n) := by
  ext v
  rw [Basis.mem_span_iff_repr_mem]
  constructor
  · intro h p
    obtain ⟨z, hz⟩ := h p
    exact ⟨z, hz.symm⟩
  · intro h p
    obtain ⟨z, hz⟩ := h p
    exact ⟨z, hz.symm⟩

/-- **The fundamental domain of the integer lattice of `ℝ^{2n}` has volume `1`.** -/
theorem volume_torusDomain_stdLattice (n : ℕ) (hL : (stdLattice n).Cocompact) :
    volume (torusDomain (stdLattice n) hL) = 1 := by
  set b := EuclideanSpace.basisFun (Fin n × Fin 2) ℝ with hb
  have h1 := torusDomain_isAddFundamentalDomain (stdLattice n) hL volume
  have h2 : IsAddFundamentalDomain (stdLattice n).Λ (ZSpan.fundamentalDomain b.toBasis) volume := by
    have h := ZSpan.isAddFundamentalDomain' b.toBasis volume
    rw [hb, span_basisFun_stdLattice n] at h
    exact h
  have : Countable (stdLattice n).Λ := by
    have : DiscreteTopology (torusZ (stdLattice n)) := torusLattice_discreteTopology _
    have := torusZ_isZLattice (stdLattice n) hL
    have : Module.Finite ℤ (torusZ (stdLattice n)) := ZLattice.module_finite ℝ _
    exact (inferInstance : Countable (torusZ (stdLattice n)))
  rw [h1.measure_eq h2, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b.toBasis volume),
    OrthonormalBasis.coe_toBasis]
  exact b.volume_parallelepiped

/-! ### Translation-invariant forms -/

section Inv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : TorusLattice E) [Fact L.Cocompact]

/-- The alternating form `det_b` on `E`, continuous since `E` has finite dimension. -/
def g1wDet {k : ℕ} (b : Basis (Fin k) ℝ E) : E [⋀^Fin k]→L[ℝ] ℝ := basisDetC b

/-- **The translation-invariant form on `E/Λ`** with value `det_b` at every point. -/
def g1wInvForm {k : ℕ} (b : Basis (Fin k) ℝ E) : ManifoldForm 𝓘(ℝ, E) (TorusQ L) k :=
  fun _ => g1wDet (E := E) b

theorem g1wInvForm_apply {k : ℕ} (b : Basis (Fin k) ℝ E) (m : TorusQ L) (v : Fin k → E) :
    g1wInvForm L b m v = b.det v := rfl

/-- `g1wInvForm b` is smooth. -/
theorem contMDiffForm_g1wInvForm {k : ℕ} (b : Basis (Fin k) ℝ E) :
    ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (g1wInvForm L b) := fun x => by
  refine (contDiffOn_const (c := g1wDet b)).congr fun e he => ?_
  have he' : e ∈ (torusChart L x).target := by
    have h := he
    rw [extChartAt, OpenPartialHomeomorph.extend_target] at h
    exact h.1
  have hy := (torusChart L x).map_target he'
  have hxy : g1wTCo L x ((torusChart L x).symm e) = e := (torusChart L x).right_inv he'
  ext v
  have h := g1wT_chartForm L (g1wInvForm L b) hy v
  rw [hxy] at h
  exact h

end Inv

/-! ### The integral over `T²` -/

/-- **The integral of `det_b` over `T²` in the orientation of `b'` is `det_b(b'₁, b'₂)`.** -/
theorem g1wTInt_g1wInvForm (b : Basis (Fin 2) ℝ (StdE 1))
    (b' : OrthonormalBasis (Fin 2) ℝ (StdE 1)) :
    g1wTInt (stdLattice 1) b' (g1wInvForm (stdLattice 1) b) = b.det (fun j => b' j) := by
  have h : g1wTInt (stdLattice 1) b' (g1wInvForm (stdLattice 1) b) =
      ∫ _ in torusDomain (stdLattice 1) Fact.out, b.det (fun j => b' j) := rfl
  rw [h, setIntegral_const, measureReal_def, volume_torusDomain_stdLattice, ENNReal.toReal_one,
    one_smul]

/-- **The form `dx ∧ dy` on `T² = ℝ²/ℤ²`.** -/
def g1wDxDy : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2 := g1wInvForm (stdLattice 1) g1wStdON.toBasis

theorem contMDiffForm_g1wDxDy : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ g1wDxDy :=
  contMDiffForm_g1wInvForm (stdLattice 1) g1wStdON.toBasis

/-- `(dx ∧ dy)(v, w) = v_x w_y - v_y w_x`. -/
theorem g1wDxDy_apply (m : G1wT2) (v : Fin 2 → StdE 1) :
    g1wDxDy m v = v 0 (0, 0) * v 1 (0, 1) - v 0 (0, 1) * v 1 (0, 0) := by
  change g1wStdON.toBasis.det v = _
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply]
  have h : ∀ (u : StdE 1) (j : Fin 2), g1wStdON.toBasis.repr u j = u ((stdIdx 1).symm j) :=
    fun u j => rfl
  simp only [h]
  have h0 : (stdIdx 1).symm 0 = (0, 0) := by decide
  have h1 : (stdIdx 1).symm 1 = (0, 1) := by decide
  rw [h0, h1]
  ring

/-- **`∫_{T²} dx ∧ dy = 1`.** -/
theorem g1wTInt_g1wDxDy : g1wTInt (stdLattice 1) g1wStdON g1wDxDy = 1 := by
  refine (g1wTInt_g1wInvForm g1wStdON.toBasis g1wStdON).trans ?_
  rw [← g1wStdON.coe_toBasis]
  exact g1wStdON.toBasis.det_self

end GWMemoir
