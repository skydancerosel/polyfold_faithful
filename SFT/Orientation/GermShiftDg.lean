import SFT.Invariance.GermShift
import SFT.Hamiltonian.FaceBlockChart

/-!
# The derivatives of a germ seen from its centre

J. W. Fish, H. Hofer, arXiv 1808.07147, use local uniformizers with the variations of a building near a point of a face. `VarGerm.shift` is the germ `u ↦ g(u₀ + u)`, seen from the point of the parameter `u₀`. For `u₀ = 0` its derivatives are those of `g` itself.

* `scDeriv_zero_add`: the derivative of `u ↦ g(0 + u)` at `0`.
* **`SBLocalization.PartGerm.dg_of_shift`**: `Dg(0)` and `Dg_b(0)` for a germ whose variations are the ones of `𝔤₀` seen from `u₀ = 0`, in the chart points of the charts of `𝔤₀`. The same vector `w₁` serves for the building and for all parts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module

noncomputable section

namespace Polyfold

open StrongBundle StrongRetr MPolyfold SBLocalization

universe u
variable {A : SEP.{u}} {x₀ : A.X.PObj.Level 1} {B : Type} {xb₀ : B → A.X.PObj.Level 1} {Y : Type} {G₀ : Y → ScBanach} (𝔤₀ : VarGerm A x₀ xb₀ G₀) {f : A.Obj → A.W}

/-- The derivative at `0` of `u ↦ g(0 + u)` is the one of `g`. -/
theorem scDeriv_zero_add {V F : ScBanach} (U : Set (V 0)) (g : V 0 → F 0) : scDeriv {u | (0 : V 0) + u ∈ U} (fun u => g (0 + u)) 0 = scDeriv U g 0 := by
  simp only [zero_add, Set.ofPred_mem_eq]

/-- **The derivatives of a germ seen from `u₀ = 0`** are the derivatives of the given germ, read in the charts of the given germ. -/
theorem SBLocalization.PartGerm.dg_of_shift {x : A.X.PObj.Level 1} {xb : B → A.X.PObj.Level 1} {u₀ : 𝔤₀.V 0} {hu : u₀ ∈ 𝔤₀.U} {h₀ : u₀ ∈ 𝔤₀.V.smooth} {hx : A.X.PObj.levelVal 1 x = 𝔤₀.pt u₀} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) = 𝔤₀.ptb b u₀} {hr} {𝔤 : PartGerm A f x xb G₀}
    (e : 𝔤.toVarGerm = 𝔤₀.shift hu h₀ hx hxb hr) (h0 : u₀ = 0) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hm : A.X.PObj.levelVal 1 x ∈ 𝔤₀.c.φ.source) (hyb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet) (hmb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ (𝔤₀.cb b).φ.source) (w : 𝔤.V 0) :
    ∃ w₁ : 𝔤₀.V 0, (((𝔤.point hys).transferT (chartPtOf 𝔤₀.c 𝔤₀.isChart hm hys) (𝔤.dg hys w) : ↥(chartPtOf 𝔤₀.c 𝔤₀.isChart hm hys).T) : (chartPtOf 𝔤₀.c 𝔤₀.isChart hm hys).c.φ.model.E 0) = scDeriv 𝔤₀.U 𝔤₀.g 0 w₁ ∧
      ∀ b, (((𝔤.pointb hyb b).transferT (chartPtOf (𝔤₀.cb b) (𝔤₀.isChartb b) (hmb b) (hyb b)) (𝔤.dgb hyb b w) : ↥(chartPtOf (𝔤₀.cb b) (𝔤₀.isChartb b) (hmb b) (hyb b)).T) : (chartPtOf (𝔤₀.cb b) (𝔤₀.isChartb b) (hmb b) (hyb b)).c.φ.model.E 0) = scDeriv 𝔤₀.U (𝔤₀.gb b) 0 w₁ := by
  obtain ⟨𝔤, n1, n2, n3⟩ := 𝔤
  subst e
  subst h0
  refine ⟨w, ?_, fun b => ?_⟩
  · refine (congrArg Subtype.val ((chartPtOf 𝔤₀.c 𝔤₀.isChart hm hys).transferT_self_apply _)).trans ?_
    exact DFunLike.congr_fun (scDeriv_zero_add 𝔤₀.U 𝔤₀.g) w
  · refine (congrArg Subtype.val ((chartPtOf (𝔤₀.cb b) (𝔤₀.isChartb b) (hmb b) (hyb b)).transferT_self_apply _)).trans ?_
    exact DFunLike.congr_fun (scDeriv_zero_add 𝔤₀.U (𝔤₀.gb b)) w

end Polyfold
