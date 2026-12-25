import SFT.Building.InterfaceEstimate
import SFT.Filler.VariableCoefficients

/-!
# The estimate on the neck of a nodal pair, with the value at the node as a variable

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3, and *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The gluing parameter is `a ∈ ℂ`, `|a| < 1/4`, the variable is the change `w ∈ ℝ^ι` of the value at the node in a chart `κ` of `Q`.  The value in the `ℝ`-direction does not occur in the coefficients, since `J̃` is invariant under translations.

* `nodeSection`: the filled section with the gluing parameter `a` and the value `κ(q₀) + w`.
* **`neckSection_node`**: it satisfies `NeckSection` on every level, with the family `linGlued` of `IsGluingNeck.node`, for all weights.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler
open SFT.Orbit (CRData entry)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. The node -/

section Node

variable {ι : Type} [Fintype ι] [DecidableEq ι] {𝒥 : ℂ × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ 𝒥) (z₀ : ι → ℝ)

include hJ in
lemma contDiff_nodeJ : ContDiff ℝ ∞ fun x : (ℂ × (ι → ℝ)) × (ι → ℝ) => 𝒥 (x.1.1, x.2) := hJ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)

lemma contDiff_nodeVal : ContDiff ℝ ∞ fun p : ℂ × (ι → ℝ) => z₀ + p.2 := contDiff_const.add contDiff_snd

lemma isOpen_nodeDom : IsOpen {p : ℂ × (ι → ℝ) | p.1 ∈ ball (0 : ℂ) (1 / 4)} := isOpen_ball.preimage continuous_fst

/-- The data at a node with the parameters `(a, w)`: the gluing parameter `a` and the value `z₀ + w`. -/
def nodeVarNeck : NeckData (ℂ × (ι → ℝ)) (Option ι) (Option ι) :=
  Node.neck (contDiff_nodeJ hJ) (contDiff_nodeVal z₀) (isOpen_nodeDom (ι := ι)) (a := Prod.fst) contDiff_fst.contDiffOn fun p hp => mem_ball_zero_iff.1 (show p.1 ∈ ball (0 : ℂ) (1 / 4) from hp)

/-- The Cauchy–Riemann data at a node with the parameters `(a, w)`. -/
def nodeVarData : CRData (ℂ × (ι → ℝ)) ι := Node.crData (contDiff_nodeJ hJ) (contDiff_nodeVal z₀)

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The filled section at a node**, on the level `m`: `g_a(w, x) = 𝐟((a, w), h₀ + x)`, with the gluing parameter `a` and the value `z₀ + w` at the node. -/
def nodeSection (m : ℕ) (k₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) (a : ℂ) (x : (ι → ℝ) × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  fillLvl (nodeVarNeck hJ z₀) (nodeVarData hJ z₀) (nodeVarData hJ z₀) hℓ δ h0 hmono hβ m (a, x.1) (k₀ + x.2)

/-- For `w = 0` the filled section is the one over `a ∈ ℂ` with the constant value `z₀`. -/
lemma fillLvl_node (hg4 : ∀ p ∈ ball (0 : ℂ) (1 / 4), ‖p‖ < 1 / 4) (m : ℕ) (a : ℂ) (k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    fillLvl (nodeVarNeck hJ z₀) (nodeVarData hJ z₀) (nodeVarData hJ z₀) hℓ δ h0 hmono hβ m (a, 0) k =
      fillLvl (Node.neck hJ (contDiff_const (c := z₀)) isOpen_ball contDiffOn_id hg4) (Node.crData hJ (contDiff_const (c := z₀))) (Node.crData hJ (contDiff_const (c := z₀))) hℓ δ h0 hmono hβ m a k := by
  have e1 : ∀ i j, entry (𝒥 (a, z₀ + (0 : ι → ℝ))) i j = entry (𝒥 (a, z₀)) i j := fun i j => by rw [add_zero]
  have e2 : ∀ _ : ℝ, z₀ + (0 : ι → ℝ) = z₀ := fun _ => add_zero z₀
  apply fillLvl_congr
  case ha => rfl
  case x1 => exact fun _ => rfl
  case y1 => exact fun _ => rfl
  case x2 => exact e2
  case y2 => exact e2
  case a1 => exact fun j i _ => e1 j i
  case a2 => exact fun j i _ => e1 j i
  all_goals exact fun _ _ _ => rfl

set_option maxHeartbeats 1000000 in -- the comparison of the data over `ℂ × ℝ^ι` and over `ℂ`
/-- **The estimate at a node**, with the value at the node as a variable. -/
theorem neckSection_node (hg4 : ∀ p ∈ ball (0 : ℂ) (1 / 4), ‖p‖ < 1 / 4) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) (m : ℕ) :
    NeckSection (univ : Set ℂ) (mem_univ _)
      (fun a => linGlued (Node.neck hJ (contDiff_const (c := z₀)) isOpen_ball contDiffOn_id hg4) (Node.crData hJ (contDiff_const (c := z₀))) (Node.crData hJ (contDiff_const (c := z₀))) hℓ δ h0 hmono hβ hh a) m
      fun a => nodeSection hJ z₀ hℓ h0 hmono hβ m (hh m).choose a := by
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4) := mem_ball_self (by norm_num)
  let X := (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m
  let N₁ := Node.neck hJ (contDiff_const (c := z₀)) isOpen_ball contDiffOn_id hg4
  let D₁ := Node.crData hJ (contDiff_const (c := z₀))
  have c1 : Contracts (fun v k => fillLvl (nodeVarNeck hJ z₀) (nodeVarData hJ z₀) (nodeVarData hJ z₀) hℓ δ h0 hmono hβ m v ((hh m).choose + k)) (fun v => linFill (nodeVarNeck hJ z₀) (nodeVarData hJ z₀) (nodeVarData hJ z₀) hℓ δ h0 hmono hβ hh v m) 0 :=
    contracts_fillLvl _ _ _ hℓ δ h0 hmono hβ hh hz rfl m
  have c2 : Contracts (fun a k => fillLvl N₁ D₁ D₁ hℓ δ h0 hmono hβ m a ((hh m).choose + k)) (fun a => linFill N₁ D₁ D₁ hℓ δ h0 hmono hβ hh a m) 0 := contracts_fillLvl _ _ _ hℓ δ h0 hmono hβ hh hz rfl m
  obtain ⟨K, hK, c3⟩ := contracts_vars hℓ hβ (b₀ := (0 : ℂ × (ι → ℝ))) hz (ContinuousLinearMap.inr ℝ ℂ (ι → ℝ)) (fun b w => add_zero b.1) c1
  have hc : ContinuousAt (fun a : ℂ => ((a, 0) : ℂ × (ι → ℝ))) 0 := (continuous_id.prodMk continuous_const).continuousAt
  have c4 : Contracts (fun a k => fillLvl N₁ D₁ D₁ hℓ δ h0 hmono hβ m a ((hh m).choose + k)) (fun a => linFill (nodeVarNeck hJ z₀) (nodeVarData hJ z₀) (nodeVarData hJ z₀) hℓ δ h0 hmono hβ hh (a, 0) m) 0 := by
    have c0 := c1.comap (q₀ := (0 : ℂ)) hc
    refine contracts_congr c0 (Eventually.of_forall fun a => funext fun k => ?_)
    exact fillLvl_node hJ z₀ hℓ h0 hmono hβ hg4 m a _
  have c5 := tendsto_of_contracts c4 c2
  have c6 : Contracts (fun a (x : (ι → ℝ) × X) => nodeSection hJ z₀ hℓ h0 hmono hβ m (hh m).choose a x) (fun a => (K (a, 0)).coprod (linFill N₁ D₁ D₁ hℓ δ h0 hmono hβ hh a m)) 0 := by
    have c7 := c3.comap (q₀ := (0 : ℂ)) hc
    refine (contracts_congr c7 (Eventually.of_forall fun a => funext fun x => ?_)).perturb (squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) c5)
    · have e : ((a, (0 : ι → ℝ)) + ContinuousLinearMap.inr ℝ ℂ (ι → ℝ) x.1 : ℂ × (ι → ℝ)) = (a, x.1) := Prod.ext (add_zero a) (zero_add _)
      beta_reduce
      rw [e]; rfl
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      refine le_trans (le_of_eq (congrArg norm ?_)) (((linFill N₁ D₁ D₁ hℓ δ h0 hmono hβ hh a m - linFill (nodeVarNeck hJ z₀) (nodeVarData hJ z₀) (nodeVarData hJ z₀) hℓ δ h0 hmono hβ hh (a, 0) m).le_opNorm x.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _)))
      simp only [_root_.sub_apply, ContinuousLinearMap.coprod_apply]; abel
  exact NeckSection.of_fill (isCRNeck_node hJ (contDiff_const (c := z₀)) isOpen_ball contDiffOn_id hg4) hℓ h0 hmono hβ hh hz rfl _ (ContinuousLinearMap.id ℝ ℂ) (fun b _ => mem_univ _) (hK.comap hc rfl) c6

end Node

end SFT
