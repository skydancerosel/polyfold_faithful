import GWMemoir.SobInvGlued
import GWMemoir.NodeSecWitness

/-!
# A witness for the hypotheses of `GWMemoir.SobInvGlued`

The section `η = η_{(0, e₀)}` of the slice data `nodeSecWitness` (`GWMemoir.NodeSecWitness`) is
smooth and not constant, hence of class `(k, δ)` for every `k` and `δ < 2π`
(`sobInvSec_of_smooth`).  So the hypothesis `SobInvSec k δ η` of
`memoir_glued_regular_node_sob` is satisfiable by a non-constant section, and the theorem applies
to it on `twoSpheres` and on every `S_a`, `0 < |a| < 1/2`.

The witness is smooth.  A section of class `H^3` that is not smooth would need the weak
derivatives of `C^k` functions times a cut-off on the cylinder; the library has them for smooth
functions only (`ChartChange`), so a non-smooth witness is not given here.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology

noncomputable section

namespace GWMemoir

open Polyfold Neck

/-- **The witness**: `η_{(0, e₀)}` of `nodeSecWitness` is of class `(k, δ)` for `δ < 2π` and is
not constant. -/
theorem sobInv_witness (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) :
    SobInvSec k δ (nodeSecWitness.eta (0, nodeSecTheta)) ∧
      ∃ z z', nodeSecWitness.eta (0, nodeSecTheta) z ≠ nodeSecWitness.eta (0, nodeSecTheta) z' :=
  ⟨sobInvSec_of_smooth (NodeSecData.eta_smooth _) hδ,
    NodeSecData.eta_nonconst _ nodeSecTheta_ne⟩

/-- **The witness in `memoir_glued_regular_node_sob`**: for the non-constant section
`η_{(0, e₀)}`, the glued map on `S_{1/4}` is of local class `H^k` at every point. -/
theorem sobInv_witness_regular (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) (x : S2) :
    ∃ (h0 : (1 / 4 : ℂ) ≠ 0) (h1 : ‖(1 / 4 : ℂ)‖ < 1 / 2),
      (nodeSa_surf (1 / 4) h0 h1).IsHlocNear (E := E2) k
        (nodeSec_u stdCutoff (1 / 4) 0 (nodeSecWitness.eta (0, nodeSecTheta))) x := by
  have h0 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have h1 : ‖(1 / 4 : ℂ)‖ < 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num
  exact ⟨h0, h1, ((memoir_glued_regular_node_sob isCutoff_stdCutoff 0
    (sobInv_witness k hδ).1).2 _ h0 h1).2.2.2 x⟩

end GWMemoir
