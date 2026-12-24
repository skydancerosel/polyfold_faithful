import SFT.Building.EndOrbit
import SFT.Building.EndSpacesExample
import GWMemoir.GwIsoTorusSurf

/-!
# Surfaces on which the operator is sc-Fredholm: three punctures, genus one, nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3 and Definition 18.21.  Examples for
`isScFredholm_of_ends` which are not cylinders.

* `sphereThree`: the sphere with three punctures; `isScFredholm_sphereThree`.
* `torusOne`: a torus `ℂ/Λ` with one puncture; the surface is compact, connected and not simply connected; `isScFredholm_torusOne`.
* `isScFredholm_twoSystem`: two spheres with three punctures and one nodal pair, with different weights at the punctures and at the nodal points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open EndSystem.EndBundle in
/-- The statement of the examples: `h ↦ ∂̄h` in the trivial bundle `X × ℂ^k` is sc-Fredholm on the spaces of `W`, with an index which does not depend
on the level. -/
def ConstFredholm {X : NodedSurface} (W : EndSystem X) : Prop :=
  ∀ (k ℓ : ℕ) (hℓ : 2 ≤ ℓ),
    ∃ T : ScOperator (sec (isMatched_const W (cxE k).J (cxE k).sq) (ℓ + 1) (by omega)) ((EndSystem.EndBundle.const W (cxE k).J (cxE k).sq).sp ℓ hℓ),
      (∀ m v y, (EndSystem.EndBundle.const W (cxE k).J (cxE k).sq).ev hℓ m y (T m v) =
        (EndSystem.EndBundle.const W (cxE k).J (cxE k).sq).dbar (fun z => sev (isMatched_const W (cxE k).J (cxE k).sq) (by omega) m z v) y) ∧
      Polyfold.IsScFredholm T ∧ ∀ m, (T m).IsFredholm ∧ fredholmIndex (T m) = fredholmIndex (T 0)

theorem constFredholm {X : NodedSurface} (W : EndSystem X) : ConstFredholm W := fun k _ hℓ => isScFredholm_const W k hℓ

variable {d : ℕ → ℝ} (h0 : 0 < d 0) (hm : StrictMono d) (h2 : ∀ m, d m < 2 * Real.pi)

lemma spheres_nodes (I : Type) [Finite I] : (spheres I).nodes = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, hq, _⟩ => hq

/-- **The sphere with the punctures `0`, `1`, `∞`.** -/
def sphereThree : EndSystem (spheres Unit) :=
  punctured (spheres Unit) {sp () zeroS, sp () oneS, sp () inftyS} (toFinite _) (fun _ hp => by
    rw [spheres_nodes] at hp; exact hp.elim) h0 hm h2

theorem isScFredholm_sphereThree : (sphereThree h0 hm h2).pts.ncard = 3 ∧ ConstFredholm (sphereThree h0 hm h2) := by
  refine ⟨?_, constFredholm _⟩
  have h : (sphereThree h0 hm h2).pts = {sp () zeroS, sp () oneS, sp () inftyS} := by
    ext x
    simp [EndSystem.pts, sphereThree, punctured, spheres_nodes]
  rw [h, ncard_eq_three]
  exact ⟨_, _, _, fun h => oneS_ne_zeroS (sp_inj.1 h).2.symm, fun h => zeroS_ne_inftyS (sp_inj.1 h).2, fun h => oneS_ne_inftyS (sp_inj.1 h).2, rfl⟩

/-- **A torus** `ℂ/Λ`, obtained by gluing a sphere at a pair of its points, with one puncture. -/
def torusOne : EndSystem (NodedSurface.ofNodal (gwIsoT_surf gwIsoT_quarter_ne gwIsoT_norm_quarter)) :=
  punctured _ {(gwIsoT_surf gwIsoT_quarter_ne gwIsoT_norm_quarter).marked 0} (finite_singleton _) (fun _ hp => hp.elim) h0 hm h2

/-- The surface is compact, connected and not simply connected, without nodal pairs. -/
theorem isScFredholm_torusOne : ConnectedSpace (NodedSurface.ofNodal (gwIsoT_surf gwIsoT_quarter_ne gwIsoT_norm_quarter)).S ∧
    ¬ SimplyConnectedSpace (NodedSurface.ofNodal (gwIsoT_surf gwIsoT_quarter_ne gwIsoT_norm_quarter)).S ∧
    (NodedSurface.ofNodal (gwIsoT_surf gwIsoT_quarter_ne gwIsoT_norm_quarter)).nodes = ∅ ∧ ConstFredholm (torusOne h0 hm h2) := by
  obtain ⟨-, h2', h3, -, -, -, -, h4, -⟩ := gwIsoT_surf_spec gwIsoT_quarter_ne gwIsoT_norm_quarter
  exact ⟨h2', h4, h3, constFredholm _⟩

/-- **Two spheres with three punctures and a nodal pair**, with different weights at the punctures and at the nodal points. -/
theorem isScFredholm_twoSystem : ConstFredholm twoSystem := constFredholm _

end SFT
