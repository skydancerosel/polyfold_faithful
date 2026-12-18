import GWMemoir.P1NN39
import GWMemoir.P1Glob2Trans
import GWMemoir.P1NN33

/-!
# Two ghost-bubble charts of one stratum: the input `offNN` of the family `P1GData2`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 and Theorem 3.13
(the transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` and the families of charts `P1GData2` (`GWMemoir.P1Glob2Data`,
`GWMemoir.P1Glob2Trans`).

The input `offNN` of `P1G2TransIn` asks, for two ghost-bubble charts `N_{s,j}`, `N_{s,j'}`
(`j < j'`) of the family, the local form `P1gScLocOff` of the transition at the points of the
overlap outside the overlap `V₁` of `N_{s,j}` with the smooth chart.  As for the older family
`P1GData` (`GWMemoir.p1g_offNN_of_near`), this is `P1NNScLocNear` of `GWMemoir.P1NN3` for the two
charts on the category of the family (**`p1g2_offNN_of_near`**, **`p1g2_offNN_of_near_all`**), and
by `GWMemoir.p1nn_near_of_fwd_inv` it follows from the three conditions of `GWMemoir.P1NN33`
(**`p1g2_offNN_of_halves`**).

`V₁` contains no point over `a = 0` (**`p1g2_V_N_ne_zero`**), so these are exactly the points
treated by `GWMemoir.p1nn_zero_slice` and the extension across `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **`P1NNScLocNear` for two ghost-bubble charts of `P1GData2` is the input `offNN`**: for the
charts `N_{s,j}`, `N_{s,j'}` (centres `c_{s,j}`, `c_{s,j'}`, radii `r_{s,j}`, `r_{s,j'}`) on the
category `p1g2Cat D` and `V₁` the overlap of `N_{s,j}` with the smooth chart. -/
theorem p1g2_offNN_of_near (s : Fin 3) (j j' : Fin nN)
    (H : P1NNScLocNear (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0)
      (hβ := Neck.isCutoff_stdCutoff) (haut := p1g2_haut D) s (D.hRN s j) (D.hSN s j)
      (D.hRN s j') (D.hSN s j') D.h1 (p1g2Sub D (.N s j)) (p1g2Sub D (.N s j'))
      (p1g2V D (.N s j))) :
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)) :=
  H

/-- **The input `offNN` of `P1G2TransIn` from `P1NNScLocNear` for every pair `j < j'`.** -/
theorem p1g2_offNN_of_near_all
    (H : ∀ s j j', j < j' →
      P1NNScLocNear (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0)
        (hβ := Neck.isCutoff_stdCutoff) (haut := p1g2_haut D) s (D.hRN s j) (D.hSN s j)
        (D.hRN s j') (D.hSN s j') D.h1 (p1g2Sub D (.N s j)) (p1g2Sub D (.N s j'))
        (p1g2V D (.N s j))) :
    ∀ s j j', j < j' →
      P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)) :=
  fun s j j' hjj => p1g2_offNN_of_near D s j j' (H s j j' hjj)

/-- **The input `offNN` from the three conditions of `GWMemoir.P1NN33`** (the overlap is a
neighbourhood of its points outside `V₁`, the forward half and the inverse half there) for every
pair `j < j'`. -/
theorem p1g2_offNN_of_halves
    (H : ∀ s j j', j < j' →
      P1nnOpenOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)) ∧
      P1nnFwdOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)) ∧
      P1nnInvOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j))) :
    ∀ s j j', j < j' →
      P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)) := by
  intro s j j' hjj
  obtain ⟨hV, hF, hI⟩ := H s j j' hjj
  exact p1g2_offNN_of_near D s j j'
    (p1nn_near_of_fwd_inv (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0)
      (hβ := Neck.isCutoff_stdCutoff) (haut := p1g2_haut D) s (D.hRN s j) (D.hSN s j)
      (D.hRN s j') (D.hSN s j') D.h1 (p1g2Sub D (.N s j)) (p1g2Sub D (.N s j')) hV hF hI)

/-- **The overlap of `N_{s,j}` with the smooth chart has no point over `a = 0`.** -/
theorem p1g2_V_N_ne_zero (s : Fin 3) (j : Fin nN) {q : (p1g2Psi D (.N s j)).O}
    (ha : q.down.1.1 = 0) : q ∉ p1g2V D (.N s j) :=
  p1nn_near_of_zero (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0)
    (hβ := Neck.isCutoff_stdCutoff) (haut := p1g2_haut D) s (D.hRN s j) (D.hSN s j) D.h1
    (p1g2Sub D (.N s j)) D.rSm_pos D.rSm_le (p1g2Sub D .sm) ha

/-- **Witness**: the three conditions hold for a chart with itself (`j' = j`), for every `V₁`
(`GWMemoir.p1nn_offHalves_self`). -/
theorem p1g2_offHalves_self (s : Fin 3) (j : Fin nN) (V₁ : Set (p1g2Psi D (.N s j)).O) :
    P1nnOpenOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j)) V₁ ∧
      P1nnFwdOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j)) V₁ ∧
      P1nnInvOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j)) V₁ :=
  p1nn_offHalves_self V₁

end Glob

end GWMemoir
