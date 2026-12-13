import GWMemoir.NTForm
import GWMemoir.P1NCOForm

/-!
# The form along the centre on `sphTree2` is the form of the ghost-bubble chart

`sphTree2.X` and `twoSpheres` have the same underlying manifold and complex structure, and
`ntCentre2.fold = p1NFold` (`ntCentre2_fold`).  **`ntForm_sphTree2`**: for every section `η`,
`ntForm ntCentre2 η = p1ncoForm η` (`GWMemoir.P1NCOForm`): on the main sphere both are the
anti-linear part of the derivative of the vector field `η` read in the chart `ψ_y` at `y`, on the
ghost sphere both are `½ (dη + J₀ dη j)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-- On the main sphere: `ntForm ntCentre2 η (inl x) = ½ p1ncoTwS (p1ncMain η) x x`. -/
lemma ntForm_sphTree2_inl (η : Section E2 sphTree2.X) (x : S2) :
    ntForm ntCentre2 η (Sum.inl x) = p1ncoForm η (Sum.inl x) := by
  have hf : ∀ y : S2, ntCentre2.fold (Sum.inl y : sphTree2.X.S) = y := fun y =>
    congrFun ntCentre2_fold (Sum.inl y)
  have hrd : ntRd ntCentre2.fold x (Sum.inl x : sphTree2.X.S) η = s2C x (p1ncMain η) := by
    funext x'
    have e : (extChartAt 𝓘(ℝ, E2) (Sum.inl x : sphTree2.X.S)).symm x' =
        Sum.inl ((extChartAt 𝓘(ℝ, E2) x).symm x') :=
      congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) x) x'
    unfold ntRd
    erw [e]
    rw [hf]
    rfl
  have hpt : extChartAt 𝓘(ℝ, E2) (Sum.inl x : sphTree2.X.S) (Sum.inl x) =
      extChartAt 𝓘(ℝ, E2) x x := extChartAt_inl_apply (I := 𝓘(ℝ, E2)) (M' := S2)
  have hJ : s2J jStd x (extChartAt 𝓘(ℝ, E2) x x) = jStdMap x :=
    ContinuousLinearMap.ext (p1nco_s2J_self x)
  unfold ntForm
  rw [hf]
  change _ = (1 / 2 : ℝ) • p1ncoTwS (p1ncMain η) x x
  congr 1
  unfold ntTwAt p1ncoTwS
  rw [hrd]
  erw [hpt]
  erw [nt_jMat_self (X := sphTree2.X) (Sum.inl x)]
  rw [hJ, nt_s2J_zero]
  rfl

/-- On the ghost sphere: `ntForm ntCentre2 η (inr x) = projF p1ncJ0 (dForm η) (inr x)`. -/
lemma ntForm_sphTree2_inr (η : Section E2 sphTree2.X) (x : S2) :
    ntForm ntCentre2 η (Sum.inr x) = p1ncoForm η (Sum.inr x) := by
  have h2 : ntCentre2.fold (Sum.inr x : sphTree2.X.S) = pt 2 := by
    rw [ntCentre2_fold]; rfl
  have hup := ntForm_up ntCentre2 η (χ := fun _ => 1) (y := Sum.inr x)
    (Eventually.of_forall fun _ => rfl) (by rw [h2]; exact mem_extChartAt_source _)
  have hev : ntDown ntCentre2 (fun _ => (1 : ℝ)) η =ᶠ[𝓝 (Sum.inr x : sphTree2.X.S)] η := by
    have ho : IsOpen (range (Sum.inr : S2 → S22)) := isOpen_range_inr
    filter_upwards [ho.mem_nhds ⟨x, rfl⟩] with y hy
    obtain ⟨y', rfl⟩ := hy
    have h2' : ntCentre2.fold (Sum.inr y' : sphTree2.X.S) = pt 2 := by
      rw [ntCentre2_fold]; rfl
    change (1 : ℝ) • tangentCoordChange 𝓘(ℝ, E2) (ntCentre2.fold (Sum.inr y'))
      (pt 2 : S2) (ntCentre2.fold (Sum.inr y')) (η (Sum.inr y')) = η (Sum.inr y')
    rw [one_smul, h2', tangentCoordChange_self (mem_extChartAt_source _)]
  have hd : dForm (ntDown ntCentre2 (fun _ => (1 : ℝ)) η) (Sum.inr x : sphTree2.X.S) =
      dForm η (Sum.inr x : sphTree2.X.S) := hev.mfderiv_eq
  rw [hup]
  change _ = projF p1ncJ0 (dForm η) (Sum.inr x : sphTree2.X.S)
  ext1 w
  change (1 : ℝ) • ntGam ntCentre2 (Sum.inr x) ((1 / 2 : ℝ) •
      (dForm (ntDown ntCentre2 (fun _ => (1 : ℝ)) η) (Sum.inr x : sphTree2.X.S) w +
        p1ncJ0 (dForm (ntDown ntCentre2 (fun _ => (1 : ℝ)) η) (Sum.inr x : sphTree2.X.S)
          (sphTree2.X.j.J (Sum.inr x) w)))) = _
  rw [one_smul, ntGam_of_eq ntCentre2 h2, hd]
  rfl

/-- **The form along the centre on `sphTree2` is the form `p1ncoForm` of the ghost-bubble
chart.** -/
theorem ntForm_sphTree2 (η : Section E2 sphTree2.X) : ntForm ntCentre2 η = p1ncoForm η := by
  funext y
  change S2 ⊕ S2 at y
  rcases y with x | x
  · exact ntForm_sphTree2_inl η x
  · exact ntForm_sphTree2_inr η x

end GWMemoir
