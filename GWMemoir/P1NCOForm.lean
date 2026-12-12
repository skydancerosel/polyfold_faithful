import GWMemoir.P1NCOChart
import GWMemoir.P1NCBBlk

/-!
# The form of the Cauchy–Riemann operator along the centre of a ghost-bubble chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), §1.2
(p. 7: the fibre of `W` over `u`) and Proposition 4.23 (p. 118), for genus `0`, three marked
points, `Q = ℙ¹ = S²`, `J = jStd`, at the centre `u₀ = p1NFold` of the chart of a stratum
`D_{ij}`.

For a section `η` along `u₀` the form `p1ncoForm η` along `u₀` is

* on the main sphere, at `y`: `½ (L + J̃ L J̃)`, `L` the derivative at `ψ_y(y)` of the reading of
  the vector field `η` in the chart `ψ_y` of `S²` (`p1ncoTwS`);
* on the ghost sphere: `½ (dη + J₀ dη j)`.

It is anti-linear at every point.  By `p1ncoTwS_change` its reading in the chart of a disc `i`
is `½ (L + J₀ L j̃)` with `L` the derivative of the reading of `η` in that chart
(`p1nckTw i η p`), and at the points of the necks it is `Γ ∘ ½ (dζ + J₀ dζ j)`,
`ζ = χ Γ⁻¹ η`.  These are the expressions of the rows of `p1nclOp`.

## Main results

* `p1ncoForm`, **`p1ncoForm_anti`**;
* **`p1ncoForm_disc`**: `formAt u₀ z_i (p1ncoForm η) (z_i(p)) = ½ p1nckTw i η p`;
* **`p1ncoForm_neck`**: `p1ncoForm η = χ Γ ∘ ½ (dζ + J₀ dζ j)` at the points of the necks;
* **`p1ncoForm_isFormRep`**: for a continuous section `η` with blocks `v`, the tuple
  `p1nclOp v` is the tuple of representatives of `p1ncoForm η`;
* **`p1nclOp_mem_fibre`**: `p1nclOp` maps `E_{u₀}` (and all the sections of class `(3, δ₀)`
  along `u₀`) into the fibre at `u₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The form -/

/-- **The form `∂̄ η` along `u₀`** of a section `η` along `u₀`: on the main sphere the
anti-linear part of the derivative of the vector field `η`, read at `y` in the chart `ψ_y`; on
the ghost sphere `½ (dη + J₀ dη j)`. -/
def p1ncoForm (η : Section E2 twoSpheres) : Form E2 twoSpheres :=
  fun y => Sum.elim (fun y' : S2 => (1 / 2 : ℝ) • p1ncoTwS (p1ncMain η) y' y')
    (fun y' : S2 => projF p1ncJ0 (dForm η) (Sum.inr y')) y

lemma p1ncoForm_inl (η : Section E2 twoSpheres) (y : S2) :
    p1ncoForm η (Sum.inl y) = (1 / 2 : ℝ) • p1ncoTwS (p1ncMain η) y y := rfl

lemma p1ncoForm_inr (η : Section E2 twoSpheres) (y : S2) :
    p1ncoForm η (Sum.inr y) = projF p1ncJ0 (dForm η) (Sum.inr y) := rfl

/-- The reading of `jStd` in the chart `ψ_y` at `y` is `jStd` at `y`. -/
lemma p1nco_s2J_self (y : S2) (w : E2) :
    s2J jStd y (extChartAt 𝓘(ℝ, E2) y y) w = jStdMap y w := by
  have h := p1k_tcc_j (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y) w
  rw [tangentCoordChange_self (mem_extChartAt_source _),
    tangentCoordChange_self (mem_extChartAt_source _)] at h
  exact h.symm

lemma p1nco_projF_apply (J₀ : E2 →L[ℝ] E2) (ξ : Form E2 twoSpheres) (y : twoSpheres.S) (w : E2) :
    projF J₀ ξ y w = (1 / 2 : ℝ) • (ξ y w + J₀ (ξ y (twoSpheres.j.J y w))) := rfl

/-- **The form is anti-linear at every point.** -/
theorem p1ncoForm_anti (η : Section E2 twoSpheres) :
    IsAntiOff jStd twoSpheres p1NFold (p1ncoForm η) := by
  intro x _
  rcases x with y | y
  · refine (NodalSurface.mem_antiLinearForms jStd twoSpheres).2 fun v => ?_
    have hJ : ∀ w, jStdMap y w = s2J jStd y (extChartAt 𝓘(ℝ, E2) y y) w := fun w =>
      (p1nco_s2J_self y w).symm
    set J := s2J jStd y (extChartAt 𝓘(ℝ, E2) y y) with hJdef
    set L := fderiv ℝ (s2C y (p1ncMain η)) (extChartAt 𝓘(ℝ, E2) y y) with hLdef
    have hsq : ∀ w, J (J w) = -w := fun w => p1nck_s2J_sq y _ w
    change jStdMap y ((1 / 2 : ℝ) • (L v + J (L (J v)))) =
      -((1 / 2 : ℝ) • (L (jStdMap y v) + J (L (J (jStdMap y v)))))
    rw [hJ, hJ v, map_smul, map_add, hsq, hsq, map_neg, map_neg]
    module
  · have h := projF_mem jStd (pt 2 : S2) (dForm η) (Sum.inr y : twoSpheres.S)
    have e : jStd.J (pt 2 : S2) = p1ncJ0 := ContinuousLinearMap.ext p1ncg_j_pt
    rw [e] at h
    exact h

/-! ## 2. The discs -/

/-- The form on the main sphere, read in the chart `ψ_z`. -/
theorem p1ncoForm_formAt_inl (η : Section E2 twoSpheres) {z y : S2}
    (hys : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    formAt p1NFold (Sum.inl z : twoSpheres.S) (p1ncoForm η) (Sum.inl y) =
      (1 / 2 : ℝ) • p1ncoTwS (p1ncMain η) z y := by
  have hch := p1ncoTwS_change (p1ncMain η) hys (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y)
  ext1 w
  have e1 : tangentCoordChange 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl y) (Sum.inl y) =
      tangentCoordChange 𝓘(ℝ, E2) z y y :=
    tangentCoordChange_inl (I := 𝓘(ℝ, E2)) (M' := S2) z y y
  change tangentCoordChange 𝓘(ℝ, E2) y z y (((1 / 2 : ℝ) • p1ncoTwS (p1ncMain η) y y)
    (tangentCoordChange 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl y) (Sum.inl y) w)) = _
  rw [e1]
  have h2 := congrArg (fun S : E2 →L[ℝ] E2 => S w) hch
  simp only [ContinuousLinearMap.comp_apply] at h2
  rw [smul_apply, map_smul, h2, s2_tcc_inv' z y hys]
  rfl

/-- The form on the ghost sphere, read in the chart `ψ_z`. -/
theorem p1ncoForm_formAt_inr (η : Section E2 twoSpheres) {z y : S2}
    (hys : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (w : E2) :
    formAt p1NFold (Sum.inr z : twoSpheres.S) (p1ncoForm η) (Sum.inr y) w =
      (1 / 2 : ℝ) • (fderiv ℝ (p1nckC (Sum.inr z) η) (extChartAt 𝓘(ℝ, E2) z y) w +
        p1ncJ0 (fderiv ℝ (p1nckC (Sum.inr z) η) (extChartAt 𝓘(ℝ, E2) z y)
          (jMat (X := twoSpheres) (Sum.inr z) (Sum.inr y) w))) := by
  set g : E2 → E2 := p1nckC (Sum.inr z) η with hg
  have hev : (η ∘ Sum.inr) =ᶠ[𝓝 y] g ∘ extChartAt 𝓘(ℝ, E2) z := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) z).mem_nhds hys] with y' hy'
    have e := congrFun (p1nckC_inr z η) (extChartAt 𝓘(ℝ, E2) z y')
    rw [(extChartAt 𝓘(ℝ, E2) z).left_inv hy'] at e
    exact e.symm
  have hM : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) η (Sum.inr y : twoSpheres.S) =
      (fderiv ℝ g (extChartAt 𝓘(ℝ, E2) z y)).comp (tangentCoordChange 𝓘(ℝ, E2) y z y) := by
    erw [mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M := S2) η y]
    exact p1nco_mfderiv_chart hys hev
  have hM' : ∀ w, dForm η (Sum.inr y : twoSpheres.S) w =
      fderiv ℝ g (extChartAt 𝓘(ℝ, E2) z y) (tangentCoordChange 𝓘(ℝ, E2) y z y w) := by
    intro w
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) η (Sum.inr y : twoSpheres.S) w = _
    rw [hM]
    rfl
  have e1 : tangentCoordChange 𝓘(ℝ, E2) (Sum.inr z : S22) (Sum.inr y) (Sum.inr y) =
      tangentCoordChange 𝓘(ℝ, E2) z y y :=
    tangentCoordChange_inr (I := 𝓘(ℝ, E2)) (M := S2) z y y
  have e2 : tangentCoordChange 𝓘(ℝ, E2) (Sum.inr y : S22) (Sum.inr z) (Sum.inr y) =
      tangentCoordChange 𝓘(ℝ, E2) y z y :=
    tangentCoordChange_inr (I := 𝓘(ℝ, E2)) (M := S2) y z y
  change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2)
      ((1 / 2 : ℝ) • (dForm η (Sum.inr y : twoSpheres.S)
          (tangentCoordChange 𝓘(ℝ, E2) (Sum.inr z : S22) (Sum.inr y) (Sum.inr y) w) +
        p1ncJ0 (dForm η (Sum.inr y : twoSpheres.S) (jStdMap y
          (tangentCoordChange 𝓘(ℝ, E2) (Sum.inr z : S22) (Sum.inr y) (Sum.inr y) w))))) =
      (1 / 2 : ℝ) • (fderiv ℝ g (extChartAt 𝓘(ℝ, E2) z y) w +
        p1ncJ0 (fderiv ℝ g (extChartAt 𝓘(ℝ, E2) z y)
          (tangentCoordChange 𝓘(ℝ, E2) (Sum.inr y : S22) (Sum.inr z) (Sum.inr y)
            (jStdMap y (tangentCoordChange 𝓘(ℝ, E2) (Sum.inr z : S22) (Sum.inr y) (Sum.inr y)
              w)))))
  rw [tangentCoordChange_self (mem_extChartAt_source _), e1, e2, hM', hM',
    s2_tcc_inv' z y hys]

section Disc

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

lemma p1ncoForm_disc_inl (η : Section E2 twoSpheres) (i : Fin A.nd) (p : ℝ × ℝ) {z : S2}
    (hci : A.center i = Sum.inl z) :
    formAt p1NFold (A.center i) (p1ncoForm η) (twoSpheres.discPt (A.center i) (A.ε i) p) =
      (1 / 2 : ℝ) • p1nckTw i η p := by
  have hys : sphere3.discPt z (A.ε i) p ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
    discPt_mem_source sphere3_chartsOnto z _ p
  have hpl : extChartAt 𝓘(ℝ, E2) z (sphere3.discPt z (A.ε i) p) = sphere3.place z (A.ε i) p :=
    extChartAt_discPt sphere3_chartsOnto z _ p
  have hTw : p1nckTw i η p = p1ncoTwS (p1ncMain η) z (sphere3.discPt z (A.ε i) p) := by
    have h0 : s2J jStd (p1NFold (Sum.inl z)) 0 = s2J jStd z (sphere3.place z (A.ε i) p) := by
      obtain ⟨b, -, hJ⟩ := S2DegLin.s2J_rot_const z
      change s2J jStd z 0 = _
      rw [hJ, hJ]
    rw [p1nckTw_eq i η p hci, p1nckC_inl, p1nck_place_inl, p1nck_jMat_inl, h0, ← hpl]
    rfl
  calc formAt p1NFold (A.center i) (p1ncoForm η) (twoSpheres.discPt (A.center i) (A.ε i) p)
      = formAt p1NFold (Sum.inl z : twoSpheres.S) (p1ncoForm η)
          (Sum.inl (sphere3.discPt z (A.ε i) p)) := by rw [hci, discPt_inl_two]; rfl
    _ = (1 / 2 : ℝ) • p1ncoTwS (p1ncMain η) z (sphere3.discPt z (A.ε i) p) :=
        p1ncoForm_formAt_inl η hys
    _ = (1 / 2 : ℝ) • p1nckTw i η p := by rw [hTw]

lemma p1ncoForm_disc_inr (η : Section E2 twoSpheres) (i : Fin A.nd) (p : ℝ × ℝ) {z : S2}
    (hci : A.center i = Sum.inr z) :
    formAt p1NFold (A.center i) (p1ncoForm η) (twoSpheres.discPt (A.center i) (A.ε i) p) =
      (1 / 2 : ℝ) • p1nckTw i η p := by
  have hys : sphere3.discPt z (A.ε i) p ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
    discPt_mem_source sphere3_chartsOnto z _ p
  have hpl : extChartAt 𝓘(ℝ, E2) z (sphere3.discPt z (A.ε i) p) = sphere3.place z (A.ε i) p :=
    extChartAt_discPt sphere3_chartsOnto z _ p
  have hd := discPt_inr_two z (A.ε i) p
  have hTw : p1nckTw i η p = fderiv ℝ (p1nckC (Sum.inr z) η) (sphere3.place z (A.ε i) p) +
      p1ncJ0 ∘L fderiv ℝ (p1nckC (Sum.inr z) η) (sphere3.place z (A.ε i) p) ∘L
        jMat (X := twoSpheres) (Sum.inr z) (Sum.inr (sphere3.discPt z (A.ε i) p)) := by
    rw [p1nckTw_eq i η p hci, p1nck_place_inr, hd]
    rfl
  calc formAt p1NFold (A.center i) (p1ncoForm η) (twoSpheres.discPt (A.center i) (A.ε i) p)
      = formAt p1NFold (Sum.inr z : twoSpheres.S) (p1ncoForm η)
          (Sum.inr (sphere3.discPt z (A.ε i) p)) := by rw [hci, hd]; rfl
    _ = (1 / 2 : ℝ) • p1nckTw i η p := by
        ext1 w
        rw [p1ncoForm_formAt_inr η hys w, hpl, hTw]
        rfl

/-- **The form in the chart of a disc**: `formAt u₀ z_i (p1ncoForm η) (z_i(p)) = ½ (L + J₀ L j̃)`,
`L` the derivative of the reading of `η` in the chart of the disc `i`. -/
theorem p1ncoForm_disc (η : Section E2 twoSpheres) (i : Fin A.nd) (p : ℝ × ℝ) :
    formAt p1NFold (A.center i) (p1ncoForm η) (twoSpheres.discPt (A.center i) (A.ε i) p) =
      (1 / 2 : ℝ) • p1nckTw i η p := by
  rcases hci : A.center i with z | z
  · exact hci ▸ p1ncoForm_disc_inl η i p hci
  · exact hci ▸ p1ncoForm_disc_inr η i p hci

end Disc

/-! ## 3. The necks -/

section Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- At a point of the main sphere in the chart at `e₂` near which `χ = 1`, the form is
`Γ ∘ ½ (dζ + J₀ dζ j)`, `ζ = χ Γ⁻¹ η`. -/
lemma p1ncoForm_up_inl (η : Section E2 twoSpheres) {y : S2} (hsrc : y ∈ (φp).source)
    (hχ : ∀ᶠ y' in 𝓝 y, N.χ (Sum.inl y') = 1) :
    p1ncoForm η (Sum.inl y) =
      p1ncgUp N.χ (projF p1ncJ0 (dForm (p1ndDown N.χ η))) (Sum.inl y : twoSpheres.S) := by
  set ζ := p1ndDown N.χ η with hζ
  set ξ := p1ncMain η with hξ
  set L := fderiv ℝ (s2C (pt 2) ξ) (φp y) with hL
  have hχ1 : N.χ (Sum.inl y) = 1 := hχ.self_of_nhds
  have hev : (ζ ∘ Sum.inl) =ᶠ[𝓝 y] s2C (pt 2) ξ ∘ φp := by
    filter_upwards [hχ, (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hsrc]
      with y' h1 h2
    change N.χ (Sum.inl y') • tangentCoordChange 𝓘(ℝ, E2) y' (pt 2 : S2) y' (η (Sum.inl y')) =
      s2C (pt 2) (p1ncMain η) (φp y')
    rw [h1, one_smul]
    simp only [s2C]
    rw [(φp).left_inv h2]
    rfl
  have hM : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ (Sum.inl y : twoSpheres.S) =
      L.comp (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y) := by
    erw [mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M' := S2) ζ y]
    exact p1nco_mfderiv_chart hsrc hev
  have hM' : ∀ w, dForm ζ (Sum.inl y : twoSpheres.S) w =
      L (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w) := by
    intro w
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ (Sum.inl y : twoSpheres.S) w = _
    rw [hM]
    rfl
  have hch := p1ncoTwS_change ξ hsrc (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y)
  ext1 w
  have h2 : p1ncoTwS ξ y y w = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
      (p1ncoTwS ξ (pt 2) y (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w)) := by
    have h := congrArg (fun S : E2 →L[ℝ] E2 =>
      S (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w)) hch
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [s2_tcc_inv (pt 2) y hsrc] at h
    exact h
  have h3 : p1ncoTwS ξ (pt 2) y (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w) =
      L (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w) +
        p1ncJ0 (L (p1ncJ0 (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w))) := by
    unfold p1ncoTwS
    rw [p1ncJ0_eq]
    rfl
  change ((1 / 2 : ℝ) • p1ncoTwS ξ y y) w =
    N.χ (Sum.inl y) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
      ((1 / 2 : ℝ) • (dForm ζ (Sum.inl y : twoSpheres.S) w +
        p1ncJ0 (dForm ζ (Sum.inl y : twoSpheres.S) (jStdMap y w))))
  rw [hχ1, one_smul, hM', hM', p1k_tcc_j hsrc, p1ncJ0_eq, smul_apply, h2, h3, map_smul]

/-- On the ghost sphere the form is `½ (dζ + J₀ dζ j)`, `ζ = χ Γ⁻¹ η`. -/
lemma p1ncoForm_up_inr (η : Section E2 twoSpheres) (y : S2) :
    p1ncoForm η (Sum.inr y) =
      p1ncgUp N.χ (projF p1ncJ0 (dForm (p1ndDown N.χ η))) (Sum.inr y : twoSpheres.S) := by
  set ζ := p1ndDown N.χ η with hζ
  have hev : ζ =ᶠ[𝓝 (Sum.inr y : twoSpheres.S)] η := by
    have ho : IsOpen (range (Sum.inr : S2 → S22)) := isOpen_range_inr
    filter_upwards [ho.mem_nhds ⟨y, rfl⟩] with x hx
    obtain ⟨y', rfl⟩ := hx
    change N.χ (Sum.inr y') • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2)
      (η (Sum.inr y')) = η (Sum.inr y')
    rw [N.ghost, one_smul]
    exact tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source (pt 2 : S2))
  have hM : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ζ (Sum.inr y : twoSpheres.S) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) η (Sum.inr y : twoSpheres.S) := hev.mfderiv_eq
  have hd : dForm ζ (Sum.inr y : twoSpheres.S) = dForm η (Sum.inr y : twoSpheres.S) := hM
  ext1 w
  change projF p1ncJ0 (dForm η) (Sum.inr y : twoSpheres.S) w =
    N.χ (Sum.inr y) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2)
      ((1 / 2 : ℝ) • (dForm ζ (Sum.inr y : twoSpheres.S) w +
        p1ncJ0 (dForm ζ (Sum.inr y : twoSpheres.S) (jStdMap y w))))
  rw [N.ghost, one_smul, tangentCoordChange_self (mem_extChartAt_source _), hd]
  rfl

include hA in
/-- **The form at the points of the necks**: `p1ncoForm η = χ Γ ∘ ½ (dζ + J₀ dζ j)`,
`ζ = χ Γ⁻¹ η`. -/
theorem p1ncoForm_neck (η : Section E2 twoSpheres) (j : Fin A.nn) {p : ℝ × ℝ}
    (hp : A.s0 j < p.1) :
    p1ncoForm η (twoSpheres.polar (A.hol j) p) =
      p1ncgUp N.χ (projF p1ncJ0 (dForm (p1ndDown N.χ η))) (twoSpheres.polar (A.hol j) p) := by
  have hχ := p1nck_chi_one N j hp
  have hsrc := p1NFold_polar hA j p
  rcases hy : twoSpheres.polar (A.hol j) p with y | y
  · rw [hy] at hχ hsrc
    exact p1ncoForm_up_inl N η hsrc ((continuous_inl.continuousAt (x := y)).eventually hχ)
  · exact p1ncoForm_up_inr N η y

end Neck

/-! ## 4. The representatives -/

section Rep

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {η : Section E2 twoSpheres} {v : (blocks A δ h0 hmono) 0}

/-- **The rows of `p1nclOp` are the representatives of one form**: for a continuous section `η`
along `u₀` with blocks `v`, `p1nclOp v` is the tuple of representatives of `p1ncoForm η` in the
atlas at `u₀`. -/
theorem p1ncoForm_isFormRep (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v) :
    IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) (p1ncoForm η)
      (p1nclOp N hA δ h0 hmono 0 v) := by
  refine ⟨fun (i : Fin A.nd) d k => ?_, fun (j : Fin A.nn) k => ?_⟩
  · filter_upwards [p1nclOp_disc_rep N hA δ h0 hmono hc hr i d k, ae_disc_or_ext] with p h1 hp
    change (H.val ((p1nclOp N hA δ h0 hmono 0 v).1 (i, d, k)) : ℝ × ℝ → ℝ) p =
      discCut p * crd k (formAt p1NFold (A.center i) (p1ncoForm η)
        (twoSpheres.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single d 1))
    rw [h1, p1ncoForm_disc]
    rcases hp.2 with hpD | hpE
    · have hrow := p1nck_row_eq hA i d k η (discD_sub_closedDisc hpD)
        (fun k => p1nck_differentiableAt_cU hA δ h0 hmono hc hr i k hpD)
      have hcr : crd k (((1 / 2 : ℝ) • p1nckTw i η p) (EuclideanSpace.single d 1)) =
          (1 / 2 : ℝ) * crd k (p1nckTw i η p (EuclideanSpace.single d 1)) := by
        rw [smul_apply, ← crdL_apply, map_smul, smul_eq_mul, crdL_apply]
      have hs : ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t p *
          (discCut p * ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i t.2 η) p (dir2 t.1))) =
          discCut p * ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), p1nclPCoef A (i, d, k) t p *
            ((A.ε i)⁻¹ * fderiv ℝ (cU (p1NAtlas A hA) i t.2 η) p (dir2 t.1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [hcr, ← hrow, hs]
      ring
    · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
      simp [h0']
  · refine (p1nclOp_neck_rep N hA δ h0 hmono hc hr j k).trans (Eventually.of_forall fun p => ?_)
    rw [← p1ncgUp_formNeckRep N.cut hA (projF p1ncJ0 (dForm (p1ndDown N.χ η))) j k]
    by_cases hp : A.s0 j < p.1
    · change Real.smoothTransition (p.1 - A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (p1NFold (twoSpheres.polar (A.hol j) p)) (p1NFold (A.node j))
          (p1NFold (twoSpheres.polar (A.hol j) p))
          (p1ncgUp N.χ (projF p1ncJ0 (dForm (p1ndDown N.χ η))) (twoSpheres.polar (A.hol j) p)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) p (1, 0)))) =
        Real.smoothTransition (p.1 - A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (p1NFold (twoSpheres.polar (A.hol j) p)) (p1NFold (A.node j))
          (p1NFold (twoSpheres.polar (A.hol j) p))
          (p1ncoForm η (twoSpheres.polar (A.hol j) p)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) p (1, 0))))
      rw [p1ncoForm_neck N hA η j hp]
    · have h0' : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      change Real.smoothTransition (p.1 - A.s0 j) * _ = Real.smoothTransition (p.1 - A.s0 j) * _
      rw [h0', zero_mul, zero_mul]

/-- **`p1nclOp` maps the sections of class `(3, δ₀)` along `u₀` into the fibre at `u₀`.** -/
theorem p1nclOp_mem_fibre (hv : v ∈ p1NFu hA δ h0 hmono) :
    p1nclOp N hA δ h0 hmono 0 v ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono := by
  obtain ⟨η, hc, -, hr⟩ := (mem_p1NFu_iff hA δ h0 hmono).1 hv
  exact formsSub_le jStd (p1NAtlas A hA) δ h0 hmono
    ⟨p1ncoForm η, p1ncoForm_anti η, p1ncoForm_isFormRep N hA δ h0 hmono hc hr⟩

end Rep

end GWMemoir
