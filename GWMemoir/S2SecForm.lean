import GWMemoir.NcMSphere
import GWMemoir.Fibres

/-!
# The Cauchy–Riemann section at a centre in `S²`, with the radial local addition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and p. 93,
for `sphere3`, the target `Q = S²` (`GWMemoir.NcMSphere`), an almost complex structure `J` of
`S²`, the local addition `ex(q, v) = (q + v)/‖q + v‖` of radial projection
(`ncM_localAddition`) and its complex transport `Γ` (`LocalAddition.transport`).

* `s2Fu J u η`: the form `y ↦ Γ(ex(u(y), η(y)), u(y))⁻¹ ∂̄_J(ex(u, η))(y)`, for a centre
  `u : S² → S²` and a section `η` of `u*TS²`;
* `s2Fu_zero`: `f_u(0) = ∂̄_J u`;
* **`s2Fu_id_zero`**: at the centre `u = id` and `J = jStd` (the complex structure of `sphere3`)
  the section vanishes at `0`, `∂̄(id) = 0`;
* **`s2Fu_mem`**: where `Γ(ex(u(y), η(y)), u(y))` is invertible, `f_u(η)(y)` is anti-linear for
  `(j, J(u(y)))`; `isUnit_transport_zero`: it is invertible at `η(y) = 0`;
  `s2Fu_isAntiOff`: if it is invertible at every point, `f_u(η)` lies in the fibre at `u`
  pointwise.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

variable (J : AlmostComplexStructure E2 S2)

/-- **The section at the centre `u`** (Memoir (4.2), p. 102), for `Q = S²` with the radial local
addition: `f_u(η)(y) = Γ(ex(u(y), η(y)), u(y))⁻¹ ∂̄_J(ex(u, η))(y)`. -/
def s2Fu (u : sphere3.S → S2) (η : Section E2 sphere3) : Form E2 sphere3 := fun y =>
  Ring.inverse (ncM_localAddition.transport J (u y) (η y)) ∘L
    sphere3.dbar J (fun x => ncM_localAddition.ex ⟨u x, η x⟩) y

/-- `f_u(0) = ∂̄_J u`. -/
theorem s2Fu_zero (u : sphere3.S → S2) : s2Fu J u 0 = sphere3.dbar J u := by
  funext y
  have e : (fun x => ncM_localAddition.ex ⟨u x, (0 : Section E2 sphere3) x⟩) = u :=
    funext fun x => ncM_localAddition.ex_zero (u x)
  have e2 : ncM_localAddition.transport J (u y) ((0 : Section E2 sphere3) y) =
      ContinuousLinearMap.id ℝ E2 := ncM_localAddition.transport_zero J (u y)
  simp only [s2Fu, e, e2]
  rw [← ContinuousLinearMap.one_def, Ring.inverse_one, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]

/-- The identity of `sphere3` is holomorphic for `jStd`: `∂̄(id) = 0`. -/
theorem dbar_ncMU : sphere3.dbar jStd ncMU = 0 := by
  funext y
  have hT : sphere3.Tu ncMU y = ContinuousLinearMap.id ℝ E2 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y = _
    exact mfderiv_id
  have hsq := jStdMap_sq y
  ext1 v
  simp only [NodalSurface.dbar, hT, ContinuousLinearMap.id_comp, Pi.zero_apply,
    _root_.zero_apply]
  change (1 / 2 : ℝ) • (v + jStdMap y (jStdMap y v)) = 0
  have h := congrArg (fun L => L v) hsq
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply] at h
  rw [h, add_neg_cancel, smul_zero]

/-- **At the centre `u = id` with `J = jStd`, the section vanishes at `0`.** -/
theorem s2Fu_id_zero : s2Fu jStd ncMU 0 = 0 := by
  rw [s2Fu_zero, dbar_ncMU]

/-- `Γ(u, u) = id` is invertible. -/
theorem isUnit_transport_zero (q : S2) :
    IsUnit (ncM_localAddition.transport J q 0) := by
  rw [ncM_localAddition.transport_zero J q, ← ContinuousLinearMap.one_def]
  exact isUnit_one

/-- **`f_u(η)(y)` is anti-linear for `(j, J(u(y)))`** where the transport is invertible. -/
theorem s2Fu_mem (u : sphere3.S → S2) (η : Section E2 sphere3) (y : sphere3.S)
    (h : IsUnit (ncM_localAddition.transport J (u y) (η y))) :
    s2Fu J u η y ∈ sphere3.antiLinearForms J (u y) y := by
  obtain ⟨U, hU⟩ := h
  set w : sphere3.S → S2 := fun x => ncM_localAddition.ex ⟨u x, η x⟩
  have hd := (NodalSurface.mem_antiLinearForms J sphere3).1
    (NodalSurface.dbar_mem_antiLinearForms J sphere3 w y)
  have hc := ncM_localAddition.transport_comp_J J (u y) (η y)
  rw [← hU] at hc
  have hinv : ∀ x, (↑U⁻¹ : E2 →L[ℝ] E2) ((U : E2 →L[ℝ] E2) x) = x := fun x => by
    change ((↑U⁻¹ * ↑U : E2 →L[ℝ] E2)) x = x
    rw [Units.inv_mul]; rfl
  have hinv' : ∀ x, (U : E2 →L[ℝ] E2) ((↑U⁻¹ : E2 →L[ℝ] E2) x) = x := fun x => by
    change ((↑U * ↑U⁻¹ : E2 →L[ℝ] E2)) x = x
    rw [Units.mul_inv]; rfl
  have hcomm : ∀ x, J.J (u y) ((↑U⁻¹ : E2 →L[ℝ] E2) x) =
      (↑U⁻¹ : E2 →L[ℝ] E2) (J.J (w y) x) := fun x => by
    have h1 := congrArg (fun L => L ((↑U⁻¹ : E2 →L[ℝ] E2) x)) hc
    simp only [ContinuousLinearMap.comp_apply, hinv'] at h1
    rw [← h1, hinv]
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  simp only [s2Fu, ← hU, Ring.inverse_unit, ContinuousLinearMap.comp_apply]
  rw [hcomm, hd v, map_neg]

/-- **`f_u(η)` lies in the fibre at `u` pointwise** if the transport is invertible at every
point. -/
theorem s2Fu_isAntiOff (u : sphere3.S → S2) (η : Section E2 sphere3)
    (h : ∀ y, IsUnit (ncM_localAddition.transport J (u y) (η y))) :
    IsAntiOff J sphere3 u (s2Fu J u η) :=
  fun y _ => s2Fu_mem J u η y (h y)

end GWMemoir
