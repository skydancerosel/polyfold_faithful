import GWMemoir.NcMapProps

/-!
# The witness centre is not `J`-holomorphic

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), for the
witness centre `u(y) = y₀ e₀` of `GWMemoir.NcMapProps` (`sphere3`, `Q = ℝ⁴`, `J = jR4`).

* `ncMapU_eq`: `u = L ∘ ι`, `ι : S² → ℝ³` the inclusion and `L x = x₀ e₀`.
* **`ncMapU_dbar_ne_zero`**: `∂̄_J u ≠ 0` at the point `e₁ ∈ S²`.  The tangent vector `w` with
  `dι(w) = e₀` (Mathlib's `range_mfderiv_coe_sphere`, `e₀ ⊥ e₁`) has `du(w) = e₀`, and the
  coordinate `0` of `½(du(w) + J(0) du(jw))` is `½`, since `J(0) e₀ = e₂`.
* **`ncMapF_zero_ne_zero`**: so `f_u(0) = ∂̄_J u ≠ 0` (Proposition 4.8 then uses `s = f_u(0) ≠ 0`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-- `L x = x₀ e₀`. -/
def ncMap_L : E3 →L[ℝ] Euc4 := (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).smulRight
  (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))

lemma ncMapU_eq : ncMapU = fun y : sphere3.S => ncMap_L ((show S2 from y) : E3) := by
  funext y; rfl

theorem ncMapU_dbar_ne_zero :
    sphere3.dbar jR4 ncMapU (show sphere3.S from pt 1) ≠ 0 := by
  set y : S2 := pt 1
  have hι : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ((↑) : S2 → E3) y :=
    (contMDiff_coe_sphere (m := ∞) (n := 2) y).mdifferentiableAt (by simp)
  have hD : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ncMapU y =
      ncMap_L ∘L mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) ((↑) : S2 → E3) y := by
    rw [ncMapU_eq]
    have := mfderiv_comp (I' := 𝓘(ℝ, E3)) (I'' := 𝓘(ℝ, Euc4)) y
      ncMap_L.mdifferentiableAt hι
    rw [ContinuousLinearMap.mfderiv_eq ncMap_L] at this
    exact this
  have hr : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3) ∈ (ℝ ∙ (y : E3))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [y, pt, EuclideanSpace.inner_single_left]
  rw [← range_mfderiv_coe_sphere (n := 2) y] at hr
  obtain ⟨w, hw⟩ := hr
  intro h0
  have h := congrArg (fun L : E2 →L[ℝ] Euc4 => L w 0) h0
  simp only [NodalSurface.dbar, NodalSurface.Tu] at h
  rw [hD] at h
  change (1 / 2 : ℝ) * (ncMap_L ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) ((↑) : S2 → E3) y) w) 0 +
    jR4.J (ncMapU y) (ncMap_L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) ((↑) : S2 → E3) y
      (sphere3.j.J y w))) 0) = 0 at h
  rw [show (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) ((↑) : S2 → E3) y) w =
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3) from hw, jR4_J_apply, ncMapU_flat y,
    jmat_apply_zero] at h
  have hz : ∀ z : E3, ncMap_L z 2 = 0 := fun z => by simp [ncMap_L]
  have h1 : ncMap_L (EuclideanSpace.single 0 1) 0 = 1 := by simp [ncMap_L]
  have h2 := hz (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) ((↑) : S2 → E3) y (sphere3.j.J y w))
  rw [h1, h2] at h
  norm_num at h

/-- **`f_u(0) = ∂̄_J u ≠ 0`** for the witness centre. -/
theorem ncMapF_zero_ne_zero : ncMapF ncMapU 0 ≠ 0 := by
  rw [ncMapF_zero]
  intro h
  exact ncMapU_dbar_ne_zero (congrFun h _)

/-- **Witness with a nonzero `f_u(0)`**: for `u(y) = y₀ e₀`, an atlas, gluing data and the
weights `δ_n = n + 1`: `f_u(0) = ∂̄_J u ≠ 0`, the block value `ncMap_F 0` represents `∂̄_J u`, and
Propositions 4.7, 4.23, 4.25 and 4.8 hold in memoir form. -/
theorem ncMap_witness_dbar :
    ∃ (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) (G : GlueData A),
      ncMapF ncMapU 0 ≠ 0 ∧
      IsFormRep (A := ncMap_atlas ncMapU A) (sphere3.dbar jR4 ncMapU)
        (ncMap_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncMapU ncMapU_flat 0).1 ∧
      Prop_4_7 univ (ncMap_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncMapU ncMapU_flat) ∧
      Prop_4_23 univ (ncMap_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncMapU ncMapU_flat)
        ⊥ ⊤ (ncMap_isScSmooth G _ _ _ contMDiff_ncMapU ncMapU_flat) ∧
      Prop_4_25 univ (ncMap_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncMapU ncMapU_flat)
        ⊥ ⊤ ∧
      Prop_4_8 univ (ncMap_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncMapU ncMapU_flat) := by
  obtain ⟨A, G, -, h47, h423, h425, h48⟩ := ncMap_witness
  exact ⟨A, G, ncMapF_zero_ne_zero, ncMap_F_zero_rep G _ _ _ _ _, h47, h423, h425, h48⟩

end GWMemoir
