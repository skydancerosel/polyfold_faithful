import SFT.Invariance.FaceCoordinates
import Polyfold.Chapter9.BoundaryOrientationContinuity

/-!
# The sign of a linear map on an oriented tangent space

HWZ, *Polyfold and Fredholm Theory*, §9.3 (Definitions 9.3.3 and 9.3.8).

* `stdVol m`: the determinant on `ℝᵐ` as an alternating form;
* `degSign T O`: for a map `T` on tangent vectors with values in `ℝᵐ` and a set `O` of positive frames: `+1` if some frame of `O` is mapped to a positive basis, and `-1` otherwise;
* `exists_clm_imageVec`: `Tf` on the tangent space of a sheet, as a continuous linear map in a chart;
* `degSign_eq`: the sign, computed from one frame of the tangent space, which may be positive or negative.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold Polyfold.MPolyfold GWMemoir GWMemoir.General

noncomputable section

namespace SFT

universe u

/-- **The determinant as an alternating form on `ℝᵐ`.** -/
def stdVol (m : ℕ) : EuclideanSpace ℝ (Fin m) [⋀^Fin m]→L[ℝ] ℝ :=
  { (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det with
    cont := by
      have h : Continuous fun v : Fin m → EuclideanSpace ℝ (Fin m) => ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.toMatrix v).det := Continuous.matrix_det (continuous_matrix fun i j => ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))
      exact h }

lemma stdVol_apply (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin m)) : stdVol m v = (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det v := rfl

/-- The determinant of a linear map. -/
lemma stdVol_comp_stdFrame {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) : (stdVol m fun k => L (stdFrame m k)) = L.det := by
  have h1 := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det_comp (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  rw [Basis.det_self, mul_one] at h1
  rw [stdVol_apply]
  refine Eq.trans (congrArg _ (funext fun k => ?_)) h1
  simp [stdFrame]

/-- The coordinates of `ℝᵐ`. -/
def stdCoord (m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ) := (EuclideanSpace.equiv (Fin m) ℝ : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ))

lemma frameDet_stdCoord {m : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (Λ : E' →L[ℝ] EuclideanSpace ℝ (Fin m)) (w : Fin m → E') : frameDet ((stdCoord m).comp Λ) w = stdVol m fun k => Λ (w k) := by
  rw [stdVol_apply, Basis.det_apply, ← Matrix.det_transpose]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp [stdCoord, Basis.toMatrix_apply]

section Sign

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {m : ℕ}

open Classical in
/-- **The sign of `T` on an oriented tangent space**: `+1` if `T` maps some positive frame to a positive basis of `ℝᵐ`, and `-1` otherwise. -/
def degSign (T : P.TangentSpace → EuclideanSpace ℝ (Fin m)) (O : Set (Fin m → P.TangentSpace)) : ℚ := if ∃ v ∈ O, 0 < stdVol m fun k => T (v k) then 1 else -1

lemma degSign_eq_one_or (T : P.TangentSpace → EuclideanSpace ℝ (Fin m)) (O : Set (Fin m → P.TangentSpace)) : degSign T O = 1 ∨ degSign T O = -1 := by
  classical
  unfold degSign
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

/-- The sign depends only on the values on the frames. -/
lemma degSign_congr {T T' : P.TangentSpace → EuclideanSpace ℝ (Fin m)} {O : Set (Fin m → P.TangentSpace)} (h : ∀ v ∈ O, ∀ k, T (v k) = T' (v k)) : degSign T O = degSign T' O := by
  classical
  unfold degSign
  refine if_congr (exists_congr fun v => and_congr_right fun hv => ?_) rfl rfl
  rw [funext (h v hv)]

/-- **The sign from one frame.** Let `T` be linear in a chart and injective on the tangent space `L`, and `v` a frame of `L` with `det(T v) ≠ 0`. Then the sign of `T` is the sign of `det(T v)`, times `-1` if `v` is not positive. -/
theorem degSign_eq (hm : 0 < m) {y : X} {L : Set P.TangentSpace} {O : Set (Fin m → P.TangentSpace)} (hO : P.IsOrientedAt y ⟨m, L, O⟩) {φ : MChart X} (hφ : P.IsChart φ) (hyφ : y ∈ φ.source)
    {T : P.TangentSpace → EuclideanSpace ℝ (Fin m)} {Λ : φ.model.E 0 →L[ℝ] EuclideanSpace ℝ (Fin m)} (hΛ : ∀ α ∈ L, Λ (chartVec hφ α) = T α) (hT : InjOn T L) {v : Fin m → P.TangentSpace} (hv : ∀ k, v k ∈ L)
    (h0 : (stdVol m fun k => T (v k)) ≠ 0) (hvO : Decidable (v ∈ O)) :
    (degSign T O : ℝ) = (if v ∈ O then 1 else -1) * SignType.sign (stdVol m fun k => T (v k)) := by
  obtain ⟨w, hw⟩ := hO.exists_mem_frames hm
  have hwL : ∀ w ∈ O, ∀ k, w k ∈ L := fun w hw k => hO.mem_carrier hw k
  have hdet : ∀ w : Fin m → P.TangentSpace, (∀ k, w k ∈ L) → frameDet ((stdCoord m).comp Λ) (fun k => chartVec hφ (w k)) = stdVol m fun k => T (w k) := fun w hw => by
    rw [frameDet_stdCoord]
    exact congrArg _ (funext fun k => hΛ _ (hw k))
  have hne : ∀ w ∈ O, (stdVol m fun k => T (w k)) ≠ 0 := fun w hw => by
    -- the vectors `T(w)` are linearly independent
    obtain ⟨N₀, hN₀, hfin, hrank, or₀, hOeq⟩ := hO.isChartOrientation hφ hyφ
    have hmem : ∀ α ∈ L, chartVec hφ α ∈ N₀ := fun α hα => by rw [← SetLike.mem_coe, hN₀]; exact ⟨α, hα, rfl⟩
    have hker : LinearMap.ker ((Λ : φ.model.E 0 →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).comp N₀.subtype) = ⊥ := by
      refine LinearMap.ker_eq_bot.2 fun a b hab => ?_
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      have ha' := ha
      have hb' := hb
      rw [← SetLike.mem_coe, hN₀] at ha' hb'
      obtain ⟨α, hα, rfl⟩ := ha'
      obtain ⟨β, hβ, rfl⟩ := hb'
      have h1 : Λ (chartVec hφ α) = Λ (chartVec hφ β) := hab
      rw [hΛ α hα, hΛ β hβ] at h1
      rw [Subtype.mk.injEq, hT hα hβ h1]
    have hli := hO.linearIndependent_chartVec hφ hyφ hw
    have hli' : LinearIndependent ℝ fun k => (⟨chartVec hφ (w k), hmem _ (hwL w hw k)⟩ : N₀) := LinearIndependent.of_comp N₀.subtype hli
    have h2 := hli'.map' _ hker
    have h3 : LinearIndependent ℝ fun k => T (w k) := by
      have h5 : (fun k => T (w k)) = ((Λ : φ.model.E 0 →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).comp N₀.subtype) ∘ fun k => (⟨chartVec hφ (w k), hmem _ (hwL w hw k)⟩ : N₀) := funext fun k => (hΛ _ (hwL w hw k)).symm
      rw [h5]
      exact h2
    rw [stdVol_apply]
    have h4 : Submodule.span ℝ (range fun k => T (w k)) = ⊤ := h3.span_eq_top_of_card_eq_finrank' (by simp)
    exact ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.is_basis_iff_det.1 ⟨h3, h4⟩).ne_zero
  have hsame : ∀ w ∈ O, ∀ w' ∈ O, ((0 < stdVol m fun k => T (w k)) ↔ 0 < stdVol m fun k => T (w' k)) := fun w hw w' hw' => by
    have h1 := (frames_eq_iff_frameDet hO hO hφ hyφ ((stdCoord m).comp Λ) hw hw' (by rw [hdet w (hwL w hw)]; exact hne w hw)).1 rfl
    rwa [hdet w (hwL w hw), hdet w' (hwL w' hw')] at h1
  have hiff : (∃ w ∈ O, 0 < stdVol m fun k => T (w k)) ↔ 0 < stdVol m fun k => T (w k) := ⟨fun ⟨w', hw', h1⟩ => (hsame w' hw' w hw).1 h1, fun h1 => ⟨w, hw, h1⟩⟩
  unfold degSign
  by_cases hvO' : v ∈ O
  · rw [if_pos hvO', one_mul]
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · rw [if_neg (fun h2 => (not_lt.2 h1.le) ((hsame w hw v hvO').1 (hiff.1 h2))), sign_neg h1]
      simp
    · rw [if_pos ⟨v, hvO', h1⟩, sign_pos h1]
      simp
  · rw [if_neg hvO']
    have h2 : ¬ ((0 < stdVol m fun k => T (w k)) ↔ 0 < stdVol m fun k => T (v k)) := fun h3 => by
      refine hvO' (mem_frames_of_frameDet hO hφ hyφ ((stdCoord m).comp Λ) hw hv ?_ ?_ ?_)
      · rw [hdet w (hwL w hw)]; exact hne w hw
      · rw [hdet v hv]; exact h0
      · rw [hdet w (hwL w hw), hdet v hv]; exact h3
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · have h3 : 0 < stdVol m fun k => T (w k) := by
        by_contra h4
        exact h2 ⟨fun h5 => (h4 h5).elim, fun h5 => (not_lt.2 h1.le h5).elim⟩
      rw [if_pos ⟨w, hw, h3⟩, sign_neg h1]
      simp
    · rw [if_neg (fun h4 => h2 ⟨fun _ => h1, fun _ => hiff.1 h4⟩), sign_pos h1]
      simp

end Sign

/-! ## The derivative in a chart -/

section Chart

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {N : Set X} [ParacompactSpace N] {k : ℕ} {hY : P.IsSubMPolyfold N}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : X → ULift.{u} V} (hf : P.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, V) V Homeomorph.ulift.{u}) f)

/-- **`Tf` on `T_yN` is a continuous linear map in a chart.** -/
theorem exists_clm_imageVec (hcs : (subPolyfold hY).HasCornerStructureOfDim k) (hN : P.IsSubmanifoldOfDim N k) {y : X} (hy : y ∈ N) {φ : MChart X} (hφ : P.IsChart φ) (hyφ : y ∈ φ.source) :
    ∃ Λ : φ.model.E 0 →L[ℝ] V, ∀ α ∈ P.submanifoldTangent N y, Λ (chartVec hφ α) = imageVec Homeomorph.ulift.{u} hf α := by
  obtain ⟨κ, hκ⟩ := hcs.exists_cornerCoords ⟨y, hy⟩
  obtain ⟨D, -, h1⟩ := exists_deriv_incFrame hcs hf κ hκ
  set d := (hN.1.data hy).toSubData
  have hyσ : (⟨y, hy⟩ : N) ∈ (subChart d hφ ⟨y, hy⟩).source := d.mem_shrink φ hy (hN.1.mem_data_V hy) hyφ
  have hz : κ.χ.model.E.toBase 1 (levelLift κ.χ 1 ⟨y, hy⟩) = κ.χ ⟨y, hy⟩ := (subPolyfold hY).toBase_levelLift κ.isChart (κ.s_subset hκ) (levelVal_mem (hcs.levelOne ⟨y, hy⟩))
  set j := modelDeriv κ hφ d ⟨y, hy⟩ (levelLift κ.χ 1 ⟨y, hy⟩)
  have hinj : Injective (j : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] φ.model.E 0) := modelDeriv_injective κ hφ d ⟨y, hy⟩ hκ hyσ hz
  obtain ⟨pr, hpr⟩ := Submodule.ClosedComplemented.of_finiteDimensional (LinearMap.range (j : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] φ.model.E 0))
  let r : LinearMap.range (j : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] φ.model.E 0) →L[ℝ] EuclideanSpace ℝ (Fin k) := LinearMap.toContinuousLinearMap (LinearEquiv.ofInjective _ hinj).symm.toLinearMap
  refine ⟨D.comp (r.comp pr), fun α hα => ?_⟩
  obtain ⟨v, rfl⟩ := exists_incFrame_eq hcs hN κ hκ hα
  rw [h1, chartVec_incFrame (hcs := hcs) κ hκ v hφ d ⟨y, hy⟩ hyσ]
  change D (r (pr (j v))) = D v
  have h2 : pr (j v) = LinearEquiv.ofInjective _ hinj v := hpr (LinearEquiv.ofInjective _ hinj v)
  rw [h2]
  exact congrArg D ((LinearEquiv.ofInjective _ hinj).symm_apply_apply v)

end Chart

end SFT
