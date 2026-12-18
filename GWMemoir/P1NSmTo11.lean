import GWMemoir.P1NSmTo10

/-!
# The ghost-bubble chart and the smooth chart: the projection onto `H₀`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (p. 72), for
the chart map `N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`; the space `H₀` of the smooth chart is
`GWMemoir.P1H0`.

The section part of the chart map is computed (`GWMemoir.P1NSmTo10`) by an sc-smooth map into
the full section space; to read it in `H₀ = ker ev` we compose with an sc-projection onto `H₀`.
In general: for an sc-Banach space `E`, a continuous linear map `T : E₀ → F` onto a
finite-dimensional space with a right inverse `R` with values in `E_∞`, the map
`x ↦ x - R(T x)` is an sc-operator `E → ker T` which is the identity on `ker T`.

* `scKerProj T R hR hTR`: the sc-projection, an `ScOperator E (E.ofSubspace _)`;
  `scKerProj_zero_coe`, `scKerProj_zero_of_mem`;
* `p1H0R`: the right inverse `c ↦ ∑ⱼ cⱼ p1H0Right(bⱼ)` of the evaluation;
  **`p1H0Proj`**: the sc-projection of the section space of `S²` onto `H₀`, with
  `p1H0Proj_of_mem` (the identity on `H₀`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. A general sc-projection onto a kernel -/

section General

variable {E : ScBanach} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] (T : E 0 →L[ℝ] F) (R : F →L[ℝ] E 0) (hR : ∀ c, R c ∈ E.smooth)

/-- A lift of the smooth point `R c` to level `n`. -/
def scLiftAt (n : ℕ) (c : F) : E n :=
  ((ScScale.mem_smooth_iff E.toScScale).1 (hR c) n).choose

lemma toBase_scLiftAt (n : ℕ) (c : F) : E.toBase n (scLiftAt R hR n c) = R c :=
  ((ScScale.mem_smooth_iff E.toScScale).1 (hR c) n).choose_spec

/-- **The right inverse on level `n`**: `c ↦ ∑ⱼ cⱼ lift_n(R bⱼ)` in a basis `b` of `F`. -/
def scRAt (n : ℕ) : F →L[ℝ] E n :=
  ∑ j : Fin (Module.finrank ℝ F),
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j)).smulRight
      (scLiftAt R hR n (Module.finBasis ℝ F j))

lemma toBase_scRAt (n : ℕ) (c : F) : E.toBase n (scRAt R hR n c) = R c := by
  simp only [scRAt, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', map_sum, map_smul, toBase_scLiftAt]
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  exact (Module.finBasis ℝ F).sum_repr c

lemma incl_scRAt (n : ℕ) (c : F) : E.incl n (scRAt R hR (n + 1) c) = scRAt R hR n c :=
  E.toBase_injective n (by
    rw [show E.toBase n (E.incl n (scRAt R hR (n + 1) c)) = E.toBase (n + 1) (scRAt R hR (n + 1) c)
      from rfl, toBase_scRAt, toBase_scRAt])

/-- The level `n` map `x ↦ x - R(T x)`. -/
def scPAt (n : ℕ) : E n →L[ℝ] E n :=
  ContinuousLinearMap.id ℝ (E n) - (scRAt R hR n).comp (T.comp (E.toBase n))

variable {T R} (hTR : ∀ c, T (R c) = c)

include hTR in
lemma scPAt_mem (n : ℕ) (x : E n) :
    scPAt T R hR n x ∈ E.levelSub (LinearMap.ker (T : E 0 →ₗ[ℝ] F)) n := by
  rw [ScBanach.mem_levelSub, LinearMap.mem_ker]
  simp only [scPAt, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, map_sub, toBase_scRAt, ContinuousLinearMap.coe_coe, hTR,
    sub_self]

/-- **The sc-projection onto `ker T`**: `x ↦ x - R(T x)` on every level. -/
def scKerProj : ScOperator E (E.ofSubspace (p1h0_isScSubspace_ker E T)) where
  lvl n := (scPAt T R hR n).codRestrict _ (scPAt_mem hR hTR n)
  incl_comm n x := by
    apply Subtype.ext
    change E.incl n (scPAt T R hR (n + 1) x) = scPAt T R hR n (E.incl n x)
    simp only [scPAt, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_sub, incl_scRAt]
    rfl

lemma scKerProj_zero_coe (x : E 0) :
    (scKerProj hR hTR 0 x : E.ofSubspace (p1h0_isScSubspace_ker E T) 0).1 = x - R (T x) := by
  change scPAt T R hR 0 x = _
  simp only [scPAt, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply]
  rw [show E.toBase 0 x = x from rfl,
    show scRAt R hR 0 (T x) = R (T x) from toBase_scRAt R hR 0 (T x)]

/-- **The sc-projection is the identity on `ker T`.** -/
lemma scKerProj_zero_of_mem (y : E.ofSubspace (p1h0_isScSubspace_ker E T) 0) :
    scKerProj hR hTR 0 y.1 = y := by
  apply Subtype.ext
  rw [scKerProj_zero_coe]
  have hy : T y.1 = 0 := by
    have := y.2
    rw [ScBanach.mem_levelSub, LinearMap.mem_ker] at this
    exact this
  rw [hy, map_zero, sub_zero]

end General

/-! ## 2. The projection onto `H₀` -/

section H0

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **A right inverse of the evaluation at `e₀, e₁, e₂`**: `c ↦ ∑ⱼ cⱼ p1H0Right(bⱼ)`. -/
def p1H0R : (Fin 3 → E2) →L[ℝ] (s2SecSc hA δ h0 hmono) 0 :=
  ∑ j : Fin (Module.finrank ℝ (Fin 3 → E2)),
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Fin 3 → E2)).coord j)).smulRight
      (p1H0Right hA δ h0 hmono (Module.finBasis ℝ (Fin 3 → E2) j))

lemma p1H0EvL_R (c : Fin 3 → E2) : p1H0EvL hA δ h0 hmono (p1H0R hA δ h0 hmono c) = c := by
  simp only [p1H0R, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', map_sum, map_smul]
  have e : ∀ j, p1H0EvL hA δ h0 hmono (p1H0Right hA δ h0 hmono (Module.finBasis ℝ (Fin 3 → E2) j))
      = Module.finBasis ℝ (Fin 3 → E2) j := fun j => funext (p1H0Ev_right hA δ h0 hmono _)
  simp only [e]
  exact (Module.finBasis ℝ (Fin 3 → E2)).sum_repr c

lemma p1H0Right_mem_smooth (c : Fin 3 → E2) :
    p1H0Right hA δ h0 hmono c ∈ (s2SecSc hA δ h0 hmono).smooth := by
  rw [ScScale.mem_smooth_iff]
  intro m
  have e : (blocks A δ h0 hmono).toBase m
      (s2SL A δ h0 hmono m (smoothBlocksL (s2AtlasC A) δ h0 hmono m (contMDiff_p1H0Zeta c))) =
      (p1H0Right hA δ h0 hmono c).1 := by
    rw [toBase_s2SL, toBase_smoothBlocksL]
    rfl
  refine ⟨⟨s2SL A δ h0 hmono m (smoothBlocksL (s2AtlasC A) δ h0 hmono m (contMDiff_p1H0Zeta c)),
    ?_⟩, ?_⟩
  · rw [ScBanach.mem_levelSub, e]
    exact (p1H0Right hA δ h0 hmono c).2
  · apply Subtype.ext
    exact (s2Sec_coe_toBase hA δ h0 hmono m _).trans e

lemma p1H0R_mem_smooth (c : Fin 3 → E2) :
    p1H0R hA δ h0 hmono c ∈ (s2SecSc hA δ h0 hmono).smooth := by
  simp only [p1H0R, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap']
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (p1H0Right_mem_smooth hA δ h0 hmono _)

/-- **The sc-projection of the section space of `S²` onto `H₀`.** -/
def p1H0Proj : ScOperator (s2SecSc hA δ h0 hmono) (p1H0 hA δ h0 hmono) :=
  scKerProj (p1H0R_mem_smooth hA δ h0 hmono) (p1H0EvL_R hA δ h0 hmono)

/-- **`p1H0Proj` is the identity on `H₀`.** -/
lemma p1H0Proj_of_mem (y : (p1H0 hA δ h0 hmono) 0) :
    p1H0Proj hA δ h0 hmono 0 y.1 = y :=
  scKerProj_zero_of_mem _ _ y

end H0

end GWMemoir
