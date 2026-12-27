import SFT.Orientation.ComplexSum
import SFT.Building.IndexOrbitVar
import GWMemoir.General.OrientationStabilizationSlices

/-!
# Variations of the complex structure, and additional points

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Appendix 5.11, Lemma 5.65; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

Let `Z' = Z ∪ {z_p}` and let `V ≅ H¹(S, j, Z)`, `V' ≅ H¹(S, j, Z')` be spaces of variations `A_v`, `A'_v` of `j` (`DomainVar`).

* `DomainVar.rot`: the complex structure of `V`, from `H¹(S, j, Z)`.
* `DomainVar.proj`: the projection `π : V' → V`; it is complex linear and onto.
* **`DomainVar.exists_fields`**: vector fields `Y_v`, linear in `v ∈ V'`, which vanish on `Z`, with `∂̄ Y_v = A'_v - A_{π v}`. If there are no holomorphic vector fields which vanish on `Z`, then `v ↦ (Y_v (z_p))_p` is a complex linear
  isomorphism `ker π ≅ ∏ T_{z_p}S`. This is the exact sequence `0 → ∏ T_{z_p}S → H¹(S, j, Z') → H¹(S, j, Z) → 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

namespace DomainVar

section Basic

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {Z Z' : Set M} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] (𝒱 : DomainVar k Z V) (𝒱' : DomainVar k Z' V')

theorem cls_apply (v : V) : 𝒱.cls v = General.H1.mk k Z (𝒱.A v) := rfl

/-- **The complex structure of the space of variations**, from `H¹(S, j, Z)`. -/
def rot : V →L[ℝ] V := LinearMap.toContinuousLinearMap ((𝒱.cls.symm : General.H1 k Z →ₗ[ℝ] V) ∘ₗ (LinearMap.lsmul ℂ (General.H1 k Z) Complex.I).restrictScalars ℝ ∘ₗ (𝒱.cls : V →ₗ[ℝ] General.H1 k Z))

theorem cls_rot (v : V) : 𝒱.cls (𝒱.rot v) = Complex.I • 𝒱.cls v := 𝒱.cls.apply_symm_apply _

theorem rot_rot (v : V) : 𝒱.rot (𝒱.rot v) = -v := 𝒱.cls.injective (by rw [cls_rot, cls_rot, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg])

/-- **The projection** `V' → V`, `H¹(S, j, Z') → H¹(S, j, Z)`. -/
def proj : V' →ₗ[ℝ] V := (𝒱.cls.symm : General.H1 k Z →ₗ[ℝ] V) ∘ₗ ((imDbar k Z).mkQ.restrictScalars ℝ) ∘ₗ 𝒱'.A

theorem cls_proj (v : V') : 𝒱.cls (proj 𝒱 𝒱' v) = General.H1.mk k Z (𝒱'.A v) := 𝒱.cls.apply_symm_apply _

theorem mk_mono (hZ : Z ⊆ Z') {A : Omega01 k} (h : General.H1.mk k Z' A = 0) : General.H1.mk k Z A = 0 := by
  obtain ⟨ξ, h1, h2⟩ := General.H1.mk_eq_zero.1 h
  exact General.H1.mk_eq_zero.2 ⟨ξ, ⟨h1.1, fun x hx => h1.2 x (hZ hx)⟩, h2⟩

theorem mk_sub (A A' : Omega01 k) : General.H1.mk k Z (A - A') = General.H1.mk k Z A - General.H1.mk k Z A' := map_sub (imDbar k Z).mkQ A A'
theorem mk_smul (z : ℂ) (A : Omega01 k) : General.H1.mk k Z (z • A) = z • General.H1.mk k Z A := map_smul (imDbar k Z).mkQ z A

theorem proj_rot (hZ : Z ⊆ Z') (v : V') : proj 𝒱 𝒱' (𝒱'.rot v) = 𝒱.rot (proj 𝒱 𝒱' v) := 𝒱.cls.injective (by
  rw [cls_proj, cls_rot, cls_proj, ← mk_smul, ← sub_eq_zero, ← mk_sub]
  refine mk_mono hZ ?_
  rw [mk_sub, mk_smul, ← cls_apply, ← cls_apply, cls_rot, sub_self])

theorem proj_surjective (hZ : Z ⊆ Z') : Surjective (proj 𝒱 𝒱') := fun v => by
  refine ⟨𝒱'.cls.symm (General.H1.mk k Z' (𝒱.A v)), 𝒱.cls.injective ?_⟩
  rw [cls_proj, cls_apply, ← sub_eq_zero, ← mk_sub]
  refine mk_mono hZ ?_
  rw [mk_sub, ← cls_apply, LinearEquiv.apply_symm_apply, sub_self]

end Basic

/-- **A complex linear splitting** of a complex linear map which is onto. -/
theorem exists_split {V V' : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] {J : V →ₗ[ℝ] V} {J' : V' →ₗ[ℝ] V'} (hJ : ∀ v, J (J v) = -v) (hJ' : ∀ v, J' (J' v) = -v) {π : V' →ₗ[ℝ] V}
    (hπ : ∀ v, π (J' v) = J (π v)) (hs : Surjective π) : ∃ σ : V →ₗ[ℝ] V', (∀ v, π (σ v) = v) ∧ ∀ v, σ (J v) = J' (σ v) := by
  obtain ⟨s, h⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have h' : ∀ v, π (s v) = v := fun v => congrArg (fun f : V →ₗ[ℝ] V => f v) h
  refine ⟨(1 / 2 : ℝ) • (s - J' ∘ₗ s ∘ₗ J), fun v => ?_, fun v => ?_⟩
  · change π ((1 / 2 : ℝ) • (s v - J' (s (J v)))) = v
    rw [map_smul, map_sub, hπ, h', h', hJ, sub_neg_eq_add, ← two_smul ℝ v, smul_smul]; norm_num
  · change (1 / 2 : ℝ) • (s (J v) - J' (s (J (J v)))) = J' ((1 / 2 : ℝ) • (s v - J' (s (J v))))
    rw [map_smul, map_sub, hJ, hJ', map_neg, map_neg]
    congr 1; abel

/-! ## The vector fields -/

section Fields

variable {m : ℕ} {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S} {Z Z' : Set X.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] (𝒱 : DomainVar k Z V) (𝒱' : DomainVar k Z' V') {P : Type} [Fintype P] {pt : P → X.S}

/-- **The vector fields of the variations.** -/
theorem exists_fields (hZ : Z.Finite) (hZ' : Z' = Z ∪ range pt) (hpt : Injective pt) (hoff : ∀ p, pt p ∉ Z) :
    ∃ Y : V' →ₗ[ℝ] X.S → E2, (∀ v, SmoothVectorField (Y v) ∧ (∀ x ∈ Z, Y v x = 0) ∧ IsDbar k (Y v) (𝒱'.A v - 𝒱.A (proj 𝒱 𝒱' v)).val) ∧
      (holFields k Z = ⊥ → (Bijective fun (v : LinearMap.ker (proj 𝒱 𝒱')) (p : P) => Y v (pt p)) ∧ ∀ v ∈ LinearMap.ker (proj 𝒱 𝒱'), ∀ p, Y (𝒱'.rot v) (pt p) = k.J (pt p) (Y v (pt p))) := by
  have hsub : Z ⊆ Z' := hZ' ▸ subset_union_left
  let G₀ : Submodule ℝ (vfSub X) :=
    { carrier := {ξ | ∀ x ∈ Z, ξ.1 x = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {ξ η} h1 h2 x hx => by change ξ.1 x + η.1 x = 0; rw [h1 x hx, h2 x hx, add_zero]
      smul_mem' := fun r ξ h1 x hx => by change r • ξ.1 x = 0; rw [h1 x hx, smul_zero] }
  let f : G₀ →ₗ[ℝ] Omega01 k := dbarL k ∘ₗ G₀.subtype
  let g : V' →ₗ[ℝ] Omega01 k := 𝒱'.A - 𝒱.A ∘ₗ proj 𝒱 𝒱'
  have hg : ∀ v, g v ∈ LinearMap.range f := fun v => by
    have h1 : General.H1.mk k Z (g v) = 0 := (mk_sub _ _).trans (sub_eq_zero.2 (cls_proj 𝒱 𝒱' v).symm)
    obtain ⟨ξ, h2, h3⟩ := mk_eq_zero_iff_dbarL.1 h1
    exact ⟨⟨ξ, h2⟩, h3⟩
  haveI : Module.Free ℝ (LinearMap.range f) := Module.Free.of_divisionRing ℝ _
  haveI : Module.Projective ℝ (LinearMap.range f) := Module.Projective.of_free
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict f)
  let y : V' →ₗ[ℝ] G₀ := r ∘ₗ g.codRestrict (LinearMap.range f) hg
  have hy : ∀ v, dbarL k (y v).1 = g v := fun v => congrArg Subtype.val (congrArg (fun F : LinearMap.range f →ₗ[ℝ] LinearMap.range f => F (g.codRestrict (LinearMap.range f) hg v)) hr)
  let Y : V' →ₗ[ℝ] X.S → E2 := (vfSub X).subtype ∘ₗ G₀.subtype ∘ₗ y
  refine ⟨Y, fun v => ⟨(y v).1.2, (y v).2, ?_⟩, fun hz => ?_⟩
  · have h1 := isDbar_dbarL k (y v).1
    rw [hy] at h1; exact h1
  -- the fields are determined by `∂̄`
  have uniq : ∀ ξ : vfSub X, (∀ x ∈ Z, ξ.1 x = 0) → dbarL k ξ = 0 → ξ = 0 := fun ξ h1 h2 => by
    have h3 := isDbar_dbarL k ξ
    rw [h2] at h3
    have h4 : ξ.1 ∈ holFields k Z := ⟨⟨ξ.2, h1⟩, h3⟩
    rw [hz] at h4
    exact Subtype.ext ((Submodule.mem_bot ℝ).1 h4)
  have ker : ∀ v ∈ LinearMap.ker (proj 𝒱 𝒱'), dbarL k (y v).1 = 𝒱'.A v := fun v hv => by
    rw [hy]
    change 𝒱'.A v - 𝒱.A (proj 𝒱 𝒱' v) = _
    rw [LinearMap.mem_ker.1 hv, map_zero, sub_zero]
  -- a field `ξ`, zero on `Z`, with the class of `A'_v`, has the values of `Y_v`
  have vals : ∀ v ∈ LinearMap.ker (proj 𝒱 𝒱'), ∀ ξ : vfSub X, (∀ x ∈ Z, ξ.1 x = 0) → General.H1.mk k Z' (𝒱'.A v) = General.H1.mk k Z' (dbarL k ξ) → ∀ p, Y v (pt p) = ξ.1 (pt p) := fun v hv ξ h1 h2 p => by
    rw [← sub_eq_zero, ← mk_sub] at h2
    obtain ⟨η, h3, h4⟩ := mk_eq_zero_iff_dbarL.1 h2
    have h5 : (y v).1 - ξ - η = 0 := uniq _ (fun x hx => by
      change (y v).1.1 x - ξ.1 x - η.1 x = 0
      rw [(y v).2 x hx, h1 x hx, h3 x (hsub hx), sub_zero, sub_zero]) (by rw [map_sub, map_sub, ker v hv, h4, sub_self])
    have h6 : (y v).1.1 (pt p) - ξ.1 (pt p) - η.1 (pt p) = 0 := congrFun (congrArg Subtype.val h5) (pt p)
    rw [h3 _ (hZ' ▸ Or.inr ⟨p, rfl⟩), sub_zero] at h6
    exact sub_eq_zero.1 h6
  refine ⟨⟨fun v w hvw => ?_, fun t => ?_⟩, fun v hv p => ?_⟩
  · -- injective
    rw [← sub_eq_zero]
    refine Subtype.ext (𝒱'.cls.injective ?_)
    rw [Submodule.coe_zero, map_zero, cls_apply, ← ker _ (v - w).2]
    refine mk_dbarL_eq_zero fun x hx => ?_
    rw [hZ'] at hx
    rcases hx with hx | ⟨p, rfl⟩
    · exact (y (v - w : LinearMap.ker (proj 𝒱 𝒱')).1).2 x hx
    · have h1 : Y v.1 (pt p) = Y w.1 (pt p) := congrFun hvw p
      have h2 : Y (v.1 - w.1) (pt p) = 0 := by rw [map_sub, Pi.sub_apply, h1, sub_self]
      exact h2
  · -- onto
    obtain ⟨L, hL⟩ := exists_field_values hpt hZ
    have hLZ : ∀ x ∈ Z, (L t).1 x = 0 := fun x hx => (hL t).2 x hx fun ⟨i, hi⟩ => hoff i (hi ▸ hx)
    let v := 𝒱'.cls.symm (General.H1.mk k Z' (dbarL k (L t)))
    have hv0 : General.H1.mk k Z' (𝒱'.A v) = General.H1.mk k Z' (dbarL k (L t)) := 𝒱'.cls.apply_symm_apply _
    have hv : v ∈ LinearMap.ker (proj 𝒱 𝒱') := LinearMap.mem_ker.2 (𝒱.cls.injective (by
      rw [cls_proj, map_zero]
      have h1 : General.H1.mk k Z (𝒱'.A v - dbarL k (L t)) = 0 := mk_mono hsub (by rw [mk_sub, hv0, sub_self])
      rw [mk_sub, mk_dbarL_eq_zero hLZ, sub_zero] at h1
      exact h1))
    exact ⟨⟨v, hv⟩, funext fun p => (vals v hv _ hLZ hv0 p).trans ((hL t).1 p)⟩
  · -- complex linear
    refine vals _ (LinearMap.mem_ker.2 (by rw [proj_rot 𝒱 𝒱' hsub, LinearMap.mem_ker.1 hv, map_zero])) (rotVF k (y v).1) (fun x hx => ?_) ?_ p
    · change k.J x ((y v).1.1 x) = 0
      rw [(y v).2 x hx, map_zero]
    · rw [dbarL_rotVF, ker v hv, mk_smul, ← cls_apply, ← cls_apply, cls_rot]

end Fields

end DomainVar

end SFT
