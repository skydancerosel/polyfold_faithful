import GWMemoir.General.IndexVectorFields

/-!
# The variations of a closed surface with marked points

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.7; HWZ, *Applications of Polyfold Theory I*, §2.1.

`Z ⊆ S` finite.  The variations of `(j, Z)` up to diffeomorphisms are `H¹(S, j, Z) = Ω^{0,1}(TS) / ∂̄ Γ₀(Z)`, the infinitesimal automorphisms are the holomorphic vector fields which vanish on `Z`.

* `holFields j Z`: these vector fields.
* **`finrank_H1_sub_holFields`**: both spaces have finite dimension, and `dim_ℝ H¹(S, j, Z) - dim_ℝ holFields j Z = 2 #Z - 6 (1 + #N - g_a)`, for every surface, stable or not.  For a connected surface without nodes
  this is `6 g - 6 + 2 #Z`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Module Complex
open scoped Manifold ContDiff

noncomputable section

namespace SFT

open GWMemoir GWMemoir.General Polyfold

variable {m : ℕ} {X : NodalSurface m}

/-- **The holomorphic vector fields which vanish on `Z`**: the infinitesimal automorphisms of `(S, j, Z)`. -/
def holFields {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] (k : AlmostComplexStructure E2 M) (Z : Set M) : Submodule ℝ (M → E2) where
  carrier := {ξ | ξ ∈ Gamma0 Z ∧ IsDbar k ξ fun _ => 0}
  zero_mem' := ⟨⟨smoothVectorField_zero, fun _ _ => rfl⟩, isDbar_zero⟩
  add_mem' := by
    rintro ξ η ⟨h1, h2⟩ ⟨h3, h4⟩
    have h5 := h2.add h1.1 h3.1 h4
    exact ⟨⟨h1.1.add h3.1, fun x hx => by rw [Pi.add_apply, h1.2 x hx, h3.2 x hx, add_zero]⟩, by simp only [add_zero] at h5; exact h5⟩
  smul_mem' := by
    rintro r ξ ⟨h1, h2⟩
    have h5 := h2.smul h1.1 (r : ℂ)
    refine ⟨⟨h1.1.smul r, fun x hx => by rw [Pi.smul_apply, h1.2 x hx, smul_zero]⟩, ?_⟩
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at h5
    have e : (fun _ : M => r • (0 : E2 →L[ℝ] E2)) = fun _ => 0 := funext fun _ => smul_zero r
    rw [e] at h5
    exact h5

/-- **The dimension of the variations minus the dimension of the infinitesimal automorphisms**, over `ℝ`. -/
theorem finrank_H1_sub_holFields {Z : Set X.S} (hZ : Z.Finite) :
    FiniteDimensional ℝ (H1 X.j Z) ∧ FiniteDimensional ℝ (holFields X.j Z) ∧
      (finrank ℝ (H1 X.j Z) : ℤ) - finrank ℝ (holFields X.j Z) = 2 * Z.ncard - 6 * (1 + X.nodes.ncard - X.arithGenus) := by
  classical
  have : Fintype Z := hZ.fintype
  let D := (tanSys X).D
  let M : Submodule ℂ (tanSys X).sec := LinearMap.ker (evalAt X Z)
  let D' : M →ₗ[ℂ] (tanSys X).frm := D ∘ₗ M.subtype
  have h1 : ∀ s : M, toVF s.1.1 ∈ Gamma0 Z := fun s => ⟨smooth_toVF s.1.2, fun z hz => by
    have h : s.1.1 z = 0 := congrFun s.2 ⟨z, hz⟩
    rw [toVF, h, map_zero]⟩
  have h2 : ∀ (s : M) (A : Omega01 X.j), IsDbar X.j (toVF s.1.1) A.val → D' s = formEquiv X A :=
    fun s A hA => by
      rw [← D_vfCoef (h1 s).1 hA]
      exact congrArg D (Subtype.ext (vfCoef_toVF _).symm)
  have hrange : (imDbar X.j Z).map (formEquiv X : Omega01 X.j →ₗ[ℂ] (tanSys X).frm) =
      LinearMap.range D' := by
    ext θ
    constructor
    · rintro ⟨A, ⟨ξ, hξ, hA⟩, rfl⟩
      refine ⟨⟨⟨vfCoef ξ, vfCoef_mem hξ.1⟩, funext fun z => ?_⟩, D_vfCoef hξ.1 hA⟩
      change dC (ctr z.1) z.1 (ξ z.1) = 0
      rw [hξ.2 _ z.2, map_zero]
    · rintro ⟨s, rfl⟩
      obtain ⟨A, hA⟩ := exists_isDbar X.j (h1 s).1
      exact ⟨A, ⟨_, h1 s, hA⟩, (h2 s A hA).symm⟩
  -- the kernel
  have hker : ∀ s : M, s ∈ LinearMap.ker D' ↔ IsDbar X.j (toVF s.1.1) fun _ => 0 := fun s => by
    obtain ⟨A, hA⟩ := exists_isDbar X.j (h1 s).1
    constructor
    · intro hs
      have h3 : formEquiv X A = 0 := (h2 s A hA).symm.trans hs
      have h4 : A = 0 := (formEquiv X).map_eq_zero_iff.1 h3
      rw [h4] at hA
      exact hA
    · intro hs
      exact (h2 s 0 hs).trans (map_zero (formEquiv X))
  let e₀ : LinearMap.ker D' →ₗ[ℝ] holFields X.j Z :=
    { toFun := fun s => ⟨toVF s.1.1.1, h1 s.1, (hker s.1).1 s.2⟩
      map_add' := fun s t => Subtype.ext (funext fun z => map_add (dCsymm (ctr z) z) _ _)
      map_smul' := fun r s => Subtype.ext (funext fun z => by
        change dCsymm (ctr z) z ((r : ℂ) * s.1.1.1 z) = r • dCsymm (ctr z) z (s.1.1.1 z)
        rw [← map_smul, Complex.real_smul]) }
  have hb : Bijective e₀ := by
    constructor
    · intro s t hst
      have h3 : toVF s.1.1.1 = toVF t.1.1.1 := congrArg Subtype.val hst
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      rw [← vfCoef_toVF s.1.1.1, h3, vfCoef_toVF]
    · rintro ⟨ξ, hξ, hd⟩
      have e1 : toVF (vfCoef ξ) = ξ := funext fun z => (ctr_holChart z).dCsymm_dC (mem_ctr z) _
      let s : M := ⟨⟨vfCoef ξ, vfCoef_mem hξ.1⟩, funext fun z => by
        change dC (ctr z.1) z.1 (ξ z.1) = 0
        rw [hξ.2 _ z.2, map_zero]⟩
      refine ⟨⟨s, (hker s).2 ?_⟩, Subtype.ext e1⟩
      change IsDbar X.j (toVF (vfCoef ξ)) _
      rw [e1]; exact hd
  let e := LinearEquiv.ofBijective e₀ hb
  -- the index
  obtain ⟨hf, hi⟩ := index_tangent (finite_funSys X)
  let R : (LinearMap.range (LinearMap.id : (tanSys X).frm →ₗ[ℂ] (tanSys X).frm)).comap D
      →ₗ[ℂ] (Z → ℂ) := evalAt X Z ∘ₗ Submodule.subtype _
  have hR : Surjective R := fun v => by
    obtain ⟨s, hs⟩ := evalAt_surjective hZ v
    exact ⟨⟨s, ⟨_, rfl⟩⟩, hs⟩
  have hk : ∀ a, R a = 0 ↔ ∃ a' : M, M.subtype a' = a := fun a =>
    ⟨fun ha => ⟨⟨a.1, ha⟩, rfl⟩, fun ⟨a', ha'⟩ => by
      change evalAt X Z a.1 = 0; rw [← ha']; exact a'.2⟩
  have hs : ∀ b, ∃ a b', b = D a + (LinearMap.id : (tanSys X).frm →ₗ[ℂ] (tanSys X).frm) b' :=
    fun b => ⟨0, b, by rw [map_zero, zero_add]; rfl⟩
  have f1 : HasFiniteIndex D' := (hasFiniteIndex_extend_iff (D' := D') (i := M.subtype)
    Function.injective_id hs M.injective_subtype (fun _ => rfl) R hR hk).1 hf
  have e1 : linIndex D = linIndex D' + _ := linIndex_extend (D' := D') (i := M.subtype)
    Function.injective_id hs M.injective_subtype (fun _ => rfl) R hR hk f1
  let q := Submodule.Quotient.equiv (imDbar X.j Z) (LinearMap.range D') (formEquiv X) hrange
  have f2 := f1.finite_coker
  have f3 : FiniteDimensional ℂ (LinearMap.ker D') := f1.finite_ker
  have f4 : FiniteDimensional ℂ (H1 X.j Z) := Module.Finite.equiv q.symm
  have f5 : FiniteDimensional ℝ (LinearMap.ker D') := FiniteDimensional.complexToReal _
  refine ⟨FiniteDimensional.complexToReal _, Module.Finite.equiv e, ?_⟩
  have e2 : linIndex D = 3 * (1 + X.nodes.ncard - X.arithGenus) := by rw [← index_funSys]; exact hi
  have e3 : (finrank ℂ (Z → ℂ) : ℤ) = Z.ncard := by
    rw [Module.finrank_fintype_fun_eq_card, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have e4 : linIndex D' = finrank ℂ (LinearMap.ker D') - (finrank ℂ (H1 X.j Z) : ℤ) := by
    rw [q.finrank_eq, linIndex]
  have e5 : finrank ℝ (LinearMap.ker D') = 2 * finrank ℂ (LinearMap.ker D') := finrank_real_of_complex _
  have e6 : finrank ℝ (H1 X.j Z) = 2 * finrank ℂ (H1 X.j Z) := finrank_real_of_complex _
  rw [← e.finrank_eq, e5, e6]
  rw [e2, e3, e4] at e1
  push_cast
  linarith

end SFT
