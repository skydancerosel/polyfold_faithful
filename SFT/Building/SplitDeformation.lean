import SFT.Building.FamilyPull
import GWMemoir.General.DeformationStable

/-!
# Good deformations which are chosen component by component

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Definition 2.6 and Proposition 2.7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field
Theory* (arXiv 1808.07147), Lecture 8.4 and Definition 8.6.

Let `α = (S, j, M, D)` be a stable noded surface. `H¹(α)` is the direct sum of the parts of the connected components of `S`. A good deformation `v ↦ j(v)` need not respect this
decomposition: on a component `C` the structure `j(v)` may depend on the parameters of the other components, by diffeomorphisms of `C`. Here the deformation is chosen such that it
does respect it.

* **`IsSplit`**: for every component `C` there is a complex linear map `P` of the parameters such that `j(v) = j(P v)` on `C` and `j(P v) = j` off `C`.
* `patchΩ`, `isDbar_patch`: forms and vector fields given on the components.
* **`exists_split_section`**: an equivariant section `s` of `Ω^{0,1}(α) → H¹(α)` with `s(e) = s(P_C e)` on `C`, where `P_C` is the multiplication with the characteristic function
  of `C`. If `s₀` is any equivariant section, then `s(e) = s₀(P_C e)` on `C` is one.
* **`exists_split_goodDeformation`**: Proposition 2.7 of the memoir with a split deformation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Complex
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure MarkedSurface

noncomputable section

namespace SFT

/-! ## 1. Forms and vector fields given on the components -/

section Patch

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M}

/-- The component is locally constant. -/
theorem eventually_mk_eq (x : M) : ∀ᶠ y : M in 𝓝 x, ConnectedComponents.mk y = ConnectedComponents.mk x := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E2 M
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent : x ∈ connectedComponent x)] with y hy
  exact ConnectedComponents.coe_eq_coe'.2 hy

theorem smoothField_congr {A B : M → E2 →L[ℝ] E2} {x : M} (hA : SmoothField A) (h : B =ᶠ[𝓝 x] A) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id B x) x :=
  (hA x).congr_of_eventuallyEq (h.mono fun y hy => by simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, hy])

/-- **The form which is `A_C` on the component `C`.** -/
def patchΩ (A : ConnectedComponents M → Omega01 k) : Omega01 k :=
  Omega01.mk (fun x => (A x).val x) (fun x => smoothField_congr (A x).smooth ((eventually_mk_eq x).mono fun y hy => congrArg (fun C => (A C).val y) hy))
    fun x v => (A x).anti x v

theorem patchΩ_val (A : ConnectedComponents M → Omega01 k) (x : M) : (patchΩ A).val x = (A x).val x := rfl

/-- The vector field which is `ξ_C` on the component `C`. -/
def patchV (ξ : ConnectedComponents M → M → E2) (x : M) : E2 := ξ x x

theorem patchV_mem {Z : Set M} {ξ : ConnectedComponents M → M → E2} (h : ∀ C, ξ C ∈ Gamma0 Z) : patchV ξ ∈ Gamma0 Z :=
  ⟨fun x => ((h x).1 x).congr_of_eventuallyEq ((eventually_mk_eq x).mono fun y hy => by simp only [patchV, hy]), fun x hx => (h x).2 x hx⟩

theorem isDbar_patch {ξ : ConnectedComponents M → M → E2} {A : ConnectedComponents M → Omega01 k} (h : ∀ C, IsDbar k (ξ C) (A C).val) :
    IsDbar k (patchV ξ) (patchΩ A).val := fun φ hφ x hx v => by
  have h1 : readVF φ (patchV ξ) =ᶠ[𝓝 x] readVF φ (ξ x) := (eventually_mk_eq x).mono fun y hy => by simp only [readVF, patchV, hy]
  rw [dC_congr h1]
  exact h x φ hφ x hx v

open Classical in
/-- The multiplication with the characteristic function of the component `C`. -/
def cutΩ (C : ConnectedComponents M) : Omega01 k →ₗ[ℂ] Omega01 k where
  toFun A := patchΩ fun C' => if C' = C then A else 0
  map_add' A B := Omega01.ext fun x v => by
    rw [Omega01.add_apply, patchΩ_val, patchΩ_val, patchΩ_val]
    split_ifs
    · rfl
    · exact (add_zero _).symm
  map_smul' z A := Omega01.ext fun x v => by
    rw [RingHom.id_apply, Omega01.smul_apply, patchΩ_val, patchΩ_val]
    split_ifs
    · rfl
    · simp

open Classical in
theorem cutΩ_val (C : ConnectedComponents M) (A : Omega01 k) (x : M) : (cutΩ C A).val x = (if ConnectedComponents.mk x = C then A else 0 : Omega01 k).val x := rfl

theorem cutΩ_of_eq {C : ConnectedComponents M} (A : Omega01 k) {x : M} (h : (x : ConnectedComponents M) = C) : (cutΩ C A).val x = A.val x := by
  rw [cutΩ_val, if_pos h]

theorem cutΩ_of_ne {C : ConnectedComponents M} (A : Omega01 k) {x : M} (h : (x : ConnectedComponents M) ≠ C) : (cutΩ C A).val x = 0 := by
  rw [cutΩ_val, if_neg h]; rfl

theorem cutΩ_mem {Z : Set M} (C : ConnectedComponents M) {A : Omega01 k} (hA : A ∈ imDbar k Z) : cutΩ C A ∈ imDbar k Z := by
  classical
  obtain ⟨ξ, hξ, h⟩ := hA
  refine ⟨patchV fun C' => if C' = C then ξ else fun _ => 0, patchV_mem fun C' => ?_, isDbar_patch fun C' => ?_⟩
  · split_ifs
    exacts [hξ, ⟨smoothVectorField_zero, fun _ _ => rfl⟩]
  · split_ifs
    exacts [h, isDbar_zero]

/-- **The part of a class in `H¹` which belongs to the component `C`.** -/
def cutH (Z : Set M) (C : ConnectedComponents M) : General.H1 k Z →ₗ[ℂ] General.H1 k Z :=
  (imDbar k Z).mapQ (imDbar k Z) (cutΩ C) fun _ => cutΩ_mem C

theorem cutH_mk (Z : Set M) (C : ConnectedComponents M) (A : Omega01 k) : cutH Z C (H1.mk k Z A) = H1.mk k Z (cutΩ C A) := rfl

theorem cutH_self (Z : Set M) (C : ConnectedComponents M) (e : General.H1 k Z) : cutH Z C (cutH Z C e) = cutH Z C e := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ e
  refine congrArg (H1.mk k Z) (Omega01.ext fun x v => ?_)
  by_cases h : (x : ConnectedComponents M) = C
  · rw [cutΩ_of_eq _ h]
  · rw [cutΩ_of_ne _ h, cutΩ_of_ne _ h]

theorem cutH_ne (Z : Set M) {C C' : ConnectedComponents M} (hC : C ≠ C') (e : General.H1 k Z) : cutH Z C (cutH Z C' e) = 0 := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ e
  have h1 : cutΩ C (cutΩ C' A) = 0 := Omega01.ext fun x v => by
    by_cases h : (x : ConnectedComponents M) = C
    · rw [cutΩ_of_eq _ h, cutΩ_of_ne _ fun h' => hC (h.symm.trans h')]; rfl
    · rw [cutΩ_of_ne _ h]; rfl
  change H1.mk k Z (cutΩ C (cutΩ C' A)) = 0
  rw [h1]; exact map_zero (imDbar k Z).mkQ

/-- **A section made of its values on the components**: `s(e) = s₀(1_C e)` on `C`. -/
def splitS {Z : Set M} (s₀ : General.H1 k Z →ₗ[ℂ] Omega01 k) : General.H1 k Z →ₗ[ℂ] Omega01 k where
  toFun e := patchΩ fun C => s₀ (cutH Z C e)
  map_add' e e' := Omega01.ext fun x v => by
    rw [Omega01.add_apply, patchΩ_val, patchΩ_val, patchΩ_val, map_add, map_add, Omega01.add_apply]
  map_smul' z e := Omega01.ext fun x v => by
    rw [RingHom.id_apply, Omega01.smul_apply, patchΩ_val, patchΩ_val, map_smul, map_smul, Omega01.smul_apply]

theorem splitS_val {Z : Set M} (s₀ : General.H1 k Z →ₗ[ℂ] Omega01 k) (e : General.H1 k Z) (x : M) :
    (splitS s₀ e).val x = (s₀ (cutH Z x e)).val x := rfl

/-- It is again a section. -/
theorem mk_splitS {Z : Set M} {s₀ : General.H1 k Z →ₗ[ℂ] Omega01 k} (h : ∀ e, H1.mk k Z (s₀ e) = e) (e : General.H1 k Z) : H1.mk k Z (splitS s₀ e) = e := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ e
  have h1 : ∀ C : ConnectedComponents M, ∃ ξ ∈ Gamma0 Z, IsDbar k ξ (s₀ (cutH Z C (H1.mk k Z A)) - cutΩ C A).val := fun C => by
    have h2 : H1.mk k Z (s₀ (cutH Z C (H1.mk k Z A)) - cutΩ C A) = 0 := by
      refine (map_sub (imDbar k Z).mkQ _ _).trans (sub_eq_zero.2 ?_)
      exact (h _).trans (cutH_mk Z C A)
    exact H1.mk_eq_zero.1 h2
  choose ξ hξ hd using h1
  have h3 : splitS s₀ (H1.mk k Z A) - A = patchΩ fun C => s₀ (cutH Z C (H1.mk k Z A)) - cutΩ C A := Omega01.ext fun x v => by
    change (splitS s₀ (H1.mk k Z A)).val x v - A.val x v = (s₀ (cutH Z x (H1.mk k Z A))).val x v - (cutΩ (x : ConnectedComponents M) A).val x v
    rw [splitS_val, cutΩ_of_eq A rfl]
  have h4 : H1.mk k Z (splitS s₀ (H1.mk k Z A) - A) = 0 := H1.mk_eq_zero.2 ⟨patchV ξ, patchV_mem hξ, h3 ▸ isDbar_patch hd⟩
  exact sub_eq_zero.1 ((map_sub (imDbar k Z).mkQ _ _).symm.trans h4)

/-- `s(1_C e) = 1_C s(e)`. -/
theorem splitS_cut {Z : Set M} (s₀ : General.H1 k Z →ₗ[ℂ] Omega01 k) (C : ConnectedComponents M) (e : General.H1 k Z) (x : M) :
    ((x : ConnectedComponents M) = C → (splitS s₀ (cutH Z C e)).val x = (splitS s₀ e).val x) ∧
      ((x : ConnectedComponents M) ≠ C → (splitS s₀ (cutH Z C e)).val x = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [splitS_val, splitS_val, h, cutH_self]
  · rw [splitS_val, cutH_ne Z h, map_zero]; rfl

end Patch

/-! ## 2. The section and the deformation -/

variable {L : Type}

/-- **A good deformation which respects the components**: for every component `C` there is a complex linear map `P` of the parameters with `j(v) = j(P v)` on `C` and
`j(P v) = j` off `C`. -/
def IsSplit {α : MarkedSurface L} (𝔡 : GoodDeformation α) : Prop :=
  ∀ x : α.X.S, ∃ P : 𝔡.E →L[ℂ] 𝔡.E, ∀ v ∈ 𝔡.V, (∀ y ∈ connectedComponent x, (𝔡.j v).J y = (𝔡.j (P v)).J y) ∧ ∀ y ∉ connectedComponent x, (𝔡.j (P v)).J y = α.X.j.J y

section Section

variable {α : MarkedSurface L}

/-- An automorphism maps components to components. -/
theorem mk_autIso_eq_iff (g : α.Aut) (x y : α.X.S) : (((autIso g).φ x : α.X.S) : ConnectedComponents α.X.S) = ((autIso g).φ y : α.X.S) ↔ (x : ConnectedComponents α.X.S) = y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := (autIso g).φ.symm.continuous.image_connectedComponent_subset ((autIso g).φ y) (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 h))
    have e1 : (autIso g).φ.symm ((autIso g).φ x) = x := (autIso g).φ.symm_apply_apply x
    have e2 : (autIso g).φ.symm ((autIso g).φ y) = y := (autIso g).φ.symm_apply_apply y
    rw [e1, e2] at h2
    exact ConnectedComponents.coe_eq_coe'.2 h2
  · exact ConnectedComponents.coe_eq_coe'.2 ((autIso g).φ.continuous.image_connectedComponent_subset y (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 h)))

/-- `g ∗ (1_C e) = 1_{g(C)} (g ∗ e)`. -/
theorem act_cutH (g : α.Aut) (x : α.X.S) (e : α.H1) :
    α.act g (cutH α.Z (x : ConnectedComponents α.X.S) e) = cutH α.Z ((autIso g).φ x : α.X.S) (α.act g e) := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ e
  refine congrArg (H1.mk _ α.Z) (Omega01.ext fun y v => ?_)
  obtain ⟨y, rfl⟩ := (autIso g).φ.surjective y
  change dg (autIso g).φ ((autIso g).φ.symm ((autIso g).φ y)) ((cutΩ (x : ConnectedComponents α.X.S) A).val ((autIso g).φ.symm ((autIso g).φ y)) _) =
    (cutΩ ((autIso g).φ x : ConnectedComponents α.X.S) (pushAut g A)).val ((autIso g).φ y) v
  by_cases h : (y : ConnectedComponents α.X.S) = x
  · rw [cutΩ_of_eq (pushAut g A) ((mk_autIso_eq_iff g y x).2 h), cutΩ_of_eq A (by rw [(autIso g).φ.symm_apply_apply]; exact h)]; rfl
  · rw [cutΩ_of_ne (pushAut g A) (fun h' => h ((mk_autIso_eq_iff g y x).1 h')), cutΩ_of_ne A (by rw [(autIso g).φ.symm_apply_apply]; exact h)]
    exact map_zero _

/-- **An equivariant section which respects the components.** -/
theorem exists_split_section (h : α.Admissible) [Finite α.Aut] :
    ∃ (s : α.H1 →ₗ[ℂ] Omega01 α.X.j) (U : Set α.X.S), IsOpen U ∧ α.Z ⊆ U ∧ (∀ e, H1.mk _ _ (s e) = e) ∧ (∀ e, ∀ x ∈ U, (s e).val x = 0) ∧
      (∀ g e, s (α.act g e) = pushAut g (s e)) ∧ ∀ (C : ConnectedComponents α.X.S) e (x : α.X.S), ((x : ConnectedComponents α.X.S) = C → (s (cutH α.Z C e)).val x = (s e).val x) ∧
        ((x : ConnectedComponents α.X.S) ≠ C → (s (cutH α.Z C e)).val x = 0) := by
  obtain ⟨s₀, U, h1, h2, h3, h4, h5⟩ := exists_equivariant_section h
  refine ⟨splitS s₀, U, h1, h2, mk_splitS h3, fun e x hx => h4 _ x hx, fun g e => Omega01.ext fun y v => ?_, splitS_cut s₀⟩
  obtain ⟨y, rfl⟩ := (autIso g).φ.surjective y
  have e1 : s₀ (cutH α.Z ((autIso g).φ y : α.X.S) (α.act g e)) = pushAut g (s₀ (cutH α.Z (y : ConnectedComponents α.X.S) e)) := by rw [← act_cutH, h5]
  refine (congrArg (fun A : Omega01 α.X.j => A.val ((autIso g).φ y) v) e1).trans ?_
  change dg (autIso g).φ ((autIso g).φ.symm ((autIso g).φ y)) ((s₀ (cutH α.Z (y : ConnectedComponents α.X.S) e)).val ((autIso g).φ.symm ((autIso g).φ y)) _) =
    dg (autIso g).φ ((autIso g).φ.symm ((autIso g).φ y)) ((splitS s₀ e).val ((autIso g).φ.symm ((autIso g).φ y)) _)
  rw [splitS_val, (autIso g).φ.symm_apply_apply]
  rfl

end Section

/-- **Proposition 2.7 of the memoir with a deformation which respects the components.** -/
theorem exists_split_goodDeformation {α : MarkedSurface L} (h : α.Admissible) (hst : α.IsStable) : ∃ 𝔡 : GoodDeformation α, 𝔡.IsStronglyComplex ∧ IsSplit 𝔡 := by
  have : Finite α.Aut := hst
  have hker : ∀ V ∈ Gamma0 α.Z, IsDbar α.X.j V (0 : Omega01 α.X.j).val → V = 0 := fun V hV hd => dbar_injective_of_stable hst hV hd
  have hZ := finite_Z h
  have hfin : FiniteDimensional ℂ α.H1 := finiteDimensional_H1_of_stable h hst
  obtain ⟨s₁, U, hUo, hZU, hs1, hs2, hs3, hs4⟩ := exists_split_section h
  let E : Type := Fin (Module.finrank ℂ α.H1) → ℂ
  let ε : E ≃ₗ[ℂ] α.H1 := (Module.finBasis ℂ α.H1).equivFun.symm
  let s : E →ₗ[ℂ] Omega01 α.X.j := s₁.comp ε.toLinearMap
  have hsε : ∀ v, s v = s₁ (ε v) := fun v => rfl
  let ρL : α.Aut →* (E →ₗ[ℂ] E) :=
    { toFun := fun g => ε.symm.toLinearMap.comp ((α.act g).comp ε.toLinearMap)
      map_one' := by
        refine LinearMap.ext fun v => ?_
        simp
      map_mul' := fun f g => by
        refine LinearMap.ext fun v => ?_
        simp [map_mul] }
  let ρ : α.Aut →* (E →L[ℂ] E) :=
    { toFun := fun g => LinearMap.toContinuousLinearMap (ρL g)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun f g => by rw [map_mul]; rfl }
  have hρ : ∀ g v, ε (ρ g v) = α.act g (ε v) := fun g v => ε.apply_symm_apply _
  have hsρ : ∀ g v, s (ρ g v) = pushAut g (s v) := fun g v => by rw [hsε, hρ, hs3, hsε]
  have key := eventually_bijective_ks s hZ hker
    (fun v hv => ε.map_eq_zero_iff.1 ((hs1 (ε v)).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hv)))
    (fun A => ⟨ε.symm (H1.mk _ _ A), (Submodule.Quotient.mk_eq_zero _).1 (by
      refine (map_sub (imDbar α.X.j α.Z).mkQ _ _).trans ?_
      refine sub_eq_zero.2 ?_
      rw [hsε, ε.apply_symm_apply]
      exact (hs1 _).symm)⟩)
  obtain ⟨W, hW, hWo, hW0⟩ := _root_.eventually_nhds_iff.1 key
  let V : Set E := ⋂ g : α.Aut, ρ g ⁻¹' W
  have hVW : V ⊆ W := fun v hv => by
    have := mem_iInter.1 hv 1
    rwa [map_one] at this
  have hVinv : ∀ g, ∀ v ∈ V, ρ g v ∈ V := fun g v hv => mem_iInter.2 fun f => by
    have := mem_iInter.1 hv (f * g)
    rw [map_mul] at this
    exact this
  have hgood : ∀ v ∈ V, ∀ᶠ v' in 𝓝 v, Good (halfI s) v' := fun v hv => (hW v (hVW hv)).choose
  refine ⟨{
    E := E
    ρ := ρ
    natural := ⟨ε, hρ⟩
    V := V
    isOpen_V := isOpen_iInter_of_finite fun g => hWo.preimage (ρ g).continuous
    zero_mem := mem_iInter.2 fun g => by rw [mem_preimage, map_zero]; exact hW0
    invariant := hVinv
    j := famJ (halfI s)
    j_zero := famJ_zero _
    smooth := fun v hv => smoothJ_famJ (hgood v hv)
    symmetric := fun g v hv => isHolDiffeo_famJ (halfI s) (autIso g).holo (by
        change (I / 2) • s (ρ g v) = pushAut g ((I / 2) • s v)
        rw [hsρ, map_smul]) (hgood v hv).self_of_nhds (hgood _ (hVinv g v hv)).self_of_nhds
    constant := ⟨U, hUo, hZU, fun v _ x hx => famJ_eq_of_zero _ (by
        ext1 w
        change ((I / 2 : ℂ) • s v).val x w = 0
        rw [Omega01.smul_apply, hsε, hs2 _ x hx]; simp)⟩
    effective := fun v hv => (hW v (hVW hv)).choose_spec }, fun v hv δ => KSfield_famJ_I (hgood v hv) δ, fun x => ?_⟩
  -- the map `P`
  let P : E →L[ℂ] E := LinearMap.toContinuousLinearMap (ε.symm.toLinearMap.comp ((cutH α.Z (x : ConnectedComponents α.X.S)).comp ε.toLinearMap))
  have hP : ∀ v, ε (P v) = cutH α.Z (x : ConnectedComponents α.X.S) (ε v) := fun v => ε.apply_symm_apply _
  have h1 : ∀ v, ∀ y ∈ connectedComponent x, (halfI s (P v)).val y = (halfI s v).val y := fun v y hy => by
    ext1 w
    change ((I / 2 : ℂ) • s (P v)).val y w = ((I / 2 : ℂ) • s v).val y w
    rw [Omega01.smul_apply, Omega01.smul_apply, hsε, hsε, hP, (hs4 _ _ y).1 (ConnectedComponents.coe_eq_coe'.2 hy)]
  have h2 : ∀ v, ∀ y ∉ connectedComponent x, (halfI s (P v)).val y = 0 := fun v y hy => by
    have h3 : (s (P v)).val y = 0 := by rw [hsε, hP]; exact (hs4 _ _ y).2 fun h => hy (ConnectedComponents.coe_eq_coe'.1 h)
    ext1 w
    change ((I / 2 : ℂ) • s (P v)).val y w = 0
    rw [Omega01.smul_apply, h3]; simp
  refine ⟨P, fun v hv => ⟨fun y hy => ?_, fun y hy => famJ_eq_of_zero _ (h2 v y hy)⟩⟩
  have hv := (hgood v hv).self_of_nhds
  have hv' : Good (halfI s) (P v) := fun y => by
    by_cases hy : y ∈ connectedComponent x
    · rw [h1 v y hy]; exact hv y
    · rw [h2 v y hy]; exact (add_zero (1 : E2 →L[ℝ] E2)).symm ▸ isUnit_one
  change (famJ (halfI s) v).J y = (famJ (halfI s) (P v)).J y
  rw [famJ_J hv, famJ_J hv', h1 v y hy]

end SFT
