import SFT.Orientation.FloorTransfer

/-!
# The relation between the variables of two floors is closed

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The derivative of a transition between two charts can be computed directly in smooth directions only. The relation `IsRelatedAlong` between the variables on the two sides is, for given variables, the solvability of a linear system for a vector field `η` with prescribed `∂̄ η` and a shift `r`;
the space of these data has finite dimension. So the relation passes to limits.

* `mem_of_dense`: a linear condition of finite dimension which holds for a dense set of directions holds for all directions.
* `velSub`: the space of the vector fields `η` together with the variations `(v, v')` with `∂̄ η = ½ i (A_v - e^* A'_{v'})`; it has finite dimension.
* `exists_vel_of_dense`: the solvability of a linear system for `(η, r)` passes to limits.
* **`isRelatedAlong_of_dense`**: if two continuous linear maps have related values on a dense set, they have related values everywhere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open NodedSurface EndSystem EndBundle SFT.Orientation

/-- **A linear condition of finite dimension** which holds on a dense set holds everywhere. -/
theorem mem_of_dense {E₀ T : Type*} [AddCommGroup E₀] [Module ℝ E₀] [TopologicalSpace E₀] [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] [IsTopologicalAddGroup T] [ContinuousSMul ℝ T] [T2Space T] (F : E₀ →L[ℝ] T) (P : Submodule ℝ T) [FiniteDimensional ℝ P]
    {D : Set E₀} (hD : Dense D) (h : ∀ d ∈ D, F d ∈ P) (x : E₀) : F x ∈ P :=
  (P.closed_of_finiteDimensional.preimage F.continuous).closure_subset_iff.2 (fun d hd => h d hd) (hD x)

section Vel

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {U : Type} [AddCommGroup U] [Module ℝ U]

/-- **The vector fields with zeros in `Z₀` and `∂̄ η = B (v)`**, together with `v`. -/
def velSub (Z₀ : Set M) (B : U →ₗ[ℝ] Omega01 k) : Submodule ℝ (U × (M → E2)) where
  carrier := {g | SmoothVectorField g.2 ∧ (∀ x ∈ Z₀, g.2 x = 0) ∧ IsDbar k g.2 (B g.1).val}
  zero_mem' := ⟨smoothVectorField_zero, fun _ _ => rfl, by change IsDbar k _ (B 0).val; rw [map_zero]; exact isDbar_zero⟩
  add_mem' := by
    rintro g g' ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨a1.add b1, fun x hx => by rw [Prod.snd_add, Pi.add_apply, a2 x hx, b2 x hx, add_zero], ?_⟩
    change IsDbar k _ (B (g.1 + g'.1)).val
    rw [map_add]
    exact a3.add a1 b1 b3
  smul_mem' := by
    rintro c g ⟨b1, b2, b3⟩
    have b3' := IsDbar.smul b1 b3 (c : ℂ)
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at b3'
    refine ⟨b1.smul c, fun x hx => by rw [Prod.smul_snd, Pi.smul_apply, b2 x hx, smul_zero], ?_⟩
    change IsDbar k _ (B (c • g.1)).val
    rw [map_smul]
    exact (congrArg (IsDbar k _) (funext fun x => (congrFun (DomainVar.val_smul c _) x).symm)).mp b3'

theorem finiteDimensional_velSub [FiniteDimensional ℝ U] {Z₀ Z₂ : Set M} (hZ : Z₂.Finite) (hol : holFields k Z₂ = ⊥) (B : U →ₗ[ℝ] Omega01 k) : FiniteDimensional ℝ (velSub Z₀ B) := by
  haveI := hZ.fintype
  let ρ : velSub Z₀ B →ₗ[ℝ] U × (Z₂ → E2) := (LinearMap.prodMap LinearMap.id (LinearMap.pi fun z : Z₂ => LinearMap.proj (z : M))) ∘ₗ (velSub Z₀ B).subtype
  refine Module.Finite.of_injective ρ ((injective_iff_map_eq_zero ρ).2 fun g hg => Subtype.ext ?_)
  obtain ⟨⟨v, η⟩, a1, a2, a3⟩ := g
  have h1 : v = 0 := congrArg Prod.fst hg
  have h2 : ∀ z ∈ Z₂, η z = 0 := fun z hz => congrFun (congrArg Prod.snd hg) ⟨z, hz⟩
  subst h1
  have h3 : η ∈ holFields k Z₂ := ⟨⟨a1, h2⟩, by change IsDbar k η (B 0).val at a3; rw [map_zero] at a3; exact a3⟩
  rw [hol] at h3
  exact Prod.ext rfl ((Submodule.mem_bot ℝ).1 h3)

/-- **The solvability of the system for `(η, r)` passes to limits.** -/
theorem exists_vel_of_dense [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [T2Space U] [FiniteDimensional ℝ U] {Z₀ Z₂ : Set M} (hZ : Z₂.Finite) (hol : holFields k Z₂ = ⊥) (B : U →ₗ[ℝ] Omega01 k) {R G I₀ E₀ : Type*} [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] (c : I₀ → (M → E2) →ₗ[ℝ] G) (s : I₀ → R →ₗ[ℝ] G) (d : I₀ → E₀ →L[ℝ] G) (v : E₀ →L[ℝ] U) {S : Set E₀} (hS : Dense S)
    (h : ∀ x ∈ S, ∃ (r : R) (η : M → E2), (v x, η) ∈ velSub Z₀ B ∧ ∀ y, d y x = c y η + s y r) (x : E₀) : ∃ (r : R) (η : M → E2), (v x, η) ∈ velSub Z₀ B ∧ ∀ y, d y x = c y η + s y r := by
  haveI : FiniteDimensional ℝ (velSub Z₀ B) := finiteDimensional_velSub hZ hol B
  let L : ((velSub Z₀ B) × R) →ₗ[ℝ] U × (I₀ → G) := (LinearMap.fst ℝ U (M → E2) ∘ₗ (velSub Z₀ B).subtype ∘ₗ LinearMap.fst ℝ _ R).prod
    (LinearMap.pi fun y => c y ∘ₗ LinearMap.snd ℝ U (M → E2) ∘ₗ (velSub Z₀ B).subtype ∘ₗ LinearMap.fst ℝ _ R + s y ∘ₗ LinearMap.snd ℝ (velSub Z₀ B) R)
  let F : E₀ →L[ℝ] U × (I₀ → G) := v.prod (ContinuousLinearMap.pi d)
  obtain ⟨⟨⟨⟨w, η⟩, k1⟩, r⟩, hz⟩ := mem_of_dense F (LinearMap.range L) hS (fun z hz => by
    obtain ⟨r, η, h1, h2⟩ := h z hz
    exact ⟨(⟨(v z, η), h1⟩, r), Prod.ext rfl (funext fun y => (h2 y).symm)⟩) x
  have h1 : w = v x := congrArg Prod.fst hz
  subst h1
  exact ⟨r, η, k1, fun y => (congrFun (congrArg Prod.snd hz) y).symm⟩

end Vel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {Φ : Q → ι → ℝ} {Φ' : Q → ι' → ℝ} {𝒜 : Ambient J Φ} {𝒜' : Ambient J Φ'}
  {X Y : NodedSurface} [Nonempty X.S] [Nonempty Y.S] {e : X.Iso Y} {W : EndSystem X} {W' : EndSystem Y} {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q}
  {h : W.IsSmoothCylMap J.Jtilde a u} {h' : W'.IsSmoothCylMap J.Jtilde a' u'} [Fintype W.Γ] [Fintype W'.Γ]
  {D₀ : PunctChoice W J a u} {D₁ : PunctChoice W' J a' u'} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {Z₀ Z₂ : Set X.S} {Z : Set X.S} {Z' : Set Y.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {𝒱 : DomainVar X.j Z V} {𝒱' : DomainVar Y.j Z' V'} {𝓁 : FloorLevels W I}
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]

/-- **The relation passes to limits**: if the values of two continuous linear maps are related on a dense set, they are related everywhere. -/
theorem isRelatedAlong_of_dense (hZ : Z₂.Finite) (hol : holFields X.j Z₂ = ⊥) {t : ℝ} (F₁ : E₀ →L[ℝ] V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (F₂ : E₀ →L[ℝ] V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜' h') hℓ) {S : Set E₀} (hS : Dense S)
    (hr : ∀ x ∈ S, IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 (F₁ x) (F₂ x) t) (x : E₀) : IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 (F₁ x) (F₂ x) t := by
  let B : V × V' →ₗ[ℝ] Omega01 X.j := (Complex.I / 2) • ((𝒱.A : V →ₗ[ℝ] Omega01 X.j) ∘ₗ LinearMap.fst ℝ V V' - ((isoHol e).pullΩ.restrictScalars ℝ) ∘ₗ (𝒱'.A : V' →ₗ[ℝ] Omega01 Y.j) ∘ₗ LinearMap.snd ℝ V V')
  let c : {y // y ∉ W.pts} → (X.S → E2) →ₗ[ℝ] ℝ × (ι' → ℝ) := fun y => (tanG e 𝒜 𝒜' u' y : ℝ × (ι → ℝ) →ₗ[ℝ] ℝ × (ι' → ℝ)) ∘ₗ (X.d (ambMap Φ a u) y : E2 →ₗ[ℝ] ℝ × (ι → ℝ)) ∘ₗ LinearMap.proj (y : X.S)
  let s : {y // y ∉ W.pts} → (I → ℝ) →ₗ[ℝ] ℝ × (ι' → ℝ) := fun y => (tanG e 𝒜 𝒜' u' y : ℝ × (ι → ℝ) →ₗ[ℝ] ℝ × (ι' → ℝ)) ∘ₗ LinearMap.proj (y : X.S) ∘ₗ (𝓁.shiftF ι - t • 𝓁.cylF ι)
  let d : {y // y ∉ W.pts} → E₀ →L[ℝ] ℝ × (ι' → ℝ) := fun y =>
    fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) ∘L (ContinuousLinearMap.snd ℝ V' _) ∘L F₂ - tanG e 𝒜 𝒜' u' y ∘L fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y ∘L (ContinuousLinearMap.snd ℝ V _) ∘L F₁
  let v : E₀ →L[ℝ] V × V' := ((ContinuousLinearMap.fst ℝ V _) ∘L F₁).prod ((ContinuousLinearMap.fst ℝ V' _) ∘L F₂)
  have e1 : ∀ {A B' C' D' : ℝ × (ι' → ℝ)}, A - B' = C' + D' ↔ A = B' + (C' + D') := sub_eq_iff_eq_add'
  have e2 : ∀ (y : X.S) (p q r : ℝ × (ι → ℝ)), tanG e 𝒜 𝒜' u' y (p + (q + r)) = tanG e 𝒜 𝒜' u' y p + (tanG e 𝒜 𝒜' u' y q + tanG e 𝒜 𝒜' u' y r) := fun y p q r => by rw [map_add, map_add]
  obtain ⟨r, η, ⟨k1, k2, k3⟩, k4⟩ := exists_vel_of_dense (Z₀ := Z₀) hZ hol B c s d v hS (fun z hz => by
    obtain ⟨r, η, k1, k2, k3, k4⟩ := hr z hz
    refine ⟨r, η, ⟨k1, k2, k3⟩, fun y => e1.2 ((k4 y y.2).trans (e2 y _ _ _))⟩) x
  refine ⟨r, η, k1, k2, k3, fun y hy => (e1.1 (k4 ⟨y, hy⟩)).trans (e2 y _ _ _).symm⟩

end SFT
