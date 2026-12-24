import Polyfold.Chapter1.FredholmIndex

/-!
# The index of a linear map and of its restriction to subspaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11):
the linear algebra behind the index formula.  For `D : A → B` and `D' : A' → B'` with inclusions
`i : A' → A`, `j : B' → B`, `D i = j D'`, suppose that `B = D(A) + j(B')` and that
`{a | D a ∈ j(B')}` modulo `i(A')` is identified with a space `R` of finite dimension.  Then `D` has a
finite index exactly if `D'` has, and `ind D = ind D' + dim R`.

* **`hasFiniteIndex_extend_iff`**, **`linIndex_extend`**: this statement.
* `hasFiniteIndex_conj`: the case of isomorphisms `i`, `j`.
* `linIndex_restrictScalars`: the real index of a complex linear map is twice the complex index.
-/

set_option autoImplicit false

open Module Function Polyfold

noncomputable section

namespace GWMemoir.General

variable {K : Type*} [Field K] {A B A' B' R : Type*} [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
  [AddCommGroup R] [Module K R]

/-- **Isomorphisms on both sides.** -/
theorem hasFiniteIndex_conj {D : A →ₗ[K] B} {D' : A' →ₗ[K] B'} (i : A' ≃ₗ[K] A) (j : B' ≃ₗ[K] B)
    (h : ∀ a, D (i a) = j (D' a)) (hD : HasFiniteIndex D') :
    HasFiniteIndex D ∧ linIndex D = linIndex D' := by
  have e : D = (j : B' →ₗ[K] B) ∘ₗ (D' ∘ₗ (i.symm : A →ₗ[K] A')) := by
    ext a
    change D a = j (D' (i.symm a))
    rw [← h, i.apply_symm_apply]
  have h1 := (HasFiniteIndex.equiv i.symm).comp hD
  rw [e]
  refine ⟨h1.comp (HasFiniteIndex.equiv j), ?_⟩
  rw [linIndex_comp h1 (HasFiniteIndex.equiv j), linIndex_comp (HasFiniteIndex.equiv i.symm) hD,
    linIndex_equiv, linIndex_equiv, zero_add, add_zero]

section Extend

variable {D : A →ₗ[K] B} {D' : A' →ₗ[K] B'} {i : A' →ₗ[K] A} {j : B' →ₗ[K] B}

/-- The restriction of `D` to `{a | D a ∈ j(B')}`, with values in `B'`. -/
def restrictTo (D : A →ₗ[K] B) (j : B' →ₗ[K] B) (hj : Injective j) :
    (LinearMap.range j).comap D →ₗ[K] B' :=
  (LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ
    (D ∘ₗ Submodule.subtype _).codRestrict (LinearMap.range j) fun a => a.2

lemma j_restrictTo (hj : Injective j) (a : (LinearMap.range j).comap D) :
    j (restrictTo D j hj a) = D a := by
  have := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective j hj)
    (((D ∘ₗ Submodule.subtype _).codRestrict (LinearMap.range j) fun a => a.2) a)
  exact congrArg Subtype.val this

variable (hj : Injective j) (hsurj : ∀ b, ∃ a b', b = D a + j b')

include hj hsurj

/-- The restriction has the same index. -/
theorem hasFiniteIndex_restrictTo :
    (HasFiniteIndex D ↔ HasFiniteIndex (restrictTo D j hj)) ∧
      linIndex D = linIndex (restrictTo D j hj) := by
  set D₁ := restrictTo D j hj
  have hD₁ := j_restrictTo (D := D) hj
  -- the kernels
  have hk : ∀ a, D a = 0 → a ∈ (LinearMap.range j).comap D := fun a ha => by
    rw [Submodule.mem_comap, ha]; exact zero_mem _
  let eK : LinearMap.ker D₁ ≃ₗ[K] LinearMap.ker D :=
    { toFun := fun a => ⟨a.1.1, by
        rw [LinearMap.mem_ker, ← hD₁, LinearMap.mem_ker.1 a.2, map_zero]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a => ⟨⟨a.1, hk _ a.2⟩, LinearMap.mem_ker.2 (hj (by
        rw [hD₁, map_zero]; exact a.2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- the cokernels
  let q : B' →ₗ[K] B ⧸ LinearMap.range D := (LinearMap.range D).mkQ ∘ₗ j
  have hq : Surjective q := fun b => by
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
    obtain ⟨a, b', rfl⟩ := hsurj b
    refine ⟨b', ?_⟩
    rw [map_add]
    have : (LinearMap.range D).mkQ (D a) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩
    rw [this, zero_add]; rfl
  have hker : LinearMap.ker q = LinearMap.range D₁ := by
    ext b
    rw [LinearMap.mem_ker]
    change (LinearMap.range D).mkQ (j b) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨⟨a, b, ha.symm⟩, hj (by rw [hD₁]; exact ha)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, (hD₁ a).symm⟩
  let eC : (B' ⧸ LinearMap.range D₁) ≃ₗ[K] B ⧸ LinearMap.range D :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (q.quotKerEquivOfSurjective hq)
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, ?_⟩
  · have := h.finite_ker; exact eK.symm.finiteDimensional
  · have := h.finite_coker; exact eC.symm.finiteDimensional
  · have := h.finite_ker; exact eK.finiteDimensional
  · have := h.finite_coker; exact eC.finiteDimensional
  · rw [linIndex, linIndex, eK.finrank_eq, eC.finrank_eq]

variable [FiniteDimensional K R] (hi : Injective i) (hcomm : ∀ a, D (i a) = j (D' a))
  (φ : (LinearMap.range j).comap D →ₗ[K] R) (hφ : Surjective φ)
  (hker : ∀ a, φ a = 0 ↔ ∃ a', i a' = a)

include hi hcomm hφ hker

theorem index_extend_aux : (HasFiniteIndex D ↔ HasFiniteIndex D') ∧
    (HasFiniteIndex D' → linIndex D = linIndex D' + finrank K R) := by
  obtain ⟨h1, h2⟩ := hasFiniteIndex_restrictTo (D := D) hj hsurj
  set D₁ := restrictTo D j hj
  have hD₁ := j_restrictTo (D := D) hj
  let i' : A' →ₗ[K] (LinearMap.range j).comap D := i.codRestrict _ fun a => ⟨D' a, (hcomm a).symm⟩
  have hi' : Injective i' := fun a b hab => hi (congrArg Subtype.val hab)
  have hD' : D' = D₁ ∘ₗ i' := by
    ext a
    refine hj ?_
    change _ = j (D₁ (i' a))
    rw [hD₁, ← hcomm]; rfl
  have hr : LinearMap.range i' = LinearMap.ker φ := by
    ext a
    rw [LinearMap.mem_ker, hker]
    exact ⟨fun ⟨a', h⟩ => ⟨a', congrArg Subtype.val h⟩, fun ⟨a', h⟩ => ⟨a', Subtype.ext h⟩⟩
  let eR : ((LinearMap.range j).comap D ⧸ LinearMap.range i') ≃ₗ[K] R :=
    (Submodule.quotEquivOfEq _ _ hr).trans (φ.quotKerEquivOfSurjective hφ)
  have hk0 : LinearMap.ker i' = ⊥ := LinearMap.ker_eq_bot.2 hi'
  have hI : HasFiniteIndex i' := ⟨by rw [hk0]; infer_instance, eR.symm.finiteDimensional⟩
  have hIi : linIndex i' = -(finrank K R : ℤ) := by
    rw [linIndex, hk0, finrank_bot, eR.finrank_eq]; simp
  have h3 : HasFiniteIndex D₁ → HasFiniteIndex D' := fun h => hD' ▸ hI.comp h
  have h4 : HasFiniteIndex D' → HasFiniteIndex D₁ := fun h => by
    refine ⟨?_, ?_⟩
    · -- the kernel of `D₁` modulo the kernel of `D'` embeds into `R`
      let ψ : LinearMap.ker D₁ →ₗ[K] R := φ ∘ₗ Submodule.subtype _
      have := h.finite_ker
      let t : LinearMap.ker D' →ₗ[K] LinearMap.ker D₁ := (i' ∘ₗ Submodule.subtype _).codRestrict _
        fun a => LinearMap.mem_ker.2 (by
          rw [← LinearMap.mem_ker.1 a.2]; exact (LinearMap.congr_fun hD' a.1).symm)
      have ht : LinearMap.ker ψ ≤ LinearMap.range t := fun a ha => by
        obtain ⟨a', ha'⟩ := (hker a.1).1 (LinearMap.mem_ker.1 ha)
        have e : i' a' = a.1 := Subtype.ext ha'
        refine ⟨⟨a', LinearMap.mem_ker.2 ?_⟩, Subtype.ext e⟩
        have h7 : D' a' = D₁ (i' a') := LinearMap.congr_fun hD' a'
        rw [h7, e]; exact LinearMap.mem_ker.1 a.2
      have : FiniteDimensional K (LinearMap.ker ψ) := Submodule.finiteDimensional_of_le ht
      exact finite_of_finite_ker_range ψ
    · have := h.finite_coker
      have hle : LinearMap.range D' ≤ LinearMap.range D₁ := by
        rw [hD']; exact LinearMap.range_comp_le_range _ _
      exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
  refine ⟨h1.trans ⟨h3, h4⟩, fun h => ?_⟩
  have h5 := linIndex_comp hI (h4 h)
  rw [← hD', hIi] at h5
  rw [h2]; linarith

/-- **`D` has a finite index exactly if its restriction `D'` has.** -/
theorem hasFiniteIndex_extend_iff : HasFiniteIndex D ↔ HasFiniteIndex D' :=
  (index_extend_aux hj hsurj hi hcomm φ hφ hker).1

/-- **`ind D = ind D' + dim R`.** -/
theorem linIndex_extend (h : HasFiniteIndex D') : linIndex D = linIndex D' + finrank K R :=
  (index_extend_aux hj hsurj hi hcomm φ hφ hker).2 h

end Extend

lemma nonempty_quot_real {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup C] [Module ℂ C] (D : A →ₗ[ℂ] B) (q : B →ₗ[ℂ] C) (hq : Surjective q)
    (hk : LinearMap.ker q = LinearMap.range D) :
    Nonempty ((B ⧸ LinearMap.range (D.restrictScalars ℝ)) ≃ₗ[ℝ] C) := by
  have hk' : LinearMap.ker (q.restrictScalars ℝ) = LinearMap.range (D.restrictScalars ℝ) := by
    ext b
    exact SetLike.ext_iff.1 hk b
  exact ⟨(Submodule.quotEquivOfEq _ _ hk'.symm).trans
    ((q.restrictScalars ℝ).quotKerEquivOfSurjective hq)⟩

/-- **The real index of a complex linear map** is twice its complex index. -/
theorem linIndex_restrictScalars {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (D : A →ₗ[ℂ] B) :
    (HasFiniteIndex (D.restrictScalars ℝ) ↔ HasFiniteIndex D) ∧
      linIndex (D.restrictScalars ℝ) = 2 * linIndex D := by
  let eK : LinearMap.ker (D.restrictScalars ℝ) ≃ₗ[ℝ] LinearMap.ker D :=
    (LinearEquiv.ofEq _ _ (LinearMap.ker_restrictScalars ℝ D)).trans
      ((Submodule.restrictScalarsEquiv ℝ ℂ A (LinearMap.ker D)).restrictScalars ℝ)
  obtain ⟨eC⟩ := nonempty_quot_real D (LinearMap.range D).mkQ (Submodule.mkQ_surjective _)
    (Submodule.ker_mkQ _)
  have f1 : FiniteDimensional ℝ (LinearMap.ker D) ↔ FiniteDimensional ℂ (LinearMap.ker D) :=
    ⟨fun _ => FiniteDimensional.right ℝ ℂ _, fun _ => FiniteDimensional.complexToReal _⟩
  have f2 : FiniteDimensional ℝ (B ⧸ LinearMap.range D) ↔
      FiniteDimensional ℂ (B ⧸ LinearMap.range D) :=
    ⟨fun _ => FiniteDimensional.right ℝ ℂ _, fun _ => FiniteDimensional.complexToReal _⟩
  refine ⟨⟨fun h => ⟨f1.1 ?_, f2.1 ?_⟩, fun h => ⟨?_, ?_⟩⟩, ?_⟩
  · have := h.finite_ker; exact eK.finiteDimensional
  · have := h.finite_coker; exact eC.finiteDimensional
  · have := f1.2 h.finite_ker; exact eK.symm.finiteDimensional
  · have := f2.2 h.finite_coker; exact eC.symm.finiteDimensional
  · rw [linIndex, linIndex, eK.finrank_eq, eC.finrank_eq, finrank_real_of_complex,
      finrank_real_of_complex]
    push_cast; ring

end GWMemoir.General
