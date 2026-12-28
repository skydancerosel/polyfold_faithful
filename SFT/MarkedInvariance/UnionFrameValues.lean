import SFT.MarkedInvariance.UnionFrameSign
import SFT.Invariance.UnionNearCentre

/-!
# Frames of the kernels at a union and linear conditions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 15.2; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.4.

A building is the union of the parts `0` and `1`, and the part `2` is common to both. Linear conditions `π_2`, `π_1`, `π_0`, `π` on the tangent vectors at the part `2`, the part `1`, the part `0` and the building have values in `ℝᵐ`, `ℝᵐ × ℝ^q`, `ℝᵐ × ℝ^p` and `ℝᵐ × ℝ^q × ℝ^p`; they fit together if the first value at each part is the one of the common part (`CondsFit`).

* `exists_coords`: independent vectors are mapped to the standard basis by a continuous linear map.
* `UnionFrames.values`: the values of the frames, if they are normalized at the parts.
* **`exists_unionFrames`**: if the conditions map the four kernels isomorphically, there are frames of the kernels which are restrictions of each other and have the standard values.
* `scDeriv_of_factor`: the chain rule for a map which factors through a chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold Polyfold.MPolyfold GWMemoir GWMemoir.General

noncomputable section

universe u

namespace SFT

/-! ## 1. The standard values -/

section Std

/-- The values of the frame `(a, b)`: `(e_i, 0)` and `(0, e_j)`. -/
def stdTwo (m q : ℕ) : Fin (m + q) → (Fin m → ℝ) × (Fin q → ℝ) := Fin.append (fun i => (Pi.single i 1, 0)) fun j => (0, Pi.single j 1)

/-- The values of the frame `(a, b, c)`. -/
def stdThree (m q p : ℕ) : Fin (m + q + p) → (Fin m → ℝ) × (Fin q → ℝ) × (Fin p → ℝ) :=
  Fin.append (Fin.append (fun i => (Pi.single i 1, 0, 0)) fun j => (0, Pi.single j 1, 0)) fun j => (0, 0, Pi.single j 1)

theorem linearIndependent_single (m : ℕ) : LinearIndependent ℝ fun i : Fin m => (Pi.single i 1 : Fin m → ℝ) := by
  have h := (Pi.basisFun ℝ (Fin m)).linearIndependent
  have e : (⇑(Pi.basisFun ℝ (Fin m))) = fun i : Fin m => (Pi.single i 1 : Fin m → ℝ) := funext fun i => Pi.basisFun_apply ℝ (Fin m) i
  rwa [e] at h

/-- Vectors `(v_i, 0)` and `(0, w_j)` are independent. -/
theorem linearIndependent_append_prod {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {k l : ℕ} {v : Fin k → V} {w : Fin l → W} (hv : LinearIndependent ℝ v) (hw : LinearIndependent ℝ w) :
    LinearIndependent ℝ (Fin.append (fun i => ((v i, 0) : V × W)) fun j => ((0, w j) : V × W)) := by
  rw [Fintype.linearIndependent_iff] at hv hw ⊢
  intro g hg
  rw [Fin.sum_univ_add] at hg
  simp only [Fin.append_left, Fin.append_right] at hg
  have h1 := congrArg Prod.fst hg
  have h2 := congrArg Prod.snd hg
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
  exact fun i => Fin.addCases (hv _ h1) (hw _ h2) i

theorem linearIndependent_stdTwo (m q : ℕ) : LinearIndependent ℝ (stdTwo m q) := linearIndependent_append_prod (linearIndependent_single m) (linearIndependent_single q)

theorem linearIndependent_stdThree (m q p : ℕ) : LinearIndependent ℝ (stdThree m q p) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at hg
  simp only [stdThree, Fin.append_left, Fin.append_right] at hg
  have h1 := congrArg Prod.fst hg
  have h2 := congrArg (fun v => v.2.1) hg
  have h3 := congrArg (fun v => v.2.2) hg
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
  exact fun i => Fin.addCases (fun i => Fin.addCases (motive := fun i => g (Fin.castAdd p i) = 0) (Fintype.linearIndependent_iff.1 (linearIndependent_single m) _ h1) (Fintype.linearIndependent_iff.1 (linearIndependent_single q) _ h2) i) (Fintype.linearIndependent_iff.1 (linearIndependent_single p) _ h3) i

/-- **Independent vectors are mapped to the standard basis** by a continuous linear map. -/
theorem exists_coords {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {v : Fin k → V} (hv : LinearIndependent ℝ v) : ∃ Λ : V →L[ℝ] (Fin k → ℝ), ∀ i, Λ (v i) = Pi.single i 1 := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (range v)) := FiniteDimensional.span_of_finite ℝ (finite_range v)
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) (Submodule.span ℝ (range v))
  let b := Basis.span hv
  refine ⟨(LinearMap.toContinuousLinearMap (b.equivFun : _ →ₗ[ℝ] (Fin k → ℝ))).comp P, fun i => ?_⟩
  have h1 : P (v i) = b i := (hP ⟨v i, Submodule.subset_span (mem_range_self i)⟩).trans (Basis.span_apply hv i).symm
  change b.equivFun (P (v i)) = _
  rw [h1]
  funext j
  rw [Basis.equivFun_self, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Independent vectors `(a, b)`: a continuous linear map which is `0` on `a` and maps `b` to the standard basis. -/
theorem exists_coords_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k l : ℕ} {a : Fin k → V} {b : Fin l → V} (hv : LinearIndependent ℝ (Fin.append a b)) : ∃ Λ : V →L[ℝ] (Fin l → ℝ), (∀ i, Λ (a i) = 0) ∧ ∀ i, Λ (b i) = Pi.single i 1 := by
  obtain ⟨Λ, h⟩ := exists_coords hv
  refine ⟨(ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd k j)).comp Λ, fun i => funext fun j => ?_, fun i => funext fun j => ?_⟩
  · have h1 := h (Fin.castAdd l i)
    rw [Fin.append_left] at h1
    change Λ (a i) (Fin.natAdd k j) = 0
    rw [h1, Pi.single_apply, if_neg]
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  · have h1 := h (Fin.natAdd k i)
    rw [Fin.append_right] at h1
    change Λ (b i) (Fin.natAdd k j) = _
    rw [h1, Pi.single_apply, Pi.single_apply]
    exact if_congr (Fin.natAdd_inj k) rfl rfl

/-- **A linear map is injective on a space with a basis which it maps to independent vectors.** -/
theorem eq_zero_of_basis {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (N : Submodule ℝ V) [FiniteDimensional ℝ N] (f : V →ₗ[ℝ] W) {k : ℕ} {v : Fin k → V} (hv : ∀ i, v i ∈ N) (hk : k = finrank ℝ N) (hf : LinearIndependent ℝ fun i => f (v i)) {x : V} (hx : x ∈ N) (h0 : f x = 0) : x = 0 := by
  let v' : Fin k → N := fun i => ⟨v i, hv i⟩
  have h1 : LinearIndependent ℝ v' := LinearIndependent.of_comp (f ∘ₗ N.subtype) hf
  let b := basisOfLinearIndependentOfCardEqFinrank' v' h1 (by rw [Fintype.card_fin, hk])
  have h2 : (⟨x, hx⟩ : N) = ∑ i, b.repr ⟨x, hx⟩ i • v' i := by
    conv_lhs => rw [← b.sum_repr ⟨x, hx⟩]
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank']
  have h3 : ∑ i, b.repr ⟨x, hx⟩ i • f (v i) = 0 := by
    have h4 := congrArg (f ∘ₗ N.subtype) h2
    rw [map_sum] at h4
    simp only [map_smul] at h4
    exact h4.symm.trans h0
  have h5 := Fintype.linearIndependent_iff.1 hf _ h3
  have h6 : (⟨x, hx⟩ : N) = 0 := h2.trans (Finset.sum_eq_zero fun i _ => by rw [h5 i, zero_smul])
  exact congrArg Subtype.val h6

/-- If a linear map is injective on a space of the dimension of the target, it takes every value there. -/
theorem exists_of_value {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (N : Submodule ℝ V) [FiniteDimensional ℝ N] (f : V →ₗ[ℝ] W) (hd : finrank ℝ N = finrank ℝ W) (hf : ∀ x ∈ N, f x = 0 → x = 0) (w : W) : ∃ x ∈ N, f x = w := by
  have i : Injective (f ∘ₗ N.subtype) := (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (hf x.1 x.2 hx)
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 i w
  exact ⟨x.1, x.2, hx⟩

end Std

/-! ## 2. Conditions which fit together -/

section Conds

open Polyfold.SBLocalization

variable {A : SEP.{u}} {x : A.X.PObj.Level 1} {xb : Fin 3 → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm A x xb G} {m q p : ℕ}

/-- **Linear conditions which fit together**: for a tangent vector at the building and its restrictions `β_k` to the parts, the first value at the parts `0` and `1` is the value at the common part `2`, and the value at the building consists of the values at the parts. -/
def CondsFit (𝔤 : VarGerm A x xb G) (π : A.X.PObj.tangentFiber x →ₗ[ℝ] (Fin m → ℝ) × (Fin q → ℝ) × (Fin p → ℝ)) (π₀ : A.X.PObj.tangentFiber (xb 0) →ₗ[ℝ] (Fin m → ℝ) × (Fin p → ℝ)) (π₁ : A.X.PObj.tangentFiber (xb 1) →ₗ[ℝ] (Fin m → ℝ) × (Fin q → ℝ)) (π₂ : A.X.PObj.tangentFiber (xb 2) →ₗ[ℝ] (Fin m → ℝ)) : Prop :=
  ∀ α β, 𝔤.IsRestr α β → (π₀ (β 0)).1 = π₂ (β 2) ∧ (π₁ (β 1)).1 = π₂ (β 2) ∧ π α = (π₂ (β 2), (π₁ (β 1)).2, (π₀ (β 0)).2)

variable {π : A.X.PObj.tangentFiber x →ₗ[ℝ] (Fin m → ℝ) × (Fin q → ℝ) × (Fin p → ℝ)} {π₀ : A.X.PObj.tangentFiber (xb 0) →ₗ[ℝ] (Fin m → ℝ) × (Fin p → ℝ)} {π₁ : A.X.PObj.tangentFiber (xb 1) →ₗ[ℝ] (Fin m → ℝ) × (Fin q → ℝ)} {π₂ : A.X.PObj.tangentFiber (xb 2) →ₗ[ℝ] (Fin m → ℝ)}
  {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}}
  {a : Fin m → A.X.PObj.tangentFiber x} {b : Fin q → A.X.PObj.tangentFiber x} {c : Fin p → A.X.PObj.tangentFiber x} {a' : ∀ k, Fin m → A.X.PObj.tangentFiber (xb k)} {b₁ : Fin q → A.X.PObj.tangentFiber (xb 1)} {c₀ : Fin p → A.X.PObj.tangentFiber (xb 0)}

/-- **The values of the frames**, if they are normalized at the parts. -/
theorem UnionFrames.values (h : UnionFrames 𝔤 L Lb a b c a' b₁ c₀) (hπ : CondsFit 𝔤 π π₀ π₁ π₂) (h2 : ∀ i, π₂ (a' 2 i) = Pi.single i 1) (h1a : ∀ i, (π₁ (a' 1 i)).2 = 0) (h1b : ∀ i, (π₁ (b₁ i)).2 = Pi.single i 1) (h0a : ∀ i, (π₀ (a' 0 i)).2 = 0) (h0c : ∀ i, (π₀ (c₀ i)).2 = Pi.single i 1) :
    (∀ i, π (Fin.append (Fin.append a b) c i) = stdThree m q p i) ∧ (∀ i, π₀ (Fin.append (a' 0) c₀ i) = stdTwo m p i) ∧ ∀ i, π₁ (Fin.append (a' 1) b₁ i) = stdTwo m q i := by
  have ka := fun i => hπ _ _ (h.restr_a i)
  refine ⟨forall_triple (fun i => ?_) (fun i => ?_) fun i => ?_, fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i, fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i⟩
  · rw [stdThree, Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left, (ka i).2.2, h2, h1a, h0a]
  · obtain ⟨β, r, r0, r1, r2⟩ := h.restr_b i
    rw [stdThree, Fin.append_left, Fin.append_right, Fin.append_left, Fin.append_right, (hπ _ _ r).2.2, r0, r1, r2, h1b, map_zero, map_zero]; rfl
  · obtain ⟨β, r, r0, r1, r2⟩ := h.restr_c i
    rw [stdThree, Fin.append_right, Fin.append_right, (hπ _ _ r).2.2, r0, r1, r2, h0c, map_zero, map_zero]; rfl
  · rw [stdTwo, Fin.append_left, Fin.append_left]
    exact Prod.ext ((ka i).1.trans (h2 i)) (h0a i)
  · obtain ⟨β, r, r0, r1, r2⟩ := h.restr_c i
    have k := (hπ _ _ r).1
    rw [r0, r2, map_zero] at k
    rw [stdTwo, Fin.append_right, Fin.append_right]
    exact Prod.ext k (h0c i)
  · rw [stdTwo, Fin.append_left, Fin.append_left]
    exact Prod.ext ((ka i).2.1.trans (h2 i)) (h1a i)
  · obtain ⟨β, r, r0, r1, r2⟩ := h.restr_b i
    have k := (hπ _ _ r).2.1
    rw [r1, r2, map_zero] at k
    rw [stdTwo, Fin.append_right, Fin.append_right]
    exact Prod.ext k (h1b i)

/-- The conditions `f` map the kernel of `T` isomorphically onto the space of the values. -/
def IsoOnKer {V W K : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [AddCommGroup K] [Module ℝ K] (T : V →ₗ[ℝ] W) (f : V →ₗ[ℝ] K) : Prop :=
  finrank ℝ (LinearMap.ker T) = finrank ℝ K ∧ ∀ v, T v = 0 → f v = 0 → v = 0

/-- A frame of the kernel with independent values. -/
theorem isoOnKer_of_frame {V W K : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [AddCommGroup K] [Module ℝ K] {T : V →ₗ[ℝ] W} [FiniteDimensional ℝ (LinearMap.ker T)] {f : V →ₗ[ℝ] K} {k : ℕ} {v : Fin k → V} (hv : ∀ i, T (v i) = 0) (hk : k = finrank ℝ (LinearMap.ker T)) (hK : k = finrank ℝ K) {w : Fin k → K} (hf : ∀ i, f (v i) = w i) (hw : LinearIndependent ℝ w) : IsoOnKer T f :=
  ⟨hk.symm.trans hK, fun _ hx h0 => eq_zero_of_basis (LinearMap.ker T) f hv hk (by rw [show (fun i => f (v i)) = w from funext hf]; exact hw) hx h0⟩

theorem finrank_two (m q : ℕ) : finrank ℝ ((Fin m → ℝ) × (Fin q → ℝ)) = m + q := by rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]

theorem finrank_three (m q p : ℕ) : finrank ℝ ((Fin m → ℝ) × (Fin q → ℝ) × (Fin p → ℝ)) = m + q + p := by rw [finrank_prod, finrank_two, finrank_fin_fun, add_assoc]

/-- **Frames of the four kernels with the standard values.** The conditions fit together and map the kernels isomorphically. -/
theorem exists_unionFrames (hπ : CondsFit 𝔤 π π₀ π₁ π₂) (hr : ∀ α, L α = 0 → ∃ β, 𝔤.IsRestr α β ∧ ∀ k, Lb k (β k) = 0) [FiniteDimensional ℝ (LinearMap.ker L)] (h : IsoOnKer L π) (h₀ : IsoOnKer (Lb 0) π₀) (h₁ : IsoOnKer (Lb 1) π₁) (h₂ : IsoOnKer (Lb 2) π₂) :
    ∃ (a : Fin m → A.X.PObj.tangentFiber x) (b : Fin q → A.X.PObj.tangentFiber x) (c : Fin p → A.X.PObj.tangentFiber x) (a' : ∀ k, Fin m → A.X.PObj.tangentFiber (xb k)) (b₁ : Fin q → A.X.PObj.tangentFiber (xb 1)) (c₀ : Fin p → A.X.PObj.tangentFiber (xb 0)),
      UnionFrames 𝔤 L Lb a b c a' b₁ c₀ ∧ (∀ i, π (Fin.append (Fin.append a b) c i) = stdThree m q p i) ∧ (∀ i, π₀ (Fin.append (a' 0) c₀ i) = stdTwo m p i) ∧ (∀ i, π₁ (Fin.append (a' 1) b₁ i) = stdTwo m q i) ∧ (∀ i, π₂ (a' 2 i) = Pi.single i 1) ∧
        (∀ i, Lb 0 (Fin.append (a' 0) c₀ i) = 0) ∧ (∀ i, Lb 1 (Fin.append (a' 1) b₁ i) = 0) ∧ ∀ i, Lb 2 (a' 2 i) = 0 := by
  have key : ∀ s t r, ∃ (α : A.X.PObj.tangentFiber x) (β : ∀ k, A.X.PObj.tangentFiber (xb k)), 𝔤.IsRestr α β ∧ L α = 0 ∧ (∀ k, Lb k (β k) = 0) ∧ π₂ (β 2) = s ∧ π₁ (β 1) = (s, t) ∧ π₀ (β 0) = (s, r) := fun s t r => by
    obtain ⟨α, hα, e⟩ := exists_of_value (LinearMap.ker L) π h.1 h.2 (s, t, r)
    obtain ⟨β, hβ, k⟩ := hr α hα
    obtain ⟨k0, k1, k2⟩ := hπ α β hβ
    rw [e] at k2
    have e2 : s = π₂ (β 2) := congrArg Prod.fst k2
    have e1 : t = (π₁ (β 1)).2 := congrArg (fun v => v.2.1) k2
    have e0 : r = (π₀ (β 0)).2 := congrArg (fun v => v.2.2) k2
    exact ⟨α, β, hβ, hα, k, e2.symm, Prod.ext (k1.trans e2.symm) e1.symm, Prod.ext (k0.trans e2.symm) e0.symm⟩
  choose a a' ra la lb va2 va1 va0 using fun i : Fin m => key (Pi.single i 1) 0 0
  choose b b' rb ma mb vb2 vb1 vb0 using fun i : Fin q => key 0 (Pi.single i 1) 0
  choose c c' rc na nb vc2 vc1 vc0 using fun i : Fin p => key 0 0 (Pi.single i 1)
  have w0 : ∀ i, π₀ (Fin.append (fun i => a' i 0) (fun i => c' i 0) i) = stdTwo m p i := fun i => Fin.addCases (fun i => by rw [stdTwo, Fin.append_left, Fin.append_left, va0]) (fun i => by rw [stdTwo, Fin.append_right, Fin.append_right, vc0]) i
  have w1 : ∀ i, π₁ (Fin.append (fun i => a' i 1) (fun i => b' i 1) i) = stdTwo m q i := fun i => Fin.addCases (fun i => by rw [stdTwo, Fin.append_left, Fin.append_left, va1]) (fun i => by rw [stdTwo, Fin.append_right, Fin.append_right, vb1]) i
  have rb' : ∀ i, 𝔤.IsRestr (b i) (b' i) ∧ b' i 0 = 0 ∧ b' i 1 = b' i 1 ∧ b' i 2 = 0 := fun i => ⟨rb i, h₀.2 _ (mb i 0) (vb0 i), rfl, h₂.2 _ (mb i 2) (vb2 i)⟩
  have rc' : ∀ i, 𝔤.IsRestr (c i) (c' i) ∧ c' i 0 = c' i 0 ∧ c' i 1 = 0 ∧ c' i 2 = 0 := fun i => ⟨rc i, rfl, h₁.2 _ (nb i 1) (vc1 i), h₂.2 _ (nb i 2) (vc2 i)⟩
  refine ⟨a, b, c, fun k i => a' i k, fun i => b' i 1, fun i => c' i 0, ⟨ra, fun i => ⟨b' i, rb' i⟩, fun i => ⟨c' i, rc' i⟩, la, ma, na, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, w0, w1, va2, ?_, ?_, fun i => lb i 2⟩
  · exact LinearIndependent.of_comp π₀ (by rw [show (π₀ ∘ _) = stdTwo m p from funext w0]; exact linearIndependent_stdTwo m p)
  · exact LinearIndependent.of_comp π₁ (by rw [show (π₁ ∘ _) = stdTwo m q from funext w1]; exact linearIndependent_stdTwo m q)
  · exact LinearIndependent.of_comp π₂ (by rw [show (π₂ ∘ _) = _ from funext va2]; exact linearIndependent_single m)
  · exact ((h.1.trans (finrank_three m q p))).symm
  · exact ((h₀.1.trans (finrank_two m p))).symm
  · exact ((h₁.1.trans (finrank_two m q))).symm
  · exact ((h₂.1.trans (finrank_fin_fun ℝ))).symm
  · refine forall_triple (fun i => ?_) (fun i => ?_) fun i => ?_
    · rw [stdThree, Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left, (hπ _ _ (ra i)).2.2, va2, va1, va0]
    · rw [stdThree, Fin.append_left, Fin.append_right, Fin.append_left, Fin.append_right, (hπ _ _ (rb i)).2.2, vb2, vb1, vb0]
    · rw [stdThree, Fin.append_right, Fin.append_right, (hπ _ _ (rc i)).2.2, vc2, vc1, vc0]
  · exact fun i => Fin.addCases (fun i => by rw [Fin.append_left]; exact lb i 0) (fun i => by rw [Fin.append_right]; exact nb i 0) i
  · exact fun i => Fin.addCases (fun i => by rw [Fin.append_left]; exact lb i 1) (fun i => by rw [Fin.append_right]; exact mb i 1) i

/-- The restrictions of a vector of the kernel, for a germ all of whose vectors are derivatives of variations. -/
theorem exists_restr_ker {f : A.Obj → A.W} (𝔤 : PartGerm A f x xb G) (hon : ∀ α : A.X.PObj.tangentFiber x, ∃ w, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 w) (hrel : 𝔤.toVarGerm.Related L Lb) (α : A.X.PObj.tangentFiber x) (hα : L α = 0) :
    ∃ β, 𝔤.toVarGerm.IsRestr α β ∧ ∀ k, Lb k (β k) = 0 := by
  obtain ⟨w, hw⟩ := hon α
  choose β hβ using fun k => exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem (𝔤.memb k) (𝔤.smooth_gb k) (𝔤.maps_gb k) (𝔤.gb_zero k) w
  refine ⟨β, ⟨w, hw, hβ⟩, fun k => ?_⟩
  have h1 := hrel w α hw k (β k) (hβ k)
  rw [hα, map_zero, map_zero] at h1
  exact (𝔤.cb k).fiberLin_injective (𝔤.memb k) (h1.symm.trans (map_zero _).symm)

end Conds

/-! ## 3. The chain rule -/

/-- **The derivative of a map `h = Ψ ∘ g`**, which factors through `g` near `0`. -/
theorem scDeriv_of_factor {V E F : ScBanach} {Ω Ω' : Set (V 0)} {C D : Set (E 0)} (hΩ' : IsOpen Ω') (hs : Ω' ⊆ Ω) (h0 : (0 : V 0) ∈ Ω') (hD : IsRelOpenInQuadrant E C D) {Ψ : E 0 → F 0} (hΨ : IsScSmooth D Ψ) {g : V 0 → E 0} (hg : IsScSmooth Ω g) {h : V 0 → F 0} (hh : IsScSmooth Ω h) (maps : MapsTo g Ω' D)
    (e : ∀ u ∈ Ω', Ψ (g u) = h u) {z : E 1} (hz : E.toBase 1 z = g 0) (w : V 0) : scDeriv D Ψ z (scDeriv Ω g 0 w) = scDeriv Ω h 0 w := by
  have hD' := (relOpen_univ' hΩ').isScDomain
  have g' := hg.of_subset hD' hs
  have h1 : (0 : V 1) ∈ V.lvlSet Ω' 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have k := scDeriv_comp_apply' (relOpen_univ' hΩ') hD g'.isSc1 hΨ.isSc1 maps h1 w
  have hz' : levelMap g 1 (0 : V 1) = z := E.toBase_injective 1 ((g'.isSc1.isSc0.toBase_levelMap (m := 1) h1).trans ((congrArg g (map_zero _)).trans hz.symm))
  rw [hz', scDeriv_of_subset hΩ' hs h0 hg] at k
  refine k.trans ?_
  have k2 : scDeriv Ω' (Ψ ∘ g) 0 = scDeriv Ω' h 0 := scDeriv_eq_of_eqOn_relOpen (relOpen_univ' hΩ') (IsScSmooth.comp hD' hD.isScDomain hΨ g' maps).isSc1 (hh.of_subset hD' hs).isSc1 Subset.rfl Subset.rfl e h1
  rw [k2, scDeriv_of_subset hΩ' hs h0 hh]

end SFT
