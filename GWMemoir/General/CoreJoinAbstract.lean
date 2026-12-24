import GWMemoir.General.GluedLinearFamily
import GWMemoir.General.FilledCRSectionLinearization

/-!
# Uniform parametrices: isomorphisms, finite-dimensional variables, the index along segments

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23, pp. 119–121; Hofer–Wysocki–Zehnder,
*Polyfold and Fredholm Theory*, §1.4.

* `leftParametrixAt_of_conj`, `rightParametrixAt_of_conj`: the uniform parametrices of the operators `Φ T_p Ψ`, with fixed
  sc-isomorphisms `Φ`, `Ψ`, give those of `T_p`.
* **`isScFredholm_of_part`**: an sc-operator `D(b, k) = T k + D(b, 0)` with `b` in a finite-dimensional space and `k` in a
  subspace of finite codimension is sc-Fredholm if `T` is, and its index is that of `T` up to a constant.
* `eq_of_locallyConst_segment`: a locally constant function on `[0, 1]` is constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module
open Polyfold

noncomputable section

namespace GWMemoir.General

/-! ## 1. Fixed isomorphisms -/

section Conj

variable {P : Type*} [TopologicalSpace P] {E F E' F' : ScBanach} {T : P → ScOperator E F}
  {T' : P → ScOperator E' F'} {p₀ : P} {m : ℕ} {Ψ : ScOperator E E'} {Ψ' : ScOperator E' E}
  {Φ : ScOperator F F'} {Φ' : ScOperator F' F}

/-- **The uniform left parametrix of `T_p`** from that of `T'_p`, if `T'_p Ψ = Φ T_p` near `p₀`. -/
theorem leftParametrixAt_of_conj (hΨ : ∀ n x, Ψ' n (Ψ n x) = x)
    (hT : ∀ᶠ p in 𝓝 p₀, ∀ x, T' p m (Ψ m x) = Φ m (T p m x)) (L : LeftParametrixAt T' p₀ m) :
    Nonempty (LeftParametrixAt T p₀ m) := by
  obtain ⟨C₁, h1⟩ := (BddNear.const (Ψ' m)).comp
    (BddNear.comp (A := L.G) ⟨L.C, L.bound.mono fun _ h => h.1⟩ (BddNear.const (Φ m)))
  obtain ⟨C₂, h2⟩ := (BddNear.const (Ψ' (m + 1))).comp
    (BddNear.comp (A := L.G') ⟨L.C, L.bound.mono fun _ h => h.2.1⟩ (BddNear.const (Φ (m + 1))))
  obtain ⟨C₃, h3⟩ := (BddNear.const (Ψ' (m + 1))).comp
    (BddNear.comp (A := L.K) ⟨L.C, L.bound.mono fun _ h => h.2.2⟩ (BddNear.const (Ψ m)))
  refine ⟨⟨max C₁ (max C₂ C₃), fun p => (Ψ' m).comp ((L.G p).comp (Φ m)),
    fun p => (Ψ' (m + 1)).comp ((L.G' p).comp (Φ (m + 1))), fun p => (Ψ' (m + 1)).comp ((L.K p).comp (Ψ m)),
    fun p => (Ψ' m).comp ((L.S p).comp (Ψ m)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [h1, h2, h3] with p h1 h2 h3
    exact ⟨h1.trans (le_max_left _ _), h2.trans ((le_max_left _ _).trans (le_max_right _ _)),
      h3.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · filter_upwards [L.incl_G] with p h y
    refine (Ψ'.incl_comm m _).trans ?_
    refine (congrArg (Ψ' m) (h _)).trans ?_
    exact congrArg (fun z => Ψ' m (L.G p z)) (Φ.incl_comm m y)
  · filter_upwards [L.left_inv, hT] with p h h' x
    change Ψ' m (L.G p (Φ m (T p m x))) = _
    rw [← h', h, map_add, map_add, hΨ, ← Ψ'.incl_comm]; rfl
  · exact tendsto_comp_small (BddNear.const _) (tendsto_small_comp L.small (BddNear.const _))
  · simp only [L.small_self]; simp

/-- **The uniform right parametrix of `T_p`** from that of `T'_p`, if `T'_p Ψ = Φ T_p` near `p₀`. -/
theorem rightParametrixAt_of_conj (hΨ : ∀ n x, Ψ n (Ψ' n x) = x) (hΦ : ∀ n y, Φ' n (Φ n y) = y)
    (hT : ∀ᶠ p in 𝓝 p₀, ∀ x, T' p m (Ψ m x) = Φ m (T p m x)) (R : RightParametrixAt T' p₀ m) :
    Nonempty (RightParametrixAt T p₀ m) := by
  obtain ⟨C₁, h1⟩ := (BddNear.const (Ψ' m)).comp
    (BddNear.comp (A := R.G) ⟨R.C, R.bound.mono fun _ h => h.1⟩ (BddNear.const (Φ m)))
  obtain ⟨C₂, h2⟩ := (BddNear.const (Φ' (m + 1))).comp
    (BddNear.comp (A := R.K) ⟨R.C, R.bound.mono fun _ h => h.2⟩ (BddNear.const (Φ m)))
  refine ⟨⟨max C₁ C₂, fun p => (Ψ' m).comp ((R.G p).comp (Φ m)),
    fun p => (Φ' (m + 1)).comp ((R.K p).comp (Φ m)), fun p => (Φ' m).comp ((R.S p).comp (Φ m)), ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [h1, h2] with p h1 h2 using ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  · filter_upwards [R.right_inv, hT] with p h h' y
    change T p m (Ψ' m (R.G p (Φ m y))) = _
    rw [← hΦ m (T p m _), ← h', hΨ, h, map_add, map_add, hΦ, ← Φ'.incl_comm]; rfl
  · exact tendsto_comp_small (BddNear.const _) (tendsto_small_comp R.small (BddNear.const _))
  · simp only [R.small_self]; simp

end Conj

/-! ## 2. Finite-dimensional variables -/

section Part

open scoped LinearMap.FiniteRangeSetoid

/-- The identity is a Fredholm operator. -/
lemma isFredholm_id (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    (ContinuousLinearMap.id ℝ X).IsFredholm := by
  have h : IsCompactOperator (0 : X →L[ℝ] X) := isCompactOperator_zero
  have := isFredholm_one_add h
  rwa [add_zero] at this

/-- The index of a composition. -/
lemma fredholmIndex_comp_eq {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : X →L[ℝ] Y} {T : Y →L[ℝ] Z} (hS : S.IsFredholm)
    (hT : T.IsFredholm) : fredholmIndex (T.comp S) = fredholmIndex S + fredholmIndex T :=
  linIndex_comp (IsFredholm.hasFiniteIndex hS) (IsFredholm.hasFiniteIndex hT)

variable {E F G : ScBanach} {D : ScOperator G F} {T : ScOperator E F} {i : G 0 →L[ℝ] E 0} {j : G 0 →L[ℝ] G 0}

/-- **An sc-operator with finitely many additional variables**: `D = T ∘ i + D ∘ j`, where `j` has finite-dimensional smooth
range and `i` is a Fredholm operator such that `x` is on the level `m` if `i x` is.  Then `D` is sc-Fredholm if `T`
is, and the difference of the indices is the index of `i`. -/
theorem isScFredholm_of_part (hT : IsScFredholm T) (hD : ∀ x, D 0 x = T 0 (i x) + D 0 (j x))
    (hi : (i).IsFredholm) (hj : IsCompactOperator (j)) (hjs : ∀ x, j x ∈ G.smooth)
    (hlev : ∀ m x, i x ∈ range (E.toBase m) → x ∈ range (G.toBase m)) :
    IsScFredholm D ∧ fredholmIndex (D 0) = fredholmIndex (i) + fredholmIndex (T 0) := by
  have hT0 := isScFredholm_iff.1 hT
  have e : D 0 = (T 0).comp (i) + (D 0).comp (j) := ContinuousLinearMap.ext hD
  have hc : IsCompactOperator ((D 0).comp (j)) := hj.clm_comp _
  have hF : ((T 0).comp (i)).IsFredholm := by
    obtain ⟨S, h1, h2⟩ := hT0.1.exists_isQuasiInverse
    obtain ⟨S', h3, h4⟩ := hi.exists_isQuasiInverse
    refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := S'.comp S) ⟨?_, ?_⟩
    · have k := LinearMap.FiniteRangeSetoid.equiv_comp_left (u' := (S' : E 0 →ₗ[ℝ] G 0))
        (LinearMap.FiniteRangeSetoid.equiv_comp_right (u := (i : G 0 →ₗ[ℝ] E 0)) h1)
      rw [LinearMap.id_comp] at k
      exact Setoid.trans k h3
    · have k := LinearMap.FiniteRangeSetoid.equiv_comp_left (u' := (T 0 : E 0 →ₗ[ℝ] F 0))
        (LinearMap.FiniteRangeSetoid.equiv_comp_right (u := (S : F 0 →ₗ[ℝ] E 0)) h4)
      rw [LinearMap.id_comp] at k
      exact Setoid.trans k h2
  refine ⟨isScFredholm_iff.2 ⟨by rw [e]; exact isFredholm_add_isCompactOperator hF hc, fun m x hx => ?_⟩, ?_⟩
  · refine hlev m x (hT0.2 m _ ?_)
    obtain ⟨y, hy⟩ := hx
    obtain ⟨w, hw⟩ := G.mem_smooth_iff.1 (hjs x) m
    refine ⟨y - D m w, ?_⟩
    rw [map_sub, hy, D.toBase_comm, hw, hD x, add_sub_cancel_right]
  · rw [e, fredholmIndex_add_isCompactOperator hF hc, fredholmIndex_comp_eq hi hT0.1]

end Part

/-! ## 3. Locally constant functions on a segment -/

/-- **A locally constant function on `[0, 1]`** has the same value at the end points. -/
theorem eq_of_locallyConst_segment {f : ℝ → ℤ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) 1 → f s = f t) : f 0 = f 1 := by
  refine isPreconnected_Icc.constant (s := Icc (0 : ℝ) 1) (fun t ht => ?_) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  refine (tendsto_const_nhds (x := f t)).congr' ?_
  filter_upwards [eventually_nhdsWithin_iff.2 (h t ht)] with s hs using hs.symm

end GWMemoir.General
