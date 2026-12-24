import SFT.Orbit.StandardMaps
import SFT.Orbit.DiskSurface
import SFT.PeriodicOrbit

/-!
# Examples of periodic orbits and of disk pairs; the two definitions of a periodic orbit

* `circleOrbit T k`: the orbit `([γ], T, k)` in `ℝ²` with `γ(t) = (cos 2πt, sin 2πt)`, for all `T > 0`,
  `k ≥ 1`; `circleOrbitW`: with the weights `δ_m = m + 1`.
* `stdPair`: two copies of the unit disc in `ℂ`.
* **`orbitEquiv`**: for a manifold `Q` without boundary modelled on `E`, the periodic orbits of
  `SFT.Orbit.StandardMaps` (Definitions 3.2 and 3.27; `[γ]` is a set of maps) are those of
  `SFT.PeriodicOrbit` (`[γ]` is a class of embeddings).
-/

set_option autoImplicit false

open Set Function
open scoped Manifold ContDiff
open GWMemoir.Neck

noncomputable section

namespace SFT

/-! ## 1. Examples -/

/-- The unit circle in `ℝ²`. -/
def circleLoop (t : S1) : EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr (cis t)

theorem isLoopEmbedding_circleLoop :
    IsLoopEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleLoop := by
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv : ℂ →L[ℝ] _)
  have hL : Injective L := Complex.orthonormalBasisOneI.repr.injective
  have e : (fun t : ℝ => circleLoop t) =
      fun t : ℝ => L (Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I))) := by
    funext t
    change Complex.orthonormalBasisOneI.repr _ = Complex.orthonormalBasisOneI.repr _
    rw [cis_coe]; congr 2; ring
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => circleLoop t)
      (L (Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I)) * (2 * Real.pi * Complex.I))) t := by
    intro t
    rw [e]
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * (2 * Real.pi * Complex.I))
        (1 * (2 * Real.pi * Complex.I)) t := (Complex.ofRealCLM.hasDerivAt).mul_const _
    rw [one_mul] at h1
    exact L.hasFDerivAt.comp_hasDerivAt t h1.cexp
  refine ⟨?_, fun a b h => cis_injective (Complex.orthonormalBasisOneI.repr.injective h),
    fun t h => ?_⟩
  · rw [e]
    refine ContDiff.contMDiff ?_
    exact L.contDiff.comp (Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const))
  · rw [mfderiv_eq_fderiv] at h
    have h1 := (hd t).deriv
    rw [← fderiv_apply_one_eq_deriv, h] at h1
    have h2 : L 0 = L (Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I)) *
        (2 * Real.pi * Complex.I)) := by rw [map_zero]; exact h1
    exact mul_ne_zero (Complex.exp_ne_zero _) Complex.two_pi_I_ne_zero (hL h2).symm

/-- **Example**: the circle in `ℝ²` with period `T` and covering number `k`. -/
def circleOrbit {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) : OrbitRN 2 :=
  EmbeddedOrbit.mk' isLoopEmbedding_circleLoop hT hk

/-- The same with the weights `δ_m = m + 1`. -/
def circleOrbitW {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    WeightedOrbit 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toEmbeddedOrbit := circleOrbit hT hk
  δ m := m + 1
  δ_pos := by norm_num
  δ_mono := fun a b h => by
    have : (a : ℝ) < b := by exact_mod_cast h
    simpa using this

/-- **Example**: two copies of the unit disc. -/
def stdPair : DiskPair := ⟨stdDisk, stdDisk⟩

/-! ## 2. The two definitions of a periodic orbit -/

section Compare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type*} [TopologicalSpace Q]
  [ChartedSpace E Q]

lemma isLoopEmbedding_iff {γ : S1 → Q} : IsLoopEmbedding 𝓘(ℝ, E) γ ↔ IsEmbeddedLoop E γ :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

lemma loop_mk_eq_iff (γ γ' : EmbeddedLoop E Q) :
    (Quotient.mk (loopSetoid E Q) γ' = Quotient.mk _ γ) ↔ γ'.1 ∈ range (shiftLoop γ.1) := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, funext fun t => (hc t).symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun t => (congrFun hc t).symm⟩

/-- The set `[γ]` of maps of a periodic orbit in the sense of `SFT.PeriodicOrbit`. -/
def PeriodicOrbit.toEmbeddedOrbit (P : PeriodicOrbit E Q) : EmbeddedOrbit 𝓘(ℝ, E) Q where
  cls := Subtype.val '' P.reps
  T := P.T
  k := P.k
  exists_rep := by
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep P.cls
    refine ⟨γ.1, isLoopEmbedding_iff.2 γ.2, ?_⟩
    ext γ'
    constructor
    · rintro ⟨γ', h, rfl⟩
      exact (loop_mk_eq_iff γ γ').1 (Eq.trans h hγ.symm)
    · rintro ⟨c, rfl⟩
      have h : IsEmbeddedLoop E (shiftLoop γ.1 c) :=
        isLoopEmbedding_iff.1 ((isLoopEmbedding_iff.2 γ.2).shift c)
      exact ⟨⟨_, h⟩, ((loop_mk_eq_iff γ ⟨_, h⟩).2 ⟨c, rfl⟩).trans hγ, rfl⟩
  T_pos := P.T_pos
  one_le_k := P.one_le

variable (E Q) in
/-- **The two definitions of a periodic orbit agree.** -/
def orbitEquiv : PeriodicOrbit E Q ≃ EmbeddedOrbit 𝓘(ℝ, E) Q :=
  Equiv.ofBijective PeriodicOrbit.toEmbeddedOrbit ⟨by
      rintro ⟨c, T, k, hT, hk⟩ ⟨c', T', k', hT', hk'⟩ h
      have h1 : T = T' := congrArg EmbeddedOrbit.T h
      have h2 : k = k' := congrArg EmbeddedOrbit.k h
      have h3 := congrArg EmbeddedOrbit.cls h
      subst h1 h2
      obtain ⟨γ, rfl⟩ := Quotient.exists_rep c
      obtain ⟨γ', hγ', e⟩ : γ.1 ∈ Subtype.val '' (PeriodicOrbit.reps ⟨c', T, k, hT', hk'⟩) :=
        h3.subset ⟨γ, rfl, rfl⟩
      obtain rfl := Subtype.ext e
      have h4 : (⟦γ'⟧ : Quotient (loopSetoid E Q)) = c' := hγ'
      rw [← h4], by
      rintro ⟨cls, T, k, ⟨γ, hγ, rfl⟩, hT, hk⟩
      refine ⟨PeriodicOrbit.mk' ⟨γ, isLoopEmbedding_iff.1 hγ⟩ T k hT hk, ?_⟩
      have h : Subtype.val '' (PeriodicOrbit.mk' ⟨γ, isLoopEmbedding_iff.1 hγ⟩ T k hT hk).reps =
          range (shiftLoop γ) := by
        ext γ'
        constructor
        · rintro ⟨γ', h, rfl⟩
          exact (loop_mk_eq_iff ⟨γ, _⟩ γ').1 h
        · rintro ⟨c, rfl⟩
          exact ⟨⟨_, isLoopEmbedding_iff.1 (hγ.shift c)⟩,
            (loop_mk_eq_iff ⟨γ, isLoopEmbedding_iff.1 hγ⟩ _).2 ⟨c, rfl⟩, rfl⟩
      simp only [PeriodicOrbit.toEmbeddedOrbit, h]
      rfl⟩

end Compare

end SFT
