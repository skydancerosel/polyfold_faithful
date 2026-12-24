import SFT.Index.SymplecticGroup
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.UnitInterval

/-!
# The retraction of the symplectic group to the unitary group

Used for the Maslov index and the Conley–Zehnder index, Fish–Hofer, *Lectures on Polyfolds and Symplectic Field
Theory*, Theorems 18.22 and 18.23.

## Main results

* `posRoot M`: the non-negative symmetric square root of a non-negative symmetric map;
  `norm_posRoot_sub_sq_le`: `‖√M - √N‖² ≤ ‖M - N‖`.
* **`Sp.polarU`, `Sp.polarP`**: the polar decomposition `A = U P` of a symplectic map, `P = √(A* A)`
  symplectic and positive, `U` unitary; both depend continuously on `A`.
* **`Sp.retr`**: the strong deformation retraction `[0, 1] × Sp → Sp` to the unitary maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped RealInnerProductSpace unitInterval

noncomputable section

namespace SFT

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Square roots -/

/-- Symmetric and non-negative. -/
structure PSD (A : F →L[ℝ] F) : Prop where
  symm : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫
  nonneg : ∀ v, 0 ≤ ⟪A v, v⟫

theorem star_eq_self_iff {A : F →L[ℝ] F} : star A = A ↔ ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫ := by
  refine ⟨fun h u v => ?_, fun h => ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_⟩
  · conv_lhs => rw [← h]
    exact ContinuousLinearMap.adjoint_inner_left A v u
  · rw [h]; exact ContinuousLinearMap.adjoint_inner_left A v u

theorem PSD.star_eq {A : F →L[ℝ] F} (h : PSD A) : star A = A := star_eq_self_iff.2 h.symm

theorem psd_star_mul_self (A : F →L[ℝ] F) : PSD (star A * A) := by
  have key : ∀ u v, ⟪(star A * A) u, v⟫ = ⟪A u, A v⟫ := fun u v => ContinuousLinearMap.adjoint_inner_left A v _
  exact ⟨fun u v => by rw [key, real_inner_comm ((star A * A) v) u, key, real_inner_comm], fun v => by
    rw [key]; exact real_inner_self_nonneg⟩

/-- The norm of a symmetric map is bounded by its eigenvalues. -/
theorem norm_le_of_eigenvalues {X : F →L[ℝ] F} (hX : ∀ u v, ⟪X u, v⟫ = ⟪u, X v⟫) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (r : ℝ) (v : F), ‖v‖ = 1 → X v = r • v → |r| ≤ c) : ‖X‖ ≤ c := by
  have hs : X.toLinearMap.IsSymmetric := hX
  let b := hs.eigenvectorBasis rfl
  have hb : ∀ i, X (b i) = (hs.eigenvalues rfl i) • b i := fun i => hs.apply_eigenvectorBasis rfl i
  refine X.opNorm_le_bound hc fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, ← b.sum_sq_norm_inner_right (X v), ← b.sum_sq_norm_inner_right v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hX, hb, real_inner_smul_left, norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 := h _ (b i) (b.norm_eq_one i) (hb i)
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- `‖P - Q‖² ≤ ‖P² - Q²‖` for non-negative symmetric `P`, `Q`. -/
theorem PSD.norm_sub_sq_le {P Q : F →L[ℝ] F} (hP : PSD P) (hQ : PSD Q) :
    ‖P - Q‖ ^ 2 ≤ ‖P * P - Q * Q‖ := by
  have hc : 0 ≤ ‖P * P - Q * Q‖ := norm_nonneg _
  suffices h : ‖P - Q‖ ≤ Real.sqrt ‖P * P - Q * Q‖ from (Real.le_sqrt (norm_nonneg _) hc).1 h
  refine norm_le_of_eigenvalues (fun u v => ?_) (Real.sqrt_nonneg _) fun r v hv hr => ?_
  · change ⟪P u - Q u, v⟫ = ⟪u, P v - Q v⟫
    rw [inner_sub_left, inner_sub_right, hP.symm, hQ.symm]
  · refine Real.le_sqrt_of_sq_le ?_
    have hr' : P v - Q v = r • v := hr
    have h1 : ⟪(P * P - Q * Q) v, v⟫ = r * (⟪P v, v⟫ + ⟪Q v, v⟫) := by
      change ⟪P (P v) - Q (Q v), v⟫ = _
      rw [inner_sub_left, hP.symm, hQ.symm]
      have e1 : ⟪P v, P v⟫ - ⟪Q v, Q v⟫ = ⟪P v - Q v, P v⟫ + ⟪P v - Q v, Q v⟫ := by
        rw [inner_sub_left, inner_sub_left, real_inner_comm (P v) (Q v)]; ring
      rw [e1, hr', real_inner_smul_left, real_inner_smul_left, real_inner_comm (P v) v, real_inner_comm (Q v) v]
      ring
    have h2 : ⟪P v, v⟫ - ⟪Q v, v⟫ = r := by
      rw [← inner_sub_left, hr', real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring
    have h3 : ⟪(P * P - Q * Q) v, v⟫ ≤ ‖P * P - Q * Q‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      have := (P * P - Q * Q).le_opNorm v
      rw [hv, mul_one] at this ⊢; exact this
    have h4 : -‖P * P - Q * Q‖ ≤ ⟪(P * P - Q * Q) v, v⟫ := by
      have a1 := abs_le.1 (abs_real_inner_le_norm ((P * P - Q * Q) v) v)
      have := (P * P - Q * Q).le_opNorm v
      rw [hv, mul_one] at this a1; linarith [a1.1]
    have p := hP.nonneg v
    have q := hQ.nonneg v
    rw [h1] at h3 h4
    rw [sq_abs]
    have h5 : r ^ 2 = r * ⟪P v, v⟫ - r * ⟪Q v, v⟫ := by rw [← mul_sub, h2, sq]
    rcases le_total 0 r with h | h
    · have := mul_nonneg h q; linarith
    · have := mul_nonneg (neg_nonneg.2 h) p; linarith

theorem PSD.eq_of_sq_eq {P Q : F →L[ℝ] F} (hP : PSD P) (hQ : PSD Q) (h : P * P = Q * Q) : P = Q := by
  have h1 := hP.norm_sub_sq_le hQ
  rw [h, sub_self, norm_zero] at h1
  have h2 : ‖P - Q‖ = 0 := by nlinarith [norm_nonneg (P - Q)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h2)

/-- Existence of the square root. -/
theorem PSD.exists_root {M : F →L[ℝ] F} (hM : PSD M) : ∃ P : F →L[ℝ] F, PSD P ∧ P * P = M := by
  have hs : M.toLinearMap.IsSymmetric := hM.symm
  let b := hs.eigenvectorBasis rfl
  let r := hs.eigenvalues rfl
  have hb : ∀ i, M (b i) = r i • b i := fun i => hs.apply_eigenvectorBasis rfl i
  have hr : ∀ i, 0 ≤ r i := fun i => by
    have h1 := hM.nonneg (b i)
    rw [hb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one] at h1
    linarith
  let P : F →L[ℝ] F := ∑ i, (Real.sqrt (r i) • (innerSL ℝ (b i))).smulRight (b i)
  have hP : ∀ v, P v = ∑ i, (Real.sqrt (r i) * ⟪b i, v⟫) • b i := fun v => by
    simp [P]
  have hPi : ∀ i, P (b i) = Real.sqrt (r i) • b i := fun i => by
    rw [hP, Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, b.norm_eq_one]; simp
    · intro j _ hj
      rw [b.inner_eq_zero hj]; simp
    · simp
  have hin : ∀ u v, ⟪P u, v⟫ = ∑ i, Real.sqrt (r i) * (⟪b i, u⟫ * ⟪b i, v⟫) := fun u v => by
    rw [hP, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
  refine ⟨P, ⟨fun u v => ?_, fun v => ?_⟩, ?_⟩
  · rw [real_inner_comm (P v) u, hin, hin]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [hin]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
  · refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => ?_)
    rw [b.coe_toBasis]
    change P (P (b i)) = M (b i)
    rw [hPi, map_smul, hPi, smul_smul, Real.mul_self_sqrt (hr i), hb]

open Classical in
/-- **The non-negative square root** `√M` of a non-negative symmetric map (`0` for other maps). -/
def posRoot (M : F →L[ℝ] F) : F →L[ℝ] F := if h : PSD M then h.exists_root.choose else 0

theorem PSD.posRoot {M : F →L[ℝ] F} (hM : PSD M) : PSD (posRoot M) := by
  rw [SFT.posRoot, dif_pos hM]; exact hM.exists_root.choose_spec.1

theorem PSD.posRoot_mul_self {M : F →L[ℝ] F} (hM : PSD M) : SFT.posRoot M * SFT.posRoot M = M := by
  rw [SFT.posRoot, dif_pos hM]; exact hM.exists_root.choose_spec.2

theorem PSD.posRoot_eq {P : F →L[ℝ] F} (hP : PSD P) {M : F →L[ℝ] F} (h : P * P = M) : SFT.posRoot M = P := by
  have hM : PSD M := by
    have h1 := psd_star_mul_self P
    rwa [hP.star_eq, h] at h1
  exact hM.posRoot.eq_of_sq_eq hP (hM.posRoot_mul_self.trans h.symm)

theorem norm_posRoot_sub_sq_le {M N : F →L[ℝ] F} (hM : PSD M) (hN : PSD N) :
    ‖posRoot M - posRoot N‖ ^ 2 ≤ ‖M - N‖ := by
  have := hM.posRoot.norm_sub_sq_le hN.posRoot
  rwa [hM.posRoot_mul_self, hN.posRoot_mul_self] at this

theorem continuousOn_posRoot : ContinuousOn (posRoot : (F →L[ℝ] F) → F →L[ℝ] F) {M | PSD M} := by
  intro M hM
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Tendsto (fun N : F →L[ℝ] F => Real.sqrt ‖N - M‖) (𝓝[{M | PSD M}] M) (𝓝 0) := by
    have h2 : Continuous fun N : F →L[ℝ] F => Real.sqrt ‖N - M‖ := by fun_prop
    have h3 := (h2.tendsto M).mono_left (nhdsWithin_le_nhds (s := {M | PSD M}))
    simpa using h3
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with N hN
  exact Real.le_sqrt_of_sq_le (norm_posRoot_sub_sq_le hN hM)

/-! ### The polar decomposition -/

namespace Sp

variable {J : ComplexStr F}

theorem polar_aux (A : Sp J) : posRoot (star (A : F →L[ℝ] F) * (A : F →L[ℝ] F)) ∈ Sp J := by
  set M : F →L[ℝ] F := star (A : F →L[ℝ] F) * (A : F →L[ℝ] F) with hMdef
  have hM : PSD M := psd_star_mul_self _
  have hMs : M ∈ Sp J := mul_mem (star_mem A.2) A.2
  set P := posRoot M
  have hP : PSD P := hM.posRoot
  have hPP : P * P = M := hM.posRoot_mul_self
  let M' : F →L[ℝ] F := -(J.J * star M * J.J)
  have hM' : M' * M = 1 := left_inv_aux hMs
  have hMM' : M * M' = 1 := right_inv_aux hMs
  let P' : F →L[ℝ] F := M' * P
  have h1 : P' * P = 1 := by rw [mul_assoc, hPP, hM']
  have h2 : P * P' = 1 := clm_mul_eq_one_comm h1
  have h1v : ∀ v, P' (P v) = v := fun v => congrArg (fun L : F →L[ℝ] F => L v) h1
  have h2v : ∀ v, P (P' v) = v := fun v => congrArg (fun L : F →L[ℝ] F => L v) h2
  have hP' : PSD P' := by
    refine ⟨fun u v => ?_, fun v => ?_⟩
    · conv_lhs => rw [← h2v v]
      rw [← hP.symm, h2v]
    · conv => rhs; rw [← h2v v]
      rw [h1v, ← hP.symm]; exact hP.nonneg _
  let Q : F →L[ℝ] F := -(J.J * P' * J.J)
  have hQ : PSD Q := by
    refine ⟨fun u v => ?_, fun v => ?_⟩
    · change ⟪-(J.J (P' (J.J u))), v⟫ = ⟪u, -(J.J (P' (J.J v)))⟫
      rw [inner_neg_left, J.skew, neg_neg, hP'.symm, J.skew, inner_neg_right]
    · change 0 ≤ ⟪-(J.J (P' (J.J v))), v⟫
      rw [inner_neg_left, J.skew, neg_neg]; exact hP'.nonneg _
  have h3 : P' * P' * M = 1 := by
    calc P' * P' * M = P' * (P' * P) * P := by rw [← hPP]; noncomm_ring
      _ = 1 := by rw [h1, mul_one, h1]
  have h4 : P' * P' = M' := by
    calc P' * P' = P' * P' * (M * M') := by rw [hMM', mul_one]
      _ = (P' * P' * M) * M' := by noncomm_ring
      _ = M' := by rw [h3, one_mul]
  have hstM : star M = M := hM.star_eq
  have hQQ : Q * Q = M := by
    calc Q * Q = J.J * P' * (J.J * J.J) * P' * J.J := by simp only [Q]; noncomm_ring
      _ = -(J.J * (P' * P') * J.J) := by rw [J.J_mul_J]; noncomm_ring
      _ = (J.J * J.J) * M * (J.J * J.J) := by rw [h4]; simp only [M', hstM]; noncomm_ring
      _ = M := by rw [J.J_mul_J]; noncomm_ring
  have hQP : Q = P := hQ.eq_of_sq_eq hP (hQQ.trans hPP.symm)
  rw [mem_Sp, hP.star_eq]
  calc P * J.J * P = P * J.J * Q := by rw [hQP]
    _ = -(P * (J.J * J.J) * P' * J.J) := by simp only [Q]; noncomm_ring
    _ = (P * P') * J.J := by rw [J.J_mul_J]; noncomm_ring
    _ = J.J := by rw [h2, one_mul]

/-- **The positive factor** `P = √(A* A)`; it is symplectic. -/
def polarP (A : Sp J) : Sp J := ⟨posRoot (star (A : F →L[ℝ] F) * (A : F →L[ℝ] F)), polar_aux A⟩

theorem psd_polarP (A : Sp J) : PSD (polarP A : F →L[ℝ] F) := (psd_star_mul_self _).posRoot

theorem polarP_mul_self (A : Sp J) :
    (polarP A : F →L[ℝ] F) * (polarP A : F →L[ℝ] F) = star (A : F →L[ℝ] F) * (A : F →L[ℝ] F) :=
  (psd_star_mul_self _).posRoot_mul_self

theorem continuous_polarP : Continuous (polarP : Sp J → Sp J) := by
  refine Continuous.subtype_mk ?_ _
  exact continuousOn_posRoot.comp_continuous (continuous_subtype_val.star.mul continuous_subtype_val)
    fun A => psd_star_mul_self _

/-- **The unitary factor** `U = A P⁻¹`. -/
def polarU (A : Sp J) : Sp J := A * (polarP A)⁻¹

theorem continuous_polarU : Continuous (polarU : Sp J → Sp J) := continuous_id.mul continuous_polarP.inv

/-- **The polar decomposition** `A = U P`. -/
theorem polarU_mul_polarP (A : Sp J) : polarU A * polarP A = A := by rw [polarU, inv_mul_cancel_right]

/-- **`U` is unitary.** -/
theorem isUnitary_polarU (A : Sp J) : IsUnitary (polarU A) := by
  refine (isUnitary_iff_inner _).2 fun u v => ?_
  obtain ⟨u, rfl⟩ : ∃ u', u = (polarP A : F →L[ℝ] F) u' := ⟨_, (apply_inv_self (polarP A) u).symm⟩
  obtain ⟨v, rfl⟩ : ∃ v', v = (polarP A : F →L[ℝ] F) v' := ⟨_, (apply_inv_self (polarP A) v).symm⟩
  have h1 : ∀ w, (polarU A : F →L[ℝ] F) ((polarP A : F →L[ℝ] F) w) = (A : F →L[ℝ] F) w := fun w =>
    congrArg (fun B : Sp J => (B : F →L[ℝ] F) w) (polarU_mul_polarP A)
  rw [h1, h1, (psd_polarP A).symm]
  have h2 := congrArg (fun L : F →L[ℝ] F => L v) (polarP_mul_self A)
  change (polarP A : F →L[ℝ] F) ((polarP A : F →L[ℝ] F) v) = _ at h2
  rw [h2]
  exact (ContinuousLinearMap.adjoint_inner_right (A : F →L[ℝ] F) u _).symm

theorem polarP_of_isUnitary {A : Sp J} (h : IsUnitary A) : polarP A = 1 := Subtype.ext <| by
  change posRoot (star (A : F →L[ℝ] F) * (A : F →L[ℝ] F)) = 1
  refine PSD.posRoot_eq ⟨fun _ _ => rfl, fun v => real_inner_self_nonneg⟩ ?_
  rw [(isUnitary_iff_star A).1 h, one_mul]

theorem polarU_of_isUnitary {A : Sp J} (h : IsUnitary A) : polarU A = A := by
  rw [polarU, polarP_of_isUnitary h, inv_one, mul_one]

/-! ### The retraction -/

section Retraction

/-- `(1 - s) P + (1 + s)`. -/
def den (s : I) (P : F →L[ℝ] F) : F →L[ℝ] F := (1 - (s : ℝ)) • P + (1 + (s : ℝ)) • 1

/-- `(1 + s) P + (1 - s)`. -/
def num (s : I) (P : F →L[ℝ] F) : F →L[ℝ] F := (1 + (s : ℝ)) • P + (1 - (s : ℝ)) • 1

theorem isUnit_den (s : I) {P : F →L[ℝ] F} (hP : PSD P) : IsUnit (den s P) := by
  have hinj : Injective (den s P).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : ⟪den s P v, v⟫ = 0 := by
      change den s P v = 0 at hv
      rw [hv, inner_zero_left]
    change ⟪(1 - (s : ℝ)) • P v + (1 + (s : ℝ)) • v, v⟫ = 0 at h1
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
    have h2 := mul_nonneg (sub_nonneg.2 s.2.2) (hP.nonneg v)
    have h3 := s.2.1
    have h4 : ⟪v, v⟫ ≤ 0 := by nlinarith [real_inner_self_nonneg (x := v)]
    exact real_inner_self_nonpos.1 h4
  let e := LinearEquiv.ofInjectiveEndo (den s P).toLinearMap hinj
  let B : F →L[ℝ] F := LinearMap.toContinuousLinearMap e.symm.toLinearMap
  have h1 : B * den s P = 1 := ContinuousLinearMap.ext fun v => e.symm_apply_apply v
  exact ⟨⟨den s P, B, clm_mul_eq_one_comm h1, h1⟩, rfl⟩

/-- `P_s = ((1 + s) P + (1 - s)) ((1 - s) P + (1 + s))⁻¹`. -/
def cay (s : I) (P : F →L[ℝ] F) : F →L[ℝ] F := num s P * Ring.inverse (den s P)

theorem num_den_comm (s : I) (P : F →L[ℝ] F) : Commute (num s P) (den s P) := by
  have h1 : Commute P (den s P) :=
    ((Commute.refl P).smul_right _).add_right ((Commute.one_right P).smul_right _)
  exact (h1.smul_left _).add_left ((Commute.one_left _).smul_left _)

theorem cay_mem (s : I) (P : Sp J) (hP : PSD (P : F →L[ℝ] F)) : cay s (P : F →L[ℝ] F) ∈ Sp J := by
  set p : F →L[ℝ] F := (P : F →L[ℝ] F) with hp
  set N := num s p with hN
  set D := den s p with hD
  set E := Ring.inverse D with hE
  have hu : IsUnit D := isUnit_den s hP
  have hDE : D * E = 1 := Ring.mul_inverse_cancel _ hu
  have hED : E * D = 1 := Ring.inverse_mul_cancel _ hu
  have hcomm : N * D = D * N := num_den_comm s p
  have hNE : N * E = E * N := by
    calc N * E = E * D * N * E := by rw [hED, one_mul]
      _ = E * (N * D) * E := by rw [hcomm]; noncomm_ring
      _ = E * N * (D * E) := by noncomm_ring
      _ = E * N := by rw [hDE, mul_one]
  have hps : star p = p := hP.star_eq
  have hNs : star N = N := by
    rw [hN, num, star_add, star_smul, star_smul, star_one, hps]; simp only [star_trivial]
  have hDs : star D = D := by
    rw [hD, den, star_add, star_smul, star_smul, star_one, hps]; simp only [star_trivial]
  have hEs : star E = E := by
    have h1 : star E * D = 1 := by
      have := congrArg star hDE
      rwa [star_mul, hDs, star_one] at this
    calc star E = star E * (D * E) := by rw [hDE, mul_one]
      _ = E := by rw [← mul_assoc, h1, one_mul]
  have hPJP : p * J.J * p = J.J := by
    have := mem_Sp.1 P.2
    rwa [← hp, hps] at this
  -- `P J D = N J` and `P J N = D J`
  have e1 : p * J.J * D = N * J.J := by
    calc p * J.J * D = (1 - (s : ℝ)) • (p * J.J * p) + (1 + (s : ℝ)) • (p * J.J) := by
          rw [hD, den, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
      _ = N * J.J := by
          rw [hPJP, hN, num, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, add_comm]
  have e2 : p * J.J * N = D * J.J := by
    calc p * J.J * N = (1 + (s : ℝ)) • (p * J.J * p) + (1 - (s : ℝ)) • (p * J.J) := by
          rw [hN, num, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
      _ = D * J.J := by
          rw [hPJP, hD, den, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, add_comm]
  let p' : F →L[ℝ] F := ((P⁻¹ : Sp J) : F →L[ℝ] F)
  have hp'p : p' * p = 1 := congrArg Subtype.val (inv_mul_cancel P)
  have hpp' : p * p' = 1 := congrArg Subtype.val (mul_inv_cancel P)
  have hNp : N * p = p * N := by
    rw [hN, num, add_mul, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hNp' : N * p' = p' * N := by
    calc N * p' = p' * p * N * p' := by rw [hp'p, one_mul]
      _ = p' * (N * p) * p' := by rw [hNp]; noncomm_ring
      _ = p' * N := by rw [mul_assoc, mul_assoc, hpp', mul_one]
  have e3 : J.J * N = p' * D * J.J := by
    calc J.J * N = p' * p * J.J * N := by rw [hp'p, one_mul]
      _ = p' * (p * J.J * N) := by noncomm_ring
      _ = p' * D * J.J := by rw [e2]; noncomm_ring
  have e4 : p' * N * J.J * E = J.J := by
    calc p' * N * J.J * E = p' * (N * J.J) * E := by noncomm_ring
      _ = p' * p * J.J * (D * E) := by rw [← e1]; noncomm_ring
      _ = J.J := by rw [hp'p, hDE, one_mul, mul_one]
  change star (N * E) * J.J * (N * E) = J.J
  rw [star_mul, hEs, hNs]
  calc E * N * J.J * (N * E) = E * N * (J.J * N) * E := by noncomm_ring
    _ = E * (N * p') * D * J.J * E := by rw [e3]; noncomm_ring
    _ = E * p' * (N * D) * J.J * E := by rw [hNp']; noncomm_ring
    _ = E * (p' * D) * (N * J.J * E) := by rw [hcomm]; noncomm_ring
    _ = E * (D * p') * (N * J.J * E) := by
        have hDp : D * p' = p' * D := by
          have hDp1 : D * p = p * D := by
            rw [hD, den, add_mul, mul_add]
            simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          calc D * p' = p' * p * D * p' := by rw [hp'p, one_mul]
            _ = p' * (D * p) * p' := by rw [hDp1]; noncomm_ring
            _ = p' * D := by rw [mul_assoc, mul_assoc, hpp', mul_one]
        rw [hDp]
    _ = (E * D) * (p' * N * J.J * E) := by noncomm_ring
    _ = J.J := by rw [hED, e4, one_mul]

/-- **The retraction** `(s, A) ↦ U P_s`, `A = U P`. -/
def retr (s : I) (A : Sp J) : Sp J := polarU A * ⟨_, cay_mem s (polarP A) (psd_polarP A)⟩

theorem continuous_retr : Continuous fun x : I × Sp J => retr x.1 x.2 := by
  refine (continuous_polarU.comp continuous_snd).mul (Continuous.subtype_mk ?_ _)
  have h1 : Continuous fun x : I × Sp J => (polarP x.2 : F →L[ℝ] F) :=
    continuous_subtype_val.comp (continuous_polarP.comp continuous_snd)
  have h2 : Continuous fun x : I × Sp J => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hN : Continuous fun x : I × Sp J => num x.1 (polarP x.2 : F →L[ℝ] F) :=
    ((continuous_const.add h2).smul h1).add ((continuous_const.sub h2).smul continuous_const)
  have hD : Continuous fun x : I × Sp J => den x.1 (polarP x.2 : F →L[ℝ] F) :=
    ((continuous_const.sub h2).smul h1).add ((continuous_const.add h2).smul continuous_const)
  refine hN.mul (continuous_iff_continuousAt.2 fun x => ?_)
  obtain ⟨u, hu⟩ := isUnit_den x.1 (psd_polarP x.2)
  have h3 := NormedRing.inverse_continuousAt u
  rw [hu] at h3
  exact ContinuousAt.comp (f := fun x : I × Sp J => den x.1 (polarP x.2 : F →L[ℝ] F)) h3 hD.continuousAt

theorem cay_one (P : F →L[ℝ] F) : cay 1 P = P := by
  have h1 : den 1 P = (2 : ℝ) • 1 := by simp only [den, Icc.coe_one, sub_self, zero_smul, zero_add]; norm_num
  have h2 : num 1 P = (2 : ℝ) • P := by simp only [num, Icc.coe_one, sub_self, zero_smul, add_zero]; norm_num
  have h3 : ((2 : ℝ) • (1 : F →L[ℝ] F)) * ((1 / 2 : ℝ) • 1) = 1 := by
    rw [smul_mul_smul_comm, one_mul]; norm_num
  have h4 : Ring.inverse ((2 : ℝ) • (1 : F →L[ℝ] F)) = (1 / 2 : ℝ) • 1 :=
    Ring.inverse_unit ⟨(2 : ℝ) • 1, (1 / 2 : ℝ) • 1, h3, clm_mul_eq_one_comm h3⟩
  rw [cay, h1, h2, h4, smul_mul_smul_comm, mul_one]; norm_num

theorem cay_zero {P : F →L[ℝ] F} (hP : PSD P) : cay 0 P = 1 := by
  have h1 : num 0 P = den 0 P := by simp only [num, den, Icc.coe_zero, add_zero, sub_zero]
  rw [cay, h1, Ring.mul_inverse_cancel _ (isUnit_den 0 hP)]

theorem cay_of_one (s : I) : cay s (1 : F →L[ℝ] F) = 1 := by
  have h1 : num s (1 : F →L[ℝ] F) = den s 1 := by simp only [num, den]; module
  rw [cay, h1, Ring.mul_inverse_cancel _ (isUnit_den s ⟨fun _ _ => rfl, fun v => real_inner_self_nonneg⟩)]

@[simp] theorem retr_one (A : Sp J) : retr 1 A = A := by
  have h : (⟨_, cay_mem 1 (polarP A) (psd_polarP A)⟩ : Sp J) = polarP A := Subtype.ext (cay_one _)
  rw [retr, h, polarU_mul_polarP]

@[simp] theorem retr_zero (A : Sp J) : retr 0 A = polarU A := by
  have h : (⟨_, cay_mem 0 (polarP A) (psd_polarP A)⟩ : Sp J) = 1 := Subtype.ext (cay_zero (psd_polarP A))
  rw [retr, h, mul_one]

/-- The retraction does not move the unitary maps. -/
theorem retr_of_isUnitary (s : I) {A : Sp J} (h : IsUnitary A) : retr s A = A := by
  have h1 : (⟨_, cay_mem s (polarP A) (psd_polarP A)⟩ : Sp J) = 1 := Subtype.ext <| by
    change cay s (polarP A : F →L[ℝ] F) = 1
    rw [polarP_of_isUnitary h]; exact cay_of_one s
  rw [retr, h1, mul_one, polarU_of_isUnitary h]

/-- **`U(n)` is a strong deformation retract of `Sp(n)`.** -/
theorem exists_retraction (J : ComplexStr F) : ∃ H : I × Sp J → Sp J, Continuous H ∧ (∀ A, H (1, A) = A) ∧
    (∀ A, IsUnitary (H (0, A))) ∧ ∀ s A, IsUnitary A → H (s, A) = A :=
  ⟨fun x => retr x.1 x.2, continuous_retr, retr_one, fun A => by
    change IsUnitary (retr 0 A)
    rw [retr_zero]; exact isUnitary_polarU A, fun s _ h => retr_of_isUnitary s h⟩

end Retraction

end Sp

end SFT
