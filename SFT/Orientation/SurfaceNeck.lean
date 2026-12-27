import SFT.Orientation.SignExamples
import SFT.Orientation.NeckTransport

/-!
# Orientations on a surface with finitely many long necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11, §15; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

`T : E → F` is the operator of a surface with cylindrical ends, `𝒩` a finite set of necks, each with a pair of ends. `E` contains the sections and, as further summands, all asymptotic constants and parameters. On the neck `n` the operator with a neck of half length `R` is `T + e'_n N_n(R) r_n`,
`r_n : E → X_n` the restriction to the ends and `e'_n : Y_n → F` the extension by a cut-off function.

* `IsNeckModel`: what is used of the model of one neck: an isomorphism `D : X × W → Y`, `W` the constants, and the compact operators `N(R)`, with `D + τ N(R)` an isomorphism for `0 ≤ τ ≤ 1`, bounds in the neck, and the decay of `D⁻¹` from the neck to the ends.
* `NeckEnds`: how the ends lie on the surface: `T (e_n x) = e'_n (D (x, 0)) + M (η x)`, where `η x` sees only the part of the ends before the neck.
* `surfOp`: the operator with all necks.
* **`surf_transport`**: let all lengths tend to infinity, independently of each other. For every stabilization of `T` the operators with the necks are finally stabilized by the same data, and the transport of orientations through the stabilized operators is the one along the segment of compact perturbations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

/-! ## 1. The model of one neck -/

/-- **The model of a neck.** `X` are the pairs of maps on the two ends, `W` the asymptotic constants, `N R` the change of the operator in the neck of half length `R`, `ψ R`, `ψ' R` cut-off operators for the neck, `η` a cut-off operator for the part of the ends before the neck. -/
structure IsNeckModel {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : (X × W) →L[ℝ] Y) (N : ℝ → X →L[ℝ] Y) (ψ : ℝ → X →L[ℝ] X) (ψ' : ℝ → Y →L[ℝ] Y) (η : X →L[ℝ] X) : Prop where
  isCompact : ∀ R, IsCompactOperator (N R)
  iso : ∀ R, 4 ≤ R → ∀ τ ∈ Set.Icc (0 : ℝ) 1, Function.Bijective (D + τ • (N R ∘L ContinuousLinearMap.fst ℝ X W))
  right : ∀ R x, N R (ψ R x) = N R x
  left : ∀ R x, ψ' R (N R x) = N R x
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ R, 4 ≤ R → ‖N R‖ ≤ M ∧ ‖ψ R‖ ≤ M ∧ ‖ψ' R‖ ≤ M ∧
    ∀ G : Y →L[ℝ] (X × W), (∀ v, G ((D + N R ∘L ContinuousLinearMap.fst ℝ X W) v) = v) → ‖(N R ∘L ContinuousLinearMap.fst ℝ X W ∘L G) ∘L ψ' R‖ ≤ M
  tendsto : ∀ x, Tendsto (fun R => ψ R x) atTop (𝓝 0)
  decay : ∀ Q : Y →L[ℝ] (X × W), (∀ v, Q (D v) = v) → Tendsto (fun R => ‖(η ∘L ContinuousLinearMap.fst ℝ X W ∘L Q) ∘L ψ' R‖) atTop (𝓝 0) ∧ Tendsto (fun R => ‖(ContinuousLinearMap.snd ℝ X W ∘L Q) ∘L ψ' R‖) atTop (𝓝 0)

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, CompleteSpace (W n)]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n}

/-! ## 2. The direct sum of the models -/

/-- `(v_n) ↦ (A_n v_n)`. -/
def piL {X' Y' : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)] [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)] (A : ∀ n, X' n →L[ℝ] Y' n) : (∀ n, X' n) →L[ℝ] ∀ n, Y' n :=
  ContinuousLinearMap.pi fun n => A n ∘L ContinuousLinearMap.proj n

section Pi

variable {X' Y' Z' : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)] [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)] [∀ n, NormedAddCommGroup (Z' n)] [∀ n, NormedSpace ℝ (Z' n)]

theorem piL_apply (A : ∀ n, X' n →L[ℝ] Y' n) (v : ∀ n, X' n) (n : 𝒩) : piL A v n = A n (v n) := rfl

theorem norm_piL_le {A : ∀ n, X' n →L[ℝ] Y' n} {M : ℝ} (hM : 0 ≤ M) (h : ∀ n, ‖A n‖ ≤ M) : ‖piL A‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM fun v => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun n =>
    ((A n).le_opNorm (v n)).trans (mul_le_mul (h n) (norm_le_pi_norm v n) (norm_nonneg _) hM)

theorem isCompact_piL {A : ∀ n, X' n →L[ℝ] Y' n} (h : ∀ n, IsCompactOperator (A n)) : IsCompactOperator (piL A) := by
  have e : piL A = ∑ n, ContinuousLinearMap.single ℝ Y' n ∘L A n ∘L ContinuousLinearMap.proj n := ContinuousLinearMap.ext fun v => by
    rw [_root_.sum_apply]
    exact (Finset.univ_sum_single (fun n => A n (v n))).symm
  rw [e]
  have h1 : ∀ s : Finset 𝒩, IsCompactOperator (∑ n ∈ s, ContinuousLinearMap.single ℝ Y' n ∘L A n ∘L ContinuousLinearMap.proj (R := ℝ) (φ := X') n : (∀ n, X' n) →L[ℝ] ∀ n, Y' n) := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | insert n s hn ih => rw [Finset.sum_insert hn]; exact (((h n).comp_clm (ContinuousLinearMap.proj n)).clm_comp (ContinuousLinearMap.single ℝ Y' n)).add ih
  exact h1 _

theorem bijective_piL {A : ∀ n, X' n →L[ℝ] Y' n} (h : ∀ n, Function.Bijective (A n)) : Function.Bijective (piL A) :=
  ⟨fun _ _ e => funext fun n => (h n).1 (congrFun e n), fun y => ⟨fun n => ((h n).2 (y n)).choose, funext fun n => ((h n).2 (y n)).choose_spec⟩⟩

end Pi

theorem isFredholm_of_bijective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : E →L[ℝ] F} (h : Function.Bijective T) : T.IsFredholm :=
  isFredholm_of_surjective_of_finite_ker h.2 (by rw [LinearMap.ker_eq_bot.2 h.1]; infer_instance)

theorem IsNeckModel.bijective {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {D : (X × W) →L[ℝ] Y} {N : ℝ → X →L[ℝ] Y} {ψ : ℝ → X →L[ℝ] X} {ψ' : ℝ → Y →L[ℝ] Y} {η : X →L[ℝ] X} (h : IsNeckModel D N ψ ψ' η) : Function.Bijective D := by
  have := h.iso 4 le_rfl 0 ⟨le_rfl, zero_le_one⟩
  rwa [zero_smul, add_zero] at this

/-- `(N_n(R_n) x_n)_n`. -/
def piN (W : 𝒩 → Type*) [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] (N : ∀ n, ℝ → X n →L[ℝ] Y n) (R : 𝒩 → ℝ) : (∀ n, X n × W n) →L[ℝ] ∀ n, Y n := piL fun n => N n (R n) ∘L ContinuousLinearMap.fst ℝ (X n) (W n)

theorem isCompact_piN (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n)) (R : 𝒩 → ℝ) : IsCompactOperator (piN W N R) := isCompact_piL fun n => ((hD n).isCompact (R n)).comp_clm _

/-- `⊕ D_n + τ ⊕ N_n(R_n)`. -/
def piOp (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n)) (R : 𝒩 → ℝ) (τ : ℝ) : FredholmOp (∀ n, X n × W n) (∀ n, Y n) :=
  ⟨piL D + τ • piN W N R, isFredholm_add_isCompactOperator (isFredholm_of_bijective (bijective_piL fun n => (hD n).bijective)) (IsCompactOperator.smul (S := ℝ) (isCompact_piN hD R) τ)⟩

variable (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))

include hD in
theorem isIso_piOp {R : 𝒩 → ℝ} (hR : ∀ n, 4 ≤ R n) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : IsIso (piOp hD R τ) := by
  have e : (piOp hD R τ).1 = piL fun n => D n + τ • (N n (R n) ∘L ContinuousLinearMap.fst ℝ (X n) (W n)) := rfl
  change Function.Bijective _
  rw [e]; exact bijective_piL fun n => (hD n).iso (R n) (hR n) τ hτ

/-- **No sign for the direct sum of the models.** -/
theorem unitTr_piOp {R : 𝒩 → ℝ} (hR : ∀ n, 4 ≤ R n) : UnitTr (piOp hD R 0) (piOp hD R 1) := by
  have K := isCompact_piN hD R
  exact UnitTr.of_path (fun τ : I => piOp hD R (τ : ℝ)) (Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.smul continuous_const)) _) (fun τ => isIso_piOp hD hR τ.2) fun τ => by
    change IsCompactOperator ((piL D + (τ : ℝ) • piN W N R) - (piL D + ((0 : I) : ℝ) • piN W N R))
    rw [add_sub_add_left_eq_sub, ← sub_smul]; exact IsCompactOperator.smul (S := ℝ) K _

/-! ## 3. The surface -/

/-- **The ends of the necks on the surface.** `e n`, `e' n`: the extension of pairs by a cut-off function; `r n`: the restriction, multiplied by a cut-off function. In the necks the cut-off functions are `1`; different necks are disjoint. -/
structure NeckEnds (T : E →L[ℝ] F) (D : ∀ n, (X n × W n) →L[ℝ] Y n) (ψ : ∀ n, ℝ → X n →L[ℝ] X n) (η : ∀ n, X n →L[ℝ] X n) (e : ∀ n, X n →L[ℝ] E) (e' : ∀ n, Y n →L[ℝ] F) (r : ∀ n, E →L[ℝ] X n) : Prop where
  ext : ∀ n, ∃ M : X n →L[ℝ] F, ∀ x, T (e n x) = e' n (D n (x, 0)) + M (η n x)
  res_self : ∀ n R, 4 ≤ R → ∀ x, ψ n R (r n (e n x)) = ψ n R x
  res_ne : ∀ n m, n ≠ m → ∀ R, 4 ≤ R → ∀ x, ψ n R (r n (e m x)) = 0

/-- `∑_n e'_n N_n(R_n) r_n`. -/
def surfK (e' : ∀ n, Y n →L[ℝ] F) (N : ∀ n, ℝ → X n →L[ℝ] Y n) (r : ∀ n, E →L[ℝ] X n) (R : 𝒩 → ℝ) : E →L[ℝ] F := ∑ n, e' n ∘L N n (R n) ∘L r n

theorem surfK_apply (e' : ∀ n, Y n →L[ℝ] F) (N : ∀ n, ℝ → X n →L[ℝ] Y n) (r : ∀ n, E →L[ℝ] X n) (R : 𝒩 → ℝ) (v : E) : surfK e' N r R v = ∑ n, e' n (N n (R n) (r n v)) := by
  rw [surfK, _root_.sum_apply]; rfl

theorem isCompact_surfK {N : ∀ n, ℝ → X n →L[ℝ] Y n} (h : ∀ n R, IsCompactOperator (N n R)) (e' : ∀ n, Y n →L[ℝ] F) (r : ∀ n, E →L[ℝ] X n) (R : 𝒩 → ℝ) : IsCompactOperator (surfK e' N r R) := by
  have h1 : ∀ s : Finset 𝒩, IsCompactOperator (∑ n ∈ s, e' n ∘L N n (R n) ∘L r n : E →L[ℝ] F) := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | insert n s hn ih => rw [Finset.sum_insert hn]; exact (((h n (R n)).comp_clm (r n)).clm_comp (e' n)).add ih
  exact h1 _

/-- **The operator of the surface with all necks**, `T + ∑_n e'_n N_n(R_n) r_n`. -/
def surfOp (T : FredholmOp E F) (h : ∀ n R, IsCompactOperator (N n R)) (e' : ∀ n, Y n →L[ℝ] F) (r : ∀ n, E →L[ℝ] X n) (R : 𝒩 → ℝ) : FredholmOp E F := ⟨T.1 + surfK e' N r R, isFredholm_add_isCompactOperator T.2 (isCompact_surfK h e' r R)⟩

theorem cpt_surfOp (T : FredholmOp E F) (h : ∀ n R, IsCompactOperator (N n R)) (e' : ∀ n, Y n →L[ℝ] F) (r : ∀ n, E →L[ℝ] X n) (R : 𝒩 → ℝ) : Cpt T (surfOp T h e' r R) := by
  have h1 : (surfOp T h e' r R).1 - T.1 = surfK e' N r R := add_sub_cancel_left _ _
  unfold Cpt; rw [h1]; exact isCompact_surfK h e' r R

variable {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n}

variable (W) in
/-- `(x_n, w_n)_n ↦ ∑_n e_n x_n`. -/
def sumE (e : ∀ n, X n →L[ℝ] E) : (∀ n, X n × W n) →L[ℝ] E := ∑ n, e n ∘L ContinuousLinearMap.fst ℝ (X n) (W n) ∘L ContinuousLinearMap.proj n

theorem sumE_apply (e : ∀ n, X n →L[ℝ] E) (v : ∀ n, X n × W n) : sumE W e v = ∑ n, e n (v n).1 := by rw [sumE, _root_.sum_apply]; rfl

/-- `(y_n)_n ↦ ∑_n e'_n y_n`. -/
def sumF (e' : ∀ n, Y n →L[ℝ] F) : (∀ n, Y n) →L[ℝ] F := ∑ n, e' n ∘L ContinuousLinearMap.proj n

theorem sumF_apply (e' : ∀ n, Y n →L[ℝ] F) (y : ∀ n, Y n) : sumF e' y = ∑ n, e' n (y n) := by rw [sumF, _root_.sum_apply]; rfl

variable (W) in
/-- `v ↦ (ψ_n(R_n) r_n v, 0)_n`. -/
def resE (ψ : ∀ n, ℝ → X n →L[ℝ] X n) (r : ∀ n, E →L[ℝ] X n) (R : 𝒩 → ℝ) : E →L[ℝ] ∀ n, X n × W n := ContinuousLinearMap.pi fun n => ContinuousLinearMap.inl ℝ (X n) (W n) ∘L ψ n (R n) ∘L r n

theorem resE_apply (ψ : ∀ n, ℝ → X n →L[ℝ] X n) (r : ∀ n, E →L[ℝ] X n) (R : 𝒩 → ℝ) (v : E) (n : 𝒩) : resE W ψ r R v n = (ψ n (R n) (r n v), 0) := rfl

/-- The conditions of `LocPert` on the surface. -/
theorem exists_locPert_surf (T : FredholmOp E F) (hE : NeckEnds T.1 D ψ η e e' r) :
    ∃ M : ℝ, ∀ R : 𝒩 → ℝ, (∀ n, 4 ≤ R n) → LocPert (noStab (∀ n, X n × W n) (∀ n, Y n)) T (piOp hD R 0) (sumE W e) (sumF e') M (piN W N R) (resE W ψ r R) (piL fun n => ψ' n (R n)) (surfOp T (fun n => (hD n).isCompact) e' r R) := by
  choose M hM0 hM using fun n => (hD n).bound
  have hs : ∀ n, M n ≤ ∑ n, M n := fun n => Finset.single_le_sum (fun i _ => hM0 i) (Finset.mem_univ n)
  have hS : 0 ≤ ∑ n, M n := Finset.sum_nonneg fun n _ => hM0 n
  have hr : ∀ n, ‖r n‖ ≤ ∑ n, ‖r n‖ := fun n => Finset.single_le_sum (fun i _ => norm_nonneg (r i)) (Finset.mem_univ n)
  have hr0 : 0 ≤ ∑ n, ‖r n‖ := Finset.sum_nonneg fun n _ => norm_nonneg _
  have b1 : ∑ n, M n ≤ (∑ n, M n) * (1 + ∑ n, ‖r n‖) := le_mul_of_one_le_right hS (by linarith)
  refine ⟨(∑ n, M n) * (1 + ∑ n, ‖r n‖), fun R hR => ?_⟩
  have hb := fun n => hM n (R n) (hR n)
  have u := unitTr_piOp hD hR
  have g : (noStab (∀ n, X n × W n) (∀ n, Y n)).Good (piOp hD R 1) := noStab_good u.choose_spec.choose
  refine ⟨isCompact_piL fun n => ((hD n).isCompact (R n)).comp_clm _, fun v => ?_, fun v => funext fun n => ?_, fun v => funext fun n => (hD n).left (R n) (v n).1, ?_, ?_, (norm_piL_le hS fun n => (hb n).2.2.1.trans (hs n)).trans b1, piOp hD R 1, g, fun v => ?_, noStab_unitTr u, ?_⟩
  · change T.1 v + surfK e' N r R v = T.1 v + sumF e' (piN W N R (resE W ψ r R v))
    rw [surfK_apply, sumF_apply]
    exact congrArg (T.1 v + ·) (Finset.sum_congr rfl fun n _ => congrArg (e' n) ((hD n).right (R n) (r n v)).symm)
  · change N n (R n) (ψ n (R n) (r n (sumE W e v))) = N n (R n) (v n).1
    rw [sumE_apply, map_sum, map_sum, Finset.sum_eq_single n (fun m _ hm => hE.res_ne n m hm.symm _ (hR n) _) fun h => absurd (Finset.mem_univ n) h, hE.res_self n _ (hR n), (hD n).right]
  · refine (norm_piL_le hS fun n => ?_).trans b1
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ (X n) (W n)))).trans ((hb n).1.trans (hs n))
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun n => ?_
    rw [resE_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), mul_assoc]
    refine ((ψ n (R n)).le_opNorm _).trans (mul_le_mul ((hb n).2.1.trans (hs n)) (((r n).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((hr n).trans (by linarith)) (norm_nonneg v))) (norm_nonneg _) hS)
  · change piL D v + (1 : ℝ) • piN W N R v = (piL D v + (0 : ℝ) • piN W N R v) + piN W N R v
    rw [one_smul, zero_smul, add_zero]
  · -- the inverse of the direct sum is the direct sum of the inverses
    have hi : ∀ n, IsIso (⟨D n + N n (R n) ∘L ContinuousLinearMap.fst ℝ (X n) (W n), isFredholm_of_bijective (by simpa using (hD n).iso (R n) (hR n) 1 ⟨zero_le_one, le_rfl⟩)⟩ : FredholmOp (X n × W n) (Y n)) := fun n => by
      simpa [IsIso] using (hD n).iso (R n) (hR n) 1 ⟨zero_le_one, le_rfl⟩
    have hG : Stab.G g = piL fun n => isoInv (hi n) := noStab_G g fun v => funext fun n => by
      have e1 : (piOp hD R 1).1 v n = (D n + N n (R n) ∘L ContinuousLinearMap.fst ℝ (X n) (W n)) (v n) := by
        change D n (v n) + (1 : ℝ) • N n (R n) (v n).1 = _; rw [one_smul]; rfl
      change isoInv (hi n) ((piOp hD R 1).1 v n) = v n
      rw [e1]; exact isoInv_left (hi n) (v n)
    rw [hG]
    exact (norm_piL_le (A := fun n => (N n (R n) ∘L ContinuousLinearMap.fst ℝ (X n) (W n) ∘L isoInv (hi n)) ∘L ψ' n (R n)) hS fun n => ((hb n).2.2.2 _ (isoInv_left (hi n))).trans (hs n)).trans b1

/-- `(D_n⁻¹)_n`. -/
theorem piOp_zero (R R' : 𝒩 → ℝ) : piOp hD R 0 = piOp hD R' 0 := Subtype.ext (by change piL D + (0 : ℝ) • _ = piL D + (0 : ℝ) • _; rw [zero_smul, zero_smul])

include hD in
/-- The difference between the surface and the model tends to `0` in the necks. -/
theorem tendsto_mixed_surf (T : FredholmOp E F) (hE : NeckEnds T.1 D ψ η e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (Q : ∀ n, Y n →L[ℝ] (X n × W n)) (hQ : ∀ n v, Q n (D n v) = v) :
    Tendsto (fun i => ‖(T.1 ∘L sumE W e - sumF e' ∘L piL D) ∘L piL Q ∘L (piL fun n => ψ' n (R i n))‖) l (𝓝 0) := by
  choose M hM using hE.ext
  have t : ∀ n, Tendsto (fun i => ‖M n‖ * ‖(η n ∘L ContinuousLinearMap.fst ℝ (X n) (W n) ∘L Q n) ∘L ψ' n (R i n)‖ + ‖e' n ∘L D n ∘L ContinuousLinearMap.inr ℝ (X n) (W n)‖ * ‖(ContinuousLinearMap.snd ℝ (X n) (W n) ∘L Q n) ∘L ψ' n (R i n)‖) l (𝓝 0) := fun n => by
    obtain ⟨d1, d2⟩ := (hD n).decay (Q n) (hQ n)
    simpa using ((d1.comp (hR n)).const_mul ‖M n‖).add ((d2.comp (hR n)).const_mul ‖e' n ∘L D n ∘L ContinuousLinearMap.inr ℝ (X n) (W n)‖)
  have t' := tendsto_finsetSum Finset.univ fun n _ => t n
  rw [Finset.sum_const_zero] at t'
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) t'
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun n _ => by positivity) fun f => ?_
  have key : ((T.1 ∘L sumE W e - sumF e' ∘L piL D) ∘L piL Q ∘L (piL fun n => ψ' n (R i n))) f = ∑ n, (M n (((η n ∘L ContinuousLinearMap.fst ℝ (X n) (W n) ∘L Q n) ∘L ψ' n (R i n)) (f n)) - (e' n ∘L D n ∘L ContinuousLinearMap.inr ℝ (X n) (W n)) (((ContinuousLinearMap.snd ℝ (X n) (W n) ∘L Q n) ∘L ψ' n (R i n)) (f n))) := by
    change T.1 (sumE W e fun n => Q n (ψ' n (R i n) (f n))) - sumF e' (fun n => D n (Q n (ψ' n (R i n) (f n)))) = _
    rw [sumE_apply, sumF_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    set q := Q n (ψ' n (R i n) (f n)) with hq
    have e1 : D n q = D n (q.1, 0) + D n (0, q.2) := by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    change T.1 (e n q.1) - e' n (D n q) = M n (η n q.1) - e' n (D n (0, q.2))
    rw [hM, e1, map_add]; abel
  rw [key, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => (norm_sub_le _ _).trans ?_)
  rw [add_mul, mul_assoc, mul_assoc]
  exact add_le_add (((M n).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm f n) (norm_nonneg _))) (norm_nonneg _)))
    (((e' n ∘L D n ∘L ContinuousLinearMap.inr ℝ (X n) (W n)).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm f n) (norm_nonneg _))) (norm_nonneg _)))

include hD in
/-- **The transport of orientations on a surface with finitely many long necks.** The lengths `R_i(n)` tend to infinity along a filter, for every neck `n`. For every stabilization of `T` the operators `T + ∑_n e'_n N_n(R_i(n)) r_n` are finally stabilized by the same data, and the transport of orientations through the stabilized
operators is the transport along the segment of compact perturbations: there is no sign. -/
theorem surf_transport (T : FredholmOp E F) (hE : NeckEnds T.1 D ψ η e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] (𝒮 : Stab E F A B) (h𝒮 : 𝒮.Good T) :
    ∀ᶠ i in l, ∃ (h' : 𝒮.Good (surfOp T (fun n => (hD n).isCompact) e' r (R i))) (κ : Cpt T (surfOp T (fun n => (hD n).isCompact) e' r (R i))), ∀ o, Stab.move h𝒮 h' o = tr κ o := by
  obtain ⟨M, hM⟩ := exists_locPert_surf hD T hE
  have h4 : ∀ᶠ i in l, ∀ n, 4 ≤ R i n := eventually_all.2 fun n => (hR n).eventually_ge_atTop 4
  have i₀ : IsIso (piOp hD (fun _ => 4) 0) := isIso_piOp hD (fun _ => le_rfl) ⟨le_rfl, zero_le_one⟩
  have j₀ : ∀ n, IsIso (⟨D n, isFredholm_of_bijective (hD n).bijective⟩ : FredholmOp (X n × W n) (Y n)) := fun n => (hD n).bijective
  have g₀ := noStab_good i₀
  have eD : (piOp hD (fun _ => 4) 0).1 = piL D := by change piL D + (0 : ℝ) • _ = _; rw [zero_smul, add_zero]
  have hG : Stab.G g₀ = piL fun n => isoInv (j₀ n) := noStab_G g₀ fun v => by rw [eD]; exact funext fun n => isoInv_left (j₀ n) (v n)
  refine LocPert.eventually_move_eq_tr (c := fun i => piL fun n => ψ' n (R i n)) (x := fun i => resE W ψ r (R i)) (κ₀ := fun i => piN W N (R i)) (M := M) (j := sumE W e) (j' := sumF e') h𝒮 g₀ (fun y => map_zero _) (h4.mono fun i hi => ?_) (fun v => ?_) ?_
  · have := hM (R i) hi
    rwa [piOp_zero hD (R i) fun _ => 4] at this
  · refine tendsto_pi_nhds.2 fun n => ?_
    have h1 := ((ContinuousLinearMap.inl ℝ (X n) (W n)).continuous.tendsto 0).comp (((hD n).tendsto (r n v)).comp (hR n))
    rw [map_zero] at h1; exact h1
  · rw [hG, eD]
    exact tendsto_mixed_surf hD T hE hR (fun n => isoInv (j₀ n)) fun n => isoInv_left (j₀ n)

end SFT.Orientation
