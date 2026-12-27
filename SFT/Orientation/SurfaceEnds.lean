import SFT.Orientation.SurfaceGlue
import SFT.Orientation.NeckPath

/-!
# Orientations on a surface with long necks: ends with asymptotic coefficients

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definition 3.1, §11, §15; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

On the end of a surface the coefficients of the linearized operator `T` only converge to those of the operator `D` of the cylinder. Then `T e - e' D`, `e` and `e'` the extensions by a cut-off function, is a compact operator, and this is all that is used of the ends.

* `SurfaceEnds`: the ends of the necks on the surface, `T (e_n x) - e'_n (D (x, 0))` compact in `x`; `SurfaceEnds.match`: the ends of the matched operator of two floors.
* `NeckEnds.surfaceEnds`: operators with the exact form of `NeckEnds` are included.
* **`ends_transport`**, `ends_glue_transport`, **`ends_stack_transport`**: when all necks become long, the transport of orientations through the stabilized operators is the one along compact perturbations, and with the total gluing it is `stackSurfOr κ o_u o_v`. The functionals on the values must become small in the necks (`hψ`).
* **`ends_move_path`**: the transport along paths of changes in the necks which are continuous in the norm, without compactness.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

section Ends

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, CompleteSpace (W n)]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n}


/-! ## 1. The ends -/

/-- **The ends of the necks on the surface**: `e n`, `e' n` extend pairs by a cut-off function, `r n` is the restriction multiplied by a cut-off function, and `T e_n - e'_n D` is compact. In the necks far out the cut-off functions are `1`; different necks are disjoint. -/
structure SurfaceEnds (T : E →L[ℝ] F) (D : ∀ n, (X n × W n) →L[ℝ] Y n) (ψ : ∀ n, ℝ → X n →L[ℝ] X n) (e : ∀ n, X n →L[ℝ] E) (e' : ∀ n, Y n →L[ℝ] F) (r : ∀ n, E →L[ℝ] X n) : Prop where
  ext : ∀ n, IsCompactOperator (T ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n))
  res_self : ∀ n, ∀ᶠ R in atTop, ∀ x, ψ n R (r n (e n x)) = ψ n R x
  res_ne : ∀ n m, n ≠ m → ∀ᶠ R in atTop, ∀ x, ψ n R (r n (e m x)) = 0

variable {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n}

/-- The exact form of the ends is a special case, if the part before the neck is compact. -/
theorem NeckEnds.surfaceEnds {T : E →L[ℝ] F} (h : NeckEnds T D ψ η e e' r) (hη : ∀ n (M : X n →L[ℝ] F), (∀ x, T (e n x) = e' n (D n (x, 0)) + M (η n x)) → IsCompactOperator (M ∘L η n)) : SurfaceEnds T D ψ e e' r where
  ext := fun n => by
    obtain ⟨M, hM⟩ := h.ext n
    have e1 : T ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n) = M ∘L η n := ContinuousLinearMap.ext fun x => by
      change T (e n x) - e' n (D n (x, 0)) = M (η n x); rw [hM, add_sub_cancel_left]
    rw [e1]; exact hη n M hM
  res_self := fun n => (eventually_ge_atTop (4 : ℝ)).mono fun R hR => h.res_self n R hR
  res_ne := fun n m hnm => (eventually_ge_atTop (4 : ℝ)).mono fun R hR => h.res_ne n m hnm R hR

/-- All conditions on the restrictions hold when all necks are long. -/
theorem SurfaceEnds.eventually_res {T : E →L[ℝ] F} (hE : SurfaceEnds T D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) :
    ∀ᶠ i in l, (∀ n x, ψ n (R i n) (r n (e n x)) = ψ n (R i n) x) ∧ ∀ n m, n ≠ m → ∀ x, ψ n (R i n) (r n (e m x)) = 0 :=
  (eventually_all.2 fun n => (hR n).eventually (hE.res_self n)).and (eventually_all.2 fun n => eventually_all.2 fun m => by
    by_cases hnm : n = m
    · exact Eventually.of_forall fun _ h => absurd hnm h
    · filter_upwards [(hR n).eventually (hE.res_ne n m hnm)] with i hi _ using hi)

/-! ## 2. The transport -/

variable (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))

/-- The conditions of `LocPert`, for the lengths for which the restrictions see only the necks. -/
theorem exists_locPert_ends (T : FredholmOp E F) (e : ∀ n, X n →L[ℝ] E) (e' : ∀ n, Y n →L[ℝ] F) (r : ∀ n, E →L[ℝ] X n) :
    ∃ M : ℝ, ∀ R : 𝒩 → ℝ, (∀ n, 4 ≤ R n) → (∀ n x, ψ n (R n) (r n (e n x)) = ψ n (R n) x) → (∀ n m, n ≠ m → ∀ x, ψ n (R n) (r n (e m x)) = 0) →
      LocPert (noStab (∀ n, X n × W n) (∀ n, Y n)) T (piOp hD R 0) (sumE W e) (sumF e') M (piN W N R) (resE W ψ r R) (piL fun n => ψ' n (R n)) (surfOp T (fun n => (hD n).isCompact) e' r R) := by
  choose M hM0 hM using fun n => (hD n).bound
  have hs' : ∀ n, M n ≤ ∑ n, M n := fun n => Finset.single_le_sum (fun i _ => hM0 i) (Finset.mem_univ n)
  have hS : 0 ≤ ∑ n, M n := Finset.sum_nonneg fun n _ => hM0 n
  have hr : ∀ n, ‖r n‖ ≤ ∑ n, ‖r n‖ := fun n => Finset.single_le_sum (fun i _ => norm_nonneg (r i)) (Finset.mem_univ n)
  have hr0 : 0 ≤ ∑ n, ‖r n‖ := Finset.sum_nonneg fun n _ => norm_nonneg _
  have b1 : ∑ n, M n ≤ (∑ n, M n) * (1 + ∑ n, ‖r n‖) := le_mul_of_one_le_right hS (by linarith)
  refine ⟨(∑ n, M n) * (1 + ∑ n, ‖r n‖), fun R hR hs hne => ?_⟩
  have hb := fun n => hM n (R n) (hR n)
  have u := unitTr_piOp hD hR
  have g : (noStab (∀ n, X n × W n) (∀ n, Y n)).Good (piOp hD R 1) := noStab_good u.choose_spec.choose
  refine ⟨isCompact_piL fun n => ((hD n).isCompact (R n)).comp_clm _, fun v => ?_, fun v => funext fun n => ?_, fun v => funext fun n => (hD n).left (R n) (v n).1, ?_, ?_, (norm_piL_le hS fun n => (hb n).2.2.1.trans (hs' n)).trans b1, piOp hD R 1, g, fun v => ?_, noStab_unitTr u, ?_⟩
  · change T.1 v + surfK e' N r R v = T.1 v + sumF e' (piN W N R (resE W ψ r R v))
    rw [surfK_apply, sumF_apply]
    exact congrArg (T.1 v + ·) (Finset.sum_congr rfl fun n _ => congrArg (e' n) ((hD n).right (R n) (r n v)).symm)
  · change N n (R n) (ψ n (R n) (r n (sumE W e v))) = N n (R n) (v n).1
    rw [sumE_apply, map_sum, map_sum, Finset.sum_eq_single n (fun m _ hm => hne n m hm.symm _) fun h => absurd (Finset.mem_univ n) h, hs n, (hD n).right]
  · refine (norm_piL_le hS fun n => ?_).trans b1
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ (X n) (W n)))).trans ((hb n).1.trans (hs' n))
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun n => ?_
    rw [resE_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), mul_assoc]
    refine ((ψ n (R n)).le_opNorm _).trans (mul_le_mul ((hb n).2.1.trans (hs' n)) (((r n).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((hr n).trans (by linarith)) (norm_nonneg v))) (norm_nonneg _) hS)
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
    exact (norm_piL_le (A := fun n => (N n (R n) ∘L ContinuousLinearMap.fst ℝ (X n) (W n) ∘L isoInv (hi n)) ∘L ψ' n (R n)) hS fun n => ((hb n).2.2.2 _ (isoInv_left (hi n))).trans (hs' n)).trans b1

/-- The difference between the surface and the model is compact. -/
theorem SurfaceEnds.isCompact_diff [∀ n, FiniteDimensional ℝ (W n)] {T : E →L[ℝ] F} (hE : SurfaceEnds T D ψ e e' r) : IsCompactOperator (T ∘L sumE W e - sumF e' ∘L piL D) := by
  have k1 : ∀ n, IsCompactOperator (((T ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n)) ∘L ContinuousLinearMap.fst ℝ (X n) (W n) - (e' n ∘L D n ∘L ContinuousLinearMap.inr ℝ (X n) (W n)) ∘L ContinuousLinearMap.snd ℝ (X n) (W n)) ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun n => X n × W n) n) := fun n => by
    have a1 : IsCompactOperator ((T ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n)) ∘L ContinuousLinearMap.fst ℝ (X n) (W n)) := (hE.ext n).comp_clm _
    have a2 : IsCompactOperator ((e' n ∘L D n ∘L ContinuousLinearMap.inr ℝ (X n) (W n)) ∘L ContinuousLinearMap.snd ℝ (X n) (W n)) := (isCompactOperator_of_locallyCompactSpace_rng (e' n ∘L D n ∘L ContinuousLinearMap.inr ℝ (X n) (W n))).comp_clm _
    exact (a1.sub a2).comp_clm _
  have k2 : T ∘L sumE W e - sumF e' ∘L piL D = ∑ n, ((T ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n)) ∘L ContinuousLinearMap.fst ℝ (X n) (W n) - (e' n ∘L D n ∘L ContinuousLinearMap.inr ℝ (X n) (W n)) ∘L ContinuousLinearMap.snd ℝ (X n) (W n)) ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun n => X n × W n) n := ContinuousLinearMap.ext fun v => by
    rw [_root_.sum_apply]
    change T (sumE W e v) - sumF e' (piL D v) = ∑ n, (T (e n (v n).1) - e' n (D n ((v n).1, 0)) - e' n (D n (0, (v n).2)))
    rw [sumE_apply, sumF_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e1 : D n (v n) = D n ((v n).1, 0) + D n (0, (v n).2) := by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [piL_apply, e1, map_add]; abel
  rw [k2]
  have h1 : ∀ s : Finset 𝒩, IsCompactOperator (∑ n ∈ s, ((T ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n)) ∘L ContinuousLinearMap.fst ℝ (X n) (W n) - (e' n ∘L D n ∘L ContinuousLinearMap.inr ℝ (X n) (W n)) ∘L ContinuousLinearMap.snd ℝ (X n) (W n)) ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun n => X n × W n) n : (∀ n, X n × W n) →L[ℝ] F) := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | insert n s hn ih => rw [Finset.sum_insert hn]; exact (k1 n).add ih
  exact h1 _

/-- The functionals on the values of all necks become small in the necks. -/
theorem tendsto_functional_pi {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0)) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (g : (∀ n, Y n) →L[ℝ] ℝ) :
    Tendsto (fun i => ‖g ∘L piL fun n => ψ' n (R i n)‖) l (𝓝 0) := by
  have t := tendsto_finsetSum Finset.univ fun n _ => (hψ n (g ∘L ContinuousLinearMap.single ℝ Y n)).comp (hR n)
  rw [Finset.sum_const_zero] at t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) t
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun n _ => norm_nonneg _) fun y => ?_
  have e1 : (g ∘L piL fun n => ψ' n (R i n)) y = ∑ n, (g ∘L ContinuousLinearMap.single ℝ Y n) (ψ' n (R i n) (y n)) := by
    change g (fun n => ψ' n (R i n) (y n)) = _
    conv_lhs => rw [← Finset.univ_sum_single (fun n => ψ' n (R i n) (y n)), map_sum]
    rfl
  rw [e1, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => (((g ∘L ContinuousLinearMap.single ℝ Y n) ∘L ψ' n (R i n)).le_opNorm (y n)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm y n) (norm_nonneg _)))

variable [∀ n, FiniteDimensional ℝ (W n)] (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0))

include hD hψ in
/-- **The transport of orientations on a surface with finitely many long necks**, whose ends have the coefficients of the cylinder only asymptotically. The lengths tend to infinity independently of each other. For every stabilization of `T` the operators `T + ∑_n e'_n N_n(R_i(n)) r_n` are finally stabilized by the
same data, and the transport through the stabilized operators is the one along compact perturbations: there is no sign. -/
theorem ends_transport (T : FredholmOp E F) (hE : SurfaceEnds T.1 D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] (𝒮 : Stab E F A B) (h𝒮 : 𝒮.Good T) :
    ∀ᶠ i in l, ∃ (h' : 𝒮.Good (surfOp T (fun n => (hD n).isCompact) e' r (R i))) (κ : Cpt T (surfOp T (fun n => (hD n).isCompact) e' r (R i))), ∀ o, Stab.move h𝒮 h' o = tr κ o := by
  obtain ⟨M, hM⟩ := exists_locPert_ends hD T e e' r
  have h4 : ∀ᶠ i in l, ∀ n, 4 ≤ R i n := eventually_all.2 fun n => (hR n).eventually_ge_atTop 4
  have i₀ : IsIso (piOp hD (fun _ => 4) 0) := isIso_piOp hD (fun _ => le_rfl) ⟨le_rfl, zero_le_one⟩
  have g₀ := noStab_good i₀
  have hl : ∀ᶠ i in l, LocPert (noStab (∀ n, X n × W n) (∀ n, Y n)) T (piOp hD (fun _ => 4) 0) (sumE W e) (sumF e') M (piN W N (R i)) (resE W ψ r (R i)) (piL fun n => ψ' n (R i n)) (surfOp T (fun n => (hD n).isCompact) e' r (R i)) := by
    filter_upwards [h4, hE.eventually_res hR] with i hi hr
    have := hM (R i) hi hr.1 hr.2
    rwa [piOp_zero hD (R i) fun _ => 4] at this
  have eD : (piOp hD (fun _ => 4) 0).1 = piL D := by change piL D + (0 : ℝ) • _ = _; rw [zero_smul, add_zero]
  refine LocPert.eventually_move_eq_tr h𝒮 g₀ (fun y => map_zero _) hl (fun v => tendsto_pi_nhds.2 fun n => ?_) ?_
  · have h1 := ((ContinuousLinearMap.inl ℝ (X n) (W n)).continuous.tendsto 0).comp (((hD n).tendsto (r n v)).comp (hR n))
    rw [map_zero] at h1; exact h1
  · rw [eD]
    exact tendsto_comp_compact (L := (T.1 ∘L sumE W e - sumF e' ∘L piL D) ∘L Stab.G g₀) (hl.mono fun i hi => hi.norm_c) (tendsto_functional_pi hψ hR) (hE.isCompact_diff.comp_clm _)

include hD hψ in
/-- **The transport of orientations when all necks become long.** If total gluing maps `A`, `Γ` take the operator with the necks to `S ⊕ S₀`, `S₀` an isomorphism, then the transport of an orientation `o` of `T` through the stabilized operators becomes `totGlueOr o ⊕ (1 ⊗ 1*)`. The spaces for the glued surface may depend on the lengths. -/
theorem ends_glue_transport (T : FredholmOp E F) (hE : SurfaceEnds T.1 D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    {A₁ B₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁] (𝒮 : Stab E F A₁ B₁) (h𝒮 : 𝒮.Good T)
    {G H G₀ H₀ : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)] [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)] [∀ i, CompleteSpace (H i)] [∀ i, NormedAddCommGroup (G₀ i)] [∀ i, NormedSpace ℝ (G₀ i)] [∀ i, CompleteSpace (G₀ i)]
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, NormedSpace ℝ (H₀ i)] [∀ i, CompleteSpace (H₀ i)] {A : ∀ i, E ≃L[ℝ] (G i × G₀ i)} {Γ : ∀ i, F ≃L[ℝ] (H i × H₀ i)} {S : ∀ i, FredholmOp (G i) (H i)} {S₀ : ∀ i, FredholmOp (G₀ i) (H₀ i)} (h₀ : ∀ i, IsIso (S₀ i))
    (hA : ∀ i v, (prodOp (S i) (S₀ i)).1 (A i v) = Γ i ((surfOp T (fun n => (hD n).isCompact) e' r (R i)).1 v)) :
    ∀ᶠ i in l, ∃ h' : 𝒮.Good (surfOp T (fun n => (hD n).isCompact) e' r (R i)), ∀ o : Or T,
      conjOr (A i) (Γ i) (hA i) (Stab.move h𝒮 h' o) = sumRay (totGlueOr (near_of_cpt (cpt_surfOp T (fun n => (hD n).isCompact) e' r (R i)) (hA i)) (h₀ i) o) (unitOr (h₀ i)) := by
  filter_upwards [ends_transport hD hψ T hE hR 𝒮 h𝒮] with i ⟨h', κ, e₁⟩
  refine ⟨h', fun o => ?_⟩
  rw [e₁, sumRay_totGlueOr]
  exact (tr_conj _ _ (conjOp_spec _ _ _) (hA i) κ (near_of_cpt κ (hA i)) o).symm

/-! ## 3. Paths of changes in the necks -/

/-- **A change `K` of the model of one neck**: it sees only the pairs in the neck, `D + K` is an isomorphism, and its inverse is bounded in the neck. `K` need not be compact. -/
structure ModelChange {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W] (D : (X × W) →L[ℝ] Y) (ψ : X →L[ℝ] X) (ψ' : Y →L[ℝ] Y) (M : ℝ) (K : (X × W) →L[ℝ] Y) : Prop where
  right : ∀ v, K (ψ v.1, 0) = K v
  left : ∀ v, ψ' (K v) = K v
  norm_K : ‖K‖ ≤ M
  inv : ∃ G : Y →L[ℝ] (X × W), (∀ v, G (D v + K v) = v) ∧ (∀ f, D (G f) + K (G f) = f) ∧ ‖(K ∘L G) ∘L ψ'‖ ≤ M

/-- `∑_n e'_n K_n (r_n v, 0)`. -/
def surfC (e' : ∀ n, Y n →L[ℝ] F) (r : ∀ n, E →L[ℝ] X n) (K : ∀ n, (X n × W n) →L[ℝ] Y n) : E →L[ℝ] F := ∑ n, e' n ∘L K n ∘L ContinuousLinearMap.inl ℝ (X n) (W n) ∘L r n

theorem surfC_apply (e' : ∀ n, Y n →L[ℝ] F) (r : ∀ n, E →L[ℝ] X n) (K : ∀ n, (X n × W n) →L[ℝ] Y n) (v : E) : surfC e' r K v = ∑ n, e' n (K n (r n v, 0)) := by rw [surfC, _root_.sum_apply]; rfl

/-- The changes in all necks together. -/
theorem neckChange_piL {ψ₀ : ∀ n, X n →L[ℝ] X n} {ψ₀' : ∀ n, Y n →L[ℝ] Y n} {M : ℝ} (hM : 0 ≤ M) {K : ∀ n, (X n × W n) →L[ℝ] Y n} (hK : ∀ n, ModelChange (D n) (ψ₀ n) (ψ₀' n) M (K n)) {x : E →L[ℝ] ∀ n, X n × W n} (hx : ∀ v n, x v n = (ψ₀ n (r n v), 0))
    (h1 : ∀ n v, ψ₀ n (r n (e n v)) = ψ₀ n v) (h2 : ∀ n m, n ≠ m → ∀ v, ψ₀ n (r n (e m v)) = 0) : NeckChange (piL D) (sumE W e) x (piL ψ₀') M (piL K) where
  right := fun v => funext fun n => by
    change K n (x (sumE W e v) n) = K n (v n)
    rw [hx, sumE_apply, map_sum, map_sum, Finset.sum_eq_single n (fun m _ hm => h2 n m hm.symm _) fun h => absurd (Finset.mem_univ n) h, h1, (hK n).right]
  left := fun v => funext fun n => (hK n).left _
  norm_K := norm_piL_le hM fun n => (hK n).norm_K
  inv := by
    choose G g1 g2 g3 using fun n => (hK n).inv
    exact ⟨piL G, fun v => funext fun n => g1 n (v n), fun f => funext fun n => g2 n (f n), norm_piL_le (A := fun n => (K n ∘L G n) ∘L ψ₀' n) hM g3⟩

include hD hψ in
/-- **The transport along paths of changes in the necks.** For long necks let `S` be a path of operators which is continuous in the norm, at the distance less than `ρ` from operators `T + ∑_n e'_n K_n r_n` with changes `K_n` in the necks. Then the stabilization of `T` is good along the path, and the transport through
the stabilized operators from its beginning to its end is the one of the determinant bundle. The changes need not be compact. -/
theorem ends_move_path (T : FredholmOp E F) (hE : SurfaceEnds T.1 D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] (𝒮 : Stab E F A B) (h𝒮 : 𝒮.Good T) (M : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in l, ∀ S : I → FredholmOp E F, Continuous S → (∀ t, ∃ K : ∀ n, (X n × W n) →L[ℝ] Y n, (∀ n, ModelChange (D n) (ψ n (R i n)) (ψ' n (R i n)) M (K n)) ∧ ‖(S t).1 - (T.1 + surfC e' r K)‖ < ρ) →
      ∃ hS : ∀ t, 𝒮.Good (S t), ∀ {o : ∀ t, Or (S t)}, IsOrn S o → ∀ q : Or T, Stab.move h𝒮 (hS 0) q = o 0 → Stab.move h𝒮 (hS 1) q = o 1 := by
  obtain ⟨M', hM'⟩ := exists_locPert_ends hD T e e' r
  have h4 : ∀ᶠ i in l, ∀ n, 4 ≤ R i n := eventually_all.2 fun n => (hR n).eventually_ge_atTop 4
  have hr := hE.eventually_res hR
  let D₀ : (∀ n, X n × W n) ≃L[ℝ] ∀ n, Y n := ContinuousLinearEquiv.ofBijective (piL D) (LinearMap.ker_eq_bot.2 (bijective_piL fun n => (hD n).bijective).1) (LinearMap.range_eq_top.2 (bijective_piL fun n => (hD n).bijective).2)
  have hx : ∀ᶠ i in l, ‖resE W ψ r (R i)‖ ≤ max M' (max M 0) := by filter_upwards [h4, hr] with i h1 h2 using (hM' _ h1 h2.1 h2.2).norm_x.trans (le_max_left _ _)
  have hc : ∀ᶠ i in l, ‖piL fun n => ψ' n (R i n)‖ ≤ max M' (max M 0) := by filter_upwards [h4, hr] with i h1 h2 using (hM' _ h1 h2.1 h2.2).norm_c.trans (le_max_left _ _)
  obtain ⟨ρ, hρ, H⟩ := eventually_move_neck_path (D := piL D) (Q := (D₀.symm : (∀ n, Y n) →L[ℝ] ∀ n, X n × W n)) (j := sumE W e) (j' := sumF e') h𝒮 (fun f => D₀.apply_symm_apply f) (fun v => D₀.symm_apply_apply v) hE.isCompact_diff hx hc (tendsto_functional_pi hψ hR)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [H, hr] with i hi h2 S hS hK
  refine hi S hS fun t => ?_
  obtain ⟨K, k1, k2⟩ := hK t
  have hm : M ≤ max M' (max M 0) := (le_max_left _ _).trans (le_max_right _ _)
  have k1' : ∀ n, ModelChange (D n) (ψ n (R i n)) (ψ' n (R i n)) (max M' (max M 0)) (K n) := fun n => by
    obtain ⟨G, g1, g2, g3⟩ := (k1 n).inv
    exact ⟨(k1 n).right, (k1 n).left, (k1 n).norm_K.trans hm, G, g1, g2, g3.trans hm⟩
  refine ⟨piL K, neckChange_piL ((le_max_right M 0).trans (le_max_right _ _)) k1' (fun v n => rfl) h2.1 h2.2, ?_⟩
  have e1 : sumF e' ∘L piL K ∘L resE W ψ r (R i) = surfC e' r K := ContinuousLinearMap.ext fun v => by
    change sumF e' (piL K (resE W ψ r (R i) v)) = _
    rw [sumF_apply, surfC_apply]
    exact Finset.sum_congr rfl fun n _ => congrArg (e' n) ((k1 n).right (r n v, 0))
  rw [e1]; exact k2

end Ends

/-! ## 4. Two floors -/

section Floors

variable {𝒩 : Type*}
variable {X₁ X₂ Y₁ Y₂ W W₁ W₂ : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X₁ n)] [∀ n, NormedSpace ℝ (X₁ n)] [∀ n, CompleteSpace (X₁ n)] [∀ n, NormedAddCommGroup (X₂ n)] [∀ n, NormedSpace ℝ (X₂ n)] [∀ n, CompleteSpace (X₂ n)]
  [∀ n, NormedAddCommGroup (Y₁ n)] [∀ n, NormedSpace ℝ (Y₁ n)] [∀ n, CompleteSpace (Y₁ n)] [∀ n, NormedAddCommGroup (Y₂ n)] [∀ n, NormedSpace ℝ (Y₂ n)] [∀ n, CompleteSpace (Y₂ n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, CompleteSpace (W n)] [∀ n, NormedAddCommGroup (W₁ n)] [∀ n, NormedSpace ℝ (W₁ n)] [∀ n, CompleteSpace (W₁ n)] [∀ n, NormedAddCommGroup (W₂ n)] [∀ n, NormedSpace ℝ (W₂ n)] [∀ n, CompleteSpace (W₂ n)]
variable {E₁ E₂ F₁ F₂ K : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]


/-- **The ends of the matched operator.** `T₁` is the operator of the lower floor with its positive ends, `T₂` the one of the upper floor with its negative ends; the columns for the constants do not appear in the extension maps. -/
theorem SurfaceEnds.match {T₁ : (E₁ × K) →L[ℝ] F₁} {T₂ : (E₂ × K) →L[ℝ] F₂} {D₁ : ∀ n, (X₁ n × W₁ n) →L[ℝ] Y₁ n} {D₂ : ∀ n, (X₂ n × W₂ n) →L[ℝ] Y₂ n} {ψ₁ : ∀ n, ℝ → X₁ n →L[ℝ] X₁ n} {ψ₂ : ∀ n, ℝ → X₂ n →L[ℝ] X₂ n}
    {e₁ : ∀ n, X₁ n →L[ℝ] (E₁ × K)} {e₂ : ∀ n, X₂ n →L[ℝ] (E₂ × K)} {e₁' : ∀ n, Y₁ n →L[ℝ] F₁} {e₂' : ∀ n, Y₂ n →L[ℝ] F₂} {r₁ : ∀ n, (E₁ × K) →L[ℝ] X₁ n} {r₂ : ∀ n, (E₂ × K) →L[ℝ] X₂ n}
    (h₁ : SurfaceEnds T₁ D₁ ψ₁ e₁ e₁' r₁) (h₂ : SurfaceEnds T₂ D₂ ψ₂ e₂ e₂' r₂) (z₁ : ∀ n x, (e₁ n x).2 = 0) (z₂ : ∀ n x, (e₂ n x).2 = 0)
    {D : ∀ n, ((X₁ n × X₂ n) × W n) →L[ℝ] (Y₁ n × Y₂ n)} {ψ : ∀ n, ℝ → (X₁ n × X₂ n) →L[ℝ] (X₁ n × X₂ n)} (hD : ∀ n x, D n (x, 0) = (D₁ n (x.1, 0), D₂ n (x.2, 0)))
    (hψ : ∀ n R x, ψ n R x = (ψ₁ n R x.1, ψ₂ n R x.2)) :
    SurfaceEnds (matchL T₁ T₂) D ψ (matchExt e₁ e₂) (fun n => (e₁' n).prodMap (e₂' n)) (matchRes r₁ r₂) := by
  have f₁ : ∀ n x, ((e₁ n x).1, (0 : K)) = e₁ n x := fun n x => Prod.ext rfl (z₁ n x).symm
  have f₂ : ∀ n x, ((e₂ n x).1, (0 : K)) = e₂ n x := fun n x => Prod.ext rfl (z₂ n x).symm
  have g : ∀ n m x, matchRes r₁ r₂ n (matchExt e₁ e₂ m x) = (r₁ n (e₁ m x.1), r₂ n (e₂ m x.2)) := fun n m x => Prod.ext (congrArg (r₁ n) (f₁ m x.1)) (congrArg (r₂ n) (f₂ m x.2))
  refine ⟨fun n => ?_, fun n => ?_, fun n m hnm => ?_⟩
  · have e0 : matchL T₁ T₂ ∘L matchExt e₁ e₂ n - ((e₁' n).prodMap (e₂' n)) ∘L D n ∘L ContinuousLinearMap.inl ℝ (X₁ n × X₂ n) (W n) =
        ContinuousLinearMap.inl ℝ F₁ F₂ ∘L ((T₁ ∘L e₁ n - e₁' n ∘L D₁ n ∘L ContinuousLinearMap.inl ℝ (X₁ n) (W₁ n)) ∘L ContinuousLinearMap.fst ℝ (X₁ n) (X₂ n)) +
        ContinuousLinearMap.inr ℝ F₁ F₂ ∘L ((T₂ ∘L e₂ n - e₂' n ∘L D₂ n ∘L ContinuousLinearMap.inl ℝ (X₂ n) (W₂ n)) ∘L ContinuousLinearMap.snd ℝ (X₁ n) (X₂ n)) := ContinuousLinearMap.ext fun x => by
      refine Prod.ext ?_ ?_
      · change T₁ ((e₁ n x.1).1, 0) - e₁' n (D n (x, 0)).1 = (T₁ (e₁ n x.1) - e₁' n (D₁ n (x.1, 0))) + 0
        rw [hD, f₁, add_zero]
      · change T₂ ((e₂ n x.2).1, 0) - e₂' n (D n (x, 0)).2 = 0 + (T₂ (e₂ n x.2) - e₂' n (D₂ n (x.2, 0)))
        rw [hD, f₂, zero_add]
    rw [e0]
    have a1 : IsCompactOperator (ContinuousLinearMap.inl ℝ F₁ F₂ ∘L ((T₁ ∘L e₁ n - e₁' n ∘L D₁ n ∘L ContinuousLinearMap.inl ℝ (X₁ n) (W₁ n)) ∘L ContinuousLinearMap.fst ℝ (X₁ n) (X₂ n))) := (((h₁.ext n).comp_clm (ContinuousLinearMap.fst ℝ (X₁ n) (X₂ n))).clm_comp (ContinuousLinearMap.inl ℝ F₁ F₂) :)
    have a2 : IsCompactOperator (ContinuousLinearMap.inr ℝ F₁ F₂ ∘L ((T₂ ∘L e₂ n - e₂' n ∘L D₂ n ∘L ContinuousLinearMap.inl ℝ (X₂ n) (W₂ n)) ∘L ContinuousLinearMap.snd ℝ (X₁ n) (X₂ n))) := (((h₂.ext n).comp_clm (ContinuousLinearMap.snd ℝ (X₁ n) (X₂ n))).clm_comp (ContinuousLinearMap.inr ℝ F₁ F₂) :)
    exact a1.add a2
  · filter_upwards [h₁.res_self n, h₂.res_self n] with R k1 k2 x
    rw [g, hψ, hψ, k1, k2]
  · filter_upwards [h₁.res_ne n m hnm, h₂.res_ne n m hnm] with R k1 k2 x
    rw [g, hψ, k1, k2]; rfl

end Floors

section Stack

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩]
variable {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, CompleteSpace (W n)]
variable {E₁ E₂ F₁ F₂ K : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
variable {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n} (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))
variable {e : ∀ n, X n →L[ℝ] ((E₁ × E₂) × K)} {e' : ∀ n, Y n →L[ℝ] (F₁ × F₂)} {r : ∀ n, ((E₁ × E₂) × K) →L[ℝ] X n}

variable [∀ n, FiniteDimensional ℝ (W n)] (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0))

include hD hψ in
/-- **The transport of orientations at an interface with finitely many punctures.** `T₁` is the operator of the lower, `T₂` the one of the upper floor, `K` the space of all constants at the interface; the constants at the other ends are contained in `E₁`, `E₂`. When all necks become long, the transport of the orientation of the
matched operator through the stabilized operators is `stackSurfOr κ o_u o_v ⊕ (1 ⊗ 1*)`. -/
theorem ends_stack_transport (T₁ : FredholmOp (E₁ × K) F₁) (T₂ : FredholmOp (E₂ × K) F₂) (hE : SurfaceEnds (matchL T₁.1 T₂.1) D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    {A₁ B₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁] (𝒮 : Stab ((E₁ × E₂) × K) (F₁ × F₂) A₁ B₁) (h𝒮 : 𝒮.Good (matchOp T₁ T₂))
    {G H G₀ H₀ : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)] [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)] [∀ i, CompleteSpace (H i)] [∀ i, NormedAddCommGroup (G₀ i)] [∀ i, NormedSpace ℝ (G₀ i)] [∀ i, CompleteSpace (G₀ i)]
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, NormedSpace ℝ (H₀ i)] [∀ i, CompleteSpace (H₀ i)] {A : ∀ i, ((E₁ × E₂) × K) ≃L[ℝ] (G i × G₀ i)} {Γ : ∀ i, (F₁ × F₂) ≃L[ℝ] (H i × H₀ i)} {S : ∀ i, FredholmOp (G i) (H i)} {S₀ : ∀ i, FredholmOp (G₀ i) (H₀ i)} (h₀ : ∀ i, IsIso (S₀ i))
    (hA : ∀ i v, (prodOp (S i) (S₀ i)).1 (A i v) = Γ i ((surfOp (matchOp T₁ T₂) (fun n => (hD n).isCompact) e' r (R i)).1 v)) :
    ∀ᶠ i in l, ∃ h' : 𝒮.Good (surfOp (matchOp T₁ T₂) (fun n => (hD n).isCompact) e' r (R i)), ∀ (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁),
      conjOr (A i) (Γ i) (hA i) (Stab.move h𝒮 h' (stackMatchOr κ o_u o_v)) =
        sumRay (stackSurfOr (near_of_cpt (cpt_surfOp (matchOp T₁ T₂) (fun n => (hD n).isCompact) e' r (R i)) (hA i)) (h₀ i) κ o_u o_v) (unitOr (h₀ i)) := by
  filter_upwards [ends_glue_transport hD hψ (matchOp T₁ T₂) hE hR 𝒮 h𝒮 h₀ hA] with i ⟨h', e₁⟩
  exact ⟨h', fun κ o_u o_v => e₁ _⟩

end Stack

end SFT.Orientation
