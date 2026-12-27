import SFT.Orientation.NeckFredholm
import SFT.Orientation.FillGlue

/-!
# Orientations near the operator of a surface with long necks

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`T_R = T + ∑_n e'_n N_n(R_n) r_n` is the operator with the necks of the model. An operator `P` near `T_R`, which differs from `T` by a compact operator, is stabilized by the data which stabilize `T`, and the two transports of orientations from `T` to `P` agree.

* **`ends_near_transport`**: this statement; the distance does not depend on the lengths of the necks.
* **`ends_near_glue`**: if gluing maps take such a `P` to `S ⊕ S₀`, `S₀` an isomorphism, then the orientation of `S` given by the gluing maps is the one given by the stabilization.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n} (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))
  {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n} (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0))

/-- The transport along the segment between two stabilized operators which differ by a compact operator. -/
theorem Stab.move_eq_tr_segment {𝒮 : Stab E F A₀ B₀} {T₁ P : FredholmOp E F} (k : Cpt T₁ P) (h₁ : 𝒮.Good T₁) (h : 𝒮.Good P) (g : ∀ S : FredholmOp E F, ‖S.1 - T₁.1‖ ≤ ‖P.1 - T₁.1‖ → 𝒮.Good S) (o : Or T₁) : Stab.move h₁ h o = tr k o := by
  have kt : ∀ t : ℝ, IsCompactOperator (t • (P.1 - T₁.1)) := fun t => IsCompactOperator.smul (show IsCompactOperator _ from k) t
  let S : I → FredholmOp E F := fun t => ⟨T₁.1 + (t : ℝ) • (P.1 - T₁.1), isFredholm_add_isCompactOperator T₁.2 (kt t)⟩
  have s0 : S 0 = T₁ := Subtype.ext (by change _ + (0 : ℝ) • _ = _; rw [zero_smul, add_zero])
  have s1 : S 1 = P := Subtype.ext (by change _ + (1 : ℝ) • _ = _; rw [one_smul, add_sub_cancel])
  have hS : Continuous S := Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.smul continuous_const)) _
  have g' : ∀ t, IsIso (𝒮.op (S t)) := fun t => g _ (by
    change ‖T₁.1 + (t : ℝ) • (P.1 - T₁.1) - T₁.1‖ ≤ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2.2)
  have u : UnitTr (𝒮.op (S 0)) (𝒮.op (S 1)) := UnitTr.of_path (fun t => 𝒮.op (S t)) (Stab.continuous_op.comp hS) g' fun t => Stab.cpt_op_op (by
    rw [s0]; unfold Cpt
    rw [show (S t).1 - T₁.1 = (t : ℝ) • (P.1 - T₁.1) from add_sub_cancel_left _ _]; exact kt t)
  rw [s0, s1] at u
  exact Stab.move_eq_tr k u h₁ h o

include hD hψ in
/-- **Near the operator with the necks the two transports agree.** There is a `ρ > 0` such that for long necks every `P` with `‖P - T_R‖ < ρ` and `P - T` compact is stabilized by the data which stabilize `T`, and the transport through the stabilized operators is the one along compact perturbations. -/
theorem ends_near_transport (T : FredholmOp E F) (hE : SurfaceEnds T.1 D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (𝒮 : Stab E F A₀ B₀) (h𝒮 : 𝒮.Good T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in l, ∀ (P : FredholmOp E F) (k : Cpt T P), ‖P.1 - (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1‖ < ρ → ∃ h' : 𝒮.Good P, ∀ o, Stab.move h𝒮 h' o = tr k o := by
  choose M hM0 hM using fun n => (hD n).modelChange
  set M₁ := ∑ n, M n
  have hM₁ : ∀ n, M n ≤ M₁ := fun n => Finset.single_le_sum (fun m _ => hM0 m) (Finset.mem_univ n)
  obtain ⟨ρ, hρ, H⟩ := ends_bijective hD hψ T hE hR 𝒮 h𝒮 M₁
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [H, ends_transport hD hψ T hE hR 𝒮 h𝒮, eventually_all.2 fun n => (hR n).eventually_ge_atTop 4] with i h1 ⟨h2, κ, h3⟩ h4 P k hP
  have a1 : ∀ S : E →L[ℝ] F, ‖S - (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1‖ < ρ → Function.Bijective (𝒮.opL S) := fun S hS =>
    h1 (fun n => N n (R i n) ∘L ContinuousLinearMap.fst ℝ (X n) (W n)) (fun n => (hM n _ (h4 n)).mono (hM₁ n)) S hS
  have h' : 𝒮.Good P := a1 _ hP
  exact ⟨h', fun o => by rw [← Stab.move_move h𝒮 h2 h', h3, Stab.move_eq_tr_segment (κ.symm.trans k) h2 h' (fun S hS => a1 _ (hS.trans_lt hP)), tr_trans κ (κ.symm.trans k) k]⟩

include hD hψ in
/-- **The orientation given by gluing maps near the operator with the necks** is the one given by the stabilization. The spaces for the glued surface may depend on the lengths. -/
theorem ends_near_glue (T : FredholmOp E F) (hE : SurfaceEnds T.1 D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (𝒮 : Stab E F A₀ B₀) (h𝒮 : 𝒮.Good T)
    {G H' G₀ H₀ : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)] [∀ i, NormedAddCommGroup (H' i)] [∀ i, NormedSpace ℝ (H' i)] [∀ i, CompleteSpace (H' i)] [∀ i, NormedAddCommGroup (G₀ i)] [∀ i, NormedSpace ℝ (G₀ i)] [∀ i, CompleteSpace (G₀ i)]
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, NormedSpace ℝ (H₀ i)] [∀ i, CompleteSpace (H₀ i)]
    {A : ∀ i, E ≃L[ℝ] (G i × G₀ i)} {Γ : ∀ i, F ≃L[ℝ] (H' i × H₀ i)} {S : ∀ i, FredholmOp (G i) (H' i)} {S₀ : ∀ i, FredholmOp (G₀ i) (H₀ i)} (h₀ : ∀ i, IsIso (S₀ i))
    {P : ι → FredholmOp E F} (hA : ∀ i v, (prodOp (S i) (S₀ i)).1 (A i v) = Γ i ((P i).1 v)) (hn : ∀ i, Near (A i) (Γ i) T (prodOp (S i) (S₀ i))) (hP : Tendsto (fun i => ‖(P i).1 - (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1‖) l (𝓝 0)) :
    ∀ᶠ i in l, ∃ h' : 𝒮.Good (P i), ∀ o : Or T, totGlueOr (hn i) (h₀ i) o = totGlueOr (near_of_eq (hA i)) (h₀ i) (Stab.move h𝒮 h' o) := by
  obtain ⟨ρ, hρ, H⟩ := ends_near_transport hD hψ T hE hR 𝒮 h𝒮
  filter_upwards [H, hP.eventually_lt_const hρ] with i h1 h2
  have k : Cpt T (P i) := by
    have c1 : IsCompactOperator ((prodOp (S i) (S₀ i)).1 - (conjOp (A i) (Γ i) T).1) := hn i
    refine cast (congrArg IsCompactOperator (funext fun v => ?_)) ((c1.comp_clm (A i : E →L[ℝ] G i × G₀ i)).clm_comp ((Γ i).symm : H' i × H₀ i →L[ℝ] F))
    change (Γ i).symm ((prodOp (S i) (S₀ i)).1 (A i v) - (conjOp (A i) (Γ i) T).1 (A i v)) = (P i).1 v - T.1 v
    rw [hA, conjOp_spec, ← map_sub, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨h', h3⟩ := h1 (P i) k h2
  refine ⟨h', fun o => totGlueOr_eq_of _ _ ?_⟩
  rw [sumRay_totGlueOr, h3, glue_eq_conjOr _ (hA i)]
  exact (tr_conj (A i) (Γ i) (conjOp_spec _ _ _) (hA i) k (hn i) o).symm

end SFT.Orientation
