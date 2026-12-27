import SFT.Orientation.GlueCollCpt

/-!
# Orientations along a path of isomorphisms which contain a rotation

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §§6.4–6.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The operators at the points of a path are compared with a model `T_p` by `A_p = N_p R_p`, `Γ_p = M_p R'_p`. The factors `N_p`, `M_p` are multiplications and depend continuously on `p` in the norm; `R_p`, `R'_p` are rotations at the punctures, which are only strongly continuous. If the rotated
model `R'_p T_p R_p⁻¹` is continuous in the norm, the hypotheses of `IsOrn.glue_collCpt` hold.

* **`IsOrn.glue_rotation`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
open Module Polyfold Topology Filter Set Metric SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {B : Type*} [TopologicalSpace B] {E F E' F' G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']

/-- The inverses of a family which is continuous in the norm are continuous in the norm. -/
theorem continuous_symm_norm {N : B → E ≃L[ℝ] G} (h : Continuous fun p => (N p : E →L[ℝ] G)) : Continuous fun p => ((N p).symm : G →L[ℝ] E) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have h1 : ContinuousAt (ContinuousLinearMap.inverse : (E →L[ℝ] G) → G →L[ℝ] E) (N q) := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (N q)).continuousAt
  have h2 := h1.comp (f := fun p => (N p : E →L[ℝ] G)) h.continuousAt
  refine h2.congr (Eventually.of_forall fun p => ?_)
  exact ContinuousLinearMap.inverse_equiv (N p)

/-- Norms of continuous families are locally bounded. -/
theorem exists_bound_of_continuous {T : B → E →L[ℝ] G} (h : Continuous T) (q : B) : ∃ M, ∀ᶠ p in 𝓝 q, ‖T p‖ ≤ M :=
  ⟨‖T q‖ + 1, (h.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖T q‖))).mono fun _ hp => hp.le⟩

/-- Local bounds for compositions. -/
theorem exists_bound_comp {T : B → E →L[ℝ] G} {S : B → G →L[ℝ] H} {q : B} (h : ∃ M, ∀ᶠ p in 𝓝 q, ‖T p‖ ≤ M) (h' : ∃ M, ∀ᶠ p in 𝓝 q, ‖S p‖ ≤ M) : ∃ M, ∀ᶠ p in 𝓝 q, ‖S p ∘L T p‖ ≤ M := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨M', hM'⟩ := h'
  refine ⟨M' * M, ?_⟩
  filter_upwards [hM, hM'] with p h1 h2
  exact ((S p).opNorm_comp_le (T p)).trans (mul_le_mul h2 h1 (norm_nonneg _) ((norm_nonneg _).trans h2))

/-- Local bounds for composed isomorphisms and their inverses. -/
theorem exists_bound_trans {R : B → E ≃L[ℝ] E'} {N : B → E' ≃L[ℝ] G} {q : B} (h : ∃ C, ∀ᶠ p in 𝓝 q, ‖(R p : E →L[ℝ] E')‖ ≤ C) (h' : ∃ C, ∀ᶠ p in 𝓝 q, ‖(N p : E' →L[ℝ] G)‖ ≤ C) : ∃ C, ∀ᶠ p in 𝓝 q, ‖((R p).trans (N p) : E →L[ℝ] G)‖ ≤ C := by
  have e : ∀ p, ((R p).trans (N p) : E →L[ℝ] G) = (N p : E' →L[ℝ] G) ∘L (R p : E →L[ℝ] E') := fun p => rfl
  simp only [e]
  exact exists_bound_comp h h'

theorem exists_bound_trans_symm {R : B → E ≃L[ℝ] E'} {N : B → E' ≃L[ℝ] G} {q : B} (h : ∃ C, ∀ᶠ p in 𝓝 q, ‖((R p).symm : E' →L[ℝ] E)‖ ≤ C) (h' : ∃ C, ∀ᶠ p in 𝓝 q, ‖((N p).symm : G →L[ℝ] E')‖ ≤ C) :
    ∃ C, ∀ᶠ p in 𝓝 q, ‖(((R p).trans (N p)).symm : G →L[ℝ] E)‖ ≤ C := by
  have e : ∀ p, (((R p).trans (N p)).symm : G →L[ℝ] E) = ((R p).symm : E' →L[ℝ] E) ∘L ((N p).symm : G →L[ℝ] E') := fun p => rfl
  simp only [e]
  exact exists_bound_comp h' h

/-- **The compact part.** If `C_p` is compact and continuous in the norm, then `R'_p⁻¹ C_p R_p` is the sum of a collectively compact family and of a family which is continuous in the norm at `q`. -/
theorem exists_collCpt_rotation {R : B → E ≃L[ℝ] E'} {R' : B → F ≃L[ℝ] F'} (hRb : ∀ q, ∃ C, ∀ᶠ p in 𝓝 q, ‖(R p : E →L[ℝ] E')‖ ≤ C) (hR' : ∀ f, Continuous fun p => R' p f) (hRc' : ∀ q, ∃ C, ∀ᶠ p in 𝓝 q, ‖((R' p).symm : F' →L[ℝ] F)‖ ≤ C)
    {C : B → E' →L[ℝ] F'} (hC : Continuous C) (hCc : ∀ p, IsCompactOperator (C p)) (q : B) :
    ∃ c ν : B → E →L[ℝ] F, (∀ p, ((R' p).symm : F' →L[ℝ] F) ∘L C p ∘L (R p : E →L[ℝ] E') = c p + ν p) ∧ CollCpt c (𝓝 q) ∧ ContinuousAt ν q := by
  have hRs' := continuous_symm_apply hR' hRc'
  obtain ⟨K₁, h1⟩ := hRb q
  obtain ⟨K₂, h2⟩ := hRc' q
  let L : B → E →L[ℝ] F := fun p => ((R' p).symm : F' →L[ℝ] F) ∘L C p ∘L (R p : E →L[ℝ] E')
  let c : B → E →L[ℝ] F := fun p => ((R' q).symm : F' →L[ℝ] F) ∘L C q ∘L (R p : E →L[ℝ] E')
  have hc : CollCpt c (𝓝 q) := (collCpt_const (l := 𝓝 q) (hCc q)).comp_comp ((R' q).symm : F' →L[ℝ] F) h1
  refine ⟨c, fun p => L p - c p, fun p => (add_sub_cancel (c p) (L p)).symm, hc, ?_⟩
  have e0 : L q - c q = 0 := sub_self _
  change Tendsto (fun p => L p - c p) (𝓝 q) (𝓝 (L q - c q))
  rw [e0, tendsto_zero_iff_norm_tendsto_zero]
  -- the first part is small since `C` is continuous, the second one since `C_q` is compact
  have h3 : Tendsto (fun p => |K₂| * (‖C p - C q‖ * |K₁|)) (𝓝 q) (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hC.tendsto q)).mul_const |K₁|).const_mul |K₂|
  have h4 : Tendsto (fun p => ‖(((R' p).symm : F' →L[ℝ] F) - ((R' q).symm : F' →L[ℝ] F)) ∘L (C q ∘L (R p : E →L[ℝ] E'))‖) (𝓝 q) (𝓝 0) := by
    refine tendsto_comp_collCpt (C := K₂ + ‖((R' q).symm : F' →L[ℝ] F)‖) (h2.mono fun p hp => (norm_sub_le _ _).trans (by gcongr)) (fun f => ?_) ?_
    · have := ((hRs' f).tendsto q).sub_const ((R' q).symm f)
      rwa [sub_self] at this
    · simpa using (collCpt_const (l := 𝓝 q) (hCc q)).comp_comp (ContinuousLinearMap.id ℝ F') h1
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using h3.add h4)
  filter_upwards [h1, h2] with p a1 a2
  have e : L p - c p = ((R' p).symm : F' →L[ℝ] F) ∘L (C p - C q) ∘L (R p : E →L[ℝ] E') + (((R' p).symm : F' →L[ℝ] F) - ((R' q).symm : F' →L[ℝ] F)) ∘L (C q ∘L (R p : E →L[ℝ] E')) := by
    refine ContinuousLinearMap.ext fun w => ?_
    change (R' p).symm (C p (R p w)) - (R' q).symm (C q (R p w)) = (R' p).symm (C p (R p w) - C q (R p w)) + ((R' p).symm (C q (R p w)) - (R' q).symm (C q (R p w)))
    rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (a2.trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (a1.trans (le_abs_self _)) (norm_nonneg _))

/-- The difference of the operator, carried back by the multiplications, and of the rotated model is compact. -/
theorem isCompactOperator_rotation {T : FredholmOp E F} {S : FredholmOp G H} {R : E ≃L[ℝ] E'} {R' : F ≃L[ℝ] F'} {N : E' ≃L[ℝ] G} {M : F' ≃L[ℝ] H} {P : E' →L[ℝ] F'} (hPT : P ∘L (R : E →L[ℝ] E') = (R' : F →L[ℝ] F') ∘L T.1) (h : Near (R.trans N) (R'.trans M) T S) :
    IsCompactOperator ((M.symm : H →L[ℝ] F') ∘L S.1 ∘L (N : E' →L[ℝ] G) - P) := by
  have h1 : IsCompactOperator (S.1 - (conjOp (R.trans N) (R'.trans M) T).1) := h
  have e1 : ∀ w, P w = R' (T.1 (R.symm w)) := fun w => by
    have := congrArg (fun L : E →L[ℝ] F' => L (R.symm w)) hPT
    simpa using this
  have e : (M.symm : H →L[ℝ] F') ∘L S.1 ∘L (N : E' →L[ℝ] G) - P = (M.symm : H →L[ℝ] F') ∘L (S.1 - (conjOp (R.trans N) (R'.trans M) T).1) ∘L (N : E' →L[ℝ] G) := by
    refine ContinuousLinearMap.ext fun w => ?_
    have e2 : (conjOp (R.trans N) (R'.trans M) T).1 (N w) = M (P w) := by
      rw [e1]
      change M (R' (T.1 (R.symm (N.symm (N w))))) = _
      rw [N.symm_apply_apply]
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply]
    simp only [ContinuousLinearEquiv.coe_coe]
    rw [e2, map_sub, M.symm_apply_apply]
  rw [e]
  exact (h1.comp_clm (N : E' →L[ℝ] G)).clm_comp (M.symm : H →L[ℝ] F')

/-- The operator, carried back by `N R` and `M R'`, in terms of this difference. -/
theorem sub_eq_rotation {T : FredholmOp E F} {S : FredholmOp G H} {R : E ≃L[ℝ] E'} {R' : F ≃L[ℝ] F'} {N : E' ≃L[ℝ] G} {M : F' ≃L[ℝ] H} {P : E' →L[ℝ] F'} (hPT : P ∘L (R : E →L[ℝ] E') = (R' : F →L[ℝ] F') ∘L T.1) :
    ((R'.trans M).symm : H →L[ℝ] F) ∘L S.1 ∘L ((R.trans N : E ≃L[ℝ] G) : E →L[ℝ] G) - T.1 = (R'.symm : F' →L[ℝ] F) ∘L ((M.symm : H →L[ℝ] F') ∘L S.1 ∘L (N : E' →L[ℝ] G) - P) ∘L (R : E →L[ℝ] E') := by
  refine ContinuousLinearMap.ext fun w => ?_
  have e1 : P (R w) = R' (T.1 w) := congrArg (fun L : E →L[ℝ] F' => L w) hPT
  change R'.symm (M.symm (S.1 (N (R w)))) - T.1 w = R'.symm (M.symm (S.1 (N (R w))) - P (R w))
  rw [map_sub, e1, R'.symm_apply_apply]

/-- **Orientations along a path of isomorphisms `A_p = N_p R_p`, `Γ_p = M_p R'_p`**: the factors `N`, `M` are continuous in the norm, `R`, `R'` are strongly continuous with locally bounded norms of the maps and of the inverses, and the rotated model `R'_p T_p R_p⁻¹` is continuous in the norm. -/
theorem IsOrn.glue_rotation {T : B → FredholmOp E F} (hT : Continuous T) {S : B → FredholmOp G H} (hS : Continuous S) {R : B → E ≃L[ℝ] E'} {R' : B → F ≃L[ℝ] F'} {N : B → E' ≃L[ℝ] G} {M : B → F' ≃L[ℝ] H}
    (hR : ∀ e, Continuous fun p => R p e) (hRb : ∀ q, ∃ C, ∀ᶠ p in 𝓝 q, ‖(R p : E →L[ℝ] E')‖ ≤ C) (hRb' : ∀ q, ∃ C, ∀ᶠ p in 𝓝 q, ‖((R p).symm : E' →L[ℝ] E)‖ ≤ C)
    (hR' : ∀ f, Continuous fun p => R' p f) (hRc : ∀ q, ∃ C, ∀ᶠ p in 𝓝 q, ‖(R' p : F →L[ℝ] F')‖ ≤ C) (hRc' : ∀ q, ∃ C, ∀ᶠ p in 𝓝 q, ‖((R' p).symm : F' →L[ℝ] F)‖ ≤ C)
    (hN : Continuous fun p => (N p : E' →L[ℝ] G)) (hM : Continuous fun p => (M p : F' →L[ℝ] H))
    {P : B → E' →L[ℝ] F'} (hP : Continuous P) (hPT : ∀ p, P p ∘L (R p : E →L[ℝ] E') = (R' p : F →L[ℝ] F') ∘L (T p).1)
    (h : ∀ p, Near ((R p).trans (N p)) ((R' p).trans (M p)) (T p) (S p)) {o : ∀ p, Or (T p)} (ho : IsOrn T o) : IsOrn S fun p => Orientation.glue (h p) (o p) := by
  have hN' := continuous_symm_norm hN
  have hM' := continuous_symm_norm hM
  have hC : Continuous fun p => ((M p).symm : H →L[ℝ] F') ∘L (S p).1 ∘L (N p : E' →L[ℝ] G) - P p :=
    (hM'.clm_comp ((continuous_subtype_val.comp hS).clm_comp hN)).sub hP
  exact IsOrn.glue_collCpt hT hS (fun e => hN.clm_apply (hR e)) (fun q => exists_bound_trans (hRb q) (exists_bound_of_continuous hN q)) (fun q => exists_bound_trans_symm (hRb' q) (exists_bound_of_continuous hN' q))
    (fun f => hM.clm_apply (hR' f)) (fun q => exists_bound_trans (hRc q) (exists_bound_of_continuous hM q)) (fun q => exists_bound_trans_symm (hRc' q) (exists_bound_of_continuous hM' q))
    (fun q => by
      obtain ⟨c, ν, h1, h2, h3⟩ := exists_collCpt_rotation hRb hR' hRc' hC (fun p => isCompactOperator_rotation (hPT p) (h p)) q
      exact ⟨c, ν, fun p => (sub_eq_rotation (hPT p)).trans (h1 p), h2, h3⟩) h ho

end SFT.Orientation
