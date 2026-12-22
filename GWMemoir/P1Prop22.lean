import GWMemoir.P1Prop21

/-!
# Weak limits in the section spaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the spaces
`H^{3,δ₀}_c(S, u*TQ)`, pp. 66–68) and Theorem 3.22.  The norm of `H^{3,δ}(ℝ × S¹)` is that of a
closed subspace of a Hilbert space, so bounded sequences in the section spaces have weak limits
along an ultrafilter.  The inclusion `H^{3,δ₀} → H^{2,0}` is compact (`δ₀ > 0`), so
the blocks of such a sequence converge in `H^{2,0}`.

## Main results

* `P1pqWL l E`: bounded sequences in `E` have weak limits along `l`; `p1pq_WL_hilbert`,
  `p1pq_WL_embed`, `p1pq_WL_pi`, `p1pq_WL_prod`, `p1pq_WL_H`, **`p1pq_WL_blocks`**;
* `p1pq_weak_norm`: `‖x*‖ ≤ R` if `‖x_n‖ ≤ R`;
* **`p1pq_compact_strong`**: a compact operator maps a weakly convergent bounded sequence to a
  convergent one;
* **`p1pq_blocks_strong`**: the blocks of a weakly convergent bounded sequence converge in
  `H^{2,0}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {l : Ultrafilter ℕ}

/-! ## 1. Weak limits along an ultrafilter -/

/-- **Bounded sequences have weak limits** along `l`. -/
def P1pqWL (l : Ultrafilter ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (x : ℕ → E) (R : ℝ), (∀ n, ‖x n‖ ≤ R) →
    ∃ y : E, ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (x n)) l (𝓝 (f y))

section WL

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A bounded real sequence converges along an ultrafilter. -/
lemma p1pq_lim_of_mem {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : ℕ → X} (hf : ∀ n, f n ∈ K) : ∃ z ∈ K, Tendsto f l (𝓝 z) := by
  obtain ⟨z, hz, h⟩ := hK.ultrafilter_le_nhds (l.map f)
    (le_principal_iff.2 (Eventually.of_forall hf : ∀ᶠ n in (l : Filter ℕ), f n ∈ K))
  exact ⟨z, hz, h⟩

/-- **The weak limit of a bounded sequence is in the closed ball.** -/
lemma p1pq_weak_norm {x : ℕ → E} {y : E} {R : ℝ} (hR : ∀ n, ‖x n‖ ≤ R)
    (h : ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (x n)) l (𝓝 (f y))) : ‖y‖ ≤ R := by
  obtain ⟨g, hg, hgy⟩ := exists_dual_vector'' ℝ y
  have h1 := h g
  rw [hgy] at h1
  refine le_of_tendsto h1 (Eventually.of_forall fun n => ?_)
  calc g (x n) ≤ ‖g (x n)‖ := le_abs_self _
    _ ≤ ‖g‖ * ‖x n‖ := g.le_opNorm _
    _ ≤ 1 * R := mul_le_mul hg (hR n) (norm_nonneg _) zero_le_one
    _ = R := one_mul R

/-- **Weak limits in a Hilbert space.** -/
theorem p1pq_WL_hilbert (l : Ultrafilter ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : P1pqWL l E := by
  intro x R hR
  set D := InnerProductSpace.toDual ℝ E
  have hK := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E) 0 R
  obtain ⟨g, -, hg⟩ := p1pq_lim_of_mem (l := l) hK
    (f := fun n => StrongDual.toWeakDual (D (x n))) (fun n => by
      simp only [mem_preimage, mem_closedBall, dist_zero_right]
      change ‖D (x n)‖ ≤ R
      rw [LinearIsometryEquiv.norm_map]; exact hR n)
  refine ⟨D.symm (WeakDual.toStrongDual g), fun f => ?_⟩
  have h1 := (WeakBilin.tendsto_iff_forall_eval_tendsto _ ?_).1 hg (D.symm f)
  · have e1 : ∀ n, D (x n) (D.symm f) = f (x n) := fun n => by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
        ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]
    have e2 : (WeakDual.toStrongDual g) (D.symm f) = f (D.symm (WeakDual.toStrongDual g)) := by
      conv_lhs => rw [← D.apply_symm_apply (WeakDual.toStrongDual g)]
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
        ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]
    rw [← e2]
    exact h1.congr e1
  · exact ContinuousLinearMap.coe_injective

/-- **Weak limits in a space embedded isometrically with closed range.** -/
theorem p1pq_WL_embed (h : P1pqWL l F) (j : E →ₗ[ℝ] F) (hj : Isometry j)
    (hc : IsClosed (range j)) : P1pqWL l E := by
  intro x R hR
  have hn : ∀ x, ‖j x‖ = ‖x‖ := fun x => by
    have := hj.dist_eq x 0; rwa [map_zero, dist_zero_right, dist_zero_right] at this
  obtain ⟨w, hw⟩ := h (fun n => j (x n)) R fun n => by rw [hn]; exact hR n
  have hwr : w ∈ LinearMap.range j := by
    by_contra hwn
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point
      (s := (LinearMap.range j : Set F)) (LinearMap.range j).convex hc hwn
    exact absurd (le_of_tendsto (hw f) (Eventually.of_forall fun n =>
      (h1 _ (LinearMap.mem_range_self j (x n))).le)) (not_le.2 h2)
  obtain ⟨y, rfl⟩ := hwr
  refine ⟨y, fun f => ?_⟩
  set e : E ≃ₗᵢ[ℝ] LinearMap.range j :=
    { LinearEquiv.ofInjective j hj.injective with norm_map' := fun x => hn x }
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (𝕜 := ℝ) (LinearMap.range j)
    (f.comp (e.symm.toContinuousLinearEquiv : LinearMap.range j →L[ℝ] E))
  have hgj : ∀ x, g (j x) = f x := fun x => by
    have := hg (e x)
    rw [ContinuousLinearMap.comp_apply] at this
    change g (j x) = f (e.symm (e x)) at this
    rwa [e.symm_apply_apply] at this
  have := hw g
  simpa only [hgj] using this

/-- Weak limits in a closed subspace. -/
theorem p1pq_WL_sub (h : P1pqWL l F) (S : Submodule ℝ F) (hS : IsClosed (S : Set F)) :
    P1pqWL l S :=
  p1pq_WL_embed h S.subtype isometry_subtype_coe (by simpa using hS)

/-- Weak limits in a product. -/
theorem p1pq_WL_prod (hE : P1pqWL l E) (hF : P1pqWL l F) : P1pqWL l (E × F) := by
  intro x R hR
  obtain ⟨y, hy⟩ := hE (fun n => (x n).1) R fun n => (norm_fst_le _).trans (hR n)
  obtain ⟨z, hz⟩ := hF (fun n => (x n).2) R fun n => (norm_snd_le _).trans (hR n)
  refine ⟨(y, z), fun f => ?_⟩
  have e : ∀ q : E × F, f q = (f.comp (ContinuousLinearMap.inl ℝ E F)) q.1 +
      (f.comp (ContinuousLinearMap.inr ℝ E F)) q.2 := fun q => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    simp
  simp only [e]
  exact (hy _).add (hz _)

/-- Weak limits in a finite product. -/
theorem p1pq_WL_pi {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℝ (G i)] (h : ∀ i, P1pqWL l (G i)) : P1pqWL l (∀ i, G i) := by
  classical
  intro x R hR
  choose y hy using fun i => h i (fun n => x n i) R fun n => (norm_le_pi_norm _ i).trans (hR n)
  refine ⟨y, fun f => ?_⟩
  have e : ∀ q : ∀ i, G i, f q = ∑ i, (f.comp (ContinuousLinearMap.single ℝ G i)) (q i) :=
    fun q => by
      conv_lhs => rw [← Finset.univ_sum_single q]
      rw [map_sum]; rfl
  simp only [e]
  exact tendsto_finsetSum _ fun i _ => hy i _

theorem p1pq_WL_real : P1pqWL l ℝ := p1pq_WL_hilbert l ℝ

/-- **Weak limits in `H^{m,δ}(ℝ × S¹)`.** -/
theorem p1pq_WL_H (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : P1pqWL l (H m hδ) :=
  p1pq_WL_embed (p1pq_WL_hilbert l (PiLp 2 (fun _ : CylinderSobolev.idx m => Lp ℝ 2 cyl)))
    (ΦH m hδ) isometry_ΦH isClosed_range_ΦH

/-- **A compact operator maps a weakly convergent bounded sequence to a convergent one.** -/
theorem p1pq_compact_strong {T : E →L[ℝ] F} (hT : IsCompactOperator T) {x : ℕ → E} {y : E}
    {R : ℝ} (hR : ∀ n, ‖x n‖ ≤ R)
    (h : ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (x n)) l (𝓝 (f y))) :
    Tendsto (fun n => T (x n)) l (𝓝 (T y)) := by
  obtain ⟨K, hK, hKs⟩ := hT.image_closedBall_subset_compact (𝕜₁ := ℝ) R
  obtain ⟨z, -, hz⟩ := p1pq_lim_of_mem (l := l) hK (f := fun n => T (x n)) fun n =>
    hKs ⟨x n, by simpa using hR n, rfl⟩
  have e : z = T y := by
    by_contra hne
    obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ (z - T y)
    have h1 := (g.continuous.tendsto z).comp hz
    have h2 := tendsto_nhds_unique h1 (h (g.comp T))
    rw [map_sub] at hg
    have h3 : (0 : ℝ) = ‖z - T y‖ := by
      rw [ContinuousLinearMap.comp_apply] at h2
      rw [h2, sub_self] at hg; exact hg
    exact hne (sub_eq_zero.1 (norm_eq_zero.1 h3.symm))
  rwa [← e]

end WL

/-! ## 2. The blocks -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} (A : SectionAtlas (E := E) X u)
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Weak limits in the block space.** -/
theorem p1pq_WL_blocks : P1pqWL l ((blocks A δ h0 hmono) 0) :=
  p1pq_WL_prod
    (p1pq_WL_pi fun _ => p1pq_WL_H 3 (Neck.δ_nonneg δ h0 hmono 0))
    (p1pq_WL_pi fun _ => p1pq_WL_prod p1pq_WL_real (p1pq_WL_H 3 (Neck.δ_nonneg δ h0 hmono 0)))

variable {A δ h0 hmono}

/-- The compact inclusion `H^{3,δ₀} → H^{2,0}`. -/
def p1pqI (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    H 3 (Neck.δ_nonneg δ h0 hmono 0) →L[ℝ] H 2 (le_refl (0 : ℝ)) :=
  inclH le_rfl (Neck.δ_nonneg δ h0 hmono 0) (Nat.le_succ 2) (Neck.δ_nonneg δ h0 hmono 0)

/-- **The blocks converge in `H^{2,0}`** for a weakly convergent bounded sequence. -/
theorem p1pq_blocks_strong (hδ0 : 0 < δ 0) {v : ℕ → (blocks A δ h0 hmono) 0}
    {w : (blocks A δ h0 hmono) 0} {R : ℝ} (hR : ∀ n, ‖v n‖ ≤ R)
    (h : ∀ f : (blocks A δ h0 hmono) 0 →L[ℝ] ℝ, Tendsto (fun n => f (v n)) l (𝓝 (f w))) :
    (∀ i k, Tendsto (fun n => ‖p1pqI δ h0 hmono (discBlock (v n) i k - discBlock w i k)‖) l
      (𝓝 0)) ∧
    ∀ j k, Tendsto (fun n => |(neckBlock (v n) j k).1 - (neckBlock w j k).1|) l (𝓝 0) ∧
      Tendsto (fun n => ‖p1pqI δ h0 hmono ((neckBlock (v n) j k).2 - (neckBlock w j k).2)‖) l
        (𝓝 0) := by
  have hI : IsCompactOperator (p1pqI δ h0 hmono) := isCompactOperator_inclH le_rfl _ hδ0
  have key : ∀ T : (blocks A δ h0 hmono) 0 →L[ℝ] H 3 (Neck.δ_nonneg δ h0 hmono 0),
      Tendsto (fun n => ‖p1pqI δ h0 hmono (T (v n) - T w)‖) l (𝓝 0) := fun T => by
    have h1 := p1pq_compact_strong (T := (p1pqI δ h0 hmono).comp T) (hI.comp_clm T) hR h
    have h2 := (h1.sub_const (((p1pqI δ h0 hmono).comp T) w)).norm
    rw [sub_self, norm_zero] at h2
    refine h2.congr fun n => ?_
    rw [map_sub]; rfl
  let pd : ∀ i k, (blocks A δ h0 hmono) 0 →L[ℝ] H 3 (Neck.δ_nonneg δ h0 hmono 0) := fun i k =>
    LinearMap.mkContinuous
      { toFun := fun v => discBlock v i k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 fun v => by
      rw [one_mul]; exact (norm_le_pi_norm (v.1) (i, k)).trans (norm_fst_le v)
  let pn : ∀ j k, (blocks A δ h0 hmono) 0 →L[ℝ] ℝ × H 3 (Neck.δ_nonneg δ h0 hmono 0) :=
    fun j k => LinearMap.mkContinuous
      { toFun := fun v => neckBlock v j k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 fun v => by
      rw [one_mul]; exact (norm_le_pi_norm (v.2) (j, k)).trans (norm_snd_le v)
  refine ⟨fun i k => key (pd i k), fun j k => ⟨?_, key ((ContinuousLinearMap.snd ℝ _ _).comp
    (pn j k))⟩⟩
  have h1 := h ((ContinuousLinearMap.fst ℝ _ _).comp (pn j k))
  have h2 := (h1.sub_const (((ContinuousLinearMap.fst ℝ _ _).comp (pn j k)) w)).abs
  rw [sub_self, abs_zero] at h2
  exact h2

end Blocks

end GWMemoir
