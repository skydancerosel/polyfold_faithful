import GWMemoir.General.ContractionFormBase
import GWMemoir.General.GluedLinearFamily

/-!
# The readings of a smooth section on the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 and §4.5: a smooth point `k` of the
sc-Banach space of sections belongs to `H^{3+m, δ_m}_c` for every `m`; on the necks all its derivatives are bounded by
`e^{-δ_n s}`, for every `n`.

* `contDiff_of_cylClass`: a function of all classes `(k, δ)` is smooth.
* **`uniSmooth_of_uniCyl`**: bounded families of smooth functions of all classes have the pointwise bounds
  `|∂^α F| ≤ C e^{-δ|s|}`.
* **`IsCentre.uniSmooth_neckPairRem`**: the remainders `b ((ψ ∘ u, Tψ k) - constant)` of a smooth section.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

section Cyl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {δ : ℝ}

/-- The differential from the partial derivatives. -/
lemma fderiv_eq_partials {F : ℝ × ℝ → V} (x : ℝ × ℝ) : fderiv ℝ F x =
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fderiv ℝ F x (1, 0)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fderiv ℝ F x (0, 1)) := by
  ext <;> simp

/-- **A function of all classes is smooth.** -/
theorem contDiff_of_cylClass {F : ℝ × ℝ → V} (hF : ∀ k, CylClass k δ F) : ContDiff ℝ ∞ F := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing F with
  | zero => exact contDiff_zero.2 (hF 0).cont
  | succ n ih =>
    refine (contDiff_succ_iff_fderiv (n := (n : WithTop ℕ∞))).2
      ⟨((hF 3).contDiff_one le_rfl).differentiable (by simp), fun h => absurd h (by simp), ?_⟩
    have h1 : ∀ k, CylClass k δ fun p => fderiv ℝ F p (1, 0) := fun k =>
      ((hF (k + 2 + 1)).fderiv_s (by omega)).mono (by omega) (hF 0).nonneg le_rfl
    have h2 : ∀ k, CylClass k δ fun p => fderiv ℝ F p (0, 1) := fun k =>
      ((hF (k + 2 + 1)).fderiv_t (by omega)).mono (by omega) (hF 0).nonneg le_rfl
    have e : fderiv ℝ F = fun x => (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fderiv ℝ F x (1, 0)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fderiv ℝ F x (0, 1)) :=
      funext fun x => fderiv_eq_partials x
    rw [e]
    exact (contDiff_const.smulRight (ih h1)).add (contDiff_const.smulRight (ih h2))

/-- **Pointwise bounds of all derivatives** of bounded families of all classes. -/
theorem uniSmooth_of_uniCyl {ι : Type*} {F : ι → ℝ × ℝ → V} (hδ : 0 ≤ δ) (hF : ∀ k, UniCyl k δ F) :
    UniSmooth (fun _ x => wt (-δ) x) F := by
  refine ⟨fun i => contDiff_of_cylClass fun k => (hF k).member i, fun i => ((hF 0).member i).per,
    fun n => ?_⟩
  have key : ∀ n (F : ι → ℝ × ℝ → V), (∀ k, UniCyl k δ F) →
      ∃ C, ∀ i x, ‖iteratedFDeriv ℝ n (F i) x‖ ≤ C * wt (-δ) x := by
    intro n
    induction n with
    | zero =>
      intro F hF
      obtain ⟨C, hC⟩ := (hF 2).exists_sup le_rfl hδ
      refine ⟨C, fun i x => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      have e : wt δ x * wt (-δ) x = 1 := by rw [wt, wt, ← Real.exp_add]; simp
      calc ‖F i x‖ = ‖F i x‖ * wt δ x * wt (-δ) x := by rw [mul_assoc, e, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hC i x) (wt_pos _ _).le
    | succ n ih =>
      intro F hF
      have hs : ∀ i, ContDiff ℝ ∞ (F i) := fun i => contDiff_of_cylClass fun k => (hF k).member i
      have h1 : ∀ k, UniCyl k δ fun i p => fderiv ℝ (F i) p (1, 0) := fun k =>
        ((hF (k + 2 + 1)).fderiv_s (by omega)).mono (by omega) hδ le_rfl
      have h2 : ∀ k, UniCyl k δ fun i p => fderiv ℝ (F i) p (0, 1) := fun k =>
        ((hF (k + 2 + 1)).fderiv_t (by omega)).mono (by omega) hδ le_rfl
      obtain ⟨C₁, hC₁⟩ := ih _ h1
      obtain ⟨C₂, hC₂⟩ := ih _ h2
      let S₁ : V →L[ℝ] ℝ × ℝ →L[ℝ] V :=
        ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) V (ContinuousLinearMap.fst ℝ ℝ ℝ)
      let S₂ : V →L[ℝ] ℝ × ℝ →L[ℝ] V :=
        ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) V (ContinuousLinearMap.snd ℝ ℝ ℝ)
      refine ⟨‖S₁‖ * C₁ + ‖S₂‖ * C₂, fun i x => ?_⟩
      have s1 : ∀ v, ContDiff ℝ ∞ fun p => fderiv ℝ (F i) p v := fun v =>
        ((hs i).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
      have e : fderiv ℝ (F i) = (fun x => S₁ (fderiv ℝ (F i) x (1, 0))) +
          fun x => S₂ (fderiv ℝ (F i) x (0, 1)) := funext fun x => fderiv_eq_partials x
      have hn : ∀ x : ℝ × ℝ, ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := fun _ => by exact_mod_cast le_top
      have h3 : iteratedFDeriv ℝ n (fderiv ℝ (F i)) x =
          iteratedFDeriv ℝ n (fun x => S₁ (fderiv ℝ (F i) x (1, 0))) x +
            iteratedFDeriv ℝ n (fun x => S₂ (fderiv ℝ (F i) x (0, 1))) x := by
        have h4 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n) (x := x)
          ((S₁.contDiff.comp (s1 (1, 0))).contDiffAt.of_le (hn x))
          ((S₂.contDiff.comp (s1 (0, 1))).contDiffAt.of_le (hn x))
        exact (congrArg (fun g => iteratedFDeriv ℝ n g x) e).trans h4
      rw [← norm_iteratedFDeriv_fderiv, h3, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (S₁.norm_iteratedFDeriv_comp_left ((s1 (1, 0)).contDiffAt (x := x)) (n := n) (hn x)).trans ?_
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC₁ i x) (norm_nonneg _)
      · refine (S₂.norm_iteratedFDeriv_comp_left ((s1 (0, 1)).contDiffAt (x := x)) (n := n) (hn x)).trans ?_
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC₂ i x) (norm_nonneg _)
  exact key n F hF

end Cyl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ}

open HolAtlas

/-- **The remainders of a smooth section on the necks**: all derivatives are bounded by `e^{-δ_n |s|}`. -/
theorem IsCentre.uniSmooth_neckPairRem (h : IsCentre A δ) {k : h.sections 0} (hk : k ∈ h.sections.smooth)
    (n : ℕ) : UniSmooth (fun (_ : nodalPts X) x => wt (-(δ n)) x)
      fun x => A.neckPairRem (h.sec k) x := by
  refine uniSmooth_of_uniCyl (h.nonneg n) fun j => ?_
  have key : ∀ x, CylClass j (δ n) (A.neckPairRem (h.sec k) x) := fun x => by
    refine ⟨(contDiff_neckPairRem h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec _) h.sep x).continuous,
      neckPairRem_periodic x, fun ℓ => ?_⟩
    obtain ⟨r, hr, hv⟩ := isScCyl_neckPairRem h (isScDomain_univ h.sections) (q := fun q => q)
      ((ScOperator.id h.sections).isScSmooth (isScDomain_univ _)) x ℓ
    let M := max j n
    obtain ⟨w, hw⟩ := (ScScale.mem_smooth_iff _).1 hk M
    obtain ⟨z, hz⟩ := (hr 0).mem_range M w (mem_univ _)
    have h1 := hv k (mem_univ _)
    have e : r k = (Neck.Zs δ h.pos.le h.mono 3).toBase M z := by rw [hz]; exact congrArg r hw.symm
    have e' : valCLM (3 + 0) (Neck.δ_nonneg δ h.pos.le h.mono 0) (r k) = H.val z :=
      (congrArg _ e).trans (Neck.val_toBase δ h.pos.le h.mono M z)
    have h2 : P1WiH (3 + M) (δ M) fun p => ℓ (A.neckPairRem (h.sec k) x p) :=
      ⟨h.nonneg M, z, by rw [← e']; exact h1⟩
    exact cylH_weight (h.nonneg n) (h.mono.monotone (le_max_right _ _)) (h2.mono (by omega))
  exact UniCyl.of_cover (κ := nodalPts X) (I := fun _ => Unit) (fun x _ => x) (fun x => ⟨x, (), rfl⟩)
    fun x => (key x).uni

end GWMemoir.General
