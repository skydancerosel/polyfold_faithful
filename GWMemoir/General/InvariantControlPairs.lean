import GWMemoir.General.Theorem112

/-!
# The invariants do not depend on the pair controlling compactness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, p. 9; *Polyfold and Fredholm Theory*
(Springer 2021), Theorem 16.6.6, p. 739.

Theorem 16.6.6 compares the integrals over the solution sets of perturbations which are controlled by one pair `(n, U)`
controlling compactness.  If `(n₁, U₁)` and `(n₂, U₂)` control compactness, so does `(n₁ + n₂, U₁ ∩ U₂)`, and a perturbation
controlled by this pair is controlled by both given pairs.  Hence the integrals of closed forms agree for all pairs, and an
oriented sc-Fredholm section with compact solution set defines one functional on closed forms.

## Main results

* **`isAuxNorm_add`**: the sum of two auxiliary norms is an auxiliary norm.
* **`controlsCompactness_add_inter`**: `(n₁ + n₂, U₁ ∩ U₂)` controls compactness; `isControlledBy_left`,
  `isControlledBy_right`.
* **`integral_eq_of_control_pairs`**, **`count_eq_of_control_pairs`**: the integrals of a closed form over the solution sets
  of perturbations admissible for two pairs agree, for positive index and for index `0`.
* **`existsUnique_invariant`**: for index `k + 1` there is exactly one linear functional `Ψ` on the closed forms with
  `Ψ(τ) = ∫ ev^*τ` for all pairs controlling compactness and all admissible perturbations with the inherited orientation; it
  vanishes on exact forms.  **`existsUnique_invariant_zero`**: the same for index `0` and the weighted signed count.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization

noncomputable section

namespace GWMemoir.General

universe u

/-! ## 1. Sums of auxiliary norms -/

section AuxNorm

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [TopologicalSpace Y] [T2Space Y]
  [ParacompactSpace Y] {PX : MPolyfold X} {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-- The sum of two auxiliary norms of a strong bundle is an auxiliary norm. -/
theorem strongBundle_isAuxNorm_add {N₁ N₂ : B.One → ℝ} (h₁ : B.IsAuxNorm N₁) (h₂ : B.IsAuxNorm N₂) :
    B.IsAuxNorm fun w => N₁ w + N₂ w where
  continuous := h₁.continuous.add h₂.continuous
  fiber x := by
    refine ⟨fun v hv => (h₁.fiber x).eq_zero v ?_, fun t v => ?_, fun v w => ?_, fun u hu => ?_⟩
    · have a := (h₁.fiber x).nonneg v
      have b := (h₂.fiber x).nonneg v
      linarith
    · change N₁ _ + N₂ _ = _
      rw [(h₁.fiber x).smul, (h₂.fiber x).smul, mul_add]
    · have a := (h₁.fiber x).add_le v w
      have b := (h₂.fiber x).add_le v w
      change N₁ _ + N₂ _ ≤ (N₁ _ + N₂ _) + (N₁ _ + N₂ _)
      linarith
    · obtain ⟨v, hv⟩ := (h₁.fiber x).complete u fun ε hε => by
        obtain ⟨n, hn⟩ := hu ε hε
        exact ⟨n, fun m hm k hk => lt_of_le_of_lt (le_add_of_nonneg_right ((h₂.fiber x).nonneg _)) (hn m hm k hk)⟩
      refine ⟨v, ?_⟩
      have h0 : Tendsto (fun k => B.toOne (u k - v)) atTop (𝓝 (B.zeroOne x)) :=
        h₁.tendsto_zeroOne _ x (by simp only [B.proj_oneVal_toOne]; exact tendsto_const_nhds) hv
      have h2 : Tendsto (fun k => N₂ (B.toOne (u k - v))) atTop (𝓝 0) := by
        have := (h₂.continuous.tendsto (B.zeroOne x)).comp h0
        rwa [(h₂.fiber x).map_zero] at this
      simpa only [add_zero] using hv.add h2
  tendsto_zeroOne w x hx hw := h₁.tendsto_zeroOne w x hx (squeeze_zero (fun k => (h₁.fiber _).nonneg (B.ofOne (w k)))
    (fun k => le_add_of_nonneg_right ((h₂.fiber _).nonneg (B.ofOne (w k)))) hw)

end AuxNorm

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z} {c : StrongPolyfoldBundle p}

/-- **The sum of two auxiliary norms is an auxiliary norm.** -/
theorem isAuxNorm_add {n₁ n₂ : Y → ℝ} (h₁ : c.IsAuxNorm n₁) (h₂ : c.IsAuxNorm n₂) : c.IsAuxNorm fun y => n₁ y + n₂ y :=
  fun S hS => ⟨strongBundle_isAuxNorm_add (h₁ S hS).isAuxNorm (h₂ S hS).isAuxNorm, fun h k φ hk e => by
    have a := (h₁ S hS).map_μ h k φ hk e
    have b := (h₂ S hS).map_μ h k φ hk e
    change S.normOf n₁ h + S.normOf n₂ h = S.normOf n₁ k + S.normOf n₂ k
    rw [a, b]⟩

/-! ## 2. Pairs controlling compactness -/

section Pairs

variable {n₁ n₂ : Y → ℝ} {U₁ U₂ : Set Z}

/-- **If `(n₁, U₁)` and `(n₂, U₂)` control compactness, so does `(n₁ + n₂, U₁ ∩ U₂)`.** -/
theorem controlsCompactness_add_inter {s : ScSection c} (h₁ : s.ControlsCompactness n₁ U₁) (h₂ : s.ControlsCompactness n₂ U₂) :
    s.ControlsCompactness (fun y => n₁ y + n₂ y) (U₁ ∩ U₂) := by
  refine ⟨isAuxNorm_add h₁.1 h₂.1, h₁.2.1.inter h₂.2.1, subset_inter h₁.2.2.1 h₂.2.2.1,
    h₁.2.2.2.of_isClosed_subset isClosed_closure (closure_mono ?_)⟩
  rintro z ⟨hz, hy, hn⟩
  exact ⟨hz.1, hy, (le_add_of_nonneg_right (h₂.1.nonneg hy)).trans hn⟩

private lemma isControlledBy_of_le {t : ScPlusMultisection c} {n n' : Y → ℝ} {U U' : Set Z} (h : t.IsControlledBy n U)
    (hn : ∀ y, c.normY n' y ≤ c.normY n y) (hU : U ⊆ U') : t.IsControlledBy n' U' := by
  refine ⟨fun z => ?_, h.2.trans hU⟩
  obtain ⟨y, hy, e⟩ := (t.isGreatest_normLam n' z).1
  rw [← e]
  exact ((hn y).trans ((t.isGreatest_normLam n z).2 ⟨y, hy, rfl⟩)).trans (h.1 z)

theorem isControlledBy_left {t : ScPlusMultisection c} (h₂ : c.IsAuxNorm n₂)
    (h : t.IsControlledBy (fun y => n₁ y + n₂ y) (U₁ ∩ U₂)) : t.IsControlledBy n₁ U₁ :=
  isControlledBy_of_le h (fun y => by
    unfold normY
    split_ifs with hy
    · exact le_add_of_nonneg_right (h₂.nonneg hy)
    · exact le_rfl) inter_subset_left

theorem isControlledBy_right {t : ScPlusMultisection c} (h₁ : c.IsAuxNorm n₁)
    (h : t.IsControlledBy (fun y => n₁ y + n₂ y) (U₁ ∩ U₂)) : t.IsControlledBy n₂ U₂ :=
  isControlledBy_of_le h (fun y => by
    unfold normY
    split_ifs with hy
    · exact le_add_of_nonneg_left (h₁.nonneg hy)
    · exact le_rfl) inter_subset_right

end Pairs

/-! ## 3. The invariant for positive index -/

section Positive

variable {s : FredholmSection c} {k : ℕ} {o : OrientationRep s}

/-- **The integrals of a closed form over the solution sets of admissible perturbations agree, also for perturbations
controlled by different pairs.** -/
theorem integral_eq_of_control_pairs (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (hcs : s.1.HasCompactSolutionSet) (H : CanonicalInput_all o (k + 1)) {n₁ n₂ : Y → ℝ} {U₁ U₂ : Set Z}
    (h₁ : s.1.ControlsCompactness n₁ U₁) (h₂ : s.1.ControlsCompactness n₂ U₂) {P₁ P₂ : OrientedPerturbation s.1 k}
    (a₁ : P₁.IsAdmissible n₁ U₁) (i₁ : IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P₁)
    (a₂ : P₂.IsAdmissible n₂ U₂) (i₂ : IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P₂)
    {τ : ScForm c.polyfold (k + 1)} (hτ : ScForm.d τ = 0) : P₁.integral τ = P₂.integral τ := by
  have h := controlsCompactness_add_inter h₁ h₂
  obtain ⟨⟨P, a, i⟩, -⟩ := theorem_16_6_6_canonical_wellDefined_all hbump hbd hcs h.1 h.2.1 h H
  have e₁ := ((theorem_16_6_6_canonical_wellDefined_all hbump hbd hcs h₁.1 h₁.2.1 h₁ H).2 P₁ P a₁ i₁
    ⟨isControlledBy_left h₂.1 a.1, a.2⟩ i τ hτ).1
  have e₂ := ((theorem_16_6_6_canonical_wellDefined_all hbump hbd hcs h₂.1 h₂.2.1 h₂ H).2 P₂ P a₂ i₂
    ⟨isControlledBy_right h₁.1 a.1, a.2⟩ i τ hτ).1
  exact e₁.trans e₂.symm

variable {W' : Type u} [TopologicalSpace W'] {d : PolyfoldClass W'}

/-- **The invariant of an oriented sc-Fredholm section of index `k + 1`** (Theorem 16.6.6 for all pairs controlling
compactness).  There is exactly one linear functional `Ψ` on the closed `(k + 1)`-forms of the target of `ev` with
`Ψ(τ) = ∫ ev^*τ` over the solution sets of all perturbations with the inherited orientation which are admissible for some pair
controlling compactness, and `Ψ` vanishes on the exact forms. -/
theorem existsUnique_invariant (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (hcs : s.1.HasCompactSolutionSet) (H : CanonicalInput_all o (k + 1)) (ev : ScMap c.polyfold d) :
    ∃! Ψ : LinearMap.ker (ScForm.d (c := d) (k := k + 1)) →ₗ[ℝ] ℝ,
      (∀ (n : Y → ℝ) (U : Set Z), s.1.ControlsCompactness n U → ∀ P : OrientedPerturbation s.1 k, P.IsAdmissible n U →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P →
        ∀ τ, P.integral (ScMap.pullback ev (k + 1) τ.1) = Ψ τ) ∧
      ∀ τ, τ.1 ∈ LinearMap.range (ScForm.d (c := d) (k := k)) → Ψ τ = 0 := by
  obtain ⟨n, U, hc, ⟨P, hP⟩, hind⟩ := invariant_wellDefined hbump hbd hcs H ev
  obtain ⟨Ψ, ⟨h1, h2⟩, h3⟩ := existsUnique_integral_functional ev
    ((fun P => P.toCompactOrientedSuborbifold) '' {P : OrientedPerturbation s.1 k | P.IsAdmissible n U ∧
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P}) ⟨_, P, hP, rfl⟩ (by
        rintro _ ⟨P₀, hP₀, rfl⟩ _ ⟨P₁, hP₁, rfl⟩ τ hτ η
        exact hind P₀ P₁ hP₀.1 hP₀.2 hP₁.1 hP₁.2 τ hτ η)
  refine ⟨Ψ, ⟨fun n' U' hc' P' a' i' τ => ?_, h2⟩, fun Ψ' h' => h3 Ψ' ⟨?_, h'.2⟩⟩
  · exact (integral_eq_of_control_pairs hbump hbd hcs H hc' hc a' i' hP.1 hP.2 (d_pullback_eq_zero ev τ.2)).trans
      (h1 _ ⟨P, hP, rfl⟩ τ)
  · rintro _ ⟨P₀, hP₀, rfl⟩ τ
    exact h'.1 n U hc P₀ hP₀.1 hP₀.2 τ

end Positive

/-! ## 4. The invariant for index `0` -/

section Zero

/-- The weighted signed count is additive. -/
theorem count_add_form {e : PolyfoldClass Z} (P : PointSuborbifold e) (τ σ : ScForm e 0) :
    P.count (τ + σ) = P.count τ + P.count σ := by
  obtain ⟨a, ha⟩ := Quotient.exists_rep P.θ
  rw [← ScForm.mk_toStructure a.p a.mem τ, ← ScForm.mk_toStructure a.p a.mem σ, ← ScForm.mk_add,
    PointSuborbifold.count_mk_rep P a ha, PointSuborbifold.count_mk_rep P a ha, PointSuborbifold.count_mk_rep P a ha]
  exact EP.pointBranchedIntegral_add _ _ _ _ _ _ _

/-- The weighted signed count is homogeneous. -/
theorem count_smul_form {e : PolyfoldClass Z} (P : PointSuborbifold e) (r : ℝ) (τ : ScForm e 0) :
    P.count (r • τ) = r * P.count τ := by
  obtain ⟨a, ha⟩ := Quotient.exists_rep P.θ
  rw [← ScForm.mk_toStructure a.p a.mem τ, ← ScForm.mk_smul, PointSuborbifold.count_mk_rep P a ha,
    PointSuborbifold.count_mk_rep P a ha]
  simp only [EP.pointBranchedIntegral, EP.branchedIntegralDimZero, EpGroupoid.branchedIntegral, map_smul]
  rfl

variable {s : FredholmSection c} {o : OrientationRep s}

/-- **The weighted signed counts of a closed `0`-form over the solution sets of admissible perturbations agree, also for
perturbations controlled by different pairs.** -/
theorem count_eq_of_control_pairs (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (hcs : s.1.HasCompactSolutionSet) (H : CanonicalInput_all o 0) {n₁ n₂ : Y → ℝ} {U₁ U₂ : Set Z}
    (h₁ : s.1.ControlsCompactness n₁ U₁) (h₂ : s.1.ControlsCompactness n₂ U₂) {P₁ P₂ : PointOrientedPerturbation s.1}
    (a₁ : P₁.IsAdmissible n₁ U₁) (i₁ : IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) o P₁)
    (a₂ : P₂.IsAdmissible n₂ U₂) (i₂ : IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) o P₂)
    {τ : ScForm c.polyfold 0} (hτ : ScForm.d τ = 0) : P₁.count τ = P₂.count τ := by
  have h := controlsCompactness_add_inter h₁ h₂
  obtain ⟨⟨P, a, i⟩, -⟩ := theorem_16_6_6_index_zero_wellDefined_all hbump hbd hcs h.1 h.2.1 h H
  have e₁ := ((theorem_16_6_6_index_zero_wellDefined_all hbump hbd hcs h₁.1 h₁.2.1 h₁ H).2 P₁ P a₁ i₁
    ⟨isControlledBy_left h₂.1 a.1, a.2⟩ i τ hτ).1
  have e₂ := ((theorem_16_6_6_index_zero_wellDefined_all hbump hbd hcs h₂.1 h₂.2.1 h₂ H).2 P₂ P a₂ i₂
    ⟨isControlledBy_right h₁.1 a.1, a.2⟩ i τ hτ).1
  exact e₁.trans e₂.symm

variable {W' : Type u} [TopologicalSpace W'] {d : PolyfoldClass W'}

/-- **The invariant of an oriented sc-Fredholm section of index `0`**: there is exactly one linear functional `Ψ` on the closed
`0`-forms of the target of `ev` whose values are the weighted signed counts of `ev^*τ` over the solution sets of all admissible
perturbations with the inherited signs, for all pairs controlling compactness. -/
theorem existsUnique_invariant_zero (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (hcs : s.1.HasCompactSolutionSet) (H : CanonicalInput_all o 0) (ev : ScMap c.polyfold d) :
    ∃! Ψ : LinearMap.ker (ScForm.d (c := d) (k := 0)) →ₗ[ℝ] ℝ,
      ∀ (n : Y → ℝ) (U : Set Z), s.1.ControlsCompactness n U → ∀ P : PointOrientedPerturbation s.1, P.IsAdmissible n U →
        IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) o P →
        ∀ τ, P.count (ScMap.pullback ev 0 τ.1) = Ψ τ := by
  obtain ⟨n, U, hc, ⟨P, hP⟩, -⟩ := invariant_wellDefined_index_zero hbump hbd hcs H ev
  let Ψ : LinearMap.ker (ScForm.d (c := d) (k := 0)) →ₗ[ℝ] ℝ :=
    { toFun := fun τ => P.count (ScMap.pullback ev 0 τ.1)
      map_add' := fun τ σ => by rw [Submodule.coe_add, map_add, count_add_form]
      map_smul' := fun r τ => by rw [Submodule.coe_smul, map_smul, count_smul_form, RingHom.id_apply, smul_eq_mul] }
  exact ⟨Ψ, fun n' U' hc' P' a' i' τ =>
    count_eq_of_control_pairs hbump hbd hcs H hc' hc a' i' hP.1 hP.2 (d_pullback_eq_zero ev τ.2),
    fun Ψ' h' => LinearMap.ext fun τ => (h' n U hc P hP.1 hP.2 τ).symm⟩

end Zero

end GWMemoir.General
