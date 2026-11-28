import GWMemoir.GlueProp423Lin

/-!
# The compactness of a family `S_a ∘ (D + K_a)` at a limit parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, bullet (3) of
Proposition 4.23 (p. 118), proof of the nodal case (pp. 129–133), for a family
`T_a = S_a ∘ (D + K_a)` with `D` sc-Fredholm, `S_a` sc-isomorphisms of `F` and `K_a` sc⁺.

* `exists_subseq_of_isScFredholm`: for `D` sc-Fredholm, `D h_j = y_j + z_j` with `h_j` bounded in
  `E_m`, `y_j → 0` in `F_m`, `z_j` bounded in `F_{m+1}`, the `h_j` have a convergent subsequence
  in `E_m` (the compact inclusion `F_{m+1} → F_m` and the Fredholm property of `D_m`).
* `exists_subseq_of_bounds`: the same for `S_j ∘ (D + K_j)`, given bounds on `S_j⁻¹` on the levels
  `m` and `m + 1` and on `K_j : E_m → F_{m+1}`.
* `eventually_opNorm_le_of_continuousAt`: a family of bounded operators `g_x` whose evaluation
  `(x, y) ↦ g_x y` is continuous at `(x₀, 0)` is bounded near `x₀`.
* `exists_subseq_of_shift`: a convergent subsequence of a tail is one of the sequence.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace GWMemoir

open Polyfold

variable {E F : ScBanach}

/-- **The compactness property of an sc-Fredholm operator on level `m`.** -/
theorem exists_subseq_of_isScFredholm {D : ScOperator E F} (hD : IsScFredholm D) {m : ℕ}
    {h : ℕ → E m} {y : ℕ → F m} {z : ℕ → F (m + 1)} (hhb : ∃ M : ℝ, ∀ j, ‖h j‖ ≤ M)
    (hDh : ∀ j, D m (h j) = y j + F.incl m (z j)) (hy : Tendsto y atTop (𝓝 0))
    (hz : ∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) :
    ∃ (h₀ : E m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  obtain ⟨s⟩ := hD
  obtain ⟨M, hM⟩ := hz
  obtain ⟨Kc, hKc, hsub⟩ :=
    (F.incl_isCompactOperator m).image_closedBall_subset_compact (f := (F.incl m).toLinearMap) M
  have hmem : ∀ j, F.incl m (z j) ∈ Kc := fun j =>
    hsub ⟨z j, by rw [Metric.mem_closedBall, dist_zero_right]; exact hM j, rfl⟩
  obtain ⟨c, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmem
  have hc : Tendsto (fun j => D m ((h ∘ φ) j)) atTop (𝓝 (0 + c)) := by
    simp only [Function.comp_apply, hDh]
    exact (hy.comp hφ.tendsto_atTop).add hlim
  obtain ⟨Mh, hMh⟩ := hhb
  obtain ⟨h₀, ψ, hψ, hlim'⟩ :=
    exists_tendsto_subseq_of_isFredholm (s.isFredholm m) ⟨Mh, fun j => hMh (φ j)⟩ hc
  exact ⟨h₀, φ ∘ ψ, hφ.comp hψ, hlim'⟩

/-- **The compactness property of `S_j ∘ (D + K_j)`** on level `m`, given bounds on `S_j⁻¹` on the
levels `m`, `m + 1` and on `K_j : E_m → F_{m+1}`: `D h_j = S_j⁻¹ y_j + (S_j⁻¹ z_j - K_j h_j)`. -/
theorem exists_subseq_of_bounds {D : ScOperator E F} (hD : IsScFredholm D) {m : ℕ}
    (S : ℕ → ScIso F F) (K : ℕ → ScPlus E F) {C : ℝ}
    (hS0 : ∀ j, ‖((S j m).symm : F m →L[ℝ] F m)‖ ≤ C)
    (hS1 : ∀ j, ‖((S j (m + 1)).symm : F (m + 1) →L[ℝ] F (m + 1))‖ ≤ C)
    (hK : ∀ j, ‖K j m‖ ≤ C)
    {h : ℕ → E m} {y : ℕ → F m} {z : ℕ → F (m + 1)} (hhb : ∃ M : ℝ, ∀ j, ‖h j‖ ≤ M)
    (hDh : ∀ j, (S j).toScOperator.comp (D + (K j).toScOperator) m (h j) = y j + F.incl m (z j))
    (hy : Tendsto y atTop (𝓝 0)) (hz : ∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) :
    ∃ (h₀ : E m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  obtain ⟨Mh, hMh⟩ := hhb
  obtain ⟨Mz, hMz⟩ := hz
  refine exists_subseq_of_isScFredholm hD ⟨Mh, hMh⟩ (y := fun j => (S j m).symm (y j))
    (z := fun j => (S j (m + 1)).symm (z j) - K j m (h j)) (fun j => ?_) ?_ ⟨C * Mz + C * Mh, fun j => ?_⟩
  · have e := congrArg (S j m).symm (hDh j)
    rw [ScOperator.comp_apply, ScIso.toScOperator_apply, ContinuousLinearEquiv.symm_apply_apply,
      ScOperator.add_apply, ScPlus.toScOperator_apply, map_add] at e
    have hi : (S j m).symm (F.incl m (z j)) = F.incl m ((S j (m + 1)).symm (z j)) :=
      ((S j).symm.incl_comm m (z j)).symm
    rw [map_sub]
    rw [hi] at e
    rw [← sub_eq_iff_eq_add.2 e.symm]
    abel
  · refine squeeze_zero_norm (fun j => ?_) ((hy.norm.const_mul C).trans (by simp))
    · exact (ContinuousLinearMap.le_opNorm_of_le _ le_rfl).trans
        (mul_le_mul_of_nonneg_right (hS0 j) (norm_nonneg _))
  · have hC : 0 ≤ C := (norm_nonneg _).trans (hK j)
    calc ‖(S j (m + 1)).symm (z j) - K j m (h j)‖
        ≤ ‖(S j (m + 1)).symm (z j)‖ + ‖K j m (h j)‖ := norm_sub_le _ _
      _ ≤ C * ‖z j‖ + C * ‖h j‖ := by
          gcongr
          · exact (ContinuousLinearMap.le_opNorm _ (z j)).trans
              (mul_le_mul_of_nonneg_right (hS1 j) (norm_nonneg _))
          · exact ((K j m).le_opNorm (h j)).trans
              (mul_le_mul_of_nonneg_right (hK j) (norm_nonneg _))
      _ ≤ C * Mz + C * Mh := by gcongr <;> simp_all

/-- **A family of bounded operators with jointly continuous evaluation is locally bounded.** -/
theorem eventually_opNorm_le_of_continuousAt {X Y Z : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (g : X → Y →L[ℝ] Z) {x₀ : X} (hg : ContinuousAt (fun p : X × Y => g p.1 p.2) (x₀, 0)) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ x in 𝓝 x₀, ‖g x‖ ≤ C := by
  have hev : ∀ᶠ p in 𝓝 (x₀, (0 : Y)), ‖g p.1 p.2‖ < 1 := by
    have := hg.eventually (Metric.ball_mem_nhds _ one_pos)
    simp only [map_zero, dist_zero_right] at this
    exact this
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hpp⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  refine ⟨2 / ε, by positivity, hpa.mono fun x hx => ?_⟩
  refine ContinuousLinearMap.opNorm_le_of_shell hε (by positivity) (c := (2 : ℝ))
    (by norm_num) fun v hv1 hv2 => ?_
  have h1 : ‖g x v‖ < 1 := hpp hx (hball v (by rwa [Metric.mem_ball, dist_zero_right]))
  have h2 : 1 ≤ 2 / ε * ‖v‖ := by
    rw [Real.norm_two] at hv1
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith
  linarith

/-- **A convergent subsequence of a tail** `j ↦ h (j + N)` is a convergent subsequence of `h`. -/
theorem exists_subseq_of_shift {X : Type*} [TopologicalSpace X] {h : ℕ → X} (N : ℕ)
    (H : ∃ (h₀ : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto ((fun j => h (j + N)) ∘ φ) atTop (𝓝 h₀)) :
    ∃ (h₀ : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  obtain ⟨h₀, φ, hφ, hlim⟩ := H
  exact ⟨h₀, fun j => φ j + N, fun a b hab => Nat.add_lt_add_right (hφ hab) N, hlim⟩

end GWMemoir
