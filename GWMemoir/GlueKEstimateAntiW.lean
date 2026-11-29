import GWMemoir.GlueKEstimateAnti
import GWMemoir.GluingUniformEst

/-!
# The anti-gluing of a form, centred at `R/2`, is `O(e^{-δR/2})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.14 (p. 108)
and the proof of Proposition 5.5 (pp. 152–160).

For `ξ = (ξ⁺, ξ⁻)` on the node pair, `⊖̂_a(ξ) = -(1 - β_a) ξ⁺ + β_a τξ⁻` lives where the weight
`e^{d max(s, R - s)} = e^{dR/2} e^{d|s - R/2|}` of (4.8) is controlled by `e^{d|s|}` on the support
of `ξ⁺` and by `e^{d|s - R|}` on that of `τξ⁻` (`guBP`, `guBN`).  Translating by `R/2`
(`guSum_shH_centre`):
`‖⊖̂_a(ξ)(· + R/2)‖_{k,d} ≤ K e^{-dR/2} (‖ξ⁺‖_{k,d} + ‖ξ⁻‖_{k,d})`, `K` independent of `R ≥ 2`
(`norm_antiShift_le`, and `glKE_glAnti_shift` on the fibre blocks).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.Neck

section Centre

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- **Translation by `R/2` turns the weight `e^{d max(s, R-s)}` into `e^{dR/2} e^{d|s|}`.** -/
lemma guSum_shH_centre (hd0 : 0 ≤ d) (R θ : ℝ) (w : H k hd) :
    guSum (guE d) (shH (-(R / 2)) θ w) ≤
      ENNReal.ofReal (Real.exp (-(d * R / 2))) * guSum (guC d R) w := by
  have hω : Measurable fun s => Real.exp (-(d * R / 2)) * guC d R s :=
    (measurable_guC d R).const_mul _
  refine (guSum_shH hω (fun s => ?_) θ w).trans ?_
  · rw [abs_of_pos (guE_pos d s), abs_of_pos (by have := guC_pos d R (s - -(R / 2)); positivity),
      guE, guC, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := le_max_left (s - -(R / 2)) (R - (s - -(R / 2)))
    have h2 := le_max_right (s - -(R / 2)) (R - (s - -(R / 2)))
    rcases abs_cases s with ⟨hs, _⟩ | ⟨hs, _⟩
    · rw [hs]
      have := mul_le_mul_of_nonneg_left h1 hd0
      linarith
    · rw [hs]
      have := mul_le_mul_of_nonneg_left h2 hd0
      linarith
  · unfold guSum
    simp_rw [guDv_const_mul (Real.exp_pos _).le]
    rw [Finset.mul_sum]

/-- **The anti-gluing, centred at `R/2`**: for `R ≥ 2`,
`‖(-(1 - β_a) u + β_a τu')(· + R/2)‖_{k,d} ≤ K e^{-dR/2} (‖u‖_{k,d} + ‖u'‖_{k,d})`. -/
lemma norm_antiShift_le {β : ℝ → ℝ} (hβ : IsCutoff β) (hd0 : 0 ≤ d) :
    ∃ K, 0 ≤ K ∧ ∀ R, 2 ≤ R → ∀ ϑ (u u' : H k hd),
      ‖shH (-(R / 2)) 0 (mulHL _ (m5 hβ R k) u + mulHL _ (m1 hβ R k) (shH R ϑ u'))‖ ≤
        K * Real.exp (-(d * R / 2)) * (‖u‖ + ‖u'‖) := by
  obtain ⟨K1, hK1, h1⟩ := guBP (k := k) (hd' := hd) hβ hd0
  obtain ⟨K2, hK2, h2⟩ := guBN (k := k) (hd' := hd) hβ hd0
  set N : ℝ := (Fintype.card (CylinderSobolev.idx k) : ℝ)
  refine ⟨(K1 + K2) * N, by positivity, fun R hR ϑ u u' => ?_⟩
  set e := Real.exp (-(d * R / 2))
  have he : 0 ≤ e := (Real.exp_pos _).le
  set w := mulHL _ (m5 hβ R k) u + mulHL _ (m1 hβ R k) (shH R ϑ u')
  have hN : (Fintype.card (CylinderSobolev.idx k) : ℝ≥0∞) = ENNReal.ofReal N := (ENNReal.ofReal_natCast _).symm
  have key : ENNReal.ofReal ‖shH (-(R / 2)) 0 w‖ ≤
      ENNReal.ofReal (e * (K1 * (N * ‖u‖) + K2 * (N * ‖u'‖))) := by
    calc ENNReal.ofReal ‖shH (-(R / 2)) 0 w‖ ≤ guSum (guE d) (shH (-(R / 2)) 0 w) :=
          ofReal_norm_le_guSum _
      _ ≤ ENNReal.ofReal e * guSum (guC d R) w := guSum_shH_centre hd0 R 0 w
      _ ≤ ENNReal.ofReal e * (guSum (guC d R) (mulHL _ (m5 hβ R k) u) +
            guSum (guC d R) (mulHL _ (m1 hβ R k) (shH R ϑ u'))) := by
          gcongr; exact guSum_add (measurable_guC d R) _ _
      _ ≤ ENNReal.ofReal e * (ENNReal.ofReal K1 * guSum (guE d) u +
            ENNReal.ofReal K2 * guSum (guE d) u') := by
          gcongr
          · exact h1 R hR u
          · exact h2 R hR ϑ u'
      _ ≤ ENNReal.ofReal e * (ENNReal.ofReal K1 * (ENNReal.ofReal N * ENNReal.ofReal ‖u‖) +
            ENNReal.ofReal K2 * (ENNReal.ofReal N * ENNReal.ofReal ‖u'‖)) := by
          rw [← hN]
          gcongr
          · exact guSum_guE_le u
          · exact guSum_guE_le u'
      _ = ENNReal.ofReal (e * (K1 * (N * ‖u‖) + K2 * (N * ‖u'‖))) := by
          have hN0 : 0 ≤ N := Nat.cast_nonneg _
          rw [← ENNReal.ofReal_mul hN0, ← ENNReal.ofReal_mul hN0, ← ENNReal.ofReal_mul hK1,
            ← ENNReal.ofReal_mul hK2, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul he]
  have hb := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key
  have hu := norm_nonneg u
  have hu' := norm_nonneg u'
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  calc ‖shH (-(R / 2)) 0 w‖ ≤ e * (K1 * (N * ‖u‖) + K2 * (N * ‖u'‖)) := hb
    _ ≤ (K1 + K2) * N * e * (‖u‖ + ‖u'‖) := by
        have : 0 ≤ e * N := mul_nonneg he hN0
        nlinarith [mul_nonneg this (mul_nonneg hK1 hu'), mul_nonneg this (mul_nonneg hK2 hu)]

end Centre

end GWMemoir.Neck

namespace GWMemoir

open Neck (βa IsCutoff shH mulHL reflH)

section AntiForm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (jx jy : Fin A.nn) (n : ℕ)

/-- `τξ⁻ = τ(-G_{jy}(s₀ - s, -t))`: the factor depending on `R` is the translation `τ`. -/
lemma glN_eq_shH (R ϑ : ℝ) (k : Fin (Module.finrank ℝ E)) (Y : (fibreBlocks A δ h0 hmono) n) :
    glN δ h0 hmono R ϑ jy n k Y =
      shH R ϑ (-reflH (A.s0 jy) 0 (glFibNeck δ h0 hmono n (jy, k) Y)) := by
  rw [map_neg, Neck.shH_comp_reflH, zero_add, add_comm (A.s0 _) R]; rfl

/-- **The anti-gluing of a form, centred at `R/2`** (Memoir Proposition 4.14, p. 108): there is
`C` with `‖⊖̂_a(Y)(· + R/2)‖_{2+n,δ_n} ≤ C e^{-δ_n R/2} ‖Y‖` for all `R ≥ 2`, `ϑ`, `k` and
`Y` on level `n`. -/
theorem glKE_glAnti_shift : ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → ∀ ϑ (k : Fin (Module.finrank ℝ E))
    (Y : (fibreBlocks A δ h0 hmono) n),
      ‖shH (-(R / 2)) 0 (glAnti δ h0 hmono hβ R ϑ jx jy n k Y)‖ ≤
        C * Real.exp (-(δ n * R / 2)) * ‖Y‖ := by
  obtain ⟨K, hK, hb⟩ := Neck.norm_antiShift_le (k := 2 + n) (hd := Neck.δ_nonneg δ h0 hmono n) hβ
    (Neck.δ_nonneg δ h0 hmono n)
  set P0 := fun k : Fin (Module.finrank ℝ E) => glP δ h0 hmono jx n k
  set N0 := fun k : Fin (Module.finrank ℝ E) =>
    -((reflH (A.s0 jy) 0).comp (glFibNeck δ h0 hmono n (jy, k)))
  set M := ∑ k, (‖P0 k‖ + ‖N0 k‖)
  have hM : ∀ k, ‖P0 k‖ + ‖N0 k‖ ≤ M := fun k =>
    Finset.single_le_sum (f := fun k => ‖P0 k‖ + ‖N0 k‖) (fun _ _ => by positivity)
      (Finset.mem_univ k)
  refine ⟨K * M, mul_nonneg hK (Finset.sum_nonneg fun _ _ => by positivity),
    fun R hR ϑ k Y => ?_⟩
  have e : glAnti δ h0 hmono hβ R ϑ jx jy n k Y =
      mulHL _ (Neck.m5 hβ R (2 + n)) (P0 k Y) +
        mulHL _ (Neck.m1 hβ R (2 + n)) (shH R ϑ (N0 k Y)) := by
    change mulHL _ (Neck.m5 hβ R (2 + n)) (glP δ h0 hmono jx n k Y) +
      mulHL _ (Neck.m1 hβ R (2 + n)) (glN δ h0 hmono R ϑ jy n k Y) = _
    rw [glN_eq_shH]; rfl
  rw [e]
  refine (hb R hR ϑ _ _).trans ?_
  have h1 : ‖P0 k Y‖ + ‖N0 k Y‖ ≤ M * ‖Y‖ := by
    have := (P0 k).le_opNorm Y
    have := (N0 k).le_opNorm Y
    have := hM k
    nlinarith [norm_nonneg Y]
  have hE := (Real.exp_pos (-(δ n * R / 2))).le
  calc K * Real.exp (-(δ n * R / 2)) * (‖P0 k Y‖ + ‖N0 k Y‖)
      ≤ K * Real.exp (-(δ n * R / 2)) * (M * ‖Y‖) := by gcongr
    _ = K * M * Real.exp (-(δ n * R / 2)) * ‖Y‖ := by ring

end AntiForm

end GWMemoir
