import GWMemoir.GlueCut

/-!
# The cut-off gluing on the `y` half, in the `y`-centred weight

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, proof of Prop 4.12,
(5.61)–(5.63) (pp. 165–166), the mirror of `GWMemoir.GlueCut`.

On the `y` half `s ≥ R/2 - 1` the memoir uses the `y`-centred weight `e^{δ|R - s|}`.  We read a
function on the `y` half through the reflection `u ↦ u(R - s, ϑ - t)` (`reflH R ϑ`), which turns
the `y`-centred weight into the weight `e^{δ|s|}` of `H^{k,δ}(ℝ × S¹)`.

## Reading

1. **Multipliers through the reflection** (`norm_reflH_mulHL_mulHL_reflH_le`):
   `‖(f g u(R - ·))(R - ·)‖_{k,δ} ≤ K_k(M_f) K_k(M_g) N_k ‖u‖_{k,δ}` for every `R`; the
   multiplier is moved to the weight `e^{δ|R - s|}`, where the reflection is an isometry.
2. **Reflection with support on the other side** (`norm_reflH_mulHL_mulHL_le`): if the
   derivatives of `χ` vanish for `s < R/2 - a`, then
   `‖(χ ψ u)(R - ·)‖_{k,δ} ≤ K_k(M e^{2aδ}) K_k(M') N_k ‖u‖_{k,δ}`, independently of `R`.
3. **The `y` cut-off gluing** (`glCutY`, `norm_glCutY_le`): with `1 - β_{a}(s + 2) =
   1 - β_{R-4}(s)`, which is `1` for `s ≥ R/2 - 1` and `0` for `s ≤ R/2 - 3`, the glued blocks
   cut off on the `y` side and read in the `y` coordinates have
   `‖(1 - β_{R-4}) ⊕_a(r)‖_{y, 3+n, δ_n} ≤ C_n ‖v‖` for all `R ≥ 0` and `ϑ`.
-/

set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Finset
open scoped ENNReal NNReal ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.Neck

variable {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- `|R - s| ≤ 2a + |s|` for `s ≥ R/2 - a`, `R, a ≥ 0`. -/
lemma abs_refl_le {R a s : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hs : R / 2 - a ≤ s) :
    |R - s| ≤ 2 * a + |s| := by
  have h1 := le_abs_self s
  have h2 := neg_abs_le s
  rcases le_total 0 (R - s) with h0 | h0
  · rw [abs_of_nonneg h0]
    rcases le_total 0 s with h3 | h3
    · rw [abs_of_nonneg h3]; linarith
    · rw [abs_of_nonpos h3]; linarith
  · rw [abs_of_nonpos h0]; linarith

/-- **Multipliers through the reflection**: `‖(f g u(c - ·))(c - ·)‖ ≤ K(M_f) K(M_g) N ‖u‖`. -/
theorem norm_reflH_mulHL_mulHL_reflH_le {f g : ℝ → ℝ} (hf : Mult k f) (hg : Mult k g)
    {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M') (hb : ∀ i ≤ k, ∀ s, |iteratedDeriv i f s| ≤ M)
    (hb' : ∀ i ≤ k, ∀ s, |iteratedDeriv i g s| ≤ M') (c ϑ : ℝ) (u : H k hδ) :
    ‖reflH c ϑ (mulHL f hf (mulHL g hg (reflH c ϑ u)))‖ ≤
      multK k M * (multK k M' * (Fintype.card (CylinderSobolev.idx k) * ‖u‖)) := by
  set wR : ℝ → ℝ := fun s => guE δ (c - s)
  have hwR : Measurable wR := (measurable_guE δ).comp (measurable_const.sub measurable_id)
  have hwR0 : ∀ s, 0 ≤ wR s := fun s => (guE_pos δ _).le
  have hK := multK_nonneg k hM
  have hK' := multK_nonneg k hM'
  have h2 := guSum_reflH (w := wR) (w' := guE δ) hwR (c := c)
    (fun s => by simp only [wR, sub_sub_cancel]; exact le_rfl) ϑ
    (mulHL f hf (mulHL g hg (reflH c ϑ u)))
  have h3 := guSum_mulHL («ω» := wR) («ω'» := wR) hwR hf hM (fun i hi s => by
    rw [abs_mul, abs_of_nonneg (hwR0 s), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb i hi s) (hwR0 s)) (mulHL g hg (reflH c ϑ u))
  have h4 := guSum_mulHL («ω» := wR) («ω'» := wR) hwR hg hM' (fun i hi s => by
    rw [abs_mul, abs_of_nonneg (hwR0 s), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb' i hi s) (hwR0 s)) (reflH c ϑ u)
  have h5 := guSum_reflH (w := guE δ) (w' := wR) (measurable_guE δ) (c := c)
    (fun s => le_rfl) ϑ u
  have h : ENNReal.ofReal ‖reflH c ϑ (mulHL f hf (mulHL g hg (reflH c ϑ u)))‖ ≤
      ENNReal.ofReal (multK k M * (multK k M' * (Fintype.card (CylinderSobolev.idx k) * ‖u‖))) := by
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hK', ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    refine (ofReal_norm_le_guSum _).trans (h2.trans (h3.trans ?_))
    gcongr
    refine h4.trans ?_
    gcongr
    exact h5.trans (guSum_guE_le u)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- **Reflection with support on the `y` side**: if the derivatives of `χ` vanish for
`s < R/2 - a`, then `‖(χ ψ u)(R - s, ϑ - t)‖_{k,δ} ≤ K(M e^{2aδ}) K(M') N ‖u‖_{k,δ}`,
independently of `R`. -/
theorem norm_reflH_mulHL_mulHL_le (hδ' : 0 ≤ δ) {χ ψ : ℝ → ℝ} (hχ : Mult k χ) (hψ : Mult k ψ)
    {M M' R a : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M') (hR : 0 ≤ R) (ha : 0 ≤ a)
    (hb : ∀ i ≤ k, ∀ s, |iteratedDeriv i χ s| ≤ M)
    (hz : ∀ i ≤ k, ∀ s, s < R / 2 - a → iteratedDeriv i χ s = 0)
    (hb' : ∀ i ≤ k, ∀ s, |iteratedDeriv i ψ s| ≤ M') (ϑ : ℝ) (u : H k hδ) :
    ‖reflH R ϑ (mulHL χ hχ (mulHL ψ hψ u))‖ ≤
      multK k (M * Real.exp (δ * (2 * a))) *
        (multK k M' * (Fintype.card (CylinderSobolev.idx k) * ‖u‖)) := by
  set B := Real.exp (δ * (2 * a))
  have hB : 0 ≤ B := (Real.exp_pos _).le
  set wR : ℝ → ℝ := fun s => guE δ (R - s)
  have hwR : Measurable wR := (measurable_guE δ).comp (measurable_const.sub measurable_id)
  have hwR0 : ∀ s, 0 ≤ wR s := fun s => (guE_pos δ _).le
  have hK := multK_nonneg k (mul_nonneg hM hB)
  have hK' := multK_nonneg k hM'
  have h2 := guSum_reflH (w := wR) (w' := guE δ) hwR (c := R)
    (fun s => by simp only [wR, sub_sub_cancel]; exact le_rfl) ϑ (mulHL χ hχ (mulHL ψ hψ u))
  have h3 := guSum_mulHL («ω» := guE δ) («ω'» := wR) (measurable_guE δ) hχ (mul_nonneg hM hB)
    (multHyp hM hB hb hwR0 fun i hi s => by
      by_cases hs : s < R / 2 - a
      · exact Or.inl (hz i hi s hs)
      · exact Or.inr (exp_mul_le hδ' (abs_refl_le hR ha (not_lt.1 hs))))
    (mulHL ψ hψ u)
  have h4 := guSum_mulHL («ω» := guE δ) («ω'» := guE δ) (measurable_guE δ) hψ hM'
    (fun i hi s => by
      rw [abs_mul, abs_of_pos (guE_pos δ s), mul_comm]
      exact mul_le_mul_of_nonneg_right (hb' i hi s) (guE_pos δ s).le) u
  have h : ENNReal.ofReal ‖reflH R ϑ (mulHL χ hχ (mulHL ψ hψ u))‖ ≤ ENNReal.ofReal
      (multK k (M * B) * (multK k M' * (Fintype.card (CylinderSobolev.idx k) * ‖u‖))) := by
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hK', ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    refine (ofReal_norm_le_guSum _).trans (h2.trans (h3.trans ?_))
    gcongr
    refine h4.trans ?_
    gcongr
    exact guSum_guE_le u
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

end GWMemoir.Neck

/-! ## 3. The `y` cut-off gluing -/

namespace GWMemoir

open Neck (βa IsCutoff mulHL reflH multK)

section CutY

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)

/-- **The `y` cut-off gluing**, read in the `y` coordinates `(R - s, ϑ - t)`:
`((1 - β_{R-4}) ⊕_a(r))(R - s, ϑ - t)`, with `1 - β_{R-4}(s) = 1 - β_a(s + 2)`. -/
def glCutY (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (reflH R ϑ).comp ((mulHL _ (Neck.m2 hβ (R - 4) (3 + n))).comp
    (glGlueW δ h0 hmono hβ R ϑ jx jy n k))

lemma glCutY_apply (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    glCutY δ h0 hmono hβ R ϑ jx jy n k v =
      reflH R ϑ (mulHL _ (Neck.m2 hβ (R - 4) (3 + n)) (mulHL _ (Neck.m1 hβ R (3 + n))
          (neckWL δ h0 hmono n (jx, k) v))) +
        reflH R ϑ (mulHL _ (Neck.m2 hβ (R - 4) (3 + n)) (mulHL _ (Neck.m2 hβ R (3 + n))
          (reflH R ϑ (neckWL δ h0 hmono n (jy, k) v)))) := by
  simp only [glCutY, glGlueW, ContinuousLinearMap.comp_apply, add_apply, map_add]
  rfl

/-- **The `y` cut-off gluing is bounded uniformly in `a`**: for each level `n` there is `C`,
depending on `n`, `δ` and `β` only, with `‖((1 - β_{R-4}) ⊕_a(r))(R - ·, ϑ - ·)‖_{3+n,δ_n} ≤
C ‖v‖` for every section atlas, every coordinate `k`, every `R ≥ 0` and every `ϑ`. -/
theorem norm_glCutY_le :
    ∃ C, 0 ≤ C ∧ ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (jx jy : Fin A.nn)
      (k : Fin (Module.finrank ℝ E)) (R : ℝ), 0 ≤ R →
      ∀ (ϑ : ℝ) (v : (blocks A δ h0 hmono) n),
      ‖glCutY δ h0 hmono hβ R ϑ jx jy n k v‖ ≤ C * ‖v‖ := by
  obtain ⟨C0, hC0, hb0⟩ := Neck.bound_Fβa hβ (F := id) contDiff_id (3 + n)
  obtain ⟨C2, hC2, hb2⟩ := Neck.bound_Fβa hβ (F := fun b => 1 - b)
    (contDiff_const.sub contDiff_id) (3 + n)
  set N : ℝ := (Fintype.card (CylinderSobolev.idx (3 + n)) : ℝ)
  set d := δ n
  have hd := Neck.δ_nonneg δ h0 hmono n
  have hK0 := Neck.multK_nonneg (3 + n) hC0
  have hK2 := Neck.multK_nonneg (3 + n) hC2
  have hKe := Neck.multK_nonneg (3 + n) (mul_nonneg hC2 (Real.exp_pos (d * (2 * 3))).le)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨multK (3 + n) (C2 * Real.exp (d * (2 * 3))) * (multK (3 + n) C0 * N) +
    multK (3 + n) C2 * (multK (3 + n) C2 * N), by positivity, fun {A} jx jy k R hR ϑ v => ?_⟩
  rw [glCutY_apply]
  have hz : ∀ i ≤ 3 + n, ∀ s, s < R / 2 - 3 →
      iteratedDeriv i (fun s => 1 - βa β (R - 4) s) s = 0 := fun i _ s hs =>
    Neck.iteratedDeriv_Fβa_lo hβ (F := fun b => 1 - b) (by norm_num) (by linarith) i
  have t1 := Neck.norm_reflH_mulHL_mulHL_le hd (Neck.m2 hβ (R - 4) (3 + n))
    (Neck.m1 hβ R (3 + n)) hC2 hC0 hR (by norm_num : (0 : ℝ) ≤ 3)
    (fun i hi s => hb2 (R - 4) i hi s) hz (fun i hi s => hb0 R i hi s) ϑ
    (neckWL δ h0 hmono n (jx, k) v)
  have t2 := Neck.norm_reflH_mulHL_mulHL_reflH_le (Neck.m2 hβ (R - 4) (3 + n))
    (Neck.m2 hβ R (3 + n)) hC2 hC2 (fun i hi s => hb2 (R - 4) i hi s)
    (fun i hi s => hb2 R i hi s) R ϑ (neckWL δ h0 hmono n (jy, k) v)
  have h3 := norm_neckWL_apply_le δ h0 hmono n (jx, k) v
  have h4 := norm_neckWL_apply_le δ h0 hmono n (jy, k) v
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ multK (3 + n) (C2 * Real.exp (d * (2 * 3))) * (multK (3 + n) C0 * (N * ‖v‖)) +
        multK (3 + n) C2 * (multK (3 + n) C2 * (N * ‖v‖)) := by
        gcongr
        · exact t1.trans (by gcongr)
        · exact t2.trans (by gcongr)
    _ = _ := by ring

end CutY

end GWMemoir
