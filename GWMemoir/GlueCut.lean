import GWMemoir.GluingUniform
import GWMemoir.GlueEquationsLeibniz

/-!
# The cut-off gluing `g(a, u) = c + β_a(s - 2) ⊕_a(r)`, bounded uniformly in `a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, proof of Prop 4.12,
(5.63) (pp. 165–166).

The glued blocks `glGlueW = β_a r⁺ + (1 - β_a) r⁻(R - s, ϑ - t)` lie in `H^{3+n,δ_n}(ℝ × S¹)`
with the weight `e^{δ_n |s|}` centred at the `x` end.  In this single norm the reflected block
`r⁻(R - s, ϑ - t)` sits near `s = R`, where the weight is `e^{δ_n R}`; so its norm grows like
`e^{δ_n R}`.  The memoir measures each half of the neck in its own half-cylinder weight: on the
`x` half `s ≤ R/2 + 1` it uses `g(a, u) = c + β_a(s - 2) ⊕_a(r)`, supported in `s ≤ R/2 + 3`,
where the two weights `e^{δ|s|}` and `e^{δ|R - s|}` differ by at most `e^{6δ}`.

## Reading

1. **Multipliers** (`norm_mulHL_le`): `‖χ u‖_{k,δ} ≤ N_k K_k(M) ‖u‖_{k,δ}` when
   `|χ^{(i)}| ≤ M` for `i ≤ k`; the constant depends on `k` and `M` only.
2. **Reflection with support** (`guDv_reflH`, `norm_mulHL_reflH_le`): reflection
   `u ↦ u(c - s, ϑ - t)` moves the weight `ω(c - s)` to `ω(s)`; if the derivatives of `χ` vanish
   for `s > R/2 + a`, then `‖χ ψ u(R - s, ϑ - t)‖_{k,δ} ≤ C e^{2aδ} ‖u‖_{k,δ}` with `C` depending
   on `k` and the bounds of `χ`, `ψ` only, not on `R`.
3. **The cut-off gluing** (`glCutG`, `norm_glCutG_le`): with `β_a(s - 2) = β_{a'}(s)`,
   `R' = R + 4`, the glued blocks cut off at `R/2 + 3` have
   `‖β_a(· - 2) glGlueW(v)‖_{3+n,δ_n} ≤ C_n ‖v‖` for all `R ≥ 0` and `ϑ`.
-/

set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Finset
open scoped ENNReal NNReal ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.Neck

variable {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-! ## 1. Multipliers -/

/-- **The multiplier bound**: `‖χ u‖_{k,δ} ≤ N_k K_k(M) ‖u‖_{k,δ}` when `|χ^{(i)}| ≤ M`,
`i ≤ k`, with `N_k` the number of multi-indices. -/
theorem norm_mulHL_le {χ : ℝ → ℝ} (hχ : Mult k χ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i ≤ k, ∀ s, |iteratedDeriv i χ s| ≤ M) (u : H k hδ) :
    ‖mulHL χ hχ u‖ ≤ multK k M * (Fintype.card (CylinderSobolev.idx k) * ‖u‖) := by
  have hK := multK_nonneg k hM
  have h2 := guSum_mulHL («ω» := guE δ) («ω'» := guE δ) (measurable_guE δ) hχ hM (fun i hi s => by
    rw [abs_mul, abs_of_pos (guE_pos δ s), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb i hi s) (guE_pos δ s).le) u
  have h : ENNReal.ofReal ‖mulHL χ hχ u‖ ≤
      ENNReal.ofReal (multK k M * (Fintype.card (CylinderSobolev.idx k) * ‖u‖)) := by
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (ofReal_norm_le_guSum _).trans (h2.trans ?_)
    gcongr
    exact guSum_guE_le u
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-! ## 2. Reflection -/

lemma dv_reflH (c ϑ : ℝ) (u : H k hδ) (p : CylinderSobolev.idx k) :
    dv (H.toSub (reflH c ϑ u)) p =ᵐ[cyl]
      fun x => (-1) ^ (p.1.1 + p.1.2) * dv (H.toSub u) p (rfT c ϑ x) :=
  dv_unique _ p (((dv_spec (H.toSub u) p).1.comp_rfT (Lp.aestronglyMeasurable _)
      (dv_memLp _ p).1 c ϑ).congr_ae (val_reflH c ϑ u).symm (ae_eq_refl _))
    (((dv_memLp _ p).comp_measurePreserving (measurePreserving_rfT c ϑ)).const_mul _)

/-- **Reflection**: `‖u(c - s, ϑ - t)‖_{ω'} ≤ ‖u‖_ω` when `|ω'(s)| ≤ |ω(c - s)|`. -/
lemma guDv_reflH {w w' : ℝ → ℝ} (hw : Measurable w) {c : ℝ} (h : ∀ s, |w' s| ≤ |w (c - s)|)
    (ϑ : ℝ) (u : H k hδ) (p : CylinderSobolev.idx k) : guDv w' (reflH c ϑ u) p ≤ guDv w u p := by
  unfold guDv
  rw [eLpNorm_congr_ae (g := fun x => w' x.1 *
      ((-1) ^ (p.1.1 + p.1.2) * dv (H.toSub u) p (rfT c ϑ x)))
    (by filter_upwards [dv_reflH c ϑ u p] with x hx; rw [hx])]
  calc _ ≤ eLpNorm ((fun x : ℝ × ℝ => w x.1 * dv (H.toSub u) p x) ∘ rfT c ϑ) 2 cyl :=
        eLpNorm_mono fun x => by
          simp only [Function.comp, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul]
          exact mul_le_mul_of_nonneg_right (h x.1) (abs_nonneg _)
    _ = _ := eLpNorm_comp_measurePreserving (aesm_guDv hw u p) (measurePreserving_rfT c ϑ)

lemma guSum_reflH {w w' : ℝ → ℝ} (hw : Measurable w) {c : ℝ} (h : ∀ s, |w' s| ≤ |w (c - s)|)
    (ϑ : ℝ) (u : H k hδ) : guSum w' (reflH c ϑ u) ≤ guSum w u :=
  Finset.sum_le_sum fun p _ => guDv_reflH hw h ϑ u p

/-- `|s| ≤ 2a + |R - s|` for `s ≤ R/2 + a`, `R, a ≥ 0`. -/
lemma abs_le_refl {R a s : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hs : s ≤ R / 2 + a) :
    |s| ≤ 2 * a + |R - s| := by
  have h1 := le_abs_self (R - s)
  rcases le_total 0 s with h0 | h0
  · rw [abs_of_nonneg h0]; linarith
  · rw [abs_of_nonpos h0]; linarith

/-- **Reflection with support**: if the derivatives of `χ` vanish for `s > R/2 + a`, then
`‖χ ψ u(R - s, ϑ - t)‖_{k,δ} ≤ K_k(M e^{2aδ}) K_k(M') N_k ‖u‖_{k,δ}`, independently of `R`. -/
theorem norm_mulHL_reflH_le (hδ' : 0 ≤ δ) {χ ψ : ℝ → ℝ} (hχ : Mult k χ) (hψ : Mult k ψ)
    {M M' R a : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M') (hR : 0 ≤ R) (ha : 0 ≤ a)
    (hb : ∀ i ≤ k, ∀ s, |iteratedDeriv i χ s| ≤ M)
    (hz : ∀ i ≤ k, ∀ s, R / 2 + a < s → iteratedDeriv i χ s = 0)
    (hb' : ∀ i ≤ k, ∀ s, |iteratedDeriv i ψ s| ≤ M') (ϑ : ℝ) (u : H k hδ) :
    ‖mulHL χ hχ (mulHL ψ hψ (reflH R ϑ u))‖ ≤
      multK k (M * Real.exp (δ * (2 * a))) *
        (multK k M' * (Fintype.card (CylinderSobolev.idx k) * ‖u‖)) := by
  set B := Real.exp (δ * (2 * a))
  have hB : 0 ≤ B := (Real.exp_pos _).le
  set wR : ℝ → ℝ := fun s => guE δ (R - s)
  have hwR : Measurable wR := (measurable_guE δ).comp (measurable_const.sub measurable_id)
  have hwR0 : ∀ s, 0 ≤ wR s := fun s => (guE_pos δ _).le
  have hK := multK_nonneg k (mul_nonneg hM hB)
  have hK' := multK_nonneg k hM'
  have h2 := guSum_mulHL («ω» := wR) («ω'» := guE δ) hwR hχ (mul_nonneg hM hB)
    (multHyp hM hB hb (fun s => (guE_pos δ s).le) fun i hi s => by
      by_cases hs : R / 2 + a < s
      · exact Or.inl (hz i hi s hs)
      · exact Or.inr (exp_mul_le hδ' (abs_le_refl hR ha (not_lt.1 hs))))
    (mulHL ψ hψ (reflH R ϑ u))
  have h3 := guSum_mulHL («ω» := wR) («ω'» := wR) hwR hψ hM' (fun i hi s => by
    rw [abs_mul, abs_of_nonneg (hwR0 s), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb' i hi s) (hwR0 s)) (reflH R ϑ u)
  have h4 := guSum_reflH (w := guE δ) (w' := wR) (measurable_guE δ) (c := R)
    (fun s => le_rfl) ϑ u
  have h : ENNReal.ofReal ‖mulHL χ hχ (mulHL ψ hψ (reflH R ϑ u))‖ ≤ ENNReal.ofReal
      (multK k (M * B) * (multK k M' * (Fintype.card (CylinderSobolev.idx k) * ‖u‖))) := by
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hK', ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    refine (ofReal_norm_le_guSum _).trans (h2.trans ?_)
    gcongr
    refine h3.trans ?_
    gcongr
    exact h4.trans (guSum_guE_le u)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

end GWMemoir.Neck

/-! ## 3. The cut-off gluing -/

namespace GWMemoir

open Neck (βa IsCutoff mulHL reflH multK)

section Cut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)

/-- **The cut-off gluing** of (5.63), less its constant: `β_a(s - 2) ⊕_a(r)`, with
`β_a(s - 2) = β(s - (R + 4)/2)`. -/
def glCutG (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (mulHL _ (Neck.m1 hβ (R + 4) (3 + n))).comp (glGlueW δ h0 hmono hβ R ϑ jx jy n k)

lemma glCutG_apply (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    glCutG δ h0 hmono hβ R ϑ jx jy n k v =
      mulHL _ (Neck.m1 hβ (R + 4) (3 + n)) (mulHL _ (Neck.m1 hβ R (3 + n))
          (neckWL δ h0 hmono n (jx, k) v)) +
        mulHL _ (Neck.m1 hβ (R + 4) (3 + n)) (mulHL _ (Neck.m2 hβ R (3 + n))
          (reflH R ϑ (neckWL δ h0 hmono n (jy, k) v))) := by
  simp only [glCutG, glGlueW, ContinuousLinearMap.comp_apply, add_apply,
    map_add]
  rfl

/-- Each neck block of a tuple of blocks is bounded by the tuple. -/
lemma norm_neckWL_apply_le (jk : Fin A.nn × Fin (Module.finrank ℝ E))
    (v : (blocks A δ h0 hmono) n) : ‖neckWL δ h0 hmono n jk v‖ ≤ ‖v‖ :=
  (norm_snd_le _).trans ((norm_le_pi_norm _ jk).trans (norm_snd_le _))

/-- **The cut-off gluing is bounded uniformly in `a`** (Memoir (5.63)): for each level `n`
there is `C`, depending on `n`, `δ` and `β` only, with `‖β_a(· - 2) ⊕_a(r)‖_{3+n,δ_n} ≤ C ‖v‖`
for every section atlas, every coordinate `k`, every `R ≥ 0` and every `ϑ`. -/
theorem norm_glCutG_le :
    ∃ C, 0 ≤ C ∧ ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (jx jy : Fin A.nn)
      (k : Fin (Module.finrank ℝ E)) (R : ℝ), 0 ≤ R →
      ∀ (ϑ : ℝ) (v : (blocks A δ h0 hmono) n),
      ‖glCutG δ h0 hmono hβ R ϑ jx jy n k v‖ ≤ C * ‖v‖ := by
  obtain ⟨C0, hC0, hb0⟩ := Neck.bound_Fβa hβ (F := id) contDiff_id (3 + n)
  obtain ⟨C2, hC2, hb2⟩ := Neck.bound_Fβa hβ (F := fun b => 1 - b)
    (contDiff_const.sub contDiff_id) (3 + n)
  set N : ℝ := (Fintype.card (CylinderSobolev.idx (3 + n)) : ℝ)
  set d := δ n
  have hd := Neck.δ_nonneg δ h0 hmono n
  have hK0 := Neck.multK_nonneg (3 + n) hC0
  have hK2 := Neck.multK_nonneg (3 + n) hC2
  have hKe := Neck.multK_nonneg (3 + n) (mul_nonneg hC0 (Real.exp_pos (d * (2 * 3))).le)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨multK (3 + n) C0 * (N * (multK (3 + n) C0 * N)) +
    multK (3 + n) (C0 * Real.exp (d * (2 * 3))) * (multK (3 + n) C2 * N),
    by positivity, fun {A} jx jy k R hR ϑ v => ?_⟩
  rw [glCutG_apply]
  have hbR : ∀ R' : ℝ, ∀ i ≤ 3 + n, ∀ s, |iteratedDeriv i (fun s => βa β R' s) s| ≤ C0 :=
    fun R' i hi s => hb0 R' i hi s
  have hz : ∀ i ≤ 3 + n, ∀ s, R / 2 + 3 < s →
      iteratedDeriv i (fun s => βa β (R + 4) s) s = 0 := fun i _ s hs =>
    Neck.iteratedDeriv_Fβa_hi hβ (F := id) rfl (by linarith) i
  have t1 : ‖mulHL _ (Neck.m1 hβ (R + 4) (3 + n)) (mulHL _ (Neck.m1 hβ R (3 + n))
      (neckWL δ h0 hmono n (jx, k) v))‖ ≤
        multK (3 + n) C0 * (N * (multK (3 + n) C0 * N)) * ‖v‖ := by
    refine (Neck.norm_mulHL_le _ hC0 (hbR (R + 4)) _).trans ?_
    have h2 := Neck.norm_mulHL_le (Neck.m1 hβ R (3 + n)) hC0 (hbR R)
      (neckWL δ h0 hmono n (jx, k) v)
    have h3 := norm_neckWL_apply_le δ h0 hmono n (jx, k) v
    have h4 : ‖mulHL _ (Neck.m1 hβ R (3 + n)) (neckWL δ h0 hmono n (jx, k) v)‖ ≤
        multK (3 + n) C0 * (N * ‖v‖) := h2.trans (by gcongr)
    calc _ ≤ multK (3 + n) C0 * (N * (multK (3 + n) C0 * (N * ‖v‖))) := by gcongr
      _ = _ := by ring
  have t2 : ‖mulHL _ (Neck.m1 hβ (R + 4) (3 + n)) (mulHL _ (Neck.m2 hβ R (3 + n))
      (reflH R ϑ (neckWL δ h0 hmono n (jy, k) v)))‖ ≤
        multK (3 + n) (C0 * Real.exp (d * (2 * 3))) * (multK (3 + n) C2 * N) * ‖v‖ := by
    refine (Neck.norm_mulHL_reflH_le hd _ _ hC0 hC2 hR (by norm_num) (hbR (R + 4)) hz
      (fun i hi s => hb2 R i hi s) ϑ _).trans ?_
    have h3 := norm_neckWL_apply_le δ h0 hmono n (jy, k) v
    calc _ ≤ multK (3 + n) (C0 * Real.exp (d * (2 * 3))) *
          (multK (3 + n) C2 * (N * ‖v‖)) := by gcongr
      _ = _ := by ring
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add t1 t2

end Cut

end GWMemoir
