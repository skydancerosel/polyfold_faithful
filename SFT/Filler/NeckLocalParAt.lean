import SFT.Filler.NeckLocality
import SFT.Fredholm.NeckContracts

/-!
# The operators of a neck near a parameter with gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, Theorem 11.3 (stated there without proof); Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, §4.3–§4.5.

`NeckLocalPar` and `NeckLocality` treat the operators of a neck near the parameter `0`. Here `v₀` is any parameter near `0`, with `a(v₀) = 0` or `a(v₀) ≠ 0`. The operators are `𝓛'_v = linGlued v`, the
linearization at the glued map, with the coefficients of `v`; without gluing they are `A_v = linPairAt v h₀`.

* `exists_rem_all`: the remainder of a smooth pair after a translation by `σ ≥ σ₀`, with one `σ₀` for all weights.
* `famC_linGlued`, `strongly_linGlued`: `(v, x) ↦ 𝓛'_v x` is continuous on every level.
* **`exists_localPar_linGlued_at`**: there are one `σ₀` and, for `σ ≥ σ₀`, one radius `s`, both independent of the level, such that near every `v₀` with `‖v₀‖ < s` and on every level the operators `𝓛'_v`
  have a local parametrix for the cut-off functions `χ(s - σ)`.
* **`tendsto_mulOp_linGlued`**, **`tendsto_linGlued_mulOp`**: on the part `|s| ≤ s₁ < R(v₀)/2 - 1` the operators `𝓛'_v` converge in the operator norm to `A_{v₀}`, the operator without gluing, for `v → v₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff glTwist glLength)
open SFT.Orbit (vecE CRData)

noncomputable section

namespace SFT.Filler

variable {ι : Type} [Fintype ι]

/-! ## 1. The remainders -/

section Rem

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ} {h₀ : (pairSc ℓ δ h0.le hmono (Option ι)) 0}
  (hh : ∀ m, h₀ ∈ range ((pairSc ℓ δ h0.le hmono (Option ι)).toBase m))

include hh in
/-- **Smooth pairs are small remainders after a translation** by any `σ ≥ σ₀`, `σ₀` independent of the weight. -/
theorem exists_rem_all {ε : ℝ} (hε : 0 < ε) : ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ r : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι, (∀ n, UniSmooth (fun _ x => wt (-δ n) x) r) ∧ (∀ b x, ‖r b x‖ ≤ ε) ∧
    ∀ (m : ℕ) (hk : 2 ≤ ℓ + m) (f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι), IsRep hk (hh m).choose f → ∀ b (y : ℝ × ℝ), 1 ≤ y.1 → r b y = f b (y + (σ, 0)) := by
  obtain ⟨χ, hχ, c0, c1, c2⟩ := exists_isSideCut le_rfl
  obtain ⟨F, G, hF, hG, pF, pG, aF, aG⟩ := exists_endLim_pair (h0 := h0) hχ hh
  have hδ := fun n => weight_pos h0 hmono n
  let Hf : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι := fun b y => if b then F y else G (-y)
  -- the class of the functions
  have u1 : ∀ (n : ℕ) {F : ℝ × ℝ → SFT.Orbit.Tgt ι}, EndLim δ univ F (fun _ => 0) → (∀ s t, F (s, t + 1) = F (s, t)) → UniSmooth (fun (_ : Unit) x => wt (-δ n) x) fun _ => F := fun n {F} hF pF => by
    refine ⟨fun _ => hF.smooth, fun _ => pF, fun k => ?_⟩
    obtain ⟨C, -, hC⟩ := (hF.dec n).2 k
    refine ⟨C, fun _ x => ?_⟩
    have h1 := hC (x.1, Int.fract x.2) ⟨mem_univ _, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    simp only [sub_zero] at h1
    rw [show wt (-(δ n)) x = expW (δ n) (x.1, Int.fract x.2) by rw [wt, expW, neg_mul], iteratedFDeriv_fract pF]
    exact h1
  have u2 : ∀ n, UniSmooth (fun (_ : Bool) x => wt (-δ n) x) Hf := fun n => by
    have h2 : UniSmooth (fun (_ : Unit) x => wt (-δ n) x) fun _ y => G (-y) := by
      have h3 := (u1 n hG pG).comp_affine (ε := -1) (Or.inr rfl) fun _ => (0, 0)
      refine cast (congrArg₂ _ (funext fun i => funext fun x => ?_) (funext fun i => funext fun x => ?_)) h3
      · simp [wt]
      · congr 1; ext <;> simp
    refine ⟨fun b => ?_, fun b => ?_, fun k => ?_⟩
    · cases b; exacts [h2.smooth (), hF.smooth]
    · cases b; exacts [h2.per (), pF]
    · obtain ⟨C, hC⟩ := (u1 n hF pF).bound k
      obtain ⟨C', hC'⟩ := h2.bound k
      refine ⟨max C C', fun b x => ?_⟩
      cases b
      · exact (hC' () x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (wt_pos _ _).le)
      · exact (hC () x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (wt_pos _ _).le)
  obtain ⟨C, hC⟩ := (u2 0).bound 0
  have hC1 : ∀ b x, ‖Hf b x‖ ≤ |C| * wt (-δ 0) x := fun b x => by
    have := hC b x
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (wt_pos _ _).le)
  -- the translation
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ |C| * Real.exp (-(δ 0) * σ) ≤ ε := by
    have h1 : Tendsto (fun σ : ℝ => |C| * Real.exp (-(δ 0) * σ)) atTop (𝓝 (|C| * 0)) := by
      refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
      exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 (hδ 0))
    rw [mul_zero] at h1
    obtain ⟨σ, h2, h3⟩ := ((h1.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
    exact ⟨σ, h3, h2⟩
  refine ⟨σ, hσ0, fun σ' hσ' => ?_⟩
  replace hσ : |C| * Real.exp (-(δ 0) * σ') ≤ ε := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hδ 0])) (abs_nonneg C)).trans hσ
  replace hσ0 := hσ0.trans hσ'
  clear hσ'
  revert hσ hσ0
  generalize σ' = σ
  intro hσ hσ0
  have hw : ∀ (n : ℕ) (x : ℝ × ℝ), 0 ≤ x.1 → wt (-δ n) ((σ, 0) + x) = Real.exp (-(δ n) * σ) * wt (-δ n) x := fun n x hx => by
    rw [wt, wt, ← Real.exp_add, Prod.fst_add, abs_of_nonneg (add_nonneg hσ0 hx), abs_of_nonneg hx]; ring_nf
  refine ⟨fun b y => χ y.1 • Hf b (y + (σ, 0)), fun n => ?_, fun b x => ?_, ?_⟩
  · have h1 := (u2 n).comp_affine (ε := 1) (Or.inl rfl) fun _ => (σ, 0)
    have h2 := uniSmooth_cut (ι := Bool) hχ.smooth (S := Ici 0) isClosed_Ici (fun s hs => c0 s (not_le.1 hs).le) (a₁ := 0) (a₂ := 1) (c₁ := 0) (c₂ := 1) (fun s hs => c0 s hs) (fun s hs => c1 s (by simpa using hs)) fun _ => 0
    have h3 := h2.bilin h1 (fun _ _ => indicator_one_nonneg _ _) (fun _ _ => (wt_pos _ _).le) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι)
    refine cast (congrArg _ (funext fun i => funext fun x => ?_)) (h3.mono (w' := fun _ x => wt (-δ n) x) (K := 1) (fun _ _ => mul_nonneg (indicator_one_nonneg _ _) (wt_pos _ _).le) fun b x => ?_)
    · simp [add_comm]
    · rw [one_mul, one_smul]
      by_cases hx : 0 ≤ x.1
      · rw [indicator_of_mem (by simpa using hx), one_mul, hw n x hx]
        exact mul_le_of_le_one_left (wt_pos _ _).le (Real.exp_le_one_iff.2 (by nlinarith [hδ n]))
      · rw [indicator_of_notMem (by simpa using hx), zero_mul]; exact (wt_pos _ _).le
  · change ‖χ x.1 • Hf b (x + (σ, 0))‖ ≤ ε
    rcases le_total x.1 0 with hx | hx
    · rw [c0 _ hx, zero_smul, norm_zero]; exact hε.le
    · rw [norm_smul, Real.norm_of_nonneg (c2 _).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (c2 _).2).trans ((hC1 _ _).trans (le_trans ?_ hσ))
      rw [add_comm x, hw 0 x hx, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x.1, hδ 0]))
  · intro m hk f hf b y hy
    change χ y.1 • Hf b _ = _
    rw [c1 _ (by linarith), one_smul]
    obtain ⟨u, v, e, h1⟩ := hf.ex
    have e1 : ∀ y : ℝ × ℝ, 1 ≤ y.1 → Hf b y = f b y := fun y hy => by
      have hy0 : 0 < y.1 := by linarith
      have q := (hh m).choose_spec
      rw [e] at q
      have t := pair_toBase (h0 := h0.le) (hmono := hmono) (ℓ := ℓ) m (pr m u v)
      rw [q] at t
      cases b
      · have a1 : ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → G y = χ (-y.1) • cv hk v y := by
          filter_upwards [aG, ae_all_iff.2 fun o => (SFT.Orbit.modN ℓ δ h0.le hmono).fn_toBase (m := m) ((pr m u v).2 o),
            ae_all_iff.2 fun o => (SFT.Orbit.modN ℓ δ h0.le hmono).fn_π (m := m) (v o), cv_ae hk v] with y a2 a3 a4 a5 hy
          have a6 : (SFT.Orbit.modN ℓ δ h0.le hmono).vfn (m := 0) h₀.2 y = vecE ι fun o => H.val (v o) y := by
            refine congrArg (vecE ι) (funext fun o => ?_)
            rw [congrArg Prod.snd t]
            exact (a3 o hy).trans (a4 o hy)
          rw [a2 hy, ← a5, a6]
        have a2 := eqOn_of_ae' isOpen_Iio hG.smooth.continuous (((hχ.smooth.continuous.comp continuous_neg).comp continuous_fst).smul (continuous_cv hk v)) pG (fun s t => by simp only [comp_apply, Pi.smul_apply', cv_per]) a1 (y := -y) (neg_neg_of_pos hy0)
        change G (-y) = _
        rw [(h1 y hy0).2, a2]
        simp only [comp_apply, Pi.smul_apply', Prod.fst_neg, neg_neg, c1 y.1 (by linarith), one_smul]
      · have a1 : ∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) → F y = χ y.1 • cv hk u y := by
          filter_upwards [aF, ae_all_iff.2 fun o => (SFT.Orbit.modP ℓ δ h0.le hmono).fn_toBase (m := m) ((pr m u v).1 o),
            ae_all_iff.2 fun o => (SFT.Orbit.modP ℓ δ h0.le hmono).fn_π (m := m) (u o), cv_ae hk u] with y a2 a3 a4 a5 hy
          have a6 : (SFT.Orbit.modP ℓ δ h0.le hmono).vfn (m := 0) h₀.1 y = vecE ι fun o => H.val (u o) y := by
            refine congrArg (vecE ι) (funext fun o => ?_)
            rw [congrArg Prod.fst t]
            exact (a3 o hy).trans (a4 o hy)
          rw [a2 hy, ← a5, a6]
        have a2 := eqOn_of_ae' isOpen_Ioi hF.smooth.continuous ((hχ.smooth.continuous.comp continuous_fst).smul (continuous_cv hk u)) pF (fun s t => by simp only [comp_apply, Pi.smul_apply', cv_per]) a1 (y := y) hy0
        change F y = _
        rw [(h1 y hy0).1, a2]
        simp only [comp_apply, Pi.smul_apply', c1 y.1 (by linarith), one_smul]
    exact e1 _ (by simp only [Prod.fst_add]; linarith)

end Rem

/-! ## 2. Continuity in the parameter -/

section Neck

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))

variable (N Dx Dy) in
/-- **`(v, x) ↦ 𝓛'_v x` is continuous** on every level. -/
theorem famC_linGlued : GWMemoir.Neck.FamC N.D (linGlued N Dx Dy hℓ δ h0 hmono hβ hh) := fun m => by
  have c1 := (N.isScFam_a (quarter_le_stepRad (by norm_num)) (isScFam_gluCut (ℓ := ℓ + 1) (h0 := h0.le) (hmono := hmono) (ι := Option ι) hβ 0)).famC m
  have c2 := (N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ 0)).famC m
  have c3 := (N.isScFam_fillOp hℓ (δ := δ) (h0 := h0.le) (hmono := hmono) hβ h0 0).famC m
  have c4 : ContinuousOn (fun q : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m => gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a q.1) m (hh m).choose) (N.D ×ˢ univ) :=
    c1.comp (continuous_fst.prodMk continuous_const).continuousOn fun q hq => ⟨hq.1, mem_univ _⟩
  have c5 : ContinuousOn (fun q : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m =>
      fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (q.1, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a q.1) m (hh m).choose)) (N.D ×ˢ univ) :=
    ((contDiff_crPair Dx Dy hℓ δ h0 hmono m).continuous_fderiv (by simp)).comp_continuousOn (continuous_fst.continuousOn.prodMk c4)
  have c6 := c5.clm_apply ((continuousOn_const (c := (0 : P))).prodMk c1)
  have c7 := c2.comp (continuous_fst.continuousOn.prodMk c6) fun q hq => ⟨hq.1, mem_univ _⟩
  refine (c7.add c3).congr fun q _ => ?_
  rw [linGlued_apply, fderiv_crGlue_eq]; rfl

variable (N Dx Dy) in
/-- `𝓛'_v` is strongly continuous at every parameter, on every level. -/
theorem strongly_linGlued (v₀ : ↥(N.D ∩ N.C)) (m : ℕ) : StronglyContAt (fun v : ↥(N.D ∩ N.C) => linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m) v₀ :=
  strongly_of_famC (famC_linGlued N Dx Dy hℓ δ h0 hmono hβ hh) N.isOpen_D inter_subset_left v₀ m

/-- A family of operators `T_v` for which `(v, x) ↦ T_v x` is continuous is bounded near every parameter. -/
lemma exists_opNorm_bound {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set P} (hO : IsOpen O) {T : P → E →L[ℝ] Y}
    (hT : ContinuousOn (fun q : P × E => T q.1 q.2) (O ×ˢ univ)) {v₀ : P} (hv : v₀ ∈ O) : ∃ C, ∀ᶠ v in 𝓝 v₀, ‖T v‖ ≤ C := by
  have h1 : ContinuousOn (fun q : P × E => T (v₀ + q.1) q.2) (((fun w => v₀ + w) ⁻¹' O) ×ˢ univ) :=
    hT.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn fun q hq => ⟨hq.1, mem_univ _⟩
  obtain ⟨C, hC, r, hr, h2⟩ := exists_uniform_bound (T := fun w => T (v₀ + w)) (((hO.preimage (by fun_prop : Continuous fun w : P => v₀ + w))).mem_nhds (by simpa using hv)) h1
  refine ⟨C, Metric.eventually_nhds_iff.2 ⟨r, hr, fun v hvr => ContinuousLinearMap.opNorm_le_bound _ hC.le fun x => ?_⟩⟩
  have := h2 (v - v₀) (by rwa [← dist_eq_norm]) x
  rwa [add_sub_cancel] at this

variable (N Dx Dy) in
/-- `𝓛'_v` is bounded near every parameter, on every level. -/
lemma exists_linGlued_bound (m : ℕ) {v₀ : P} (hv : v₀ ∈ N.D) : ∃ C, ∀ᶠ v in 𝓝 v₀, ‖linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m‖ ≤ C :=
  exists_opNorm_bound N.isOpen_D (T := fun v => linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m) (famC_linGlued N Dx Dy hℓ δ h0 hmono hβ hh m) hv

variable (Dx Dy) in
/-- The operators without gluing depend continuously on the parameter, in the operator norm. -/
lemma tendsto_linPairAt_at (m : ℕ) (v₀ : P) : Tendsto (fun v : P => ‖linPairAt Dx Dy hℓ δ h0 hmono v hh m - linPairAt Dx Dy hℓ δ h0 hmono v₀ hh m‖) (𝓝 v₀) (𝓝 0) := by
  have h1 : Continuous fun v : P => fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (v, (hh m).choose) :=
    ((contDiff_crPair Dx Dy hℓ δ h0 hmono m).continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun v : P => linPairAt Dx Dy hℓ δ h0 hmono v hh m := h1.clm_comp continuous_const
  have h3 := (h2.sub (continuous_const (y := linPairAt Dx Dy hℓ δ h0 hmono v₀ hh m))).norm.tendsto v₀
  simpa using h3

/-- Near `v₀` the necks are longer than any number below the length at `v₀`. -/
lemma eventually_length_at (v₀ : ↥(N.D ∩ N.C)) {s : ℝ} (hs : ∀ᶠ v in 𝓝 v₀.1, N.a v ≠ 0 → s < glLength (N.a v) / 2 - 1) :
    ∀ᶠ v : ↥(N.D ∩ N.C) in 𝓝 v₀, N.a v ≠ 0 → s < glLength (N.a v) / 2 - 1 := (continuous_subtype_val.tendsto v₀).eventually hs

/-! ## 3. The part of the neck away from the middle -/

variable {T : ℝ} (hC : IsCRNeck N Dx Dy T) {m : ℕ} {φ : Bool → ℝ × ℝ → ℝ} {s₁ : ℝ} (hφ : ∀ b (y : ℝ × ℝ), s₁ ≤ y.1 → φ b y = 0) (v₀ : ↥(N.D ∩ N.C))
  (hs : ∀ᶠ v in 𝓝 v₀.1, N.a v ≠ 0 → s₁ < glLength (N.a v) / 2 - 1)

include hC hφ hs in
/-- **`‖θ (𝓛'_v - A_{v₀})‖ → 0`** for `v → v₀`, if `φ = 0` for `s ≥ s₁`; some of the operators may be glued. -/
theorem tendsto_mulOp_linGlued {θ : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m} (hθ : IsMulOp φ θ) :
    Tendsto (fun v : ↥(N.D ∩ N.C) => ‖θ.comp (linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m - linPairAt Dx Dy hℓ δ h0 hmono v₀ hh m)‖) (𝓝 v₀) (𝓝 0) := by
  have t3 := ((tendsto_linPairAt_at Dx Dy hℓ δ h0 hmono hh m v₀).comp (continuous_subtype_val.tendsto v₀)).const_mul ‖θ‖
  rw [mul_zero] at t3
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t3
  filter_upwards [eventually_length_at v₀ hs] with v hv
  rw [ContinuousLinearMap.comp_sub, mulOp_linGlued hC hℓ δ h0 hmono hβ hh hφ v.2 (fun h => (hv h).le) hθ, ← ContinuousLinearMap.comp_sub]
  exact ContinuousLinearMap.opNorm_comp_le _ _

include hC hφ hs in
/-- **`‖(𝓛'_v - A_{v₀}) θ‖ → 0`** for `v → v₀`, if `φ = 0` for `s ≥ s₁`; some of the operators may be glued. -/
theorem tendsto_linGlued_mulOp (hs0 : 0 ≤ s₁) {θ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} (hθ : IsMulOp φ θ) :
    Tendsto (fun v : ↥(N.D ∩ N.C) => ‖(linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m - linPairAt Dx Dy hℓ δ h0 hmono v₀ hh m).comp θ‖) (𝓝 v₀) (𝓝 0) := by
  have t3 := ((tendsto_linPairAt_at Dx Dy hℓ δ h0 hmono hh m v₀).comp (continuous_subtype_val.tendsto v₀)).mul_const ‖θ‖
  rw [zero_mul] at t3
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t3
  filter_upwards [eventually_length_at v₀ hs] with v hv
  rw [ContinuousLinearMap.sub_comp, linGlued_mulOp hC hℓ δ h0 hmono hβ hh hφ v.2 hs0 hv hθ, ← ContinuousLinearMap.sub_comp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end Neck

/-! ## 4. The local parametrix -/

section Main

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set P} {Φ : NeckFrame P E (SFT.Orbit.Tgt ι) K}
  {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} (hN : IsNeckFrame N Dx Dy Φ) {T : ℝ} (hC : IsCRNeck N Dx Dy T) (hK : IsCompact K) (hK0 : K ∈ 𝓝 (0 : P))
  (h1 : (0 : P) ∈ N.D ∩ N.C) (ha : N.a 0 = 0)
  {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hgap : ∀ m, δ m < Φ.gap)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))

include hN hC hK hK0 h1 ha hgap in
/-- **The local parametrices of the operators `𝓛'_v` near every `v₀` with `‖v₀‖ < s`**, `a(v₀) = 0` or not, on every level. The numbers `σ₀` and `s` do not depend on the level; for `‖v‖ < s`, `a(v) ≠ 0`, the
neck is longer than `2σ + 14`. -/
theorem exists_localPar_linGlued_at : ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ s > 0, (∀ v, ‖v‖ < s → N.a v ≠ 0 → 14 + 2 * σ ≤ glLength (N.a v)) ∧
    ∀ v₀ : ↥(N.D ∩ N.C), ‖v₀.1‖ < s → ∀ (m : ℕ) (c : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
      (c' : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m), IsCutOp σ c → IsCutOp σ c' →
      Nonempty (LocalPar (fun v : ↥(N.D ∩ N.C) => linGlued N Dx Dy hℓ δ h0 hmono hβ hh v) v₀ m (fun _ => c) fun _ => c') := by
  obtain ⟨ε, hε, hε'⟩ := Φ.exists_isRadius hK
  obtain ⟨σ₀, hσ₀, hrem⟩ := exists_rem_all (h0 := h0) hh hε
  refine ⟨σ₀, hσ₀, fun σ hσ => ?_⟩
  have hσ0 : 0 ≤ σ := hσ₀.trans hσ
  obtain ⟨r, u1, u2, u3⟩ := hrem σ hσ
  obtain ⟨s₂, hs₂, g2⟩ := exists_length_ge (N := N) h1 ha (14 + 2 * σ)
  obtain ⟨s₃, hs₃, g3⟩ := Metric.mem_nhds_iff.1 hK0
  refine ⟨min s₂ s₃, lt_min hs₂ hs₃, fun v hv => g2 v (hv.trans_le (min_le_left _ _)), fun v₀ hv₀ m c c' hc hc' => ?_⟩
  have hk : 2 ≤ ℓ + m := by omega
  have hr : Φ.IsRem (δ (m + 2)) r := ⟨u1 _, ⟨ε, hε', u2⟩, weight_pos h0 hmono _⟩
  have hd1 : 0 < δ m := weight_pos h0 hmono m
  have hd2 : δ m < δ (m + 1) := hmono (by omega)
  have hd3 : δ (m + 1) < δ (m + 2) := hmono (by omega)
  obtain ⟨C, hCb⟩ := exists_linGlued_bound N Dx Dy hℓ δ h0 hmono hβ hh m v₀.2.1
  obtain ⟨U, hU, g1, hUs⟩ : ∃ U : Set P, (∀ᶠ v in 𝓝 v₀.1, v ∈ U) ∧ (∀ v ∈ U, ‖linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m‖ ≤ C) ∧ ∀ v ∈ U, ‖v‖ < min s₂ s₃ :=
    ⟨_, hCb.and (continuous_norm.continuousAt.eventually (gt_mem_nhds hv₀)), fun _ h => h.1, fun _ h => h.2⟩
  let Λ₀ : Type := {v : P // v ∈ N.D ∩ N.C ∧ v ∈ U ∧ N.a v = 0}
  let Λ₁ : Type := {v : P // v ∈ N.D ∩ N.C ∧ v ∈ U ∧ N.a v ≠ 0}
  have m0 : ∀ l : Λ₀, l.1 ∈ K := fun l => g3 (mem_ball_zero_iff.2 ((hUs _ l.2.2.1).trans_le (min_le_right _ _)))
  have m1 : ∀ l : Λ₁, l.1 ∈ K := fun l => g3 (mem_ball_zero_iff.2 ((hUs _ l.2.2.1).trans_le (min_le_right _ _)))
  have hR : ∀ l : Λ₁, 14 ≤ glLength (N.a l.1) - 2 * σ := fun l => by
    have := g2 l.1 ((hUs _ l.2.2.1).trans_le (min_le_left _ _)) l.2.2.2
    linarith
  have r0 := isReading_free hN hℓ δ h0 hmono hβ hh (hσ0) u3 hK hr m0 hk hd1 hd2 hd3 (hgap _) ⟨C, fun l => g1 _ l.2.2.1⟩ fun l => l.2.2.2
  have r1 := isReading_neck hN hℓ δ h0 hmono hβ hh (hσ0) u3 hC hK hr m1 hk hd1 hd2 hd3 (hgap _) ⟨C, fun l => g1 _ l.2.2.1⟩ (fun l => l.2.1) (fun l => l.2.2.2) hR
  obtain ⟨N₀, N₀', K₀, R₀, ⟨C₀, b0⟩, i0, j0, k0⟩ := exists_neckPar hk (hσ0) _ _ r0 (hc _) (hc' _)
  obtain ⟨N₁, N₁', K₁, R₁, ⟨C₁, b1⟩, i1, j1, k1⟩ := exists_neckPar hk (hσ0) _ _ r1 (hc _) (hc' _)
  classical
  -- the two families together
  let glue : ∀ {X : Type} [Zero X], (Λ₀ → X) → (Λ₁ → X) → ↥(N.D ∩ N.C) → X := fun A B v =>
    if h : v.1 ∈ U then (if h' : N.a v.1 = 0 then A ⟨v.1, v.2, h, h'⟩ else B ⟨v.1, v.2, h, h'⟩) else 0
  have hev : ∀ᶠ v : ↥(N.D ∩ N.C) in 𝓝 v₀, v.1 ∈ U := (continuous_subtype_val.tendsto v₀).eventually hU
  have bd : ∀ {X : Type} [NormedAddCommGroup X] (A : Λ₀ → X) (B : Λ₁ → X), (∀ l, ‖A l‖ ≤ C₀) → (∀ l, ‖B l‖ ≤ C₁) → ∀ᶠ v in 𝓝 v₀, ‖glue A B v‖ ≤ max C₀ C₁ := fun A B hA hB => by
    filter_upwards [hev] with v hv
    by_cases h' : N.a v.1 = 0
    · simp only [glue, dif_pos hv, dif_pos h']; exact (hA _).trans (le_max_left _ _)
    · simp only [glue, dif_pos hv, dif_neg h']; exact (hB _).trans (le_max_right _ _)
  refine ⟨{
    N := glue N₀ N₁, N' := glue N₀' N₁', K := glue K₀ K₁, R := glue R₀ R₁, SL := fun _ => 0, SR := fun _ => 0
    bdd_N := ⟨_, bd _ _ (fun l => (b0 l).1) fun l => (b1 l).1⟩
    bdd_N' := ⟨_, bd _ _ (fun l => (b0 l).2.1) fun l => (b1 l).2.1⟩
    bdd_K := ⟨_, bd _ _ (fun l => (b0 l).2.2.1) fun l => (b1 l).2.2.1⟩
    bdd_R := ⟨_, bd _ _ (fun l => (b0 l).2.2.2) fun l => (b1 l).2.2.2⟩
    small_SL := by simp
    small_SR := by simp
    SL_self := rfl
    SR_self := rfl
    incl_N := ?_, left := ?_, right := ?_ }⟩
  · filter_upwards [hev] with v hv y
    by_cases h' : N.a v.1 = 0
    · simp only [glue, dif_pos hv, dif_pos h']; exact i0 _ y
    · simp only [glue, dif_pos hv, dif_neg h']; exact i1 _ y
  · filter_upwards [hev] with v hv x
    rw [zero_apply, add_zero]
    by_cases h' : N.a v.1 = 0
    · simp only [glue, dif_pos hv, dif_pos h']; exact j0 ⟨v.1, v.2, hv, h'⟩ x
    · simp only [glue, dif_pos hv, dif_neg h']; exact j1 ⟨v.1, v.2, hv, h'⟩ x
  · filter_upwards [hev] with v hv y
    rw [zero_apply, add_zero]
    by_cases h' : N.a v.1 = 0
    · simp only [glue, dif_pos hv, dif_pos h']; exact k0 ⟨v.1, v.2, hv, h'⟩ y
    · simp only [glue, dif_pos hv, dif_neg h']; exact k1 ⟨v.1, v.2, hv, h'⟩ y

end Main

end SFT.Filler
