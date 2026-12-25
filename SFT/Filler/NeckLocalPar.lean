import SFT.Filler.GluedReading
import SFT.Fredholm.LocalParametrix

/-!
# Uniform local parametrices of the filled operators near a node or a broken orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, Theorem 11.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
§4.3–§4.5.

* `LocalPar.perturb`: a local parametrix of `T_p` is one of `T'_p` if `‖T'_p - T_p‖ → 0`, `T'_{p₀} = T_{p₀}`.
* **`exists_localPar_linGlued`**: on every level `m` the linearized operators `𝓛'_v` at the glued map have a local parametrix, with bounds which are uniform in `v` near `0`, `a(v) = 0` and `a(v) ≠ 0`
  together, for the multiplication with the cut-off function `χ(s - σ)`, for all large `σ`.
* **`exists_localPar_linFill`**: the same for the filled operators `𝓛_v`.

The parameters `v` run through `D ∩ C`, a neighbourhood of `0` in the partial quadrant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff glTwist glLength)
open SFT.Orbit (vecE CRData)

noncomputable section

namespace SFT.Filler

/-! ## 1. Perturbation of a local parametrix -/

section Perturb

variable {P : Type*} [TopologicalSpace P] {E F : ScBanach} {T T' : P → ScOperator E F} {p₀ : P} {m : ℕ} {c : P → E m →L[ℝ] E m} {c' : P → F m →L[ℝ] F m}

/-- **A small change of the operators** goes into the small remainders. -/
def _root_.SFT.Fredholm.LocalPar.perturb (H : LocalPar T p₀ m c c') (h0 : T' p₀ m = T p₀ m) (h : Tendsto (fun p => ‖T' p m - T p m‖) (𝓝 p₀) (𝓝 0)) : LocalPar T' p₀ m c c' where
  N := H.N
  N' := H.N'
  K := H.K
  R := H.R
  SL p := H.SL p + H.N p ∘L (T' p m - T p m)
  SR p := H.SR p + (T' p m - T p m) ∘L H.N p
  bdd_N := H.bdd_N
  bdd_N' := H.bdd_N'
  bdd_K := H.bdd_K
  bdd_R := H.bdd_R
  small_SL := by
    obtain ⟨C, hC⟩ := H.bdd_N
    refine squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _) (g := fun p => ‖H.SL p‖ + C * ‖T' p m - T p m‖) ?_ (by simpa using H.small_SL.add (h.const_mul C))
    filter_upwards [hC] with p hp
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))))
  small_SR := by
    obtain ⟨C, hC⟩ := H.bdd_N
    refine squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _) (g := fun p => ‖H.SR p‖ + ‖T' p m - T p m‖ * C) ?_ (by simpa using H.small_SR.add (h.mul_const C))
    filter_upwards [hC] with p hp
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))))
  SL_self := by rw [H.SL_self, h0]; simp
  SR_self := by rw [H.SR_self, h0]; simp
  incl_N := H.incl_N
  left := by
    filter_upwards [H.left] with p hp x
    have e : H.N p (T' p m x) = H.N p (T p m x) + H.N p ((T' p m - T p m) x) := by rw [← map_add]; simp
    rw [e, hp]; simp only [add_apply, ContinuousLinearMap.comp_apply]; abel
  right := by
    filter_upwards [H.right] with p hp y
    have e : T' p m (H.N p y) = T p m (H.N p y) + (T' p m - T p m) (H.N p y) := by simp
    rw [e, hp]; simp only [add_apply, ContinuousLinearMap.comp_apply]; abel

end Perturb

/-! ## 2. The local parametrix near the ends -/

section Main

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set P} {Φ : NeckFrame P E (SFT.Orbit.Tgt ι) K}
  {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} (hN : IsNeckFrame N Dx Dy Φ) {T : ℝ} (hC : IsCRNeck N Dx Dy T) (hK : IsCompact K) (hK0 : K ∈ 𝓝 (0 : P))
  (h1 : (0 : P) ∈ N.D ∩ N.C) (ha : N.a 0 = 0)
  {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hgap : ∀ m, δ m < Φ.gap)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))

/-- **The multiplication with the cut-off function** `χ(s - σ)`, which is `0` for `s ≤ σ + 3` and `1` for `s ≥ σ + 4`, at both ends. -/
def IsCutOp {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} (σ : ℝ) (c : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m) : Prop :=
  ∀ (hk : 2 ≤ ℓ + m) x f, IsRep hk x f → IsRep hk (c x) fun b y => cutAt 3 (y.1 - σ) • f b y

include hC h1 ha in
/-- The operators `𝓛'_v` are bounded, uniformly near `0`. -/
lemma exists_linGlued_le (m : ℕ) : ∃ C, ∃ s > 0, ∀ v ∈ N.D ∩ N.C, ‖v‖ < s → ‖linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m‖ ≤ C := by
  obtain ⟨C, hC0, s, hs, g1⟩ := exists_uniform_bound (N.isOpen_D.mem_nhds h1.1) (T := fun v => linFill N Dx Dy hℓ δ h0 hmono hβ hh v m) ((isScFam_linFill N Dx Dy hℓ δ h0 hmono hβ hh 0).famC m)
  obtain ⟨s', hs', g2⟩ := linGlued_close hℓ δ h0 hmono hβ hh hC h1.1 ha m one_pos
  refine ⟨C + 1, min s s', lt_min hs hs', fun v hv hvs => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_⟩
  have h2 := g1 v (hvs.trans_le (min_le_left _ _)) x
  have h3 := g2 v hv (hvs.trans_le (min_le_right _ _)) x
  have e : linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m x = linFill N Dx Dy hℓ δ h0 hmono hβ hh v m x - (linFill N Dx Dy hℓ δ h0 hmono hβ hh v m x - linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m x) := by abel
  rw [e, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add h2 h3)

include h1 ha in
/-- `R(v)` is large near `0`. -/
lemma exists_length_ge (M : ℝ) : ∃ s > 0, ∀ v, ‖v‖ < s → N.a v ≠ 0 → M ≤ glLength (N.a v) := by
  obtain ⟨s, hs, g⟩ := exists_exp_small N h1.1 ha one_pos (Real.exp_pos (-(M / 2)))
  refine ⟨s, hs, fun v hv hav => ?_⟩
  have := Real.exp_le_exp.1 (g v hv hav)
  linarith

include hN hC hK hK0 ha hgap in
/-- **The uniform local parametrix of the operators `𝓛'_v`**, `v ∈ D ∩ C` near `0`, on every level `m`, for all `σ ≥ σ₀`. -/
theorem exists_localPar_linGlued (m : ℕ) : ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∀ (c : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
    (c' : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m), IsCutOp σ c → IsCutOp σ c' →
    Nonempty (LocalPar (fun v : ↥(N.D ∩ N.C) => linGlued N Dx Dy hℓ δ h0 hmono hβ hh v) ⟨0, h1⟩ m (fun _ => c) fun _ => c') := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨ε, hε, hε'⟩ := Φ.exists_isRadius hK
  obtain ⟨σ₀, hσ₀, hrem⟩ := exists_rem (h0 := h0) hh (m + 2) hε
  refine ⟨σ₀, hσ₀, fun σ hσ c c' hc hc' => ?_⟩
  obtain ⟨r, u1, u2, u3⟩ := hrem σ hσ
  have hr : Φ.IsRem (δ (m + 2)) r := ⟨u1, ⟨ε, hε', u2⟩, weight_pos h0 hmono _⟩
  have hd1 : 0 < δ m := weight_pos h0 hmono m
  have hd2 : δ m < δ (m + 1) := hmono (by omega)
  have hd3 : δ (m + 1) < δ (m + 2) := hmono (by omega)
  obtain ⟨C, s₁, hs₁, g1⟩ := exists_linGlued_le hC h1 ha hℓ δ h0 hmono hβ hh m
  obtain ⟨s₂, hs₂, g2⟩ := exists_length_ge (N := N) h1 ha (14 + 2 * σ)
  obtain ⟨s₃, hs₃, g3⟩ := Metric.mem_nhds_iff.1 hK0
  set s := min s₁ (min s₂ s₃)
  have hs : 0 < s := lt_min hs₁ (lt_min hs₂ hs₃)
  let Λ₀ : Type := {v : P // v ∈ N.D ∩ N.C ∧ ‖v‖ < s ∧ N.a v = 0}
  let Λ₁ : Type := {v : P // v ∈ N.D ∩ N.C ∧ ‖v‖ < s ∧ N.a v ≠ 0}
  have m0 : ∀ l : Λ₀, l.1 ∈ K := fun l => g3 (mem_ball_zero_iff.2 (l.2.2.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have m1 : ∀ l : Λ₁, l.1 ∈ K := fun l => g3 (mem_ball_zero_iff.2 (l.2.2.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hR : ∀ l : Λ₁, 14 ≤ glLength (N.a l.1) - 2 * σ := fun l => by
    have := g2 l.1 (l.2.2.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) l.2.2.2
    linarith
  have r0 := isReading_free hN hℓ δ h0 hmono hβ hh (hσ₀.trans hσ) u3 hK hr m0 hk hd1 hd2 hd3 (hgap _) ⟨C, fun l => g1 _ l.2.1 (l.2.2.1.trans_le (min_le_left _ _))⟩ fun l => l.2.2.2
  have r1 := isReading_neck hN hℓ δ h0 hmono hβ hh (hσ₀.trans hσ) u3 hC hK hr m1 hk hd1 hd2 hd3 (hgap _) ⟨C, fun l => g1 _ l.2.1 (l.2.2.1.trans_le (min_le_left _ _))⟩ (fun l => l.2.1) (fun l => l.2.2.2) hR
  obtain ⟨N₀, N₀', K₀, R₀, ⟨C₀, b0⟩, i0, j0, k0⟩ := exists_neckPar hk (hσ₀.trans hσ) _ _ r0 (hc _) (hc' _)
  obtain ⟨N₁, N₁', K₁, R₁, ⟨C₁, b1⟩, i1, j1, k1⟩ := exists_neckPar hk (hσ₀.trans hσ) _ _ r1 (hc _) (hc' _)
  classical
  -- the two families together
  let glue : ∀ {X : Type} [Zero X], (Λ₀ → X) → (Λ₁ → X) → ↥(N.D ∩ N.C) → X := fun A B v =>
    if h : ‖v.1‖ < s then (if h' : N.a v.1 = 0 then A ⟨v.1, v.2, h, h'⟩ else B ⟨v.1, v.2, h, h'⟩) else 0
  have hev : ∀ᶠ v : ↥(N.D ∩ N.C) in 𝓝 ⟨0, h1⟩, ‖v.1‖ < s := (continuous_subtype_val.norm.tendsto _).eventually (gt_mem_nhds (by simpa using hs))
  have bd : ∀ {X : Type} [NormedAddCommGroup X] (A : Λ₀ → X) (B : Λ₁ → X), (∀ l, ‖A l‖ ≤ C₀) → (∀ l, ‖B l‖ ≤ C₁) → ∀ᶠ v in 𝓝 (⟨0, h1⟩ : ↥(N.D ∩ N.C)), ‖glue A B v‖ ≤ max C₀ C₁ := fun A B hA hB => by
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

include hC ha in
/-- `‖𝓛_v - 𝓛'_v‖ → 0` in the operator norm. -/
lemma tendsto_linFill_sub (m : ℕ) : Tendsto (fun v : ↥(N.D ∩ N.C) => ‖linFill N Dx Dy hℓ δ h0 hmono hβ hh v m - linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m‖) (𝓝 ⟨0, h1⟩) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨s, hs, g⟩ := linGlued_close hℓ δ h0 hmono hβ hh hC h1.1 ha m (half_pos hε)
  have hev : ∀ᶠ v : ↥(N.D ∩ N.C) in 𝓝 ⟨0, h1⟩, ‖v.1‖ < s := (continuous_subtype_val.norm.tendsto _).eventually (gt_mem_nhds (by simpa using hs))
  filter_upwards [hev] with v hv
  rw [dist_zero_right, norm_norm]
  exact (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le (g v.1 v.2 hv)).trans_lt (half_lt_self hε)

include hC h1 ha in
lemma linFill_eq_linGlued_zero (m : ℕ) : linFill N Dx Dy hℓ δ h0 hmono hβ hh 0 m = linGlued N Dx Dy hℓ δ h0 hmono hβ hh 0 m := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs, g⟩ := linGlued_close hℓ δ h0 hmono hβ hh hC h1.1 ha m hε
  rw [zero_add]
  exact ContinuousLinearMap.opNorm_le_bound _ hε.le (g 0 h1 (by simpa using hs))

include hN hC hK hK0 ha hgap in
/-- **The uniform local parametrix of the filled operators `𝓛_v`**, `v ∈ D ∩ C` near `0`, on every level `m`, for all `σ ≥ σ₀`; `a(v) = 0` and `a(v) ≠ 0` together. -/
theorem exists_localPar_linFill (m : ℕ) : ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∀ (c : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
    (c' : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m), IsCutOp σ c → IsCutOp σ c' →
    Nonempty (LocalPar (fun v : ↥(N.D ∩ N.C) => linFill N Dx Dy hℓ δ h0 hmono hβ hh v) ⟨0, h1⟩ m (fun _ => c) fun _ => c') := by
  obtain ⟨σ₀, hσ₀, H⟩ := exists_localPar_linGlued hN hC hK hK0 h1 ha hℓ δ h0 hmono hgap hβ hh m
  exact ⟨σ₀, hσ₀, fun σ hσ c c' hc hc' => ⟨(H σ hσ c c' hc hc').some.perturb (linFill_eq_linGlued_zero hC h1 ha hℓ δ h0 hmono hβ hh m) (tendsto_linFill_sub hC h1 ha hℓ δ h0 hmono hβ hh m)⟩⟩

end Main

end SFT.Filler
