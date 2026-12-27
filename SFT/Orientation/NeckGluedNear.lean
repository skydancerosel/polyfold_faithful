import SFT.Orientation.NeckTail
import SFT.Orientation.NeckFill

/-!
# The operator of a glued surface is near the operator with the necks

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

`T' (P (k, ξ)) = (D' ⊕ N_S) T (k, ξ + σ k)` defines an operator `P` on `X`; here `σ k` is a section which vanishes in the necks. The operator `T_R` is the one on `X` with the operator of the model in the necks.

* `pairG`, `endK`: the forms read at a pair of punctures, and the compact difference between the operator on `X` and the operators of the cylinders.
* `NeckSurf.val_endK`: the values of `endK` in the necks.
* **`exists_glued_near`**: `‖P - T_R‖ ≤ ε`, if the necks are long and the coefficients of `D'` are near `S(t)` in the necks, with the factor `e^{δR}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. The operator of the cylinder is local -/

section Local

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {S : SmLoop V} {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

theorem cylS_congr (hk : 2 ≤ k) {u v : Mdl.Sp V (k + 1) hδ} {q : ℝ × ℝ} (h : ∀ᶠ p in 𝓝 q, Mdl.val (show 2 ≤ k + 1 by omega) u p = Mdl.val (show 2 ≤ k + 1 by omega) v p) : Mdl.val hk (cylS J S k hδ u) q = Mdl.val hk (cylS J S k hδ v) q := by
  have e := fun w => val_dOpG hk J (isCoef_matS S.2.2) (Y := fun p => S.1 (p.2 : S¹)) (fun _ _ _ => rfl) (d := δ) (hd := hδ) w q
  have h' : Mdl.val (show 2 ≤ k + 1 by omega) u =ᶠ[𝓝 q] Mdl.val (show 2 ≤ k + 1 by omega) v := h
  exact (e u).trans (Eq.trans (by rw [h'.fderiv_eq, h'.self_of_nhds]) (e v).symm)

variable (J S k hδ) in
/-- The operators of the two cylinders at a pair. -/
def cylP : P (finrank ℝ V) (k + 1) hδ →L[ℝ] P (finrank ℝ V) k hδ := (cylS J S k hδ).prodMap (cylS J S k hδ)

theorem B_cylP (r : ℝ) (u : P (finrank ℝ V) (k + 1) hδ) : B _ k hδ r (cylP J S k hδ u) = cylP J S k hδ (B _ (k + 1) hδ r u) := pair_B r (isCoef_matS S.2.2) (isCoef_matS S.2.2) u

theorem cmp_cylP (b : Bool) (y : P (finrank ℝ V) (k + 1) hδ) : NeckSurf.cmp b (cylP J S k hδ y) = cylS J S k hδ (NeckSurf.cmp b y) := by cases b <;> rfl

/-- **The terms beyond the middle of a long neck are small**: the terms of order zero, if `G` is small with the factor `e^{δR}`, and the tail of a compact operator. -/
theorem exists_tail_small [FiniteDimensional ℝ (kerLoops J S.1)] (hk : 2 ≤ k) {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) {μ : (ℝ → ℝ) → ℝ} {lam : Mdl.Sp V (k + 1) hδ →L[ℝ] kerLoops J S.1} (hl : IsAverage (b := Mdl.bas V) S.2.2 lam μ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : E →L[ℝ] P (finrank ℝ V) (k + 1) hδ) (κ : E →L[ℝ] kerLoops J S.1) {K : E →L[ℝ] P (finrank ℝ V) k hδ} (hK : IsCompactOperator K) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ (G : ℝ × ℝ → V →L[ℝ] V) (hG : IsCoefMat (matG G)), (∀ i l, CkLe k (c * Real.exp (-(δ * R))) (matG G i l)) → (∀ p, 4 < |p.1| → G p = 0) →
      ‖loc R (tailC V k hδ) ∘L (loc R (winN h lam hG) ∘L r + winK (hδ := hδ) h hG R ∘L κ - K)‖ ≤ ε := by
  obtain ⟨C₀, c0, b0⟩ := norm_tailC_le (V := V) (hδ := hδ) hk
  obtain ⟨C₁, c1, b1⟩ := exists_winN_bound k hδ h hk hl
  obtain ⟨C₂, c2, b2⟩ := exists_winK_bound J S k hδ h
  set M := C₀ * (C₁ * ‖r‖ + C₂ * ‖κ‖) with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨R₁, h1⟩ := eventually_atTop.1 ((tendsto_tailC (V := V) (hδ := hδ) hk hK).eventually_lt_const (half_pos hε))
  refine ⟨ε / (2 * (M + 1)), by positivity, max R₁ 3, fun R hR G hG hG' hz => ?_⟩
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR3 : 3 ≤ R := (le_max_right _ _).trans hR
  set c := ε / (2 * (M + 1)) with hc
  have hc0 : 0 < c := by positivity
  have e1 : Real.exp (δ * R) * (c * Real.exp (-(δ * R))) = c := by
    have : Real.exp (δ * R) * Real.exp (-(δ * R)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination c * this
  have e2 : c * Real.exp (-(δ * R)) ≤ c := mul_le_of_le_one_right hc0.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hδ (by linarith))))
  have n1 := (b1 G hG _ (by positivity) hG' hz R hR3).trans (mul_le_mul_of_nonneg_left e2 c1)
  have n2 := b2 G hG _ (by positivity) hG' R (by linarith)
  rw [e1] at n2
  have n3 : ‖loc R (tailC V k hδ) ∘L (loc R (winN h lam hG) ∘L r + winK (hδ := hδ) h hG R ∘L κ)‖ ≤ M * c := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (b0 R (by linarith)) ((norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right n1 (norm_nonneg _))) ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right n2 (norm_nonneg _))))) (norm_nonneg _) c0).trans (le_of_eq ?_))
    rw [hM]; ring
  have n4 : M * c ≤ ε / 2 := by
    rw [hc, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  rw [ContinuousLinearMap.comp_sub]
  refine (norm_sub_le _ _).trans ?_
  linarith [h1 R hR1]

end Local

/-! ## 2. The forms read at a pair of punctures -/

section Read

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ℓ m : ℕ} {hB : B.IsMatched} {δ : ℝ} {J : ComplexStr V} {S : SmLoop V}

/-- `2 χ Λ' ξ(∂_s)` in the coordinates of the puncture. -/
def readG (Φ : B.Frame V A) (C : Φ.EndCut) (hℓ : 2 ≤ ℓ) (m : ℕ) (eδ : W.w m Φ.x = δ) (hδ : 0 ≤ δ) : (B.sp ℓ hℓ) m →L[ℝ] Mdl.Sp V (ℓ + m) hδ := (NeckSurf.exists_readForm' Φ C.χ hℓ m eδ hδ).choose

theorem val_readG (Φ : B.Frame V A) (C : Φ.EndCut) (hℓ : 2 ≤ ℓ) (m : ℕ) (eδ : W.w m Φ.x = δ) (hδ : 0 ≤ δ) (ξ p) : Mdl.val (show 2 ≤ ℓ + m by omega) (readG Φ C hℓ m eδ hδ ξ) p = Frame.rd Φ.φ (fun y => (2 * C.χ.χ y) • Φ.Λ' y (B.ev hℓ m y ξ (X.ds Φ.φ y))) p := (NeckSurf.exists_readForm' Φ C.χ hℓ m eδ hδ).choose_spec ξ p

/-- The forms read at a pair of punctures. -/
def pairG {Φ : Bool → B.Frame V A} (C : ∀ b, (Φ b).EndCut) (hℓ : 2 ≤ ℓ) (m : ℕ) (eδ : ∀ b, W.w m (Φ b).x = δ) (hδ : 0 ≤ δ) : (B.sp ℓ hℓ) m →L[ℝ] P (finrank ℝ V) (ℓ + m) hδ :=
  (readG (Φ true) (C true) hℓ m (eδ true) hδ).prod (-(reflN _ _ hδ ∘L readG (Φ false) (C false) hℓ m (eδ false) hδ))

/-- The difference between the operator on `X` and the operators of the cylinders at a pair of punctures. -/
def endK {Φ : Bool → B.Frame V A} {C : ∀ b, (Φ b).EndCut} {hℓ : 2 ≤ ℓ} {hδ : 0 ≤ δ} (J : ComplexStr V) (S : SmLoop V) (E : ∀ b, EndTriple (Φ b) (C b) hB hℓ m hδ) (eδ : ∀ b, W.w m (Φ b).x = δ) (D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)) :
    (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] P (finrank ℝ V) (ℓ + m) hδ :=
  pairG C hℓ m eδ hδ ∘L (D m ∘L (E true).pairE (E false) - (E true).pairF (E false) ∘L cylP J S (ℓ + m) hδ) ∘L (E true).pairR (E false)

end Read

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) {ℓ m : ℕ} {δ : 𝒩 → ℝ} {hδ : ∀ i, 0 ≤ δ i}
  {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {eδ : ∀ b i, W.w m (Φ b i).x = δ i} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [Fintype 𝒩] [DecidableEq 𝒩]
  {C : ∀ b i, (Φ b i).EndCut} (E : ∀ b i, EndTriple (Φ b i) (C b i) hB hℓ m (hδ i))

/-- The parts `s > R - 6` of the ends are in the part where the cut-off function is `1`, and off the support of the cut-off function at the other puncture of the pair. -/
def FarEnds (Φ : Bool → ∀ i, B.Frame (V i) A) (C : ∀ b i, (Φ b i).EndCut) (R : 𝒩 → ℝ) : Prop :=
  ∀ b i, ∀ y ∈ cap (Φ b i) (R i - 6), (C b i).χ.χ y = 1 ∧ y ∉ tsupport (C (!b) i).χ.χ

/-- The ends `s > r` are contained in a given neighbourhood of the puncture for large `r`. -/
theorem _root_.SFT.EndSystem.EndBundle.Frame.exists_cap_subset {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) {U : Set X.S} (hU : U ∈ 𝓝 Φ.x) : ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → cap Φ r ⊆ U := by
  have h1 : Φ.φ.symm ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
    have := Φ.φ.continuousAt_symm (Φ.φ.map_source Φ.hφ.1)
    rw [Φ.hφ.2.1] at this
    exact this.preimage_mem_nhds (by rwa [← Φ.hφ.2.1, Φ.φ.left_inv Φ.hφ.1])
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
  have h3 : Tendsto (fun r : ℝ => Real.exp (-2 * Real.pi * r)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by nlinarith [Real.pi_pos])).2 tendsto_id)
  obtain ⟨r₀, h4⟩ := eventually_atTop.1 (h3.eventually_lt_const hε)
  refine ⟨r₀, fun r hr y hy => ?_⟩
  have h5 := h2 (show Φ.φ y ∈ ball (0 : ℂ) ε from mem_ball_zero_iff.2 (hy.2.trans (h4 r hr)))
  rwa [mem_preimage, Φ.φ.left_inv hy.1] at h5

/-- **For long necks** the ends are in the part where the cut-off functions are `1`. -/
theorem exists_farEnds (hx : ∀ i, (Φ true i).x ≠ (Φ false i).x) (hΓ : ∀ b i, (Φ b i).x ∈ W.Γ) (h1 : ∀ b i, (C b i).χ.χ (Φ b i).x = 1) : ∃ r₀ : ℝ, ∀ R : 𝒩 → ℝ, (∀ i, r₀ ≤ R i) → FarEnds Φ C R := by
  have h2 : ∀ (b : Bool) (i : 𝒩), ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → cap (Φ b i) r ⊆ {y | (C b i).χ.χ y = 1 ∧ y ∉ tsupport (C (!b) i).χ.χ} := fun b i => by
    refine (Φ b i).exists_cap_subset ?_
    have h3 : (Φ b i).x ∉ tsupport (C (!b) i).χ.χ := fun h => by
      have h4 := (Φ (!b) i).pt _ ((C (!b) i).χ.supp h) (Or.inl (hΓ b i))
      cases b
      · exact hx i h4.symm
      · exact hx i h4
    filter_upwards [(C b i).χ.near _ (Or.inl (hΓ b i)), (isClosed_tsupport (C (!b) i).χ.χ).isOpen_compl.mem_nhds h3] with y hy hy'
    exact ⟨hy.trans (h1 b i), hy'⟩
  choose r₀ hr using h2
  refine ⟨∑ b, ∑ i, |r₀ b i| + 6, fun R hR b i y hy => hr b i (R i - 6) ?_ hy⟩
  have a1 : |r₀ b i| ≤ ∑ i, |r₀ b i| := Finset.single_le_sum (f := fun i => |r₀ b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have a2 : ∑ i, |r₀ b i| ≤ ∑ b, ∑ i, |r₀ b i| := Finset.single_le_sum (f := fun b => ∑ i, |r₀ b i|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  linarith [hR i, le_abs_self (r₀ b i)]

/-- The points of the end are given by the coordinates of the neck. -/
theorem exists_ed' {b : Bool} {i : 𝒩} {z : X.S} (hz : z ∈ cap (Φ b i) (R i - 6)) (hW : z ∉ W.pts) : ∃ q : ℝ × ℝ, R i - 6 < (pos b (R i) q).1 ∧ N.ed b i q = z := by
  obtain ⟨p, hpU, hp, hpy⟩ := (Φ b i).exists_cyl (N.sub b i hz) hW
  have h1 : R i - 6 < p.1 := (polar_mem_cap (hp ▸ (Φ b i).φ.map_source hz.1)).1 (hpy ▸ hz)
  obtain ⟨q, rfl⟩ : ∃ q, pos b (R i) q = p := by
    cases b
    · exact ⟨(R i - p.1, -p.2), Prod.ext (by change R i - (R i - p.1) = p.1; ring) (neg_neg _)⟩
    · exact ⟨(p.1 - R i, p.2), Prod.ext (by change p.1 - R i + R i = p.1; ring) rfl⟩
  exact ⟨q, h1, hpy⟩

variable (hC : FarEnds Φ C R)

include hC in
theorem val_pairG (b : Bool) (i : 𝒩) (h) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (pairG (fun b => C b i) hℓ m (fun b => eδ b i) (hδ i) h))) q = Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i h))) q := by
  have hk : 2 ≤ ℓ + m := by omega
  have key : Mdl.val hk (readG (Φ b i) (C b i) hℓ m (eδ b i) (hδ i) h) (pos b (R i) q) = Mdl.val hk (N.rdF hδ hℓ eδ b i h) (pos b (R i) q) := by
    rw [val_readG, Frame.rd, if_pos (N.mem b i _ hq), N.val_rdF hδ hℓ eδ b i h hq]
    refine congrArg (· • _) ?_
    exact (congrArg (2 * ·) (hC b i (N.ed b i q) ((ed_mem_cap (N := N) hq).2 hq)).1).trans (mul_one 2)
  rw [← val_endC, ← val_endC]
  cases b
  · refine ((congrArg (Mdl.valL hk _) (map_neg (reflN _ _ (hδ i)) _)).trans (map_neg _ _)).trans (Eq.trans ?_ ((congrArg (Mdl.valL hk _) (map_neg (reflN _ _ (hδ i)) _)).trans (map_neg _ _)).symm)
    refine congrArg Neg.neg ?_
    change Mdl.val hk (reflN _ _ _ (reflN _ _ _ _)) _ = Mdl.val hk (reflN _ _ _ (reflN _ _ _ _)) _
    rw [reflN_reflN, reflN_reflN]; exact key
  · exact key

include hC in
theorem val_pairR (b : Bool) (i : 𝒩) (h) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) ((E true i).pairR (E false i) h))) q = (Φ b i).Λ' (N.ed b i q) (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) h) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have key : Mdl.val hk ((E b i).r h) (pos b (R i) q) = (Φ b i).Λ' (N.ed b i q) (sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) h) := by
    rw [(E b i).r_apply, Frame.rd, if_pos (N.mem b i _ hq)]
    exact (congrArg (· • _) (hC b i (N.ed b i q) ((ed_mem_cap (N := N) hq).2 hq)).1).trans (one_smul ℝ _)
  rw [← val_endC]
  cases b
  · refine Eq.trans ?_ key
    change Mdl.val hk (reflN _ _ _ (reflN _ _ _ _)) _ = _
    rw [reflN_reflN]; rfl
  · exact key

include hC in
/-- The section of a pair at a puncture. -/
theorem sev_pairE_ed (b : Bool) (i : 𝒩) (u : P (finrank ℝ (V i)) (ℓ + m + 1) (hδ i)) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) ((E true i).pairE (E false i) u) = (Φ b i).Λ (N.ed b i q) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) u)) q) := by
  have hc := hC b i (N.ed b i q) ((ed_mem_cap (N := N) hq).2 hq)
  have key : sev hB (hℓ.trans (Nat.le_succ ℓ)) m (N.ed b i q) ((E b i).e (endC b u)) = (Φ b i).Λ (N.ed b i q) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) u)) q) := by
    rw [(E b i).e_apply, Frame.push, hc.1, one_smul, φ_ed hq, Mdl.pval_expPolar, val_endC]
  rw [EndTriple.pairE_apply, map_add]
  cases b
  · rw [(E true i).e_off _ hc.2, zero_add]; exact key
  · rw [(E false i).e_off _ hc.2, add_zero]; exact key

include hC in
/-- The form of a pair, read at a puncture. -/
theorem nz_pairF (b : Bool) (i : 𝒩) (z : P (finrank ℝ (V i)) (ℓ + m) (hδ i)) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) :
    Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i ((E true i).pairF (E false i) z)))) q = Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) z)) q := by
  have hc := hC b i (N.ed b i q) ((ed_mem_cap (N := N) hq).2 hq)
  have off : B.ev hℓ m (N.ed b i q) ((E (!b) i).f (endC (!b) z)) = 0 := by rw [(E (!b) i).f_apply, (Φ (!b) i).pushF_off _ _ _ hc.2, smul_zero]
  have e1 : B.ev hℓ m (N.ed b i q) ((E true i).pairF (E false i) z) (X.ds (Φ b i).φ (N.ed b i q)) = sg b • (1 / 2 : ℝ) • (Φ b i).Λ (N.ed b i q) (Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) z)) q) := by
    rw [ev_pairF, ← val_endC]
    cases b
    · rw [show B.ev hℓ m (N.ed false i q) ((E true i).f (endC true z)) = 0 from off, zero_sub, _root_.neg_apply, N.ev_f_ed E (fun b i y hy => (hC b i y hy).1) false i _ hq]
      exact (neg_one_smul ℝ _).symm
    · rw [show B.ev hℓ m (N.ed true i q) ((E false i).f (endC false z)) = 0 from off, sub_zero, N.ev_f_ed E (fun b i y hy => (hC b i y hy).1) true i _ hq]
      exact (one_smul ℝ _).symm
  rw [N.val_nz hδ hℓ eδ b i _ hq, e1, map_smul, map_smul, (Φ b i).inv _ (ed_mem_U hq) (ed_notMem hq), smul_comm (2 : ℝ), smul_smul, smul_smul]
  cases b <;> norm_num [sg, smul_smul]

variable {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)

include hC hD in
/-- **The values of `endK` in the necks**: the operator on `X`, read there, is the operator of the cylinder and `endK`. -/
theorem val_endK (b : Bool) (i : 𝒩) (h) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i (D m h)))) q =
    Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (endK (J i) (S i) (fun b => E b i) (fun b => eδ b i) D h))) q +
      Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (cylP (J i) (S i) (ℓ + m) (hδ i) ((E true i).pairR (E false i) h)))) q := by
  have hk : 2 ≤ ℓ + m := by omega
  set u := (E true i).pairR (E false i) h with hu
  have hW := ed_notMem (N := N) hq
  have e1 : (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z ((E true i).pairE (E false i) u - h)) =ᶠ[𝓝 (N.ed b i q)] fun _ => 0 := by
    have h1 : cap (Φ b i) (R i - 6) ∈ 𝓝 (N.ed b i q) := (isOpen_cap _).mem_nhds ((ed_mem_cap (N := N) hq).2 hq)
    filter_upwards [h1, EndSystem.eventually_notMem hW] with z hz hzW
    obtain ⟨p, hp, rfl⟩ := exists_ed' N hz hzW
    rw [map_sub, N.sev_pairE_ed E hC b i u hp, hu, N.val_pairR E hC b i h hp, N.frame_sev hB hℓ b i h hp, sub_self]
  have e2 : B.ev hℓ m (N.ed b i q) (D m ((E true i).pairE (E false i) u)) = B.ev hℓ m (N.ed b i q) (D m h) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, hD]; exact cr_eventually_zero e1
  have e3 : Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i (D m ((E true i).pairE (E false i) u))))) q = Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i (D m h)))) q := by
    rw [N.val_nz hδ hℓ eδ b i _ hq, N.val_nz hδ hℓ eδ b i _ hq, e2]
  have e4 := N.val_pairG (hδ := hδ) (eδ := eδ) hC b i (D m ((E true i).pairE (E false i) u) - (E true i).pairF (E false i) (cylP (J i) (S i) (ℓ + m) (hδ i) u)) hq
  have e5 : ∀ y y' : P (finrank ℝ (V i)) (ℓ + m) (hδ i), Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (y - y'))) q = Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) y)) q - Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) y')) q := fun y y' => by
    rw [map_sub, ← cmpL_apply, map_sub, cmpL_apply, cmpL_apply]; exact (Mdl.valL hk q).map_sub _ _
  rw [map_sub (N.nz hδ hℓ eδ i), e5, e3, N.nz_pairF E hC b i _ hq] at e4
  exact (sub_eq_iff_eq_add.1 e4.symm)

/-! ## 3. The difference to the operator with the necks -/

variable {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1} {μ : 𝒩 → (ℝ → ℝ) → ℝ} (hl : ∀ i, IsAverage (b := Mdl.bas (V i)) (S i).2.2 (lam i) (μ i))

include hC hD hl in
/-- **The part beyond the middle of the neck `i`**, for the section `ξ + σ` with `σ = 0` in the necks: it is the operator of the model with the tail of `endK`, the tail of the form `c` of the constants, and the terms with `G`. -/
theorem tail_eq (i : 𝒩) {G : ℝ × ℝ → V i →L[ℝ] V i} (hG : IsCoefMat (matG G)) (hz : ∀ p, 4 < |p.1| → G p = 0) (k : kerLoops (J i) (S i).1) (ξ σ : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (hσ : ∀ b, ∀ y ∈ cap (Φ b i) (R i - 6), sev hB (hℓ.trans (Nat.le_succ ℓ)) m y σ = 0) (c : (B.sp ℓ hℓ) m) :
    SFT.Orientation.loc (R i) (tailC (V i) (ℓ + m) (hδ i)) ((SFT.Orientation.B _ _ (hδ i) (R i)).symm (midV (R := R) hM lam i hG (N.ny hδ hB hℓ eδ i (ξ + σ)) k) - N.nz hδ hℓ eδ i (D m ξ + c)) =
      SFT.Orientation.loc (R i) (nN hM (Mdl.bas (V i)) (S i).2.2 (lam i)) ((E true i).pairR (E false i) ξ) +
        SFT.Orientation.loc (R i) (tailC (V i) (ℓ + m) (hδ i)) (SFT.Orientation.loc (R i) (winN hM (lam i) hG) ((E true i).pairR (E false i) ξ) + winK (hδ := hδ i) hM hG (R i) k - endK (J i) (S i) (fun b => E b i) (fun b => eδ b i) D ξ - pairG (fun b => C b i) hℓ m (fun b => eδ b i) (hδ i) c) := by
  have hk : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + m + 1 := by omega
  set Br := SFT.Orientation.B (finrank ℝ (V i)) (ℓ + m) (hδ i) (R i) with hBr
  set y := SFT.Orientation.B _ _ (hδ i) (R i) (N.ny hδ hB hℓ eδ i (ξ + σ)) with hy
  set y' := SFT.Orientation.B _ _ (hδ i) (R i) ((E true i).pairR (E false i) ξ) with hy'
  -- both pairs have the same values in the neck
  have v0 : ∀ b (q : ℝ × ℝ), R i - 6 < (pos b (R i) q).1 → Mdl.val hk1 (cmp b y) q = Mdl.val hk1 (cmp b y') q := fun b q hq => by
    rw [hy, hy', N.val_ny hδ hB hℓ eδ b i _ hq, N.val_pairR E hC b i ξ hq, map_add, hσ b _ ((ed_mem_cap (N := N) hq).2 hq), add_zero]
  have p1 : ∀ q : ℝ × ℝ, -6 < q.1 → R i - 6 < (pos true (R i) q).1 := fun q h => by change R i - 6 < q.1 + R i; linarith
  have p2 : ∀ q : ℝ × ℝ, q.1 < 6 → R i - 6 < (pos false (R i) q).1 := fun q h => by change R i - 6 < R i - q.1; linarith
  have w0 : wide₂ _ (ℓ + m + 1) (hδ i) y = wide₂ _ (ℓ + m + 1) (hδ i) y' := by
    refine Prod.ext (Mdl.val_injective hk1 fun q => ?_) (Mdl.val_injective hk1 fun q => ?_)
    · refine (val_cutN hk1 mult_wideP y.1 q).trans (Eq.trans ?_ (val_cutN hk1 mult_wideP y'.1 q).symm)
      rcases le_or_gt q.1 (-6) with h | h
      · rw [wideP_zero h, zero_smul, zero_smul]
      · exact congrArg _ (v0 true q (p1 q h))
    · refine (val_cutN hk1 mult_wideM y.2 q).trans (Eq.trans ?_ (val_cutN hk1 mult_wideM y'.2 q).symm)
      rcases le_or_gt 6 q.1 with h | h
      · rw [wideM_zero h, zero_smul, zero_smul]
      · exact congrArg _ (v0 false q (p2 q h))
  have n0 : nN hM (Mdl.bas (V i)) (S i).2.2 (lam i) y = nN hM (Mdl.bas (V i)) (S i).2.2 (lam i) y' := by
    rw [← nN_cutM isEndCut_endCut (S i).2.2 hM (hl i) y, ← nN_cutM isEndCut_endCut (S i).2.2 hM (hl i) y']
    exact congrArg _ w0
  have n1 : winN hM (lam i) hG y = winN hM (lam i) hG y' := by
    rw [← winN_wide hM hk (hl i) hG hz]; exact congrArg (winN hM (lam i) hG) w0
  have n2 : tailC (V i) (ℓ + m) (hδ i) (nN hM (Mdl.bas (V i)) (S i).2.2 (lam i) y') = nN hM (Mdl.bas (V i)) (S i).2.2 (lam i) y' := by
    refine Prod.ext (Mdl.val_injective hk fun q => ?_) (Mdl.val_injective hk fun q => ?_)
    · refine (val_tailC hk _ q).1.trans ?_
      rcases le_or_gt |q.1| 1 with h | h
      · rw [tailP_one (abs_le.1 h).1, one_smul]
      · rw [show Mdl.val hk (nN hM (Mdl.bas (V i)) (S i).2.2 (lam i) y').1 q = 0 from val_nN_zero hM hk _ _ true h, smul_zero]
    · refine (val_tailC hk _ q).2.trans ?_
      rcases le_or_gt |q.1| 1 with h | h
      · rw [tailM_one (abs_le.1 h).2, one_smul]
      · rw [show Mdl.val hk (nN hM (Mdl.bas (V i)) (S i).2.2 (lam i) y').2 q = 0 from val_nN_zero hM hk _ _ false h, smul_zero]
  -- the operators of the cylinders and the operator on `X`
  have n3 : tailC (V i) (ℓ + m) (hδ i) (cylP (J i) (S i) (ℓ + m) (hδ i) y - Br (N.nz hδ hℓ eδ i (D m ξ + c))) = tailC (V i) (ℓ + m) (hδ i) (-Br (endK (J i) (S i) (fun b => E b i) (fun b => eδ b i) D ξ) - Br (pairG (fun b => C b i) hℓ m (fun b => eδ b i) (hδ i) c)) := by
    have key : ∀ b (q : ℝ × ℝ), R i - 6 < (pos b (R i) q).1 → Mdl.val hk (cmp b (cylP (J i) (S i) (ℓ + m) (hδ i) y - Br (N.nz hδ hℓ eδ i (D m ξ + c)))) q = Mdl.val hk (cmp b (-Br (endK (J i) (S i) (fun b => E b i) (fun b => eδ b i) D ξ) - Br (pairG (fun b => C b i) hℓ m (fun b => eδ b i) (hδ i) c))) q := fun b q hq => by
      have l1 : ∀ z z' : P (finrank ℝ (V i)) (ℓ + m) (hδ i), Mdl.val hk (cmp b (z - z')) q = Mdl.val hk (cmp b z) q - Mdl.val hk (cmp b z') q := fun z z' => by
        rw [← cmpL_apply, map_sub, cmpL_apply, cmpL_apply]; exact (Mdl.valL hk q).map_sub _ _
      have l2 : ∀ z : P (finrank ℝ (V i)) (ℓ + m) (hδ i), Mdl.val hk (cmp b (-z)) q = -Mdl.val hk (cmp b z) q := fun z => by
        rw [← cmpL_apply, map_neg, cmpL_apply]; exact (Mdl.valL hk q).map_neg _
      have l3 : ∀ z z' : P (finrank ℝ (V i)) (ℓ + m) (hδ i), Mdl.val hk (cmp b (z + z')) q = Mdl.val hk (cmp b z) q + Mdl.val hk (cmp b z') q := fun z z' => by
        rw [← cmpL_apply, map_add, cmpL_apply, cmpL_apply]; exact (Mdl.valL hk q).map_add _ _
      have c1 : Mdl.val hk (cmp b (cylP (J i) (S i) (ℓ + m) (hδ i) y)) q = Mdl.val hk (cmp b (cylP (J i) (S i) (ℓ + m) (hδ i) y')) q := by
        rw [cmp_cylP, cmp_cylP]
        refine cylS_congr hk ?_
        have o : ∀ᶠ p in 𝓝 q, R i - 6 < (pos b (R i) p).1 := by
          have hc : Continuous fun p : ℝ × ℝ => (pos b (R i) p).1 := by
            cases b
            · exact continuous_const.sub continuous_fst
            · exact continuous_fst.add continuous_const
          exact hc.continuousAt.eventually (lt_mem_nhds hq)
        exact o.mono fun p hp => v0 b p hp
      rw [l1, l1, l2, map_add, map_add, l3, N.val_endK (S := S) (eδ := eδ) E hC hD b i ξ hq, N.val_pairG (hδ := hδ) (eδ := eδ) hC b i c hq, B_cylP, c1]
      abel
    refine Prod.ext (Mdl.val_injective hk fun q => ?_) (Mdl.val_injective hk fun q => ?_)
    · refine (val_tailC hk _ q).1.trans (Eq.trans ?_ (val_tailC hk _ q).1.symm)
      rcases le_or_gt q.1 (-3) with h | h
      · rw [tailP_zero h, zero_smul, zero_smul]
      · exact congrArg _ (key true q (p1 q (by linarith)))
    · refine (val_tailC hk _ q).2.trans (Eq.trans ?_ (val_tailC hk _ q).2.symm)
      rcases le_or_gt 3 q.1 with h | h
      · rw [tailM_zero h, zero_smul, zero_smul]
      · exact congrArg _ (key false q (p2 q (by linarith)))
  refine Br.injective ?_
  have g1 : ∀ v, Br (SFT.Orientation.loc (R i) (tailC (V i) (ℓ + m) (hδ i)) v) = tailC (V i) (ℓ + m) (hδ i) (Br v) := fun v => by rw [SFT.Orientation.loc_apply, ContinuousLinearEquiv.apply_symm_apply]
  have g2 : midV (R := R) hM lam i hG (N.ny hδ hB hℓ eδ i (ξ + σ)) k = cylP (J i) (S i) (ℓ + m) (hδ i) y + nN hM (Mdl.bas (V i)) (S i).2.2 (lam i) y + (winN hM (lam i) hG y + winF hM hG (cutL (Mdl.bas (V i)) (J i) (ℓ + m) (hδ i) (S i).2.2 test_Psi k)) := by
    rw [midV, map_add (winF hM hG), ← hy]
    exact congrArg (· + _ + _) (B_cylP (J := J i) (S := S i) (R i) (N.ny hδ hB hℓ eδ i (ξ + σ)))
  have g3 : Br (winK (hδ := hδ i) hM hG (R i) k) = winF hM hG (cutL (Mdl.bas (V i)) (J i) (ℓ + m) (hδ i) (S i).2.2 test_Psi k) := Br.apply_symm_apply _
  rw [g1, map_add Br, g1, map_sub Br, Br.apply_symm_apply, SFT.Orientation.loc_apply, Br.apply_symm_apply, g2, n0, n1]
  simp only [map_sub Br, map_add Br, g3]
  rw [SFT.Orientation.loc_apply, Br.apply_symm_apply, ← hy']
  have g4 : cylP (J i) (S i) (ℓ + m) (hδ i) y + nN hM (Mdl.bas (V i)) (S i).2.2 (lam i) y' + (winN hM (lam i) hG y' + winF hM hG (cutL (Mdl.bas (V i)) (J i) (ℓ + m) (hδ i) (S i).2.2 test_Psi k)) - (Br (N.nz hδ hℓ eδ i (D m ξ + c))) =
      (cylP (J i) (S i) (ℓ + m) (hδ i) y - Br (N.nz hδ hℓ eδ i (D m ξ + c))) + nN hM (Mdl.bas (V i)) (S i).2.2 (lam i) y' + (winN hM (lam i) hG y' + winF hM hG (cutL (Mdl.bas (V i)) (J i) (ℓ + m) (hδ i) (S i).2.2 test_Psi k)) := by abel
  simp only [map_add] at g4 n3 ⊢
  rw [g4]
  simp only [map_add, map_sub, map_neg, n2] at n3 ⊢
  rw [n3]
  abel

end NeckSurf

/-! ## 4. The operator of the glued surface is near the operator with the necks -/

section Near

open NeckSurf

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {ℓ m : ℕ} {δ : 𝒩 → ℝ} {hδ : ∀ i, 0 ≤ δ i}
  {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {eδ : ∀ b i, W.w m (Φ b i).x = δ i} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [Fintype 𝒩] [DecidableEq 𝒩]
  {C : ∀ b i, (Φ b i).EndCut} (E : ∀ b i, EndTriple (Φ b i) (C b i) hB hℓ m (hδ i))

/-- **The operator of the glued surface is near the operator with the necks.** On `X` the operator `D` and the constants `k` with the forms `c₀ k` are given. If the necks are long and the coefficients of `D'` in the necks are near `S(t)`, with `ℓ + m` derivatives and the factor `e^{δR}`, then the operator `P` on `X` with `T' (P (k, ξ)) = (D' ⊕ N_S) T (k, ξ + σ k)` is near the operator `c₀ k + D ξ + ∑_i e'_i N_R r_i ξ`. The surface with the necks is arbitrary. -/
theorem exists_glued_near (hx : ∀ i, (Φ true i).x ≠ (Φ false i).x) (hΓ : ∀ b i, (Φ b i).x ∈ W.Γ) (hC1 : ∀ b i, (C b i).χ.χ (Φ b i).x = 1) (h0 : ∀ i, 0 < δ i) (gap : ∀ i, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J i) (S i).1), |ν| ≤ δ i → ν = 0)
    {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (hK : ∀ i, IsCompactOperator (D m ∘L (E true i).pairE (E false i) - (E true i).pairF (E false i) ∘L cylP (J i) (S i) (ℓ + m) (hδ i))) (c₀ : Csts J S →L[ℝ] (B.sp ℓ hℓ) m)
    {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1} {μ : 𝒩 → (ℝ → ℝ) → ℝ} (hl : ∀ i, IsAverage (b := Mdl.bas (V i)) (S i).2.2 (lam i) (μ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, ∀ {X' : NodedSurface} {W' : EndSystem X'} {B' : W'.EndBundle F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) {hB' : B'.IsMatched}
      {D' : ScOperator (sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B'.sp ℓ hℓ)} (_ : ∀ m v y, B'.ev hℓ m y (D' m v) = B'.cr A' (fun z => sev hB' (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
      {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ}
      {T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ} (_ : N.GlueS hδ hB hB' hℓ eδ hM lam β T) (_ : N.GlueF hδ hℓ eδ hM T') (_ : ∀ i, R₀ ≤ R i)
      {G : ∀ i, ℝ × ℝ → V i →L[ℝ] V i} (_ : ∀ i, IsCoefMat (matG (G i))) (_ : ∀ i (q : ℝ × ℝ), |q.1| ≤ 3 → G i q = N.zn i q - (S i).1 (q.2 : S¹)) (_ : ∀ i p, 4 < |p.1| → G i p = 0) (_ : ∀ i j l, CkLe (ℓ + m) (c * Real.exp (-(δ i * R i))) (matG (G i) j l))
      (σ : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (_ : ∀ k b i, ∀ y ∈ cap (Φ b i) (R i - 6), sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (σ k) = 0) (_ : ∀ k, ∀ y ∈ a.τ.target, y ∉ W.pts → B.ev hℓ m y (c₀ k) = B.ev hℓ m y (D m (σ k + β k)))
      (P : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →L[ℝ] (B.sp ℓ hℓ) m) (_ : ∀ k ξ, T' (P (k, ξ)) = (D' m (T (k, ξ + σ k)).1, fun i => (antiOp (Mdl.bas (V i)) (ℓ + m) (hδ i) (S i).2.2 (h0 i) (gap i) (S i).2.1).1 ((T (k, ξ + σ k)).2 i))),
      ‖P - (c₀.coprod (D m) + ∑ i, (E true i).pairF (E false i) ∘L loc (R i) (nN hM (Mdl.bas (V i)) (S i).2.2 (lam i)) ∘L (E true i).pairR (E false i) ∘L ContinuousLinearMap.snd ℝ (Csts J S) ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m))‖ ≤ ε := by
  have hk : 2 ≤ ℓ + m := by omega
  let 𝒳 := (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m
  let K : ∀ i, (Csts J S × 𝒳) →L[ℝ] P (finrank ℝ (V i)) (ℓ + m) (hδ i) := fun i =>
    endK (J i) (S i) (fun b => E b i) (fun b => eδ b i) D ∘L ContinuousLinearMap.snd ℝ _ _ + pairG (fun b => C b i) hℓ m (fun b => eδ b i) (hδ i) ∘L c₀ ∘L ContinuousLinearMap.fst ℝ _ _
  have hKc : ∀ i, IsCompactOperator (K i) := fun i => by
    have k1 : IsCompactOperator (endK (J i) (S i) (fun b => E b i) (fun b => eδ b i) D ∘L ContinuousLinearMap.snd ℝ (Csts J S) 𝒳) := (((hK i).comp_clm ((E true i).pairR (E false i))).clm_comp (pairG (fun b => C b i) hℓ m (fun b => eδ b i) (hδ i))).comp_clm (ContinuousLinearMap.snd ℝ (Csts J S) 𝒳)
    have k2 : IsCompactOperator (pairG (fun b => C b i) hℓ m (fun b => eδ b i) (hδ i) ∘L c₀ ∘L ContinuousLinearMap.fst ℝ (Csts J S) 𝒳) := ((cpt_of_fin c₀).comp_clm (ContinuousLinearMap.fst ℝ (Csts J S) 𝒳)).clm_comp (pairG (fun b => C b i) hℓ m (fun b => eδ b i) (hδ i))
    exact IsCompactOperator.add k1 k2
  set M := ∑ i, ‖(E true i).pairF (E false i)‖ with hMd
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  choose c hc r₀ hr using fun i => exists_tail_small (J := J i) (hδ := hδ i) hk hM (hl i) ((E true i).pairR (E false i) ∘L ContinuousLinearMap.snd ℝ (Csts J S) 𝒳) (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.fst ℝ (Csts J S) 𝒳) (hKc i) (show 0 < ε / (M + 1) by positivity)
  obtain ⟨r₁, h1⟩ := exists_farEnds hx hΓ hC1
  obtain ⟨c', hc', hcc⟩ : ∃ c' : ℝ, 0 < c' ∧ ∀ i, c' ≤ c i := by
    rcases isEmpty_or_nonempty 𝒩 with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty c, (Finset.lt_inf'_iff _).2 fun i _ => hc i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  refine ⟨c', hc', ∑ i, |r₀ i| + |r₁| + 7, ?_⟩
  intro X' W' B' A' a R N hB' D' hD' β T T' hT hT' hR G hG eG hz hG' σ hσ hc₀ P hP
  have a1 : ∀ i, |r₀ i| ≤ ∑ i, |r₀ i| := fun i => Finset.single_le_sum (f := fun i => |r₀ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have a0 : 0 ≤ ∑ i, |r₀ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCf : FarEnds Φ C R := h1 R fun i => by linarith [hR i, le_abs_self r₁]
  have hR7 : ∀ i, 7 ≤ R i := fun i => by linarith [hR i, abs_nonneg r₁]
  -- the difference
  have key : P - (c₀.coprod (D m) + ∑ i, (E true i).pairF (E false i) ∘L loc (R i) (nN hM (Mdl.bas (V i)) (S i).2.2 (lam i)) ∘L (E true i).pairR (E false i) ∘L ContinuousLinearMap.snd ℝ (Csts J S) 𝒳) =
      ∑ i, (E true i).pairF (E false i) ∘L (loc (R i) (tailC (V i) (ℓ + m) (hδ i)) ∘L (loc (R i) (winN hM (lam i) (hG i)) ∘L ((E true i).pairR (E false i) ∘L ContinuousLinearMap.snd ℝ (Csts J S) 𝒳) + winK (hδ := hδ i) hM (hG i) (R i) ∘L (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.fst ℝ (Csts J S) 𝒳) - K i)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨k, ξ⟩ := x
    have e1 := N.glued_tail E hD' hT hT' h0 gap hR7 hG eG (fun b i y hy => (hCf b i y hy).1) (k, ξ + σ k) (D m ξ + c₀ k) fun y hy hW => by
      rw [map_add, hc₀ k y hy hW, ← map_add, ← map_add, hD, add_assoc]
    rw [← hP] at e1
    have e2 := (T'.injective e1).symm
    have e3 := fun i => N.tail_eq (hM := hM) (eδ := eδ) E hCf hD hl i (hG i) (hz i) (k i) ξ (σ k) (hσ k · i) (c₀ k)
    rw [Finset.sum_congr rfl fun i _ => congrArg ((E true i).pairF (E false i)) (e3 i)] at e2
    rw [_root_.sub_apply, e2]
    have e4 : ∀ i, K i (k, ξ) = endK (J i) (S i) (fun b => E b i) (fun b => eδ b i) D ξ + pairG (fun b => C b i) hℓ m (fun b => eδ b i) (hδ i) (c₀ k) := fun i => rfl
    rw [Finset.sum_congr rfl fun i _ => map_add ((E true i).pairF (E false i)) _ _, Finset.sum_add_distrib, _root_.add_apply, _root_.sum_apply, _root_.sum_apply, ContinuousLinearMap.coprod_apply]
    simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, _root_.add_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, e4, sub_sub]
    abel
  rw [key]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (hr i (R i) (by linarith [hR i, a1 i, le_abs_self (r₀ i), abs_nonneg r₁]) (G i) (hG i) (fun j l => (hG' i j l).mono (mul_le_mul_of_nonneg_right (hcc i) (Real.exp_pos _).le)) (hz i)) (norm_nonneg _))).trans ?_
  rw [← Finset.sum_mul, ← hMd, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end Near

end SFT.Orientation
