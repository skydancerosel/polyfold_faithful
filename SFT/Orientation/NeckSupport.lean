import SFT.Orientation.NeckNear
import SFT.Orientation.ValueChange
import SFT.Orientation.NeckPairChange

/-!
# Supports of the operators in the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §18.3 and §22; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5 (for nodes).

* `val_dOp_local`, `val_modL_local`: the operator `∂_s + J ∂_t + S` is local, and the columns of the model are zero for `|s| ≥ 1`.
* `val_cutE`: the values of the cut-off operators.
* `EndTriple.sev_e_r`, `EndRes.ev_f_q`: `e r h = χ² h` and `e' r' ξ = χ² ξ`.
* `ev_pairF`, `sev_pairE_pairR`, `ev_pairF_pairQ`, `pairF_pairQ`, `cutE_pairQ`: the restrictions and the extensions of a pair are inverse to each other in the neck.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsCoef IsCoefMat IsSymm IsLoopSmooth kerLoops SmLoop isCoef_of_s dOp matJ matS isCoef_matS cutN dOpC_apply finiteDimensional_kerLoops)
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff IsCutoff)
open SFT.Glue SFT.Filler

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. The operator of the model is local -/

section Local

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- A smooth function on `ℝ` with the value `1` at `s₀` and support in `(s₀ - ε, s₀ + ε)`. -/
theorem exists_bump_mult (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ χ : ℝ → ℝ, (∀ l, Mult l χ) ∧ (∀ l, Mult l (deriv χ)) ∧ Differentiable ℝ χ ∧ χ s₀ = 1 ∧ ∀ s, ε ≤ |s - s₀| → χ s = 0 ∧ deriv χ s = 0 := by
  let f : ContDiffBump s₀ := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  have hf : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  have h0 : ∀ s, ε / 2 ≤ |s - s₀| → f s = 0 := fun s hs => f.zero_of_le_dist (by rwa [Real.dist_eq])
  have h1 : ∀ s, ε / 2 < |s - s₀| → deriv f s = 0 := fun s hs => by
    have : (f : ℝ → ℝ) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt (x := s)).eventually (lt_mem_nhds hs)] with t ht using h0 t (le_of_lt ht)
    rw [this.deriv_eq, deriv_const]
  have hl : ∀ s, s ≤ -(|s₀| + ε) → ε / 2 < |s - s₀| := fun s hs => lt_abs.2 (Or.inr (by linarith [neg_abs_le s₀]))
  have hr : ∀ s, |s₀| + ε ≤ s → ε / 2 < |s - s₀| := fun s hs => lt_abs.2 (Or.inl (by linarith [le_abs_self s₀]))
  exact ⟨f, mult_of_const hf (L := |s₀| + ε) (a := 0) (b := 0) (fun s hs => h0 s (hl s hs).le) fun s hs => h0 s (hr s hs).le,
    mult_of_const (contDiff_infty_iff_deriv.1 hf).2 (L := |s₀| + ε) (a := 0) (b := 0) (fun s hs => h1 s (hl s hs)) fun s hs => h1 s (hr s hs),
    hf.differentiable (by simp), f.one_of_mem_closedBall (mem_closedBall_self (by change 0 ≤ ε / 4; linarith)), fun s hs => ⟨h0 s (by linarith), h1 s (by linarith)⟩⟩

/-- **`(∂_s + J ∂_t + S) u` is `0` where `u` is `0`.** -/
theorem val_dOp_local (hk : 2 ≤ k) (hk1 : 2 ≤ k + 1) {J' : Fin (finrank ℝ V) → Fin (finrank ℝ V) → ℝ} {Z : Fin (finrank ℝ V) → Fin (finrank ℝ V) → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) {u : Mdl.Sp V (k + 1) hd} {p : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ q : ℝ × ℝ, |q.1 - p.1| < ε → Mdl.val hk1 u q = 0) : Mdl.val hk (dOp k hd J' Z hZ u) p = 0 := by
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := exists_bump_mult p.1 hε
  have e0 : cutN (finrank ℝ V) (k + 1) hd χ h1 u = 0 := Mdl.val_injective hk1 fun q => by
    rw [val_cutN hk1 h1, show Mdl.val hk1 (0 : Mdl.Sp V (k + 1) hd) q = 0 from map_zero (Mdl.valL hk1 q)]
    rcases lt_or_ge |q.1 - p.1| ε with h' | h'
    · rw [h _ h', smul_zero]
    · rw [(h5 _ h').1, zero_smul]
  have e1 := dOp_cut (J' := J') h1 h2 (fun s => (h3 s).hasDerivAt) hZ hZ (fun i l x => by rw [sub_self, mul_zero]) u
  rw [e0, map_zero] at e1
  have e2 := congrArg (Mdl.valL hk p) e1
  rw [map_zero, map_add] at e2
  have e3 : Mdl.valL hk p (cutN (finrank ℝ V) k hd χ h1 (dOp k hd J' Z hZ u)) = Mdl.val hk (dOp k hd J' Z hZ u) p := by
    refine (val_cutN hk h1 _ p).trans ?_
    rw [h4, one_smul]
  have e4 : Mdl.valL hk p (cutN (finrank ℝ V) k hd (deriv χ) h2 (lowN (finrank ℝ V) k hd u)) = 0 := by
    refine (val_cutN hk h2 _ p).trans ?_
    have : Mdl.val hk (lowN (finrank ℝ V) k hd u) p = Mdl.val hk1 u p := Mdl.ext_inner fun i => by
      rw [Mdl.inner_val, Mdl.inner_val]; exact Mdl.evC_lowH hk (u i) p
    rw [this, h p (by simpa using hε), smul_zero]
  rw [e3, e4, add_zero] at e2
  exact e2.symm

variable {J₀ : ComplexStr V} {S : SmLoop V} [FiniteDimensional ℝ (kerLoops J₀ S.1)]

theorem val_kerL (hk : 2 ≤ k) (a : kerLoops J₀ S.1) {p : ℝ × ℝ} (hp : 1 ≤ |p.1|) : Mdl.val hk (SFT.Fredholm.kerL (Mdl.bas V) J₀ k hd S.2.2 isCutoff_stdCutoff a) p = 0 := by
  change Mdl.val hk (cutL (Mdl.bas V) J₀ k hd S.2.2 (isTest1_deriv_cut isCutoff_stdCutoff) a) p = 0
  rw [val_cutL' hk, isCutoff_stdCutoff.deriv_eq_zero_of hp, zero_smul]

/-- **The operator of the model is local**: if the first function is zero for `s > L`, then its value is, for `L ≥ 1`; and in the same way for the second one. -/
theorem val_modL_local (hk : 2 ≤ k) (hk1 : 2 ≤ k + 1) {L : ℝ} (hL : 1 ≤ L) (x : CSp hd (finrank ℝ V) J₀ S.1 (k + 1)) :
    ((∀ q : ℝ × ℝ, L < q.1 → Mdl.val hk1 x.1.1 q = 0) → ∀ p : ℝ × ℝ, L < p.1 → Mdl.val hk (modL (Mdl.bas V) k hd S.2.1 S.2.2 x).1 p = 0) ∧
      ((∀ q : ℝ × ℝ, q.1 < -L → Mdl.val hk1 x.1.2 q = 0) → ∀ p : ℝ × ℝ, p.1 < -L → Mdl.val hk (modL (Mdl.bas V) k hd S.2.1 S.2.2 x).2 p = 0) := by
  have key : ∀ (u : Mdl.Sp V (k + 1) hd) (a : kerLoops J₀ S.1) (p : ℝ × ℝ) (ε : ℝ), 0 < ε → 1 ≤ |p.1| → (∀ q : ℝ × ℝ, |q.1 - p.1| < ε → Mdl.val hk1 u q = 0) →
      Mdl.val hk (SFT.Fredholm.dOpC (Mdl.bas V) J₀ k hd S.2.1 S.2.2 isCutoff_stdCutoff (u, a)) p = 0 := fun u a p ε hε hp h => by
    rw [dOpC_apply]
    refine (map_add (Mdl.valL hk p) _ _).trans ?_
    have h1 := val_dOp_local hk hk1 (J' := matJ (Mdl.bas V) J₀) (isCoef_matS (b := Mdl.bas V) S.2.2) hε h
    have h2 := val_kerL (hd := hd) hk a hp
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)
  refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
  · rw [modL_apply]
    exact key _ _ p (p.1 - L) (by linarith) (le_abs.2 (Or.inl (by linarith))) fun q hq => h q (by linarith [(abs_lt.1 hq).1])
  · rw [modL_apply]
    exact key _ _ p (-L - p.1) (by linarith) (le_abs.2 (Or.inr (by linarith))) fun q hq => h q (by linarith [(abs_lt.1 hq).2])

/-- The values of the cut-off operators. -/
theorem val_cutE {a : ℝ} {χ₁ χ₂ : ℝ → ℝ} (hχ : IsEndCut a χ₁ χ₂) (hk : 2 ≤ k) (R : ℝ) (u : P (finrank ℝ V) k hd) (p : ℝ × ℝ) :
    Mdl.val (V := V) hk (cutE (finrank ℝ V) k hd hχ R u).1 p = χ₁ (p.1 - R) • Mdl.val (V := V) hk u.1 p ∧ Mdl.val (V := V) hk (cutE (finrank ℝ V) k hd hχ R u).2 p = χ₂ (p.1 + R) • Mdl.val (V := V) hk u.2 p := by
  constructor
  · refine Mdl.ext_inner fun i => ?_
    rw [Mdl.inner_val, inner_smul_right, Mdl.inner_val, cutE_fst hχ, ← mulF_eq_mulHL (mult_shift_all hχ.mult₁ R)]
    exact Mdl.evC_mulF hk _ (u.1 i) p
  · refine Mdl.ext_inner fun i => ?_
    rw [Mdl.inner_val, inner_smul_right, Mdl.inner_val, cutE_snd hχ, ← mulF_eq_mulHL (mult_shift_all hχ.mult₂ (-R))]
    refine (Mdl.evC_mulF hk _ (u.2 i) p).trans ?_
    rw [sub_neg_eq_add]

end Local

/-! ## 2. One end -/

section One

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {δ : ℝ} {hδ : 0 ≤ δ} {Φ : B.Frame V A} {C : Φ.EndCut}

/-- **`e r h = χ² h`.** -/
theorem EndTriple.sev_e_r (T : EndTriple Φ C hB hℓ m hδ) (h : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) {y : X.S} (hy : y ∉ W.pts) :
    sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (T.e (T.r h)) = (C.χ.χ y * C.χ.χ y) • sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h := by
  by_cases hs : y ∈ tsupport C.χ.χ
  · obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl (C.χ.supp hs) hy
    rw [T.e_apply, push, ← hp, Mdl.pval_expPolar, T.r_apply, Frame.rd, if_pos hpU.1, hpy, map_smul, Φ.proj y (C.χ.supp hs) hy, sev_proj, smul_smul]
  · rw [T.e_off _ hs, image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_smul]

/-- `e' w` vanishes off the support of the cut-off function. -/
theorem EndTriple.f_off (T : EndTriple Φ C hB hℓ m hδ) (w) {y : X.S} (hy : y ∉ tsupport C.χ.χ) : B.ev hℓ m y (T.f w) = 0 := by
  rw [T.f_apply, Φ.pushF_off C.χ _ _ hy, smul_zero]

/-- **`e' r' ξ = χ² ξ`.** -/
theorem EndRes.ev_f_q (Q : EndRes Φ C hℓ m hδ) (T : EndTriple Φ C hB hℓ m hδ) (ξ : (B.sp ℓ hℓ) m) (y : X.S) :
    B.ev hℓ m y (T.f (Q.q ξ)) = (C.χ.χ y * C.χ.χ y) • B.ev hℓ m y ξ := by
  by_cases hy : y ∈ W.pts
  · rw [ev_of_pt hy, ev_of_pt hy, smul_zero]
  by_cases hs : y ∈ tsupport C.χ.χ
  · obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl (C.χ.supp hs) hy
    have h1 : B.antiForm Φ.φ y (B.ev hℓ m y ξ (X.ds Φ.φ y)) = B.ev hℓ m y ξ := B.antiForm_eq (B.ev_mem_forms ξ).1 hy Φ.hφ (Φ.sub (C.χ.supp hs)) (Φ.ne_zero (C.χ.supp hs) hy)
    rw [T.f_apply, pushF, if_neg hy, push, ← hp, Mdl.pval_expPolar, Q.q_apply, Frame.rd, if_pos hpU.1, hpy, map_smul, map_smul, map_smul, Φ.proj y (C.χ.supp hs) hy, (B.ev_mem_forms ξ).1.proj hy, h1, smul_smul, smul_smul]
    congr 1; ring
  · rw [T.f_off _ hs, image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_smul]

/-- The values of `e' w` for large `s`. -/
theorem EndTriple.ev_f (T : EndTriple Φ C hB hℓ m hδ) (hx : Φ.x ∈ W.pts) (h1 : C.χ.χ Φ.x = 1) : ∃ s₁ : ℝ, ∀ (w : Mdl.Sp V (ℓ + m) hδ) (p : ℝ × ℝ), s₁ ≤ p.1 →
    B.ev hℓ m (X.polar Φ.φ p) (T.f w) = (1 / 2 : ℝ) • B.antiForm Φ.φ (X.polar Φ.φ p) (Φ.Λ (X.polar Φ.φ p) (Mdl.val (show 2 ≤ ℓ + m by omega) w p)) := by
  obtain ⟨s, hs⟩ := Φ.exists_ge (C.χ.near _ hx)
  refine ⟨s, fun w p hp => ?_⟩
  obtain ⟨a1, a2, a4⟩ := hs p hp
  have a3 : C.χ.χ (X.polar Φ.φ p) = 1 := Eq.trans a2 h1
  rw [T.f_apply, pushF, if_neg a4, push, a3, one_smul]
  rw [show Φ.φ (X.polar Φ.φ p) = expPolar p from Φ.φ.right_inv a1, Mdl.pval_expPolar]

end One

/-! ## 3. A pair of ends -/

section Pair

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {d : ℝ} {hd : 0 ≤ d}
  {Φ₁ Φ₂ : B.Frame V A} {C₁ : Φ₁.EndCut} {C₂ : Φ₂.EndCut} (T₁ : EndTriple Φ₁ C₁ hB hℓ m hd) (T₂ : EndTriple Φ₂ C₂ hB hℓ m hd) (Q₁ : EndRes Φ₁ C₁ hℓ m hd) (Q₂ : EndRes Φ₂ C₂ hℓ m hd)

theorem sev_pairE_pairR (h : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) {y : X.S} (hy : y ∉ W.pts) :
    sev hB (hℓ.trans (Nat.le_succ ℓ)) m y (T₁.pairE T₂ (T₁.pairR T₂ h)) = (C₁.χ.χ y * C₁.χ.χ y + C₂.χ.χ y * C₂.χ.χ y) • sev hB (hℓ.trans (Nat.le_succ ℓ)) m y h := by
  rw [T₁.pairE_apply, T₁.pairR_apply, reflN_reflN, map_add, T₁.sev_e_r h hy, T₂.sev_e_r h hy, add_smul]

theorem ev_pairF_pairQ (ξ : (B.sp ℓ hℓ) m) (y : X.S) : B.ev hℓ m y (T₁.pairF T₂ (Q₁.pairQ Q₂ ξ)) = (C₁.χ.χ y * C₁.χ.χ y + C₂.χ.χ y * C₂.χ.χ y) • B.ev hℓ m y ξ := by
  have e : T₁.pairF T₂ (Q₁.pairQ Q₂ ξ) = T₁.f (Q₁.q ξ) + T₂.f (Q₂.q ξ) := by
    rw [T₁.pairF_apply]
    change T₁.f (Q₁.q ξ) - T₂.f (reflN _ _ hd (-(reflN _ _ hd (Q₂.q ξ)))) = _
    rw [map_neg, reflN_reflN, map_neg, sub_neg_eq_add]
  rw [e, map_add, Q₁.ev_f_q, Q₂.ev_f_q, add_smul]

/-- The cut-off functions of the two ends at the points of the discs, for large `s`. -/
theorem exists_cut_one (c₁ : C₁.χ.χ Φ₁.x = 1) (c₂ : C₂.χ.χ Φ₂.x = 1) (x₁ : Φ₁.x ∈ W.pts) (x₂ : Φ₂.x ∈ W.pts) (ne : Φ₁.x ≠ Φ₂.x) : ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 →
    (C₁.χ.χ (X.polar Φ₁.φ p) = 1 ∧ X.polar Φ₁.φ p ∉ tsupport C₂.χ.χ) ∧ (C₂.χ.χ (X.polar Φ₂.φ p) = 1 ∧ X.polar Φ₂.φ p ∉ tsupport C₁.χ.χ) := by
  obtain ⟨s₁, h₁⟩ := Φ₁.exists_ge (C₁.χ.near _ x₁)
  obtain ⟨s₂, h₂⟩ := Φ₂.exists_ge (C₂.χ.near _ x₂)
  obtain ⟨s₃, h₃⟩ := Φ₁.exists_ge ((isClosed_tsupport C₂.χ.χ).isOpen_compl.mem_nhds fun h => ne (Φ₂.pt _ (C₂.χ.supp h) x₁))
  obtain ⟨s₄, h₄⟩ := Φ₂.exists_ge ((isClosed_tsupport C₁.χ.χ).isOpen_compl.mem_nhds fun h => ne (Φ₁.pt _ (C₁.χ.supp h) x₂).symm)
  refine ⟨max (max s₁ s₂) (max s₃ s₄), fun p hp => ?_⟩
  simp only [max_le_iff] at hp
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
  exact ⟨⟨Eq.trans (h₁ p p1).2.1 c₁, (h₃ p p3).2.1⟩, Eq.trans (h₂ p p2).2.1 c₂, (h₄ p p4).2.1⟩

/-- **The values of the extension of a pair of forms**, for large `s`. -/
theorem ev_pairF (c₁ : C₁.χ.χ Φ₁.x = 1) (c₂ : C₂.χ.χ Φ₂.x = 1) (x₁ : Φ₁.x ∈ W.pts) (x₂ : Φ₂.x ∈ W.pts) (ne : Φ₁.x ≠ Φ₂.x) : ∃ s₁ : ℝ, ∀ (w : P (finrank ℝ V) (ℓ + m) hd) (p : ℝ × ℝ), s₁ ≤ p.1 →
    B.ev hℓ m (X.polar Φ₁.φ p) (T₁.pairF T₂ w) = (1 / 2 : ℝ) • B.antiForm Φ₁.φ (X.polar Φ₁.φ p) (Φ₁.Λ (X.polar Φ₁.φ p) (Mdl.val (show 2 ≤ ℓ + m by omega) w.1 p)) ∧
      B.ev hℓ m (X.polar Φ₂.φ p) (T₁.pairF T₂ w) = -((1 / 2 : ℝ) • B.antiForm Φ₂.φ (X.polar Φ₂.φ p) (Φ₂.Λ (X.polar Φ₂.φ p) (Mdl.val (show 2 ≤ ℓ + m by omega) w.2 (-p)))) := by
  obtain ⟨s₁, h₁⟩ := T₁.ev_f x₁ c₁
  obtain ⟨s₂, h₂⟩ := T₂.ev_f x₂ c₂
  obtain ⟨s₃, h₃⟩ := exists_cut_one c₁ c₂ x₁ x₂ ne
  refine ⟨max (max s₁ s₂) s₃, fun w p hp => ?_⟩
  simp only [max_le_iff] at hp
  rw [T₁.pairF_apply]
  constructor
  · rw [map_sub, h₁ _ p hp.1.1, T₂.f_off _ (h₃ p hp.2).1.2, sub_zero]
  · rw [map_sub, T₁.f_off _ (h₃ p hp.2).2.2, h₂ _ p hp.1.2, zero_sub, val_reflN]

end Pair

end SFT.Orientation
