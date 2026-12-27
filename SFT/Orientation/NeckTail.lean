import SFT.Orientation.NeckGluedOp
import SFT.Orientation.FillPath
import SFT.Orientation.NeckSupport

/-!
# The operator of a glued surface: the part beyond the middle of the necks

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Beyond the middle of a long neck the operator on `X` and the operator of the cylinder differ by the restriction of a compact operator to a part of the end which moves to infinity.

* `tailC`: the cut-off functions which are `1` from the middle of the neck on; **`tendsto_tailC`**: after a compact operator they tend to `0` in the norm.
* `val_nN_zero`, `val_winF_side`: the operator of the model and the term of order zero, where the neck lies in `X`.
* **`NeckSurf.read_side`**: the operator on `X`, read in the neck where the neck lies in `X`.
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

/-! ## 1. The tail -/

section Tail

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- `1` for `s ≥ -1`, `0` for `s ≤ -3`. -/
def tailP (s : ℝ) : ℝ := stdCutoff (-2 - s)

/-- `1` for `s ≤ 1`, `0` for `s ≥ 3`. -/
def tailM (s : ℝ) : ℝ := stdCutoff (-2 + s)

theorem tailP_one {s : ℝ} (h : -1 ≤ s) : tailP s = 1 := isCutoff_stdCutoff.one_of_le _ (by linarith)
theorem tailM_one {s : ℝ} (h : s ≤ 1) : tailM s = 1 := isCutoff_stdCutoff.one_of_le _ (by linarith)
theorem tailP_zero {s : ℝ} (h : s ≤ -3) : tailP s = 0 := isCutoff_stdCutoff.zero_of_ge (by linarith)
theorem tailM_zero {s : ℝ} (h : 3 ≤ s) : tailM s = 0 := isCutoff_stdCutoff.zero_of_ge (by linarith)

/-- Both functions agree with `ψ` where the neck lies in `X`. -/
theorem psi_tail (s : ℝ) : psi s = tailM s * tailP s := by
  change stdCutoff (s - 1 - 1) * stdCutoff (-s - 1 - 1) = stdCutoff (-2 + s) * stdCutoff (-2 - s)
  congr 2 <;> ring

variable (V k hδ) in
/-- The cut-off functions of the part beyond the middle, in the coordinates of the middle. -/
def tailC : P (finrank ℝ V) k hδ →L[ℝ] P (finrank ℝ V) k hδ := cut₂ (finrank ℝ V) k hδ tailP tailM (mult_cutP isCutoff_stdCutoff (-2)) (mult_cutM isCutoff_stdCutoff (-2))

theorem val_tailC (hk : 2 ≤ k) (y : P (finrank ℝ V) k hδ) (q : ℝ × ℝ) : Mdl.val hk (tailC V k hδ y).1 q = tailP q.1 • Mdl.val hk y.1 q ∧ Mdl.val hk (tailC V k hδ y).2 q = tailM q.1 • Mdl.val hk y.2 q :=
  ⟨val_cutN hk (mult_cutP isCutoff_stdCutoff (-2)) _ q, val_cutN hk (mult_cutM isCutoff_stdCutoff (-2)) _ q⟩

theorem tailC_cutM (hk : 2 ≤ k) : tailC V k hδ ∘L cutM (finrank ℝ V) k hδ isEndCut_endCut = tailC V k hδ := ContinuousLinearMap.ext fun y => by
  refine Prod.ext (Mdl.val_injective hk fun q => ?_) (Mdl.val_injective hk fun q => ?_)
  · refine (val_tailC hk _ q).1.trans (Eq.trans ?_ (val_tailC hk y q).1.symm)
    rcases le_or_gt q.1 (-3) with h | h
    · rw [tailP_zero h, zero_smul, zero_smul]
    · refine congrArg _ ((val_cutN hk isEndCut_endCut.mult₁ y.1 q).trans ?_)
      rw [endCut₁_one (by linarith), one_smul]
  · refine (val_tailC hk _ q).2.trans (Eq.trans ?_ (val_tailC hk y q).2.symm)
    rcases le_or_gt 3 q.1 with h | h
    · rw [tailM_zero h, zero_smul, zero_smul]
    · refine congrArg _ ((val_cutN hk isEndCut_endCut.mult₂ y.2 q).trans ?_)
      rw [endCut₂_one (by linarith), one_smul]

theorem norm_tailC_le (hk : 2 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ‖loc R (tailC V k hδ)‖ ≤ C := by
  obtain ⟨C, hC, hC'⟩ := norm_loc_cut_le (finrank ℝ V) k hδ isEndCut_endCut k
  refine ⟨C * ‖tailC V k hδ‖, by positivity, fun R hR => ?_⟩
  have := hC' (tailC V k hδ) R hR
  rwa [tailC_cutM hk] at this

/-- **The tail of a compact operator** tends to `0` in the norm when the neck becomes long. -/
theorem tendsto_tailC (hk : 2 ≤ k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : E →L[ℝ] P (finrank ℝ V) k hδ} (hK : IsCompactOperator K) : Tendsto (fun R : ℝ => ‖loc R (tailC V k hδ) ∘L K‖) atTop (𝓝 0) := by
  obtain ⟨C, hC, b⟩ := norm_tailC_le (V := V) (hδ := hδ) hk
  refine tendsto_comp_compact_left (C := C) (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using b R hR) (fun y => ?_) hK
  have h1 := (tendsto_cutE (k := k) (hδ := hδ) isEndCut_endCut y).norm.const_mul C
  rw [norm_zero, mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have e : loc R (tailC V k hδ) y = loc R (tailC V k hδ) (cutE (finrank ℝ V) k hδ isEndCut_endCut R y) := by
    conv_lhs => rw [← tailC_cutM hk, ← loc_comp]
    rfl
  rw [e]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (b R hR) (norm_nonneg _))

/-! ## 2. The model where the neck lies in `X` -/

variable {J : ComplexStr V} {S : SmLoop V} [FiniteDimensional ℝ (kerLoops J S.1)] {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ)

/-- The operator of the model vanishes outside the middle of the neck. -/
theorem val_nN_zero (hk : 2 ≤ k) (lam : Mdl.Sp V (k + 1) hδ →L[ℝ] kerLoops J S.1) (y : P (finrank ℝ V) (k + 1) hδ) (b : Bool) {q : ℝ × ℝ} (hq : 1 < |q.1|) : Mdl.val hk (NeckSurf.cmp b (nN h (Mdl.bas V) S.2.2 lam y)) q = 0 := by
  have z1 : ∀ v : Mdl.Sp V k hδ, Mdl.val hk (cutN _ k hδ _ (mult_of_isTest1 h.test_ρ) v) q = 0 := fun v => by rw [val_cutN, h.deriv_ρ hq, zero_smul]
  have z2 : ∀ v : Mdl.Sp V k hδ, Mdl.val hk (cutN _ k hδ _ (mult_of_isTest1 h.test_θ) v) q = 0 := fun v => by rw [val_cutN, h.deriv_θ hq, zero_smul]
  cases b
  · exact ((Mdl.valL hk q).map_sub _ _).trans ((congrArg₂ (· - ·) (z1 _) (z2 _)).trans (sub_zero _))
  · exact ((Mdl.valL hk q).map_add _ _).trans ((congrArg₂ (· + ·) (z1 _) (z2 _)).trans (add_zero _))

/-- The term of order zero where the neck lies in `X`. -/
theorem val_winF_side (hk : 2 ≤ k) {G : ℝ × ℝ → V →L[ℝ] V} (hG : IsCoefMat (matG G)) (f : Mdl.Sp V k hδ) (b : Bool) {r : ℝ} {q : ℝ × ℝ} (hq : (pos b r q).1 < r - 1) : Mdl.val hk (NeckSurf.cmp b (winF h hG f)) q = G q (Mdl.val hk f q) := by
  have e : mulM (finrank ℝ V) k hδ h (winF h hG f) = (mulG k hδ G hG f, 0) := (mulM (finrank ℝ V) k hδ h).apply_symm_apply _
  have e1 : Mdl.val hk (mulM (finrank ℝ V) k hδ h (winF h hG f)).1 q = G q (Mdl.val hk f q) := by rw [e]; exact val_mulG hk hG f q
  rw [← e1, (val_mulM hk h _ q).1]
  cases b
  · have h1 := (NeckSurf.pos_bd.2 rfl).1 hq
    rw [show mC ρ θ 1 q.1 = 0 from fc_right h h1.le, show mS ρ θ 1 q.1 = 1 from fs_right h h1.le, zero_smul, one_smul, zero_add]; rfl
  · have h1 := (NeckSurf.pos_bd.1 rfl).1 hq
    rw [show mC ρ θ 1 q.1 = 1 from fc_left h h1.le, show mS ρ θ 1 q.1 = 0 from fs_left h h1.le, zero_smul, one_smul, add_zero]; rfl

end Tail

/-! ## 3. The forms at a puncture -/

section Forms

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ : B.Frame V A} {C : Φ.EndCut} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- The form of a map vanishes at a point where the map vanishes. -/
theorem EndTriple.f_zero (T : EndTriple Φ C hB hℓ m hδ) (u : Mdl.Sp V (ℓ + m) hδ) {y : X.S} (hy : y ∉ W.pts) (h : ∀ p, expPolar p ∈ Φ.φ.target → X.polar Φ.φ p = y → Mdl.val (show 2 ≤ ℓ + m by omega) u p = 0) : B.ev hℓ m y (T.f u) = 0 := by
  rw [T.f_apply]
  by_cases hs : y ∈ tsupport C.χ.χ
  · obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl (C.χ.supp hs) hy
    have h1 : Φ.push C.χ.χ (show 2 ≤ ℓ + m by omega) u y = 0 := by
      rw [Frame.push, ← hp, Mdl.pval_expPolar, h p (hp ▸ Φ.φ.map_source (Φ.sub (C.χ.supp hs))) hpy, map_zero, smul_zero]
    rw [Frame.pushF, if_neg hy, h1, map_zero, smul_zero]
  · rw [Φ.pushF_off C.χ _ u hs, smul_zero]

end Forms

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) {ℓ m : ℕ} {δ : 𝒩 → ℝ} {hδ : ∀ i, 0 ≤ δ i}
  {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ} {eδ : ∀ b i, W.w m (Φ b i).x = δ i} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [Fintype 𝒩] [DecidableEq 𝒩]
  {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1} {C : ∀ b i, (Φ b i).EndCut} (E : ∀ b i, EndTriple (Φ b i) (C b i) hB hℓ m (hδ i))

/-- The component of a pair at one of the two punctures, in the coordinates of this puncture. -/
def endC {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (b : Bool) (z : P (finrank ℝ V) k hd) : Mdl.Sp V k hd := bif b then z.1 else reflN _ _ hd z.2

theorem val_endC {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (b : Bool) (r : ℝ) (z : P (finrank ℝ V) k hd) (q : ℝ × ℝ) : Mdl.val hk (endC b z) (pos b r q) = Mdl.val hk (cmp b (SFT.Orientation.B _ _ hd r z)) q := by
  cases b
  · refine (val_reflN hk _ _).trans (Eq.trans (congrArg _ (Prod.ext ?_ ?_)) (val_B hk r _ q).2.symm)
    · change -(r - q.1) = q.1 - r; ring
    · change - -q.2 = q.2; ring
  · exact (val_B hk r _ q).1.symm

/-- The forms of a pair, by the components. -/
theorem ev_pairF (i : 𝒩) (z : P (finrank ℝ (V i)) (ℓ + m) (hδ i)) (y : X.S) : B.ev hℓ m y ((E true i).pairF (E false i) z) = B.ev hℓ m y ((E true i).f (endC true z)) - B.ev hℓ m y ((E false i).f (endC false z)) := by
  rw [EndTriple.pairF_apply, map_sub]; rfl

/-- The form of a map in the cylinder at the puncture `(b, i)`. -/
theorem ev_f_ed (hC : ∀ b i, ∀ y ∈ cap (Φ b i) (R i - 6), (C b i).χ.χ y = 1) (b : Bool) (i : 𝒩) (u : Mdl.Sp (V i) (ℓ + m) (hδ i)) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) :
    B.ev hℓ m (N.ed b i q) ((E b i).f u) (X.ds (Φ b i).φ (N.ed b i q)) = (1 / 2 : ℝ) • (Φ b i).Λ (N.ed b i q) (Mdl.val (show 2 ≤ ℓ + m by omega) u (pos b (R i) q)) := by
  rw [(E b i).f_apply, _root_.smul_apply, (Φ b i).pushF_ds _ _ _ (ed_mem_U hq) (ed_notMem hq), Frame.push, hC b i _ ((ed_mem_cap (N := N) hq).2 hq), one_smul, φ_ed hq, Mdl.pval_expPolar]

/-- A form at another puncture vanishes there, if the map vanishes for `s < R - 1`. -/
theorem ev_f_ne (b : Bool) (i : 𝒩) (u : Mdl.Sp (V i) (ℓ + m) (hδ i)) (hu : ∀ p : ℝ × ℝ, p.1 < R i - 1 → Mdl.val (show 2 ≤ ℓ + m by omega) u p = 0) {c : Bool} {j : 𝒩} (hne : (b, i) ≠ (c, j)) {q : ℝ × ℝ} (hq : R j - 6 < (pos c (R j) q).1) : B.ev hℓ m (N.ed c j q) ((E b i).f u) = 0 := by
  refine (E b i).f_zero u (ed_notMem hq) fun p hp e => ?_
  by_contra h
  have h1 : R i - 1 ≤ p.1 := not_lt.1 fun h' => h (hu p h')
  refine Set.disjoint_left.1 (N.sep b i c j hne) (?_ : N.ed c j q ∈ _) ((ed_mem_cap (N := N) hq).2 hq)
  refine ⟨?_, ?_⟩
  · rw [← e]; exact (Φ b i).φ.map_target hp
  · rw [← e, show (Φ b i).φ (X.polar (Φ b i).φ p) = expPolar p from (Φ b i).φ.right_inv hp, GWMemoir.norm_expPolar, Real.exp_lt_exp]
    nlinarith [Real.pi_pos]

include N in
/-- The forms of a map which vanishes for `s < R - 1` vanish where `τ⁻¹` is defined. -/
theorem ev_f_target (b : Bool) (i : 𝒩) (u : Mdl.Sp (V i) (ℓ + m) (hδ i)) (hu : ∀ p : ℝ × ℝ, p.1 < R i - 1 → Mdl.val (show 2 ≤ ℓ + m by omega) u p = 0) {y : X.S} (hy : y ∈ a.τ.target) (hW : y ∉ W.pts) : B.ev hℓ m y ((E b i).f u) = 0 := by
  refine (E b i).f_zero u hW fun p hp e => hu p (not_le.1 fun h' => ?_)
  refine (N.target y).2 ⟨b, i, ?_, ?_⟩ hy
  · rw [← e]; exact (Φ b i).φ.map_target hp
  · rw [← e, show (Φ b i).φ (X.polar (Φ b i).φ p) = expPolar p from (Φ b i).φ.right_inv hp, GWMemoir.norm_expPolar, Real.exp_le_exp]
    nlinarith [Real.pi_pos]

/-! ## 4. The operator on `X` with the tails -/

variable {D' : ScOperator (sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B'.sp ℓ hℓ)} (hD' : ∀ m v y, B'.ev hℓ m y (D' m v) = B'.cr A' (fun z => sev hB' (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
  {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ}
  {T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ} (hT : N.GlueS hδ hB hB' hℓ eδ hM lam β T) (hT' : N.GlueF hδ hℓ eδ hM T')

include hT in
/-- **The operator on `X`, read in the neck where the neck lies in `X`**, is the operator of the model with the term `z - S(t)`. -/
theorem read_side (h0 : ∀ i, 0 < δ i) (gap : ∀ i, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J i) (S i).1), |ν| ≤ δ i → ν = 0) (hR : ∀ i, 7 ≤ R i) {G : ∀ i, ℝ × ℝ → V i →L[ℝ] V i} (hG : ∀ i, IsCoefMat (matG (G i)))
    (eG : ∀ i (q : ℝ × ℝ), |q.1| ≤ 3 → G i q = N.zn i q - (S i).1 (q.2 : S¹)) (x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (η : (B.sp ℓ hℓ) m)
    (hη : ∀ y ∈ a.τ.target, y ∉ W.pts → B.ev hℓ m y η = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (x.2 + β x.1)) y) (b : Bool) (i : 𝒩) {q : ℝ × ℝ} (h1 : R i - 3 ≤ (pos b (R i) q).1) (h2 : (pos b (R i) q).1 < R i - 1) :
    Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i η))) q = Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (midV (R := R) hM lam i (hG i) (N.ny hδ hB hℓ eδ i x.2) (x.1 i))) q := by
  have hk : 2 ≤ ℓ + m := by omega
  have hq6 : R i - 6 < (pos b (R i) q).1 := by linarith
  have hq3 : |q.1| ≤ 3 := by
    cases b
    · change R i - 3 ≤ R i - q.1 at h1; change R i - q.1 < R i - 1 at h2; exact abs_le.2 ⟨by linarith, by linarith⟩
    · change R i - 3 ≤ q.1 + R i at h1; change q.1 + R i < R i - 1 at h2; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hq : |q.1| < 6 := by linarith
  obtain ⟨c0, c1, c2⟩ := N.core b i q hq6 h2
  have hy := pt_mem (N := N) (i := i) hq
  have hW := N.free i _ hy
  have et : N.ed b i q ∈ a.τ.target := ed_target hq6 h2
  have c3 : B'.cr A' (fun z => sev hB' (hℓ.trans (Nat.le_succ ℓ)) m z (T x).1) (N.pt i q) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (x.2 + β x.1)) (a.τ (N.pt i q)) ∘L a.D (N.pt i q) := cr_core c0 hW (mdiff_sev hB hℓ _ m (x.2 + β x.1) (a.notMem c0 hW)) fun z hz => hT.core x z hz
  have c1' : a.τ (N.pt i q) = N.ed b i q := c1
  have e2 := N.cr_mid hT h0 gap hR hG eG x i hq3
  rw [mulM_side hM hk _ h2] at e2
  set w := X.ds (Φ b i).φ (N.ed b i q) with hw
  have g6 : (Φ b i).Λ (N.ed b i q) ((Φ b i).Λ' (N.ed b i q) (B.ev hℓ m (N.ed b i q) η w)) = B.ev hℓ m (N.ed b i q) η w := by
    rw [(Φ b i).proj _ (ed_mem_U hq6) (ed_notMem hq6)]; exact (B.ev_mem_forms _).1.proj (ed_notMem hq6) _
  have g7 : N.Λ' i (N.pt i q) (B.ev hℓ m (N.ed b i q) η w) = (Φ b i).Λ' (N.ed b i q) (B.ev hℓ m (N.ed b i q) η w) := by
    conv_lhs => rw [← g6, show (Φ b i).Λ (N.ed b i q) = N.Λ i (N.pt i q) from c2.symm]
    exact N.inv i _ hy _
  rw [← e2, N.val_nz hδ hℓ eδ b i η hq6, ← g7, c3, c1', ← hη _ et (ed_notMem hq6), ContinuousLinearMap.comp_apply, D_vs hq h2, map_smul, map_smul, smul_comm]

include hD' hT hT' in
/-- **The operator of the glued surface, on `X`**, if `η` is `D (h + β k)` where `τ⁻¹` is defined: it is `η` with the difference to the operator of the model beyond the middle of the necks. -/
theorem glued_tail (h0 : ∀ i, 0 < δ i) (gap : ∀ i, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J i) (S i).1), |ν| ≤ δ i → ν = 0) (hR : ∀ i, 7 ≤ R i) {G : ∀ i, ℝ × ℝ → V i →L[ℝ] V i} (hG : ∀ i, IsCoefMat (matG (G i)))
    (eG : ∀ i (q : ℝ × ℝ), |q.1| ≤ 3 → G i q = N.zn i q - (S i).1 (q.2 : S¹)) (hC : ∀ b i, ∀ y ∈ cap (Φ b i) (R i - 6), (C b i).χ.χ y = 1) (x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (η : (B.sp ℓ hℓ) m)
    (hη : ∀ y ∈ a.τ.target, y ∉ W.pts → B.ev hℓ m y η = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (x.2 + β x.1)) y) :
    T' (η + ∑ i, (E true i).pairF (E false i) (SFT.Orientation.loc (R i) (tailC (V i) (ℓ + m) (hδ i)) ((SFT.Orientation.B _ _ (hδ i) (R i)).symm (midV (R := R) hM lam i (hG i) (N.ny hδ hB hℓ eδ i x.2) (x.1 i)) - N.nz hδ hℓ eδ i η))) =
      (D' m (T x).1, fun i => (antiOp (Mdl.bas (V i)) (ℓ + m) (hδ i) (S i).2.2 (h0 i) (gap i) (S i).2.1).1 ((T x).2 i)) := by
  have hk : 2 ≤ ℓ + m := by omega
  set v : ∀ i, P (finrank ℝ (V i)) (ℓ + m) (hδ i) := fun i => (SFT.Orientation.B _ _ (hδ i) (R i)).symm (midV (R := R) hM lam i (hG i) (N.ny hδ hB hℓ eδ i x.2) (x.1 i)) - N.nz hδ hℓ eδ i η with hv
  -- the tail in the coordinates of the punctures
  have t0 : ∀ i b (q : ℝ × ℝ), Mdl.val hk (endC b (SFT.Orientation.loc (R i) (tailC (V i) (ℓ + m) (hδ i)) (v i))) (pos b (R i) q) = (bif b then tailP q.1 else tailM q.1) • (Mdl.val hk (cmp b (midV (R := R) hM lam i (hG i) (N.ny hδ hB hℓ eδ i x.2) (x.1 i))) q - Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i η))) q) := fun i b q => by
    rw [val_endC, SFT.Orientation.loc_apply, ContinuousLinearEquiv.apply_symm_apply, hv]
    simp only [map_sub, ContinuousLinearEquiv.apply_symm_apply]
    cases b
    · exact ((Mdl.valL hk q).map_sub _ _).trans ((congrArg₂ (· - ·) (val_tailC hk _ q).2 (val_tailC hk _ q).2).trans (smul_sub _ _ _).symm)
    · exact ((Mdl.valL hk q).map_sub _ _).trans ((congrArg₂ (· - ·) (val_tailC hk _ q).1 (val_tailC hk _ q).1).trans (smul_sub _ _ _).symm)
  have t1 : ∀ i b (p : ℝ × ℝ), p.1 < R i - 1 → Mdl.val hk (endC b (SFT.Orientation.loc (R i) (tailC (V i) (ℓ + m) (hδ i)) (v i))) p = 0 := fun i b p hp => by
    obtain ⟨q, rfl⟩ : ∃ q, pos b (R i) q = p := by
      cases b
      · exact ⟨(R i - p.1, -p.2), Prod.ext (by change R i - (R i - p.1) = p.1; ring) (neg_neg _)⟩
      · exact ⟨(p.1 - R i, p.2), Prod.ext (by change p.1 - R i + R i = p.1; ring) rfl⟩
    rw [t0]
    rcases lt_or_ge (pos b (R i) q).1 (R i - 3) with h | h
    · have : (bif b then tailP q.1 else tailM q.1) = 0 := by
        cases b
        · exact tailM_zero (by change R i - q.1 < R i - 3 at h; linarith)
        · exact tailP_zero (by change q.1 + R i < R i - 3 at h; linarith)
      rw [this, zero_smul]
    · rw [N.read_side hT h0 gap hR hG eG x η hη b i h hp, sub_self, smul_zero]
  refine N.glued_eq hD' hT hT' h0 gap hR hG eG x _ (fun y hy hW => ?_) fun i b q hq => ?_
  · rw [map_add, map_sum, Finset.sum_eq_zero fun i _ => ?_, add_zero, hη y hy hW]
    rw [ev_pairF, N.ev_f_target E true i _ (t1 i true) hy hW, N.ev_f_target E false i _ (t1 i false) hy hW, sub_zero]
  · have hq6 : R i - 6 < (pos b (R i) q).1 := by linarith
    have o1 : (bif b then tailP q.1 else tailM q.1) = 1 := by
      cases b
      · exact tailM_one (by change R i - 1 ≤ R i - q.1 at hq; linarith)
      · exact tailP_one (by change R i - 1 ≤ q.1 + R i at hq; linarith)
    have o2 : ∀ (u : V i), sg b • (2 : ℝ) • (Φ b i).Λ' (N.ed b i q) (sg b • (1 / 2 : ℝ) • (Φ b i).Λ (N.ed b i q) u) = u := fun u => by
      rw [map_smul, map_smul, (Φ b i).inv _ (ed_mem_U hq6) (ed_notMem hq6), smul_comm (2 : ℝ), smul_smul, smul_smul]
      cases b <;> norm_num [sg, smul_smul]
    have s1 : ∀ j, B.ev hℓ m (N.ed b i q) ((E true j).pairF (E false j) (SFT.Orientation.loc (R j) (tailC (V j) (ℓ + m) (hδ j)) (v j))) (X.ds (Φ b i).φ (N.ed b i q)) = if j = i then sg b • (1 / 2 : ℝ) • (Φ b i).Λ (N.ed b i q) (Mdl.val hk (endC b (SFT.Orientation.loc (R i) (tailC (V i) (ℓ + m) (hδ i)) (v i))) (pos b (R i) q)) else 0 := fun j => by
      rw [ev_pairF]
      split_ifs with hj
      · subst hj
        cases b
        · rw [N.ev_f_ne E true j _ (t1 j true) (by simp) hq6, zero_sub, _root_.neg_apply, N.ev_f_ed E hC false j _ hq6]
          exact (neg_one_smul ℝ _).symm
        · rw [N.ev_f_ne E false j _ (t1 j false) (by simp) hq6, sub_zero, N.ev_f_ed E hC true j _ hq6]
          exact (one_smul ℝ _).symm
      · rw [N.ev_f_ne E true j _ (t1 j true) (by simp [hj]) hq6, N.ev_f_ne E false j _ (t1 j false) (by simp [hj]) hq6, sub_zero]; rfl
    rw [N.val_nz hδ hℓ eδ b i _ hq6, map_add, map_sum, _root_.add_apply, _root_.sum_apply, Finset.sum_congr rfl fun j _ => s1 j, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), map_add, smul_add, smul_add, o2, t0, o1, one_smul, ← N.val_nz hδ hℓ eδ b i η hq6]
    abel

end NeckSurf

end SFT.Orientation
