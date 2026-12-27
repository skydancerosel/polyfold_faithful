import SFT.Orientation.CapFrames
import SFT.Orientation.GlueExample

/-!
# The operator of one end along a path of loops

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`S_τ`, `τ ∈ [0, 1]`, is a smooth path of loops of symmetric maps such that no asymptotic operator has an eigenvalue in `(-Δ_τ, 0)`, `Δ_τ > d`. Then the operators `C_{S_τ}` are a path of Fredholm operators which is continuous in the norm.

* `coefTendsto_of_ends`: a smooth family of functions on the cylinder which do not depend on `s` for `|s| > L` is continuous with all derivatives, uniformly on the cylinder.
* `continuous_capF`; `capTr`: the transport of the orientations from `C_{S_0}` to `C_{S_1}`; `capTr_eq_of_isOrn`, `capTr_sgn`, `capTr_injective`.
* **`capTr_gauge`**: for `S_τ` obtained from `S_0` by a path of frames `Ψ_τ`, `Ψ_0 = 1`, the transport is `frameOr Ψ_1`.
* **`capTr_half_turn`**: the path `S_τ = e^{-iπτ} S e^{iπτ}` is closed, and the transport along it is `(-1)^{ind C_S}`. So the orientation belongs to the loop together with the frame.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped ContDiff Topology Manifold RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

/-! ## 1. Families which do not depend on `s` at the ends -/

theorem pD_congr_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : ∀ y ∈ U, f y = g y) (a b : ℕ) {x : ℝ × ℝ} (hx : x ∈ U) : pD a b f x = pD a b g x := by
  have e := congrFun (GWMemoir.SobAlg.pD_sub hf hg a b) x
  rw [pD_eq_zero_of_isOpen hU (fun y hy => by rw [h y hy, sub_self]) a b hx] at e
  exact (sub_eq_zero.1 e.symm)

/-- **Continuity with all derivatives**, uniformly on the cylinder, for smooth families of functions which do not depend on `s` for `|s| > L`. -/
theorem coefTendsto_of_ends {A : ℝ → ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => A x.1 x.2) (hper : ∀ q s t, A q (s, t + 1) = A q (s, t)) {L : ℝ}
    (hp : ∀ q s s' t, L < s → L < s' → A q (s, t) = A q (s', t)) (hm : ∀ q s s' t, s < -L → s' < -L → A q (s, t) = A q (s', t)) (q₀ : ℝ) : CoefTendsto A q₀ := by
  have hs : ∀ q, ContDiff ℝ ∞ (A q) := fun q => hA.comp (contDiff_const.prodMk contDiff_id)
  have hsh : ∀ q c, ContDiff ℝ ∞ fun x : ℝ × ℝ => A q (x.1 - c, x.2) := fun q c => (hs q).comp (by fun_prop)
  refine coefTendsto_of_contDiff hA hper fun a b ε hε => ⟨|L| + 2, ?_⟩
  have hc := (contDiff_pD_joint hA a b).continuous
  have key : ∀ s₀ : ℝ, ∀ᶠ q in 𝓝 q₀, ∀ t, |pD a b (A q) (s₀, t) - pD a b (A q₀) (s₀, t)| ≤ ε := fun s₀ => by
    have h2 : ∀ᶠ q in 𝓝 q₀, ∀ t ∈ Icc (0 : ℝ) 1, |pD a b (A q) (s₀, t) - pD a b (A q₀) (s₀, t)| < ε := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have h3 : Continuous fun z : ℝ × ℝ => |pD a b (A z.1) (s₀, z.2) - pD a b (A q₀) (s₀, z.2)| :=
        ((hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).sub (hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))).abs
      exact h3.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
    filter_upwards [h2] with q hq t
    have hp : Function.Periodic (fun t => |pD a b (A q) (s₀, t) - pD a b (A q₀) (s₀, t)|) 1 := fun t => by simp only [pD_periodic (hper _)]
    obtain ⟨t', ht, h4⟩ := hp.exists_mem_Ico₀ one_pos t
    exact h4.le.trans (hq t' ⟨ht.1, ht.2.le⟩).le
  have move : ∀ q (x : ℝ × ℝ) (s₀ : ℝ), (L + 1 < x.1 ∧ L + 1 < s₀) ∨ (x.1 < -L - 1 ∧ s₀ < -L - 1) → pD a b (A q) x = pD a b (A q) (s₀, x.2) := fun q x s₀ h => by
    have e := pD_shift (x.1 - s₀) (A q) a b x
    rw [show x.1 - (x.1 - s₀) = s₀ by ring] at e
    rw [← e]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine pD_congr_open (U := {y : ℝ × ℝ | L < y.1 ∧ L < y.1 - (x.1 - s₀)}) ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const (continuous_fst.sub continuous_const))) (hs q) (hsh q _) (fun y hy => hp q _ _ _ hy.1 hy.2) a b ⟨by linarith, by linarith⟩
    · refine pD_congr_open (U := {y : ℝ × ℝ | y.1 < -L ∧ y.1 - (x.1 - s₀) < -L}) ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt (continuous_fst.sub continuous_const) continuous_const)) (hs q) (hsh q _) (fun y hy => hm q _ _ _ hy.1 hy.2) a b ⟨by linarith, by linarith⟩
  filter_upwards [key (|L| + 2), key (-(|L| + 2))] with q h1 h2 x hx
  have a1 := le_abs_self L
  rcases le_abs.1 hx with h | h
  · rw [move q x (|L| + 2) (Or.inl ⟨by linarith, by linarith⟩), move q₀ x (|L| + 2) (Or.inl ⟨by linarith, by linarith⟩)]; exact h1 _
  · rw [move q x (-(|L| + 2)) (Or.inr ⟨by linarith, by linarith⟩), move q₀ x (-(|L| + 2)) (Or.inr ⟨by linarith, by linarith⟩)]; exact h2 _

/-! ## 2. Paths of loops -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- **A smooth path of loops.** -/
def IsLoopPath (S : ℝ → SmLoop V) : Prop := ContDiff ℝ ∞ fun x : ℝ × ℝ => (S x.1).1 (x.2 : S¹)

theorem IsLoopPath.coefTendsto {S : ℝ → SmLoop V} (hS : IsLoopPath S) (i l : Fin (finrank ℝ V)) (q₀ : ℝ) : CoefTendsto (fun q => SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) (S q) 0 i l) q₀ := by
  have e : ∀ q (x : ℝ × ℝ), SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) (S q) 0 i l x = stdCutoff (0 - x.1) * ⟪Mdl.bas V i, (S q).1 (x.2 : S¹) (Mdl.bas V l)⟫ := fun q x => by
    rw [SmLoop.canZ, matS, matS]
    change _ * ⟪_, (0 : V)⟫ + _ = _
    rw [inner_zero_right, mul_zero, zero_add]
  refine coefTendsto_of_ends (L := 1) ?_ (fun q s t => (SmLoop.isCoef_canZ (b := Mdl.bas V) (Mdl.zeroLoop V) (S q) 0 i l).smPer.2 s t) (fun q s s' t h h' => ?_) (fun q s s' t h h' => ?_) q₀
  · simp only [e]
    exact (isCutoff_stdCutoff.smooth.comp (by fun_prop)).mul (contDiff_const.inner ℝ ((hS.comp (show ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => (x.1, x.2.2) by fun_prop)).clm_apply contDiff_const))
  · rw [e, e, isCutoff_stdCutoff.one_of_le _ (by change 0 - s ≤ -1; linarith), isCutoff_stdCutoff.one_of_le _ (by change 0 - s' ≤ -1; linarith)]
  · rw [e, e, isCutoff_stdCutoff.zero_of_ge (by change 1 ≤ 0 - s; linarith), isCutoff_stdCutoff.zero_of_ge (by change 1 ≤ 0 - s'; linarith)]

/-- **The operators of the ends are continuous in the norm.** -/
theorem continuous_capOp {S : ℝ → SmLoop V} (hS : IsLoopPath S) (k : ℕ) (hd : 0 ≤ d) : Continuous fun q => Mdl.capOp J₀ (S q) k hd := continuous_iff_continuousAt.2 fun q₀ => by
  have hB : ∀ q, IsCoefMat (SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) (S q) 0) := fun q => SmLoop.isCoef_canZ (Mdl.zeroLoop V) (S q) 0
  have h1 : Continuous fun q => mulMat k hd _ (hB q) := continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_norm_mulMat hB (fun i l => hS.coefTendsto i l q₀) k)
  have e : ∀ q, Mdl.capOp J₀ (S q) k hd = dOp k hd (matJ (Mdl.bas V) J₀) (fun _ _ _ => 0) (fun _ _ => IsCoef.const 0) + mulMat k hd _ (hB q) ∘L lowN _ k hd := fun q => ContinuousLinearMap.ext fun u => funext fun i => by
    refine (dOp_sub_dOp (hB q) (fun _ _ => IsCoef.const 0) (hB q) (fun _ _ _ => (zero_add _).symm) u i).trans ?_
    change _ = _ + mulMat k hd _ (hB q) (lowN _ k hd u) i
    rw [mulMat_apply]; rfl
  have h2 : Continuous fun q => Mdl.capOp J₀ (S q) k hd := by
    simp only [e]; exact continuous_const.add (h1.clm_comp continuous_const)
  exact h2.continuousAt

/-- The path of the operators, on fixed spaces. -/
def capFam {S : ℝ → SmLoop V} (h : ∀ τ : I, CapGap J₀ (S τ) d) (k : ℕ) (hd : 0 ≤ d) (τ : I) : FredholmOp (Mdl.Sp V (k + 1) hd) (Mdl.Sp V k hd) := ⟨Mdl.capOp J₀ (S τ) k hd, (h τ).fredholm k⟩

theorem CapGap.nonneg {S : SmLoop V} (h : CapGap J₀ S d) : 0 ≤ d := h.pos.le

theorem continuous_capF {S : ℝ → SmLoop V} (hS : IsLoopPath S) (h : ∀ τ : I, CapGap J₀ (S τ) d) (k : ℕ) (hd : 0 ≤ d) : Continuous (capFam h k hd) :=
  ((continuous_capOp hS k hd).comp continuous_subtype_val).subtype_mk _

theorem exists_capTr {S : ℝ → SmLoop V} (hS : IsLoopPath S) (h : ∀ τ : I, CapGap J₀ (S τ) d) (k : ℕ) (r : Or (capFam h k (h 0).nonneg 0)) : ∃ o : ∀ τ : I, Or (capFam h k (h 0).nonneg τ), IsOrn (capFam h k (h 0).nonneg) o ∧ o 0 = r :=
  exists_isOrn ⟨capFam h k (h 0).nonneg, continuous_capF hS h k _⟩ 0 r

/-- **The transport of the orientations along a path of loops.** -/
def capTr {S : ℝ → SmLoop V} (hS : IsLoopPath S) (h : ∀ τ : I, CapGap J₀ (S τ) d) (k : ℕ) (r : Or (capF (h 0) k)) : Or (capF (h 1) k) := (exists_capTr hS h k r).choose 1

/-- The transport is given by any orientation along the family. -/
theorem capTr_eq_of_isOrn {S : ℝ → SmLoop V} (hS : IsLoopPath S) (h : ∀ τ : I, CapGap J₀ (S τ) d) {o : ∀ τ : I, Or (capFam h k (h 0).nonneg τ)} (ho : IsOrn (capFam h k (h 0).nonneg) o) : capTr hS h k (o 0) = o 1 :=
  IsOrn.eq_of_eq (continuous_capF hS h k _) (exists_capTr hS h k (o 0)).choose_spec.1 ho 0 (exists_capTr hS h k (o 0)).choose_spec.2 1

theorem capTr_injective {S : ℝ → SmLoop V} (hS : IsLoopPath S) (h : ∀ τ : I, CapGap J₀ (S τ) d) (k : ℕ) : Injective (capTr hS h k) := fun r r' e => by
  obtain ⟨a1, a2⟩ := (exists_capTr hS h k r).choose_spec
  obtain ⟨b1, b2⟩ := (exists_capTr hS h k r').choose_spec
  rw [← a2, ← b2]
  exact IsOrn.eq_of_eq (continuous_capF hS h k _) a1 b1 1 e 0

theorem capTr_sgn {S : ℝ → SmLoop V} (hS : IsLoopPath S) (h : ∀ τ : I, CapGap J₀ (S τ) d) (k n : ℕ) (r : Or (capF (h 0) k)) : capTr hS h k (sgn n r) = sgn n (capTr hS h k r) := map_sgn (capTr_injective hS h k) n r

/-- For a constant path the transport is the identity. -/
theorem capTr_const {S : SmLoop V} (h : CapGap J₀ S d) (hS : IsLoopPath fun _ => S) (r : Or (capF h k)) : capTr hS (fun _ => h) k r = r := by
  obtain ⟨a1, a2⟩ := (exists_capTr hS (fun _ => h) k r).choose_spec
  exact IsOrn.eq_of_eq (o' := fun _ => r) continuous_const a1 (isOrn_const r) 0 a2 1

/-! ## 3. Paths of frames -/

/-- **The transport for a path of frames.** `Ψ_τ` takes the loop `S_0` to `S_τ`, and `Ψ_0 = 1`; the functions are smooth in `(τ, s, t)` and do not depend on `s` for `|s| > L`. -/
theorem capTr_gauge {S : ℝ → SmLoop V} (hS : IsLoopPath S) (h : ∀ τ : I, CapGap J₀ (S τ) d) (hk : 2 ≤ k) {g : ℝ → Gauge J₀} (hF : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => (g x.1).F x.2)
    {L : ℝ} (hL : ∀ q s s' t, L < s → L < s' → (g q).F (s, t) = (g q).F (s', t)) (hL' : ∀ q s s' t, s < -L → s' < -L → (g q).F (s, t) = (g q).F (s', t)) (hg : ∀ τ, (g τ).Ends (S 0) (S τ)) (h0 : ∀ p, (g 0).F p = ContinuousLinearMap.id ℝ V) (r : Or (capF (h 0) k)) :
    capTr hS h k r = frameOr (g 1) hk (hg 1) (h 0) (h 1) r := by
  have hc : ∀ m, Continuous fun q => mulG m (h 0).pos.le (g q).F (g q).coef := fun m => continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_norm_mulMat (fun q => (g q).coef)
    (fun i l => coefTendsto_of_ends (L := L) (contDiff_const.inner ℝ (hF.clm_apply contDiff_const)) (fun q s t => ((g q).coef i l).smPer.2 s t) (fun q s s' t a b => by rw [matG, matG, hL q s s' t a b]) (fun q s s' t a b => by rw [matG, matG, hL' q s s' t a b]) q₀) m)
  have o0 : IsOrn (fun _ : I => capF (h 0) k) fun _ => r := isOrn_const r
  have key := IsOrn.glue (T := fun _ : I => capF (h 0) k) (S := capFam h k (h 0).nonneg) continuous_const (continuous_capF hS h k _) (A := fun τ : I => (g τ).equiv (k + 1) (by omega) (h 0).pos.le) (Γ := fun τ : I => (g τ).equiv k hk (h 0).pos.le)
    ((hc (k + 1)).comp continuous_subtype_val) ((hc k).comp continuous_subtype_val) (fun τ => (g τ).near hk (hg τ) (h 0) (h τ)) o0
  have e0 : glue ((g ((0 : I) : ℝ)).near hk (hg _) (h 0) (h 0)) r = r := by
    refine (glue_congr _ (near_of_eq fun _ => rfl) (fun v => Mdl.val_injective (by omega) fun p => ?_) (fun v => Mdl.val_injective hk fun p => ?_) r).trans (glue_refl _ r)
    · rw [Gauge.val_equiv]; change (g 0).F p _ = _; rw [h0]; rfl
    · rw [Gauge.val_equiv]; change (g 0).F p _ = _; rw [h0]; rfl
  have := capTr_eq_of_isOrn hS h key
  exact (congrArg (capTr hS h k) e0).symm.trans this

/-! ## 4. A closed path of loops with a non-trivial transport -/

/-- `e^{θ J₀} = cos θ + sin θ J₀`. -/
def expJ (J₀ : ComplexStr V) (θ : ℝ) : V →L[ℝ] V := Real.cos θ • ContinuousLinearMap.id ℝ V + Real.sin θ • J₀.J

theorem expJ_apply (θ : ℝ) (v : V) : expJ J₀ θ v = Real.cos θ • v + Real.sin θ • J₀.J v := rfl

theorem expJ_neg (θ : ℝ) (v : V) : expJ J₀ θ (expJ J₀ (-θ) v) = v := by
  rw [expJ_apply, expJ_apply, Real.cos_neg, Real.sin_neg, map_add, map_smul, map_smul, J₀.sq]
  have h : (Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ) • v = v := by rw [← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]
  conv_rhs => rw [← h]
  module

theorem expJ_neg' (θ : ℝ) (v : V) : expJ J₀ (-θ) (expJ J₀ θ v) = v := by
  have := expJ_neg (J₀ := J₀) (-θ) v; rwa [neg_neg] at this

theorem expJ_comm (θ : ℝ) (v : V) : expJ J₀ θ (J₀.J v) = J₀.J (expJ J₀ θ v) := by rw [expJ_apply, expJ_apply, map_add, map_smul, map_smul]

theorem expJ_inner (θ : ℝ) (v w : V) : ⟪expJ J₀ θ v, w⟫ = ⟪v, expJ J₀ (-θ) w⟫ := by
  rw [expJ_apply, expJ_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, J₀.skew, Real.cos_neg, Real.sin_neg]; ring

theorem contDiff_expJ : ContDiff ℝ ∞ (expJ J₀) := (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- The loop `e^{-θ J₀} S(t) e^{θ J₀}`. -/
def conjLoop (J₀ : ComplexStr V) (S : SmLoop V) (θ : ℝ) : SmLoop V := ⟨⟨fun x => expJ J₀ (-θ) ∘L S.1 x ∘L expJ J₀ θ, continuous_const.clm_comp (S.1.continuous.clm_comp continuous_const)⟩, fun x u v => by
    change ⟪expJ J₀ (-θ) (S.1 x (expJ J₀ θ u)), v⟫ = ⟪u, expJ J₀ (-θ) (S.1 x (expJ J₀ θ v))⟫
    rw [expJ_inner, neg_neg, S.2.1, expJ_inner], contDiff_const.clm_comp (ContDiff.clm_comp S.2.2 contDiff_const)⟩

theorem conjLoop_apply (S : SmLoop V) (θ : ℝ) (x : S¹) (v : V) : (conjLoop J₀ S θ).1 x v = expJ J₀ (-θ) (S.1 x (expJ J₀ θ v)) := rfl

theorem conjLoop_zero (S : SmLoop V) : conjLoop J₀ S 0 = S := Subtype.ext (ContinuousMap.ext fun x => ContinuousLinearMap.ext fun v => by
  rw [conjLoop_apply, expJ_apply, expJ_apply]; simp)

theorem expJ_pi (v : V) : expJ J₀ Real.pi v = -v := by rw [expJ_apply, Real.cos_pi, Real.sin_pi]; simp

theorem conjLoop_pi (S : SmLoop V) : conjLoop J₀ S Real.pi = S := Subtype.ext (ContinuousMap.ext fun x => ContinuousLinearMap.ext fun v => by
  rw [conjLoop_apply, expJ_pi, expJ_apply, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]; simp)

/-- The spectrum does not change. -/
theorem spec_conjLoop {S : SmLoop V} {θ μ : ℝ} (h : μ ∈ specSet (Fredholm.asymOp J₀ (conjLoop J₀ S θ).1)) : μ ∈ specSet (Fredholm.asymOp J₀ S.1) := by
  obtain ⟨u, h0, hu⟩ := mem_specSet_iff_loop.1 h
  refine mem_specSet_iff_loop.2 ⟨⟨fun x => expJ J₀ θ (u x), (expJ J₀ θ).continuous.comp u.continuous⟩, fun e => h0 (ContinuousMap.ext fun x => ?_), fun t => ?_⟩
  · have h1 : expJ J₀ θ (u x) = 0 := DFunLike.congr_fun e x
    rw [← expJ_neg' (J₀ := J₀) θ (u x), h1, map_zero]; rfl
  · refine ((expJ J₀ θ).hasFDerivAt.comp_hasDerivAt t (hu t)).congr_deriv ?_
    change expJ J₀ θ _ = J₀.J (S.1 (t : S¹) (expJ J₀ θ (u (t : S¹))) + μ • expJ J₀ θ (u (t : S¹)))
    rw [expJ_comm, map_add, conjLoop_apply, expJ_neg, map_smul]

theorem CapGap.conjLoop {S : SmLoop V} (h : CapGap J₀ S d) (θ : ℝ) : CapGap J₀ (conjLoop J₀ S θ) d := by
  obtain ⟨Δ, h1, h2, h3⟩ := h.gap
  exact ⟨h.pos, Δ, h1, h2, fun μ hμ => h3 μ (spec_conjLoop hμ)⟩

theorem isLoopPath_conjLoop (S : SmLoop V) : IsLoopPath fun τ => conjLoop J₀ S (Real.pi * τ) :=
  (contDiff_expJ.comp (show ContDiff ℝ ∞ fun x : ℝ × ℝ => -(Real.pi * x.1) by fun_prop)).clm_comp (((show ContDiff ℝ ∞ fun t : ℝ => S.1 (t : S¹) from S.2.2).comp (contDiff_snd (E := ℝ) (F := ℝ))).clm_comp (contDiff_expJ.comp (show ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.pi * x.1 by fun_prop)))

/-- The constant function `e^{-θ J₀}`. -/
def constGauge (J₀ : ComplexStr V) (θ : ℝ) : Gauge J₀ where
  F _ := expJ J₀ (-θ)
  G _ := expJ J₀ θ
  FG _ v := expJ_neg' θ v
  GF _ v := expJ_neg θ v
  smooth := contDiff_const
  smooth' := contDiff_const
  coef _ _ := IsCoef.const _
  coef' _ _ := IsCoef.const _
  comm _ v := expJ_comm _ v
  L := 0
  A := expJ J₀ (-θ)
  left _ _ := rfl

theorem constGauge_ends (S : SmLoop V) (θ : ℝ) : (constGauge J₀ θ).Ends S (conjLoop J₀ S θ) := ⟨fun _ => expJ J₀ (-θ), fun _ _ => rfl, fun t v => by
  rw [deriv_const, conjLoop_apply, expJ_neg]; simp⟩

/-- The path `S_τ = e^{-πτ J₀} S e^{πτ J₀}` is closed. -/
theorem half_turn_closed (S : SmLoop V) : conjLoop J₀ S (Real.pi * ((0 : I) : ℝ)) = S ∧ conjLoop J₀ S (Real.pi * ((1 : I) : ℝ)) = S := by
  constructor
  · rw [Set.Icc.coe_zero, mul_zero, conjLoop_zero]
  · rw [Set.Icc.coe_one, mul_one, conjLoop_pi]

theorem half_turn_op {S : SmLoop V} (a : CapGap J₀ S d) (k : ℕ) (v : Mdl.Sp V (k + 1) a.pos.le) :
    (capF (a.conjLoop (Real.pi * ((1 : I) : ℝ))) k).1 (ContinuousLinearEquiv.refl ℝ _ v) = ContinuousLinearEquiv.refl ℝ _ ((capF (a.conjLoop (Real.pi * ((0 : I) : ℝ))) k).1 v) := by
  change Mdl.capOp J₀ (conjLoop J₀ S (Real.pi * ((1 : I) : ℝ))) k a.pos.le v = Mdl.capOp J₀ (conjLoop J₀ S (Real.pi * ((0 : I) : ℝ))) k a.pos.le v
  rw [(half_turn_closed S).1, (half_turn_closed S).2]

/-- **A closed path with a non-trivial transport**: along `S_τ = e^{-πτ J₀} S e^{πτ J₀}`, `S_0 = S_1 = S`, the transport of the orientations of `C_S` is the sign `(-1)^{ind C_S}`. The operators at the two ends of the path are equal, and `conjOr` for the identity is the comparison of their orientations. -/
theorem capTr_half_turn {S : SmLoop V} (a : CapGap J₀ S d) (hk : 2 ≤ k) (r : Or (capF (a.conjLoop (Real.pi * ((0 : I) : ℝ))) k)) :
    capTr (isLoopPath_conjLoop S) (fun τ => a.conjLoop (Real.pi * τ)) k r = conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) (half_turn_op a k) (sgn (par (capF a k)) r) := by
  have e0 : conjLoop J₀ S (Real.pi * 0) = S := by rw [mul_zero, conjLoop_zero]
  have hg : ∀ τ : ℝ, (constGauge J₀ (Real.pi * τ)).Ends (conjLoop J₀ S (Real.pi * 0)) (conjLoop J₀ S (Real.pi * τ)) := fun τ => by rw [e0]; exact constGauge_ends S _
  have key := capTr_gauge (isLoopPath_conjLoop S) (fun τ => a.conjLoop (Real.pi * τ)) hk (g := fun τ => constGauge J₀ (Real.pi * τ)) (L := 0)
    (contDiff_expJ.comp (show ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => -(Real.pi * x.1) by fun_prop)) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) hg
    (fun p => ContinuousLinearMap.ext fun v => by change expJ J₀ (-(Real.pi * 0)) v = v; rw [mul_zero, neg_zero, expJ_apply]; simp) r
  refine key.trans ?_
  have hp : par (capF a k) = par (capF (a.conjLoop (Real.pi * ((0 : I) : ℝ))) k) := by
    have : ∀ {T : SmLoop V} (b : CapGap J₀ T d), T = S → par (capF a k) = par (capF b k) := fun b e => by subst e; rfl
    exact this _ (half_turn_closed S).1
  have hneg : ∀ v, (capF (a.conjLoop (Real.pi * ((0 : I) : ℝ))) k).1 (ContinuousLinearEquiv.neg ℝ v) = ContinuousLinearEquiv.neg ℝ ((capF (a.conjLoop (Real.pi * ((0 : I) : ℝ))) k).1 v) := fun v => map_neg _ v
  have e2 : ∀ v, (capF (a.conjLoop (Real.pi * ((1 : I) : ℝ))) k).1 ((ContinuousLinearEquiv.neg ℝ).trans (ContinuousLinearEquiv.refl ℝ _) v) = (ContinuousLinearEquiv.neg ℝ).trans (ContinuousLinearEquiv.refl ℝ _) ((capF (a.conjLoop (Real.pi * ((0 : I) : ℝ))) k).1 v) := fun v => by
    have h1 := half_turn_op a k (ContinuousLinearEquiv.neg ℝ v)
    rw [hneg] at h1; exact h1
  rw [hp, ← conjOr_neg hneg r, conjOr_conjOr _ _ hneg _ _ (half_turn_op a k) e2, ← glue_eq_conjOr (near_of_eq e2) e2]
  have h3 : ∀ (m : ℕ) (hm : 2 ≤ m) (v : Mdl.Sp V m a.pos.le), (constGauge J₀ (Real.pi * 1)).equiv m hm a.pos.le v = -v := fun m hm v => Mdl.val_injective hm fun p => by
    rw [Gauge.val_equiv]
    change expJ J₀ (-(Real.pi * 1)) _ = _
    rw [mul_one, expJ_apply, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi, neg_zero, zero_smul, add_zero, neg_one_smul]
    exact (map_neg (Mdl.valL hm p) v).symm
  exact glue_congr _ _ (h3 _ _) (h3 _ _) r

end SFT.Orientation
