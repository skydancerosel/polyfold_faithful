import SFT.Filler.PairValues
import SFT.Filler.NeckLoopData

/-!
# The linear filled operators near a node or a broken orbit, read in frames

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–§4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11.

Let `𝓛'_v` be the linearized filled operator at the glued map (`linGlued`), and let `Φ : NeckFrame` be frames at the two ends.

* `exists_rem`: the smooth pair `h₀`, translated by a large `σ`, is a small remainder in the sense of `NeckFrame.IsRem`.
* `IsNeckFrame N Dx Dy Φ`: the frames `Φ` belong to the data `N`, `Dx`, `Dy` of the neck.
* **`isReading_free`**, **`isReading_neck`**: for `a(v) = 0` and for `a(v) ≠ 0` the operators `𝓛'_v`, read in the frames for `s > σ + 1`, are the operators of `freePar` and of `neckPar`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff F3 F4 glTwist glLength)
open SFT.Orbit (vecE CRData)

noncomputable section

namespace SFT.Filler

variable {ι : Type} [Fintype ι]

/-! ## 1. The remainders -/

lemma iteratedFDeriv_fract {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V} (hf : ∀ s t, f (s, t + 1) = f (s, t)) (n : ℕ) (x : ℝ × ℝ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n f (x.1, Int.fract x.2) := by
  have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) n (0, (⌊x.2⌋ : ℝ)) (x.1, Int.fract x.2)
  have h3 : (fun z : ℝ × ℝ => f (z + (0, (⌊x.2⌋ : ℝ)))) = f := funext fun z => by
    have h4 : Function.Periodic (fun t => f (z.1, t)) 1 := hf z.1
    have h5 := h4.int_mul ⌊x.2⌋ z.2
    rw [mul_one] at h5
    rw [show z + (0, (⌊x.2⌋ : ℝ)) = (z.1, z.2 + (⌊x.2⌋ : ℝ)) from Prod.ext (add_zero _) rfl]; exact h5
  rw [h3] at h2
  rw [h2]; congr 1; ext <;> simp

section Rem

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ} {h₀ : (pairSc ℓ δ h0.le hmono (Option ι)) 0}
  (hh : ∀ m, h₀ ∈ range ((pairSc ℓ δ h0.le hmono (Option ι)).toBase m))

include hh in
/-- **Smooth pairs are small remainders after a translation** by any `σ ≥ σ₀`. -/
theorem exists_rem (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ r : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι, UniSmooth (fun _ x => wt (-δ n) x) r ∧ (∀ b x, ‖r b x‖ ≤ ε) ∧
    ∀ (m : ℕ) (hk : 2 ≤ ℓ + m) (f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι), IsRep hk (hh m).choose f → ∀ b (y : ℝ × ℝ), 1 ≤ y.1 → r b y = f b (y + (σ, 0)) := by
  obtain ⟨χ, hχ, c0, c1, c2⟩ := exists_isSideCut le_rfl
  obtain ⟨F, G, hF, hG, pF, pG, aF, aG⟩ := exists_endLim_pair (h0 := h0) hχ hh
  have hδ := weight_pos h0 hmono n
  let Hf : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι := fun b y => if b then F y else G (-y)
  -- the class of the functions
  have u1 : ∀ {F : ℝ × ℝ → SFT.Orbit.Tgt ι}, EndLim δ univ F (fun _ => 0) → (∀ s t, F (s, t + 1) = F (s, t)) → UniSmooth (fun (_ : Unit) x => wt (-δ n) x) fun _ => F := fun {F} hF pF => by
    refine ⟨fun _ => hF.smooth, fun _ => pF, fun k => ?_⟩
    obtain ⟨C, -, hC⟩ := (hF.dec n).2 k
    refine ⟨C, fun _ x => ?_⟩
    have h1 := hC (x.1, Int.fract x.2) ⟨mem_univ _, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    simp only [sub_zero] at h1
    rw [show wt (-(δ n)) x = expW (δ n) (x.1, Int.fract x.2) by rw [wt, expW, neg_mul], iteratedFDeriv_fract pF]
    exact h1
  have u2 : UniSmooth (fun (_ : Bool) x => wt (-δ n) x) Hf := by
    have h2 : UniSmooth (fun (_ : Unit) x => wt (-δ n) x) fun _ y => G (-y) := by
      have h3 := (u1 hG pG).comp_affine (ε := -1) (Or.inr rfl) fun _ => (0, 0)
      refine cast (congrArg₂ _ (funext fun i => funext fun x => ?_) (funext fun i => funext fun x => ?_)) h3
      · simp [wt]
      · congr 1; ext <;> simp
    refine ⟨fun b => ?_, fun b => ?_, fun k => ?_⟩
    · cases b; exacts [h2.smooth (), hF.smooth]
    · cases b; exacts [h2.per (), pF]
    · obtain ⟨C, hC⟩ := (u1 hF pF).bound k
      obtain ⟨C', hC'⟩ := h2.bound k
      refine ⟨max C C', fun b x => ?_⟩
      cases b
      · exact (hC' () x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (wt_pos _ _).le)
      · exact (hC () x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (wt_pos _ _).le)
  obtain ⟨C, hC⟩ := u2.bound 0
  have hC1 : ∀ b x, ‖Hf b x‖ ≤ |C| * wt (-δ n) x := fun b x => by
    have := hC b x
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (wt_pos _ _).le)
  -- the translation
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ |C| * Real.exp (-(δ n) * σ) ≤ ε := by
    have h1 : Tendsto (fun σ : ℝ => |C| * Real.exp (-(δ n) * σ)) atTop (𝓝 (|C| * 0)) := by
      refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
      exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ)
    rw [mul_zero] at h1
    obtain ⟨σ, h2, h3⟩ := ((h1.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
    exact ⟨σ, h3, h2⟩
  refine ⟨σ, hσ0, fun σ' hσ' => ?_⟩
  replace hσ : |C| * Real.exp (-(δ n) * σ') ≤ ε := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (abs_nonneg C)).trans hσ
  replace hσ0 := hσ0.trans hσ'
  clear hσ'
  revert hσ hσ0
  generalize σ' = σ
  intro hσ hσ0
  have hw : ∀ x : ℝ × ℝ, 0 ≤ x.1 → wt (-δ n) ((σ, 0) + x) = Real.exp (-(δ n) * σ) * wt (-δ n) x := fun x hx => by
    rw [wt, wt, ← Real.exp_add, Prod.fst_add, abs_of_nonneg (add_nonneg hσ0 hx), abs_of_nonneg hx]; ring_nf
  refine ⟨fun b y => χ y.1 • Hf b (y + (σ, 0)), ?_, fun b x => ?_, ?_⟩
  · have h1 := u2.comp_affine (ε := 1) (Or.inl rfl) fun _ => (σ, 0)
    have h2 := uniSmooth_cut (ι := Bool) hχ.smooth (S := Ici 0) isClosed_Ici (fun s hs => c0 s (not_le.1 hs).le) (a₁ := 0) (a₂ := 1) (c₁ := 0) (c₂ := 1) (fun s hs => c0 s hs) (fun s hs => c1 s (by simpa using hs)) fun _ => 0
    have h3 := h2.bilin h1 (fun _ _ => indicator_one_nonneg _ _) (fun _ _ => (wt_pos _ _).le) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι)
    refine cast (congrArg _ (funext fun i => funext fun x => ?_)) (h3.mono (w' := fun _ x => wt (-δ n) x) (K := 1) (fun _ _ => mul_nonneg (indicator_one_nonneg _ _) (wt_pos _ _).le) fun b x => ?_)
    · simp [add_comm]
    · rw [one_mul, one_smul]
      by_cases hx : 0 ≤ x.1
      · rw [indicator_of_mem (by simpa using hx), one_mul, hw x hx]
        exact mul_le_of_le_one_left (wt_pos _ _).le (Real.exp_le_one_iff.2 (by nlinarith))
      · rw [indicator_of_notMem (by simpa using hx), zero_mul]; exact (wt_pos _ _).le
  · change ‖χ x.1 • Hf b (x + (σ, 0))‖ ≤ ε
    rcases le_total x.1 0 with hx | hx
    · rw [c0 _ hx, zero_smul, norm_zero]; exact hε.le
    · rw [norm_smul, Real.norm_of_nonneg (c2 _).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (c2 _).2).trans ((hC1 _ _).trans (le_trans ?_ hσ))
      rw [add_comm x, hw x hx, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x.1]))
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

/-! ## 2. Calculus of `linAt` and of the glued functions -/

section Calc

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} {w w' u u' : ℝ × ℝ → SFT.Orbit.Tgt ι}

lemma linAt_congr {y : ℝ × ℝ} (h : w =ᶠ[𝓝 y] u) (h' : w' =ᶠ[𝓝 y] u') : SFT.Orbit.linAt J w w' y = SFT.Orbit.linAt J u u' y := by
  rw [SFT.Orbit.linAt, SFT.Orbit.linAt, h.fderiv_eq, h'.fderiv_eq, h.eq_of_nhds, h'.eq_of_nhds]

lemma linAt_shift (c y : ℝ × ℝ) : SFT.Orbit.linAt J (fun z => w (z + c)) (fun z => w' (z + c)) y = SFT.Orbit.linAt J w w' (y + c) := by
  rw [SFT.Orbit.linAt, SFT.Orbit.linAt, fderiv_comp_add_right, fderiv_comp_add_right]

lemma fderiv_refl {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (w : ℝ × ℝ → V) (c y : ℝ × ℝ) : fderiv ℝ (fun z => w (c - z)) y = -fderiv ℝ w (c - y) := by
  have h1 := (ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)).comp_right_fderiv (f := fun z => w (z + c)) (x := y)
  have h2 : (fun z => w (c - z)) = (fun z => w (z + c)) ∘ ⇑(ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)) := funext fun z => congrArg w (by simp [sub_eq_neg_add])
  rw [h2, h1, fderiv_comp_add_right]
  refine ContinuousLinearMap.ext fun v => ?_
  change fderiv ℝ w (-y + c) (-v) = -(fderiv ℝ w (c - y) v)
  rw [map_neg, sub_eq_neg_add]

lemma linAt_neg (y : ℝ × ℝ) : SFT.Orbit.linAt J (fun z => w (-z)) (fun z => w' (-z)) (-y) = -SFT.Orbit.linAt J w w' y := by
  have e : ∀ w : ℝ × ℝ → SFT.Orbit.Tgt ι, fderiv ℝ (fun z => w (-z)) (-y) = -fderiv ℝ w y := fun w => by
    have := fderiv_refl w 0 (-y)
    simpa only [zero_sub, neg_neg] using this
  rw [SFT.Orbit.linAt, SFT.Orbit.linAt, e, e, neg_neg]
  simp only [neg_apply, map_neg]
  module

lemma linAt_zero {y : ℝ × ℝ} (h' : w' =ᶠ[𝓝 y] fun _ => 0) : SFT.Orbit.linAt J w w' y = 0 := by
  rw [SFT.Orbit.linAt, h'.fderiv_eq, h'.eq_of_nhds]
  simp

variable {K : Set P} {J₀ : E →L[ℝ] E} (A : EndFrame P E (SFT.Orbit.Tgt ι) K J₀) {p : P}

/-- The linearization of `EndFrame` is `linAt`. -/
lemma EndFrame.lin_eq_linAt (hJ : ∀ z, A.J (p, z) = J z.2) {r k : ℝ × ℝ → SFT.Orbit.Tgt ι} {y : ℝ × ℝ} (hr : DifferentiableAt ℝ r y) :
    A.lin p r k y = SFT.Orbit.linAt J (A.mp p r) k y := by
  have h1 : HasFDerivAt (A.mp p r) _ y := (EndFrame.hasFDerivAt_loop A.smooth_q p y).add hr.hasFDerivAt
  have e1 : fderiv ℝ (A.mp p r) y (0, 1) = A.qt (p, y.2) + fderiv ℝ r y (0, 1) := by
    rw [h1.fderiv]; simp [EndFrame.qt]
  have e2 : fderiv ℝ A.J (p, A.mp p r y) (0, k y) = fderiv ℝ J (A.mp p r y).2 (k y).2 := by
    have hJ2 : (fun z => A.J (p, z)) = J ∘ Prod.snd := funext hJ
    have h2 := (A.smooth_J.differentiable (by simp) (p, A.mp p r y)).hasFDerivAt.comp (A.mp p r y) (hasFDerivAt_prodMk_right p _)
    have hJd : DifferentiableAt ℝ J (A.mp p r y).2 := by
      have h4 : J = fun z => A.J (p, ((0 : ℝ), z)) := funext fun z => (hJ (0, z)).symm
      have h6 : ContDiff ℝ ∞ fun z : ι → ℝ => A.J (p, ((0 : ℝ), z)) := A.smooth_J.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      rw [← h4] at h6
      exact h6.differentiable (by simp) _
    have h3 := hJd.hasFDerivAt.comp (A.mp p r y) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ι → ℝ))
    rw [← hJ2] at h3
    exact congrArg (fun L => L (k y)) (HasFDerivAt.unique h2 h3)
  rw [EndFrame.lin, SFT.Orbit.linAt, e1, e2, hJ]

variable {β : ℝ → ℝ} {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} {R ϑ σ : ℝ}

lemma gluR_shift (b : Bool) (y : ℝ × ℝ) : gluR β (fun b y => f b (y + (σ, 0))) (R - 2 * σ) ϑ b y = gluR β f R ϑ b (y + (σ, 0)) := by
  rw [gluR, gluR, show y.1 - (R - 2 * σ) / 2 = (y + (σ, (0 : ℝ))).1 - R / 2 by simp only [Prod.fst_add]; ring,
    show ((R - 2 * σ, ϑ) - y + (σ, (0 : ℝ))) = (R, ϑ) - (y + (σ, 0)) from Prod.ext (by simp only [Prod.fst_add, Prod.fst_sub]; ring) (by simp)]

lemma antR_shift (y : ℝ × ℝ) : antR β (fun b y => f b (y + (σ, 0))) (R - 2 * σ) ϑ y = antR β f R ϑ (y + (σ, 0)) := by
  rw [antR, antR, show y.1 - (R - 2 * σ) / 2 = (y + (σ, (0 : ℝ))).1 - R / 2 by simp only [Prod.fst_add]; ring,
    show ((R - 2 * σ, ϑ) - y + (σ, (0 : ℝ))) = (R, ϑ) - (y + (σ, 0)) from Prod.ext (by simp only [Prod.fst_add, Prod.fst_sub]; ring) (by simp)]

lemma gluR_congr {b : Bool} {y : ℝ × ℝ} (h : ∀ b (z : ℝ × ℝ), 1 < z.1 → f b z = g b z) (h1 : 1 < y.1) (h2 : y.1 < R - 1) : gluR β f R ϑ b y = gluR β g R ϑ b y := by
  rw [gluR, gluR, h b y h1, h (!b) _ (by change 1 < R - y.1; linarith)]

end Calc

/-! ## 3. The frames of a neck -/

section Frames

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set P}

/-- **The frames `Φ` belong to the data `N`, `Dx`, `Dy`** of a neck: they are frames along the asymptotic loops, in the coordinates `(s, t)` and `(-s', -t')`; they carry the constant
complex structure and the loop `S` to the coefficients `N.Jx`, `N.Sx` of the filler, constants `e_j` to the columns `X_j`, and the weight `W` to the dual loops `Y_j`. -/
structure IsNeckFrame (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) (Φ : NeckFrame P E (SFT.Orbit.Tgt ι) K) : Prop where
  Jt : ∀ p z, (Φ.side true).J (p, z) = Dx.J (p, z.2)
  Jf : ∀ p z, (Φ.side false).J (p, z) = Dy.J (p, z.2)
  qt : ∀ p t, (Φ.side true).q (p, t) = (0, Dx.q (p, t))
  qf : ∀ p t, (Φ.side false).q (p, t) = (0, Dy.q (p, -t))
  NJ : ∀ p ∈ K, ∀ t u, act N.Jx p t ((Φ.side true).G (p, t) u) = (Φ.side true).G (p, t) (Φ.J₀ u)
  NS : ∀ p ∈ K, ∀ t u, act N.Jx p t ((Φ.side true).Gt (p, t) u) + act N.Sx p t ((Φ.side true).G (p, t) u) = (Φ.side true).G (p, t) ((Φ.side true).S p t u)
  con : ∀ p ∈ K, ∃ e : κ → E, (∀ j, Φ.pr (e j) = e j) ∧ (∀ j t, colV N.Xx j (p, t) = (Φ.side true).G (p, t) (e j)) ∧
    ∀ t u, Φ.pr (Φ.W true (p, t) u) = ∑ j, N.Yx.app p t ((vecE ι).symm ((Φ.side true).G (p, t) u)) j • e j
  isMatch : ∀ p ∈ K, p ∈ N.D ∩ N.C → N.a p ≠ 0 → Φ.IsMatch p (glTwist (N.a p))

lemma act_add (A : LoopMat P (Option ι) (Option ι)) (p : P) (t : ℝ) (z z' : SFT.Orbit.Tgt ι) : act A p t (z + z') = act A p t z + act A p t z' := by
  rw [act, map_add, app_add, map_add]; rfl

variable (Φ : NeckFrame P E (SFT.Orbit.Tgt ι) K) {Λ : Type} {q : Λ → P} (hK : IsCompact K) (hq : ∀ l, q l ∈ K)

/-- The frames at the parameters `q l`. -/
def NeckFrame.frames : EndFrames Λ E ι where
  G i t := (Φ.side i.2).G (q i.1, t)
  L i t := (Φ.side i.2).L (q i.1, t)
  smooth_G := uniSmooth_bool (fun _ _ => zero_le_one) fun b => uniSmooth_loop hK (Φ.side b).smooth_G (Φ.side b).per_G hq
  smooth_L := uniSmooth_bool (fun _ _ => zero_le_one) fun b => uniSmooth_loop hK (Φ.side b).smooth_L (Φ.side b).per_L hq
  L_G i t u := (Φ.side i.2).L_G _ (hq _) t u
  G_L i t u := (Φ.side i.2).G_L _ (hq _) t u

variable {Φ} {p : P} (hp : p ∈ K)

/-- Functions in the frame. -/
def inFrame (Φ : NeckFrame P E (SFT.Orbit.Tgt ι) K) (p : P) (f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι) (b : Bool) (y : ℝ × ℝ) : E := (Φ.side b).L (p, y.2) (f b y)

lemma differentiable_inFrame {f : ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : ContDiff ℝ 1 f) (b : Bool) : ContDiff ℝ 1 fun y : ℝ × ℝ => (Φ.side b).L (p, y.2) (f y) :=
  (((Φ.side b).smooth_L.of_le (by exact_mod_cast le_top)).comp (contDiff_const.prodMk contDiff_snd)).clm_apply hf

include hp in
/-- The operator in the frame. -/
lemma op_inFrame (b : Bool) (r : ℝ × ℝ → SFT.Orbit.Tgt ι) {f : ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : ContDiff ℝ 1 f) (y : ℝ × ℝ) :
    (1 / 2 : ℝ) • (fderiv ℝ (fun y => (Φ.side b).L (p, y.2) (f y)) y (1, 0) + (Φ.side b).jj p r y (fderiv ℝ (fun y => (Φ.side b).L (p, y.2) (f y)) y (0, 1))) +
      (Φ.side b).nn p r y ((Φ.side b).L (p, y.2) (f y)) + (1 / 2 : ℝ) • (Φ.side b).S p y.2 ((Φ.side b).L (p, y.2) (f y)) = (Φ.side b).L (p, y.2) ((Φ.side b).lin p r f y) := by
  have h1 := (Φ.side b).frame_op hp r (η := fun y => (Φ.side b).L (p, y.2) (f y)) (x := y) ((differentiable_inFrame hf b).differentiable (by simp) y)
  simp only [(Φ.side b).G_L p hp] at h1
  rw [← h1, (Φ.side b).L_G p hp]

/-! ## 4. The operator on a glued neck -/

section Neck

variable {ρ : ℝ} {r : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hr : Φ.IsRem ρ r) {β : ℝ → ℝ} (hβ : IsCutoff β) {R ϑ : ℝ} (hR : 14 ≤ R) (hM : Φ.IsMatch p ϑ)

/-- The functional for one neck. -/
abbrev mid1 := NeckFrame.midFun hK hr (fun _ : Unit => hp) hβ (fun _ => hR) (fun _ => hM)

/-- The data for one neck. -/
abbrev dat1 := (NeckFrame.neckLoops hK hr (fun _ : Unit => hp) hβ (fun _ => hR) (fun _ => hM)).data

variable {F G : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hF : ∀ b, ContDiff ℝ 1 (F b)) (pF : ∀ b s t, F b (s, t + 1) = F b (s, t))

/-- `⊕` in the frame. -/
lemma glu_inFrame (b : Bool) (y : ℝ × ℝ) : (dat1 hK hp hr hβ hR hM).glu (fun i => inFrame Φ p F i.2) ((), b) y = (Φ.side b).L (p, y.2) (gluR β F R ϑ b y) := by
  change β (y.1 - R / 2) • (Φ.side b).L (p, y.2) (F b y) + (1 - β (y.1 - R / 2)) • (Φ.side !b).L (p, ϑ - y.2) (F (!b) ((R, ϑ) - y)) = _
  rw [(hM.side' b).L_eq, gluR, map_add, map_smul, map_smul]

/-- `⊕̂` in the frame. -/
lemma gluF_inFrame (y : ℝ × ℝ) : (dat1 hK hp hr hβ hR hM).gluF (fun i y => sgn i.2 • inFrame Φ p G i.2 y) ((), true) y = (Φ.side true).L (p, y.2) (gluR β G R ϑ true y) := by
  change β (y.1 - R / 2) • sgn true • (Φ.side true).L (p, y.2) (G true y) - (1 - β (y.1 - R / 2)) • sgn false • (Φ.side false).L (p, ϑ - y.2) (G false ((R, ϑ) - y)) = _
  rw [hM.side.L_eq, gluR, map_add, map_smul, map_smul]
  simp only [sgn, Bool.not_true]
  simp only [if_true, Bool.false_eq_true, if_false]
  module

/-- `⊖̂` in the frame. -/
lemma antF_inFrame (y : ℝ × ℝ) : (dat1 hK hp hr hβ hR hM).antF (fun i y => sgn i.2 • inFrame Φ p G i.2 y) ((), true) y = (Φ.side true).L (p, y.2) (antR β G R ϑ y) := by
  change -(β (y.1 - R / 2) • sgn false • (Φ.side false).L (p, ϑ - y.2) (G false ((R, ϑ) - y))) - (1 - β (y.1 - R / 2)) • sgn true • (Φ.side true).L (p, y.2) (G true y) = _
  rw [hM.side.L_eq, antR, map_add, map_smul, map_smul]
  simp only [sgn]
  simp only [if_true, Bool.false_eq_true, if_false]
  module

/-- `⊖` in the frame. -/
lemma ant_inFrame (M : Unit × Bool → E) (y : ℝ × ℝ) : (dat1 hK hp hr hβ hR hM).ant M (fun i => inFrame Φ p F i.2) ((), true) y =
    (Φ.side true).L (p, y.2) (antR β F R ϑ y) - (2 * β (y.1 - R / 2) - 1) • M ((), true) := by
  change β (y.1 - R / 2) • ((Φ.side false).L (p, ϑ - y.2) (F false ((R, ϑ) - y)) - M _) - (1 - β (y.1 - R / 2)) • ((Φ.side true).L (p, y.2) (F true y) - M _) = _
  rw [hM.side.L_eq, antR, map_add, map_smul, map_smul]
  module

include hF in
/-- `L ⊕` in the frame. -/
lemma lin_inFrame (b : Bool) (y : ℝ × ℝ) : (dat1 hK hp hr hβ hR hM).lin ((dat1 hK hp hr hβ hR hM).glu (fun i => inFrame Φ p F i.2)) ((), b) y =
    (Φ.side b).L (p, y.2) ((Φ.side b).lin p (gluR β r R ϑ b) (gluR β F R ϑ b) y) := by
  have e : (dat1 hK hp hr hβ hR hM).glu (fun i => inFrame Φ p F i.2) ((), b) = fun y => (Φ.side b).L (p, y.2) (gluR β F R ϑ b y) := funext fun y => glu_inFrame hK hp hr hβ hR hM b y
  have hd : ContDiff ℝ 1 (gluR β F R ϑ b) := contDiff_gluR hβ hF R ϑ b
  rw [NeckLoops.lin_eq _ (by rw [e]; exact (differentiable_inFrame hd b).differentiable (by simp) y), EndLoops.op, LinCoeff.op, e]
  exact op_inFrame hp b (gluR β r R ϑ b) hd y

include hβ hF in
lemma contDiff_antR : ContDiff ℝ 1 (antR β F R ϑ) := by
  have h1 : ContDiff ℝ 1 fun y : ℝ × ℝ => β (y.1 - R / 2) := (hβ.smooth.of_le (by exact_mod_cast le_top)).comp (by fun_prop)
  exact ((h1.sub contDiff_const).smul (hF true)).add (h1.smul ((hF false).comp (by fun_prop)))

variable {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} (hN : IsNeckFrame N Dx Dy Φ)

/-- The constants of the filler. -/
def lamF (N : NeckData P (Option ι) κ) (β : ℝ → ℝ) (R ϑ : ℝ) (p : P) (F : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι) (j : κ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, N.Yx.app p t ((vecE ι).symm (gluR β F R ϑ true (R / 2, t))) j

include hN hF in
/-- The constant of the operator, in the frame. -/
lemma mid_inFrame : Φ.pr ((mid1 hK hp hr hβ hR hM).f ((dat1 hK hp hr hβ hR hM).glu (fun i => inFrame Φ p F i.2)) ((), true)) = (mid1 hK hp hr hβ hR hM).f ((dat1 hK hp hr hβ hR hM).glu (fun i => inFrame Φ p F i.2)) ((), true) ∧
    ∀ t, ∑ j, lamF N β R ϑ p F j • colV N.Xx j (p, t) = (Φ.side true).G (p, t) ((mid1 hK hp hr hβ hR hM).f ((dat1 hK hp hr hβ hR hM).glu (fun i => inFrame Φ p F i.2)) ((), true)) := by
  obtain ⟨e, e1, e2, e3⟩ := hN.con p hp
  have hd : ContDiff ℝ 1 (gluR β F R ϑ true) := contDiff_gluR hβ hF R ϑ true
  have hc : Continuous fun t : ℝ => gluR β F R ϑ true (R / 2, t) := hd.continuous.comp (continuous_const.prodMk continuous_id)
  have key : (mid1 hK hp hr hβ hR hM).f ((dat1 hK hp hr hβ hR hM).glu (fun i => inFrame Φ p F i.2)) ((), true) = ∑ j, lamF N β R ϑ p F j • e j := by
    have k1 : (mid1 hK hp hr hβ hR hM).f ((dat1 hK hp hr hβ hR hM).glu (fun i => inFrame Φ p F i.2)) ((), true) =
        Φ.pr (∫ t in Ioc (0 : ℝ) 1, Φ.W true (p, t) ((dat1 hK hp hr hβ hR hM).glu (fun i => inFrame Φ p F i.2) ((), true) (R / 2, t))) := rfl
    simp only [glu_inFrame] at k1
    have c1 : Continuous fun t : ℝ => Φ.W true (p, t) ((Φ.side true).L (p, t) (gluR β F R ϑ true (R / 2, t))) :=
      ((Φ.smooth_W true).continuous.comp (by fun_prop : Continuous fun t : ℝ => (p, t))).clm_apply ((((Φ.side true).smooth_L.continuous).comp (by fun_prop : Continuous fun t : ℝ => (p, t))).clm_apply hc)
    rw [k1, ← ContinuousLinearMap.integral_comp_comm _ ((c1.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self)]
    simp only [e3, (Φ.side true).G_L p hp]
    have c2 : ∀ j, Continuous fun t : ℝ => N.Yx.app p t ((vecE ι).symm (gluR β F R ϑ true (R / 2, t))) j := fun j =>
      continuous_finsetSum _ fun i _ => ((N.Yx.smooth j i).continuous.comp (by fun_prop)).mul ((continuous_apply i).comp ((vecE ι).symm.continuous.comp hc))
    have c3 := integral_finsetSum (μ := volume.restrict (Ioc (0 : ℝ) 1)) Finset.univ (f := fun j t => N.Yx.app p t ((vecE ι).symm (gluR β F R ϑ true (R / 2, t))) j • e j)
      fun j _ => (((c2 j).smul continuous_const).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    exact c3.trans (Finset.sum_congr rfl fun j _ => integral_smul_const _ _)
  rw [key]
  refine ⟨by simp only [map_sum, map_smul, e1], fun t => ?_⟩
  simp only [map_sum, map_smul, e2]

include hN hF in
/-- **The operator of the filler in the frame.** -/
lemma anti_inFrame (y : ℝ × ℝ) : (2 : ℝ) • dbarS Φ.J₀ ((Φ.side true).S p) ((dat1 hK hp hr hβ hR hM).ant ((mid1 hK hp hr hβ hR hM).f ((dat1 hK hp hr hβ hR hM).glu (fun i => inFrame Φ p F i.2))) (fun i => inFrame Φ p F i.2) ((), true)) y =
    (Φ.side true).L (p, y.2) (fderiv ℝ (antR β F R ϑ) y (1, 0) + act N.Jx p y.2 (fderiv ℝ (antR β F R ϑ) y (0, 1)) + act N.Sx p y.2 (antR β F R ϑ y) -
      (2 * deriv β (y.1 - R / 2)) • ∑ j, lamF N β R ϑ p F j • colV N.Xx j (p, y.2)) := by
  obtain ⟨h1, h2⟩ := mid_inFrame hK hp hr hβ hR hM hF hN
  set M := (mid1 hK hp hr hβ hR hM).f ((dat1 hK hp hr hβ hR hM).glu (fun i => inFrame Φ p F i.2)) with hMd
  set A := antR β F R ϑ with hA
  let η : ℝ × ℝ → E := fun y => (Φ.side true).L (p, y.2) (A y)
  have hA1 : ContDiff ℝ 1 A := contDiff_antR hβ hF
  have hη : Differentiable ℝ η := (differentiable_inFrame hA1 true).differentiable (by simp)
  have e1 : (dat1 hK hp hr hβ hR hM).ant M (fun i => inFrame Φ p F i.2) ((), true) = fun y => η y - (2 * β (y.1 - R / 2) - 1) • M ((), true) := funext fun y => ant_inFrame hK hp hr hβ hR hM M y
  have hb : HasDerivAt β (deriv β (y.1 - R / 2)) (y.1 - R / 2) := (hβ.smooth.differentiable (by simp) _).hasDerivAt
  have h3 : HasFDerivAt (fun y : ℝ × ℝ => (2 * β (y.1 - R / 2) - 1) • M ((), true)) (((2 * deriv β (y.1 - R / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (M ((), true))) y := by
    have h4 := ((hb.comp_hasFDerivAt y ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y)).sub_const (R / 2))).const_mul 2).sub_const 1
    exact (h4.congr_fderiv (by ext <;> simp)).smul_const _
  have e2 : HasFDerivAt (fun y => η y - (2 * β (y.1 - R / 2) - 1) • M ((), true)) _ y := (hη y).hasFDerivAt.sub h3
  have hAG : A = fun y => (Φ.side true).G (p, y.2) (η y) := funext fun y => ((Φ.side true).G_L p hp y.2 (A y)).symm
  have e3 : ∀ v, fderiv ℝ A y v = (Φ.side true).G (p, y.2) (fderiv ℝ η y v) + v.2 • (Φ.side true).Gt (p, y.2) (η y) := fun v => by
    have h5 := (EndFrame.hasFDerivAt_loop (Φ.side true).smooth_G p y).clm_apply (hη y).hasFDerivAt
    conv_lhs => rw [hAG]
    rw [h5.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply]
    rw [show ((0 : P), v.2) = v.2 • ((0 : P), (1 : ℝ)) by simp, map_smul]; rfl
  have hS : (Φ.side true).S p y.2 (M ((), true)) = 0 := by
    have := Φ.cls.S_pr _ (Φ.S_mem true p hp) y.2 (M ((), true))
    rwa [h1] at this
  have e4 := hN.NS p hp y.2 (η y)
  rw [h2, e3, e3, act_add]
  simp only [one_smul, zero_smul, add_zero]
  rw [hN.NJ p hp, add_assoc ((Φ.side true).G (p, y.2) (fderiv ℝ η y (1, 0))), add_assoc ((Φ.side true).G (p, y.2) (Φ.J₀ (fderiv ℝ η y (0, 1)))), show A y = (Φ.side true).G (p, y.2) (η y) from congrFun hAG y, e4,
    ← map_smul, ← map_add, ← map_add, ← map_sub, (Φ.side true).L_G p hp, dbarS, dbarC, e1, e2.fderiv]
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.coe_fst', map_sub, map_smul, hS]
  simp only [smul_eq_mul, mul_one, mul_zero, zero_smul, sub_zero, smul_zero]
  module

include hN hF pF in
/-- **The operator on a glued neck, in the frames.** -/
theorem op_neck (hA : ∀ y : ℝ × ℝ, 1 < y.1 → y.1 < R - 1 → gluR β G R ϑ true y = (Φ.side true).lin p (gluR β r R ϑ true) (gluR β F R ϑ true) y)
    (hB : ∀ y : ℝ × ℝ, antR β G R ϑ y = fderiv ℝ (antR β F R ϑ) y (1, 0) + act N.Jx p y.2 (fderiv ℝ (antR β F R ϑ) y (0, 1)) + act N.Sx p y.2 (antR β F R ϑ y) -
      (2 * deriv β (y.1 - R / 2)) • ∑ j, lamF N β R ϑ p F j • colV N.Xx j (p, y.2)) (b : Bool) {y : ℝ × ℝ} (hy : 1 < y.1) :
    sgn b • (Φ.side b).L (p, y.2) (G b y) = (mid1 hK hp hr hβ hR hM).op (fun i => inFrame Φ p F i.2) ((), b) y := by
  set D := dat1 hK hp hr hβ hR hM
  set μ := mid1 hK hp hr hβ hR hM
  let h : Unit × Bool → ℝ × ℝ → E := fun i => inFrame Φ p F i.2
  let ξ : Unit × Bool → ℝ × ℝ → E := fun i y => sgn i.2 • inFrame Φ p G i.2 y
  have hper : ∀ i s t, h i (s, t + 1) = h i (s, t) := fun i s t => by simp only [h, inFrame, (Φ.side i.2).per_L, pF]
  have rg : D.rf (D.glu h) = D.glu h := NeckData.rf_glu h
  -- `⊕`
  have a1 : ∀ y : ℝ × ℝ, 1 < y.1 → y.1 < R - 1 → D.gluF ξ ((), true) y = D.lin (D.glu h) ((), true) y := fun y h1 h2 => by
    rw [gluF_inFrame hK hp hr hβ hR hM, hA y h1 h2, lin_inFrame hK hp hr hβ hR hM hF]
  have a2 : ∀ b (y : ℝ × ℝ), 1 < y.1 → y.1 < R - 1 → D.gluF ξ ((), b) y = D.lin (D.glu h) ((), b) y := fun b y h1 h2 => by
    cases b
    · have e1 := NeckData.rf_gluF (D := D.toNeckData) ξ ((), false) y
      have e2 := LoopNeck.rf_lin rg ((), false) y
      have e3 := a1 ((R, ϑ) - y) (by change 1 < R - y.1; linarith) (by change R - y.1 < R - 1; linarith)
      exact neg_injective (e1.symm.trans (e3.trans e2))
    · exact a1 y h1 h2
  -- `⊖`
  have b1 : ∀ y, D.antF ξ ((), true) y = (2 : ℝ) • dbarS D.J (D.S ((), true)) (D.ant (μ.f (D.glu h)) h ((), true)) y := fun y => by
    rw [antF_inFrame hK hp hr hβ hR hM, hB]
    exact (anti_inFrame hK hp hr hβ hR hM hF hN y).symm
  have b2 : ∀ b y, D.antF ξ ((), b) y = (2 : ℝ) • dbarS D.J (D.S ((), b)) (D.ant (μ.f (D.glu h)) h ((), b)) y := fun b y => by
    cases b
    · have e1 := NeckData.rf_antF (D := D.toNeckData) ξ ((), false) y
      have hM' : ∀ i, μ.f (D.glu h) (D.inv i) = μ.f (D.glu h) i := μ.inv _ rg (MidFun.glu_per' hper)
      have e2 : D.ant (μ.f (D.glu h)) h ((), false) = fun z => (-1 : ℝ) • D.ant (μ.f (D.glu h)) h ((), true) ((R, ϑ) - z) := funext fun z => by
        have := NeckData.rf_ant (D := D.toNeckData) hM' h ((), false) z
        rw [neg_one_smul]
        exact (neg_eq_iff_eq_neg.2 this).symm
      have e3 : D.S ((), false) = fun t => -D.S ((), true) (ϑ - t) := LoopNeck.S_inv_eq (D := D) ((), true)
      rw [← e1, e2, dbarS_const_smul, e3]
      have e4 := dbarS_reflect D.J (D.S ((), true)) (D.ant (μ.f (D.glu h)) h ((), true)) (R, ϑ) y
      change D.antF ξ ((), true) ((R, ϑ) - y) = _
      rw [b1, e4]; module
    · exact b1 y
  have e0 : sgn b • (Φ.side b).L (p, y.2) (G b y) = ξ ((), b) y := rfl
  rw [e0, NeckData.gluF_antF (D := D.toNeckData) ξ ((), b) y, μ.op_eq hper, b2]
  congr 1
  rcases lt_or_ge y.1 (R - 1) with h2 | h2
  · rw [a2 b y hy h2]
  · have e5 : D.b ((), b) y = 0 := NeckData.b_zero (D := D.toNeckData) (by change R / 2 + 1 ≤ y.1; linarith)
    rw [e5, Neck.F3_zero, zero_smul, zero_smul]

end Neck

end Frames

/-! ## 5. The readings -/

section Reading

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set P} {Φ : NeckFrame P E (SFT.Orbit.Tgt ι) K}
  {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} (hN : IsNeckFrame N Dx Dy Φ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))
  {m : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {r : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}
  (hr' : ∀ (m : ℕ) (hk : 2 ≤ ℓ + 1 + m) (f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι), IsRep hk (hh m).choose f → ∀ b (y : ℝ × ℝ), 1 ≤ y.1 → r b y = f b (y + (σ, 0)))
  {p : P} {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}

lemma exists_isRep_one {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} (hk : 2 ≤ ℓ + m) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : ∃ f, IsRep hk x f := by
  obtain ⟨u, v, rfl⟩ := exists_pr m x
  exact ⟨_, isRep_repF hk u v⟩

include hN hσ hr' in
/-- The values for `a(v) = 0`. -/
lemma free_lin (ha : N.a p = 0) (hf : IsRep (by omega : 2 ≤ ℓ + 1 + m) k f) (hg : IsRep (by omega : 2 ≤ ℓ + m) (linGlued N Dx Dy hℓ δ h0 hmono hβ hh p m k) g) (hr1 : ∀ b, Differentiable ℝ (r b))
    (b : Bool) {y : ℝ × ℝ} (hy : 1 < y.1) : sgn b • g b (y + (σ, 0)) = (Φ.side b).lin p (r b) (fun z => f b (z + (σ, 0))) y := by
  obtain ⟨f₀, hf₀⟩ := exists_isRep_one (by omega : 2 ≤ ℓ + 1 + m) (hh m).choose
  rw [linGlued_of_zero N Dx Dy hℓ δ h0 hmono hβ hh ha] at hg
  have h1 := linPairAt_rep hℓ hh p hf₀ hf hg (y := y + (σ, 0)) (by simp only [Prod.fst_add]; linarith)
  have hev : ∀ᶠ z : ℝ × ℝ in 𝓝 y, 1 < z.1 := (continuous_fst.tendsto y).eventually (lt_mem_nhds hy)
  cases b
  · rw [(Φ.side false).lin_eq_linAt (J := fun z => Dy.J (p, z)) (hN.Jf p) (hr1 false y), h1.2]
    have e := linAt_neg (J := fun z => Dy.J (p, z)) (w := fun z => (0, Dy.q (p, -z.2)) + f₀ false z) (w' := f false) (y + (σ, 0))
    have e1 : (fun z : ℝ × ℝ => (0, Dy.q (p, -(-z).2)) + f₀ false (-z)) = Dy.cylMap 0 0 p + fun y => f₀ false (-y) := funext fun z => by
      simp [CRData.cylMap]
    rw [e1] at e
    rw [e, sgn, if_neg (by simp), smul_neg, neg_one_smul, neg_neg, ← linAt_shift]
    refine linAt_congr ?_ Filter.EventuallyEq.rfl
    filter_upwards [hev] with z hz
    rw [EndFrame.mp, hN.qf, hr' m _ f₀ hf₀ false z hz.le]; simp
  · rw [(Φ.side true).lin_eq_linAt (J := fun z => Dx.J (p, z)) (hN.Jt p) (hr1 true y), h1.1, sgn, if_pos rfl, one_smul, ← linAt_shift]
    refine linAt_congr ?_ Filter.EventuallyEq.rfl
    filter_upwards [hev] with z hz
    rw [EndFrame.mp, hN.qt, hr' m _ f₀ hf₀ true z hz.le]
    simp [CRData.cylMap]

/-- The values vanish near the ends if the functions vanish there, for `a(v) = 0`. -/
lemma free_zero (ha : N.a p = 0) (hf : IsRep (by omega : 2 ≤ ℓ + 1 + m) k f) (hg : IsRep (by omega : 2 ≤ ℓ + m) (linGlued N Dx Dy hℓ δ h0 hmono hβ hh p m k) g) {s : ℝ}
    (hz : ∀ b (y : ℝ × ℝ), y.1 < s → f b y = 0) (b : Bool) {y : ℝ × ℝ} (hy0 : 0 < y.1) (hy : y.1 < s) : g b y = 0 := by
  obtain ⟨f₀, hf₀⟩ := exists_isRep_one (by omega : 2 ≤ ℓ + 1 + m) (hh m).choose
  rw [linGlued_of_zero N Dx Dy hℓ δ h0 hmono hβ hh ha] at hg
  have h1 := linPairAt_rep hℓ hh p hf₀ hf hg hy0
  cases b
  · rw [h1.2]
    refine linAt_zero ?_
    filter_upwards [(continuous_fst.neg.tendsto (-y)).eventually (gt_mem_nhds (show -(-y).1 < s by simpa using hy))] with z hz'
    exact hz false _ hz'
  · rw [h1.1]
    refine linAt_zero ?_
    filter_upwards [(continuous_fst.tendsto y).eventually (gt_mem_nhds hy)] with z hz'
    exact hz true _ hz'

variable {T : ℝ} (hC : IsCRNeck N Dx Dy T)

include hC in
/-- The values vanish near the ends if the functions vanish there, for `a(v) ≠ 0`. -/
lemma neck_zero (hv : p ∈ N.D ∩ N.C) (ha : N.a p ≠ 0) (hf : IsRep (by omega : 2 ≤ ℓ + 1 + m) k f) (hg : IsRep (by omega : 2 ≤ ℓ + m) (linGlued N Dx Dy hℓ δ h0 hmono hβ hh p m k) g) {s : ℝ}
    (hs : s ≤ glLength (N.a p) / 2 - 1) (hz : ∀ b (y : ℝ × ℝ), y.1 < s → f b y = 0) (b : Bool) {y : ℝ × ℝ} (hy0 : 0 < y.1) (hy : y.1 < s) : g b y = 0 := by
  obtain ⟨f₀, hf₀⟩ := exists_isRep_one (by omega : 2 ≤ ℓ + 1 + m) (hh m).choose
  have hR := N.two_le_R hv ha
  have key := fun {y} (hy : y.1 ∈ Ioo 0 (glLength (N.a p))) => gluR_linGlued hℓ hβ hh hC hv ha hf₀ hf hg (y := y) hy
  set R := glLength (N.a p)
  set ϑ := glTwist (N.a p)
  cases b
  · have h1 : g false y = gluR β g R ϑ true ((R, ϑ) - y) := by
      rw [gluR, hβ.zero_of_ge (by simp only [Prod.fst_sub]; linarith), sub_sub_cancel]; simp
    rw [h1, key ⟨by simp only [Prod.fst_sub]; linarith, by simp only [Prod.fst_sub]; linarith⟩]
    refine linAt_zero ?_
    have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 ((R, ϑ) - y), R - s < z.1 := (continuous_fst.tendsto _).eventually (lt_mem_nhds (by simp only [Prod.fst_sub]; linarith))
    filter_upwards [h2] with z hz'
    rw [gluR, hβ.zero_of_ge (by linarith), Bool.not_true, hz false _ (by simp only [Prod.fst_sub]; linarith)]; simp
  · have h1 : g true y = gluR β g R ϑ true y := by
      rw [gluR, hβ.one_of_le _ (by linarith)]; simp
    rw [h1, key ⟨hy0, by linarith⟩]
    refine linAt_zero ?_
    filter_upwards [(continuous_fst.tendsto y).eventually (gt_mem_nhds hy)] with z hz'
    rw [gluR, hβ.one_of_le _ (by linarith), hz true _ hz']; simp

include hN hC hr' in
/-- The glued values for `a(v) ≠ 0`. -/
lemma neck_lin (hv : p ∈ N.D ∩ N.C) (ha : N.a p ≠ 0) (hf : IsRep (by omega : 2 ≤ ℓ + 1 + m) k f) (hg : IsRep (by omega : 2 ≤ ℓ + m) (linGlued N Dx Dy hℓ δ h0 hmono hβ hh p m k) g)
    (hσ : 0 ≤ σ) (hr1 : ∀ b, ContDiff ℝ 1 (r b)) {y : ℝ × ℝ} (h1 : 1 < y.1) (h2 : y.1 < glLength (N.a p) - 2 * σ - 1) :
    gluR β (fun b y => g b (y + (σ, 0))) (glLength (N.a p) - 2 * σ) (glTwist (N.a p)) true y =
      (Φ.side true).lin p (gluR β r (glLength (N.a p) - 2 * σ) (glTwist (N.a p)) true) (gluR β (fun b y => f b (y + (σ, 0))) (glLength (N.a p) - 2 * σ) (glTwist (N.a p)) true) y := by
  obtain ⟨f₀, hf₀⟩ := exists_isRep_one (by omega : 2 ≤ ℓ + 1 + m) (hh m).choose
  rw [gluR_shift, gluR_linGlued hℓ hβ hh hC hv ha hf₀ hf hg ⟨by simp only [Prod.fst_add]; linarith, by simp only [Prod.fst_add]; linarith⟩,
    (Φ.side true).lin_eq_linAt (J := fun z => Dx.J (p, z)) (hN.Jt p) ((contDiff_gluR hβ hr1 _ _ true).differentiable (by simp) y), ← linAt_shift]
  refine linAt_congr ?_ (Eventually.of_forall fun z => (gluR_shift true z).symm)
  have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝 y, 1 < z.1 := (continuous_fst.tendsto y).eventually (lt_mem_nhds h1)
  have e2 : ∀ᶠ z : ℝ × ℝ in 𝓝 y, z.1 < glLength (N.a p) - 2 * σ - 1 := (continuous_fst.tendsto y).eventually (gt_mem_nhds h2)
  filter_upwards [e1, e2] with z h3 h4
  rw [EndFrame.mp, hN.qt, gluR_congr (g := fun b y => f₀ b (y + (σ, 0))) (fun b z hz => hr' m _ f₀ hf₀ b z hz.le) h3 h4, gluR_shift]
  simp [CRData.cylMap]

variable {ρ : ℝ} (hK : IsCompact K) (hr : Φ.IsRem ρ r) {Λ : Type} {q : Λ → P} (hq : ∀ l, q l ∈ K) (hk : 2 ≤ ℓ + m) (hd1 : 0 < δ m) (hd2 : δ m < δ (m + 1)) (hd3 : δ (m + 1) < ρ) (hd4 : δ (m + 1) < Φ.gap)
  (hb : ∃ C, ∀ l, ‖linGlued N Dx Dy hℓ δ h0 hmono hβ hh (q l) m‖ ≤ C)

lemma contDiff_shift {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : ∀ b, ContDiff ℝ 1 (f b)) (σ : ℝ) (b : Bool) : ContDiff ℝ 1 fun y => f b (y + (σ, 0)) := (hf b).comp (by fun_prop)

include hN hσ hr' hb in
/-- **The operators `𝓛'_v`, `a(v) = 0`, read in the frames.** -/
theorem isReading_free (ha : ∀ l, N.a (q l) = 0) :
    IsReading (ℓ := ℓ) hk (fun l => linGlued N Dx Dy hℓ δ h0 hmono hβ hh (q l) m) σ (Φ.frames hK hq) (NeckFrame.freePar hK hr hq hk hd1 hd2 hd3 hd4).op where
  bdd := hb
  eq l x f g hf hg b y hy := by
    have h1 := free_lin hN hℓ δ h0 hmono hβ hh hσ hr' (ha l) hf hg (fun b => (hr.smooth.smooth b).differentiable (by simp)) b hy
    have h2 := op_inFrame (Φ := Φ) (hq l) b (r b) (contDiff_shift (cls_one hf (by omega)) σ b) y
    refine Eq.trans ?_ h2.symm
    rw [← h1, map_smul]; rfl
  zero l x f g hf hg hz b y hy0 hy := free_zero hℓ δ h0 hmono hβ hh (ha l) hf hg hz b hy0 (by linarith)

include hN hσ hr' hb hC in
/-- **The operators `𝓛'_v`, `a(v) ≠ 0`, read in the frames.** -/
theorem isReading_neck (hv : ∀ l, q l ∈ N.D ∩ N.C) (ha : ∀ l, N.a (q l) ≠ 0) (hR : ∀ l, 14 ≤ glLength (N.a (q l)) - 2 * σ) :
    IsReading (ℓ := ℓ) hk (fun l => linGlued N Dx Dy hℓ δ h0 hmono hβ hh (q l) m) σ (Φ.frames hK hq)
      (NeckFrame.neckPar hK hr hβ hq hk hd1 hd2 hd3 hd4 hR fun l => hN.isMatch (q l) (hq l) (hv l) (ha l)).op where
  bdd := hb
  eq l x f g hf hg b y hy := by
    refine op_neck hK (hq l) hr hβ (hR l) (hN.isMatch (q l) (hq l) (hv l) (ha l)) (contDiff_shift (cls_one hf (by omega)) σ)
      (fun b s t => (hf.cls b).per _ _ |> fun h => by simpa only [Prod.mk_add_mk, add_zero] using h) hN (G := fun b y => g b (y + (σ, 0))) (fun y h1 h2 => ?_) (fun y => ?_) b hy
    · exact neck_lin hN hℓ δ h0 hmono hβ hh hr' hC (hv l) (ha l) hf hg hσ (fun b => (hr.smooth.smooth b).of_le (by exact_mod_cast le_top)) h1 h2
    · have h1 := antR_linGlued hℓ hβ hh (hv l) (ha l) hf hg (y + (σ, 0))
      have e1 : antR β (fun b y => f b (y + (σ, 0))) (glLength (N.a (q l)) - 2 * σ) (glTwist (N.a (q l))) = fun y => antR β f (glLength (N.a (q l))) (glTwist (N.a (q l))) (y + (σ, 0)) := funext fun y => antR_shift y
      have e2 : ∀ j, lamF N β (glLength (N.a (q l)) - 2 * σ) (glTwist (N.a (q l))) (q l) (fun b y => f b (y + (σ, 0))) j = lamR N β (q l) f j := fun j => by
        simp only [lamF, lamR, gluR_shift]
        have e3 : ∀ t : ℝ, (((glLength (N.a (q l)) - 2 * σ) / 2, t) : ℝ × ℝ) + (σ, 0) = (glLength (N.a (q l)) / 2, t) := fun t => Prod.ext (by simp only [Prod.fst_add]; ring) (add_zero t)
        simp only [e3]
      have e4 : y.1 - (glLength (N.a (q l)) - 2 * σ) / 2 = (y + (σ, (0 : ℝ))).1 - glLength (N.a (q l)) / 2 := by simp only [Prod.fst_add]; ring
      have e5 : (y + (σ, (0 : ℝ))).2 = y.2 := add_zero _
      rw [antR_shift, h1, e1, fderiv_comp_add_right, e4, e5]
      simp only [e2]
  zero l x f g hf hg hz b y hy0 hy := neck_zero hℓ δ h0 hmono hβ hh hC (hv l) (ha l) hf hg (s := σ + 2) (by have := hR l; linarith) hz b hy0 (by linarith)

end Reading

end SFT.Filler
