import SFT.Building.BundleTransitionNecks

/-!
# The local rules for the transported forms near all points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, the proof of
Proposition 3.39; blueprint for the stable buildings, 14.5.

* **`isLocalRule_neck`**: the rule at a nodal point of `S'` with parameter `0`, at the interfaces and inside the floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X X' : ChartData δ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v)
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {T : Type*} [TopologicalSpace T] {θ : T → P} {p : T → X.Sp 0} {p' : T → X'.Sp 0}
  {t₀ : T} {hp : ∀ t, p t ∈ X.O} {hp' : ∀ t, p' t ∈ X'.O} {Φ : ∀ t, Building.Iso (glued (p t) (hp t)) (glued (p' t) (hp' t))}
  {h0 : 0 ≤ (δ.δ 0).δ none} {hmono : StrictMono fun m => (δ.δ m).δ none}

/-- `-log ρ` is large enough for the disc of radius `ρ < 1`. -/
lemma norm_expPolar_lt {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {q : ℝ × ℝ} (hq : -Real.log ρ ≤ q.1) : ‖expPolar q‖ < ρ := by
  rw [GWMemoir.norm_expPolar, ← Real.lt_log_iff_exp_lt h0]
  have := Real.log_neg h0 h1
  nlinarith [Real.pi_gt_three]

/-- The points with `s < R/2 + 1` lie in the range of the normal form. -/
lemma lt_norm_expPolar {ρ : ℝ} (h0 : 0 < ρ) {a : ℂ} (ha : a ≠ 0) (h : ‖gluingConst a‖ * Real.exp (4 * Real.pi) < ρ ^ 2) {q : ℝ × ℝ} (hq : q.1 < glLength a / 2 + 1) : ‖gluingConst a‖ / ρ < ‖expPolar q‖ := by
  rw [norm_gluingConst ha] at h ⊢
  rw [GWMemoir.norm_expPolar, div_lt_iff₀ h0]
  have h1 : Real.exp (-Real.pi * glLength a + 2 * Real.pi) < ρ := by
    refine lt_of_pow_lt_pow_left₀ 2 h0.le (lt_of_eq_of_lt ?_ h)
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h1 (Real.exp_pos _))
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [Real.pi_pos]

/-- The relation `EndRel` at a neck. -/
theorem endRel_neck (D : X.FormData) {x : X.Sp 0} {x' : X'.Sp 0} {hx : x ∈ X.O} {hx' : x' ∈ X'.O} {Ψ : Building.Iso (glued x hx) (glued x' hx')} {q : X.Srf.nodes × Bool} {q' : X'.Srf.nodes × Bool} {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hf : ∀ z : ℂ, ‖z‖ < ρ → (gluingConst (hatPar x'.1 q'.1) ≠ 0 → ‖gluingConst (hatPar x'.1 q'.1)‖ / ρ < ‖z‖) → Ψ.φ.φ (pr x ((X.Nk.φ q).symm (f z))) = pr x' ((X'.Nk.φ q').symm z))
    (hs : ‖gluingConst (hatPar x'.1 q'.1)‖ * Real.exp (4 * Real.pi) < ρ ^ 2) {η : X.Srf.S → E2 →L[ℝ] F} {η' : X'.Srf.S → E2 →L[ℝ] F} (hK : TransRel J₀ Ψ η η') :
    EndRel J₀ (X.Nk.φ q) (X.Nk.φ (q.1, !q.2)) (X'.Nk.φ q') f (hatPar x.1 q.1) (X'.Nk.mid (hatPar x'.1)) (-Real.log ρ) η η' := by
  intro σ r hσ hr hσr hrM hσf
  have hr0 : 0 ≤ r.1 := le_trans (by linarith [Real.log_neg hρ hρ1]) hr
  have h1 : hatPar x'.1 q'.1 ≠ 0 → r.1 < glLength (hatPar x'.1 q'.1) / 2 + 1 := fun h => (Necks.polar_mem_below (N := X'.Nk) h q'.2 hr0 (Necks.NeckGluing.mid_pos (hatPar_mem (mem_hatDom hx')))).1 hrM
  have cn : ContinuousAt (fun r => ‖expPolar r‖) r := continuous_expPolar.norm.continuousAt
  have c1 : ∀ᶠ u in 𝓝 r, ‖expPolar u‖ < ρ := cn.eventually (gt_mem_nhds (norm_expPolar_lt hρ hρ1 hr))
  have c2 : ∀ᶠ u in 𝓝 r, gluingConst (hatPar x'.1 q'.1) ≠ 0 → ‖gluingConst (hatPar x'.1 q'.1)‖ / ρ < ‖expPolar u‖ := by
    by_cases h : gluingConst (hatPar x'.1 q'.1) = 0
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · have h' : hatPar x'.1 q'.1 ≠ 0 := fun e => h (by rw [e, gluingConst_zero])
      exact (cn.eventually (lt_mem_nhds (lt_norm_expPolar hρ h' hs (h1 h')))).mono fun _ hu _ => hu
  have key : ∀ᶠ u in 𝓝 r, Ψ.φ.φ (pr x (X.Srf.polar (X.Nk.φ q) (σ u))) = pr x' (X'.Srf.polar (X'.Nk.φ q') u) := by
    filter_upwards [c1, c2, hσf] with u u1 u2 u3
    have := hf (expPolar u) u1 u2
    rw [← u3] at this
    exact this
  have hz : ∀ u : ℝ × ℝ, 0 ≤ u.1 → ‖expPolar u‖ ≤ 1 := fun u hu => by rw [GWMemoir.norm_expPolar]; exact Necks.exp_le_one hu
  constructor
  · intro h
    exact hK.val_polar (X.Nk.disk q) (X'.Nk.disk q') hσ hr0 (by linarith) (shiftJ_neck hx q (hz _ (by linarith))) (shiftJ_neck hx' q' (hz _ hr0)) (polar_mem_mid hx (by linarith) h) hrM key
  · intro h h2 h3
    set R := glLength (hatPar x.1 q.1)
    set ϑ := glTwist (hatPar x.1 q.1)
    let σ' : ℝ × ℝ → ℝ × ℝ := fun u => (R, ϑ) - σ u
    have cσ : ContinuousAt (fun u => (σ u).1) r := (continuous_fst.comp hσ.continuous).continuousAt
    have key' : ∀ᶠ u in 𝓝 r, Ψ.φ.φ (pr x (X.Srf.polar (X.Nk.φ (q.1, !q.2)) (σ' u))) = pr x' (X'.Srf.polar (X'.Nk.φ q') u) := by
      filter_upwards [key, cσ.eventually (lt_mem_nhds h3 |> fun _ => gt_mem_nhds h3), cσ.eventually (lt_mem_nhds (show (0 : ℝ) < (σ r).1 by linarith))] with u u1 u2 u3
      exact (congrArg Ψ.φ.φ (pr_neck D hx h q.2 u3 u2 (t := (σ u).2)).symm).trans u1
    have hd : fderiv ℝ σ' r = -fderiv ℝ σ r := fderiv_const_sub _
    have h4 := hK.val_polar (σ := σ') (X.Nk.disk (q.1, !q.2)) (X'.Nk.disk q') (contDiff_const.sub hσ) hr0 (show 0 ≤ R - (σ r).1 by linarith) (shiftJ_neck hx (q.1, !q.2) (hz _ (show 0 ≤ R - (σ r).1 by linarith)))
      (shiftJ_neck hx' q' (hz _ hr0)) (polar_mem_mid hx (show 0 ≤ R - (σ r).1 by linarith) fun _ => show R - (σ r).1 < R / 2 + 1 by linarith) hrM key'
    rw [h4, hd]
    simp only [conjMul_apply, _root_.neg_apply, Prod.fst_neg, Prod.snd_neg, neg_smul]
    change _ = -(_ • (η (X.Srf.polar (X.Nk.φ (q.1, !q.2)) (σ' r))) _ - _)
    abel

/-- **The rule at a nodal point of `S'` with parameter `0`.** -/
theorem isLocalRule_neck (D : X.FormData) (D' : X'.FormData) (hθ : ContinuousAt (pars θ p p') t₀) (hΦ : SmoothFamilyAt θ p p' (isoRel Φ) t₀) (q' : X'.Srf.nodes × Bool) (hq : hatPar (p' t₀).1 q'.1 = 0) :
    IsLocalRule hJ (fun m => (δ.δ m).δ none) h0 hmono X.Wt X'.Wt (pars θ p p') (midSet p') (fun t => TransRel J₀ (Φ t)) t₀ (X'.Nk.pt q') := by
  obtain ⟨q, A, Bf, U, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_neckRel hΦ q' hq
  have hl : ∀ {Y : ChartData δ} {y : Y.Sp 0} (hy : y ∈ Y.O), ∀ i, hatPar y.1 i ≠ 0 → 0 ≤ glLength (hatPar y.1 i) := fun hy => Necks.NeckGluing.len_pos (hatPar_mem (mem_hatDom hy))
  have d1 : X.Nk.pt q ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p t₀).1) := by
    rw [← below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom (hp t₀)), pt_eq_symm]; exact mem_below_of_zero h7 (hl (hp t₀)) (by simp)
  have d2 : X'.Nk.pt q' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' t₀).1) := by
    rw [← below_eq_dom X'.𝓕.𝔅 X'.hB (mem_hatDom (hp' t₀)), pt_eq_symm]; exact mem_below_of_zero hq (hl (hp' t₀)) (by simp)
  have hw := fun m => weight_eq D D' (Φ t₀) d1 d2 h8 (X.Nk.mem q) m
  have hw2 : ∀ m, X.Wt.w m (X.Nk.pt (q.1, !q.2)) = X.Wt.w m (X.Nk.pt q) := fun m => by
    obtain ⟨i, b⟩ := q
    cases b
    · exact (X.Nk.weight i m).symm
    · exact X.Nk.weight i m
  have t1 : Tendsto (fun w : Pars P X X' => w.1.1) (𝓝 (pars θ p p' t₀)) (𝓝 (θ t₀)) := (continuous_fst.comp continuous_fst).continuousAt
  have t2 : Tendsto (fun z : Pars P X X' × (ℂ × ℂ) => (z.1.1.1, z.2)) (𝓝 (pars θ p p' t₀, 0)) (𝓝 (θ t₀, 0)) := ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd).tendsto (pars θ p p' t₀, (0 : ℂ × ℂ))
  have t3 : Tendsto (fun t => ‖gluingConst (hatPar (p' t).1 q'.1)‖ * Real.exp (4 * Real.pi)) (𝓝 t₀) (𝓝 0) := by
    have c : ContinuousAt (fun w : Pars P X X' => ‖gluingConst (w.2.1 q'.1)‖ * Real.exp (4 * Real.pi)) (pars θ p p' t₀) :=
      ((contDiff_gluingConst.continuous.comp ((continuous_apply q'.1).comp (continuous_fst.comp continuous_snd))).norm.mul continuous_const).continuousAt
    have := c.tendsto.comp hθ
    have e : ‖gluingConst ((pars θ p p' t₀).2.1 q'.1)‖ * Real.exp (4 * Real.pi) = 0 := by rw [show (pars θ p p' t₀).2.1 q'.1 = 0 from hq, gluingConst_zero, norm_zero, zero_mul]
    rw [e] at this; exact this
  refine isLocalRule_end hJ (β := X.β) X.hβ (φ₁ := X.Nk.φ q) (φ₂ := X.Nk.φ (q.1, !q.2)) (ψ := X'.Nk.φ q') (X.Nk.disk q) (X.Nk.disk _) (X'.Nk.disk q') (X.Nk.mem q) (X.Nk.mem _) (X'.Nk.mem q') (fun m => (hw m).le)
    (fun m => ((hw m).trans (hw2 m).symm).le) hθ (A := fun w => A w.1.1) (Bf := fun w => Bf w.1.1) (a := fun w => w.1.2 q.1) (a' := fun w => w.2.1 q'.1) (U := fun z => U (z.1.1.1, z.2)) ?_ ?_ ?_ (fun w => h6 _)
    ((contDiff_apply ℝ ℂ q.1).comp (contDiff_snd.comp contDiff_fst)) ((contDiff_apply ℝ ℂ q'.1).comp (contDiff_fst.comp contDiff_snd)) h7 hq (h9.mono fun t ht => ht.1) (fun t η η' h => ⟨h.anti', h.zero' _ (X'.Nk.mem q')⟩)
    (Eventually.of_forall fun t h r hr hrM => (Necks.polar_mem_below (N := X'.Nk) h q'.2 hr (Necks.NeckGluing.mid_pos (hatPar_mem (mem_hatDom (hp' t))))).1 hrM) (T₂ := -Real.log ρ) ?_
  · filter_upwards [t1.eventually h3] with w hw using ContDiffAt.comp (g := A) (f := fun w : Pars P X X' => w.1.1) w hw (contDiffAt_fst.comp w contDiffAt_fst)
  · exact ContinuousAt.comp (g := Bf) (f := fun w : Pars P X X' => w.1.1) h4.self_of_nhds.continuousAt t1
  · filter_upwards [t2.eventually h5] with z hz
    exact ContDiffAt.comp (g := U) (f := fun z : Pars P X X' × (ℂ × ℂ) => (z.1.1.1, z.2)) z hz ((contDiffAt_fst.comp z (contDiffAt_fst.comp z contDiffAt_fst)).prodMk contDiffAt_snd)
  · filter_upwards [h9, t3.eventually (gt_mem_nhds (show (0 : ℝ) < ρ ^ 2 by positivity))] with t a1 a2 η η' hK
    exact endRel_neck D h1 h2 a1.2 a2 hK

end ChartData

end SFT
