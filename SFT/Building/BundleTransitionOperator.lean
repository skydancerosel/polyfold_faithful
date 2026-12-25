import SFT.Building.BundleTransitionPunctures

/-!
# The operators which transport the forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, the proof of
Proposition 3.39; blueprint for the stable buildings, 14.5.

* `eventually_notMem_mid`: the points beyond the middle of a neck.
* **`isLocalRule_all`**: a local rule for the transported form near every point of `S'`.
* **`exists_transportOp`**: a family of operators `B(θ, a, a', v, v')`, sc-smooth for both filtrations, such that `B(…) η` has at the points with `s < R'/2 + 1` the values of the transported form, for all
`t` near `t₀`.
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

/-- **A point which is not used for the glued surface** has a neighbourhood without points with `s < R/2 + 1`, also as the gluing parameters vary. -/
theorem EndSystem.Necks.eventually_notMem_mid {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] (N : W.Necks I) {a₀ : I → ℂ} {y₁ : X.S} (ha : a₀ ∈ polydisc I) (hy : y₁ ∉ N.below a₀ fun i => glLength (a₀ i)) :
    ∀ᶠ q : (I → ℂ) × X.S in 𝓝 (a₀, y₁), q.2 ∉ N.mid q.1 := by
  obtain ⟨i, hi, b, z, hz, rfl⟩ := Necks.of_notMem_below hy
  have hR := EndSystem.ten_lt ha hi
  have hd := N.disk (i, b)
  have hz1 : z ∈ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall (Necks.exp_le_one (by linarith)) hz
  have hs := (N.φ (i, b)).map_target (hd.target hz1)
  have ca : ContinuousAt (fun q : (I → ℂ) × X.S => q.1 i) (a₀, (N.φ (i, b)).symm z) := ((continuous_apply i).comp continuous_fst).continuousAt
  have cφ : ContinuousAt (fun q : (I → ℂ) × X.S => N.φ (i, b) q.2) (a₀, (N.φ (i, b)).symm z) :=
    ContinuousAt.comp (g := N.φ (i, b)) (f := fun q : (I → ℂ) × X.S => q.2) ((N.φ (i, b)).continuousAt hs) continuousAt_snd
  have cg : ContinuousAt (fun q : (I → ℂ) × X.S => ‖gluingConst (q.1 i)‖) (a₀, (N.φ (i, b)).symm z) := contDiff_gluingConst.continuous.norm.continuousAt.comp ca
  have e : ∀ᶠ q : (I → ℂ) × X.S in 𝓝 (a₀, (N.φ (i, b)).symm z), ‖N.φ (i, b) q.2‖ ^ 2 * Real.exp (4 * Real.pi) < ‖gluingConst (q.1 i)‖ := ((cφ.norm.pow 2).mul continuousAt_const).eventually_lt cg (by
    change ‖N.φ (i, b) ((N.φ (i, b)).symm z)‖ ^ 2 * Real.exp (4 * Real.pi) < ‖gluingConst (a₀ i)‖
    rw [(N.φ (i, b)).right_inv (hd.target hz1), Necks.norm_gluingConst hi]
    have h3 := pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz) 2
    rw [← Real.exp_nat_mul] at h3
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, Real.exp_lt_exp]; push_cast; nlinarith [Real.pi_pos])
  filter_upwards [e, ca.eventually_ne hi, continuousAt_snd.eventually ((N.φ (i, b)).open_source.mem_nhds hs)] with q q1 q2 q3 hq
  refine hq i q2 b ⟨N.φ (i, b) q.2, ?_, (N.φ (i, b)).left_inv q3⟩
  rw [mem_closedBall_zero_iff]
  refine le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le ?_)
  rw [← mul_lt_mul_iff_left₀ (Real.exp_pos (4 * Real.pi))]
  refine q1.trans_eq ?_
  rw [Necks.norm_gluingConst q2, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X X' : ChartData δ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v)
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {T : Type*} [TopologicalSpace T] {θ : T → P} {p : T → X.Sp 0} {p' : T → X'.Sp 0}
  {t₀ : T} {hp : ∀ t, p t ∈ X.O} {hp' : ∀ t, p' t ∈ X'.O} {Φ : ∀ t, Building.Iso (glued (p t) (hp t)) (glued (p' t) (hp' t))}
  {h0 : 0 ≤ (δ.δ 0).δ none} {hmono : StrictMono fun m => (δ.δ m).δ none}

/-- **A local rule near every point of `S'`.** -/
theorem isLocalRule_all (D : X.FormData) (D' : X'.FormData) (hθ : ContinuousAt (pars θ p p') t₀) (hΦ : SmoothFamilyAt θ p p' (isoRel Φ) t₀) (y₀ : X'.Srf.S) :
    IsLocalRule hJ (fun m => (δ.δ m).δ none) h0 hmono X.Wt X'.Wt (pars θ p p') (midSet p') (fun t => TransRel J₀ (Φ t)) t₀ y₀ := by
  have hpol := hatPar_mem (mem_hatDom (hp' t₀))
  by_cases hd : y₀ ∈ X'.Nk.below (hatPar (p' t₀).1) fun i => glLength (hatPar (p' t₀).1 i)
  swap
  · refine isLocalRule_zero hJ ?_
    have c1 : ContinuousAt (fun t => hatPar (p' t).1) t₀ := (continuous_fst.comp continuous_snd).continuousAt.comp hθ
    have t0 : Tendsto (fun z : T × X'.Srf.S => z.1) (𝓝 (t₀, y₀)) (𝓝 t₀) := continuousAt_fst
    have t1 : Tendsto (fun z : T × X'.Srf.S => (hatPar (p' z.1).1, z.2)) (𝓝 (t₀, y₀)) (𝓝 (hatPar (p' t₀).1, y₀)) := (c1.tendsto.comp t0).prodMk_nhds continuousAt_snd
    exact t1.eventually (X'.Nk.eventually_notMem_mid hpol hd)
  by_cases hn : y₀ ∈ X'.Srf.nodalPts
  · obtain ⟨q', rfl⟩ := exists_neck_eq hn
    refine isLocalRule_neck hJ D D' hθ hΦ q' (by_contra fun h => hd q'.1 h q'.2 ⟨0, ?_, (pt_eq_symm q').symm⟩)
    exact mem_closedBall_self (Real.exp_pos _).le
  by_cases hw : y₀ ∈ X'.Wt.pts
  · exact isLocalRule_puncture hJ D D' hθ hΦ hw hn
  · rw [below_eq_dom X'.𝓕.𝔅 X'.hB (mem_hatDom (hp' t₀))] at hd
    exact isLocalRule_core hJ D D' hθ hΦ hd hn hw

/-- **The operators which transport the forms.** -/
theorem exists_transportOp (D : X.FormData) (D' : X'.FormData) (hθ : ContinuousAt (pars θ p p') t₀) (hΦ : SmoothFamilyAt θ p p' (isoRel Φ) t₀) :
    ∃ (N : Set (Pars P X X')) (B : Pars P X X' → (X.Wt.cform hJ 2 le_rfl) 0 →L[ℝ] (X'.Wt.cform hJ 2 le_rfl) 0), IsOpen N ∧ pars θ p p' t₀ ∈ N ∧
      ScFibMap (E := ScBanach.const (Pars P X X')) (F := X.Wt.cform hJ 2 le_rfl) (F' := X'.Wt.cform hJ 2 le_rfl) N B ∧
      ∀ᶠ t in 𝓝 t₀, ∀ v η', TransRel J₀ (Φ t) (evLin hJ X.Wt 2 le_rfl 0 v) η' → ∀ y ∈ X'.Nk.mid (hatPar (p' t).1), evLin hJ X'.Wt 2 le_rfl 0 (B (pars θ p p' t) v) y = η' y :=
  exists_ruleOp (δ := fun m => (δ.δ m).δ none) (h0 := ((δ.δ 0).pos _).le) (hmono := δ.strictMono none) hJ hθ (isLocalRule_all hJ D D' hθ hΦ)

end ChartData

end SFT
