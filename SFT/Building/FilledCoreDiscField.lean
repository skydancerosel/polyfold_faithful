import SFT.Building.FilledCoreMeanRep

/-!
# The section of the filled section on the discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Near a point `y₀ ≠ x₀` of the closed disc at a point `x₀` of `pts` let `w` be the coordinate of the disc, and `(s, t) = τ(w)` the polar coordinates.

* `tauP`: the polar coordinates near a point; `eventually_disc`: the points near `y₀`.
* `exists_fldRep`: the field `E_{n₀ + n'}` near `y₀` is a smooth function of `(n', w)`.
* `IsMean`: `λ` are the coefficients of the mean values; by `exists_avRep` there are such coefficients which satisfy the contraction estimate with the derivative `0`.
* **`exists_totRep`**: the section after the projection of the necks is `Ψ(b, n', λ, w) + x'` near `y₀`, for a smooth map `Ψ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap Contracts)
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

/-! ## 1. Polar coordinates near a point -/

/-- The polar coordinates near `w₀ = e^{-2π(s₀ + i t₀)}`. -/
def tauP (p₀ : ℝ × ℝ) (w : ℂ) : ℝ × ℝ := p₀ + SFT.cyl (w / expPolar p₀)

lemma expPolar_ne (p : ℝ × ℝ) : expPolar p ≠ 0 := by rw [expPolar]; exact Complex.exp_ne_zero _

lemma expPolar_cyl {u : ℂ} (hu : u ≠ 0) : expPolar (SFT.cyl u) = u := (SFT.expPolar_log _).trans (Complex.exp_log hu)

lemma expPolar_tauP (p₀ : ℝ × ℝ) {w : ℂ} (hw : w ≠ 0) : expPolar (tauP p₀ w) = w := by
  have h1 : ∀ p q : ℝ × ℝ, expPolar (p + q) = expPolar p * expPolar q := fun p q => by
    simp only [expPolar, ← Complex.exp_add, Prod.fst_add, Prod.snd_add]; congr 1; push_cast; ring
  rw [tauP, h1, expPolar_cyl (div_ne_zero hw (expPolar_ne _)), mul_div_cancel₀ _ (expPolar_ne _)]

lemma tauP_self (p₀ : ℝ × ℝ) : tauP p₀ (expPolar p₀) = p₀ := by
  rw [tauP, div_self (expPolar_ne _), SFT.cyl, Complex.log_one]; simp

lemma contDiffAt_tauP (p₀ : ℝ × ℝ) : ∀ᶠ w in 𝓝 (expPolar p₀), ContDiffAt ℝ ∞ (tauP p₀) w := by
  have h0 : ∀ᶠ w in 𝓝 (expPolar p₀), w / expPolar p₀ ∈ Complex.slitPlane :=
    (continuous_id.div_const (expPolar p₀)).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (show expPolar p₀ / expPolar p₀ ∈ Complex.slitPlane by rw [div_self (expPolar_ne _)]; exact Complex.one_mem_slitPlane))
  filter_upwards [h0] with w hw
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (w / expPolar p₀)) w := by
    have h2 : ContDiffAt ℂ ∞ (fun w : ℂ => Complex.log (w / expPolar p₀)) w :=
      ContDiffAt.comp (g := Complex.log) (f := fun w : ℂ => w / expPolar p₀) _ (Complex.contDiffAt_log hw) (contDiffAt_id.div_const _)
    exact h2.restrict_scalars ℝ
  refine contDiffAt_const.add (ContDiffAt.prodMk ?_ ?_)
  · exact ((Complex.reCLM.contDiff.contDiffAt.comp _ h1).neg).div_const _
  · exact ((Complex.imCLM.contDiff.contDiffAt.comp _ h1).neg).div_const _

lemma norm_expPolar' (p : ℝ × ℝ) : ‖expPolar p‖ = Real.exp (-2 * Real.pi * p.1) := by rw [expPolar, Complex.norm_exp]; simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

variable (X) in
/-- The closed disc at `x`. -/
abbrev cDisc (x : X.Srf.S) : Set X.Srf.S := (X.𝓕.𝔅.chart x).symm '' closedBall 0 1

/-- The coordinate of a point of the disc at `x₀`, and the points near it: the point is `σ(s, t)`, `(s, t) = τ(w)`, it is not in the other discs, and for `s < 0` it is in no disc. -/
theorem eventually_disc {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) {p₀ : ℝ × ℝ} (hp : 0 ≤ p₀.1) :
    (X.𝓕.𝔅.chart x₀) (X.Srf.polar (X.𝓕.𝔅.chart x₀) p₀) = expPolar p₀ ∧ X.Srf.polar (X.𝓕.𝔅.chart x₀) p₀ ∈ (X.𝓕.𝔅.chart x₀).source ∧
    ∀ᶠ y in 𝓝 (X.Srf.polar (X.𝓕.𝔅.chart x₀) p₀), y ∈ (X.𝓕.𝔅.chart x₀).source ∧ y ∉ (endSystem δ X.hB).pts ∧ y = X.Srf.polar (X.𝓕.𝔅.chart x₀) (tauP p₀ (X.𝓕.𝔅.chart x₀ y)) ∧ (tauP p₀ (X.𝓕.𝔅.chart x₀ y)).1 < p₀.1 + 1 ∧
      (∀ x ∈ (endSystem δ X.hB).pts, x ≠ x₀ → y ∉ cDisc X x) ∧ ((tauP p₀ (X.𝓕.𝔅.chart x₀ y)).1 < 0 → y ∉ cDisc X x₀) := by
  set φ := X.𝓕.𝔅.chart x₀ with hφ
  obtain ⟨hh, hball⟩ := X.𝓕.𝔅.isHolChart ((mem_pts_iff X.hB).1 hx)
  have ht : expPolar p₀ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have ht' : expPolar p₀ ∈ φ.target := hball ht
  have e1 : φ (X.Srf.polar φ p₀) = expPolar p₀ := φ.right_inv ht'
  have hs : X.Srf.polar φ p₀ ∈ φ.source := φ.map_target ht'
  have hc : ContinuousAt φ (X.Srf.polar φ p₀) := φ.continuousAt hs
  have hn : X.Srf.polar φ p₀ ∉ (endSystem δ X.hB).pts := (X.𝓕.𝔅.isDisk X.hB hx).polar_notMem hp
  have hd : ∀ᶠ y in 𝓝 (X.Srf.polar φ p₀), ∀ x ∈ (endSystem δ X.hB).pts, x ≠ x₀ → y ∉ cDisc X x := by
    refine ((endSystem δ X.hB).finite_pts.eventually_all).2 fun x hx' => ?_
    by_cases hne : x = x₀
    · exact Eventually.of_forall fun _ h => (h hne).elim
    · have h1 : X.Srf.polar φ p₀ ∉ cDisc X x := fun h1 => Set.disjoint_left.1 (X.𝓕.𝔅.disjoint_disc ((mem_pts_iff X.hB).1 hx') ((mem_pts_iff X.hB).1 hx) hne) h1 ⟨_, ht, rfl⟩
      exact Filter.mem_of_superset ((isClosed_disc (X.𝓕.𝔅.isHolChart ((mem_pts_iff X.hB).1 hx')).2).isOpen_compl.mem_nhds h1) fun y hy _ => hy
  have hτ : ContinuousAt (fun y => (tauP p₀ (φ y)).1) (X.Srf.polar φ p₀) := by
    refine continuousAt_fst.comp (ContinuousAt.comp (g := tauP p₀) (f := φ) ?_ hc)
    rw [e1]; exact (contDiffAt_tauP p₀).self_of_nhds.continuousAt
  refine ⟨e1, hs, ?_⟩
  filter_upwards [φ.open_source.mem_nhds hs, (endSystem δ X.hB).finite_pts.isClosed.isOpen_compl.mem_nhds hn, hd,
    hτ.eventually (gt_mem_nhds (show (tauP p₀ (φ (X.Srf.polar φ p₀))).1 < p₀.1 + 1 by rw [e1, tauP_self]; linarith))] with y h1 h2 h3 h4
  have h0 : φ y ≠ 0 := fun h0 => h2 (by
    have h5 := φ.injOn h1 hh.1 (h0.trans hh.2.1.symm)
    exact h5 ▸ hx)
  have h5 : y = X.Srf.polar φ (tauP p₀ (φ y)) := by rw [NodedSurface.polar, expPolar_tauP _ h0, φ.left_inv h1]
  refine ⟨h1, h2, h5, h4, h3, fun h6 h7 => ?_⟩
  obtain ⟨w, hw, h8⟩ := h7
  have h9 : φ y = w := by rw [← h8]; exact φ.right_inv (hball hw)
  have h10 := expPolar_tauP p₀ h0
  rw [mem_closedBall_zero_iff, ← h9, ← h10, norm_expPolar', Real.exp_le_one_iff] at hw
  nlinarith [Real.pi_pos]

/-! ## 2. The field and the mean values in the coordinate -/

/-- Functions of the point in the coordinate `w`. -/
lemma contDiffAt_read {φ : OpenPartialHomeomorph X.Srf.S ℂ} {c : X.Srf.S} (hφ : X.Srf.IsHolChart φ c) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {x : W × ℂ} (hx : x.2 ∈ φ.target)
    {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : X.Srf.S → V'} (hg : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V') ∞ g (φ.symm x.2)) : ContDiffAt ℝ ∞ (fun x : W × ℂ => g (φ.symm x.2)) x :=
  ContDiffAt.comp (g := fun z : ℂ => g (φ.symm z)) (f := fun x : W × ℂ => x.2) x (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := g) x.2 hg (hφ.smooth_symm _ hx))) contDiffAt_snd

/-- The points `w` near `w₀`: the polar coordinates are smooth, and the point is not in `pts`. -/
theorem eventually_good {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) {p₀ : ℝ × ℝ} (hp : 0 ≤ p₀.1) :
    ∀ᶠ w in 𝓝 (expPolar p₀), ContDiffAt ℝ ∞ (tauP p₀) w ∧ w ∈ (X.𝓕.𝔅.chart x₀).target ∧ (X.𝓕.𝔅.chart x₀).symm w ∉ (endSystem δ X.hB).pts := by
  obtain ⟨e1, hs, hev⟩ := eventually_disc hx hp
  have ht : expPolar p₀ ∈ (X.𝓕.𝔅.chart x₀).target := by rw [← e1]; exact (X.𝓕.𝔅.chart x₀).map_source hs
  filter_upwards [contDiffAt_tauP p₀, (X.𝓕.𝔅.chart x₀).open_target.mem_nhds ht, ((X.𝓕.𝔅.chart x₀).continuousAt_symm ht).eventually hev] with w h1 h2 h3 using ⟨h1, h2, h3.2.1⟩

/-- **The field `E_{n₀ + n'}`** near a point of a disc. -/
theorem exists_fldRep {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) {p₀ : ℝ × ℝ} (hp : 0 ≤ p₀.1) :
    ∃ Fd : NPar X.B × ℂ → ℝ × (Fin X.N → ℝ), (∀ᶠ w in 𝓝 (expPolar p₀), ∀ n', ContDiffAt ℝ ∞ Fd (n', w)) ∧
      ∀ᶠ y in 𝓝 (X.Srf.polar (X.𝓕.𝔅.chart x₀) p₀), ∀ n', C.D.fld 𝒜 (ZSp.par X.v₀ + n') y = Fd (n', X.𝓕.𝔅.chart x₀ y) := by
  classical
  obtain ⟨e1, hs, hev⟩ := eventually_disc hx hp
  by_cases hpu : ∃ e : PEnd X.B, e.pt = x₀
  · obtain ⟨e, rfl⟩ := hpu
    set φ := X.𝓕.𝔅.chart e.pt with hφ
    have hh := (X.𝓕.𝔅.isHolChart ((mem_pts_iff X.hB).1 hx)).1
    refine ⟨fun q => Real.smoothTransition (tauP p₀ q.2).1 • (e.cst (ZSp.par X.v₀ + q.1) - e.cst (ZSp.par X.v₀),
      C.D.lam 𝒜 (emC X.L (X.B.u (φ.symm q.2))) (Pi.single e (loopDiff X.L C.κ (ZSp.par X.v₀) e (ZSp.par X.v₀ + q.1, (tauP p₀ q.2).2)))), ?_, ?_⟩
    · filter_upwards [eventually_good hx hp] with w hw n'
      obtain ⟨w1, w2, hn⟩ := hw
      have hτ : ContDiffAt ℝ ∞ (fun q : NPar X.B × ℂ => tauP p₀ q.2) (n', w) := ContDiffAt.comp (g := tauP p₀) (f := fun q : NPar X.B × ℂ => q.2) (n', w) w1 contDiffAt_snd
      have hu := contDiffAt_read (W := NPar X.B) (x := (n', w)) hh w2 ((h.coeff 𝒜 (contDiff_id (E := Fin X.N → ℝ))).smooth _ hn)
      have hl : ContDiffAt ℝ ∞ (fun q : NPar X.B × ℂ => loopDiff X.L C.κ (ZSp.par X.v₀) e (ZSp.par X.v₀ + q.1, (tauP p₀ q.2).2)) (n', w) :=
        (C.D.contDiff_loopDiff e).contDiffAt.comp (n', w) ((contDiffAt_const.add contDiffAt_fst).prodMk hτ.snd)
      refine (Real.smoothTransition.contDiff.contDiffAt.comp _ hτ.fst).smul (((e.contDiff_cst.contDiffAt.comp _ (contDiffAt_const.add contDiffAt_fst)).sub contDiffAt_const).prodMk ?_)
      refine (C.D.contDiff_lam 𝒜).contDiffAt.comp (n', w) (hu.prodMk ?_)
      refine contDiffAt_pi.2 fun e' => ?_
      by_cases h' : e' = e
      · subst h'; exact hl.congr_of_eventuallyEq (Eventually.of_forall fun q => Pi.single_eq_same _ _)
      · exact (contDiffAt_const (c := (0 : Fin (finrank ℝ E) → ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun q => Pi.single_eq_of_ne h' _)
    · filter_upwards [hev] with y hy n'
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
      rcases le_or_gt 0 (tauP p₀ (φ y)).1 with h7 | h7
      · have h8 := C.D.fld_polar 𝒜 (ZSp.par X.v₀ + n') e h7
        have h9 : φ.symm (φ y) = y := φ.left_inv h1
        rw [h9]
        exact (congrArg (C.D.fld 𝒜 (ZSp.par X.v₀ + n')) h3).trans (h8.trans (by rw [← hφ, ← h3]))
      · rw [Real.smoothTransition.zero_of_nonpos h7.le, zero_smul]
        refine C.D.fld_off 𝒜 _ fun e' h8 => ?_
        by_cases h' : e'.pt = e.pt
        · rw [h'] at h8; exact h6 h7 h8
        · exact h5 _ ((mem_pts_iff X.hB).2 (Or.inl e'.pt_mem)) h' h8
  · refine ⟨fun _ => 0, Eventually.of_forall fun _ _ => contDiffAt_const, ?_⟩
    filter_upwards [hev] with y hy n'
    exact C.D.fld_off 𝒜 _ fun e' h8 => hy.2.2.2.2.1 _ ((mem_pts_iff X.hB).2 (Or.inl e'.pt_mem)) (fun h' => hpu ⟨e', h'⟩) h8

/-- For the parameter `0` there are no mean values. -/
lemma avE_zero {ρ : Fin X.B.top → ℝ} {α : FloorNode X.B → ℂ} {j : Pr X.B} {x : El C.Λ (toRN (finrank ℝ E)) j} (h0 : glE C.Λ (toRN (finrank ℝ E)) ρ α j x = 0) (b : Bool) (t : ℝ) : avE C ρ α j b x t = 0 := by
  have key : ∀ v : Option (Fin (finrank ℝ E)) → ℝ, (∀ i, v i = 0) → ofCrd v = 0 := fun v hv => tgt_ext fun i => by
    rw [crd_ofCrd, hv]; exact (congrFun (map_zero (crdE (finrank ℝ E))) i).symm
  rcases j with z | e
  · let N := shiftNeck (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) (kOrb C.Λ (toRN (finrank ℝ E)) z).T (kk_ne C.Λ (toRN (finrank ℝ E)) z)
    have e0 : avE C ρ α (.inl z) b x t = ofCrd fun i => ∑ k, N.lam (ℓ := 3) (by norm_num) _ (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_pos.le (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_mono ((ρ (ifaceIdx X.hB z), x.1), 0) 0 (unswapSc _ _ _ _ 0 x.2) k *
        cond b (N.Xy.B i k (((ρ (ifaceIdx X.hB z), x.1), 0), -t)) (N.Xx.B i k (((ρ (ifaceIdx X.hB z), x.1), 0), t)) := rfl
    rw [e0]
    refine key _ fun i => Finset.sum_eq_zero fun k _ => ?_
    have h1 := (shiftNeck (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) (kOrb C.Λ (toRN (finrank ℝ E)) z).T (kk_ne C.Λ (toRN (finrank ℝ E)) z)).lam_zero (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_pos
      (hmono := (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_mono) (p := ((ρ (ifaceIdx X.hB z), x.1), 0)) h0 (unswapSc _ _ _ _ 0 x.2) k
    rw [h1, zero_mul]
  · exact key _ fun i => (ndNeck (finrank ℝ E)).lam_zero (wtP_pos X (.inr e)) (hmono := wtP_mono X (.inr e)) (p := α e) h0 (unswapSc _ _ _ _ 0 x.2) i

/-! ## 3. The section after the projection of the necks -/

/-- The gluing parameter at the pair `j` is one of the `a_i`. -/
lemma exists_hatPar (x : (GSp δ X.hB X.N) 0) (j : Pr X.B) : ∃ i, hatPar x i = pairGl x j := by
  rcases j with z | e
  · exact ⟨⟨s(z.1.1, z.1.2), z.2.1⟩, (pairGl_eq x (.inl z)).symm⟩
  · exact ⟨⟨e.1, e.2.1⟩, hatPar_node x e⟩

/-- **The conditions which hold near the centre.** -/
theorem eventually_dom (M : ℝ) : ∀ᶠ p in 𝓝[kquad X 𝒜 h] (kcen X 𝒜 h), (∀ m, 0 ≤ p.1.1 m) ∧
    (∀ j, C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2) ∈ dmE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j) ∧
    (∀ j, glE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2)) ≠ 0 → M ≤ glLength (glE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2)))) ∧
    ∀ i, hatPar (C.fwd (inclK p)).1 i ≠ 0 → M ≤ glLength (hatPar (C.fwd (inclK p)).1 i) := by
  have ht : Tendsto (fun p : (KSrc X 𝒜 h) 0 => (inclK p).1) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝[srcQ 𝒜 h] (srcCen X.v₀ 𝒜 h)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with p hp; exact hp⟩
    have h1 := (continuous_fst.comp continuous_inclK).tendsto (kcen X 𝒜 h)
    have h2 : (Prod.fst ∘ inclK) (kcen X 𝒜 h) = srcCen X.v₀ 𝒜 h := congrArg Prod.fst (inclK_kcen C)
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually (C.T.eventually_mem_domF X.hβ C.M X.h₀), (tendsto_fwd C).eventually (eventually_neckLength X M)] with p h1 h2 h3
  refine ⟨h1, h2.1.1.1.2, fun j hj => ?_, h3⟩
  obtain ⟨i, hi⟩ := exists_hatPar (C.fwd (inclK p)).1 j
  have h4 : hatPar (C.fwd (inclK p)).1 i = glE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2)) := hi.trans (C.T.pairGl_toG X.hβ C.M (inclK p).1 j)
  rw [← h4]
  exact h3 i (by rw [h4]; exact hj)

/-- `s < s₀ + 1` implies `IsLow` if the necks are long. -/
theorem isLow_disc {x₀ : X.Srf.S} {p₀ : ℝ × ℝ} (hp : 0 ≤ p₀.1) {y : X.Srf.S} {z : ℝ × ℝ} (hh : closedBall (0 : ℂ) 1 ⊆ (X.𝓕.𝔅.chart x₀).target) (h1 : (X.𝓕.𝔅.chart x₀) y = expPolar z) (h4 : z.1 < p₀.1 + 1) (h5 : ∀ x ∈ (endSystem δ X.hB).pts, x ≠ x₀ → y ∉ cDisc X x)
    {p : X.Sp 0} (hR : ∀ i, hatPar p.1 i ≠ 0 → 2 * p₀.1 + 4 ≤ glLength (hatPar p.1 i)) : IsLow X p y := fun i b z' e ha => by
  by_contra h
  have h6 := hR i ha
  have h7 : 0 ≤ z'.1 := by linarith
  rw [neckPt, necks_φ] at e
  by_cases hx : (X.𝓕.𝔅.necks X.hB).pt (i, b) = x₀
  · rw [hx] at e
    have h8 : (X.𝓕.𝔅.chart x₀) y = expPolar z' := by
      rw [e]; exact (X.𝓕.𝔅.chart x₀).right_inv (hh (by rw [mem_closedBall_zero_iff, norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos]))
    have h9 := congrArg norm (h1.symm.trans h8)
    rw [norm_expPolar', norm_expPolar', Real.exp_eq_exp] at h9
    have h10 : z.1 = z'.1 := by nlinarith [Real.pi_pos]
    linarith
  · exact h5 _ ((X.𝓕.𝔅.necks X.hB).mem (i, b)) hx (e ▸ polar_mem_image h7)

/-- `Dκ_j⁻¹` in the coordinate `w`. -/
lemma contDiffAt_kL {φ : OpenPartialHomeomorph X.Srf.S ℂ} {c : X.Srf.S} (hφ : X.Srf.IsHolChart φ c) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {x : W × ℂ} (hx : x.2 ∈ φ.target) (hn : φ.symm x.2 ∉ (endSystem δ X.hB).pts) (j : Pr X.B)
    {v : W × ℂ → Tgt (finrank ℝ E)} (hv : ContDiffAt ℝ ∞ v x) : ContDiffAt ℝ ∞ (fun x : W × ℂ => kL C.Λ (toRN (finrank ℝ E)) 𝒜 j (φ.symm x.2) (v x)) x := by
  have hu := contDiffAt_read (W := W) (x := x) hφ hx ((h.coeff 𝒜 (contDiff_id (E := Fin X.N → ℝ))).smooth _ hn)
  exact hv.fst.prodMk ((𝒜.smooth_pr.contDiffAt.comp x hu).clm_apply (((C.Λ.smooth_Θ' j).contDiffAt.comp x hu).clm_apply ((toRN (finrank ℝ E)).symm.contDiff.contDiffAt.comp x hv.snd)))

variable {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

/-- **`λ` are the coefficients of the mean values** at the pair with the point `x₀`, for the loops `B`; there is no condition if `x₀` is a free puncture. -/
def IsMean (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (m : ℕ) (x₀ : X.Srf.S) {κ : Type} [Fintype κ] (B : κ → (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × ℝ → Tgt (finrank ℝ E)) (b : KPar X) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) (l : κ → ℝ) : Prop :=
  ∀ j c, pairPt (j, c) = x₀ → ∀ t, avE C b.1.1 b.1.2 j c (C.T.rd j (secX 𝒜 h Φ m x)) t = ∑ k, l k • B k ((b.1, (kMap 𝒜 h Φ m (x.1.1, x.2)).1), t)

/-- **The section after the projection of the necks**, near a point of a disc: it is `Ψ(b, n', λ, w) + x'` with a smooth map `Ψ`, and the coefficients `λ` of the mean values as separate variables. -/
theorem exists_totRep (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) {p₀ : ℝ × ℝ} (hp : 0 ≤ p₀.1)
    {κ : Type} [Fintype κ] {B : κ → (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × ℝ → Tgt (finrank ℝ E)} (hB : ∀ k, ContDiff ℝ ∞ (B k)) :
    ∃ Ψ : ((((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × (κ → ℝ)) × ℂ → ℝ × (Fin X.N → ℝ),
      (∀ᶠ w in 𝓝 (expPolar p₀), ∀ π, ContDiffAt ℝ ∞ Ψ (π, w)) ∧
      ∀ᶠ y in 𝓝 (X.Srf.polar (X.𝓕.𝔅.chart x₀) p₀), ∀ (q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m)) (l : κ → ℝ),
        (∀ j, C.T.rd j (kerIncl X 𝒜 h 0 (srcB 𝒜 h Φ m q.1 q.2).1.2.2) ∈ dmE C.Λ (toRN (finrank ℝ E)) q.1.1.1 q.1.1.2 j) →
        (∀ j, glE C.Λ (toRN (finrank ℝ E)) q.1.1.1 q.1.1.2 j (C.T.rd j (kerIncl X 𝒜 h 0 (srcB 𝒜 h Φ m q.1 q.2).1.2.2)) ≠ 0 → 2 * p₀.1 + 4 ≤ glLength (glE C.Λ (toRN (finrank ℝ E)) q.1.1.1 q.1.1.2 j (C.T.rd j (kerIncl X 𝒜 h 0 (srcB 𝒜 h Φ m q.1 q.2).1.2.2)))) →
        IsMean C Φ m x₀ B q.1 q.2 l →
        SecSp.tot C.D (kerIncl X 𝒜 h 0 (kfix C (srcB 𝒜 h Φ m q.1 q.2)).1.2.2) y =
          Ψ (((q.1.1, (kMap 𝒜 h Φ m (q.2.1.1, q.2.2)).1), l), X.𝓕.𝔅.chart x₀ y) + EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m y (kMap 𝒜 h Φ m (q.2.1.1, q.2.2)).2 := by
  obtain ⟨e1, hs, hev⟩ := eventually_disc hx hp
  obtain ⟨Fd, hF, hF'⟩ := exists_fldRep C hx hp
  have hh := (X.𝓕.𝔅.isHolChart ((mem_pts_iff X.hB).1 hx)).1
  have hbase : ∀ y, (∀ n', C.D.fld 𝒜 (ZSp.par X.v₀ + n') y = Fd (n', X.𝓕.𝔅.chart x₀ y)) → ∀ q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m), SecSp.tot C.D (kerIncl X 𝒜 h 0 (srcB 𝒜 h Φ m q.1 q.2).1.2.2) y =
      Fd ((kMap 𝒜 h Φ m (q.2.1.1, q.2.2)).1, X.𝓕.𝔅.chart x₀ y) + EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m y (kMap 𝒜 h Φ m (q.2.1.1, q.2.2)).2 := fun y hy q => by
    rw [SecSp.tot, val_srcB C hΦ, par_srcB C hΦ, hy]
  by_cases hpr : ∃ q : Pr X.B × Bool, pairPt q = x₀
  · obtain ⟨⟨j, b⟩, rfl⟩ := hpr
    set φ := X.𝓕.𝔅.chart (pairPt (j, b)) with hφ
    refine ⟨fun q => Fd (q.1.1.2, q.2) - Real.smoothTransition (tauP p₀ q.2).1 • kL C.Λ (toRN (finrank ℝ E)) 𝒜 j (φ.symm q.2) (∑ k, q.1.2 k • B k (q.1.1, (tauP p₀ q.2).2)), ?_, ?_⟩
    · filter_upwards [eventually_good hx hp, hF] with w hw hF π
      obtain ⟨w1, ht, hn⟩ := hw
      have hτ := ContDiffAt.comp (g := tauP p₀) (f := fun q : ((((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × (κ → ℝ)) × ℂ => q.2) (π, w) w1 contDiffAt_snd
      refine (ContDiffAt.comp (g := Fd) (f := fun q : ((((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × (κ → ℝ)) × ℂ => (q.1.1.2, q.2)) (π, w) (hF _) (contDiffAt_fst.fst.snd.prodMk contDiffAt_snd)).sub
        ((Real.smoothTransition.contDiff.contDiffAt.comp _ hτ.fst).smul (contDiffAt_kL C (x := (π, w)) hh ht hn j (ContDiffAt.sum fun k _ => ContDiffAt.smul (f := fun q : ((((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × (κ → ℝ)) × ℂ => q.1.2 k) (g := fun q : ((((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × (κ → ℝ)) × ℂ => B k (q.1.1, (tauP p₀ q.2).2)) ?_ ?_)))
      · exact (contDiff_apply ℝ ℝ k).contDiffAt.comp _ contDiffAt_fst.snd
      · exact (hB k).contDiffAt.comp _ (contDiffAt_fst.fst.prodMk hτ.snd)
    · filter_upwards [hev, hF'] with y hy hy' q l hd hR hl
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
      have h2' : y ∉ X.B.punct := fun h => h2 ((mem_pts_iff X.hB).2 (Or.inl h))
      have h9 : φ.symm (φ y) = y := φ.left_inv h1
      have hsec : kerIncl X 𝒜 h 0 (srcB 𝒜 h Φ m q.1 q.2).1.2.2 = secX 𝒜 h Φ m q.2 := kerIncl_srcB C hΦ m q.1 q.2
      have hA := hl j b rfl (tauP p₀ (φ y)).2
      beta_reduce
      rw [h9, ← hA, sub_add_eq_add_sub, ← hbase y hy' q]
      rcases lt_or_ge (tauP p₀ (φ y)).1 0 with h7 | h7
      · rw [Real.smoothTransition.zero_of_nonpos h7.le, zero_smul, sub_zero]
        refine tot_kfix_off _ h2' fun q' h8 => ?_
        by_cases h' : pairPt q' = pairPt (j, b)
        · rw [h'] at h8; exact h6 h7 h8
        · exact h5 _ (pairPt_mem_pts X q') h' h8
      by_cases hz : glE C.Λ (toRN (finrank ℝ E)) q.1.1.1 q.1.1.2 j (C.T.rd j (kerIncl X 𝒜 h 0 (srcB 𝒜 h Φ m q.1 q.2).1.2.2)) = 0
      · rw [← hsec, avE_zero C hz, show kL C.Λ (toRN (finrank ℝ E)) 𝒜 j y 0 = 0 by simpa using kL_smul (Λ := C.Λ) (c := toRN (finrank ℝ E)) (𝒜 := 𝒜) j y 0 0, smul_zero, sub_zero]
        exact tot_kfix_zero _ q.1.2 j b (by rw [h3]; exact polar_mem_image h7) h2' (hd j) hz
      · have h8 := tot_kfix (C := C) (srcB 𝒜 h Φ m q.1 q.2) j b h7 (by rw [← hφ, ← h3]; exact h2') (hd j) hz (by have := hR j hz; change _ ≤ glLength (glE C.Λ (toRN (finrank ℝ E)) q.1.1.1 q.1.1.2 j _) / 2 - 1; linarith)
        rw [← hφ, ← h3] at h8
        rw [h8, hsec]; rfl
  · refine ⟨fun q => Fd (q.1.1.2, q.2), ?_, ?_⟩
    · filter_upwards [hF] with w hF π
      exact ContDiffAt.comp (g := Fd) (f := fun q : ((((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × (κ → ℝ)) × ℂ => (q.1.1.2, q.2)) (π, w) (hF _) (contDiffAt_fst.fst.snd.prodMk contDiffAt_snd)
    · filter_upwards [hev, hF'] with y hy hy' q l _ _ _
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
      rw [← hbase y hy' q]
      exact tot_kfix_off _ (fun h => h2 ((mem_pts_iff X.hB).2 (Or.inl h))) fun q' h8 => h5 _ (pairPt_mem_pts X q') (fun h' => hpr ⟨q', h'⟩) h8

end SFT.Filler
