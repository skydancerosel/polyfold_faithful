import SFT.Building.BundleTransitionValue
import SFT.Building.CoreSmoothUnique

/-!
# Smooth representatives of the isomorphisms of a core-smooth family

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6;
blueprint for the stable buildings, 14.5.

* `EndSystem.Necks.exists_midRep`: every point used for the glued surface is identified with a point with `s < R/2 + 1`, smoothly in the point and in the gluing parameters.
* **`ChartData.exists_rep`**: for a core-smooth family `Φ_t : Ψ(p(t)) → Ψ'(p'(t))` there are, near a point `y'` which is not nodal, smooth representatives `y = G(θ(t), a(t), y')` of `Φ_t⁻¹[y']`
  with `s < R/2 + 1`.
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

/-! ## 1. Representatives with `s < R/2 + 1` -/

namespace EndSystem.Necks

variable {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] (N : W.Necks I) {a₀ : I → ℂ} {y₁ : X.S}

lemma norm_gluingConst {a : ℂ} (ha : a ≠ 0) : ‖gluingConst a‖ = Real.exp (-2 * Real.pi * glLength a) := by
  rw [gluingConst_eq ha, General.norm_expPolar']

/-- The points with `s < R/2 + 1` form an open set, also as the gluing parameters vary. -/
theorem eventually_mem_mid (ha : a₀ ∈ polydisc I) (hy : y₁ ∈ N.mid a₀) (hc : ∀ q, y₁ ≠ N.pt q) : ∀ᶠ q : (I → ℂ) × X.S in 𝓝 (a₀, y₁), q.1 ∈ polydisc I → q.2 ∈ N.mid q.1 := by
  have key : ∀ i b, ∀ᶠ q : (I → ℂ) × X.S in 𝓝 (a₀, y₁), q.1 ∈ polydisc I → q.1 i ≠ 0 → q.2 ∉ (N.φ (i, b)).symm '' closedBall 0 (Real.exp (-2 * Real.pi * (glLength (q.1 i) / 2 + 1))) := fun i b => by
    have hd := N.disk (i, b)
    by_cases hy1 : y₁ ∈ N.disc (i, b)
    swap
    · have hcl : IsClosed (N.disc (i, b)) := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn ((N.φ (i, b)).continuousOn_symm.mono hd.target)).isClosed
      filter_upwards [continuousAt_snd.eventually (hcl.isOpen_compl.mem_nhds hy1)] with q hq hqa hqi hq'
      exact hq (image_mono (closedBall_subset_closedBall (exp_le_one (by linarith [EndSystem.ten_lt hqa hqi]))) hq')
    obtain ⟨p, hp, rfl⟩ := N.exists_polar hy1 (hc _)
    have hs := hd.polar_mem hp
    have h1 : N.φ (i, b) (X.polar (N.φ (i, b)) p) = expPolar p := hd.apply_polar hp
    have h2 : ‖gluingConst (a₀ i)‖ < ‖N.φ (i, b) (X.polar (N.φ (i, b)) p)‖ ^ 2 * Real.exp (4 * Real.pi) := by
      rw [h1]
      by_cases h0 : a₀ i = 0
      · rw [h0, gluingConst_zero, norm_zero]
        have := norm_pos_iff.2 (expPolar_ne_zero p)
        positivity
      · rw [norm_gluingConst h0, General.norm_expPolar', ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_exp]
        have := (polar_mem_below h0 b hp (NeckGluing.mid_pos ha)).1 hy
        push_cast
        nlinarith [Real.pi_pos]
    have c1 : ContinuousAt (fun q : (I → ℂ) × X.S => ‖gluingConst (q.1 i)‖) (a₀, X.polar (N.φ (i, b)) p) :=
      (contDiff_gluingConst.continuous.norm.comp ((continuous_apply i).comp continuous_fst)).continuousAt
    have c2 : ContinuousAt (fun q : (I → ℂ) × X.S => ‖N.φ (i, b) q.2‖ ^ 2 * Real.exp (4 * Real.pi)) (a₀, X.polar (N.φ (i, b)) p) :=
      ((ContinuousAt.comp (g := N.φ (i, b)) (f := fun q : (I → ℂ) × X.S => q.2) ((N.φ (i, b)).continuousAt hs) continuousAt_snd).norm.pow 2).mul continuousAt_const
    filter_upwards [c1.eventually_lt c2 h2] with q hq hqa hqi hq'
    obtain ⟨z, hz, e⟩ := hq'
    have hz1 : z ∈ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall (exp_le_one (by linarith [EndSystem.ten_lt hqa hqi])) hz
    rw [← e, (N.φ (i, b)).right_inv (hd.target hz1), norm_gluingConst hqi] at hq
    have h3 := pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz) 2
    rw [← Real.exp_nat_mul] at h3
    have h4 := hq.trans_le (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_lt_exp] at h4
    push_cast at h4
    linarith
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (key i)] with q hq hqa i hi b
  exact hq i b hqa hi

/-- **Every point which is used for the glued surface is identified with a point with `s < R/2 + 1`**, smoothly in the point and in the gluing parameters. -/
theorem exists_midRep (ha : a₀ ∈ polydisc I) (hy : y₁ ∈ N.below a₀ fun i => glLength (a₀ i)) (hc : ∀ q, y₁ ≠ N.pt q) :
    ∃ ρ : (I → ℂ) × X.S → X.S, (∀ᶠ q in 𝓝 (a₀, y₁), ContMDiffAt (𝓘(ℝ, I → ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ ρ q) ∧ ∀ᶠ q in 𝓝 (a₀, y₁), q.1 ∈ polydisc I → ρ q ∈ N.mid q.1 ∧
      (ρ q = q.2 ∨ ∃ i, q.1 i ≠ 0 ∧ ∃ b, ∃ s t : ℝ, 0 < s ∧ s < glLength (q.1 i) ∧ q.2 = X.polar (N.φ (i, b)) (s, t) ∧
        ρ q = X.polar (N.φ (i, !b)) (glLength (q.1 i) - s, glTwist (q.1 i) - t)) := by
  by_cases hm : y₁ ∈ N.mid a₀
  · exact ⟨fun q => q.2, Eventually.of_forall fun _ => contMDiffAt_snd, (N.eventually_mem_mid ha hm hc).mono fun q hq h => ⟨hq h, Or.inl rfl⟩⟩
  obtain ⟨i, hi, b, z, hz, hzy⟩ := of_notMem_below hm
  have hR := EndSystem.ten_lt ha hi
  have hz1 : z ∈ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall (exp_le_one (by linarith)) hz
  obtain ⟨p, hp, rfl⟩ := N.exists_polar (q := (i, b)) ⟨z, hz1, hzy⟩ (hc _)
  have hs : glLength (a₀ i) / 2 + 1 ≤ p.1 := not_lt.1 fun h1 => hm ((polar_mem_below hi b hp (NeckGluing.mid_pos ha)).2 h1)
  have hs' : p.1 < glLength (a₀ i) := (polar_mem_below hi b hp (NeckGluing.len_pos ha)).1 hy
  have hd := N.disk (i, b)
  have hd' := N.disk (i, !b)
  have hsr := hd.polar_mem hp
  have h1 : N.φ (i, b) (X.polar (N.φ (i, b)) p) = expPolar p := hd.apply_polar hp
  set y₁ := X.polar (N.φ (i, b)) p with hy₁
  -- the open conditions
  have cφ : ContinuousAt (fun q : (I → ℂ) × X.S => N.φ (i, b) q.2) (a₀, y₁) := ContinuousAt.comp (g := N.φ (i, b)) (f := fun q : (I → ℂ) × X.S => q.2) ((N.φ (i, b)).continuousAt hsr) continuousAt_snd
  have ca : ContinuousAt (fun q : (I → ℂ) × X.S => q.1 i) (a₀, y₁) := ((continuous_apply i).comp continuous_fst).continuousAt
  have cg : ContinuousAt (fun q : (I → ℂ) × X.S => ‖gluingConst (q.1 i)‖) (a₀, y₁) := contDiff_gluingConst.continuous.norm.continuousAt.comp ca
  have e1 : ∀ᶠ q : (I → ℂ) × X.S in 𝓝 (a₀, y₁), q.1 i ≠ 0 := ca.eventually_ne hi
  have e2 : ∀ᶠ q : (I → ℂ) × X.S in 𝓝 (a₀, y₁), q.2 ∈ (N.φ (i, b)).source := continuousAt_snd.eventually ((N.φ (i, b)).open_source.mem_nhds hsr)
  have e3 : ∀ᶠ q : (I → ℂ) × X.S in 𝓝 (a₀, y₁), ‖gluingConst (q.1 i)‖ < ‖N.φ (i, b) q.2‖ := cg.eventually_lt cφ.norm (by
    rw [h1, norm_gluingConst hi, General.norm_expPolar', Real.exp_lt_exp]; nlinarith [Real.pi_pos])
  have e4 : ∀ᶠ q : (I → ℂ) × X.S in 𝓝 (a₀, y₁), ‖N.φ (i, b) q.2‖ ^ 2 < ‖gluingConst (q.1 i)‖ := (cφ.norm.pow 2).eventually_lt cg (by
    change ‖N.φ (i, b) y₁‖ ^ 2 < ‖gluingConst (a₀ i)‖
    rw [h1, norm_gluingConst hi, General.norm_expPolar', ← Real.exp_nat_mul, Real.exp_lt_exp]; push_cast; nlinarith [Real.pi_pos])
  refine ⟨fun q => (N.φ (i, !b)).symm (gluingConst (q.1 i) / N.φ (i, b) q.2), ?_, ?_⟩
  · filter_upwards [e1, e2, e3] with q q1 q2 q3
    have hne : N.φ (i, b) q.2 ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt q3)
    have hlt : gluingConst (q.1 i) / N.φ (i, b) q.2 ∈ (N.φ (i, !b)).target := hd'.target (by
      rw [mem_closedBall_zero_iff, norm_div]; exact (div_le_one (norm_pos_iff.2 hne)).2 q3.le)
    have s1 : ContMDiffAt (𝓘(ℝ, I → ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : (I → ℂ) × X.S => gluingConst (q.1 i)) q :=
      ((contDiff_gluingConst.comp (contDiff_apply ℝ ℂ i)).contMDiff.comp contMDiff_fst).contMDiffAt
    have s2 : ContMDiffAt (𝓘(ℝ, I → ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : (I → ℂ) × X.S => N.φ (i, b) q.2) q := (hd.hol.smooth _ q2).comp q contMDiffAt_snd
    have s3 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => w.1 / w.2) (gluingConst (q.1 i), N.φ (i, b) q.2) := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_fst.mul (contDiffAt_snd.inv hne)
    exact (hd'.hol.smooth_symm _ hlt).comp q (s3.contMDiffAt.comp q (s1.prodMk_space s2))
  · filter_upwards [e1, e2, e3, e4] with q q1 q2 q3 q4 hq
    have hne : N.φ (i, b) q.2 ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt q3)
    obtain ⟨⟨s, t⟩, e⟩ := General.exists_expPolar hne
    have hR' := EndSystem.ten_lt hq q1
    rw [← e, norm_gluingConst q1, General.norm_expPolar', Real.exp_lt_exp] at q3
    rw [← e, norm_gluingConst q1, General.norm_expPolar', ← Real.exp_nat_mul, Real.exp_lt_exp] at q4
    push_cast at q4
    have k1 : s < glLength (q.1 i) := by nlinarith [Real.pi_pos]
    have k2 : glLength (q.1 i) / 2 < s := by nlinarith [Real.pi_pos]
    have k3 : gluingConst (q.1 i) / N.φ (i, b) q.2 = expPolar (glLength (q.1 i) - s, glTwist (q.1 i) - t) := by
      rw [← e, gluingConst_eq q1]; exact (expPolar_sub (glLength (q.1 i), glTwist (q.1 i)) (s, t)).symm
    have k4 : (N.φ (i, !b)).symm (gluingConst (q.1 i) / N.φ (i, b) q.2) = X.polar (N.φ (i, !b)) (glLength (q.1 i) - s, glTwist (q.1 i) - t) := by rw [k3]; rfl
    refine ⟨?_, Or.inr ⟨i, q1, b, s, t, by linarith, k1, ?_, k4⟩⟩
    · rw [k4]
      exact (polar_mem_below (p := (_, _)) q1 _ (by simp only; linarith) (NeckGluing.mid_pos hq)).2 (by simp only; linarith)
    · change q.2 = (N.φ (i, b)).symm (expPolar (s, t))
      rw [e, (N.φ (i, b)).left_inv q2]

end EndSystem.Necks

/-! ## 2. The representatives of `Φ_t⁻¹[y']` -/

section Pieces

variable {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}

/-- The inclusion of a piece. -/
def inPiece (Y : I → NodalSurface 0) (c : I) (y : (Y c).S) : (NodedSurface.sigma Y).S := ⟨c, y⟩

lemma isOpenEmbedding_inPiece (c : I) : IsOpenEmbedding (inPiece Y c) := IsOpenEmbedding.sigmaMk (σ := fun c => (Y c).S)

lemma contMDiff_inPiece (c : I) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (inPiece Y c) := contMDiff_sigmaMk (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) c

/-- Neighbourhoods of a point of a piece, with a parameter. -/
theorem eventually_piece {T : Type*} [TopologicalSpace T] {t₀ : T} {c : I} {y₀ : (Y c).S} {q : T × (NodedSurface.sigma Y).S → Prop} :
    (∀ᶠ z in 𝓝 (t₀, inPiece Y c y₀), q z) ↔ ∀ᶠ z in 𝓝 (t₀, y₀), q (z.1, inPiece Y c z.2) := by
  have h : IsOpenEmbedding (Prod.map id (inPiece Y c) : T × (Y c).S → T × (NodedSurface.sigma Y).S) := IsOpenEmbedding.id.prodMap (isOpenEmbedding_inPiece c)
  rw [show (t₀, inPiece Y c y₀) = Prod.map id (inPiece Y c) (t₀, y₀) from rfl, ← h.map_nhds_eq, eventually_map]
  rfl

/-- A map given on one piece, followed by a map `ρ` with parameters. -/
theorem exists_pieceComp {P A : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup A] [NormedSpace ℝ A] {c : I} {c' : I'} {F : P × (Y' c').S → (Y c).S}
    {ρ : A × (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S} {w₀ : P} {a₀ : A} {y₀ : (Y' c').S} (hF : ∀ᶠ q in 𝓝 (w₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F q)
    (hρ : ∀ᶠ q in 𝓝 (a₀, inPiece Y c (F (w₀, y₀))), ContMDiffAt (𝓘(ℝ, A).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ ρ q) :
    ∃ G : (P × A) × (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S, (∀ᶠ q in 𝓝 ((w₀, a₀), inPiece Y' c' y₀), ContMDiffAt (𝓘(ℝ, P × A).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G q) ∧
      ∀ w a y, G ((w, a), inPiece Y' c' y) = ρ (a, inPiece Y c (F (w, y))) := by
  classical
  let κ : (NodedSurface.sigma Y').S → (Y' c').S := fun z => if h : z.1 = c' then h ▸ z.2 else y₀
  have hκ : ∀ y, κ (inPiece Y' c' y) = y := fun y => by simp [κ, inPiece]
  have sκ : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ κ (inPiece Y' c' y) := fun y => by
    refine (contMDiffAt_sigma_iff (M := fun c => (Y' c).S) (J₀ := 𝓘(ℝ, E2)) (f := κ) (i := c') (x := y)).2 ?_
    exact (contMDiffAt_id (I := 𝓘(ℝ, E2)) (x := y)).congr_of_eventuallyEq (Eventually.of_forall hκ)
  refine ⟨fun q => ρ (q.1.2, inPiece Y c (F (q.1.1, κ q.2))), eventually_piece.2 ?_, fun w a y => congrArg (fun y => ρ (a, inPiece Y c (F (w, y)))) (hκ y)⟩
  have t1 : Tendsto (fun q : (P × A) × (Y' c').S => (q.1.1, q.2)) (𝓝 ((w₀, a₀), y₀)) (𝓝 (w₀, y₀)) := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto ((w₀, a₀), y₀)
  have t2 : Tendsto (fun q : (P × A) × (Y' c').S => (q.1.2, inPiece Y c (F (q.1.1, q.2)))) (𝓝 ((w₀, a₀), y₀)) (𝓝 (a₀, inPiece Y c (F (w₀, y₀)))) :=
    ((continuous_snd.comp continuous_fst).tendsto ((w₀, a₀), y₀)).prodMk_nhds (((isOpenEmbedding_inPiece c).continuous.tendsto _).comp (hF.self_of_nhds.continuousAt.tendsto.comp t1))
  filter_upwards [t1.eventually hF, t2.eventually hρ] with q q1 q2
  obtain ⟨⟨w, a⟩, y⟩ := q
  have s1 : ContMDiffAt (𝓘(ℝ, P × A).prod 𝓘(ℝ, E2)) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞ (fun q : (P × A) × (NodedSurface.sigma Y').S => (q.1.1, κ q.2)) ((w, a), inPiece Y' c' y) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk (ContMDiffAt.comp (g := κ) ((w, a), inPiece Y' c' y) (sκ y) contMDiffAt_snd)
  have e1 : ((w, κ (inPiece Y' c' y)) : P × (Y' c').S) = (w, y) := Prod.ext rfl (hκ y)
  have s2 := ContMDiffAt.comp (g := F) (f := fun q : (P × A) × (NodedSurface.sigma Y').S => (q.1.1, κ q.2)) ((w, a), inPiece Y' c' y) (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) (by
    change ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F (w, κ (inPiece Y' c' y)); rw [e1]; exact q1) s1
  have s3 := ((contMDiff_inPiece c) _).comp ((w, a), inPiece Y' c' y) s2
  refine ContMDiffAt.comp (g := ρ) (f := fun q : (P × A) × (NodedSurface.sigma Y').S => (q.1.2, inPiece Y c (F (q.1.1, κ q.2)))) ((w, a), inPiece Y' c' y) (I' := 𝓘(ℝ, A).prod 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) ?_
    ((contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk s3)
  change ContMDiffAt (𝓘(ℝ, A).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ ρ (a, inPiece Y c (F (w, κ (inPiece Y' c' y))))
  rw [hκ y]; exact q2

end Pieces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X X' : ChartData δ}

/-- **Identified points of the necks** have the same image in the glued surface. -/
theorem pr_neck (D : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) {i : (NodedSurface.sigma X.Y).nodes} (hi : hatPar p.1 i ≠ 0) (b : Bool) {s t : ℝ} (h0 : 0 < s) (hs : s < glLength (hatPar p.1 i)) :
    pr p ((NodedSurface.sigma X.Y).polar ((X.𝓕.𝔅.necks X.hB).φ (i, b)) (s, t)) =
      pr p ((NodedSurface.sigma X.Y).polar ((X.𝓕.𝔅.necks X.hB).φ (i, !b)) (glLength (hatPar p.1 i) - s, glTwist (hatPar p.1 i) - t)) :=
  (neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) (mem_hatDom hp) (D.good p hp).free (isBuilding hp)).glue i hi b s t h0 hs

theorem mid_subset_dom {p : X.Sp 0} (hp : p ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) := by
  rw [← below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom hp)]; exact Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom hp)) hy

variable {T : Type*} [TopologicalSpace T] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {θ : T → P} {t₀ : T}
  {p : T → X.Sp 0} {p' : T → X'.Sp 0} {hp : ∀ t, p t ∈ X.O} {hp' : ∀ t, p' t ∈ X'.O} {Φ : ∀ t, Building.Iso (glued (p t) (hp t)) (glued (p' t) (hp' t))}

/-- The lifts of the inverse maps, piece by piece. -/
theorem exists_pieceLift (h : SmoothFamilyAt θ p p' (isoRel Φ) t₀) : ∃ e : X.I ≃ X'.I, ∀ c, ∀ y₀ : (X'.Y (e c)).S, inPiece X'.Y (e c) y₀ ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' t₀).1) →
    inPiece X'.Y (e c) y₀ ∉ (NodedSurface.sigma X'.Y).nodalPts → ∃ F : P × (X'.Y (e c)).S → (X.Y c).S, (∀ᶠ q in 𝓝 (θ t₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F q) ∧
      inPiece X.Y c (F (θ t₀, y₀)) ∉ (NodedSurface.sigma X.Y).nodalPts ∧ ∀ᶠ z in 𝓝 (t₀, y₀), inPiece X.Y c (F (θ z.1, z.2)) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p z.1).1) ∧
        isoRel Φ z.1 (inPiece X.Y c (F (θ z.1, z.2))) (inPiece X'.Y (e c) z.2) := by
  have h' := (smoothFamilyAt_iff (hp := hp) (hp' := hp') (Φ := Φ)).1 h
  obtain ⟨e, h1, h2⟩ := h'
  refine ⟨e, fun c y₀ hy hn => ?_⟩
  obtain ⟨F, f1, f2, f3⟩ := (h2 c).lifts' y₀ ((mem_dom_piece (hp' t₀)).1 hy) fun h => hn (mem_nodalPts_sigma.2 h)
  refine ⟨F, f1, fun h => f2 (mem_nodalPts_sigma.1 h), ?_⟩
  have t0 : Tendsto (fun z : T × (X'.Y (e c)).S => z.1) (𝓝 (t₀, y₀)) (𝓝 t₀) := continuousAt_fst
  filter_upwards [f3, t0.eventually h1] with z z1 z4
  exact ⟨(mem_dom_piece (hp z.1)).2 z1.1, apply_eq_of_symm ((MapsPiece.symm z4 c).eq_iff.1 z1.2.symm)⟩

/-- **Smooth representatives of `Φ_t⁻¹[y']`** near a point `y₀'` which is not nodal: `y = G(θ(t), a(t), y')`, `a(t)` the gluing parameters of the first chart, with `s < R/2 + 1`. -/
theorem exists_rep (D : X.FormData) (h : SmoothFamilyAt θ p p' (isoRel Φ) t₀) (hθ : ContinuousAt θ t₀) (ha : ContinuousAt (fun t => hatPar (p t).1) t₀) {y₀ : (NodedSurface.sigma X'.Y).S}
    (hy : y₀ ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' t₀).1)) (hn : y₀ ∉ (NodedSurface.sigma X'.Y).nodalPts) :
    ∃ G : (P × ((NodedSurface.sigma X.Y).nodes → ℂ)) × (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S,
      (∀ᶠ q in 𝓝 ((θ t₀, hatPar (p t₀).1), y₀), ContMDiffAt (𝓘(ℝ, P × ((NodedSurface.sigma X.Y).nodes → ℂ)).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G q) ∧
      ∀ᶠ z in 𝓝 (t₀, y₀), G ((θ z.1, hatPar (p z.1).1), z.2) ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar (p z.1).1) ∧
        isoRel Φ z.1 (G ((θ z.1, hatPar (p z.1).1), z.2)) z.2 := by
  have h' := exists_pieceLift (hp := hp) (hp' := hp') (Φ := Φ) h
  obtain ⟨e, h1⟩ := h'
  obtain ⟨c', y₀⟩ := y₀
  obtain ⟨c, rfl⟩ := e.surjective c'
  obtain ⟨F, f1, f2, f3⟩ := h1 c y₀ hy hn
  have hy₁ : inPiece X.Y c (F (θ t₀, y₀)) ∈ (X.𝓕.𝔅.necks X.hB).below (hatPar (p t₀).1) fun i => glLength (hatPar (p t₀).1 i) := by
    rw [below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom (hp t₀))]; exact f3.self_of_nhds.1
  obtain ⟨ρ, r1, r2⟩ := (X.𝓕.𝔅.necks X.hB).exists_midRep (hatPar_mem (mem_hatDom (hp t₀))) hy₁ fun q hq => f2 (hq ▸ nodePt_nodal X.hB q)
  obtain ⟨G, g1, g2⟩ := exists_pieceComp f1 r1
  refine ⟨G, g1, (eventually_piece (Y := X'.Y)).2 ?_⟩
  have t0 : Tendsto (fun z : T × (X'.Y (e c)).S => z.1) (𝓝 (t₀, y₀)) (𝓝 t₀) := continuousAt_fst
  have t2 : Tendsto (fun z : T × (X'.Y (e c)).S => inPiece X.Y c (F (θ z.1, z.2))) (𝓝 (t₀, y₀)) (𝓝 (inPiece X.Y c (F (θ t₀, y₀)))) :=
    ((isOpenEmbedding_inPiece (Y := X.Y) c).continuous.tendsto _).comp (f1.self_of_nhds.continuousAt.tendsto.comp ((hθ.tendsto.comp t0).prodMk_nhds continuousAt_snd))
  have t1 := (ha.tendsto.comp t0).prodMk_nhds t2
  filter_upwards [f3, t1.eventually r2] with z z1 z2
  obtain ⟨t, y⟩ := z
  obtain ⟨z5, z6⟩ := z2 (hatPar_mem (mem_hatDom (hp t)))
  have e1 := g2 (θ t) (hatPar (p t).1) y
  refine ⟨(congrArg (· ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar (p t).1)) e1).mpr z5, ?_⟩
  refine Eq.trans (congrArg (Φ t).φ.φ ?_) z1.2
  refine (congrArg (pr (p t)) e1).trans ?_
  rcases z6 with h6 | ⟨i, hi, b, s, u, h0, hs, h7, h8⟩
  · exact congrArg _ h6
  · exact (congrArg _ h8).trans ((pr_neck D (hp t) hi b h0 hs).symm.trans (congrArg _ h7.symm))

end ChartData

end SFT
