import SFT.Building.CRCoreForms

/-!
# Nonlinear operators of first order on the core, with values in the forms of a bundle

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 11.1 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

Off the points with weights the Cauchy–Riemann section in coordinates is of the form `u ↦ g(p, y, u(y), D u(y))`, with a form `g(p, y, f, D)` of type `(0,1)` which is smooth in all variables. The parameters `p` are in a space of finite dimension: structures of the domain,
asymptotic constants, gluing parameters.

* `IsSmoothCoef W O R g`: `g` is smooth for `p ∈ O`, `f ∈ R`, in the charts of the covering.
* **`exists_coreSmooth`**: for a function `b` with support off the points of `W`, the map `(p, u) ↦ b · g(p, y, u, Du)` from the maps of class `H^{ℓ+1+m}` to the forms of class `H^{ℓ+m}` is `C^∞` on every level.
* **`exists_coreSmooth_local`**: the same if `g` is smooth for `|f| < r` only; the values are those of `g` at the points with `|u(y)| ≤ r/2`.
* `isSmoothCoef_crForm`: the linear expression of `exists_coreForm` is an example.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Smooth coefficients**: the value of the form `g(p, y, f, D)` on `∂_s` in the charts of the covering is smooth in `(p, z, f, D ∘ Tφ⁻¹)`, for `p ∈ O` and `f ∈ R`. -/
def IsSmoothCoef (W : EndSystem X) (O : Set P) (R : Set F) (g : P → X.S → F → (E2 →L[ℝ] F) → E2 →L[ℝ] G) : Prop :=
  ∀ a : W.cov.Idx, ContDiffOn ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => g q.1 ((W.cov.ch a).symm q.2.1) q.2.2.1 (q.2.2.2 ∘L (X.dφ (W.cov.ch a) ((W.cov.ch a).symm q.2.1) : E2 →L[ℝ] ℂ)) (X.ds (W.cov.ch a) ((W.cov.ch a).symm q.2.1)))
    (O ×ˢ (W.cov.ch a).target ×ˢ R ×ˢ univ)

/-- **Operators of first order with smooth coefficients on the core** are `C^∞` on every level, with values in the forms of type `(0,1)` of a bundle. -/
theorem exists_coreSmooth (B : W.EndBundle G) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {b : X.S → ℝ} (hb : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ b) (hbW : Disjoint (tsupport b) W.pts) {O : Set P} (hO : IsOpen O)
    {g : P → X.S → F → (E2 →L[ℝ] F) → E2 →L[ℝ] G} (hg : IsSmoothCoef W O univ g) (ha : ∀ p ∈ O, ∀ y ∉ W.pts, ∀ f D v, g p y f D (X.j.J y v) = -B.K y (g p y f D v)) :
    ∃ N : ∀ m, P × (W.sp F (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m, SmoothLevels (W.sp F (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ) O N ∧
      ∀ m, ∀ p ∈ O, ∀ u, ∀ y ∉ W.pts, B.ev hℓ m y (N m (p, u)) = b y • g p y (W.ev F (hℓ.trans (Nat.le_succ ℓ)) m y u) (X.d (fun z => W.ev F (hℓ.trans (Nat.le_succ ℓ)) m z u) y) := by
  classical
  have hℓ' : 2 ≤ ℓ + 1 := hℓ.trans (Nat.le_succ ℓ)
  -- the operator in one chart
  have key : ∀ a : W.cov.Idx, ∃ N : ∀ m, P × (W.sp F (ℓ + 1) hℓ') m → (W.free.sp G ℓ hℓ) m,
      (∀ m, ContDiffOn ℝ ∞ (N m) (O ×ˢ univ)) ∧ ∀ m, ∀ p ∈ O, ∀ u, ∀ y ∉ W.pts,
        W.free.ev G hℓ m y (N m (p, u)) = if y ∈ (W.cov.ch a).source then
          (b y * W.part a y) • g p y (W.ev F hℓ' m y u) (X.d (fun z => W.ev F hℓ' m z u) y) (X.ds (W.cov.ch a) y) else 0 := by
    intro a
    obtain ⟨hκ, hκ0⟩ := isCut_coreCutC hb hbW a
    set φ := W.cov.ch a with hφ
    have hh : X.IsHolChart φ (W.cov.ctr a) := W.cov.isHol a
    let G₀ : P × ℂ × F × (ℂ →L[ℝ] F) → G := fun q => Cover.coef W.part a (φ.symm q.2.1) •
      g q.1 (φ.symm q.2.1) q.2.2.1 (q.2.2.2 ∘L (X.dφ φ (φ.symm q.2.1) : E2 →L[ℝ] ℂ)) (X.ds φ (φ.symm q.2.1))
    have hG : ContDiffOn ℝ ∞ G₀ (O ×ˢ φ.target ×ˢ univ) := by
      have h3 : ContDiffOn ℝ ∞ (fun z => Cover.coef W.part a (φ.symm z)) φ.target := fun z hz =>
        (contMDiffAt_iff_contDiffAt.1 ((Cover.contMDiff_coef W.part_sub a).contMDiffAt.comp z (hh.smooth_symm z hz))).contDiffWithinAt
      exact (h3.comp contDiff_snd.fst.contDiffOn fun q hq => hq.2.1).smul ((hg a).mono fun q hq => ⟨hq.1, hq.2.1, mem_univ _, mem_univ _⟩)
    obtain ⟨N, h1, h2⟩ := exists_firstOrder (W := W) (W' := W.free) (ℓ := ℓ) hℓ (W.cov.isDisk a) (W.cov.isDisk a).free hκ hκ0 hO hG
    refine ⟨N, h1, fun m p hp u y hy => ?_⟩
    split_ifs with hys
    · rw [(h2 m p hp u).1 y hys]
      have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => W.ev F hℓ' m z u) y :=
        NodedSurface.mdiff_of_hloc (k := ℓ + 1 + m) (by omega) ((EndSystem.eventually_notMem hy).mono fun z hz =>
          EndSystem.hloc_of_mem (EndSystem.ev_mem u) hz)
      have h3 : fderiv ℝ (W.rd hℓ' φ u) (φ y) = X.d (fun z => W.ev F hℓ' m z u) y ∘L X.vec φ y := (hh.d_vec hys hd).fderiv
      have h4 : (X.d (fun z => W.ev F hℓ' m z u) y ∘L X.vec φ y) ∘L (X.dφ φ y : E2 →L[ℝ] ℂ) = X.d (fun z => W.ev F hℓ' m z u) y := by
        ext1 v
        exact congrArg (X.d (fun z => W.ev F hℓ' m z u) y) (hh.vec_dφ hys v)
      have h6 : W.rd hℓ' φ u (φ y) = W.ev F hℓ' m y u := congrArg (fun z => W.ev F hℓ' m z u) (φ.left_inv hys)
      have h5 : coreCutC W b a (φ y) * Cover.coef W.part a y = b y * W.part a y := by
        rw [coreCutC_ch b a hys]
        change W.cov.cutC a (φ y) * b y * (W.part a y / W.cov.cutC a (φ y)) = _
        by_cases h6 : W.cov.cutC a (φ y) = 0
        · have h7 : W.part a y = 0 := by
            by_contra h8
            exact (W.part_sub a (subset_tsupport _ h8)).2.1 h6
          rw [h6, h7]; simp
        · field_simp
      simp only [G₀]
      rw [φ.left_inv hys, smul_smul, h5, h6]
      erw [h3, h4]
    · exact (h2 m p hp u).2 y hys
  choose N hN hNv using key
  -- the form of one component of a tuple
  have hS : ∀ a : W.cov.Idx, ∃ T : ScOperator (W.free.sp G ℓ hℓ) (B.sp ℓ hℓ), ∀ m v y, B.ev hℓ m y (T m v) = B.ext y (Pi.single a (W.free.ev G hℓ m y v)) := by
    intro a
    obtain ⟨T, hT⟩ := B.exists_opForm (hℓ := hℓ) (E := W.free.sp G ℓ hℓ)
      (fun y => (B.ext y ∘L ContinuousLinearMap.single ℝ (fun _ : W.cov.Idx => G) a) ∘L W.free.ev G hℓ 0 y) fun m v => by
        simp only [ContinuousLinearMap.comp_apply, EndSystem.ev_toBase]
        exact B.ext_mem (hℓ := hℓ) (maps_clm (EndSystem.ev_mem v) (ContinuousLinearMap.single ℝ (fun _ : W.cov.Idx => G) a))
    exact ⟨T, fun m v y => by rw [hT]; simp only [ContinuousLinearMap.comp_apply, EndSystem.ev_toBase]; rfl⟩
  choose S hS using hS
  let N' : ∀ m, P × (W.sp F (ℓ + 1) hℓ') m → (B.sp ℓ hℓ) m := fun m x => ∑ a, S a m (N a m x)
  have hval : ∀ m, ∀ p ∈ O, ∀ u, ∀ y ∉ W.pts, B.ev hℓ m y (N' m (p, u)) =
      b y • g p y (W.ev F hℓ' m y u) (X.d (fun z => W.ev F hℓ' m z u) y) := fun m p hp u y hy => by
    set T := g p y (W.ev F hℓ' m y u) (X.d (fun z => W.ev F hℓ' m z u) y) with hT
    let ξ : X.S → E2 →L[ℝ] G := fun z => if z ∈ W.pts then 0 else g p z (W.ev F hℓ' m z u) (X.d (fun z => W.ev F hℓ' m z u) z)
    have hξ : B.IsForm ξ := ⟨fun z hz v => by simp only [ξ, if_neg hz]; exact ha p hp z hz _ _ v, fun z hz => if_pos hz⟩
    have hξy : ξ y = T := if_neg hy
    have h1 : ∀ a, B.ev hℓ m y (S a m (N a m (p, u))) = b y • EndBundle.cf a y • B.antiForm (W.cov.ch a) y (EndBundle.res W G y (ξ y) a) := fun a => by
      rw [hS, hNv a m p hp u y hy, B.ext_apply hy, Finset.sum_eq_single a (fun c _ hc => by rw [Pi.single_eq_of_ne hc, map_zero, smul_zero])
        fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, EndBundle.res_apply, hξy]
      split_ifs with hys
      · rw [mul_smul, map_smul, smul_comm (b y)]
      · have h2 : W.part a y = 0 := by
          by_contra h8
          exact hys (W.part_sub a (subset_tsupport _ h8)).1
        rw [h2, zero_smul, map_zero, smul_zero, smul_zero]
    simp only [N', map_sum, h1]
    rw [← Finset.smul_sum, ← B.ext_apply hy, EndBundle.ext_res hξ y, hξy]
  refine ⟨N', ⟨fun m => ContDiffOn.sum fun a _ => (S a m).contDiff.comp_contDiffOn (hN a m), fun m p hp u => ?_⟩, hval⟩
  refine B.ev_inj fun y => ?_
  by_cases hy : y ∈ W.pts
  · rw [(B.ev_mem_forms _).1.zero y hy, (B.ev_mem_forms _).1.zero y hy]
  · rw [B.ev_base, hval m p hp u y hy, hval 0 p hp _ y hy]
    simp only [EndSystem.ev_toBase]

/-- **The same for coefficients which are smooth for `|f| < r` only.** The values are those of `g` at the points where `|u(y)| ≤ r/2`. -/
theorem exists_coreSmooth_local (B : W.EndBundle G) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {b : X.S → ℝ} (hb : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ b) (hbW : Disjoint (tsupport b) W.pts) {O : Set P} (hO : IsOpen O) {r : ℝ} (hr : 0 < r)
    {g : P → X.S → F → (E2 →L[ℝ] F) → E2 →L[ℝ] G} (hg : IsSmoothCoef W O (Metric.ball 0 r) g) (ha : ∀ p ∈ O, ∀ y ∉ W.pts, ∀ f ∈ Metric.ball (0 : F) r, ∀ D v, g p y f D (X.j.J y v) = -B.K y (g p y f D v)) :
    ∃ N : ∀ m, P × (W.sp F (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m, SmoothLevels (W.sp F (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ) O N ∧
      ∀ m, ∀ p ∈ O, ∀ u, ∀ y ∉ W.pts, ‖W.ev F (hℓ.trans (Nat.le_succ ℓ)) m y u‖ ≤ r / 2 →
        B.ev hℓ m y (N m (p, u)) = b y • g p y (W.ev F (hℓ.trans (Nat.le_succ ℓ)) m y u) (X.d (fun z => W.ev F (hℓ.trans (Nat.le_succ ℓ)) m z u) y) := by
  -- a smooth map into the ball which is the identity on the ball of half the radius
  obtain ⟨ψ, hψ, h1, h2⟩ : ∃ ψ : F → F, ContDiff ℝ ∞ ψ ∧ (∀ f, ψ f ∈ Metric.ball (0 : F) r) ∧ ∀ f, ‖f‖ ≤ r / 2 → ψ f = f := by
    let β : ContDiffBump (0 : F) := ⟨r / 2, r, by linarith, by linarith⟩
    refine ⟨fun f => β f • f, β.contDiff.smul contDiff_id, fun f => ?_, fun f hf => ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
      by_cases hf : ‖f‖ < r
      · exact (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans_lt hf
      · rw [β.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.1 hf), zero_mul]; exact hr
    · beta_reduce
      rw [β.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hf), one_smul]
  obtain ⟨N, hN, hv⟩ := exists_coreSmooth (F := F) B hℓ hb hbW hO (g := fun p y f D => g p y (ψ f) D) (fun a => (hg a).comp
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk ((hψ.comp contDiff_snd.snd.fst).prodMk contDiff_snd.snd.snd))).contDiffOn fun q hq => ⟨hq.1, hq.2.1, h1 _, mem_univ _⟩)
    fun p hp y hy f D v => ha p hp y hy _ (h1 f) D v
  exact ⟨N, hN, fun m p hp u y hy hu => by rw [hv m p hp u y hy, h2 _ hu]⟩

/-- **Example**: the linear expression `½ [L D g_p + J₀ L D g_p j]` has smooth coefficients. -/
theorem isSmoothCoef_crForm {J₀ : G →L[ℝ] G} (L : F →L[ℝ] G) {O : Set P} {g : P → X.S → E2 →L[ℝ] E2} (hg : IsSmoothEnd W O g) (R : Set F) : IsSmoothCoef W O R fun p y (_ : F) D => crForm J₀ L y (g p y) D := fun a => by
  set φ := W.cov.ch a with hφ
  have hh : X.IsHolChart φ (W.cov.ctr a) := W.cov.isHol a
  let M : P × ℂ → ℂ →L[ℝ] ℂ := fun q => X.dφ φ (φ.symm q.2) ∘L g q.1 (φ.symm q.2) ∘L X.vec φ (φ.symm q.2)
  have hM : ContDiffOn ℝ ∞ M (O ×ˢ φ.target) := hg a
  have h1 : ContDiffOn ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => M (q.1, q.2.1)) (O ×ˢ φ.target ×ˢ R ×ˢ univ) :=
    hM.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn fun q hq => ⟨hq.1, hq.2.1⟩
  have h2 : ContDiff ℝ ∞ fun q : P × ℂ × F × (ℂ →L[ℝ] F) => (-2 * Real.pi * q.2.1 : ℂ) := contDiff_const.mul contDiff_snd.fst
  have h4 : ContDiff ℝ ∞ fun q : P × ℂ × F × (ℂ →L[ℝ] F) => q.2.2.2 := contDiff_snd.snd.snd
  have h5 : ∀ c : P × ℂ × F × (ℂ →L[ℝ] F) → ℂ, ContDiff ℝ ∞ c →
      ContDiffOn ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => L (q.2.2.2 (M (q.1, q.2.1) (c q)))) (O ×ˢ φ.target ×ˢ R ×ˢ univ) := fun c hc =>
    L.contDiff.comp_contDiffOn (h4.contDiffOn.clm_apply (h1.clm_apply hc.contDiffOn))
  refine (contDiffOn_const.smul ((h5 _ h2).add (J₀.contDiff.comp_contDiffOn (h5 _ (contDiff_const.mul h2))))).congr (f := fun q => (1 / 2 : ℝ) •
    (L (q.2.2.2 (M (q.1, q.2.1) (-2 * Real.pi * q.2.1))) + J₀ (L (q.2.2.2 (M (q.1, q.2.1) (Complex.I * (-2 * Real.pi * q.2.1))))))) fun q hq => ?_
  have hys : φ.symm q.2.1 ∈ φ.source := φ.map_target hq.2.1
  have e : φ (φ.symm q.2.1) = q.2.1 := φ.right_inv hq.2.1
  have h6 : X.j.J (φ.symm q.2.1) (X.ds φ (φ.symm q.2.1)) = X.vec φ (φ.symm q.2.1) (Complex.I * (-2 * Real.pi * φ (φ.symm q.2.1))) := hh.J_vec hys _
  have h7 : X.ds φ (φ.symm q.2.1) = X.vec φ (φ.symm q.2.1) (-2 * Real.pi * q.2.1) := by
    change X.vec φ (φ.symm q.2.1) (-2 * Real.pi * φ (φ.symm q.2.1)) = _
    rw [e]
  rw [crForm_apply, h6, e, h7]; rfl

end SFT.EndSystem
