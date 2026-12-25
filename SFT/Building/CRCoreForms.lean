import SFT.Building.CRCoreNodes
import SFT.Building.FormEndOps

/-!
# The Cauchy–Riemann operator on the core, with values in the forms of type `(0,1)`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 11.2; blueprint for the stable buildings, 15.1.

The structure of the domain depends on a parameter `v`, the space of the forms does not: a form for the structure `j(v)` is composed with the inverse `g_v` of the isomorphism
`χ_v = ½ (1 - j j(v))` from `(T_yS, j(v))` to `(T_yS, j)`. After multiplication by a cut-off function with support off the points with weights, the map

`(v, h) ↦ b · ½ [ι ∇h ∘ g_v + J₀ ι ∇h ∘ g_v ∘ j]`

is a smooth family of linear operators from the maps of order `3` to the forms of order `2`, on every level.

* `crForm`: the expression; `crForm_anti`: it is a form of type `(0,1)` for `j`, for every endomorphism `g_v`.
* `coreCutC`: the cut-off function in a chart of the covering.
* **`exists_coreForm`**: the family of operators and its values.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {J₀ : G →L[ℝ] G}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-! ## 1. The expression -/

/-- **The form `½ [L D g + J₀ L D g j]`** at `y`, for a linear map `D : T_yS → F` and an endomorphism `g` of `T_yS`. -/
def crForm (J₀ : G →L[ℝ] G) (L : F →L[ℝ] G) (y : X.S) (g : E2 →L[ℝ] E2) (D : E2 →L[ℝ] F) : E2 →L[ℝ] G :=
  (1 / 2 : ℝ) • (L ∘L D ∘L g + J₀ ∘L L ∘L D ∘L g ∘L X.j.J y)

lemma crForm_apply (L : F →L[ℝ] G) (y : X.S) (g : E2 →L[ℝ] E2) (D : E2 →L[ℝ] F) (v : E2) :
    crForm J₀ L y g D v = (1 / 2 : ℝ) • (L (D (g v)) + J₀ (L (D (g (X.j.J y v))))) := rfl

/-- It is anti-linear for `j` and `J₀`. -/
lemma crForm_anti (hJ : ∀ v, J₀ (J₀ v) = -v) (L : F →L[ℝ] G) (y : X.S) (g : E2 →L[ℝ] E2) (D : E2 →L[ℝ] F) (v : E2) :
    crForm J₀ L y g D (X.j.J y v) = -J₀ (crForm J₀ L y g D v) := by
  simp only [crForm_apply, EndBundle.J_J, map_neg, map_smul, map_add, hJ]
  rw [← smul_neg]
  congr 1; abel

/-! ## 2. The cut-off function in a chart of the covering -/

/-- The function `χ_a b` in the chart `a`. -/
def coreCutC (W : EndSystem X) (b : X.S → ℝ) (a : W.cov.Idx) (z : ℂ) : ℝ :=
  open Classical in if z ∈ (W.cov.ch a).target then W.cov.cutC a z * b ((W.cov.ch a).symm z) else 0

lemma coreCutC_ch (b : X.S → ℝ) (a : W.cov.Idx) {y : X.S} (hy : y ∈ (W.cov.ch a).source) :
    coreCutC W b a (W.cov.ch a y) = W.cov.cutC a (W.cov.ch a y) * b y := by
  rw [coreCutC, if_pos ((W.cov.ch a).map_source hy), (W.cov.ch a).left_inv hy]

theorem isCut_coreCutC {b : X.S → ℝ} (hb : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ b) (hbW : Disjoint (tsupport b) W.pts) (a : W.cov.Idx) :
    W.free.IsCut (W.cov.ctr a) (coreCutC W b a) ∧ coreCutC W b a 0 = 0 := by
  have h0 : ∀ z, 1 ≤ ‖z‖ → coreCutC W b a z = 0 := fun z hz => by
    rw [coreCutC]; split_ifs
    · rw [W.cov.cutC_zero a z hz, zero_mul]
    · rfl
  have hc : (W.cov.ch a).symm 0 = W.cov.ctr a := by
    rw [← (W.cov.isHol a).2.1, (W.cov.ch a).left_inv (W.cov.isHol a).1]
  have ht : (0 : ℂ) ∈ (W.cov.ch a).target := W.cov.target a (mem_closedBall_self zero_le_one)
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), coreCutC W b a z = 0 := by
    rcases a with j | x
    · have h1 := (W.cov.isCut (Sum.inl j)).near
      filter_upwards [h1] with z hz
      rw [coreCutC]; split_ifs
      · rw [hz, Cover.cutC_inl_zero, zero_mul]
      · rfl
    · have h1 : ∀ᶠ y in 𝓝 x.1, b y = 0 := by
        filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds fun h => Set.disjoint_left.1 hbW h x.2] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have h2 : Tendsto (W.cov.ch (Sum.inr x)).symm (𝓝 0) (𝓝 x.1) := by
        have := (W.cov.ch (Sum.inr x)).continuousAt_symm ht
        rwa [ContinuousAt, hc] at this
      filter_upwards [h2.eventually h1] with z hz
      rw [coreCutC]; split_ifs
      · rw [hz, mul_zero]
      · rfl
  refine ⟨⟨contDiff_iff_contDiffAt.2 fun z => ?_, h0, ?_, fun _ => hn.self_of_nhds⟩, hn.self_of_nhds⟩
  · by_cases hz : z ∈ (W.cov.ch a).target
    · have h1 : ContDiffAt ℝ ∞ (fun z => b ((W.cov.ch a).symm z)) z :=
        contMDiffAt_iff_contDiffAt.1 (hb.contMDiffAt.comp z ((W.cov.isHol a).smooth_symm z hz))
      refine ((W.cov.contDiff_cutC a).contDiffAt.mul h1).congr_of_eventuallyEq ?_
      filter_upwards [(W.cov.ch a).open_target.mem_nhds hz] with w hw
      exact if_pos hw
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h1 : 1 < ‖z‖ := not_le.1 fun h => hz (W.cov.target a (mem_closedBall_zero_iff.2 h))
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with w hw using h0 w (le_of_lt hw)
  · filter_upwards [hn] with z hz
    rw [hz, hn.self_of_nhds]

/-! ## 3. The operators -/

/-- The endomorphisms `g_v`, read in the charts of the covering, are smooth in `v` and in the point. -/
def IsSmoothEnd (W : EndSystem X) (O : Set P) (g : P → X.S → E2 →L[ℝ] E2) : Prop :=
  ∀ a : W.cov.Idx, ContDiffOn ℝ ∞ (fun q : P × ℂ => (X.dφ (W.cov.ch a) ((W.cov.ch a).symm q.2) ∘L g q.1 ((W.cov.ch a).symm q.2) ∘L
    X.vec (W.cov.ch a) ((W.cov.ch a).symm q.2) : ℂ →L[ℝ] ℂ)) (O ×ˢ (W.cov.ch a).target)

/-- **The Cauchy–Riemann operator on the core as a smooth family of operators into the fixed space of forms**: `(v, h) ↦ b · ½ [L ∇h g_v + J₀ L ∇h g_v j]`, for a function `b` with support off
the points of `W` and endomorphisms `g_v` which are smooth in `v` and in the point. -/
theorem exists_coreForm (hJ : ∀ v, J₀ (J₀ v) = -v) (L : F →L[ℝ] G) {b : X.S → ℝ} (hb : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ b) (hbW : Disjoint (tsupport b) W.pts)
    {O : Set P} (hO : IsOpen O) {g : P → X.S → E2 →L[ℝ] E2} (hg : IsSmoothEnd W O g) :
    ∃ N : ∀ m, P × (W.sp F 3 (Nat.le_succ 2)) m → ((EndBundle.const W J₀ hJ).sp 2 le_rfl) m,
      SmoothLevels (W.sp F 3 (Nat.le_succ 2)) ((EndBundle.const W J₀ hJ).sp 2 le_rfl) O N ∧
      ∀ m, ∀ p ∈ O, ∀ u, ∀ y ∉ W.pts, (EndBundle.const W J₀ hJ).ev le_rfl m y (N m (p, u)) =
        b y • crForm J₀ L y (g p y) (X.d (fun z => W.ev F (Nat.le_succ 2) m z u) y) := by
  classical
  set B := EndBundle.const W J₀ hJ with hB
  -- the operator in one chart
  have key : ∀ a : W.cov.Idx, ∃ N : ∀ m, P × (W.sp F 3 (Nat.le_succ 2)) m → (W.free.sp G 2 le_rfl) m,
      (∀ m, ContDiffOn ℝ ∞ (N m) (O ×ˢ univ)) ∧ ∀ m, ∀ p ∈ O, ∀ u, ∀ y ∉ W.pts,
        W.free.ev G le_rfl m y (N m (p, u)) = if y ∈ (W.cov.ch a).source then
          (b y * W.part a y) • crForm J₀ L y (g p y) (X.d (fun z => W.ev F (Nat.le_succ 2) m z u) y) (X.ds (W.cov.ch a) y) else 0 := by
    intro a
    obtain ⟨hκ, hκ0⟩ := isCut_coreCutC hb hbW a
    set φ := W.cov.ch a with hφ
    have hh : X.IsHolChart φ (W.cov.ctr a) := W.cov.isHol a
    let M : P × ℂ → ℂ →L[ℝ] ℂ := fun q => X.dφ φ (φ.symm q.2) ∘L g q.1 (φ.symm q.2) ∘L X.vec φ (φ.symm q.2)
    have hM : ContDiffOn ℝ ∞ M (O ×ˢ φ.target) := hg a
    let G₀ : P × ℂ × F × (ℂ →L[ℝ] F) → G := fun q => Cover.coef W.part a (φ.symm q.2.1) • (1 / 2 : ℝ) •
      (L (q.2.2.2 (M (q.1, q.2.1) (-2 * Real.pi * q.2.1))) + J₀ (L (q.2.2.2 (M (q.1, q.2.1) (Complex.I * (-2 * Real.pi * q.2.1))))))
    have hG : ContDiffOn ℝ ∞ G₀ (O ×ˢ φ.target ×ˢ univ) := by
      have h1 : ContDiffOn ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => M (q.1, q.2.1)) (O ×ˢ φ.target ×ˢ univ) :=
        hM.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn fun q hq => ⟨hq.1, hq.2.1⟩
      have h2 : ContDiff ℝ ∞ fun q : P × ℂ × F × (ℂ →L[ℝ] F) => (-2 * Real.pi * q.2.1 : ℂ) := contDiff_const.mul contDiff_snd.fst
      have h3 : ContDiffOn ℝ ∞ (fun z => Cover.coef W.part a (φ.symm z)) φ.target := fun z hz =>
        (contMDiffAt_iff_contDiffAt.1 ((Cover.contMDiff_coef W.part_sub a).contMDiffAt.comp z (hh.smooth_symm z hz))).contDiffWithinAt
      have h4 : ContDiff ℝ ∞ fun q : P × ℂ × F × (ℂ →L[ℝ] F) => q.2.2.2 := contDiff_snd.snd.snd
      have h5 : ∀ c : P × ℂ × F × (ℂ →L[ℝ] F) → ℂ, ContDiff ℝ ∞ c →
          ContDiffOn ℝ ∞ (fun q : P × ℂ × F × (ℂ →L[ℝ] F) => L (q.2.2.2 (M (q.1, q.2.1) (c q)))) (O ×ˢ φ.target ×ˢ univ) := fun c hc =>
        L.contDiff.comp_contDiffOn (h4.contDiffOn.clm_apply (h1.clm_apply hc.contDiffOn))
      exact (h3.comp contDiff_snd.fst.contDiffOn fun q hq => hq.2.1).smul
        (contDiffOn_const.smul ((h5 _ h2).add (J₀.contDiff.comp_contDiffOn (h5 _ (contDiff_const.mul h2)))))
    obtain ⟨N, h1, h2⟩ := exists_firstOrder (W := W) (W' := W.free) (ℓ := 2) le_rfl (W.cov.isDisk a) (W.cov.isDisk a).free hκ hκ0 hO hG
    refine ⟨N, h1, fun m p hp u y hy => ?_⟩
    split_ifs with hys
    · rw [(h2 m p hp u).1 y hys]
      have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => W.ev F (Nat.le_succ 2) m z u) y :=
        NodedSurface.mdiff_of_hloc (k := 3 + m) (Nat.le_add_right 3 m) ((EndSystem.eventually_notMem hy).mono fun z hz =>
          EndSystem.hloc_of_mem (EndSystem.ev_mem u) hz)
      have h3 : fderiv ℝ (W.rd (Nat.le_succ 2) φ u) (φ y) = X.d (fun z => W.ev F (Nat.le_succ 2) m z u) y ∘L X.vec φ y := (hh.d_vec hys hd).fderiv
      have h4 : ∀ c, X.vec φ y (M (p, φ y) c) = g p y (X.vec φ y c) := fun c => by
        simp only [M, φ.left_inv hys, ContinuousLinearMap.comp_apply]
        exact hh.vec_dφ hys _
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
      rw [φ.left_inv hys, smul_smul, h5]
      refine congrArg _ ?_
      have h6 : X.j.J y (X.ds φ y) = X.vec φ y (Complex.I * (-2 * Real.pi * φ y)) := hh.J_vec hys _
      rw [crForm_apply, h6]
      erw [h3]
      change (1 / 2 : ℝ) • (L (X.d _ y (X.vec φ y (M (p, φ y) _))) + J₀ (L (X.d _ y (X.vec φ y (M (p, φ y) _))))) = _
      rw [h4, h4]
      rfl
    · exact (h2 m p hp u).2 y hys
  choose N hN hNv using key
  -- the form of one component of a tuple
  have hS : ∀ a : W.cov.Idx, ∃ T : ScOperator (W.free.sp G 2 le_rfl) (B.sp 2 le_rfl), ∀ m v y, B.ev le_rfl m y (T m v) = B.ext y (Pi.single a (W.free.ev G le_rfl m y v)) := by
    intro a
    obtain ⟨T, hT⟩ := B.exists_opForm (hℓ := le_rfl) (E := W.free.sp G 2 le_rfl)
      (fun y => (B.ext y ∘L ContinuousLinearMap.single ℝ (fun _ : W.cov.Idx => G) a) ∘L W.free.ev G le_rfl 0 y) fun m v => by
        simp only [ContinuousLinearMap.comp_apply, EndSystem.ev_toBase]
        exact B.ext_mem (hℓ := le_rfl) (maps_clm (EndSystem.ev_mem v) (ContinuousLinearMap.single ℝ (fun _ : W.cov.Idx => G) a))
    exact ⟨T, fun m v y => by rw [hT]; simp only [ContinuousLinearMap.comp_apply, EndSystem.ev_toBase]; rfl⟩
  choose S hS using hS
  let N' : ∀ m, P × (W.sp F 3 (Nat.le_succ 2)) m → (B.sp 2 le_rfl) m := fun m x => ∑ a, S a m (N a m x)
  have hval : ∀ m, ∀ p ∈ O, ∀ u, ∀ y ∉ W.pts, B.ev le_rfl m y (N' m (p, u)) =
      b y • crForm J₀ L y (g p y) (X.d (fun z => W.ev F (Nat.le_succ 2) m z u) y) := fun m p hp u y hy => by
    set T := crForm J₀ L y (g p y) (X.d (fun z => W.ev F (Nat.le_succ 2) m z u) y) with hT
    let ξ : X.S → E2 →L[ℝ] G := fun z => if z ∈ W.pts then 0 else crForm J₀ L z (g p z) (X.d (fun z => W.ev F (Nat.le_succ 2) m z u) z)
    have hξ : B.IsForm ξ := ⟨fun z hz v => by simp only [ξ, if_neg hz]; exact crForm_anti hJ L z _ _ v, fun z hz => if_pos hz⟩
    have hξy : ξ y = T := if_neg hy
    have h1 : ∀ a, B.ev le_rfl m y (S a m (N a m (p, u))) = b y • EndBundle.cf a y • B.antiForm (W.cov.ch a) y (EndBundle.res W G y (ξ y) a) := fun a => by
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

end SFT.EndSystem
