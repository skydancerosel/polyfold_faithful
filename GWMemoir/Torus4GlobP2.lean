import GWMemoir.Torus4GlobP1

/-!
# Properness near `a = 0` for the nodal charts against the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22, read against
the 2021 book, Definition 19.4.1 (v1) (p. 879), for the family of `GWMemoir.Torus4Glob`.

Let `o` be a point of the nodal chart `(s, j)` over `a = 0` and
`U = {(a, v) : |a| < a₁/2, ‖v‖ < ρ}`, `ρ = (‖v_o‖ + r)/2` (`t4pU`).  Let `p_k ∈ U` carry
transitions into the smooth chart whose targets `τ(p_k) = (λ(a_k), [ξ_k])` converge to
`z = (κ, [x])`.  Then:

* a subsequence of `a_k` converges to some `a₀` with `|a₀| ≤ a₁/2`, and `a₀ ≠ 0`, because
  `λ(a) → 0` as `a → 0` and `κ ≠ 0`; so `κ = λ(a₀)`;
* lifts `w_k = ξ_k + m_k` (`m_k ∈ Λ` constant) converge to `x` (`t4p_lift_tendsto`), and `m_k` is
  bounded (the value at `-e₂` of `ξ_k` stays within `r_q` of `φ_q(q)`, `t4p_xi_pt_lt`), so a
  further subsequence of `m_k` converges to some `m₀`;
* along the rays `(a, t v)` the lift is affine (`t4p_xi_sc`), so `τ(a_k, t v_k)` converges to
  `Y_t = (κ, [t x - t m₀ + (1 - t) φ_q(q)])`; `Y_0 = τ(a₀, 0)` lies in the open set `τ({a ≠ 0})`,
  hence so does `Y_t` for some `t > 0`;
* the inverse `g` of `τ` is continuous at `Y_t`: `(a_k, t v_k) → g(Y_t)`, hence
  `v_k → t⁻¹ v'` and `p_k → (a₀, t⁻¹ v')`, a point of `O_q` over `a₀ ≠ 0` (`‖t⁻¹ v'‖ ≤ ρ`).

So the continuity of the inverse gluing near `a = 0` is not needed beyond the chart map
`T4gNodeSmSc` itself: the rays reduce the limit to a point of `τ({a ≠ 0})`.

* **`t4p_closed`**: the subsequence and its limit over `a ≠ 0`.
* `t4p_chartTo_rel`: the chart map `μ_s ∘ τ` of the splitting `s`, from `T4gNodeSmSc` and
  `T4gSmRel s`.
* **`t4p_seqV1`**, **`t4p_nodeProperZeroSm`**: `T4gNodeProperZeroSm s j` for every family of
  nodal charts, from `T4gNodeSmSc` for `j` and `T4gSmRel s`; **`t4p_nodeProperZeroSm_all`**:
  from `T4gNodeSmSc` alone (the relabellings `s = 1, 2` are `t4gSmRel_one`, `t4gSmRel_two'`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The neighbourhood and the limit over `a ≠ 0` -/

section Closed

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L) (j : Fin N)

local notation "OQ" => t4gOQ L hsq (c j)
local notation "XI" => t4mXi L hsq As δs h0s hmonos c j
local notation "CST" => cstSc0 (A := As) δs h0s hmonos
local notation "TO" => Torus4O torus4ΛStd L As δs h0s hmonos

/-- **The neighbourhood `{|a| < a₁/2, ‖v‖ < ρ}`** of a point over `a = 0`. -/
def t4pU (ρ : ℝ) : Set (ULift.{1} OQ) :=
  {p | ‖p.down.1.1‖ < saA1 (c j).hG / 2 ∧ ‖p.down.1.2‖ < ρ}

lemma isOpen_t4pU (ρ : ℝ) : IsOpen (t4pU L hsq c j ρ) := by
  have hv : Continuous fun p : ULift.{1} OQ => p.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  exact (isOpen_lt (continuous_norm.comp (continuous_fst.comp hv)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_snd.comp hv)) continuous_const)

variable {L hsq As δs h0s hmonos c j}

/-- **The limit over `a ≠ 0`**: a sequence of `t4pU ρ`, `ρ < r`, over `a ≠ 0` whose images
under `τ` converge has a subsequence converging to a point over `a ≠ 0`. -/
theorem t4p_closed {ξ : OQ → (secSc As δs h0s hmonos) 0} {g : TO → ULift.{1} OQ}
    (hξ : ∀ p : OQ, p.1.1 ≠ 0 →
      torusPi L ∘ torusEta (ξ p) = nodeQ_u (c j).q Neck.stdCutoff p.1.1 (saQEta p))
    (hd : (saQPoly (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
      (c j).hG Neck.isCutoff_stdCutoff).IsScDiffeoOn (torus4Poly torus4ΛStd L As δs h0s hmonos)
      (t4gTau L hsq As δs h0s hmonos c j ξ) g (t4gV L hsq c j)
      (t4gTau L hsq As δs h0s hmonos c j ξ '' t4gV L hsq c j))
    {ρ : ℝ} (hρ : ρ < saQRad (E := E) (c j).q) (p : ℕ → ULift.{1} OQ)
    (hpV : ∀ k, (p k).down.1.1 ≠ 0) (hpU : ∀ k, p k ∈ t4pU L hsq c j ρ) (z : TO)
    (hz : Tendsto (fun k => t4gTau L hsq As δs h0s hmonos c j ξ (p k)) atTop (𝓝 z)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ : ULift.{1} OQ, p₀.down.1.1 ≠ 0 ∧
      Tendsto (p ∘ φ) atTop (𝓝 p₀) := by
  set τ := t4gTau L hsq As δs h0s hmonos c j ξ with hτ
  set cv := nodeQ_c (E := E) (c j).q
  have hτp : ∀ (q : ULift.{1} OQ) (hq : q.down.1.1 ≠ 0), τ q =
      (⟨t4gLam q.down.1.1, t4gLam_mem hq (saQCore_half q.down)⟩,
        ULift.up (QuotientAddGroup.mk (XI q.down))) := fun q hq => by
    rw [hτ]; unfold t4gTau; rw [dif_neg hq, t4p_tau_mk L hξ q.down hq]
  obtain ⟨κ, x, rfl⟩ := t4g_torus4O_mk z
  -- the two components of the convergence
  have hz1 : Tendsto (fun k => t4gLam (p k).down.1.1) atTop (𝓝 (κ : ℂ)) := by
    have h := ((continuous_subtype_val.comp continuous_fst).tendsto _).comp hz
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, hτp _ (hpV k)]
  have hz2 : Tendsto (fun k => (QuotientAddGroup.mk (XI (p k).down) : TorusX L As δs h0s hmonos))
      atTop (𝓝 (QuotientAddGroup.mk x)) := by
    have h := ((continuous_uliftDown.comp continuous_snd).tendsto _).comp hz
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, hτp _ (hpV k)]
  -- lifts converging to `x`
  obtain ⟨r, hr, hsep⟩ := torusLat_sep L As δs h0s hmonos
  obtain ⟨w, hwS, hwx⟩ := t4p_lift_tendsto (torusLat L As δs h0s hmonos) hr hsep hz2
  have hm : ∀ k, ∃ l ∈ L.Λ, CST l = -XI (p k).down + w k := fun k =>
    AddSubgroup.mem_map.1 (hwS k)
  choose m hmΛ hm using hm
  have hXw : ∀ k, XI (p k).down = w k - CST (m k) := fun k => by
    rw [hm k]; abel
  -- `m_k` is bounded
  obtain ⟨Cw, hCw⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto w hwx)
  have hmb : ∀ k, ‖m k‖ ≤ ncLocK E * Cw + (‖cv‖ + nodeQ_r E (c j).q) := fun k => by
    have hw' : w k = XI (p k).down + CST (m k) := by rw [hm k]; abel
    have e0 : torusEta (w k) (-pt 2) = torusEta (XI (p k).down) (-pt 2) + m k := by
      rw [hw', torusEta_add, torusEta_cst]; rfl
    have e1 : m k = torusEta (w k) (-pt 2) - torusEta (XI (p k).down) (-pt 2) := by
      rw [e0, add_sub_cancel_left]
    have h1 : ‖torusEta (w k) (-pt 2)‖ ≤ ncLocK E * Cw :=
      (norm_torusEta_le (w k) (-pt 2)).trans (mul_le_mul_of_nonneg_left (hCw _ ⟨k, rfl⟩)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)))
    have h2 : ‖torusEta (XI (p k).down) (-pt 2)‖ ≤ ‖cv‖ + nodeQ_r E (c j).q := by
      have h := t4p_xi_pt_lt L (As := As) (δs := δs) (h0s := h0s) (hmonos := hmonos)
        (p k).down (hpV k)
      calc ‖torusEta (XI (p k).down) (-pt 2)‖
          ≤ ‖cv‖ + ‖torusEta (XI (p k).down) (-pt 2) - cv‖ := by
            have := norm_add_le cv (torusEta (XI (p k).down) (-pt 2) - cv)
            rwa [add_sub_cancel] at this
        _ ≤ ‖cv‖ + nodeQ_r E (c j).q := by linarith
    rw [e1]
    exact (norm_sub_le _ _).trans (by linarith)
  -- a convergent subsequence of `(a_k, m_k)`
  set B := ncLocK E * Cw + (‖cv‖ + nodeQ_r E (c j).q)
  set S : Set (ℂ × E) := Metric.closedBall 0 (saA1 (c j).hG / 2) ×ˢ Metric.closedBall 0 B
  have hSb : Bornology.IsBounded S := Metric.isBounded_closedBall.prod Metric.isBounded_closedBall
  have hSc : IsClosed S := Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
  obtain ⟨⟨a₀, m₀⟩, hS₀, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hSb
    (x := fun k => ((p k).down.1.1, m k)) fun k =>
      ⟨mem_closedBall_zero_iff.2 (hpU k).1.le, mem_closedBall_zero_iff.2 (hmb k)⟩
  rw [hSc.closure_eq] at hS₀
  have ha_t : Tendsto (fun k => (p (φ k)).down.1.1) atTop (𝓝 a₀) :=
    (continuous_fst.tendsto _).comp hlim
  have hm_t : Tendsto (fun k => m (φ k)) atTop (𝓝 m₀) := (continuous_snd.tendsto _).comp hlim
  have hA1 := saA1_pos (c j).hG
  have ha₀1 : ‖a₀‖ < saA1 (c j).hG := by
    have := mem_closedBall_zero_iff.1 hS₀.1
    linarith
  have ha₀h : ‖a₀‖ < 1 / 2 := saA1_half (c j).hG ha₀1
  have hz1' : Tendsto (fun k => t4gLam (p (φ k)).down.1.1) atTop (𝓝 (κ : ℂ)) :=
    hz1.comp hφ.tendsto_atTop
  -- `a₀ ≠ 0`: the cross-ratios would tend to `0`
  have ha₀0 : a₀ ≠ 0 := by
    intro h0
    have h : Tendsto (fun k => t4gLam (p (φ k)).down.1.1) atTop (𝓝 0) := by
      refine tendsto_def.2 fun B' hB' => ?_
      obtain ⟨ε, hε, hε'⟩ := t4gLam_tendsto_zero hB'
      filter_upwards [(Metric.tendsto_nhds.1 ha_t) ε hε] with k hk
      rw [h0, dist_zero_right] at hk
      exact hε' _ (hpV _) hk
    exact (torus4ΛStd_spec κ.1 κ.2).1 (tendsto_nhds_unique hz1' h)
  -- `κ = λ(a₀)`
  have hκ : (κ : ℂ) = t4gLam a₀ := by
    have hb := t4gLam_fderiv_bijective ha₀0 ha₀h
    have hc : ContinuousAt (fun b => t4gLam b) a₀ := hb.2.1.continuousAt.congr hb.1.symm
    exact tendsto_nhds_unique hz1' (hc.tendsto.comp ha_t)
  -- the point `(a₀, 0)` and its image
  set P₀ : ULift.{1} OQ := ULift.up (t4pZ a₀ ha₀1)
  have hP₀V : P₀ ∈ t4gV L hsq c j := ha₀0
  have hτP₀ : τ P₀ = (κ, ULift.up (QuotientAddGroup.mk (CST cv))) := by
    rw [hτp P₀ ha₀0]
    refine Prod.ext (Subtype.ext hκ.symm) ?_
    change ULift.up (QuotientAddGroup.mk (XI (t4pZ a₀ ha₀1))) = _
    rw [t4p_xi_z L a₀ ha₀0 ha₀1]
  -- the points `Y_t`
  let Y : ℝ → TO := fun t =>
    (κ, ULift.up (QuotientAddGroup.mk (t • x - t • CST m₀ + (1 - t) • CST cv)))
  have hY : Continuous Y := by
    refine continuous_const.prodMk (continuous_uliftUp.comp (continuous_quot_mk.comp ?_))
    exact ((continuous_id.smul continuous_const).sub (continuous_id.smul continuous_const)).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hY0 : Y 0 = τ P₀ := by
    rw [hτP₀]
    simp only [Y, zero_smul, sub_zero, one_smul, zero_add]
  have hWo := hd.isOpen_target
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 (hWo.preimage hY) 0
    (by rw [mem_preimage, hY0]; exact ⟨P₀, hP₀V, rfl⟩)
  set t : ℝ := min (ε / 2) 1 with ht_def
  have ht0 : 0 < t := lt_min (half_pos hε) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htabs : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
  have hYt : Y t ∈ τ '' t4gV L hsq c j := hεW (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  -- the points `(a_k, t v_k)` and their images
  let qk : ℕ → ULift.{1} OQ := fun k => ULift.up (t4pSc (p (φ k)).down t (t4pSc_lt _ htabs))
  have hqV : ∀ k, qk k ∈ t4gV L hsq c j := fun k => hpV (φ k)
  have hτq : ∀ k, τ (qk k) = ((τ (p (φ k))).1, ULift.up (QuotientAddGroup.mk
      (t • w (φ k) - t • CST (m (φ k)) + (1 - t) • CST cv))) := fun k => by
    rw [hτp (qk k) (hpV (φ k)), hτp (p (φ k)) (hpV (φ k))]
    refine Prod.ext rfl ?_
    dsimp only
    congr 2
    change XI (t4pSc (p (φ k)).down t (t4pSc_lt _ htabs)) = _
    rw [t4p_xi_sc L _ (hpV (φ k)), hXw (φ k), smul_sub]
  have hτqt : Tendsto (fun k => τ (qk k)) atTop (𝓝 (Y t)) := by
    have h1 : Tendsto (fun k => (τ (p (φ k))).1) atTop (𝓝 κ) :=
      (continuous_fst.tendsto _).comp (hz.comp hφ.tendsto_atTop)
    have hcst : Continuous (CST) := LinearMap.continuous_of_finiteDimensional _
    have h2 : Tendsto (fun k => t • w (φ k) - t • CST (m (φ k)) + (1 - t) • CST cv) atTop
        (𝓝 (t • x - t • CST m₀ + (1 - t) • CST cv)) :=
      ((((hwx.comp hφ.tendsto_atTop).const_smul t).sub
        (((hcst.tendsto _).comp hm_t).const_smul t)).add tendsto_const_nhds)
    have h4 : Tendsto (fun k => (ULift.up (QuotientAddGroup.mk
        (t • w (φ k) - t • CST (m (φ k)) + (1 - t) • CST cv)) :
          ULift.{1} (TorusX L As δs h0s hmonos))) atTop
        (𝓝 (ULift.up (QuotientAddGroup.mk (t • x - t • CST m₀ + (1 - t) • CST cv)))) :=
      (continuous_uliftUp.tendsto _).comp ((continuous_quot_mk.tendsto _).comp h2)
    exact (h1.prodMk_nhds h4).congr fun k => (hτq k).symm
  -- `g` is continuous at `Y_t`
  have hg : ContinuousAt g (Y t) :=
    hd.isScSmoothOn_inv.continuousOn.continuousAt (hWo.mem_nhds hYt)
  have hq : Tendsto qk atTop (𝓝 (g (Y t))) :=
    (hg.tendsto.comp hτqt).congr fun k => hd.left_inv _ (hqV k)
  have hPV : g (Y t) ∈ t4gV L hsq c j := hd.mapsTo_inv hYt
  set P := g (Y t)
  have hq1 : Tendsto (fun k => (qk k).down.1) atTop (𝓝 P.down.1) :=
    ((continuous_subtype_val.comp continuous_uliftDown).tendsto _).comp hq
  have hqa : Tendsto (fun k => (qk k).down.1.1) atTop (𝓝 P.down.1.1) :=
    (continuous_fst.tendsto _).comp hq1
  have hqv : Tendsto (fun k => (qk k).down.1.2) atTop (𝓝 P.down.1.2) :=
    (continuous_snd.tendsto _).comp hq1
  have hv : Tendsto (fun k => (p (φ k)).down.1.2) atTop (𝓝 (t⁻¹ • P.down.1.2)) := by
    refine (hqv.const_smul t⁻¹).congr fun k => ?_
    change t⁻¹ • (t • (p (φ k)).down.1.2) = _
    rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  have hvn : ‖t⁻¹ • P.down.1.2‖ ≤ ρ :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hv) fun k => (hpU (φ k)).2.le
  refine ⟨φ, hφ, ULift.up (t4pSc P.down t⁻¹ (lt_of_le_of_lt hvn hρ)), hPV, ?_⟩
  refine (continuous_uliftUp.tendsto _).comp (tendsto_subtype_rng.2 ?_)
  exact hqa.prodMk_nhds hv

end Closed

/-! ## 2. Properness near `a = 0` for the smooth chart -/

section Proper

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos c
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos c
local notation "TO" => Torus4O torus4ΛStd L As δs h0s hmonos
local notation "TP" => torus4Poly torus4ΛStd L As δs h0s hmonos

variable {L hsq hskew As δs h0s hmonos c}

/-- **The chart map `μ_s ∘ τ` of the splitting `s`** (as in `t4g_nodeChartE_rel`, with the maps
named). -/
theorem t4p_chartTo_rel {s : Fin 3} {j : Fin N}
    {ξ : t4gOQ L hsq (c j) → (secSc As δs h0s hmonos) 0} {g : TO → ULift.{1} (t4gOQ L hsq (c j))}
    (hξ : ∀ p : t4gOQ L hsq (c j), p.1.1 ≠ 0 →
      torusPi L ∘ torusEta (ξ p) = nodeQ_u (c j).q Neck.stdCutoff p.1.1 (saQEta p))
    (hd : (saQPoly (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
      (c j).hG Neck.isCutoff_stdCutoff).IsScDiffeoOn (TP)
      (t4gTau L hsq As δs h0s hmonos c j ξ) g (t4gV L hsq c j)
      (t4gTau L hsq As δs h0s hmonos c j ξ '' t4gV L hsq c j))
    {μ ν : TO → TO} (hμ : (TP).IsScDiffeoOn (TP) μ ν univ univ)
    (hrel : ∀ (κ : torus4ΛStd) (x : (secSc As δs h0s hmonos) 0), ∃ x' : (secSc As δs h0s hmonos) 0,
      μ (κ, ULift.up (QuotientAddGroup.mk x)) =
        (t4gMsΛ s κ, ULift.up (QuotientAddGroup.mk x')) ∧
      ∀ y : S2, torusPi L (torusEta x' (t4gMob s κ y)) = torusPi L (torusEta x y)) :
    T4gChartTo (PN s j) (PS) (t4gVs L hsq hskew As δs h0s hmonos c s j)
      (μ ∘ t4gTau L hsq As δs h0s hmonos c j ξ) (g ∘ ν) := by
  set τ := t4gTau L hsq As δs h0s hmonos c j ξ with hτ
  have hτp : ∀ p : (PN s j).O, ∀ hp : p.down.1.1 ≠ 0,
      τ p = (⟨t4gLam p.down.1.1, t4gLam_mem hp (saQCore_half p.down)⟩,
        ULift.up (QuotientAddGroup.mk (ξ p.down))) := fun p hp => by
    rw [hτ]; unfold t4gTau; rw [dif_neg hp]
  have hμ' := hμ.restrict hd.isOpen_target (subset_univ _)
  have hc := hμ'.comp hd
  refine ⟨t4g_isScDiffeoOn_image hc, fun q hq => ?_, fun q z f => ?_⟩
  · have hq' : q.down.1.1 ≠ 0 := hq
    obtain ⟨x', hx', hy⟩ := hrel ⟨t4gLam q.down.1.1, t4gLam_mem hq' (saQCore_half q.down)⟩
      (ξ q.down)
    rw [t4g_node_eq_smooth_rel s q hq' (ξ q.down) (hξ q.down hq')]
    change Nonempty (StableMap.Iso _ ((PS).obj (μ (τ q))).1)
    rw [hτp q hq', hx']
    exact t4g_sm_rel_iso L hsq hskew s _ (ξ q.down) x' (nodeWeights 0) hy
  · obtain ⟨f⟩ := f
    exact t4g_ne_zero_of_iso_sm f

/-- **(v1) for `(Ψ_{s,j}, Ψ_sm)` on `t4pU ρ`**, `ρ < r`, from `T4gNodeSmSc` and
`T4gSmRel s`. -/
theorem t4p_seqV1 {s : Fin 3} {j : Fin N} (H0 : T4gNodeSmSc L hsq As δs h0s hmonos c j)
    (HR : T4gSmRel L As δs h0s hmonos s) {ρ : ℝ} (hρ : ρ < saQRad (E := E) (c j).q) :
    gwIsoPr_SeqV1 (PN s j) (PS) (t4pU L hsq c j ρ) := by
  obtain ⟨ξ, g, hξ, hd⟩ := H0
  obtain ⟨μ, ν, hμ, hrel⟩ := HR
  have Hc := t4p_chartTo_rel (s := s) (hskew := hskew) hξ hd hμ hrel
  set τ := t4gTau L hsq As δs h0s hmonos c j ξ
  intro e he z hz
  have hk : ∀ k, (e k).src ∈ t4gVs L hsq hskew As δs h0s hmonos c s j ∧
      (e k).tgt = μ (τ (e k).src) := fun k => by
    obtain ⟨f⟩ := t4g_iso_of_trans (e k)
    exact Hc.eq_tau f
  have hz' : Tendsto (fun k => τ (e k).src) atTop (𝓝 (ν z)) := by
    have h := (hμ.isScSmoothOn_inv.continuousOn.continuousAt
      (isOpen_univ.mem_nhds (mem_univ z))).tendsto.comp hz
    refine h.congr fun k => ?_
    change ν (e k).tgt = τ (e k).src
    rw [(hk k).2]
    exact hμ.left_inv _ (mem_univ _)
  obtain ⟨φ, hφ, p₀, hp₀, hconv⟩ := t4p_closed hξ hd hρ (fun k => (e k).src)
    (fun k => (hk k).1) he (ν z) hz'
  obtain ⟨f⟩ := Hc.iso p₀ hp₀
  exact ⟨φ, hφ, t4gTr p₀ _ f, hconv⟩

/-- **`T4gNodeProperZeroSm s j`** for every family of nodal charts, from `T4gNodeSmSc` for `j`
and the relabelling `T4gSmRel s`: `U = {|a| < a₁/2, ‖v‖ < (‖v_o‖ + r)/2}`. -/
theorem t4p_nodeProperZeroSm {s : Fin 3} {j : Fin N}
    (H0 : T4gNodeSmSc L hsq As δs h0s hmonos c j) (HR : T4gSmRel L As δs h0s hmonos s) :
    T4gNodeProperZeroSm L hsq hskew As δs h0s hmonos c s j := by
  intro o ho
  have hR : ‖o.down.1.2‖ < saQRad (E := E) (c j).q := o.down.2.2
  refine ⟨t4pU L hsq c j ((‖o.down.1.2‖ + saQRad (E := E) (c j).q) / 2),
    isOpen_t4pU L hsq c j _, ⟨?_, ?_⟩, t4p_seqV1 H0 HR (by linarith)⟩
  · change ‖o.down.1.1‖ < _
    rw [ho, norm_zero]
    exact half_pos (saA1_pos (c j).hG)
  · change ‖o.down.1.2‖ < _
    linarith

/-- The relabellings of the smooth chart for the three splittings. -/
theorem t4p_smRel_all (s : Fin 3) : T4gSmRel L As δs h0s hmonos s := by
  fin_cases s
  · exact t4gSmRel_zero L As δs h0s hmonos
  · exact t4gSmRel_one L As δs h0s hmonos
  · exact t4gSmRel_two' As δs h0s hmonos L

/-- **Properness near `a = 0` against the smooth chart, for all three splittings, from
`T4gNodeSmSc` alone.** -/
theorem t4p_nodeProperZeroSm_all (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos c j) :
    ∀ s j, T4gNodeProperZeroSm L hsq hskew As δs h0s hmonos c s j := fun s j =>
  t4p_nodeProperZeroSm (H0 j) (t4p_smRel_all s)

end Proper

end GWMemoir
