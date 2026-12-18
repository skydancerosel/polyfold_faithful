import GWMemoir.P1Prop2

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the smooth chart and the charts at `D₁₂₃` near `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22, for the family
`P1GData2` and the field `ends` of `P1G2Proper` (`GWMemoir.P1Glob2T3`) at the charts `T_j` at
`D₁₂₃`: no sequence of points of `T_j` whose objects are isomorphic to objects of the smooth chart
near a point `o` accumulates at a point over `a = 0`.

## Equicontinuity of the smooth chart near a point

* **`p1prop_sm_equi`**: for `(p, ξ)` near `(c₀, ξ₀)` the maps `M_p ∘ ex_id(ξ)` are equicontinuous:
  `M_p → M_{c₀}` uniformly on `S²` (`IsCompact.eventually_forall_of_forall_eventually`),
  `ex_id(ξ) → ex_id(ξ₀)` uniformly (`p1prop_smEx_dist`), and `M_{c₀} ∘ ex_id(ξ₀)` is uniformly
  continuous.

## The two stabilization points at `D₁₂₃`

An object of `T_j` (centre `c`) over `a ≠ 0` is `u_x` on the sphere model of `S_a` with the
marked points `W_T(a, κ) = Ψ_a(χ⁻¹(λ)), Ψ_a(-e₂), Ψ_a(χ⁻¹(λκ))` on the ghost; the stabilization
points `e₀`, `e₁` of the main sphere go to `e₀`, `-e₂`, where `u_x` takes the values `c₀`
(`η ∈ E_c` vanishes at `e₀`, `p1to_eta_zero`) and `c₁` (`p1prop_nstU_sig`):
`p1prop_nstU_e0`.

* `p1prop_mobInv_aut'`: `M_q⁻¹ ∘ Φ = M_p⁻¹` when `q = Φ ∘ p`;
* **`p1prop_mobInv_T`**: `M_{W_T(a, κ)}⁻¹(e₀)` and `M_{W_T(a, κ)}⁻¹(-e₂)` are `ε`-close for `|a|`
  small and `κ` near `κ*`.  After `M_{c(a)}⁻¹` and the scaling by `c(a)⁻¹` the triple is
  `W''(κ) = (χ⁻¹(1/λ), e₂, χ⁻¹(1/(λκ)))`, and the two points are `χ⁻¹(1/c(a))`,
  `χ⁻¹(i/c(a))`, both tending to `-e₂`.

## Bubbling and `ends`

* **`p1prop_T_near_zero`**: for every point `o` of the smooth chart there is an open `U ∋ o` such
  that every point `q` of `T_j` over `a = 0` has a neighbourhood whose objects are isomorphic to
  no object at a point of `U`: an isomorphism would give `c₀ = u(y₀)`, `c₁ = u(y₁)` for a map `u`
  of the smooth chart near `o` and points `y₀`, `y₁` arbitrarily close.
* `P1G2EndsGlT D j o`: the closure condition at the points of `T_j` over `a ≠ 0` off the overlap;
  **`p1prop_ends_T`**: `ends` at `o` for `T_j` from `P1G2EndsGlT`, for every `o`;
  `p1prop_endsGlT_of_ev`: `P1G2EndsGlT` at the points off the image of the evaluation.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Equicontinuity of the smooth chart -/

section Equi

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **`M_p → M_{c₀}` uniformly on `S²`** as `p → c₀`. -/
lemma p1prop_mob_unif (c₀ : p1Conf3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 c₀, ∀ z : S2, dist (p1Mob p z) (p1Mob c₀ z) < ε := by
  have hF : Continuous (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) := contMDiff_p1Mob.continuous
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := c₀)
    (P := fun p z => dist (p1Mob p z) (p1Mob c₀ z) < ε) fun y _ => by
      have h1 := Metric.tendsto_nhds.1 (hF.tendsto (c₀, y)) (ε / 2) (half_pos hε)
      have hG : Continuous (fun z : p1Conf3 × S2 => p1Mob c₀ z.2) :=
        (contMDiff_p1Mob_left c₀).continuous.comp continuous_snd
      have h2 := Metric.tendsto_nhds.1 (hG.tendsto (c₀, y)) (ε / 2) (half_pos hε)
      filter_upwards [h1, h2] with z hz1 hz2
      have := dist_triangle (p1Mob z.1 z.2) (p1Mob c₀ y) (p1Mob c₀ z.2)
      rw [dist_comm (p1Mob c₀ y)] at this
      linarith
  exact h.mono fun p hp z => hp z (mem_univ z)

/-- **Equicontinuity of the smooth chart near `(c₀, ξ₀)`**: there are `ρ, δ' > 0` such that
`|M_p ∘ ex_id(ξ)(y) − M_p ∘ ex_id(ξ)(y')| < ε` for `d(p, c₀) < ρ`, `|ξ − ξ₀| < ρ` and
`d(y, y') < δ'`. -/
theorem p1prop_sm_equi (c₀ : p1Conf3) (ξ₀ : (p1H0 hA δ h0 hmono) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∃ δ' > 0, ∀ (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0), dist p c₀ < ρ →
      ‖ξ - ξ₀‖ < ρ → ∀ y y' : S2, dist y y' < δ' →
        dist (p1SmU hA δ h0 hmono p ξ y) (p1SmU hA δ h0 hmono p ξ y') < ε := by
  have hε6 : 0 < ε / 6 := by positivity
  obtain ⟨ρ₁, hρ₁, hU⟩ := Metric.eventually_nhds_iff.1 (p1prop_mob_unif c₀ hε6)
  have huc : UniformContinuous (p1Mob c₀) :=
    CompactSpace.uniformContinuous_of_continuous (contMDiff_p1Mob_left c₀).continuous
  obtain ⟨η₂, hη₂, hM⟩ := Metric.uniformContinuous_iff.1 huc (ε / 6) hε6
  have huo : UniformContinuous (p1Mob c₀ ∘ p1SmEx (p1H0Sec hA δ h0 hmono ξ₀.1)) :=
    CompactSpace.uniformContinuous_of_continuous ((contMDiff_p1Mob_left c₀).continuous.comp
      (p1prop_smEx_continuous hA δ h0 hmono ξ₀))
  obtain ⟨δ', hδ', hO⟩ := Metric.uniformContinuous_iff.1 huo (ε / 6) hε6
  set K := p1IncK A
  have hK0 : 0 ≤ K := p1IncK_nonneg A
  refine ⟨min ρ₁ (η₂ / (K + 1)), lt_min hρ₁ (by positivity), δ', hδ', ?_⟩
  intro p ξ hp hξ y y' hy
  have hp1 : dist p c₀ < ρ₁ := hp.trans_le (min_le_left _ _)
  have hξ1 : ‖ξ - ξ₀‖ < η₂ / (K + 1) := hξ.trans_le (min_le_right _ _)
  have hex : ∀ z : S2, dist (p1SmEx (p1H0Sec hA δ h0 hmono ξ.1) z)
      (p1SmEx (p1H0Sec hA δ h0 hmono ξ₀.1) z) < η₂ := fun z => by
    refine (p1prop_smEx_dist hA δ h0 hmono ξ ξ₀ z).trans_lt ?_
    have hK1 : 0 < K + 1 := by linarith
    calc K * ‖ξ - ξ₀‖ ≤ (K + 1) * ‖ξ - ξ₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (K + 1) * (η₂ / (K + 1)) := mul_lt_mul_of_pos_left hξ1 hK1
      _ = η₂ := by field_simp
  set e := p1SmEx (p1H0Sec hA δ h0 hmono ξ.1)
  set e₀ := p1SmEx (p1H0Sec hA δ h0 hmono ξ₀.1)
  have h1 : dist (p1Mob p (e y)) (p1Mob c₀ (e y)) < ε / 6 := hU hp1 (e y)
  have h2 : dist (p1Mob c₀ (e y)) (p1Mob c₀ (e₀ y)) < ε / 6 := hM (hex y)
  have h3 : dist (p1Mob c₀ (e₀ y)) (p1Mob c₀ (e₀ y')) < ε / 6 := hO hy
  have h4 : dist (p1Mob c₀ (e₀ y')) (p1Mob c₀ (e y')) < ε / 6 := by
    rw [dist_comm]; exact hM (hex y')
  have h5 : dist (p1Mob c₀ (e y')) (p1Mob p (e y')) < ε / 6 := by
    rw [dist_comm]; exact hU hp1 (e y')
  change dist (p1Mob p (e y)) (p1Mob p (e y')) < ε
  have t1 := dist_triangle (p1Mob p (e y)) (p1Mob c₀ (e y)) (p1Mob p (e y'))
  have t2 := dist_triangle (p1Mob c₀ (e y)) (p1Mob c₀ (e₀ y)) (p1Mob p (e y'))
  have t3 := dist_triangle (p1Mob c₀ (e₀ y)) (p1Mob c₀ (e₀ y')) (p1Mob p (e y'))
  have t4 := dist_triangle (p1Mob c₀ (e₀ y')) (p1Mob c₀ (e y')) (p1Mob p (e y'))
  linarith

end Equi

/-! ## 2. The Möbius normalization at `D₁₂₃` -/

section MobT

/-- **`M_q⁻¹ ∘ Φ = M_p⁻¹`** when `qᵢ = Φ(pᵢ)`, `Φ` a holomorphic automorphism. -/
theorem p1prop_mobInv_aut' (p q : p1Conf3) (Φ : HolAutS2) (h : ∀ i, p1Pt q i = Φ.φ (p1Pt p i))
    (y : S2) : p1MobInv q (Φ.φ y) = p1MobInv p y := by
  have hU := p1Mob_unique q (p1MAutComp (p1MobAut p) Φ) fun i => by
    rw [h i]
    change Φ.φ (p1Mob p (pt i)) = Φ.φ (p1Pt p i)
    rw [p1Mob_eval]
  have e : p1Mob q (p1MobInv p y) = Φ.φ y := by
    rw [← hU]
    change Φ.φ (p1Mob p (p1MobInv p y)) = Φ.φ y
    rw [p1Mob_p1MobInv]
  rw [← e, p1MobInv_p1Mob]

lemma p1prop_mob_pt0 {c : ℂ} (hc1 : c ≠ 1) : nodeSa_mob c (pt 0) = pt 0 := by
  rw [nodeSa_mob_of (pt_ne_neg 0) (fun h => absurd (pt_injective h) (by decide)),
    nodeU_chart_pt0, nodeSa_M_one hc1, nodeSa_chi_symm_one]

lemma p1prop_chi_symm_ne {w : ℂ} (hw : w ≠ 0) : nodeU_chart.symm w ≠ pt 2 := by
  intro h
  apply hw
  rw [← nodeSa_chi_chi_symm w, h, ← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm]

/-- The three ghost coordinates `1/λ, 0, 1/(λκ)` read in `S²`. -/
def p1propGh (l κ : ℂ) : Fin 3 → S2 :=
  ![nodeU_chart.symm l⁻¹, pt 2, nodeU_chart.symm (l * κ)⁻¹]

lemma p1propGh_injective {l κ : ℂ} (h : P1TripLam l κ) : Injective (p1propGh l κ) := by
  have hl := p1tco_lam_ne_zero h
  have hκ0 : κ ≠ 0 := h.1
  have hκ1 : κ ≠ 1 := h.2.1
  have hlk : l * κ ≠ 0 := mul_ne_zero hl hκ0
  have h02 : nodeU_chart.symm l⁻¹ ≠ pt 2 := p1prop_chi_symm_ne (inv_ne_zero hl)
  have h12 : nodeU_chart.symm (l * κ)⁻¹ ≠ pt 2 := p1prop_chi_symm_ne (inv_ne_zero hlk)
  have h01 : nodeU_chart.symm l⁻¹ ≠ nodeU_chart.symm (l * κ)⁻¹ := by
    intro e
    have e' := nodeU_chart_symm_injective e
    apply hκ1
    have : l = l * κ := inv_injective e'
    exact (mul_left_cancel₀ hl (this.symm.trans (mul_one l).symm))
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p1propGh]

/-- **The normalized triple at `D₁₂₃`**: `W''(κ) = (χ⁻¹(1/λ), e₂, χ⁻¹(1/(λκ)))`. -/
def p1propWT (l κ : ℂ) (h : P1TripLam l κ) : p1Conf3 :=
  p1propConf (p1propGh l κ) (p1propGh_injective h)

/-- The marked points of the sphere model of the glued domain at `D₁₂₃`:
`Ψ_a(p, ghost) = M_{c(a)}(χ⁻¹(c(a) σ₁(p)))`. -/
lemma p1prop_tstW_pt {a l κ : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ)
    (i : Fin 3) :
    p1Pt (p1tstW a l κ ha0 ha h) i =
      nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeSa_c a * sig (p1tstGh l κ i))) := by
  rw [p1Pt_p1tstW, p1TripDomSaF_marked, p1TripDomSa_marked]
  change nodeSa_mob (nodeSa_c a) (nodeSa_Phi a (Sum.inl ⟨p1TripMarked l κ (p1TripLab i), _⟩)) = _
  congr 1
  change Sum.elim id (fun q => nodeU_chart.symm (nodeSa_c a * sig q))
    (p1TripMarked l κ (p1TripLab i)) = _
  rw [p1tstGh_lab]
  rfl

lemma p1prop_sig_gh {l κ : ℂ} (h : P1TripLam l κ) (i : Fin 3) :
    nodeU_chart.symm (sig (p1tstGh l κ i)) = p1propGh l κ i := by
  have hl := p1tco_lam_ne_zero h
  have hlk : l * κ ≠ 0 := mul_ne_zero hl h.1
  fin_cases i
  · change nodeU_chart.symm (sig (nodeU_chart.symm l)) = nodeU_chart.symm l⁻¹
    rw [sdlJ_sig_chi_symm hl]
  · change nodeU_chart.symm (sig (-pt 2)) = pt 2
    rw [nodeSa_sig_neg_pt2, nodeSa_chi_symm_zero]
  · change nodeU_chart.symm (sig (nodeU_chart.symm (l * κ))) = nodeU_chart.symm (l * κ)⁻¹
    rw [sdlJ_sig_chi_symm hlk]

/-- **The two stabilization points read through `W''`**: with `Φ = S_{1/c} ∘ M_c⁻¹`,
`M_{W_T}⁻¹(M_c y) = M_{W''}⁻¹(S_{1/c} y)`. -/
theorem p1prop_mobInv_tstW {a l κ : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ)
    (y : S2) :
    p1MobInv (p1tstW a l κ ha0 ha h) (nodeSa_mob (nodeSa_c a) y) =
      p1MobInv (p1propWT l κ h)
        (sdlJ_scale (nodeSa_c a)⁻¹ (inv_ne_zero (nodeSa_c_ne_zero a)) y) := by
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hcI := nodeSa_c_ne_I ha0 ha
  have hc0 := nodeSa_c_ne_zero a
  set Φ := p1MAutComp (p1cfMcAut hc1 hcI).symm (p1propScAut (nodeSa_c a)⁻¹ (inv_ne_zero hc0))
  have hΦ : ∀ z, Φ.φ (nodeSa_mob (nodeSa_c a) z) =
      sdlJ_scale (nodeSa_c a)⁻¹ (inv_ne_zero hc0) z := fun z => by
    change sdlJ_scale _ _ ((p1cfMcAut hc1 hcI).ψ (nodeSa_mob (nodeSa_c a) z)) = _
    rw [← p1cfMcAut_φ hc1 hcI, (p1cfMcAut hc1 hcI).left]
  have hpt : ∀ i, p1Pt (p1propWT l κ h) i = Φ.φ (p1Pt (p1tstW a l κ ha0 ha h) i) := fun i => by
    rw [p1prop_tstW_pt, hΦ, sdlJ_scale_chi, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul,
      p1prop_sig_gh h, p1propWT, p1Pt_p1propConf]
  rw [← hΦ y, p1prop_mobInv_aut' _ _ Φ hpt]

lemma p1prop_continuousAt_WT {l κ : ℂ} (h : P1TripLam l κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ κ' (h' : P1TripLam l κ'), ‖κ' - κ‖ < η →
      dist (p1propWT l κ' h') (p1propWT l κ h) < ε := by
  have hl := p1tco_lam_ne_zero h
  have hc : ContinuousAt (fun κ' : ℂ => nodeU_chart.symm (l * κ')⁻¹) κ := by
    refine (nodeU_chart.continuousOn_symm.continuousAt
      (Filter.univ_mem' fun z => mem_univ z)).comp ?_
    exact (continuousAt_const.mul continuousAt_id).inv₀ (mul_ne_zero hl h.1)
  obtain ⟨η, hη, hb⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨η, hη, fun κ' h' hκ => ?_⟩
  rw [Subtype.dist_eq]
  change dist (p1propGh l κ' 0, p1propGh l κ' 1, p1propGh l κ' 2)
    (p1propGh l κ 0, p1propGh l κ 1, p1propGh l κ 2) < ε
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [p1propGh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dist_self]
  refine max_lt hε (max_lt hε ?_)
  exact hb (by rwa [dist_eq_norm])

/-- **The two stabilization points at `D₁₂₃` are brought together as `a → 0`**: for `κ*` and
`ε > 0` there is `η > 0` such that `d(M_{W_T(a, κ)}⁻¹(e₀), M_{W_T(a, κ)}⁻¹(-e₂)) < ε` for
`0 < |a| < η` and `|κ − κ*| < η`. -/
theorem p1prop_mobInv_T {l κs : ℂ} (hs : P1TripLam l κs) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (a κ : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ), ‖a‖ < η →
      ‖κ - κs‖ < η →
        dist (p1MobInv (p1tstW a l κ ha0 ha h) (pt 0))
          (p1MobInv (p1tstW a l κ ha0 ha h) (-pt 2)) < ε := by
  have hF : ContinuousAt (fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) (p1propWT l κs hs, -pt 2) :=
    contMDiff_p1MobInv.continuous.continuousAt
  obtain ⟨η₁, hη₁, hball⟩ := Metric.continuousAt_iff.1 hF (ε / 2) (half_pos hε)
  obtain ⟨η₂, hη₂, hW⟩ := p1prop_continuousAt_WT hs hη₁
  -- `J(χ⁻¹ w) → -e₂` as `w → 0`
  have hJ : Continuous (fun z : ℂ => t4kJ 0 (nodeU_chart.symm z)) :=
    (t4kJ 0).continuous.comp (nodeU_chart.continuousOn_symm.comp_continuous continuous_id
      fun z => mem_univ z)
  have hJ0 : t4kJ 0 (nodeU_chart.symm 0) = -pt 2 := p1ts_J_zero 0
  have hc1 : Tendsto (fun a : ℂ => t4kJ 0 (nodeU_chart.symm (nodeSa_c a))) (𝓝[≠] 0)
      (𝓝 (-pt 2)) := by
    have := (hJ.tendsto 0).comp p1cm_tendsto_c
    rwa [hJ0] at this
  have hcI : Tendsto (fun a : ℂ => t4kJ 0 (nodeU_chart.symm (-Complex.I * nodeSa_c a)))
      (𝓝[≠] 0) (𝓝 (-pt 2)) := by
    have h0 : Tendsto (fun a : ℂ => -Complex.I * nodeSa_c a) (𝓝[≠] 0) (𝓝 0) := by
      have := (tendsto_const_nhds (x := -Complex.I)).mul p1cm_tendsto_c
      rwa [mul_zero] at this
    have := (hJ.tendsto 0).comp h0
    rwa [hJ0] at this
  obtain ⟨a₁, ha₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 hc1 η₁ hη₁
  obtain ⟨a₂, ha₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.1 hcI η₁ hη₁
  refine ⟨min η₂ (min a₁ a₂), lt_min hη₂ (lt_min ha₁ ha₂), ?_⟩
  intro a κ ha0 ha h haη hκ
  have hc0 := nodeSa_c_ne_zero a
  have hc1' := nodeSa_c_ne_one ha0 ha
  have hdW : dist (p1propWT l κ h) (p1propWT l κs hs) < η₁ :=
    hW κ h (hκ.trans_le (min_le_left _ _))
  have ha1 : ‖a‖ < a₁ := haη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ha2 : ‖a‖ < a₂ := haη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hy0 := h1 (mem_compl_singleton_iff.2 ha0) (by rwa [dist_zero_right])
  have hy1 := h2 (mem_compl_singleton_iff.2 ha0) (by rwa [dist_zero_right])
  rw [p1ts_J_chi hc0] at hy0
  rw [p1ts_J_chi (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hc0)] at hy1
  -- the two points after the normalization
  have e0 : p1MobInv (p1tstW a l κ ha0 ha h) (pt 0) =
      p1MobInv (p1propWT l κ h) (nodeU_chart.symm (1 / nodeSa_c a)) := by
    rw [← p1prop_mob_pt0 hc1', p1prop_mobInv_tstW, ← nodeSa_chi_symm_one, sdlJ_scale_chi,
      mul_one, one_div]
  have e1 : p1MobInv (p1tstW a l κ ha0 ha h) (-pt 2) =
      p1MobInv (p1propWT l κ h) (nodeU_chart.symm (1 / (-Complex.I * nodeSa_c a))) := by
    rw [← nodeSa_mob_pt1 (c := nodeSa_c a), p1prop_mobInv_tstW, ← nodeSa_chi_symm_I,
      sdlJ_scale_chi]
    congr 2
    field_simp
    exact Complex.I_sq
  rw [e0, e1]
  have d0 := hball (x := (p1propWT l κ h, nodeU_chart.symm (1 / nodeSa_c a)))
    (by rw [Prod.dist_eq]; exact max_lt hdW hy0)
  have d1 := hball (x := (p1propWT l κ h, nodeU_chart.symm (1 / (-Complex.I * nodeSa_c a))))
    (by rw [Prod.dist_eq]; exact max_lt hdW hy1)
  simp only at d0 d1
  have := dist_triangle (p1MobInv (p1propWT l κ h) (nodeU_chart.symm (1 / nodeSa_c a)))
    (p1MobInv (p1propWT l κs hs) (-pt 2))
    (p1MobInv (p1propWT l κ h) (nodeU_chart.symm (1 / (-Complex.I * nodeSa_c a))))
  rw [dist_comm (p1MobInv (p1propWT l κs hs) (-pt 2))] at this
  linarith

end MobT

/-! ## 3. The stabilization point `e₀` -/

section E0

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **The object over `a ≠ 0` at `e₀`** when `η(e₀) = 0` on the main sphere: `u_x(e₀) = c₀`. -/
theorem p1prop_nstU_e0 (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    (hη : p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl (pt 0)) = 0) :
    p1nstU c β x (pt 0) = p1Pt c 0 := by
  have ha := p1nst_half hA δ h0 hmono hD hG hσ hδ0 hβ x
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hmi : nodeSa_mobInv (nodeSa_c x.1.1) (pt 0) = pt 0 := by
    conv_lhs => rw [← p1prop_mob_pt0 hc1]
    exact nodeSa_mobInv_mob hc1 (nodeSa_c_ne_I ha0 ha) _
  have hb : nodeSec_b β (glLength x.1.1) (nodeU_chart (pt 0)) = 1 := by
    rw [nodeU_chart_pt0]
    refine nodeSec_b_eq_one hβ one_ne_zero ?_
    have hR := Neck.two_le_glLength ha0 ha
    rw [norm_one]
    exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  change p1Mob c (p1NGl β x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2))
    (nodeSa_mobInv (nodeSa_c x.1.1) (pt 0))) = p1Pt c 0
  rw [hmi, p1NGl_of_one _ hb]
  change p1Mob c (p1NLoc.ex ⟨p1NFold (Sum.inl (pt 0)), p1NEta hA δ h0 hmono hD x.1.2
    (Sum.inl (pt 0))⟩) = p1Pt c 0
  rw [hη]
  change p1Mob c (p1NLoc.ex ⟨pt 0, 0⟩) = p1Pt c 0
  rw [p1NLoc.ex_zero, p1Mob_eval]

end E0

/-! ## 4. Bubbling at the charts `T_j` -/

section Family

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The gluing parameter `a` of a point of `T_j`. -/
abbrev p1propTa (j : Fin nT) (q : (p1g2Psi D (.T j)).O) : ℂ := q.down.1.1.2 p1nbJ

/-- The parameter `λ = κ − κ₀` of a point of `T_j`. -/
abbrev p1propTl (j : Fin nT) (q : (p1g2Psi D (.T j)).O) : ℂ := q.down.1.1.1

lemma p1prop_continuous_Tv (j : Fin nT) :
    Continuous (fun q : (p1g2Psi D (.T j)).O => q.down.1) :=
  continuous_subtype_val.comp continuous_uliftDown

lemma p1prop_continuous_Ta (j : Fin nT) : Continuous (p1propTa D j) :=
  (continuous_apply p1nbJ).comp (continuous_snd.comp (continuous_fst.comp
    (p1prop_continuous_Tv D j)))

lemma p1prop_continuous_Tl (j : Fin nT) : Continuous (p1propTl D j) :=
  continuous_fst.comp (continuous_fst.comp (p1prop_continuous_Tv D j))

/-- **An isomorphism with an object of the smooth chart over `a ≠ 0` at `D₁₂₃`**: the map of
the smooth object takes the values `c₀`, `c₁` at `M_{W_T}⁻¹(e₀)`, `M_{W_T}⁻¹(-e₂)`. -/
theorem p1prop_T_iso_sig (j : Fin nT) (p : (p1g2Psi D .sm).O) (q : (p1g2Psi D (.T j)).O)
    (f : StableMap.Iso ((p1g2Psi D .sm).obj p).1 ((p1g2Psi D (.T j)).obj q).1)
    (ha0 : p1propTa D j q ≠ 0) :
    p1SmU D.hAs D.δs D.h0s D.hmonos p.1 p.2.down.1
        (p1MobInv (p1tstWx (p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
          (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
          (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
          (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) q)
          (p1tstX q) ha0) (pt 0)) = p1Pt (D.cT j) 0 ∧
    p1SmU D.hAs D.δs D.h0s D.hmonos p.1 p.2.down.1
        (p1MobInv (p1tstWx (p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
          (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
          (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
          (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) q)
          (p1tstX q) ha0) (-pt 2)) = p1Pt (D.cT j) 1 := by
  have hiff := p1tst_iso_iff_ne (hAs := D.hAs) (p1tstK_lam (hΛ := D.hΛT j) (C := D.CT)
    (hle := D.hle) (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
    (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
    (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) q) (D.hRT j)
    (p1tstX q) ha0 p.1 p.2.down.1 (p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le p.2.down)
  have hu := hiff.1 ⟨f.symm⟩
  refine ⟨?_, ?_⟩
  · rw [hu, p1Mob_p1MobInv]
    exact p1prop_nstU_e0 (p1tstX q) ha0 (p1to_eta_zero D.CT D.hle D.hE _)
  · rw [hu, p1Mob_p1MobInv]
    exact p1prop_nstU_sig (p1tstX q) ha0

/-- **Bubbling at `T_j`**: every point `o` of the smooth chart has an open neighbourhood `U`
such that every point `q` of `T_j` over `a = 0` has a neighbourhood whose objects are isomorphic
to no object at a point of `U`. -/
theorem p1prop_T_near_zero (j : Fin nT) (o : (p1g2Psi D .sm).O) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧ ∀ q : (p1g2Psi D (.T j)).O,
      p1propTa D j q = 0 → ∀ᶠ q' in 𝓝 q, ∀ p ∈ U,
        IsEmpty (StableMap.Iso ((p1g2Psi D .sm).obj p).1 ((p1g2Psi D (.T j)).obj q').1) := by
  set c := D.cT j
  have hg0 : 0 < dist (p1Pt c 0) (p1Pt c 1) :=
    dist_pos.2 fun e => absurd (p1Pt_injective c e) (by decide)
  obtain ⟨ρ, hρ, δ', hδ', hequi⟩ := p1prop_sm_equi D.hAs D.δs D.h0s D.hmonos o.1 o.2.down.1 hg0
  refine ⟨{p | dist p.1 o.1 < ρ ∧ ‖p.2.down.1 - o.2.down.1‖ < ρ}, ?_, ?_, ?_⟩
  · exact (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      (isOpen_lt ((p1prop_continuous_xi D).sub continuous_const).norm continuous_const)
  · refine ⟨?_, ?_⟩
    · rw [dist_self]; exact hρ
    · rw [sub_self, norm_zero]; exact hρ
  intro q _
  have hs := p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
    (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
    (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
    (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) q
  obtain ⟨η, hη, hW⟩ := p1prop_mobInv_T hs hδ'
  have hN : {q' : (p1g2Psi D (.T j)).O | ‖p1propTa D j q'‖ < η ∧
      ‖p1propTl D j q' - p1propTl D j q‖ < η} ∈ 𝓝 q := by
    refine IsOpen.mem_nhds ((isOpen_lt (p1prop_continuous_Ta D j).norm continuous_const).inter
      (isOpen_lt ((p1prop_continuous_Tl D j).sub continuous_const).norm continuous_const)) ⟨?_, ?_⟩
    · rw [‹p1propTa D j q = 0›, norm_zero]; exact hη
    · rw [sub_self, norm_zero]; exact hη
  filter_upwards [hN] with q' ⟨hqa, hql⟩ p ⟨hp1, hp2⟩
  refine ⟨fun f => ?_⟩
  by_cases ha0 : p1propTa D j q' = 0
  · exact (p1tst_isEmpty_zero (p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
      (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
      (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
      (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) q') (D.hRT j)
      (p1tstX q') ha0 (p1nst_sm_nodes (hAs := D.hAs) p.1 p.2.down.1
        (p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le p.2.down) _)).false f.symm
  obtain ⟨e0, e1⟩ := p1prop_T_iso_sig D j p q' f ha0
  have hd := hW (p1propTa D j q') (D.κT j + p1propTl D j q') ha0 (p1to_half (p1tstX q'))
    (p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
      (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
      (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
      (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) q') hqa
    (by simpa using hql)
  have h := hequi p.1 p.2.down.1 hp1 hp2 _ _ hd
  exact lt_irrefl _ (lt_of_eq_of_lt (congrArg₂ dist e0.symm e1.symm) h)

/-- **The closure condition of `ends` at the glued points of `T_j` off the overlap.** -/
def P1G2EndsGlT (j : Fin nT) (o : (p1g2Psi D .sm).O) : Prop :=
  ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧ ∀ q : (p1g2Psi D (.T j)).O,
    p1propTa D j q ≠ 0 → q ∉ p1g2V D (.T j) →
      ∀ᶠ q' in 𝓝 q, ∀ p ∈ U, IsEmpty (StableMap.Iso ((p1g2Psi D .sm).obj p).1
        ((p1g2Psi D (.T j)).obj q').1)

/-- **`ends` at `T_j` from the glued part**, at every point `o` of the smooth chart. -/
theorem p1prop_ends_T (j : Fin nT) (o : (p1g2Psi D .sm).O) (hgl : P1G2EndsGlT D j o) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D (.T j)) U := by
  obtain ⟨U₁, hU₁, hoU₁, hZ⟩ := p1prop_T_near_zero D j o
  obtain ⟨U₂, hU₂, hoU₂, hG⟩ := hgl
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hoU₁, hoU₂⟩, fun q _ hE => ?_⟩
  by_cases ha0 : p1propTa D j q = 0
  · filter_upwards [hZ q ha0] with q' h p hp
    exact h p hp.1
  · have hV : q ∉ p1g2V D (.T j) := by
      rintro ⟨z, ⟨f⟩⟩
      exact (hE z).false f.symm
    filter_upwards [hG q ha0 hV] with q' h p hp
    exact h p hp.2

/-- **`P1G2EndsGlT` holds at the points off the image of the evaluation of `T_j`.** -/
theorem p1prop_endsGlT_of_ev (j : Fin nT) (o : (p1g2Psi D .sm).O) {i : Fin 3}
    (hi : D.εT < dist (p1Pt o.1 i) (p1Mob (D.cT j) (pt 2))) : P1G2EndsGlT D j o := by
  have hE : ∀ p : (p1g2Psi D .sm).O, D.εT < dist (p1Pt p.1 i) (p1Mob (D.cT j) (pt 2)) →
      ∀ x, IsEmpty (StableMap.Iso ((p1g2Psi D .sm).obj p).1 ((p1g2Psi D (.T j)).obj x).1) :=
    fun p hp x => ⟨fun f => by
      have h := p1prop_T_ev D j x i
      rw [p1es_iso_marked f, p1prop_sm_ev] at h
      linarith⟩
  exact ⟨_, isOpen_lt continuous_const ((p1prop_continuous_pt D i).dist continuous_const), hi,
    fun _ _ _ => Eventually.of_forall fun q' p hp => hE p hp q'⟩

end Family

end GWMemoir
