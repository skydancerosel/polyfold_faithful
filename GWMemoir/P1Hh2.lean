import GWMemoir.P1Hh1

/-!
# The charts at a twisted centre on the chain of three spheres: the area

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.  The middle
sphere of the chain has two nodal points, at which the values of the centre may differ.

* `p1hh_exists_C1_near`: a continuous map of class `C¹` off a finite set is a uniform limit of maps
  of class `C¹`;
* `p1hh_exists_shrink`: an automorphism of `S²` which maps a given finite set close to `e₂`;
* **`p1hh_area_near`**: two maps at distance `< 1` on a component have the same area on it, the
  first with the regularity of a stable map, the second of class `C¹`; no condition on the values
  at the nodal points;
* **`p1hh_area_cut`**: the area of a glued map `y ↦ M_{C(y)}(⊕_a W (y))` for a map `W` which is
  constant near the node on the first and on the whole second sphere;
* `p1hh_area_v`: the area on a component of the chain is the area of the restriction.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. Approximation by maps of class `C¹` -/

section Approx

/-- The arc from `a` to `b` stays close to `a`. -/
lemma p1hh_dist_N {a b : S2} (h : a ≠ -b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist a (p1zfN a b t) ≤ 2 * dist a b := by
  have hne := p1zf_ne_zero h ht
  set v : E3 := (1 - t) • (a : E3) + t • (b : E3) with hv
  have h1 : ‖v - (a : E3)‖ ≤ dist a b := by
    have e : v - (a : E3) = t • ((b : E3) - (a : E3)) := by
      rw [hv, sub_smul, one_smul, smul_sub]; abel
    rw [e, norm_smul, Real.norm_of_nonneg ht.1, Subtype.dist_eq, dist_comm, dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have h2 : ‖‖v‖⁻¹ • v - v‖ ≤ ‖v - (a : E3)‖ := by
    have hpos := norm_pos_iff.2 hne
    have e : ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v := by rw [sub_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs]
    have e2 : |‖v‖⁻¹ - 1| * ‖v‖ = |1 - ‖v‖| := by
      rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul, one_mul,
        inv_mul_cancel₀ hpos.ne']
    rw [e2]
    have h3 := abs_norm_sub_norm_le (a : E3) v
    rw [norm_eq_of_mem_sphere, norm_sub_rev] at h3
    exact h3
  rw [Subtype.dist_eq, dist_comm, dist_eq_norm, p1zfN, ncM_retr_coe hne]
  calc ‖‖v‖⁻¹ • v - (a : E3)‖ = ‖(‖v‖⁻¹ • v - v) + (v - (a : E3))‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

lemma p1hh_ne_neg {a b : S2} (h : dist a b < 1) : a ≠ -b := fun e => by
  have h1 : dist (b : E3) (-(b : E3)) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_eq_of_mem_sphere]; norm_num
  rw [e, dist_comm, Subtype.dist_eq, coe_neg_sphere, h1] at h
  linarith

variable {m : ℕ} (X : NodalSurface m)

/-- **A continuous map of class `C¹` off a finite set is close to a map of class `C¹`.** -/
theorem p1hh_exists_C1_near (P : Finset X.S) : ∀ {w : X.S → S2}, Continuous w →
    (∀ y ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w y) → ∀ {η : ℝ}, 0 < η →
      ∃ v : X.S → S2, (∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v y) ∧ ∀ y, dist (w y) (v y) < η := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro w _ h1 η hη
    exact ⟨w, fun y => h1 y (Finset.notMem_empty y), fun y => by rw [dist_self]; exact hη⟩
  | insert p P hp ih =>
    intro w hw h1 η hη
    set r := min (η / 8) (1 / 2) with hr
    have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
    set U : Set X.S := {y | dist (w y) (w p) < r} ∩ (P : Set X.S)ᶜ with hU
    have hUo : IsOpen U := (isOpen_lt (hw.dist continuous_const) continuous_const).inter
      P.finite_toSet.isClosed.isOpen_compl
    have hpU : p ∈ U := ⟨by change dist (w p) (w p) < r; rw [dist_self]; exact hr0, hp⟩
    obtain ⟨θ, hθ, hθ1, hθU, hθ01⟩ := p1na_exists_cutoff X (K := {p}) isClosed_singleton hUo
      (singleton_subset_iff.2 hpU)
    set w₁ : X.S → S2 := fun y => p1zfN (w y) (w p) (θ y) with hw₁
    have hz : ∀ y ∉ tsupport θ, w₁ =ᶠ[𝓝 y] w := fun y hy => by
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hy] with z hz
      simp only [hw₁]
      rw [image_eq_zero_of_notMem_tsupport hz, p1zfN_zero]
    have hclose : ∀ y, dist (w y) (w₁ y) < η / 2 := fun y => by
      by_cases hy : y ∈ tsupport θ
      · have h2 : dist (w y) (w p) < r := (hθU hy).1
        have h3 := p1hh_dist_N (p1hh_ne_neg (h2.trans ((min_le_right _ _).trans_lt (by norm_num))))
          (hθ01 y)
        have h4 : r ≤ η / 8 := min_le_left _ _
        change dist (w y) (p1zfN (w y) (w p) (θ y)) < _
        linarith
      · rw [(hz y hy).self_of_nhds, dist_self]; linarith
    have hs : ∀ y ∈ tsupport θ, y ≠ p → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w₁ y := fun y hy hyp => by
      have h2 : dist (w y) (w p) < r := (hθU hy).1
      refine p1zfN_contMDiffAt X (h1 y ?_) contMDiffAt_const ((hθ.of_le (by simp)).contMDiffAt)
        (hθ01 y) (p1hh_ne_neg (h2.trans ((min_le_right _ _).trans_lt (by norm_num))))
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hyp h
      · exact (hθU hy).2 h
    have hsp : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w₁ p := by
      refine (contMDiffAt_const (c := w p)).congr_of_eventuallyEq ?_
      filter_upwards [hθ1 p rfl] with z hz
      simp only [hw₁]
      rw [hz, p1zfN_one]
    have hoff : ∀ y ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w₁ y := fun y hy => by
      by_cases hyp : y = p
      · rw [hyp]; exact hsp
      · by_cases hyθ : y ∈ tsupport θ
        · exact hs y hyθ hyp
        · exact (h1 y fun h => (Finset.mem_insert.1 h).elim hyp hy).congr_of_eventuallyEq (hz y hyθ)
    have hc : Continuous w₁ := continuous_iff_continuousAt.2 fun y => by
      by_cases hyθ : y ∈ tsupport θ
      · exact (hoff y fun h => (hθU hyθ).2 h).continuousAt
      · exact hw.continuousAt.congr (hz y hyθ).symm
    obtain ⟨v, hv, hvw⟩ := ih hc hoff (half_pos hη)
    exact ⟨v, hv, fun y => (dist_triangle _ (w₁ y) _).trans_lt (by
      linarith [hclose y, hvw y])⟩

/-- **A finite set can be moved close to `e₂`** by a holomorphic automorphism of `S²`. -/
theorem p1hh_exists_shrink (P : Finset S2) {t : ℝ} (ht : 0 < t) :
    ∃ M : HolAutS2, ∀ x ∈ P, dist (M.φ x) (pt 2) < t := by
  have hinf : Infinite S2 := by
    have h1 : Injective (fun w : ℂ => nodeU_chart.symm w) := fun w w' h => by
      have := congrArg (fun y => nodeU_chart y) h
      simpa only [nodeSa_chi_chi_symm] using this
    exact Infinite.of_injective _ h1
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset P
  obtain ⟨c, -, hc⟩ := p1hd_exists_rot (pt 2) q
  set a : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with ha
  have ha0 : ∀ n, a n ≠ 0 := fun n => by
    rw [ha]; exact Complex.ofReal_ne_zero.2 (by positivity)
  have hat : Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Complex.ofReal_zero] at this
    exact this.mono_left Nat.hyperfilter_le_atTop
  have h1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ x ∈ P, dist (p1cgTheta (a n) (p1MobInv c x)) (pt 2) < t := by
    refine (Finset.eventually_all P).2 fun x hx => ?_
    have hne : p1MobInv c x ≠ pt 2 := fun h => hq (by
      rw [← hc, ← h, p1Mob_p1MobInv]; exact hx)
    exact (p1pq_Theta_sep ha0 hat tendsto_const_nhds hne).eventually (ball_mem_nhds _ ht)
  obtain ⟨n, hn⟩ := h1.exists
  exact ⟨p1MAutComp (p1MobAut c).symm (p1pqThAut (a n)), hn⟩

end Approx

/-! ## 2. Comparison of areas -/

section Near

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {δ : ℝ}

/-- **Two maps which are close have the same area**, the first with the regularity of a stable
map, the second of class `C¹`. -/
theorem p1hh_area_near (hu : P1jcReg X 3 δ u) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    {h : X.S → S2} (x : X.S) (hh : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 h y)
    (hd : ∀ y ∈ connectedComponent x, dist (u y) (h y) < 1) :
    X.area omS2 u x = X.area omS2 h x := by
  classical
  -- the distance to `h` on the component is at most `1 - 2 η`
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun y => (hh y).continuousAt
  have hCc : IsCompact (connectedComponent x) := isClosed_connectedComponent.isCompact
  obtain ⟨y₀, hy₀, hmax⟩ := hCc.exists_isMaxOn ⟨x, mem_connectedComponent⟩
    (hu.continuous.dist hhc).continuousOn
  set η₀ := 1 - dist (u y₀) (h y₀) with hη₀
  have hη₀0 : 0 < η₀ := by linarith [hd y₀ hy₀]
  have hfin := X.finite_nodalPts
  set N := hfin.toFinset with hN
  have hNm : ∀ p, p ∈ N ↔ p ∈ X.nodalPts := fun p => hfin.mem_toFinset
  -- the values at the nodal points are moved into one hemisphere
  obtain ⟨M, hM⟩ := p1hh_exists_shrink (N.image u) (t := 1 / 2) (by norm_num)
  have hMu : UniformContinuous M.φ :=
    CompactSpace.uniformContinuous_of_continuous M.smooth_φ.continuous
  obtain ⟨η₁, hη₁, hM1⟩ := Metric.uniformContinuous_iff.1 hMu (1 / 2) (by norm_num)
  obtain ⟨v, hv, huv⟩ := p1hh_exists_C1_near X N hu.continuous
    (fun y hy => p1hc_reg_C1 le_rfl hu y fun h' => hy ((hNm y).2 h')) (lt_min hη₀0 hη₁)
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun y => (hv y).continuousAt
  have hinn : ∀ a : S2, dist a (pt 2) < 1 → 0 < inner ℝ ((pt 2 : S2) : E3) (a : E3) := fun a ha => by
    have h2 := norm_sub_sq_real (a : E3) ((pt 2 : S2) : E3)
    rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, real_inner_comm] at h2
    rw [Subtype.dist_eq, dist_eq_norm] at ha
    have h3 := norm_nonneg ((a : E3) - ((pt 2 : S2) : E3))
    nlinarith
  have hleft : ∀ f : X.S → S2, (fun z => M.ψ (M.φ (f z))) = f := fun f => funext fun z => M.left _
  have hfin' : (X.nodalPts ∩ connectedComponent x).Finite := hfin.subset inter_subset_left
  have hPm : ∀ p, p ∈ hfin'.toFinset ↔ p ∈ X.nodalPts ∩ connectedComponent x :=
    fun p => hfin'.mem_toFinset
  have e1 : X.area omS2 u x = X.area omS2 v x := by
    have := p1zf_area_comp_eq (X := X) (M := M.ψ) M.smooth_ψ
      (Function.LeftInverse.injective M.right) (w := fun z => M.φ (u z)) (h := fun z => M.φ (v z)) x
      (M.smooth_φ.continuous.comp hu.continuous) (M.smooth_φ.continuous.comp hvc)
      (P := hfin'.toFinset) (fun p hp => ((hPm p).1 hp).2)
      (fun y hy hyP => ((M.smooth_φ.of_le (by simp)).contMDiffAt).comp y
        (p1hc_reg_C1 le_rfl hu y fun h' => hyP ((hPm y).2 ⟨h', hy⟩)))
      (fun p hp q hq => by
        rw [M.left] at hq
        have h2 := p1hf_decay hu hδ hδ' ((hPm p).1 hp).1 q hq
        have e3 : (fun z => extChartAt 𝓘(ℝ, E2) q (M.ψ (M.φ (u z)))) =
            fun z => extChartAt 𝓘(ℝ, E2) q (u z) := funext fun z => by rw [M.left]
        rwa [e3])
      (fun y _ => ((M.smooth_φ.of_le (by simp)).contMDiffAt).comp y (hv y))
      (fun y _ => p1hh_ne_neg ((hM1 ((huv y).trans_le (min_le_right _ _))).trans (by norm_num)))
      (n := ((pt 2 : S2) : E3)) (ne_zero_of_mem_unit_sphere _)
      (fun p hp => by
        have h2 := hM (u p) (Finset.mem_image_of_mem u ((hNm p).2 ((hPm p).1 hp).1))
        have h3 := hM1 ((huv p).trans_le (min_le_right _ _))
        refine ⟨hinn _ (h2.trans (by norm_num)), hinn _ ?_⟩
        rw [dist_comm] at h3
        exact (dist_triangle _ (M.φ (u p)) _).trans_lt (by linarith))
    rwa [hleft u, hleft v] at this
  rw [e1]
  refine p1zf_area_comp_eq_C1 (X := X) (M := id) contMDiff_id injective_id (w := v) (h := h) x
    (fun y _ => hv y) (fun y _ => hh y) fun y hy => p1hh_ne_neg ?_
  have h2 : dist (u y) (h y) ≤ dist (u y₀) (h y₀) := hmax hy
  have h3 := (huv y).trans_le (min_le_left _ _)
  rw [dist_comm] at h3
  exact (dist_triangle _ (u y) _).trans_lt (by linarith)

end Near

/-! ## 3. The area of a glued map which is constant near the node -/

section Cut

local notation "𝕊" => p1jcSph jStd

variable {T : P1hdTw twoSpheres} {ρ : ℝ} {a : ℂ} {β : ℝ → ℝ} {W : twoSpheres.S → S2}

/-- The twist applied to a map which is `e₂` on the discs at the node is constant there; this
gives the three regions of the glued map. -/
lemma p1hh_cut_regions (hβ : IsCutoff β) (hT : P1hfFlat T ρ)
    (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ)
    (hW : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ ρ → W (Sum.inl y) = pt 2)
    (hW2 : ∀ z : S2, W (Sum.inr z) = pt 2) :
    (∀ y : S2, y = -pt 2 ∨ ρ < ‖nodeU_chart y‖ → p1hfGl T β a W y = T.act W (Sum.inl y)) ∧
    (∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ ρ →
      p1hfGl T β a W y = T.act W (Sum.inr (p1cgTheta a y))) ∧
    (∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ ρ →
      T.act W (Sum.inl y) = p1Mob (T.c (Sum.inl (pt 2))) (pt 2)) ∧
    ∀ y : S2, y = -pt 2 ∨ ‖nodeSa_c a‖ / ρ ≤ ‖nodeU_chart y‖ →
      T.act W (Sum.inr (p1cgTheta a y)) = p1Mob (T.c (Sum.inl (pt 2))) (pt 2) := by
  have hc0 := p1hh_norm_c_pos a
  refine ⟨fun y hy => ?_, fun y hy hy' => ?_, fun y hy hy' => ?_, fun y hy => ?_⟩
  · change p1Mob (p1hfC T a y) (p1NGl β a W y) = _
    rw [p1hfC_main hT hρ (hy.imp id fun h => ((p1hf_c_div_lt hρ).trans h).le),
      p1cg_gl_far hβ a W (hy.imp id fun h => hρ.trans h.le)]
    rfl
  · change p1Mob (p1hfC T a y) (p1NGl β a W y) = p1Mob _ (W (Sum.inr _))
    rw [p1hfC_ghost hT hy hy', p1cg_gl_eq_pt2 β a hy (hW y hy hy') (hW2 _), hW2]
  · change p1Mob (T.c (Sum.inl y)) (W (Sum.inl y)) = _
    rw [hT.main y hy hy', hW y hy hy']
  · change p1Mob (T.c (Sum.inr _)) (W (Sum.inr _)) = _
    have h3 : p1cgTheta a y ≠ -pt 2 ∧ ‖nodeU_chart (p1cgTheta a y)‖ ≤ ρ := by
      by_cases hy1 : y = -pt 2
      · have e : p1cgTheta a y = pt 2 := by
          rw [hy1, p1cgTheta, gwIso_R_neg_pt2]; exact p1cgSc_pt2 a
        rw [e]
        exact ⟨pt_ne_neg 2, by
          rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, norm_zero]; exact hT.pos.le⟩
      · have h4 := hy.resolve_left hy1
        have hpos : 0 < ‖nodeU_chart y‖ := lt_of_lt_of_le (div_pos hc0 hT.pos) h4
        have h0 := norm_pos_iff.1 hpos
        refine ⟨p1hf_theta_ne h0 hy1, ?_⟩
        rw [p1hf_norm_theta h0 hy1, div_le_iff₀ hpos]
        rwa [div_le_iff₀ hT.pos, mul_comm] at h4
    rw [hT.ghost _ h3.1 h3.2, hW2]

/-- **The glued map is of class `C¹`**, if the twisted map is. -/
theorem p1hh_cut_C1 (hβ : IsCutoff β) (hT : P1hfFlat T ρ)
    (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ)
    (hW : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ ρ → W (Sum.inl y) = pt 2)
    (hW2 : ∀ z : S2, W (Sum.inr z) = pt 2)
    (hc : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (T.act W) y) (y : S2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1hfGl T β a W) y := by
  obtain ⟨h1, h2, h3, h4⟩ := p1hh_cut_regions hβ hT hρ hW hW2
  have hl : ∀ z : S2, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z => T.act W (Sum.inl z)) z :=
    fun z => contMDiffAt_inl_iff.1 (hc (Sum.inl z))
  have hr : ∀ z : S2, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z => T.act W (Sum.inr z)) z :=
    fun z => contMDiffAt_inr_iff.1 (hc (Sum.inr z))
  by_cases h : y = -pt 2 ∨ ‖nodeSa_c a‖ / ρ < ‖nodeU_chart y‖
  · refine (hl y).congr_of_eventuallyEq ?_
    filter_upwards [(p1hf_isOpen_far _).mem_nhds h] with z hz
    by_cases hz' : z = -pt 2 ∨ ρ < ‖nodeU_chart z‖
    · exact h1 z hz'
    · have hz1 : z ≠ -pt 2 := fun e => hz' (Or.inl e)
      have hz2 : ‖nodeU_chart z‖ ≤ ρ := not_lt.1 fun e => hz' (Or.inr e)
      rw [h2 z hz1 hz2, h3 z hz1 hz2, h4 z (hz.imp id le_of_lt)]
  · have hy : y ≠ -pt 2 := fun e => h (Or.inl e)
    have h' : ‖nodeU_chart y‖ < ρ :=
      (not_lt.1 fun e => h (Or.inr e)).trans_lt (p1hf_c_div_lt hρ)
    have h5 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z => T.act W (Sum.inr (p1cgTheta a z))) y :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun z : S2 => T.act W (Sum.inr z : S22))
        (f := p1cgTheta a) y (hr _) ((p1hf_theta_smooth a y).of_le (by simp))
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [(p1hf_isOpen_disc ρ).mem_nhds ⟨hy, h'⟩] with z hz
    exact h2 z hz.1 hz.2.le

/-- **The area of the glued map** is the sum of the areas on the two spheres. -/
theorem p1hh_area_cut (hβ : IsCutoff β) (hT : P1hfFlat T ρ)
    (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ)
    (hW : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ ρ → W (Sum.inl y) = pt 2)
    (hW2 : ∀ z : S2, W (Sum.inr z) = pt 2)
    (hc : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (T.act W) y) (x : S2) :
    (𝕊).area omS2 (p1hfGl T β a W) x =
      twoSpheres.area omS2 (T.act W) (Sum.inl x) + twoSpheres.area omS2 (T.act W) (Sum.inr x) := by
  obtain ⟨h1, h2, h3, h4⟩ := p1hh_cut_regions hβ hT hρ hW hW2
  have hV := p1hh_cut_C1 hβ hT hρ hW hW2 hc
  rw [p1hf_area_inl hc, p1hf_area_inr hc]
  set b := p1Mob (T.c (Sum.inl (pt 2))) (pt 2) with hb
  refine p1hf_area_glue (fun z => contMDiffAt_inl_iff.1 (hc (Sum.inl z)))
    (fun z => contMDiffAt_inr_iff.1 (hc (Sum.inr z))) (p1hf_adm (X := 𝕊) hV)
    (continuous_iff_continuousAt.2 fun y => (hV y).continuousAt) (p1pqThAut a) (K := {b})
    isClosed_singleton ⟨-b, fun h => (ne_neg_of_mem_unit_sphere ℝ b) h.symm⟩
    (p1hf_isOpen_far ρ) (p1hf_isOpen_disc (‖nodeSa_c a‖ / ρ)) ?_ h1 ?_ ?_ ?_ ?_ x
  · rw [Set.disjoint_left]
    rintro y (h1 | h1) ⟨h2, h3⟩
    · exact h2 h1
    · exact absurd (h1.trans h3) (not_lt.2 (p1hf_c_div_lt hρ).le)
  · exact fun y hy => h2 y hy.1 (hy.2.trans (p1hf_c_div_lt hρ)).le
  · intro y h5 h6
    have hy : y ≠ -pt 2 := fun e => h5 (Or.inl e)
    have h7 : ‖nodeU_chart y‖ ≤ ρ := not_lt.1 fun e => h5 (Or.inr e)
    exact (h2 y hy h7).trans (h4 y (Or.inr (not_lt.1 fun e => h6 ⟨hy, e⟩)))
  · intro y h5
    exact h3 y (fun e => h5 (Or.inl e)) (not_lt.1 fun e => h5 (Or.inr e))
  · intro y h5
    refine h4 y ?_
    by_cases hy : y = -pt 2
    · exact Or.inl hy
    · exact Or.inr (not_lt.1 fun e => h5 ⟨hy, e⟩)

end Cut

/-! ## 4. The components of the chain -/

section Chain

local notation "𝕊" => p1jcSph jStd

/-- **The area on a component of the chain** is the area of the restriction. -/
theorem p1hh_area_v {v : chain3.X.S → S2} (hv : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v y)
    (i : Fin (chain3.k + 1)) (y : S2) :
    chain3.X.area omS2 v (NTSph.comp chain3.k i y) =
      (𝕊).area omS2 (fun z => v (NTSph.comp chain3.k i z)) y :=
  p1hf_area_comp chain3.X hv (ι := NTSph.comp chain3.k i)
    (fun _ _ h => (NTSph.comp_inj.1 h).2) (NTSph.continuous_comp _ i) y
    (ntoc_connectedComponent_eq (T := chain3) i y)
    (fun z => (NTSph.contMDiffAt_comp_iff chain3.k i v z).1 (hv _))
    (fun z => NTSph.mfderiv_comp_eq chain3.k i v z) fun z => NTSph.ntJ_comp chain3.k i z

/-- The area over the sphere is kept by a holomorphic automorphism of the domain. -/
lemma p1hh_area_aut (Φ : HolAutS2) {f : S2 → S2} (hf : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f y)
    (y y' : S2) : (𝕊).area omS2 (fun z => f (Φ.φ z)) y = (𝕊).area omS2 f y' := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hf' : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z => f (Φ.φ z)) y := fun y =>
    (hf _).comp y ((Φ.smooth_φ y).of_le (by simp))
  have h1 := p1hc_T_comp (p1hfIso Φ) (p1hf_adm (X := 𝕊) hf) (p1hf_adm (X := 𝕊) hf')
    ((𝕊).finite_nodalPts) (fun y _ => hf y) hfc isOpen_univ isClosed_univ
  rw [← p1jc_T_one, ← p1jc_T_one, p1hf_conn, p1hf_conn]
  exact h1

end Chain

end GWMemoir
