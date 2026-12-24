import GWMemoir.General.BubbleTreeInduction
import GWMemoir.General.GluedStableMap

/-!
# The limit of a bubble tree is a stable map

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definition 1.4, Proposition 4.9 and Remark 4.10 (p. 104).  A state of a bubble tree without
points of concentration (`BubbleState … ∅ …`) gives a stable map.

* `IsJHolMap.contMDiff`, `IsJHolMap.mfderiv_j`: `J`-holomorphic maps on a noded surface.
* **`IsJHolMap.area_nonneg`**, **`IsJHolMap.area_pos`**: the areas on the components.
* **`BubbleState.matching`**: the limit map takes equal values at the points of a nodal pair.
* **`BubbleState.toStableMap`**: the limit is a stable map of class `(k, δ)` for all `k ≥ 3` and
  `0 ≤ δ < 2π`.
* **`BubbleState.neck_decay`**: decay on the necks with every rate `ν < 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ}

/-! ## 1. Holomorphic maps on a noded surface -/

section Hol

variable {X : NodalSurface m} {V : X.S → Q}

theorem IsJHolMap.contMDiff (h : IsJHolMap J X V) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ V := fun p => by
  obtain ⟨φ, hφ, hp, -⟩ := p1so_exists_holChart X p
  have h1 := ((h φ hφ).smooth.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hp))).comp p
    (hφ.smooth p hp)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hp] with q hq
  change V q = V (φ.symm (φ q)); rw [φ.left_inv hq]

/-- The differential in a holomorphic chart. -/
lemma IsJHolMap.mfderiv_eq (h : IsJHolMap J X V) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)
    {p : X.S} (hp : p ∈ φ.source) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V p v = du E (fun z => V (φ.symm z)) (φ p) (X.areaMD φ p v) := by
  have h1 : V =ᶠ[𝓝 p] (fun z => V (φ.symm z)) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    change V q = V (φ.symm (φ q)); rw [φ.left_inv hq]
  have h2 := mfderiv_comp p ((h φ hφ).mdiff φ.open_target (φ.map_source hp))
    ((hφ.smooth p hp).mdifferentiableAt (by simp))
  rw [← h1.mfderiv_eq] at h2
  exact congrArg (fun T : E2 →L[ℝ] E => T v) h2

theorem IsJHolMap.mfderiv_j (h : IsJHolMap J X V) (p : X.S) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V p (X.j.J p v) = J.J (V p) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V p v) := by
  obtain ⟨φ, hφ, hp, -⟩ := p1so_exists_holChart X p
  rw [h.mfderiv_eq hφ hp, h.mfderiv_eq hφ hp, hφ.holo p hp,
    (h φ hφ).du_mul_I (φ.map_source hp), φ.left_inv hp]

/-- A holomorphic map with vanishing differential on a component is constant there. -/
theorem IsJHolMap.eq_of_mfderiv_zero [T2Space Q] (h : IsJHolMap J X V) {x : X.S}
    (h0 : ∀ y ∈ connectedComponent x, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V y = 0) :
    ∀ y ∈ connectedComponent x, V y = V x := by
  have hco := isClopen_component x
  have key : ∀ y ∈ connectedComponent x, V =ᶠ[𝓝 y] fun _ => V y := fun y hy => by
    obtain ⟨φ, hφ, hp, -⟩ := p1so_exists_holChart X y
    set u := fun z => V (φ.symm z) with hu
    have huJ := h φ hφ
    have hc : ContinuousOn φ.symm φ.target := φ.continuousOn_symm
    have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' (connectedComponent x ∩ V ⁻¹' (chartAt E (V y)).source)) :=
      hc.isOpen_inter_preimage φ.open_target (hco.isOpen.inter ((chartAt E (V y)).open_source.preimage
        h.contMDiff.continuous))
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO (φ y) ⟨φ.map_source hp, by
      rw [mem_preimage, φ.left_inv hp]; exact ⟨hy, mem_chart_source E _⟩⟩
    have h1 : ∀ z ∈ ball (φ y) r, fderiv ℝ (chartRead (E := E) (V y) u) z = 0 := fun z hz => by
      obtain ⟨h2, h3, h4⟩ := hrO hz
      refine ContinuousLinearMap.ext fun w => ?_
      have h5 := huJ.mdiff φ.open_target h2
      rw [fderiv_chartRead h4 h5]
      have h6 : du E u z = 0 := by
        have h7 := mfderiv_comp z (h.contMDiff.mdifferentiable (by simp) (φ.symm z))
          ((hφ.smooth_symm z h2).mdifferentiableAt (by simp))
        have h8 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V (φ.symm z) = 0 := h0 _ h3
        rw [h8] at h7
        exact h7.trans (ContinuousLinearMap.zero_comp _)
      rw [h6]
      exact map_zero _
    have h2 : ∀ z ∈ ball (φ y) r, u z = V y := fun z hz => by
      have h3 : chartRead (E := E) (V y) u z = chartRead (E := E) (V y) u (φ y) :=
        isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          ((contDiffOn_chartRead (huJ.smooth.mono fun z hz => (hrO hz).1) fun z hz =>
            (hrO hz).2.2).differentiableOn (by simp)) h1 hz (mem_ball_self hr)
      have h4 : u (φ y) = V y := by simp only [hu]; rw [φ.left_inv hp]
      have h5 := (chartAt E (V y)).injOn (hrO hz).2.2 (hrO (mem_ball_self hr)).2.2 h3
      exact h5.trans h4
    filter_upwards [(φ.isOpen_inter_preimage (isOpen_ball (x := φ y) (ε := r))).mem_nhds
      ⟨hp, mem_ball_self hr⟩] with q hq
    rw [← h2 (φ q) hq.2]
    simp only [hu]; rw [φ.left_inv hq.1]
  have hW : IsClopen {y | y ∈ connectedComponent x ∧ V y = V x} := by
    refine ⟨hco.isClosed.inter (isClosed_eq h.contMDiff.continuous continuous_const),
      isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    filter_upwards [key y hy.1, hco.isOpen.mem_nhds hy.1] with q hq hq'
    exact ⟨hq', hq.trans hy.2⟩
  exact fun y hy => (hW.connectedComponent_subset (x := x) ⟨mem_connectedComponent, rfl⟩ hy).2

lemma IsJHolMap.form_j (h : IsJHolMap J X V) (p : X.S) (v : E2) :
    om.form (V p) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V p v) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V p (X.j.J p v)) =
      sqNorm om J (V p) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V p v) :=
  congrArg (fun t : E => om.form (V p) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V p v) t) (h.mfderiv_j p v)

theorem IsJHolMap.area_nonneg (hJ : IsTame om J) (h : IsJHolMap J X V) (x : X.S) : 0 ≤ X.area om V x :=
  p1na_area_nonneg_on X om V x fun y _ v => (hJ.sqNorm_nonneg _ _).trans_eq (h.form_j y v).symm

/-- The differential of a holomorphic map is injective, where it does not vanish. -/
lemma IsJHolMap.mfderiv_ne (h : IsJHolMap J X V) {z : X.S}
    (hz0 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V z : E2 →L[ℝ] E) ≠ 0) {v : E2} (hv : v ≠ 0) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V z : E2 →L[ℝ] E) v ≠ 0 := fun h1 => hz0 (by
  obtain ⟨φ, hφ, hp, -⟩ := p1so_exists_holChart X z
  have e := h.mfderiv_eq hφ hp
  set D := du E (fun z => V (φ.symm z)) (φ z) with hD
  set w := X.areaMD φ z v with hw
  have h2 : D w = 0 := (e v).symm.trans h1
  have h3 : D (Complex.I * w) = 0 := by
    rw [hD, (h φ hφ).du_mul_I (φ.map_source hp), ← hD, h2, map_zero]
  have hw0 : w ≠ 0 := fun h4 => hv (areaMD_injective hφ hp (h4.trans (map_zero (X.areaMD φ z)).symm))
  refine ContinuousLinearMap.ext fun v' => (e v').trans ?_
  set ζ := X.areaMD φ z v'
  have h5 : ζ = (ζ / w).re • w + (ζ / w).im • (Complex.I * w) := by
    have h6 : ζ = (ζ / w) * w := (div_mul_cancel₀ ζ hw0).symm
    conv_lhs => rw [h6, ← Complex.re_add_im (ζ / w)]
    simp only [Complex.real_smul]; ring
  rw [h5, map_add, map_smul, map_smul, h2, h3, smul_zero, smul_zero, add_zero]; rfl)

/-- **The area on a component is positive, if the map is not constant there.** -/
theorem IsJHolMap.area_pos [T2Space Q] (hJ : IsTame om J) (h : IsJHolMap J X V) {x : X.S}
    (hx : ∃ y ∈ connectedComponent x, V y ≠ V x) : 0 < X.area om V x := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ connectedComponent x, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hne⟩ := hx
    exact hne (h.eq_of_mfderiv_zero hcon y hy)
  refine p1na_area_pos X om V x (fun y _ => (h.contMDiff y).of_le (by simp)) (fun y _ v =>
    (hJ.sqNorm_nonneg _ _).trans_eq (h.form_j y v).symm) ⟨z, hz, fun v hv => ?_⟩
  exact lt_of_lt_of_eq (hJ _ _ (h.mfderiv_ne hz0 hv)) (h.form_j z v).symm

end Hol


/-! ## 2. The values at the nodal pairs -/

namespace BubbleState

variable {ε : ℝ} {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {D : GluedSeq Y} {V : D.X.S → Q}
  {Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ} {M : D.X.S → ℝ≥0∞} {C : ℝ≥0∞}

/-- **The maps on a neck.** -/
theorem neckData_node (h : BubbleState om J ε U D V ∅ Ψ M) (hU : IsHolSeq om J U C) (y : nodalPts D.X) :
    BubbleNeckData om J (fun n z => D.pull U n ((D.𝒟.chart y).symm z)) (fun n => ‖(D.c n).at' y‖) 1
      (fun z => V ((D.𝒟.chart y).symm z)) 0 := by
  have hd : AttachDisk D.𝒟 y.1 (D.𝒟.chart y) := attachDisk_nodal y
  have hp : ∀ n, parAt y.1 (D.c n) = (D.c n).at' y := fun n => parAt_of_eq y.1 _ rfl
  have hk : ∀ n, ∀ q ∈ (D.𝒟.chart y).symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q := fun n q hq => by
    rw [hd.norm_image] at hq
    exact D.agrees n y q hq
  have key : ∀ n, IsJHol J (fun z => D.pull U n ((D.𝒟.chart y).symm z)) (annulus ‖(D.c n).at' y‖ 1) ∧
      energy om J (fun z => D.pull U n ((D.𝒟.chart y).symm z)) (annulus ‖(D.c n).at' y‖ 1) ≤ C := fun n =>
    hd.hol_pull hU (hk n) (isOpen_annulus _ _) (fun z hz => by simpa using hz.2)
      fun z hz => Or.inl (by rw [hp]; exact hz.1)
  have hsub : ball (0 : ℂ) 1 ⊆ (D.𝒟.chart y).target := ball_subset_closedBall.trans hd.target
  have hm := h.neck y (by simp)
  unfold GluedSeq.neckEnergy at hm
  simp only [hp] at hm
  refine ⟨one_pos, fun n => norm_nonneg _, by simpa using (D.c_lim y).norm, fun n => (key n).1,
    ⟨C, hU.ne_top, fun n => (key n).2⟩, (h.hol _ hd.hol).mono hsub, ?_, hm⟩
  refine smoothLocConv_of_smoothConvAt (isOpen_ball.sdiff isClosed_singleton) fun z hz => ?_
  have hz1 : ‖z‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hz.1).le
  exact smoothConvAt_symm_chart hd.hol (hsub hz.1) (h.conv _ (by simp)
    (hd.notMem_nodalPts (mem_unit_disc _ hz1) (hd.symm_ne hz1 hz.2)))

/-- The limit map along the ray `t > 0` in a disc. -/
lemma tendsto_ray (h : BubbleState om J ε U D V ∅ Ψ M) (y : nodalPts D.X) :
    Tendsto (fun t : ℝ => V ((D.𝒟.chart y).symm (t : ℂ))) (𝓝[>] 0) (𝓝 (V y.1)) := by
  have hd : AttachDisk D.𝒟 y.1 (D.𝒟.chart y) := attachDisk_nodal y
  have h0 : (0 : ℂ) ∈ (D.𝒟.chart y).target := hd.target (by simp)
  have h1 : Tendsto (fun z => V ((D.𝒟.chart y).symm z)) (𝓝 (0 : ℂ)) (𝓝 (V y.1)) := by
    have := (h.hol.contMDiff.continuous.continuousAt.comp
      ((D.𝒟.chart y).continuousAt_symm h0)).tendsto
    rwa [comp_apply, hd.symm_zero] at this
  have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
  exact h1.comp h2

/-- **The limit map takes equal values at the points of a nodal pair.** -/
theorem matching [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hε : IsSmallEnergy om J ε)
    (h : BubbleState om J ε U D V ∅ Ψ M) (hU : IsHolSeq om J U C) (y : nodalPts D.X) :
    V y.1 = V (partner y).1 := by
  have hd := h.neckData_node hU y
  have hd' := h.neckData_node hU (partner y)
  by_cases hc : ∃ᶠ n in atTop, (D.c n).at' y ≠ 0
  · -- the gluing parameters are not zero
    obtain ⟨φ, hφ, hφc⟩ := extraction_of_frequently_atTop hc
    have hφt := hφ.tendsto_atTop
    have hn0 : ∀ n, 0 < ‖(D.c (φ n)).at' y‖ := fun n => norm_pos_iff.2 (hφc n)
    have hlim : Tendsto (fun n => ‖(D.c (φ n)).at' y‖) atTop (𝓝 0) := hd.ha0.comp hφt
    have e1 : ∀ {t : ℝ}, 0 < t → ‖(t : ℂ)‖ = t := fun ht => by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
    have hIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    refine neck_match hε one_pos (fun n => (hn0 n).le) (fun n => hd.hol (φ n)) (hd.mass.comp hφt)
      (z := fun t _ => (t : ℂ)) (z' := fun t n => (D.c (φ n)).at' y / t) ?_ ?_ ?_ ?_
      (h.tendsto_ray y) (h.tendsto_ray (partner y))
    · filter_upwards [hIoo] with t ht
      filter_upwards [hlim.eventually (gt_mem_nhds (mul_pos ht.1 ht.1))] with n hn
      rw [e1 ht.1]
      exact ⟨by exact_mod_cast ht.1.ne', hn.le, le_rfl⟩
    · filter_upwards [hIoo] with t ht
      filter_upwards [hlim.eventually (gt_mem_nhds (mul_pos ht.1 ht.1))] with n hn
      rw [norm_div, e1 ht.1]
      refine ⟨div_ne_zero (hφc n) (by exact_mod_cast ht.1.ne'), ?_, ?_⟩
      · rw [mul_div_cancel₀ _ ht.1.ne']
      · rw [div_le_iff₀ ht.1]; exact hn.le
    · filter_upwards [hIoo] with t ht
      refine (hd.conv.comp_index hφt).tendsto (z := (t : ℂ)) ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, e1 ht.1]; exact ht.2
      · exact fun h0 => ht.1.ne' (Complex.ofReal_eq_zero.1 h0)
    · filter_upwards [hIoo] with t ht
      have h1 := (hd'.conv.comp_index hφt).tendsto (z := (t : ℂ)) ⟨by
        rw [mem_ball_zero_iff, e1 ht.1]; exact ht.2, fun h0 => ht.1.ne' (Complex.ofReal_eq_zero.1 h0)⟩
      refine h1.congr' ?_
      filter_upwards [hlim.eventually (gt_mem_nhds ht.1)] with n hn
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      have h2 : ‖(D.c (φ n)).at' y / t‖ < 1 := by
        rw [norm_div, e1 ht.1, div_lt_one ht.1]; exact hn
      have k1 : ((D.c (φ n)).at' y / t) ∈ (D.𝒟.chart y).target :=
        D.𝒟.target y (by simpa using h2.le)
      have k2 : (t : ℂ) ∈ (D.𝒟.chart (partner y)).target :=
        D.𝒟.target _ (by rw [mem_closedBall_zero_iff, e1 ht.1]; exact ht.2.le)
      have h3 : D.𝒟.RelAt (D.c (φ n)) y ((D.𝒟.chart y).symm ((D.c (φ n)).at' y / t))
          ((D.𝒟.chart (partner y)).symm t) := by
        refine ⟨hφc n, ⟨(D.𝒟.chart y).map_target k1, ?_⟩, ⟨(D.𝒟.chart (partner y)).map_target k2, ?_⟩, ?_⟩
        · rw [(D.𝒟.chart y).right_inv k1]; exact h2
        · rw [(D.𝒟.chart (partner y)).right_inv k2, e1 ht.1]; exact ht.2
        · rw [(D.𝒟.chart y).right_inv k1, (D.𝒟.chart (partner y)).right_inv k2, div_mul_cancel₀ _ ht0]
      exact (congrArg (fun p => U (φ n) ((D.iso (φ n)).φ p)) h3.proj_eq).symm
  · -- the nodal pair is kept
    rw [not_frequently] at hc
    obtain ⟨N, hN⟩ := eventually_atTop.1 hc
    have hc0 : ∀ n, (D.c (n + N)).at' y = 0 := fun n => not_not.1 (hN _ (Nat.le_add_left N n))
    have key : ∀ y : nodalPts D.X, (∀ n, (D.c (n + N)).at' y = 0) → ∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun n => D.pull U (ψ (φ n) + N) y.1) atTop (𝓝 (V y.1)) := by
      intro y hy ψ hψ
      have hdN := (h.neckData_node hU y).comp ((strictMono_shift N).comp hψ).tendsto_atTop
      have hda : AttachDisk D.𝒟 y.1 (D.𝒟.chart y) := attachDisk_nodal y
      have hk : ∀ n, ∀ q ∈ (D.𝒟.chart y).symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q := fun n q hq => by
        rw [hda.norm_image] at hq
        exact D.agrees n y q hq
      have hb : ∀ n, IsJHol J (fun z => D.pull U (ψ n + N) ((D.𝒟.chart y).symm z)) (ball 0 1) ∧
          energy om J (fun z => D.pull U (ψ n + N) ((D.𝒟.chart y).symm z)) (ball 0 1) ≤ C := fun n =>
        hda.hol_pull hU (hk _) isOpen_ball subset_rfl
          fun z _ => Or.inr ((parAt_of_eq y.1 _ rfl).trans (hy (ψ n)))
      have hm := hdN.mass
      simp only [comp_apply, hy, norm_zero, zero_div, energy_punctured] at hm
      obtain ⟨φ, hφ, h1⟩ := SmoothLocConv.exists_extend hJ hε isOpen_ball (Exhausts.const isOpen_ball)
        (fun n => (hb n).1) hU.ne_top (fun n => (hb n).2) hdN.lim hdN.conv (m := 0)
        (hm.congr_small (ρ₀ := 1) (fun _ _ _ h => energy_mono _ (ball_subset_ball h))
          (fun _ _ _ h => energy_mono _ (inter_subset_inter_left _ (ball_subset_ball h))) one_pos
          fun ρ _ hρ1 => Eventually.of_forall fun n => by rw [inter_eq_left.2 (ball_subset_ball hρ1)])
        (ENNReal.ofReal_pos.2 hε.pos)
      refine ⟨φ, hφ, ?_⟩
      have h2 := h1.tendsto (z := 0) (mem_ball_self one_pos)
      simpa only [hda.symm_zero] using h2
    have hc0' : ∀ n, (D.c (n + N)).at' (partner y) = 0 := fun n => by
      rw [PlumbingPar.at_partner]; exact hc0 n
    have heq : ∀ n, D.pull U (n + N) y.1 = D.pull U (n + N) (partner y).1 := fun n => by
      have h1 : s(D.𝒟.proj (D.c (n + N)) y.1, D.𝒟.proj (D.c (n + N)) (partner y).1) ∈
          (D.𝒟.glueC (D.c (n + N)) (D.k (n + N)) (D.agrees (n + N))).nodes := ⟨y, hc0 n, rfl⟩
      have h2 : s(D.toY (n + N) y.1, D.toY (n + N) (partner y).1) ∈ (Y (n + N)).nodes := by
        rw [← (D.iso (n + N)).nodes]; exact ⟨_, h1, rfl⟩
      have h3 := mem_nodalPts_of_mem_nodes h2
      have h4 := hU.matching (n + N) ⟨_, h3.1⟩
      have h5 := (mem_nodes_iff (x := ⟨_, h3.1⟩) (y := ⟨_, h3.2⟩)).1 h2
      rw [← h5] at h4; exact h4
    obtain ⟨φ, hφ, h1⟩ := key y hc0 id strictMono_id
    obtain ⟨φ', hφ', h3⟩ := key (partner y) hc0' φ hφ
    exact tendsto_nhds_unique (h1.comp hφ'.tendsto_atTop) (h3.congr fun n => (heq (φ (φ' n))).symm)

/-! ## 3. The stable map -/

/-- **The limit of a bubble tree is a stable map** `(S, j, M, D, V)`, of class `(k, δ)` for all `k ≥ 3`
and `0 ≤ δ < 2π`. -/
def toStableMap [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hε : IsSmallEnergy om J ε)
    (h : BubbleState om J ε U D V ∅ Ψ M) (hU : IsHolSeq om J U C) {k : ℕ} (hk : 3 ≤ k) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) : StableMap om m k δ :=
  StableMap.ofMapClass D.X hk hδ (MapClass.of_contMDiff h.hol.contMDiff hk hδ hδ')
    (fun a b hab => by
      have h1 := mem_nodalPts_of_mem_nodes hab
      have h2 := h.matching hJ hε hU ⟨a, h1.1⟩
      rwa [← (mem_nodes_iff (x := ⟨a, h1.1⟩) (y := ⟨b, h1.2⟩)).1 hab] at h2)
    (h.hol.area_nonneg hJ.isTame) fun x hx => h.hol.area_pos hJ.isTame (h.stable x (by
      rw [Finset.coe_empty]; exact unstableWith_empty.2 hx))

/-! ## 4. Decay on the necks -/

/-- **Decay on the necks**, with every rate `ν < 1`, that is with every weight `2πν < 2π`: there is a constant
`C'` such that for every `η > 0` there is `ρ > 0` for which, for large `n`, the maps on the neck
`48 |c_n| / ρ ≤ |z| ≤ ρ / 48`, `z ≠ 0`, have values in one chart of `Q` and satisfy
`|z| |du_n(z)| ≤ C' η max(|c_n| / (ρ |z|), |z| / ρ)^ν`, with differences `≤ C' η θ^ν` on the smaller
necks. -/
theorem neck_decay [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (Λ : ActionCover om J)
    (h : BubbleState om J ε U D V ∅ Ψ M) (hU : IsHolSeq om J U C) (y : nodalPts D.X) {ν : ℝ}
    (hν : 0 < ν) (hν' : ν < 1) : ∃ C' : ℝ, 0 < C' ∧ ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ n in atTop, ∃ q ∈ Λ.I,
        (∀ z : ℂ, z ≠ 0 → 48 * (‖(D.c n).at' y‖ / ρ) ≤ ‖z‖ → 48 * ‖z‖ ≤ ρ →
          D.pull U n ((D.𝒟.chart y).symm z) ∈ Λ.inner q ∧
          ‖z‖ * Real.sqrt (energyDensity om J (fun z => D.pull U n ((D.𝒟.chart y).symm z)) z) ≤
            C' * η * max (‖(D.c n).at' y‖ / ρ / ‖z‖) (‖z‖ / ρ) ^ ν) ∧
        ∀ θ : ℝ, 0 < θ → 48 * θ ≤ 1 → ∀ z w : ℂ, z ≠ 0 → w ≠ 0 →
          ‖(D.c n).at' y‖ / ρ ≤ θ * ‖z‖ → ‖(D.c n).at' y‖ / ρ ≤ θ * ‖w‖ → ‖z‖ ≤ θ * ρ → ‖w‖ ≤ θ * ρ →
          ‖chartAt E q (D.pull U n ((D.𝒟.chart y).symm z)) -
            chartAt E q (D.pull U n ((D.𝒟.chart y).symm w))‖ ≤ C' * η * θ ^ ν := by
  obtain ⟨ε₀, C', hε₀, hC', key⟩ := exists_annulus_decay Λ hJ hν hν'
  have hd := h.neckData_node hU y
  refine ⟨C', hC', fun η hη => ?_⟩
  obtain ⟨ρ₁, hρ₁, h1⟩ := hd.mass.upper (min (ENNReal.ofReal ε₀) (ENNReal.ofReal (η ^ 2)))
    (lt_min (ENNReal.ofReal_pos.2 hε₀) (ENNReal.ofReal_pos.2 (by positivity)))
  set ρ := min ρ₁ 1 with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  refine ⟨ρ, hρ0, hρ1, ?_⟩
  filter_upwards [h1] with n hn
  have hn0 := norm_nonneg ((D.c n).at' y)
  have h2 : energy om J (fun z => D.pull U n ((D.𝒟.chart y).symm z)) (annulus (‖(D.c n).at' y‖ / ρ) ρ) <
      min (ENNReal.ofReal ε₀) (ENNReal.ofReal (η ^ 2)) :=
    lt_of_le_of_lt (monotone_neck _ hn0 (min_le_left ρ₁ 1)) hn
  obtain ⟨q, hq, h3, h4⟩ := key _ _ ρ (div_nonneg hn0 hρ0.le) hρ0
    ((hd.hol n).mono (annulus_mono (le_div_self hn0 hρ0 hρ1) hρ1)) (h2.trans_le (min_le_left _ _))
  have h5 : Real.sqrt (energy om J (fun z => D.pull U n ((D.𝒟.chart y).symm z))
      (annulus (‖(D.c n).at' y‖ / ρ) ρ)).toReal ≤ η := by
    refine Real.sqrt_le_iff.2 ⟨hη.le, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h2.le.trans (min_le_right _ _))
  refine ⟨q, hq, fun z hz hz1 hz2 => ⟨(h3 z hz hz1 hz2).1, (h3 z hz hz1 hz2).2.trans ?_⟩,
    fun θ hθ hθ1 z w hz hw a b c d => (h4 θ hθ hθ1 z w hz hw a b c d).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hC'.le)
      (Real.rpow_nonneg (le_max_of_le_right (by positivity)) _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hC'.le) (Real.rpow_nonneg hθ.le _)

end BubbleState

end GWMemoir.General
