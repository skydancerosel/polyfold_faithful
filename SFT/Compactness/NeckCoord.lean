import SFT.Compactness.NeckForm
import SFT.Compactness.SphereRemoval

/-!
# Coordinates at the special points

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.3 and 10.2.  The statements and the proofs are ours.

* `NeckCoord.exists_image_subset`: the neck in these coordinates lies in the neck in the coordinate of `X`.
* **`markedCoord_std`**: if the structures `k_n` are equal to `j` on the disc, the coordinate of `X` can be used.
* `neckCoord_nodal`: at a nodal point the coordinate of the disc can be used for all surfaces.
* `MarkedCoord`, **`exists_neckCoord`**: at a point which is not nodal there are coordinates of the glued surfaces which are centred at the point and converge to a given coordinate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT.Compactness

variable {M : ℕ} {Y : ℕ → NodalSurface M}

/-- **At a nodal point the coordinate of the disc can be used for all surfaces.** -/
theorem neckCoord_nodal (D : GluedSeq Y) (y : nodalPts D.X) : NeckCoord D y.1 (D.𝒟.chart y) (fun _ => (D.𝒟.chart y).symm) 1 := by
  have hA := attachDisk_nodal (𝒟 := D.𝒟) y
  have h0 : (D.𝒟.chart y).symm 0 = y.1 := by rw [← hA.zero, (D.𝒟.chart y).left_inv hA.mem]
  refine ⟨one_pos, le_rfl, fun _ => h0, fun z hz => smoothConvAt_const ?_, ⟨fun _ z => z, fun _ => rfl, smoothConvAt_const (Eventually.of_forall fun _ => contMDiffAt_id), Eventually.of_forall fun _ => rfl⟩, Eventually.of_forall fun n => ?_⟩
  · filter_upwards [(D.𝒟.chart y).open_target.mem_nhds (hA.target (ball_subset_closedBall hz))] with w hw using hA.hol.smooth_symm w hw
  · obtain ⟨φ, h1, h2, h3⟩ := D.presentation.exists_neckChart n y
    refine ⟨φ, ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, fun z hz => h2 ?_, h3⟩
    rw [parAt_of_eq y.1 _ rfl, div_one] at hz
    exact hz

/-- The points of a neck are not removed and are not special. -/
theorem neck_off_nodal (D : GluedSeq Y) (y : nodalPts D.X) (n : ℕ) {z : ℂ} (hz : z ∈ annulus (‖parAt y.1 (D.c n)‖ / 1) 1) : (D.𝒟.chart y).symm z ∈ D.𝒟.dom (D.c n) ∧ (D.𝒟.chart y).symm z ∉ D.X.special := by
  have hA := attachDisk_nodal (𝒟 := D.𝒟) y
  rw [parAt_of_eq y.1 _ rfl, div_one] at hz
  have hzt : z ∈ (D.𝒟.chart y).target := hA.target (mem_closedBall_zero_iff.2 hz.2.le)
  have hc : (D.𝒟.chart y).symm z ∈ D.𝒟.cdisk y 1 := ⟨(D.𝒟.chart y).map_target hzt, by rw [(D.𝒟.chart y).right_inv hzt]; exact hz.2.le⟩
  refine ⟨(SmallDiskStructure.mem_dom_iff hc).2 fun _ => by rw [(D.𝒟.chart y).right_inv hzt]; exact hz.1, ?_⟩
  rintro (⟨i, hi⟩ | h)
  · exact SmallDiskStructure.marked_not_mem y i (hi ▸ hc)
  · have h1 := SmallDiskStructure.eq_of_nodal_mem (x := y) (y := ⟨_, h⟩) hc
    have h2 : z = 0 := by rw [← (D.𝒟.chart y).right_inv hzt, ← hA.zero]; exact congrArg (D.𝒟.chart y) (congrArg Subtype.val h1)
    exact absurd hz.1 (by rw [h2, norm_zero]; exact not_lt.2 (norm_nonneg _))

/-- **Coordinates at a point which is not nodal**: coordinates of `NeckCoord` which are defined on the whole disc, such that the points `ζ_n z`, `z ≠ 0`, are not removed and are not special. -/
structure MarkedCoord (D : GluedSeq Y) (x : D.X.S) (χ : OpenPartialHomeomorph D.X.S ℂ) (ζ : ℕ → ℂ → D.X.S) (ρ : ℝ) : Prop extends NeckCoord D x χ ζ ρ where
  off : ∀ᶠ n in atTop, ∀ z ∈ annulus (‖parAt x (D.c n)‖ / ρ) ρ, ζ n z ∈ D.𝒟.dom (D.c n) ∧ ζ n z ∉ D.X.special
  disc : ∀ᶠ n in atTop, ∃ φ : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ ∧ ball 0 ρ ⊆ φ.target ∧ ∀ z, φ.symm z = D.toY n (ζ n z)

/-- **Coordinates at a point which is not nodal**, centred at the point. -/
theorem exists_neckCoord (D : GluedSeq Y) {x : D.X.S} (hx : x ∉ nodalPts D.X) {χ : OpenPartialHomeomorph D.X.S ℂ} (hχ : AttachDisk D.𝒟 x χ) : ∃ (ζ : ℕ → ℂ → D.X.S) (ρ : ℝ), MarkedCoord D x χ ζ ρ := by
  classical
  have hol : HolChart D.X.j χ := ⟨hχ.hol.smooth, hχ.hol.smooth_symm, hχ.hol.holo⟩
  obtain ⟨f, ρ₀, hρ₀, hρ₁, hf, hΨ⟩ := D.presentation.exists_charts hx hol hχ.mem hχ.zero hχ.target
  have hfi := smoothConvAt_symm_id hf
  have hx0 : χ.symm 0 = x := by rw [← hχ.zero, χ.left_inv hχ.mem]
  set ξ : ℕ → ℂ := fun n => χ ((f n).symm x) with hξ
  have hc : Tendsto (fun n => (f n).symm x) atTop (𝓝 x) := (hfi x).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  have hξ0 : Tendsto ξ atTop (𝓝 0) := by
    have := (χ.continuousAt hχ.mem).tendsto.comp hc
    rwa [hχ.zero] at this
  have hsrc : ∀ᶠ n in atTop, (f n).symm x ∈ χ.source := hc.eventually (χ.open_source.mem_nhds hχ.mem)
  have hadd : ∀ (c : ℕ → ℂ), Tendsto c atTop (𝓝 0) → ∀ z, SmoothConvAt ℂ ℂ atTop (fun n z => c n + z) (fun z => z) z := fun c hc z => by
    refine smoothConvAt_iff_pointJetConv.2 ?_
    have h1 := ((PointJetConv.of_const (N := ⊤) (y := z) hc).prodMk (PointJetConv.const (g := fun z : ℂ => z) (Eventually.of_forall fun _ => contDiffAt_id))).smooth_comp (g₂ := fun p : ℂ × ℂ => p.1 + p.2) (Eventually.of_forall fun _ => contDiffAt_fst.add contDiffAt_snd)
    exact h1.congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun z => (zero_add z).symm)
  have hχs : ∀ z ∈ ball (0 : ℂ) 1, SmoothConvAt ℂ E2 (atTop : Filter ℕ) (fun _ => χ.symm) χ.symm z := fun z hz => smoothConvAt_const (by
    filter_upwards [χ.open_target.mem_nhds (hχ.target (ball_subset_closedBall hz))] with w hw using hol.smooth_symm w hw)
  set ζ : ℕ → ℂ → D.X.S := fun n z => if (f n).symm x ∈ χ.source then f n (χ.symm (ξ n + z)) else x with hζ
  have hconv : ∀ z ∈ ball (0 : ℂ) 1, SmoothConvAt ℂ E2 atTop ζ χ.symm z := fun z hz1 => by
    have h1 : SmoothConvAt ℂ E2 atTop (fun n z => χ.symm (ξ n + z)) (fun z => χ.symm z) z := SmoothConvAt.comp (g := fun z : ℂ => z) (hχs z hz1) (hadd ξ hξ0 z)
    have h2 := SmoothConvAt.comp (g₂ := fun q => q) (hf (χ.symm z)) h1
    refine h2.congr ?_ EventuallyEq.rfl
    filter_upwards [tendsto_fst.eventually hsrc] with p hp
    exact if_pos hp
  -- the points near `x` are not removed, and `x` is the only special point
  have hoff : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 0, ζ p.1 p.2 ∈ D.𝒟.dom (D.c p.1) ∧ (ζ p.1 p.2 ∈ D.X.special → ζ p.1 p.2 = x) := by
    have h1 := (hconv 0 (mem_ball_self one_pos)).tendsto
    rw [hx0] at h1
    have h2 : Tendsto (fun p : ℕ × ℂ => (p.1, ζ p.1 p.2)) (atTop ×ˢ 𝓝 0) (atTop ×ˢ 𝓝 x) := tendsto_fst.prodMk h1
    have h3 : ∀ᶠ q in 𝓝 x, q ∈ D.X.special → q = x := by
      have h4 : (D.X.special \ {x})ᶜ ∈ 𝓝 x := ((SFT.Compactness.finite_special D.X).subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [h4] with q hq hs using not_not.1 fun hne => hq ⟨hs, hne⟩
    exact (h2.eventually (D.eventually_mem_dom hx)).and (h1.eventually h3)
  obtain ⟨U, hU, V, hV, hUV⟩ := eventually_prod_iff.1 hoff
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  have hρ : 0 < min (ρ₀ / 2) r := lt_min (by positivity) hr
  have hdisc : ∀ᶠ n in atTop, ∃ φ : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ ∧ ball 0 (min (ρ₀ / 2) r) ⊆ φ.target ∧ ∀ z, φ.symm z = D.toY n (ζ n z) := by
    filter_upwards [hΨ ρ₀ hρ₀ le_rfl, hsrc, Metric.tendsto_nhds.1 hξ0 (ρ₀ / 2) (by positivity)] with n ⟨Ψ, k1, k2, k3⟩ hn hn'
    have h1 := isHol_shiftChart k1 (-ξ n)
    refine ⟨shiftChart Ψ (-ξ n), ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, fun z hz => ?_, fun z => ?_⟩
    · rw [shiftChart_target, k2, sub_neg_eq_add, mem_ball_zero_iff]
      rw [dist_zero_right] at hn'
      rw [mem_ball_zero_iff] at hz
      linarith [norm_add_le z (ξ n), min_le_left (ρ₀ / 2) r]
    · rw [shiftChart_symm, k3, sub_neg_eq_add, hζ]
      dsimp only
      rw [if_pos hn, add_comm]; rfl
  refine ⟨ζ, min (ρ₀ / 2) r, ⟨hρ, (min_le_left _ _).trans (by linarith), fun n => ?_, fun z hz => hconv z (ball_subset_ball ((min_le_left _ _).trans (by linarith)) hz), ⟨fun n w => -ξ n + χ ((f n).symm (χ.symm w)), fun n => ?_, ?_, ?_⟩, ?_⟩, ?_, hdisc⟩
  · rw [hζ]
    dsimp only
    split_ifs with h
    · rw [add_zero, hξ, χ.left_inv h]; exact (f n).apply_symm_apply x
    · rfl
  · dsimp only
    rw [hx0, hξ, neg_add_cancel]
  · have h1 : SmoothConvAt ℂ E2 atTop (fun n w => (f n).symm (χ.symm w)) (fun w => χ.symm w) 0 := SmoothConvAt.comp (g₂ := fun q => q) (hfi (χ.symm 0)) (hχs 0 (mem_ball_self one_pos))
    have h2 : SmoothConvAt ℂ ℂ atTop (fun n w => χ ((f n).symm (χ.symm w))) (fun w => χ (χ.symm w)) 0 := SmoothConvAt.comp (g₂ := χ) (smoothConvAt_const (by
      rw [hx0]; filter_upwards [χ.open_source.mem_nhds hχ.mem] with q hq using hol.smooth q hq)) h1
    have h3 := SmoothConvAt.comp (g := fun w => χ (χ.symm w)) (g₂ := fun z => z) (hadd (fun n => -ξ n) (by simpa using hξ0.neg) (χ (χ.symm 0))) h2
    refine h3.congr (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [χ.open_target.mem_nhds (hχ.target (mem_closedBall_self zero_le_one))] with w hw using (χ.right_inv hw).symm
  · have h1 : SmoothConvAt ℂ E2 atTop (fun n w => (f n).symm (χ.symm w)) (fun w => χ.symm w) 0 := SmoothConvAt.comp (g₂ := fun q => q) (hfi (χ.symm 0)) (hχs 0 (mem_ball_self one_pos))
    have h2 := h1.tendsto
    rw [hx0] at h2
    filter_upwards [h2.eventually (χ.open_source.mem_nhds hχ.mem), tendsto_fst.eventually hsrc] with p hp hp'
    rw [hζ]
    dsimp only
    rw [if_pos hp', add_neg_cancel_left, χ.left_inv hp]
    exact (f p.1).apply_symm_apply _
  · exact hdisc.mono fun n ⟨φ, h1, h2, h3⟩ => ⟨φ, h1, fun z hz => h2 (mem_ball_zero_iff.2 hz.2), h3⟩
  · filter_upwards [hU, hsrc, Metric.tendsto_nhds.1 hξ0 (ρ₀ / 2) (by positivity)] with n hn hs hn' z hz
    rw [dist_zero_right] at hn'
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((div_nonneg (norm_nonneg _) hρ.le).trans_lt hz.1)
    have h1 := hUV hn (hrV (mem_ball_zero_iff.2 (hz.2.trans_le (min_le_right _ _))))
    refine ⟨h1.1, fun h => hz0 ?_⟩
    have h2 : f n (χ.symm (ξ n + z)) = x := by
      have h3 := h1.2 h
      rw [hζ] at h3
      dsimp only at h3
      rwa [if_pos hs] at h3
    have h4 : χ.symm (ξ n + z) = (f n).symm x := by rw [← h2]; exact ((f n).symm_apply_apply _).symm
    have h5 : ξ n + z ∈ χ.target := hχ.target (mem_closedBall_zero_iff.2 (by linarith [norm_add_le (ξ n) z, hz.2, min_le_left (ρ₀ / 2) r]))
    have h6 : ξ n + z = ξ n := by rw [← χ.right_inv h5, h4]
    exact left_eq_add.1 h6.symm

/-- The neck in the coordinates of the glued surfaces lies in the neck in the coordinate of `X`, at a marked point. -/
theorem MarkedCoord.exists_image_subset {D : GluedSeq Y} {x : D.X.S} (hx : x ∉ nodalPts D.X) (hs : x ∈ D.X.special) {χ : OpenPartialHomeomorph D.X.S ℂ} (hχ : AttachDisk D.𝒟 x χ) {ζ : ℕ → ℂ → D.X.S} {ρ : ℝ} (h : MarkedCoord D x χ ζ ρ) {r : ℝ} (hr : 0 < r) :
    ∃ r' : ℝ, 0 < r' ∧ ∀ᶠ n in atTop, (fun z => D.toY n (ζ n z)) '' annulus (‖parAt x (D.c n)‖ / r') r' ⊆ neckImage D x χ n r := by
  have hx0 : χ.symm 0 = x := by rw [← hχ.zero, χ.left_inv hχ.mem]
  have h1 := (h.conv 0 (mem_ball_self h.pos)).tendsto
  rw [hx0] at h1
  have h2 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 0, ζ p.1 p.2 ∈ χ.source ∧ ‖χ (ζ p.1 p.2)‖ < r := by
    refine (h1.eventually (χ.open_source.mem_nhds hχ.mem)).and ?_
    have h3 := ((χ.continuousAt hχ.mem).tendsto.comp h1).norm
    rw [hχ.zero, norm_zero] at h3
    exact h3.eventually_lt_const hr
  obtain ⟨U, hU, V, hV, hUV⟩ := eventually_prod_iff.1 h2
  obtain ⟨r', hr', hrV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨min r' ρ, lt_min hr' h.pos, (hU.and h.off).mono fun n ⟨hn, hn'⟩ => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h3, h4⟩ := hUV hn (hrV (mem_ball_zero_iff.2 (hz.2.trans_le (min_le_left _ _))))
  have h5 := (hn' z (annulus_div_mono (norm_nonneg _) (lt_min hr' h.pos) (min_le_right _ _) hz)).2
  refine ⟨χ (ζ n z), ⟨?_, h4⟩, by dsimp only; rw [χ.left_inv h3]⟩
  rw [parAt_of_notMem hx, norm_zero, zero_div]
  refine norm_pos_iff.2 fun h0 => h5 ?_
  have h6 : ζ n z = x := by rw [← χ.left_inv h3]; dsimp only at h0 ⊢; rw [h0, hx0]
  rw [h6]; exact hs

/-- **The coordinate of `X` can be used** at a point which is not nodal, if the structures `k_n` are equal to `j` on the disc. -/
theorem markedCoord_std (D : GluedSeq Y) {x : D.X.S} (hx : x ∉ nodalPts D.X) {χ : OpenPartialHomeomorph D.X.S ℂ} (hχ : AttachDisk D.𝒟 x χ) (hk : ∀ n, ∀ q ∈ χ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) : MarkedCoord D x χ (fun _ => χ.symm) 1 := by
  have hx0 : χ.symm 0 = x := by rw [← hχ.zero, χ.left_inv hχ.mem]
  set U : Set D.X.S := χ.source ∩ χ ⁻¹' ball 0 1 with hU
  have hUo : IsOpen U := χ.isOpen_inter_preimage isOpen_ball
  have hUc : ∀ q ∈ U, q ∈ χ.symm '' closedBall 0 1 := fun q hq => ⟨χ q, ball_subset_closedBall hq.2, χ.left_inv hq.1⟩
  have hUz : ∀ z ∈ ball (0 : ℂ) 1, χ.symm z ∈ U := fun z hz => by
    have := hχ.target (ball_subset_closedBall hz)
    exact ⟨χ.map_target this, by rw [mem_preimage, χ.right_inv this]; exact hz⟩
  have hUd : ∀ q ∈ U, ∀ y : nodalPts D.X, q ∉ D.𝒟.cdisk y 1 := fun q hq y hy => Set.disjoint_left.1 (hχ.disjoint y fun h => hx (h ▸ y.2)) hy (hUc q hq)
  have hdom : ∀ n, ∀ q ∈ U, q ∈ D.𝒟.dom (D.c n) := fun n q hq => SmallDiskStructure.mem_dom_of_not_mem fun y hy => hUd q hq y (SmallDiskStructure.disk_subset_cdisk y 1 hy)
  have hdisc : ∀ n, ∃ φ : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ ∧ ball 0 1 ⊆ φ.target ∧ ∀ z, φ.symm z = D.toY n (χ.symm z) := fun n => by
    set φ₁ := χ.restrOpen U hUo with hφ₁
    have hs : φ₁.source = U := (OpenPartialHomeomorph.restrOpen_source _ _ _).trans (inter_eq_right.2 fun q hq => hq.1)
    have h1 : P1soHolChart (withJ D.X (D.k n)) φ₁ := holChart_withJ (SmallDiskStructure.P1soHolChart_restrOpen hχ.hol hUo) fun q hq => hk n q (hUc q (hs ▸ hq))
    have hd : φ₁.source ⊆ D.𝒟.dom (D.c n) := by rw [hs]; exact hdom n
    have hi : InjOn (D.𝒟.proj (D.c n)) φ₁.source := by
      rw [hs]
      intro p hp q hq h
      rcases (SmallDiskStructure.proj_eq_iff (hdom n p hp) (hdom n q hq)).1 h with h | ⟨y, h⟩
      · exact h
      · exact absurd (SmallDiskStructure.disk_subset_cdisk y 1 h.2.1) (hUd p hp y)
    have h2 := iso_holChart₂ (D.iso n).symm (SmallDiskStructure.pushChart_hol hd hi (D.agrees n) h1)
    refine ⟨_, ⟨h2.smooth, h2.smooth_symm, h2.holo⟩, fun z hz => ?_, fun z => rfl⟩
    rw [OpenPartialHomeomorph.trans_target]
    refine ⟨?_, trivial⟩
    change z ∈ (SmallDiskStructure.pushChart φ₁ hd hi).target
    rw [SmallDiskStructure.pushChart_target]
    have h3 := φ₁.map_source (hs ▸ hUz z hz : χ.symm z ∈ φ₁.source)
    have h4 : φ₁ (χ.symm z) = z := χ.right_inv (hχ.target (ball_subset_closedBall hz))
    rwa [h4] at h3
  refine ⟨⟨one_pos, le_rfl, fun _ => hx0, fun z hz => smoothConvAt_const ?_, ⟨fun _ z => z, fun _ => rfl, smoothConvAt_const (Eventually.of_forall fun _ => contMDiffAt_id), Eventually.of_forall fun _ => rfl⟩, Eventually.of_forall fun n => ?_⟩, Eventually.of_forall fun n z hz => ?_, Eventually.of_forall hdisc⟩
  · filter_upwards [χ.open_target.mem_nhds (hχ.target (ball_subset_closedBall hz))] with w hw using hχ.hol.smooth_symm w hw
  · obtain ⟨φ, h1, h2, h3⟩ := hdisc n
    exact ⟨φ, h1, fun z hz => h2 (mem_ball_zero_iff.2 hz.2), h3⟩
  · have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz.2
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((div_nonneg (norm_nonneg _) zero_le_one).trans_lt hz.1)
    refine ⟨hdom n _ (hUz z hz1), ?_⟩
    rintro (⟨i, hi⟩ | h)
    · by_cases h : D.X.marked i = x
      · refine hz0 ?_
        rw [← χ.right_inv (hχ.target (ball_subset_closedBall hz1)), ← hi, h, hχ.zero]
      · exact hχ.marked i h (hi ▸ hUc _ (hUz z hz1))
    · exact hUd _ (hUz z hz1) ⟨_, h⟩ (SmallDiskStructure.self_mem_cdisk (x := ⟨_, h⟩) zero_le_one)

end SFT.Compactness
