import SFT.Building.PiecesNearElement
import SFT.Building.CRUnglued
import SFT.Building.MapAsymptotic
import GWMemoir.General.BubbleTreeJets

/-!
# Maps which converge with all derivatives on the core converge in the space of maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1 (the spaces `H^{3,δ₀}` of maps on a noded surface with exponential weights); Hofer–Wysocki–Zehnder,
*Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.2.

* `pointJetConv_rep`: the representatives in the charts of the covering converge with all derivatives.
* **`EndSystem.exists_tendsto_spR`**, **`EndSystem.exists_tendsto_sp`**: smooth functions `h_i` which vanish near the points with a weight and converge with all derivatives at all other points are elements of the space
  of maps, and converge there.
* **`exists_core_tendsto`**: maps `w_i` which are smooth and converge with all derivatives off the parts `{s > 3}` of the discs of a building agree off the parts `{s ≥ 2}` with elements of the space of maps which converge.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} {l : Filter ι}

/-! ## 1. The representatives -/

open Cover

/-- Derivatives of a function which is periodic in `t`. -/
theorem iteratedFDeriv_add_int {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ × ℝ → V} (h : ∀ s t, F (s, t + 1) = F (s, t)) (j : ℕ) (p : ℝ × ℝ) (n : ℤ) :
    iteratedFDeriv ℝ j F (p.1, p.2 + n) = iteratedFDeriv ℝ j F p := by
  have h1 : (fun x : ℝ × ℝ => F (x + (0, (n : ℝ)))) = F := funext fun x => by
    have h2 : Function.Periodic (fun t => F (x.1, t)) 1 := h x.1
    have h3 := h2.int_mul n x.2
    rw [mul_one] at h3
    rw [← h3]; exact congrArg F (Prod.ext (add_zero _) rfl)
  have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) j (0, (n : ℝ)) p
  rw [h1] at h2
  rw [h2]; exact congrArg _ (Prod.ext (add_zero _).symm rfl)

section Rep

variable (A : W.Cover) {h : ι → X.S → ℝ} {h₀ : X.S → ℝ} {O : Set X.S}

/-- The representatives of a function which vanishes at the points with a weight. -/
theorem rep_of_zero {f : X.S → ℝ} (hf : ∀ y ∈ W.pts, f y = 0) (a : A.Idx) (p : ℝ × ℝ) : A.rep a f p = A.cut a p.1 * f (A.pol a p) := by
  rcases a with j | x
  · rw [rep]; exact congrArg _ (sub_zero _)
  · rw [rep, show lim (Sum.inr x) f = 0 from hf _ x.2, sub_zero]

theorem contMDiffAt_pol (a : A.Idx) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (A.pol a) p :=
  ((A.isHol a).smooth_symm _ (A.expPolar_mem hp)).comp p contDiff_expPolar.contMDiff.contMDiffAt

theorem eventually_contMDiffAt_pol (a : A.Idx) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (A.pol a) q := by
  filter_upwards [contDiff_expPolar.continuous.continuousAt.eventually ((A.ch a).open_target.mem_nhds (A.expPolar_mem hp))] with q hq
  exact ((A.isHol a).smooth_symm _ hq).comp q contDiff_expPolar.contMDiff.contMDiffAt

/-- **The representatives converge with all derivatives.** -/
theorem pointJetConv_rep (hO : IsOpen O) (hWO : W.pts ⊆ O) (h0 : ∀ᶠ i in l, ∀ y ∈ O, h i y = 0) (h00 : ∀ y ∈ O, h₀ y = 0) (hc : ∀ y ∉ O, SmoothConvAt E2 ℝ l h h₀ y) (a : A.Idx) (p : ℝ × ℝ) :
    PointJetConv ⊤ l (fun i => A.rep a (h i)) (A.rep a h₀) p := by
  have hz : PointJetConv ⊤ l (fun (_ : ι) (_ : ℝ × ℝ) => (0 : ℝ)) (fun _ => 0) p := PointJetConv.const (Eventually.of_forall fun _ => contDiffAt_const)
  rcases lt_or_ge p.1 0 with hp | hp
  · have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < 0 := (isOpen_lt continuous_fst continuous_const).mem_nhds hp
    refine hz.congr ?_ ?_
    · filter_upwards [eventually_snd (l := l) h1] with q hq
      rw [rep, A.cut_nonpos a hq.le, zero_mul]
    · filter_upwards [h1] with q hq
      rw [rep, A.cut_nonpos a hq.le, zero_mul]
  by_cases hy : A.pol a p ∈ O
  · have h1 : ∀ᶠ q in 𝓝 p, A.pol a q ∈ O := (A.continuousAt_pol hp).eventually (hO.mem_nhds hy)
    refine hz.congr ?_ ?_
    · filter_upwards [eventually_snd (l := l) h1, tendsto_fst.eventually h0] with q hq hq'
      rw [rep_of_zero A (fun y hy => hq' y (hWO hy)), hq' _ hq, mul_zero]
    · filter_upwards [h1] with q hq
      rw [rep_of_zero A (fun y hy => h00 y (hWO hy)), h00 _ hq, mul_zero]
  · have h1 : SmoothConvAt (ℝ × ℝ) E2 l (fun _ => A.pol a) (A.pol a) p := smoothConvAt_const (eventually_contMDiffAt_pol A a hp)
    have h2 := smoothConvAt_iff_pointJetConv.1 ((hc _ hy).comp h1)
    have h3 : PointJetConv ⊤ l (fun (_ : ι) (q : ℝ × ℝ) => A.cut a q.1) (fun q => A.cut a q.1) p :=
      PointJetConv.const (Eventually.of_forall fun _ => ((A.contDiff_cut a).comp contDiff_fst).contDiffAt)
    have h4 := (h3.prodMk h2).smooth_comp (g₂ := fun x : ℝ × ℝ => x.1 * x.2) (Eventually.of_forall fun _ => (contDiff_fst.mul contDiff_snd).contDiffAt)
    refine h4.congr ?_ (Eventually.of_forall fun q => rep_of_zero A (fun y hy => h00 y (hWO hy)) a q)
    filter_upwards [tendsto_fst.eventually h0] with q hq'
    exact rep_of_zero A (fun y hy => hq' y (hWO hy)) a _

/-- The representatives vanish for large `s`. -/
theorem exists_rep_zero (hO : IsOpen O) (hWO : W.pts ⊆ O) (a : A.Idx) : ∃ S : ℝ, 0 ≤ S ∧ ∀ f : X.S → ℝ, (∀ y ∈ O, f y = 0) → ∀ p : ℝ × ℝ, S ≤ p.1 → A.rep a f p = 0 := by
  rcases a with j | x
  · exact ⟨3, by norm_num, fun f _ p hp => rep_inl j f hp⟩
  · obtain ⟨s, hs⟩ := (A.neck_hol x).exists_polar_nhds (hO.mem_nhds (hWO x.2))
    refine ⟨max s 0, le_max_right _ _, fun f hf p hp => ?_⟩
    rw [rep_of_zero A (fun y hy => hf y (hWO hy)), show f (A.pol (Sum.inr x) p) = 0 from hf _ (hs p ((le_max_left _ _).trans hp)).2, mul_zero]

/-- The derivatives of the representatives converge uniformly on `ℝ × S¹`, with exponential weights. -/
theorem eventually_rep_le (hO : IsOpen O) (hWO : W.pts ⊆ O) (h0 : ∀ᶠ i in l, ∀ y ∈ O, h i y = 0) (h00 : ∀ y ∈ O, h₀ y = 0) (hc : ∀ y ∉ O, SmoothConvAt E2 ℝ l h h₀ y) (a : A.Idx) (ν : ℝ) (hν : 0 ≤ ν)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, SmPer (A.rep a (h i)) ∧ ∀ j ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun x => A.rep a (h i) x - A.rep a h₀ x) p‖ ≤ ε * Real.exp (-(ν * |p.1|)) := by
  obtain ⟨S, hS, hz⟩ := exists_rep_zero A hO hWO a
  have hj := pointJetConv_rep A hO hWO h0 h00 hc a
  set K : Set (ℝ × ℝ) := Icc (-1) (S + 1) ×ˢ Icc 0 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hred : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-1) (S + 1) → (p.1, p.2 + ((-⌊p.2⌋ : ℤ) : ℝ)) ∈ K := fun p hp =>
    ⟨hp, by push_cast; exact ⟨by linarith [Int.floor_le p.2], by linarith [Int.lt_floor_add_one p.2]⟩⟩
  have hoff : ∀ f : X.S → ℝ, (∀ y ∈ O, f y = 0) → ∀ p : ℝ × ℝ, p.1 ∉ Icc (-1) (S + 1) → A.rep a f =ᶠ[𝓝 p] fun _ => 0 := fun f hf p hp => by
    filter_upwards [(isClosed_Icc.preimage continuous_fst).isOpen_compl.mem_nhds hp] with q hq
    rcases lt_or_ge q.1 (-1) with h1 | h1
    · rw [rep, A.cut_nonpos a (by linarith), zero_mul]
    · exact hz f hf q (by by_contra h2; exact hq ⟨h1, by linarith [not_le.1 h2]⟩)
  set E := Real.exp (-(ν * (S + 1))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hu : ∀ᶠ i in l, ∀ j ∈ Finset.range (k + 1), ∀ p ∈ K, dist (iteratedFDeriv ℝ j (A.rep a h₀) p) (iteratedFDeriv ℝ j (A.rep a (h i)) p) < ε * E :=
    (Finset.eventually_all _).2 fun j _ => Metric.tendstoUniformlyOn_iff.1 (PointJetConv.tendstoUniformlyOn hK (fun p _ => hj p) j) (ε * E) (by positivity)
  have hsm : ∀ᶠ i in l, ∀ p ∈ K, ContDiffAt ℝ ∞ (A.rep a (h i)) p := eventually_forall_of_prod hK fun p _ => (hj p).smooth
  have hsm₀ : ContDiff ℝ ∞ (A.rep a h₀) := contDiff_iff_contDiffAt.2 fun p => (hj p).smooth_lim.self_of_nhds
  have hper : ∀ f : X.S → ℝ, ∀ s t, A.rep a f (s, t + 1) = A.rep a f (s, t) := fun f => rep_add_one a
  filter_upwards [hu, hsm, h0] with i h1 h2 h3
  have hsi : ContDiff ℝ ∞ (A.rep a (h i)) := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p.1 ∈ Icc (-1) (S + 1)
    · have h4 := h2 _ (hred p hp)
      have h5 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => A.rep a (h i) (x.1, x.2 + ((-⌊p.2⌋ : ℤ) : ℝ))) p :=
        ContDiffAt.comp (g := A.rep a (h i)) (f := fun x : ℝ × ℝ => (x.1, x.2 + ((-⌊p.2⌋ : ℤ) : ℝ))) p h4 (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffAt
      refine h5.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      have h6 : Function.Periodic (fun t => A.rep a (h i) (x.1, t)) 1 := hper _ x.1
      have h7 := h6.int_mul (-⌊p.2⌋) x.2
      rw [mul_one] at h7; exact h7.symm
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff _ h3 p hp)
  refine ⟨⟨hsi, hper _⟩, fun j hjk p => ?_⟩
  have e : iteratedFDeriv ℝ j (fun x => A.rep a (h i) x - A.rep a h₀ x) p = iteratedFDeriv ℝ j (A.rep a (h i)) p - iteratedFDeriv ℝ j (A.rep a h₀) p :=
    fun_iteratedFDeriv_sub_apply (hsi.contDiffAt.of_le (by exact_mod_cast le_top)) (hsm₀.contDiffAt.of_le (by exact_mod_cast le_top))
  by_cases hp : p.1 ∈ Icc (-1) (S + 1)
  · have h4 := h1 j (Finset.mem_range.2 (Nat.lt_succ_of_le hjk)) _ (hred p hp)
    rw [iteratedFDeriv_add_int (hper _), iteratedFDeriv_add_int (hper _), dist_comm, dist_eq_norm] at h4
    rw [e]
    refine h4.le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hν))) hε.le)
    exact abs_le.2 ⟨by linarith [hp.1], hp.2⟩
  · rw [e, ((hoff _ h3 p hp).iteratedFDeriv ℝ j).eq_of_nhds, ((hoff _ h00 p hp).iteratedFDeriv ℝ j).eq_of_nhds, sub_self, norm_zero]
    positivity

end Rep

/-! ## 2. The elements -/

/-- Smooth functions which vanish near the points with a weight are of every level. -/
theorem mem_maps_of_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) {O : Set X.S} (hO : IsOpen O) (hWO : W.pts ⊆ O) {f : X.S → F}
    (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f) (h0 : ∀ y ∈ O, f y = 0) : f ∈ W.maps F ℓ hℓ m := by
  refine mem_maps.2 ⟨hf.continuous, fun x hx => h0 x (hWO (Or.inl hx)), fun x y hxy => ?_, fun x hx => ?_, fun x _ => SFT.hloc_of_contMDiff _ (Eventually.of_forall fun z => hf z)⟩
  · rw [h0 x (hWO (W.mem_pts_left hxy)), h0 y (hWO (W.mem_pts_right hxy))]
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hO.mem_nhds (hWO hx))
    refine ⟨φ, hφ, P1WiEnd.congr (EndClass.const (F := F) (k := ℓ + m) (W.w_nonneg m x) (0 : F)) (s₁ := s) fun p hp => ?_⟩
    simp only [h0 _ (hs p hp).2, h0 x (hWO hx)]

variable {O : Set X.S}

/-- **Smooth functions which vanish near the points with a weight and converge with all derivatives converge in the space of maps**, for values in `ℝ`. -/
theorem exists_tendsto_spR (hℓ : 2 ≤ 3) (hO : IsOpen O) (hWO : W.pts ⊆ O) {h : ι → X.S → ℝ} {h₀ : X.S → ℝ} (h0 : ∀ᶠ i in l, ∀ y ∈ O, h i y = 0) (h00 : ∀ y ∈ O, h₀ y = 0)
    (hs : ∀ᶠ i in l, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (h i)) (hs₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ h₀) (hc : ∀ y ∉ O, SmoothConvAt E2 ℝ l h h₀ y) :
    ∃ (v : ι → (W.spR 3 hℓ) 0) (v₀ : (W.spR 3 hℓ) 0), Tendsto v l (𝓝 v₀) ∧ (∀ᶠ i in l, ∀ y, evR hℓ 0 y (v i) = h i y) ∧ ∀ y, evR hℓ 0 y v₀ = h₀ y := by
  classical
  obtain ⟨w₀, k₁, k₂⟩ := W.cov.exists_rep_of_mem (mem_maps_of_smooth (W := W) hℓ 0 hO hWO hs₀ h00)
  have key : ∀ i, ∃ w : (W.cov.blocks 3) 0, (W.cov.blocks 3).toBase 0 w ∈ W.cov.sub hℓ ∧ (ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (h i) → (∀ y ∈ O, h i y = 0) → IsRep hℓ (h i) ((W.cov.blocks 3).toBase 0 w)) := fun i => by
    by_cases hi : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (h i) ∧ ∀ y ∈ O, h i y = 0
    · obtain ⟨w, a, b⟩ := W.cov.exists_rep_of_mem (mem_maps_of_smooth (W := W) hℓ 0 hO hWO hi.1 hi.2)
      exact ⟨w, a, fun _ _ => b⟩
    · exact ⟨w₀, k₁, fun a b => absurd ⟨a, b⟩ hi⟩
  choose w hw1 hw2 using key
  refine ⟨fun i => ⟨w i, hw1 i⟩, ⟨w₀, k₁⟩, ?_, ?_, k₂.val_eq⟩
  swap
  · filter_upwards [hs, h0] with i a b using (hw2 i a b).val_eq
  refine tendsto_subtype_rng.2 ?_
  have hev : ∀ {v : (W.cov.blocks 3) 0} {f : X.S → ℝ}, IsRep hℓ f ((W.cov.blocks 3).toBase 0 v) → ∀ a, (H.val (blk v a) : ℝ × ℝ → ℝ) =ᵐ[CylinderSobolev.cyl] W.cov.rep a f := fun {v f} hv a => by
    refine (evC_ae (two_le hℓ 0) (blk v a)).trans (Eventually.of_forall fun p => ?_)
    have h1 := hv.1 a p
    rw [Cover.ev_toBase] at h1; exact h1
  refine Prod.tendsto_iff _ _ |>.2 ⟨tendsto_pi_nhds.2 fun a => ?_, tendsto_pi_nhds.2 fun x => ?_⟩
  · -- the functions
    change Tendsto (fun i => blk (w i) a) l (𝓝 (blk w₀ a))
    obtain ⟨C, hC, hCb⟩ := exists_H_of_decay (3 + 0) (Neck.δ_nonneg (W.cov.wt a) (W.cov.wt_zero a) (W.cov.wt_mono a) 0) (lt_add_one (W.cov.wt a 0))
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hν : 0 ≤ W.cov.wt a 0 + 1 := by linarith [W.cov.wt_zero a]
    filter_upwards [eventually_rep_le W.cov hO hWO h0 h00 hc a _ hν (3 + 0) (show 0 < ε / (2 * C) by positivity), hs, h0] with i ⟨b1, b2⟩ b3 b4
    have hsm₀ : SmPer (W.cov.rep a h₀) := by
      refine ⟨contDiff_iff_contDiffAt.2 fun p => ?_, rep_add_one a⟩
      exact (pointJetConv_rep (l := l) W.cov (h := fun _ => h₀) hO hWO (Eventually.of_forall fun _ => h00) h00 (fun y _ => smoothConvAt_const (Eventually.of_forall fun z => hs₀ z)) a p).smooth_lim.self_of_nhds
    obtain ⟨u, hu, hub⟩ := hCb _ (ε / (2 * C)) ⟨b1.smooth.sub hsm₀.smooth, fun s t => by rw [b1.periodic, hsm₀.periodic]⟩ (by positivity) b2
    have e : blk (w i) a - blk w₀ a = u := H_ext_ae (by
      filter_upwards [val_sub_ae (blk (w i) a) (blk w₀ a), hev (hw2 i b3 b4) a, hev k₂ a, hu] with x c1 c2 c3 c4
      rw [c1, c2, c3, c4])
    rw [dist_eq_norm, e]
    refine hub.trans_lt ?_
    have : C * (ε / (2 * C)) = ε / 2 := by field_simp
    rw [this]; linarith
  · change Tendsto (fun i => cst (w i) x) l (𝓝 (cst w₀ x))
    have e0 : cst w₀ x = 0 := by
      have := k₂.2 x; rw [cst_toBase] at this; rw [this]; exact h00 _ (hWO x.2)
    rw [e0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs, h0] with i a b
    have := (hw2 i a b).2 x; rw [cst_toBase] at this; rw [this]; exact (b _ (hWO x.2)).symm

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Smooth maps which vanish near the points with a weight and converge with all derivatives converge in the space of maps.** -/
theorem exists_tendsto_sp (hℓ : 2 ≤ 3) (hO : IsOpen O) (hWO : W.pts ⊆ O) {h : ι → X.S → F} {h₀ : X.S → F} (h0 : ∀ᶠ i in l, ∀ y ∈ O, h i y = 0) (h00 : ∀ y ∈ O, h₀ y = 0)
    (hs : ∀ᶠ i in l, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (h i)) (hs₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ h₀) (hc : ∀ y ∉ O, SmoothConvAt E2 F l h h₀ y) :
    ∃ (v : ι → (W.sp F 3 hℓ) 0) (v₀ : (W.sp F 3 hℓ) 0), Tendsto v l (𝓝 v₀) ∧ (∀ᶠ i in l, ∀ y, W.ev F hℓ 0 y (v i) = h i y) ∧ ∀ y, W.ev F hℓ 0 y v₀ = h₀ y := by
  have hco : ∀ i, ContDiff ℝ ∞ fun x : F => (Module.finBasis ℝ F).coord i x := fun i => (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord i)).contDiff
  choose v v₀ h1 h2 h3 using fun i => exists_tendsto_spR (W := W) (l := l) hℓ hO hWO (h := fun n y => (Module.finBasis ℝ F).coord i (h n y)) (h₀ := fun y => (Module.finBasis ℝ F).coord i (h₀ y))
    (h0.mono fun n hn y hy => by rw [hn y hy, map_zero]) (fun y hy => by rw [h00 y hy, map_zero]) (hs.mono fun n hn => (hco i).contMDiff.comp hn) ((hco i).contMDiff.comp hs₀)
    fun y hy => (smoothConvAt_const (g := fun x : F => (Module.finBasis ℝ F).coord i x) (Eventually.of_forall fun x => (hco i).contMDiff x)).comp (hc y hy)
  refine ⟨fun n => show (W.sp F 3 hℓ) 0 from fun i => v i n, show (W.sp F 3 hℓ) 0 from v₀, tendsto_pi_nhds.2 h1, ?_, fun y => ?_⟩
  · filter_upwards [eventually_all.2 h2] with n hn y
    rw [ev_apply, ← (Module.finBasis ℝ F).sum_repr (h n y)]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • _) (hn i y)
  · rw [ev_apply, ← (Module.finBasis ℝ F).sum_repr (h₀ y)]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • _) (h3 i y)

end EndSystem

/-! ## 3. The core of a building -/

/-- **The product with a smooth function.** -/
theorem smoothConvAt_smul {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type} {l : Filter ι} {χ : X.S → ℝ} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ)
    {w : ι → X.S → F} {w₀ : X.S → F} {y : X.S} (h : SmoothConvAt E2 F l w w₀ y) : SmoothConvAt E2 F l (fun i y => χ y • w i y) (fun y => χ y • w₀ y) y := by
  have h1 : SmoothConvAt E2 ℝ l (fun _ => χ) χ y := smoothConvAt_const (Eventually.of_forall fun z => hχ z)
  have j1 := h1.jet
  have j2 := h.jet
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply] at j1 j2
  refine ⟨h1.cont.smul h.cont, h1.tendsto.smul h.tendsto, ?_⟩
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply]
  exact (j1.prodMk j2).smooth_comp (g₂ := fun x : ℝ × F => x.1 • x.2) (Eventually.of_forall fun _ => (contDiff_fst.smul contDiff_snd).contDiffAt)

section Core

open NodedSurface BuildingDisks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (𝔅 : BuildingDisks B) (hB : B.IsBuilding 3 (δ.δ 0).δ)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ι : Type} {l : Filter ι}

/-- **Maps which are smooth and converge with all derivatives off the points with a weight** agree on the core with elements of the space of maps which converge. -/
theorem exists_core_tendsto (hℓ : 2 ≤ 3) {w : ι → (NodedSurface.sigma Y).S → F} {w₀ : (NodedSurface.sigma Y).S → F}
    (hs : ∀ y ∉ (endSystem δ hB).pts, ∀ᶠ p in l ×ˢ 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (w p.1) p.2) (hs₀ : ∀ y ∉ (endSystem δ hB).pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ w₀ y)
    (hc : ∀ y ∉ (endSystem δ hB).pts, SmoothConvAt E2 F l w w₀ y) :
    ∃ (v : ι → ((endSystem δ hB).sp F 3 hℓ) 0) (v₀ : ((endSystem δ hB).sp F 3 hℓ) 0), Tendsto v l (𝓝 v₀) ∧
      (∀ᶠ i in l, ∀ y ∉ deep 𝔅 hB 2, (endSystem δ hB).ev F hℓ 0 y (v i) = w i y) ∧ ∀ y ∉ deep 𝔅 hB 2, (endSystem δ hB).ev F hℓ 0 y v₀ = w₀ y := by
  set O := interior (deep 𝔅 hB 3) with hOdef
  have hO : IsOpen O := isOpen_interior
  have hWO : (endSystem δ hB).pts ⊆ O := fun x hx => mem_interior_iff_mem_nhds.2 (deep_mem_nhds 𝔅 hB hx)
  let χ : (NodedSurface.sigma Y).S → ℝ := fun y => 1 - ptsCut 𝔅 hB 2 y
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_const.sub (contMDiff_ptsCut 𝔅 hB (by norm_num))
  have hχ0 : ∀ y ∈ O, χ y = 0 := fun y hy => by
    have h1 := ptsCut_deep 𝔅 hB (s₀ := 2) (by norm_num) (y := y) (by norm_num; exact interior_subset hy)
    simp only [χ]; rw [h1, sub_self]
  have hχ1 : ∀ y ∉ deep 𝔅 hB 2, χ y = 1 := fun y hy => by simp only [χ]; rw [ptsCut_of_notMem 𝔅 hB hy, sub_zero]
  have hn : ∀ y ∉ O, y ∉ (endSystem δ hB).pts := fun y hy h => hy (hWO h)
  have hsu : ∀ᶠ i in l, ∀ y ∈ Oᶜ, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (w i) y := eventually_forall_of_prod hO.isClosed_compl.isCompact fun y hy => hs y (hn y hy)
  have hsm : ∀ f : (NodedSurface.sigma Y).S → F, (∀ y ∈ Oᶜ, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f y) → ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ fun y => χ y • f y := fun f hf y => by
    by_cases hy : y ∈ O
    · refine contMDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hy] with z hz
      rw [hχ0 z hz, zero_smul]
    · exact (hχ y).smul (hf y hy)
  obtain ⟨v, v₀, h1, h2, h3⟩ := EndSystem.exists_tendsto_sp (W := endSystem δ hB) (l := l) hℓ hO hWO (h := fun i y => χ y • w i y) (h₀ := fun y => χ y • w₀ y)
    (Eventually.of_forall fun i y hy => by rw [hχ0 y hy, zero_smul]) (fun y hy => by rw [hχ0 y hy, zero_smul]) (hsu.mono fun i hi => hsm _ hi) (hsm _ fun y hy => hs₀ y (hn y hy))
    fun y hy => smoothConvAt_smul hχ (hc y (hn y hy))
  refine ⟨v, v₀, h1, ?_, fun y hy => by rw [h3, hχ1 y hy, one_smul]⟩
  filter_upwards [h2] with i hi y hy
  rw [hi, hχ1 y hy, one_smul]

end Core

end SFT
