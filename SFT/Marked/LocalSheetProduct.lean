import SFT.Marked.SheetFamilyImage
import SFT.Marked.SheetGerm

/-!
# The integrals over the sheets of a face with two floors, near a point

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.2, 9.3 and 9.5; Fish–Hofer, arXiv 1808.07147, Lectures 14.1 and 15.1, for the
faces with two floors.

* **`dom_mem_nhds`**: if the tangent vectors of a submanifold `N` at `y` are reduced, then the image of `N` in a graph chart is a neighbourhood of the
  parameter of `y`. This holds for the interior points of the sheets and for the points of the boundary sheets.
* **`IsSheetMap.regularAt_imageSheet`**: so `F(y)` is an interior point of the sheet `F(N)`, with continuous derivative.
* `prodFrames ε O O'`: the frames of `E × E'` which are positive for the product orientation, up to the sign `ε`, if `O` and `O'` are the positive frames of two oriented
  spaces; the dimension `0` is allowed. **`Sheet.posFrames_signed_prod`**: these are the positive frames of a product of two sheets.
* **`exists_local_product`**: let submanifolds `Nᵢ` through `x` with weights `σᵢ`, and `Mⱼ`, `M'ₖ` through `f(x)`, `f'(x)` with weights `τⱼ, ρₖ > 0`, be given, and let at
  the points `a` of the `Nᵢ` near `x` the weighted oriented tangents of the `Nᵢ` be carried by `(Tf, Tf')` to `ε` times the products of those of the `Mⱼ` at `f(a)` and the `M'ₖ` at `f'(a)`.
  Let `(f, f')` be injective on `⋃ᵢ Nᵢ`. Then `∑ᵢ σᵢ ∫_{Nᵢ ∩ (f, f')⁻¹(K × L)} f^*α ∧ f'^*β = ε (∑ⱼ τⱼ ∫_{Mⱼ ∩ K} α)(∑ₖ ρₖ ∫_{M'ₖ ∩ L} β)` for small `K` and `L`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid

noncomputable section

universe u

namespace SFT

/-! ## 1. Interior points -/

section Interior

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {N : Set X}

/-- **A submanifold whose tangent vectors at `y` are reduced has no boundary near `y`**: the parameters of `N` in a graph chart form a neighbourhood of that of `y`. -/
theorem dom_mem_nhds (c : P.GraphChart n N) (hN : P.IsSmoothSubmanifold N) {y : X} (hy : y ∈ N) (hred : ∀ α ∈ P.submanifoldTangent N y, P.IsReducedVec y α) :
    c.dom ∈ 𝓝 (c.coord y) := by
  have hyφ := c.subset_source hy
  set d := hN.data hy
  have hyd : y ∈ d.V := hN.mem_data_V hy
  obtain ⟨t, ht, htp⟩ := exists_plusRetraction c.isChart d hy hyd
  obtain ⟨hz, hyt, hT⟩ := chartTangent_eq_range c.isChart d ht hy hyd hyφ
  have hTL : range (scDeriv t.U t (levelLift c.φ 1 y)) = range (c.L y) := hT.symm.trans (c.range_L y hy).symm
  let Q : c.φ.model.E 0 →L[ℝ] c.φ.model.E 0 := (c.L y).comp c.p
  have hpL := c.p_L y hy
  -- small multiples of the tangent vectors stay in the quadrant
  obtain ⟨k, W, T, hC⟩ := c.φ.model.isPartialQuadrant
  let c' : P.PresentedChart y := ⟨c.φ, c.isChart, hyφ, k, W, T, hC⟩
  have hyC : c.φ y ∈ T 0 ⁻¹' quadrant k W 0 := hC ▸ (by obtain ⟨O, -, hO⟩ := t.relOpen.relOpen; exact (hO.subset (t.retract_subset hyt)).2)
  have hcone : ∃ s > (0 : ℝ), ∀ h' ∈ range (c.L y), ‖h'‖ ≤ 2 → c.φ y + s • h' ∈ c.φ.model.C := by
    have h1 : ∀ i, Continuous fun v : c.φ.model.E 0 => (T 0 v).1 i := fun i => (continuous_apply i).comp (continuous_fst.comp (T 0).continuous)
    have h2 : ∀ᶠ v in 𝓝 (0 : c.φ.model.E 0), ∀ i, (T 0 (c.φ y)).1 i ≠ 0 → 0 < (T 0 (c.φ y + v)).1 i := eventually_all.2 fun i => by
      by_cases hi : (T 0 (c.φ y)).1 i = 0
      · exact .of_forall fun _ h => absurd hi h
      · have h3 : 0 < (T 0 (c.φ y + 0)).1 i := by rw [add_zero]; exact lt_of_le_of_ne (hyC i) (Ne.symm hi)
        filter_upwards [((h1 i).comp (continuous_const.add continuous_id)).continuousAt.eventually_const_lt h3] with v hv _ using hv
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨r / 4, by positivity, fun h' hh' hn => ?_⟩
    have h4 : dist ((r / 4) • h') 0 < r := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith
    have h5 : c.φ y + (r / 4) • h' ∈ T 0 ⁻¹' quadrant k W 0 := fun i => by
      by_cases hi : (T 0 (c.φ y)).1 i = 0
      · obtain ⟨α, hα, rfl⟩ := (c.range_L y hy ▸ hh' : h' ∈ P.chartTangent c.isChart N y)
        have h6 := (mem_minimalSubspaceWith T).1 ((isReducedVec_iff c' hα.1).1 (hred α hα)) i hi
        have h7 : (T 0 (c.φ y + (r / 4) • chartVec c.isChart α)).1 i = (T 0 (c.φ y)).1 i + (r / 4) * (T 0 (chartVec c.isChart α)).1 i := by
          rw [map_add, map_smul]; rfl
        exact (h7.trans (by rw [hi]; erw [h6]; ring)).ge
      · exact (h3 h4 i hi).le
    rw [hC]; exact h5
  obtain ⟨s, hs, hcone⟩ := hcone
  obtain ⟨t₀, ht₀, hgr⟩ := ScRetraction.exists_graph_unif htp (z := levelLift c.φ 1 y) (by rw [hz]; exact hyt) Q (fun v => hTL ▸ mem_range_self _)
    (fun v hv => by obtain ⟨w, rfl⟩ := hTL ▸ hv; exact congrArg (c.L y) (hpL w)) one_pos hs one_pos
  refine Metric.mem_nhds_iff.2 ⟨t₀ / (‖c.L y‖ + 1), by positivity, fun u hu => ?_⟩
  by_cases hu0 : u = c.coord y
  · rw [hu0]; exact c.coord_mem_dom hy
  set w := u - c.coord y with hw
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hu0)
  set τ := (‖c.L y‖ + 1) * ‖w‖ with hτ
  have hτ0 : 0 < τ := by positivity
  have hτt : τ < t₀ := by
    rw [Metric.mem_ball, dist_eq_norm, ← hw, lt_div_iff₀ (by positivity)] at hu
    rw [hτ, mul_comm]; exact hu
  have hn : ‖τ⁻¹ • c.L y w‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ0.le, inv_mul_le_iff₀ hτ0, mul_one]
    exact ((c.L y).le_opNorm w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨a, ha, hQ, -⟩ := hgr (τ⁻¹ • c.L y w) (hTL ▸ ⟨τ⁻¹ • w, map_smul _ _ _⟩) hn (fun h' hh' hd => by
    rw [hz]
    refine hcone h' (hTL ▸ hh') ?_
    calc ‖h'‖ = ‖(h' - τ⁻¹ • c.L y w) + τ⁻¹ • c.L y w‖ := by rw [sub_add_cancel]
      _ ≤ 1 + 1 := (norm_add_le _ _).trans (add_le_add hd hn)
      _ = 2 := by norm_num) τ hτ0 hτt
  rw [ht] at ha
  obtain ⟨b, ⟨-, hb⟩, rfl⟩ := ha
  refine ⟨b, hb, ?_⟩
  have h1 := congrArg c.p hQ
  rw [hz, smul_smul, mul_inv_cancel₀ hτ0.ne', one_smul, hpL] at h1
  have h2 : c.p (c.φ b) - c.p (c.φ y) = w := (map_sub c.p _ _).symm.trans ((hpL _).symm.trans h1)
  exact (sub_eq_iff_eq_add.1 h2).trans (sub_add_cancel u (c.coord y))

variable {F : X → G} {T : P.TangentSpace → G} {c : P.GraphChart n N}

/-- **The image of an interior point is an interior point of the image sheet.** -/
theorem IsSheetMap.regularAt_imageSheet (h : IsSheetMap c F T) (g : X → P.OrTangent) {y : X} (hy : y ∈ N) (hred : ∀ α ∈ P.submanifoldTangent N y, P.IsReducedVec y α)
    (hT : ContAlong P N T y) : (h.imageSheet g).RegularAt (F y) := by
  have hd := dom_mem_nhds c h.dim.1 hy hred
  refine ⟨c.coord y, c.coord_mem_dom hy, h.φ_imageSheet g hy, hd, ?_⟩
  have hq : Tendsto c.q (𝓝 (c.coord y)) (𝓝[N] y) := by
    have h1 := c.continuousOn_q _ (c.coord_mem_dom hy)
    rw [ContinuousWithinAt, c.q_coord' hy, nhdsWithin_eq_nhds.2 hd] at h1
    exact tendsto_nhdsWithin_iff.2 ⟨h1, Filter.eventually_of_mem hd fun u hu => c.q_mem hu⟩
  have hfr : ∀ i, Tendsto (fun a => T (c.tvec a i)) (𝓝[N] y) (𝓝 (T (c.tvec y i))) := fun i =>
    hT c.φ c.isChart (c.subset_source hy) (fun a => c.tvec a i) (eventually_nhdsWithin_of_forall fun a ha => levelVal_tangentProj_of_mem (c.tvec_mem ha i))
      ((((c.continuousOn_L y hy).clm_apply continuousWithinAt_const).congr (fun a ha => c.chartVec_tvec ha i) (c.chartVec_tvec hy i) :
        ContinuousWithinAt (fun a => chartVec c.isChart (c.tvec a i)) N y))
  have hb : ∀ i, ContinuousAt (fun u => (h.imageSheet g).dφ u (parBasis n i)) (c.coord y) := fun i => by
    have h1 : ∀ a ∈ N, (h.imageSheet g).dφ (c.coord a) (parBasis n i) = T (c.tvec a i) := fun a ha => congrFun (h.frame_imageSheet g ha) i
    rw [ContinuousAt, h1 y hy]
    exact ((hfr i).comp hq).congr' (Filter.eventually_of_mem hd fun u hu => by
      have h2 := h1 _ (c.q_mem hu)
      rw [c.coord_q hu] at h2
      exact h2.symm)
  refine (continuousAt_clm_apply (𝕜 := ℝ)).2 fun v => ?_
  have h1 : ∀ u, (h.imageSheet g).dφ u v = ∑ i, (parBasis n).repr v i • (h.imageSheet g).dφ u (parBasis n i) := fun u => by
    conv_lhs => rw [← (parBasis n).sum_repr v]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  simp only [h1]
  exact tendsto_finsetSum _ fun i _ => (hb i).const_smul _

end Interior

/-! ## 2. The positive frames of a product -/

section Frames

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {m p q : ℕ}

/-- `a` is a frame with the sign `s` for the orientation with positive frames `O`. The sign `-1` is only used in the dimension `0`, where the negative orientation has no positive frame. -/
def IsSigned (O : Set (Fin m → E)) (a : Fin m → E) (s : ℝ) : Prop := (s = 1 ∧ a ∈ O) ∨ (s = -1 ∧ m = 0 ∧ a ∉ O)

/-- The frame `(a, b)` of a product. -/
def appendFrame (a : Fin p → E) (b : Fin q → E') : Fin (p + q) → E × E' := Fin.append (fun i => (a i, 0)) fun j => (0, b j)

/-- **The positive frames of the product orientation, multiplied by `ε`.** -/
def prodFrames (ε : ℝ) (O : Set (Fin p → E)) (O' : Set (Fin q → E')) : Set (Fin (p + q) → E × E') :=
  {v | ∃ a b s s', IsSigned O a s ∧ IsSigned O' b s' ∧ ∃ L : Par (p + q) →L[ℝ] Par (p + q), 0 < ε * (s * s') * L.det ∧ v = fun i => ∑ j, L (parBasis (p + q) i) j • appendFrame a b j}

namespace Sheet

theorem exists_isSigned (S : Sheet E m) {u : Par m} (hu : u ∈ S.dom) :
    ∃ (L : Par m →L[ℝ] Par m) (s : ℝ), IsSigned (S.posFrames (S.φ u)) (fun i => S.dφ u (L (parBasis m i))) s ∧ 0 < s * S.sgn u * L.det := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hd : ∀ L : Par 0 →L[ℝ] Par 0, L.det = 1 := fun L => LinearMap.det_eq_one_of_finrank_eq_zero (by simp) _
    by_cases h : (fun i => S.dφ u (ContinuousLinearMap.id ℝ _ (parBasis 0 i))) ∈ S.posFrames (S.φ u)
    · obtain ⟨w, hw, hwu, L, hL, -⟩ := id h
      rw [S.injOn_φ hw hu hwu, hd] at hL
      exact ⟨ContinuousLinearMap.id ℝ _, 1, Or.inl ⟨rfl, h⟩, by rw [hd, one_mul]; exact hL⟩
    · refine ⟨ContinuousLinearMap.id ℝ _, -1, Or.inr ⟨rfl, rfl, h⟩, ?_⟩
      rcases S.sgn_eq u hu with h1 | h1
      · exact absurd ⟨u, hu, rfl, _, by rw [hd, h1]; norm_num, rfl⟩ h
      · rw [hd, h1]; norm_num
  · obtain ⟨v, w, hw, hwu, L, hL, rfl⟩ := S.exists_mem_posFrames hm hu
    obtain rfl := S.injOn_φ hw hu hwu
    exact ⟨L, 1, Or.inl ⟨rfl, w, hw, rfl, L, hL, rfl⟩, by rwa [one_mul]⟩

theorem IsSigned.exists_clm {S : Sheet E m} {u : Par m} (hu : u ∈ S.dom) {a : Fin m → E} {s : ℝ} (h : IsSigned (S.posFrames (S.φ u)) a s) :
    ∃ L : Par m →L[ℝ] Par m, (a = fun i => S.dφ u (L (parBasis m i))) ∧ 0 < s * S.sgn u * L.det := by
  rcases h with ⟨rfl, w, hw, hwu, L, hL, rfl⟩ | ⟨rfl, rfl, h⟩
  · obtain rfl := S.injOn_φ hw hu hwu
    exact ⟨L, rfl, by rwa [one_mul]⟩
  · have hd : ∀ L : Par 0 →L[ℝ] Par 0, L.det = 1 := fun L => LinearMap.det_eq_one_of_finrank_eq_zero (by simp) _
    refine ⟨ContinuousLinearMap.id ℝ _, Subsingleton.elim _ _, ?_⟩
    rcases S.sgn_eq u hu with h1 | h1
    · exact absurd ⟨u, hu, rfl, ContinuousLinearMap.id ℝ _, by rw [hd, h1]; norm_num, Subsingleton.elim _ _⟩ h
    · rw [hd, h1]; norm_num

theorem pos_of_sq_mul_pos {r t : ℝ} (h : 0 < r ^ 2 * t) : 0 < t := by
  by_contra hc
  exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (not_lt.1 hc)))

/-- `L₀ × L₁` on `ℝ^{p+q}`. -/
def blockP (L₀ : Par p →L[ℝ] Par p) (L₁ : Par q →L[ℝ] Par q) : Par (p + q) →L[ℝ] Par (p + q) := (joinP p q).comp ((L₀.comp (fstP p q)).prod (L₁.comp (sndP p q)))

theorem fstP_joinP (u : Par p) (u' : Par q) : fstP p q (joinP p q (u, u')) = u := by ext i; exact Fin.append_left _ _ i

theorem sndP_joinP (u : Par p) (u' : Par q) : sndP p q (joinP p q (u, u')) = u' := by ext i; exact Fin.append_right _ _ i

theorem det_blockP (L₀ : Par p →L[ℝ] Par p) (L₁ : Par q →L[ℝ] Par q) : (blockP L₀ L₁).det = L₀.det * L₁.det := by
  let e : (Par p × Par q) ≃ₗ[ℝ] Par (p + q) :=
    { (joinP p q : (Par p × Par q) →ₗ[ℝ] Par (p + q)) with
      invFun := fun x => (fstP p q x, sndP p q x)
      left_inv := fun x => Prod.ext (fstP_joinP _ _) (sndP_joinP _ _)
      right_inv := joinP_split }
  have h1 : (blockP L₀ L₁ : Par (p + q) →ₗ[ℝ] Par (p + q)) = (e : (Par p × Par q) →ₗ[ℝ] Par (p + q)) ∘ₗ ((L₀ : Par p →ₗ[ℝ] Par p).prodMap (L₁ : Par q →ₗ[ℝ] Par q)) ∘ₗ (e.symm : Par (p + q) →ₗ[ℝ] Par p × Par q) := rfl
  change LinearMap.det (blockP L₀ L₁ : Par (p + q) →ₗ[ℝ] Par (p + q)) = LinearMap.det (L₀ : Par p →ₗ[ℝ] Par p) * LinearMap.det (L₁ : Par q →ₗ[ℝ] Par q)
  rw [h1, LinearMap.det_conj, LinearMap.det_prodMap]

/-- **The positive frames of a product of two sheets**, with the orientation multiplied by `ε`. -/
theorem posFrames_signed_prod (S : Sheet E p) (S' : Sheet E' q) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {y : E} {y' : E'} (hy : y ∈ S.carrier) (hy' : y' ∈ S'.carrier) :
    ((S.prod S').signed hε).posFrames (y, y') = prodFrames ε (S.posFrames y) (S'.posFrames y') := by
  obtain ⟨u, hu, rfl⟩ := hy
  obtain ⟨u', hu', rfl⟩ := hy'
  set x := joinP p q (u, u') with hx
  have hxu : fstP p q x = u := fstP_joinP u u'
  have hxu' : sndP p q x = u' := sndP_joinP u u'
  have hxd : x ∈ (S.prod S').dom := ⟨by change fstP p q x ∈ _; rwa [hxu], by change sndP p q x ∈ _; rwa [hxu']⟩
  have hxφ : (S.prod S').φ x = (S.φ u, S'.φ u') := Prod.ext (congrArg S.φ hxu) (congrArg S'.φ hxu')
  have hsgn : (S.prod S').sgn x = S.sgn u * S'.sgn u' := by change S.sgn (fstP p q x) * S'.sgn (sndP p q x) = _; rw [hxu, hxu']
  -- the frame `(a, b)` in the parameters of the product
  have hfr : ∀ (L₀ : Par p →L[ℝ] Par p) (L₁ : Par q →L[ℝ] Par q) (w : Par (p + q)), ∑ j, w j • appendFrame (fun i => S.dφ u (L₀ (parBasis p i))) (fun i => S'.dφ u' (L₁ (parBasis q i))) j = (S.prod S').dφ x (blockP L₀ L₁ w) := by
    intro L₀ L₁ w
    have k1 : ∀ {m : ℕ} (w : Par m), w = ∑ i, w i • parBasis m i := fun w => by
      conv_lhs => rw [← (parBasis _).sum_repr w]
      rfl
    have k2 : (S.prod S').dφ x (blockP L₀ L₁ w) = (S.dφ u (L₀ (fstP p q w)), S'.dφ u' (L₁ (sndP p q w))) := by
      change (S.dφ (fstP p q x) (fstP p q (joinP p q (L₀ (fstP p q w), L₁ (sndP p q w)))), S'.dφ (sndP p q x) (sndP p q (joinP p q (L₀ (fstP p q w), L₁ (sndP p q w))))) = _
      rw [hxu, hxu', fstP_joinP, sndP_joinP]
    rw [k2, Fin.sum_univ_add]
    simp only [appendFrame, Fin.append_left, Fin.append_right]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
      simp only [Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]
      conv_rhs => rw [k1 (fstP p q w)]
      simp only [map_sum, map_smul, fstP_apply]
    · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
      simp only [Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]
      conv_rhs => rw [k1 (sndP p q w)]
      simp only [map_sum, map_smul, sndP_apply]
  ext v
  constructor
  · rintro ⟨x', hx', hxx, L, hL, rfl⟩
    obtain rfl : x' = x := (S.prod S').injOn_φ hx' hxd (hxx.trans hxφ.symm)
    obtain ⟨L₀, s, h1, h2⟩ := S.exists_isSigned hu
    obtain ⟨L₁, s', h3, h4⟩ := S'.exists_isSigned hu'
    have hB : (blockP L₀ L₁).det ≠ 0 := by
      rw [det_blockP]; exact mul_ne_zero (fun h0 => by rw [h0, mul_zero] at h2; exact lt_irrefl _ h2) fun h0 => by rw [h0, mul_zero] at h4; exact lt_irrefl _ h4
    let B := (blockP L₀ L₁).toContinuousLinearEquivOfDetNeZero hB
    have hBB : ∀ w, blockP L₀ L₁ (B.symm w) = w := B.apply_symm_apply
    let L' : Par (p + q) →L[ℝ] Par (p + q) := (B.symm : Par (p + q) →L[ℝ] Par (p + q)).comp L
    have hd : (blockP L₀ L₁).det * L'.det = L.det := by
      have h5 : (blockP L₀ L₁ : Par (p + q) →ₗ[ℝ] Par (p + q)) ∘ₗ (L' : Par (p + q) →ₗ[ℝ] Par (p + q)) = (L : Par (p + q) →ₗ[ℝ] Par (p + q)) := LinearMap.ext fun w => hBB (L w)
      exact (LinearMap.det_comp _ _).symm.trans (congrArg LinearMap.det h5)
    refine ⟨_, _, s, s', h1, h3, L', ?_, funext fun i => ?_⟩
    · have hL' : 0 < ε * (S.sgn u * S'.sgn u') * ((L₀.det * L₁.det) * L'.det) := by rw [← det_blockP, hd, ← hsgn]; exact hL
      have h6 := mul_pos (mul_pos h2 h4) hL'
      have h7 : s * S.sgn u * L₀.det * (s' * S'.sgn u' * L₁.det) * (ε * (S.sgn u * S'.sgn u') * (L₀.det * L₁.det * L'.det)) = (S.sgn u * S'.sgn u' * (L₀.det * L₁.det)) ^ 2 * (ε * (s * s') * L'.det) := by ring
      rw [h7] at h6
      exact pos_of_sq_mul_pos h6
    · rw [hfr]; exact congrArg ((S.prod S').dφ x) (hBB _).symm
  · rintro ⟨a, b, s, s', h1, h3, L, hL, rfl⟩
    obtain ⟨L₀, rfl, h2⟩ := IsSigned.exists_clm hu h1
    obtain ⟨L₁, rfl, h4⟩ := IsSigned.exists_clm hu' h3
    refine ⟨x, hxd, hxφ, (blockP L₀ L₁).comp L, ?_, funext fun i => hfr _ _ _⟩
    have hd : ((blockP L₀ L₁).comp L).det = (L₀.det * L₁.det) * L.det := by rw [← det_blockP]; exact LinearMap.det_comp _ _
    rw [hd]
    change 0 < ε * (S.prod S').sgn x * _
    rw [hsgn]
    have h6 := mul_pos (mul_pos h2 h4) hL
    have h8 : ∀ {t : ℝ}, 0 < (s * s') * t * (s * s') → 0 < t := fun {t} ht => by
      have : (s * s') * t * (s * s') = (s * s') ^ 2 * t := by ring
      rw [this] at ht; exact pos_of_sq_mul_pos ht
    exact h8 (by calc (0 : ℝ) < _ := h6
      _ = _ := by ring)

end Sheet

end Frames

/-! ## 3. The local product formula for sheets -/

section Local

variable {X Y Y' : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {Q' : MPolyfold Y'} {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {p q : ℕ}
  {ι κ κ' : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Fintype κ'] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']

open Classical in
/-- **The local product formula for sheets.** The submanifolds `N i` of `X` have the parameters `h i` through the pair of maps `(ψ ∘ f, ψ' ∘ f')`, the submanifolds `M j` of `Y` and `M' k` of `Y'` have the parameters `hM j`, `hM' k`
through `ψ`, `ψ'`. If the weighted oriented tangents of the `N i` at each point `a` are `ε` times the products of those of the `M j` at `f(a)` and of the `M' k` at `f'(a)`, and if `(ψ ∘ f, ψ' ∘ f')` is injective on `⋃ᵢ N i`, then for small sets
`K`, `L` the integral of `pr₁^*α ∧ pr₂^*β` over the `N i` is `ε` times the product of the integrals. All dimensions `p, q ≥ 0` are allowed. -/
theorem exists_local_product {f : X → Y} {f' : X → Y'} {ψ : Y → G} {ψ' : Y' → G'} {N : ι → Set X} {c : ∀ i, P.GraphChart (p + q) (N i)} {T : P.TangentSpace → G × G'}
    (h : ∀ i, IsSheetMap (c i) (fun a => (ψ (f a), ψ' (f' a))) T) (o : ∀ i, P.SubmanifoldOrientation (N i) (p + q)) (σ : ι → ℝ)
    {M : κ → Set Y} {cM : ∀ j, Q.GraphChart p (M j)} {Tψ : Q.TangentSpace → G} (hM : ∀ j, IsSheetMap (cM j) ψ Tψ) (oM : ∀ j, Q.SubmanifoldOrientation (M j) p) {τ : κ → ℝ} (hτ : ∀ j, 0 < τ j)
    {M' : κ' → Set Y'} {cM' : ∀ k, Q'.GraphChart q (M' k)} {Tψ' : Q'.TangentSpace → G'} (hM' : ∀ k, IsSheetMap (cM' k) ψ' Tψ') (oM' : ∀ k, Q'.SubmanifoldOrientation (M' k) q) {ρ : κ' → ℝ} (hρ : ∀ k, 0 < ρ k)
    {x : X} (hx : ∀ i, x ∈ N i) (hxM : ∀ j, f x ∈ M j) (hxM' : ∀ k, f' x ∈ M' k) (hT : ∀ i, ContAlong P (N i) T x) (hTψ : ∀ j, ContAlong Q (M j) Tψ (f x)) (hTψ' : ∀ k, ContAlong Q' (M' k) Tψ' (f' x))
    (hred : ∀ i, ∀ α ∈ P.submanifoldTangent (N i) x, P.IsReducedVec x α) (hredM : ∀ j, ∀ α ∈ Q.submanifoldTangent (M j) (f x), Q.IsReducedVec (f x) α) (hredM' : ∀ k, ∀ α ∈ Q'.submanifoldTangent (M' k) (f' x), Q'.IsReducedVec (f' x) α)
    {U : Set Y} (hψ : InjOn ψ U) (hMU : ∀ j, M j ⊆ U) (hfU : ∀ i, ∀ a ∈ N i, f a ∈ U) {U' : Set Y'} (hψ' : InjOn ψ' U') (hMU' : ∀ k, M' k ⊆ U') (hfU' : ∀ i, ∀ a ∈ N i, f' a ∈ U')
    (hinj : InjOn (fun a => (ψ (f a), ψ' (f' a))) (⋃ i, N i)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hpt : ∀ a ∈ ⋃ i, N i, ∀ S : Set (Fin (p + q) → G × G'), (∑ i, if a ∈ N i ∧ (fun (v : Fin (p + q) → P.TangentSpace) l => T (v l)) '' (o i).frames a = S then σ i else 0) =
      ∑ z : κ × κ', if (f a ∈ M z.1 ∧ f' a ∈ M' z.2) ∧ prodFrames ε ((fun (v : Fin p → Q.TangentSpace) l => Tψ (v l)) '' (oM z.1).frames (f a)) ((fun (v : Fin q → Q'.TangentSpace) l => Tψ' (v l)) '' (oM' z.2).frames (f' a)) = S
        then τ z.1 * ρ z.2 else 0) :
    ∃ W ∈ 𝓝 (ψ (f x)), ∃ W' ∈ 𝓝 (ψ' (f' x)), ∀ (α : G → G [⋀^Fin p]→ₗ[ℝ] ℝ) (β : G' → G' [⋀^Fin q]→ₗ[ℝ] ℝ) {K : Set G} {L : Set G'}, K ⊆ W → L ⊆ W' → MeasurableSet K → MeasurableSet L →
      (∀ i, IntegrableOn (((h i).imageSheet (o i).tangent).dens (extProd rfl α β)) (((h i).imageSheet (o i).tangent).par (K ×ˢ L))) →
      (∀ j, IntegrableOn (((hM j).imageSheet (oM j).tangent).dens α) (((hM j).imageSheet (oM j).tangent).par K)) →
      (∀ k, IntegrableOn (((hM' k).imageSheet (oM' k).tangent).dens β) (((hM' k).imageSheet (oM' k).tangent).par L)) →
        ∑ i, σ i * ((h i).imageSheet (o i).tangent).integ (extProd rfl α β) (K ×ˢ L) =
          ε * ((∑ j, τ j * ((hM j).imageSheet (oM j).tangent).integ α K) * ∑ k, ρ k * ((hM' k).imageSheet (oM' k).tangent).integ β L) := by
  have key : ∀ a ∈ ⋃ i, N i, Sheet.tangentWeight (fun i => (h i).imageSheet (o i).tangent) σ (ψ (f a), ψ' (f' a)) =
      Sheet.tangentWeight (fun z : κ × κ' => (((hM z.1).imageSheet (oM z.1).tangent).prod ((hM' z.2).imageSheet (oM' z.2).tangent)).signed hε) (fun z => τ z.1 * ρ z.2) (ψ (f a), ψ' (f' a)) := by
    intro a ha
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 ha
    funext S
    refine (tangentWeight_imageSheet h o σ hinj ha S).trans ((hpt a ha S).trans ?_)
    unfold Sheet.tangentWeight
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : ψ (f a) ∈ ((hM z.1).imageSheet (oM z.1).tangent).carrier ↔ f a ∈ M z.1 := by
      rw [(hM z.1).carrier_imageSheet]
      exact ⟨fun ⟨b, hb, hba⟩ => hψ (hMU _ hb) (hfU i₀ a hi₀) hba ▸ hb, mem_image_of_mem ψ⟩
    have h2 : ψ' (f' a) ∈ ((hM' z.2).imageSheet (oM' z.2).tangent).carrier ↔ f' a ∈ M' z.2 := by
      rw [(hM' z.2).carrier_imageSheet]
      exact ⟨fun ⟨b, hb, hba⟩ => hψ' (hMU' _ hb) (hfU' i₀ a hi₀) hba ▸ hb, mem_image_of_mem ψ'⟩
    have h3 : (ψ (f a), ψ' (f' a)) ∈ ((((hM z.1).imageSheet (oM z.1).tangent).prod ((hM' z.2).imageSheet (oM' z.2).tangent)).signed hε).carrier ↔ f a ∈ M z.1 ∧ f' a ∈ M' z.2 := by
      change _ ∈ (((hM z.1).imageSheet (oM z.1).tangent).prod ((hM' z.2).imageSheet (oM' z.2).tangent)).carrier ↔ _
      rw [Sheet.carrier_prod]
      exact and_congr h1 h2
    refine if_congr (Iff.trans (and_congr_right fun hz => ?_) (and_congr_left' h3.symm)) rfl rfl
    rw [Sheet.posFrames_signed_prod _ _ hε (h1.2 hz.1) (h2.2 hz.2), (hM z.1).posFrames_imageSheet (oM z.1) hz.1, (hM' z.2).posFrames_imageSheet (oM' z.2) hz.2]
  refine Sheet.exists_sum_integ_eq_prod hε (fun i => (h i).regularAt_imageSheet _ (hx i) (hred i) (hT i)) (fun j => (hM j).regularAt_imageSheet _ (hxM j) (hredM j) (hTψ j))
    (fun k => (hM' k).regularAt_imageSheet _ (hxM' k) (hredM' k) (hTψ' k)) hτ hρ (key x (mem_iUnion.2 ⟨Classical.arbitrary ι, hx _⟩)) (.of_forall fun y hy => ?_)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  rw [(h i).carrier_imageSheet] at hi
  obtain ⟨a, ha, rfl⟩ := hi
  exact key a (mem_iUnion.2 ⟨i, ha⟩)

end Local

end SFT
