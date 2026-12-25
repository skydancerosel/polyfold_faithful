import SFT.Building.ChartFrame
import SFT.Building.EndTrivialization
import SFT.Building.MapAsymptotic

/-!
# The trivialization of `(a, u)^* T(ℝ × Q)` at an end, from a chart around the limit loop

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 to 11.3 and 18; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

* `CylEndAt.eventually_mem`: near the end the map `u` has values in a given neighbourhood of the limit loop.
* **`CylEndAt.exists_endTriv`**: let `(a, u)` be asymptotic at `x` to the holomorphic cylinder `(A s + c, q(t))`, let `κ` be a chart of `Q` around the loop `q`, and let `J₀` be `J̃` in the chart.
  Then the operator of the map has at `x` a trivialization `EndTriv` with this `J₀` and `V(s, t) = (a - A s - c, κ(u))`, with all weights: the rest decays with all derivatives.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)
open SFT.Filler (chartD IsDiffeoChart)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {X : NodedSurface} {W : EndSystem X}
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] [DecidableEq I] {Φ : Q → I → ℝ}
  (𝒜 : Ambient J Φ) {ι : Type} [Fintype ι] {a : X.S → ℝ} {u : X.S → Q} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}

theorem isCompact_loop (h1 : CylEndAt W J.Jtilde a u x φ A c q) : IsCompact (range q) := by
  have h2 : Function.Periodic q 1 := h1.per
  rw [← h2.image_Icc one_pos 0]
  exact isCompact_Icc.image h1.smooth.continuous

include 𝒜 in
/-- **Near the end the map has values near the loop.** -/
theorem CylEndAt.eventually_mem (h1 : CylEndAt W J.Jtilde a u x φ A c q) (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u y) {U : Set Q} (hU : IsOpen U) (hq : range q ⊆ U) :
    ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → u (X.polar φ p) ∈ U := by
  have hc := 𝒜.emb.isClosedEmbedding
  have hK := (isCompact_loop h1).image hc.continuous
  have hd : Disjoint (Φ '' range q) (Φ '' Uᶜ) := (disjoint_image_iff hc.injective).2 (disjoint_compl_right_iff_subset.2 hq)
  obtain ⟨ε, hε, h2⟩ := hd.exists_thickenings hK (hc.isClosedMap _ hU.isClosed_compl)
  obtain ⟨s, hs⟩ := (h1.asy_emb 𝒜 hu).eventually_lt (fun m => W.w_pos m x) hε
  refine ⟨s, fun p hp => not_not.1 fun h3 => ?_⟩
  have k1 : Φ (u (X.polar φ p)) ∈ thickening ε (Φ '' range q) := mem_thickening_iff.2 ⟨Φ (q p.2), mem_image_of_mem _ (mem_range_self _), by rw [dist_eq_norm]; exact hs p hp⟩
  have k2 : Φ (u (X.polar φ p)) ∈ thickening ε (Φ '' Uᶜ) := self_subset_thickening hε _ (mem_image_of_mem _ h3)
  exact Set.disjoint_left.1 h2 k1 k2

namespace ChartFrame

variable {𝒜} {κ : OpenPartialHomeomorph Q (ι → ℝ)} {J₀ : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} {K : Set Q} (C : ChartFrame (J := J) (Φ := Φ) κ J₀ K)

variable (𝒜) in
/-- The rest of the trivialization as a function of `Φ ∘ u`, `∂_s Λ'`, `∂_t Λ'`, the term of order zero, and `∂_t V`. -/
def restFn (p : (I → ℝ) × (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (ℝ × (I → ℝ) →L[ℝ] ℝ × (I → ℝ)) × Orbit.Tgt ι) : Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι :=
  (1 / 2 : ℝ) • ((C.Λ 𝒜 p.1 ∘L 𝒜.aP p.1) ∘L p.2.1 + (C.Λ 𝒜 p.1 ∘L 𝒜.aK p.1) ∘L p.2.2.1) + C.Λ 𝒜 p.1 ∘L p.2.2.2.1 ∘L C.Λ' p.1 -
    (1 / 2 : ℝ) • ((fderiv ℝ J₀ (C.G p.1)).flip p.2.2.2.2 ∘L ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))

variable (𝒜) in
lemma smooth_restFn (hJ : ContDiff ℝ ∞ J₀) : ContDiff ℝ ∞ (C.restFn 𝒜) := by
  have hL := (C.smooth_Λ 𝒜).comp (contDiff_fst (𝕜 := ℝ) (E := I → ℝ) (F := (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (ℝ × (I → ℝ) →L[ℝ] ℝ × (I → ℝ)) × Orbit.Tgt ι) (n := ∞))
  have hL' := C.smooth_Λ'.comp (contDiff_fst (𝕜 := ℝ) (E := I → ℝ) (F := (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (ℝ × (I → ℝ) →L[ℝ] ℝ × (I → ℝ)) × Orbit.Tgt ι) (n := ∞))
  have hP := 𝒜.contDiff_aP.comp (contDiff_fst (𝕜 := ℝ) (E := I → ℝ) (F := (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (ℝ × (I → ℝ) →L[ℝ] ℝ × (I → ℝ)) × Orbit.Tgt ι) (n := ∞))
  have hK := 𝒜.contDiff_aK.comp (contDiff_fst (𝕜 := ℝ) (E := I → ℝ) (F := (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (ℝ × (I → ℝ) →L[ℝ] ℝ × (I → ℝ)) × Orbit.Tgt ι) (n := ∞))
  have hD : ContDiff ℝ ∞ fun v : I → ℝ => (fderiv ℝ J₀ (C.G v)).flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ (ι → ℝ) (Orbit.Tgt ι) (Orbit.Tgt ι)).toContinuousLinearEquiv.contDiff.comp ((hJ.fderiv_right (m := ∞) (by simp)).comp C.smooth_G)
  have hD' := hD.comp (contDiff_fst (𝕜 := ℝ) (E := I → ℝ) (F := (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (ℝ × (I → ℝ) →L[ℝ] ℝ × (I → ℝ)) × Orbit.Tgt ι) (n := ∞))
  have p1 := contDiff_snd (𝕜 := ℝ) (E := I → ℝ) (F := (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)) × (ℝ × (I → ℝ) →L[ℝ] ℝ × (I → ℝ)) × Orbit.Tgt ι) (n := ∞)
  have h1 := (hL.clm_comp hP).clm_comp p1.fst
  have h2 := (hL.clm_comp hK).clm_comp p1.snd.fst
  have h3 := hL.clm_comp (p1.snd.snd.fst.clm_comp hL')
  have h4 := (hD'.clm_apply p1.snd.snd.snd).clm_comp (contDiff_const (c := ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)))
  exact (((h1.add h2).const_smul (1 / 2 : ℝ)).add h3).sub (h4.const_smul (1 / 2 : ℝ))

variable (𝒜) in
/-- The value for the limits is `0`. -/
lemma restFn_limit (hJ : ContDiff ℝ ∞ J₀) (h1 : CylEndAt W J.Jtilde a u x φ A c q) (hU : ∀ t, q t ∈ C.U) (t : ℝ) :
    C.restFn 𝒜 (Φ (q t), (0 : Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)), deriv (fun t => C.Λ' (Φ (q t))) t, 𝒜.zB (Φ (q t)) ((A, 0), (0, deriv (fun t => Φ (q t)) t)),
      ((0 : ℝ), deriv (fun t => C.G (Φ (q t))) t)) = 0 := ContinuousLinearMap.ext fun z => by
  have h2 := C.limit_eq (𝒜 := 𝒜) hJ h1 hU t z
  simp only [restFn, ContinuousLinearMap.comp_zero, zero_add, _root_.sub_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_snd', _root_.zero_apply]
  exact sub_eq_zero.2 h2

variable (𝒜) in
lemma restTerm_eq (h : W.IsSmoothCylMap J.Jtilde a u) {V V' : ℝ × ℝ → Orbit.Tgt ι} {p : ℝ × ℝ} (h2 : (V p).2 = C.G (Φ (u (X.polar φ p)))) (h3 : fderiv ℝ V p = fderiv ℝ V' p) :
    restTerm (mapBundle 𝒜 h) (mapTerm 𝒜 a u) φ (fun y => C.Λ 𝒜 (Φ (u y))) (fun y => C.Λ' (Φ (u y))) J₀ V p =
      C.restFn 𝒜 (Φ (u (X.polar φ p)), fderiv ℝ (fun q => C.Λ' (Φ (u (X.polar φ q)))) p (1, 0), fderiv ℝ (fun q => C.Λ' (Φ (u (X.polar φ q)))) p (0, 1),
        ContinuousLinearMap.apply ℝ (ℝ × (I → ℝ)) (X.ds φ (X.polar φ p)) ∘L mapTerm 𝒜 a u (X.polar φ p), fderiv ℝ V' p (0, 1)) := by
  rw [restTerm, h2, h3]; rfl

end ChartFrame

theorem _root_.SFT.EndSystem.IsDisk.smooth_polar_of (hx : W.IsDisk φ x) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X.S → G}
    (hf : ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, G) ∞ f y) {p : ℝ × ℝ} (hp : 0 < p.1) : ContDiffAt ℝ ∞ (fun p => f (X.polar φ p)) p := by
  have h2 : ContDiffAt ℝ ∞ (fun z => f (φ.symm z)) (expPolar p) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := f) (expPolar p) (hf _ (hx.polar_notMem hp.le)) (hx.hol.smooth_symm _ (hx.target (mem_closedBall_zero_iff.2
      (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))))))
  exact h2.comp p contDiff_expPolar.contDiffAt

variable (φ) in
/-- The term of order zero in polar coordinates, with the partial derivatives of `U = (a, Φ ∘ u)`. -/
def termFn (𝒜 : Ambient J Φ) (a : X.S → ℝ) (u : X.S → Q) (q : ℝ × ℝ) : ℝ × (I → ℝ) →L[ℝ] ℝ × (I → ℝ) :=
  𝒜.zB (Φ (u (X.polar φ q))) (fderiv ℝ (fun q => ambMap Φ a u (X.polar φ q)) q (1, 0), fderiv ℝ (fun q => ambMap Φ a u (X.polar φ q)) q (0, 1))

lemma termAt_eq (h : W.IsSmoothCylMap J.Jtilde a u) (hx : W.IsDisk φ x) {p : ℝ × ℝ} (hp : 0 < p.1) : termAt (mapTerm 𝒜 a u) φ p = termFn φ 𝒜 a u p := by
  have ht : expPolar p ∈ φ.target := hx.target (mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])))
  have hn := hx.polar_notMem hp.le
  obtain ⟨e1, e2⟩ := hx.hol.fderiv_st ht ((smooth_ambMap 𝒜 (h.smooth _ hn).1 (h.smooth _ hn).2).mdifferentiableAt (by simp))
  rw [termFn, e1, e2]
  exact apply_mapTerm 𝒜 _ _

lemma smooth_termFn (h : W.IsSmoothCylMap J.Jtilde a u) (hx : W.IsDisk φ x) {p : ℝ × ℝ} (hp : 0 < p.1) : ContDiffAt ℝ ∞ (termFn φ 𝒜 a u) p := by
  have g0 : ContDiffAt ℝ ∞ (fun q => ambMap Φ a u (X.polar φ q)) p := hx.smooth_polar_of (fun y hy => smooth_ambMap 𝒜 (h.smooth y hy).1 (h.smooth y hy).2) hp
  have g3 : ContDiffAt ℝ ∞ (fun q => Φ (u (X.polar φ q))) p := hx.smooth_polar_of (fun y hy => smooth_emb 𝒜 (h.smooth y hy).2) hp
  have g4 : ContDiffAt ℝ ∞ (fun q => (Φ (u (X.polar φ q)), (fderiv ℝ (fun q => ambMap Φ a u (X.polar φ q)) q (1, 0), fderiv ℝ (fun q => ambMap Φ a u (X.polar φ q)) q (0, 1)))) p :=
    g3.prodMk ((contDiffAt_fderiv_apply g0 (1, 0)).prodMk (contDiffAt_fderiv_apply g0 (0, 1)))
  have g5 := ContDiffAt.comp (g := fun v : (I → ℝ) × (ℝ × (I → ℝ)) × (ℝ × (I → ℝ)) => 𝒜.zB v.1 v.2) p 𝒜.contDiff_zB.contDiffAt g4
  exact g5.congr_of_eventuallyEq (Eventually.of_forall fun q => by rw [termFn, comp_apply])

/-- The term of order zero is smooth near the end. -/
theorem smooth_termAt (h : W.IsSmoothCylMap J.Jtilde a u) (hx : W.IsDisk φ x) {p : ℝ × ℝ} (hp : 0 < p.1) : ContDiffAt ℝ ∞ (termAt (mapTerm 𝒜 a u) φ) p :=
  (smooth_termFn 𝒜 h hx hp).congr_of_eventuallyEq <|
    (continuous_fst.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ hp' => termAt_eq 𝒜 h hx hp'

/-- **The trivialization of the bundle of a map at an end**, from a chart around the limit loop. -/
theorem CylEndAt.exists_endTriv (h : W.IsSmoothCylMap J.Jtilde a u) (h1 : CylEndAt W J.Jtilde a u x φ A c q) (hx : W.IsDisk φ x) {κ : OpenPartialHomeomorph Q (ι → ℝ)}
    (hκ : IsDiffeoChart E κ) {J₀ : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} (hJ₀ : ContDiff ℝ ∞ J₀) (hq : ∀ t, q t ∈ κ.source) (hJ : ∀ t, ∀ᶠ q' in 𝓝 (q t), IsChartJ J κ J₀ q') :
    ∃ s₁ : ℝ, 0 ≤ s₁ ∧ (∀ p : ℝ × ℝ, s₁ < p.1 → u (X.polar φ p) ∈ κ.source) ∧ ∀ s₀, s₁ ≤ s₀ → ∀ V : ℝ × ℝ → Orbit.Tgt ι,
      (∀ p : ℝ × ℝ, s₀ < p.1 → V p = (a (X.polar φ p) - (A * p.1 + c), κ (u (X.polar φ p)))) → ∃ T : EndTriv (mapBundle 𝒜 h) (mapTerm 𝒜 a u) x φ J₀ V, T.s₀ = s₀ := by
  obtain ⟨C⟩ := exists_chartFrame 𝒜 hκ (isCompact_loop h1) (range_subset_iff.2 hq) (by rintro _ ⟨t, rfl⟩; exact hJ t)
  have hu := (h.eventually x).2
  have ha := (h.eventually x).1
  have hU : ∀ t, q t ∈ C.U := fun t => C.subset (mem_range_self t)
  obtain ⟨s₁, hs₁⟩ := h1.eventually_mem 𝒜 hu C.isOpen C.subset
  refine ⟨max 0 s₁, le_max_left _ _, fun p hp => C.source (hs₁ p ((le_max_right _ _).trans hp.le)), fun s₀ hs₀ V hV => ?_⟩
  have h00 : 0 ≤ s₀ := (le_max_left _ _).trans hs₀
  have hUp : ∀ p : ℝ × ℝ, s₀ < p.1 → u (X.polar φ p) ∈ C.U := fun p hp => hs₁ p (((le_max_right _ _).trans hs₀).trans hp.le)
  have hpt : ∀ p : ℝ × ℝ, s₀ < p.1 → X.polar φ p ∉ W.pts := fun p hp => hx.polar_notMem (h00.trans hp.le)
  -- the map in the chart
  let V' : ℝ × ℝ → Orbit.Tgt ι := fun p => (a (X.polar φ p) - (A * p.1 + c), C.G (Φ (u (X.polar φ p))))
  have hVV : ∀ p : ℝ × ℝ, s₀ < p.1 → V =ᶠ[𝓝 p] V' := fun p hp => by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with p' hp'
    rw [hV p' hp']; exact Prod.ext rfl (C.G_eq _ (hUp p' hp')).symm
  have hV2 : ∀ p : ℝ × ℝ, s₀ < p.1 → (V p).2 = C.G (Φ (u (X.polar φ p))) := fun p hp => congrArg Prod.snd (hVV p hp).eq_of_nhds
  have hG := h1.smooth_loop 𝒜
  have hGl : ContDiff ℝ ∞ fun t => C.G (Φ (q t)) := C.smooth_G.comp hG
  have hΛl : ContDiff ℝ ∞ fun t => C.Λ' (Φ (q t)) := C.smooth_Λ'.comp hG
  have pl := h1.per_loop (Φ := Φ)
  have sV' : ∀ p : ℝ × ℝ, s₀ < p.1 → ContDiffAt ℝ ∞ V' p := fun p hp =>
    ((hx.smooth_polar_of (fun y hy => (h.smooth y hy).1) (h00.trans_lt hp)).sub ((contDiff_const.mul contDiff_fst).add contDiff_const).contDiffAt).prodMk
      (C.smooth_G.contDiffAt.comp p (hx.smooth_polar_of (fun y hy => smooth_emb 𝒜 (h.smooth y hy).2) (h00.trans_lt hp)))
  -- the asymptotics
  have a0 := h1.asy_emb 𝒜 hu
  have aL := a0.comp_loop (w := fun t => Φ (q t)) hG pl C.smooth_Λ'
  have aG := a0.comp_loop (w := fun t => Φ (q t)) hG pl C.smooth_G
  have aA : Asy (fun m => W.w m x) (fun p => a (X.polar φ p) - (A * p.1 + c)) fun _ => (0 : ℝ) :=
    Asy.of_loop (w := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl) (s₁ := s₀ + 1)
      (fun p hp => (hx.smooth_polar_of (fun y hy => (h.smooth y hy).1) (by linarith)).sub ((contDiff_const.mul contDiff_fst).add contDiff_const).contDiffAt)
      (fun s t _ => by rw [NodedSurface.polar_add_one]) fun k m => by simpa only [sub_zero] using h1.a_cls k m
  have aV := aA.prodMk aG
  have aT := h1.lim_term 𝒜 ha hu
  have hd : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G}, ContDiff ℝ ∞ f → ∀ p : ℝ × ℝ,
      fderiv ℝ (fun p : ℝ × ℝ => f p.2) p (1, 0) = 0 ∧ fderiv ℝ (fun p : ℝ × ℝ => f p.2) p (0, 1) = deriv f p.2 := fun {G} _ _ {f} hf p => by
    have g1 : HasFDerivAt (fun p : ℝ × ℝ => f p.2) _ p :=
      ((hf.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    rw [g1.fderiv]; simp
  have hdp : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G}, (∀ t, f (t + 1) = f t) → ∀ t, deriv f (t + 1) = deriv f t := fun {G} _ _ {f} hf t => by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext hf)
  have a1 := (aL.fderiv.1).congr (s := 0) (fun _ _ => rfl) fun p _ => (hd hΛl p).1
  have a2 := (aL.fderiv.2).congr (s := 0) (fun _ _ => rfl) fun p _ => (hd hΛl p).2
  have hvl : ContDiff ℝ ∞ fun t => ((0 : ℝ), C.G (Φ (q t))) := contDiff_const.prodMk hGl
  have hvd : ∀ t, deriv (fun t => ((0 : ℝ), C.G (Φ (q t)))) t = (0, deriv (fun t => C.G (Φ (q t))) t) := fun t =>
    ((hasDerivAt_const t (0 : ℝ)).prodMk (hGl.differentiable (by simp) t).hasDerivAt).deriv
  have a3 := (aV.fderiv.2).congr (s := 0) (fun _ _ => rfl) fun p _ => (hd hvl p).2.trans (hvd p.2)
  have hdG : ContDiff ℝ ∞ (deriv fun t => Φ (q t)) := (contDiff_infty_iff_deriv.1 hG).2
  have hzB : ContDiff ℝ ∞ fun t => 𝒜.zB (Φ (q t)) ((A, 0), (0, deriv (fun t => Φ (q t)) t)) :=
    𝒜.contDiff_zB.comp (f := fun t => (Φ (q t), (((A, 0) : ℝ × (I → ℝ)), ((0 : ℝ), deriv (fun t => Φ (q t)) t)))) (hG.prodMk (contDiff_const.prodMk (contDiff_const.prodMk hdG)))
  have key := (a0.prodMk (a1.prodMk (a2.prodMk (aT.prodMk a3)))).comp_loop
    (w := fun t => (Φ (q t), (0 : Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)), deriv (fun t => C.Λ' (Φ (q t))) t, 𝒜.zB (Φ (q t)) ((A, 0), (0, deriv (fun t => Φ (q t)) t)),
      ((0 : ℝ), deriv (fun t => C.G (Φ (q t))) t)))
    (hG.prodMk (contDiff_const.prodMk ((contDiff_infty_iff_deriv.1 hΛl).2.prodMk (hzB.prodMk (contDiff_const.prodMk (contDiff_infty_iff_deriv.1 hGl).2)))))
    (fun t => by
      have e1 := pl t
      have e2 := hdp (f := fun t => Φ (q t)) pl t
      have e3 := hdp (f := fun t => C.Λ' (Φ (q t))) (fun t => by rw [pl]) t
      have e4 := hdp (f := fun t => C.G (Φ (q t))) (fun t => by rw [pl]) t
      rw [e1, e2, e3, e4]) (C.smooth_restFn 𝒜 hJ₀)
  refine ⟨{
    L := fun y => C.Λ 𝒜 (Φ (u y))
    L' := fun y => C.Λ' (Φ (u y))
    s₀ := s₀
    s₀_nonneg := h00
    coeff_L := h.coeff 𝒜 (C.smooth_Λ 𝒜)
    coeff_L' := h.coeff 𝒜 C.smooth_Λ'
    smooth_J := hJ₀
    smooth_V := fun p hp => (sV' p hp).congr_of_eventuallyEq (hVV p hp)
    per_V := fun s t hs => by rw [hV _ hs, hV _ hs, NodedSurface.polar_add_one]
    smooth_A := fun p hp => smooth_termAt 𝒜 h hx (h00.trans_lt hp)
    L_L' := fun p hp v => C.Λ_Λ' 𝒜 (hUp p hp) v
    L'_L := fun p hp v => C.Λ'_Λ 𝒜 (hUp p hp) v
    L_K := fun p hp v => by rw [hV p hp]; exact C.Λ_aK 𝒜 (hUp p hp) v
    decay := fun k m => ?_ }, rfl⟩
  refine (key.cls k m).congr (s₁ := s₀ + 1) fun p hp => ?_
  have hp' : s₀ < p.1 := by linarith
  beta_reduce
  rw [C.restFn_limit 𝒜 hJ₀ h1 hU, sub_zero, C.restTerm_eq 𝒜 h (hV2 p hp') (hVV p hp').fderiv_eq]

end SFT
