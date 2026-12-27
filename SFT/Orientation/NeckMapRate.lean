import SFT.Orientation.NeckCoefRate
import SFT.Orientation.NeckBuildingDisks
import SFT.Filler.SectionSplice

/-!
# The glued map on a long neck

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* **`splice_rate`**: two maps on half cylinders with the asymptotics `s w + g₁(t)` and `-s w + g₂(t)`, spliced on a neck of length `2R` by a cut-off function in the middle, are near `(R + s) w + g₁(t)` with all derivatives, with the factor `e^{δ'R}` for each `δ'` smaller than the weight.
* `CylEndAt.amb`: the map `(a, Φ ∘ u)` at an end.
* `exists_centre_ends`: the two ends of the centre of a chart at a pair, and how they fit together after the gluing.
* **`exists_neck_rate`**: the glued map of `(r, a, v₀)` on the necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm SFT.Orbit

noncomputable section

namespace SFT.Orientation

variable {ι : Type*} {l : Filter ι} {R : ι → ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The factor `e^{δ'R}` is `≥ 1`. -/
theorem one_le_rate (hR : Tendsto R l atTop) {δ' : ℝ} (h : 0 ≤ δ') : ∀ᶠ i in l, 1 ≤ Real.exp (δ' * R i) := by
  filter_upwards [hR.eventually_ge_atTop 0] with i hi using Real.one_le_exp (mul_nonneg h hi)

/-- Its inverse tends to `0`. -/
theorem tendsto_rate_inv (hR : Tendsto R l atTop) {δ' : ℝ} (h : 0 < δ') : Tendsto (fun i => (Real.exp (δ' * R i))⁻¹) l (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp (hR.const_mul_atTop h))

/-- **Splicing on a long neck.** -/
theorem splice_rate {β : ℝ → ℝ} (hβ : IsCutoff β) (hR : Tendsto R l atTop) {δ δ' : ℝ} (hδ' : 0 < δ') (hδ : δ' < δ) {f₁ f₂ : ℝ × ℝ → V} {g₁ g₂ : ℝ → V} {w : V} {a : ℝ}
    (s₁ : ContDiffOn ℝ ∞ f₁ (Hf a)) (s₂ : ContDiffOn ℝ ∞ f₂ (Hf a)) (sg₁ : ContDiff ℝ ∞ g₁) (sg₂ : ContDiff ℝ ∞ g₂)
    (h₁ : ∀ k, P1WiEnd k δ fun p => f₁ p - (p.1 • w + g₁ p.2)) (h₂ : ∀ k, P1WiEnd k δ fun p => f₂ p - (-(p.1 • w) + g₂ p.2)) {e : ι → V} {ϑ : ℝ} (he : ∀ i t, e i + g₂ (ϑ - t) = (2 * R i) • w + g₁ t) (y : ℝ × ℝ) :
    RateConv l (fun i => Real.exp (δ' * R i)) (fun i q => β q.1 • f₁ (q.1 + R i, q.2) + β (-q.1) • (f₂ (-q.1 + R i, ϑ - q.2) + e i) - R i • w) (fun q => q.1 • w + g₁ q.2) y := by
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 • w := contDiff_fst.smul contDiff_const
  have hρ := one_le_rate (l := l) hR hδ'.le
  have hc := tendsto_rate_inv (l := l) hR hδ'
  have r₁ := RateConv.of_end (f := fun p => f₁ p - p.1 • w) hR (hδ'.trans hδ).le hδ (s₁.sub hw.contDiffOn) sg₁ (fun k => (h₁ k).congr (s₁ := 0) fun p _ => by rw [sub_sub]) y
  have r₂ := RateConv.comp_right (τ := fun q : ℝ × ℝ => (-q.1, ϑ - q.2)) (y' := y) (RateConv.of_end (f := fun p => f₂ p + p.1 • w) hR (hδ'.trans hδ).le hδ (s₂.add hw.contDiffOn) sg₂ (fun k => (h₂ k).congr (s₁ := 0) fun p _ => by module) (-y.1, ϑ - y.2))
    (Eventually.of_forall fun _ => by fun_prop)
  have hb : ∀ s, β (-s) = 1 - β s := fun s => by linarith [hβ.symm s]
  have hq : ContDiff ℝ ∞ fun q : ℝ × ℝ => (β q.1, q.1 • w, g₁ q.2 - g₂ (ϑ - q.2)) := (hβ.smooth.comp contDiff_fst).prodMk (hw.prodMk ((sg₁.comp contDiff_snd).sub (sg₂.comp (contDiff_const.sub contDiff_snd))))
  have r := ((RateConv.const (l := l) (ρ := fun i => Real.exp (δ' * R i)) (y := y) (Eventually.of_forall fun _ => hq.contDiffAt)).prodMk (r₁.prodMk r₂)).smooth_comp
    (φ := fun p : (ℝ × V × V) × V × V => p.1.2.1 + p.1.1 • p.2.1 + (1 - p.1.1) • (p.2.2 + p.1.2.2)) (by fun_prop) hρ hc
  refine r.congr (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun q => by module)
  have h3 : e p.1 = (2 * R p.1) • w + (g₁ p.2.2 - g₂ (ϑ - p.2.2)) := by rw [← add_sub_assoc, ← he, add_sub_cancel_right]
  simp only [hb, h3]
  module

/-! ## 2. The ends of the centre -/

open EndSystem EndBundle BuildingDisks NodedSurface SFT.Filler ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The map `(a, Φ ∘ u)` at an end** is smooth and near `(A s + c, Φ(q(t)))`, for all weights. -/
theorem _root_.SFT.CylEndAt.amb {κ : Type} [Fintype κ] [DecidableEq κ] {Φ : Q → κ → ℝ} (𝒜 : Ambient J Φ) {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}
    (hs : W.IsSmoothCylMap J.Jtilde a u) (h : CylEndAt W J.Jtilde a u x φ A c q) :
    (∃ s, ContDiffOn ℝ ∞ (fun p => ambMap Φ a u (X.polar φ p)) (Hf s)) ∧ ∀ k m, P1WiEnd k (W.w m x) fun p => ambMap Φ a u (X.polar φ p) - (p.1 • ((A, 0) : ℝ × (κ → ℝ)) + (c, Φ (q p.2))) := by
  obtain ⟨h1, h2⟩ := hs.eventually x
  refine ⟨?_, fun k m => ?_⟩
  · obtain ⟨s, h3⟩ := h.hol.exists_smooth_polar ((h1.and h2).mono fun y hy => smooth_ambMap 𝒜 hy.1 hy.2)
    exact ⟨s, fun p hp => (h3 p (le_of_lt hp)).2.2.contDiffWithinAt⟩
  · refine (((h.a_cls k m).clm (ContinuousLinearMap.inl ℝ ℝ (κ → ℝ))).add (((h.asy_emb 𝒜 h2).cls k m).clm (ContinuousLinearMap.inr ℝ ℝ (κ → ℝ)))).congr (s₁ := 0) fun p _ => ?_
    refine Prod.ext ?_ ?_
    · simp [ambMap, mul_comm]
    · simp [ambMap]

attribute [local instance] fintypeFreeX

variable [T2Space Q] {δ : WeightSequence J} {X : ChartData δ}

/-- **The two ends of the centre at a pair.** The lengths of the necks and the twists are such that the two cylinders fit together. -/
theorem exists_centre_ends (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (j : Pr X.B) : ∃ (A c₁ c₂ ϑ : ℝ) (q₁ q₂ : ℝ → Q),
    CylEndAt (endSystem δ X.hB) J.Jtilde X.B.a X.B.u (pairPt (j, false)) (X.𝓕.𝔅.chart (pairPt (j, false))) A c₁ q₁ ∧
    CylEndAt (endSystem δ X.hB) J.Jtilde X.B.a X.B.u (pairPt (j, true)) (X.𝓕.𝔅.chart (pairPt (j, true))) (-A) c₂ q₂ ∧ (∀ t, q₂ (ϑ - t) = q₁ t) ∧
    ∀ x : (GSp δ X.hB X.N) 0, x ∈ glueDom X.hB → x.2.2 = X.v₀ → (∀ e, 0 ≤ (x.2.1 e).re ∧ (x.2.1 e).im = 0) → pairGl x j ≠ 0 →
      shE X.hB x.1 j + c₂ = A * glLength (pairGl x j) + c₁ ∧ ∃ k : ℤ, glTwist (pairGl x j) = ϑ + k := by
  rcases j with z | e
  · obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
    obtain ⟨γ, hγ, hγ'⟩ := X.L.mem _ P hP
    obtain ⟨γ₁, γ₂, h1, h2, l1, l2⟩ := centre_orbit hB z hP hγ'
    have e1 := h1.end_
    have e2 := h2.end_
    rw [one_mul] at e1
    rw [neg_one_mul] at e2
    refine ⟨P.1.T, _, _, ((ZSp.par X.v₀).1 z).2.2.2, _, _, e1, e2, fun t => ?_, fun x hx hv _ h0 => ⟨?_, ?_⟩⟩
    · rw [l1, l2]
      simp only [phX, phY, Prod.snd_zero, add_zero]; push_cast; ring
    · have hT := perOf_pos (B := X.B) z.1.1
      have hr : 0 < x.1 (ifaceIdx X.hB z) := lt_of_le_of_ne (hx.2 _) ((pairGl_iface_ne hx).1 h0).symm
      have h3 := mul_glLength_orbitGluing hT hr (hx.1.2.2 z).1 (ifPar X.hB z x.2.2).2.2.2
      rw [← perOf_of hP]
      change expProfile _ + _ = perOf X.B z.1.1 * glLength (orbitGluing _ _ _ _) + _
      refine (?_ : _ = _).trans (congrArg (· + ((ZSp.par X.v₀).1 z).1) h3).symm
      rw [ifPar, hv]; ring
    · have h3 := glTwist_iface hx z h0
      rwa [hv] at h3
  · have hn := isNode_floor e
    have hn' : X.B.IsNode (nodeR e) (nodeL e) := ⟨by rw [Sym2.eq_swap]; exact hn.1, hn.2.symm⟩
    have hau := ((hB 0).nodal _ _ hn).2.2
    have hol : ∀ b, (NodedSurface.sigma X.Y).IsHolChart (X.𝓕.𝔅.chart (pairPt (B := X.B) (.inr e, b))) (pairPt (.inr e, b)) := fun b => (X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (.inr e, b))).hol
    have h2 := IsBuilding.nodeEndAt_chart hB X.hB.finite_punct hn' (nodeR_notMem e) (hol true)
    refine ⟨0, _, _, 0, _, _, IsBuilding.nodeEndAt_chart hB X.hB.finite_punct hn (nodeL_notMem e) (hol false), by rw [neg_zero]; exact h2, fun _ => hau.2.symm, fun x _ _ hr _ => ⟨?_, 0, ?_⟩⟩
    · change 0 + X.B.a (nodeR e) = 0 * _ + X.B.a (nodeL e)
      rw [zero_mul, hau.1]
    · change -Complex.arg (x.2.1 e) / (2 * Real.pi) = _
      rw [Complex.arg_eq_zero_iff.2 (hr e)]; simp

/-! ## 3. The glued map on the necks -/

/-- The points `(s, t)` and `(s, t + n)` are the same. -/
lemma polar_int {X : NodedSurface} (φ : OpenPartialHomeomorph X.S ℂ) (s t : ℝ) (n : ℤ) : X.polar φ (s, t + n) = X.polar φ (s, t) := by
  have h1 : Function.Periodic (fun t : ℝ => X.polar φ (s, t)) 1 := fun t => X.polar_add_one φ s t
  simpa using h1.int_mul n t

/-- A smaller weight. -/
lemma end_weight {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {δ δ' : ℝ} (h0 : 0 ≤ δ') (h1 : δ' ≤ δ) {F : ℝ × ℝ → V} (h : P1WiEnd k δ F) : P1WiEnd k δ' F :=
  P1WiEnd.congr (EndClass.mono_weight h0 h1 (show EndClass k δ F 0 from h.congr (s₁ := 0) fun _ _ => (sub_zero _).symm)) (s₁ := 0) fun _ _ => sub_zero _

/-- The component in `ℝᴺ` in coordinates. -/
def amb (N : ℕ) : Tgt N →L[ℝ] ℝ × (Fin N → ℝ) := (ContinuousLinearMap.id ℝ ℝ).prodMap (crdN N : RN N →L[ℝ] (Fin N → ℝ))

variable (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (𝒜 : Ambient J (emC X.L))

include h 𝒜 in
/-- **The glued map of `(r, a, v₀)` on the necks.** For families `(r, a) → 0` with `r > 0` and `a > 0` it is near the orbit cylinder `(A(R + s) + c, γ(k t))`, or near the point of the node, with all derivatives and with the factor `e^{δ'R}`. -/
theorem exists_neck_rate (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (j : Pr X.B) : ∃ (A c₁ : ℝ) (q₁ : ℝ → Q), CylEndAt (endSystem δ X.hB) J.Jtilde X.B.a X.B.u (pairPt (j, false)) (X.𝓕.𝔅.chart (pairPt (j, false))) A c₁ q₁ ∧
    ∀ {m : ℕ} {δ' : ℝ}, 0 < δ' → δ' < (endSystem δ X.hB).w m (pairPt (j, false)) → δ' < (endSystem δ X.hB).w m (pairPt (j, true)) →
    ∀ {ι : Type*} {l : Filter ι} (x : ι → (GSp δ X.hB X.N) 0) {k : ι → ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk : ∀ i c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k i c)),
      (∀ i, x i ∈ glueDom X.hB) → (∀ i, (x i).2.2 = X.v₀) → (∀ i e, 0 ≤ ((x i).2.1 e).re ∧ ((x i).2.1 e).im = 0) → (∀ i, pairGl (x i) j ≠ 0) → Tendsto (fun i => glLength (pairGl (x i) j) / 2) l atTop →
      ∀ y : ℝ × ℝ, RateConv l (fun i => Real.exp (δ' * (glLength (pairGl (x i) j) / 2)))
        (fun i q => amb X.N (glueAt X.β X.𝓕.𝔅 X.L (hk i) (x i) ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, false))) (q.1 + glLength (pairGl (x i) j) / 2, q.2))) - (flS X.hB (x i).1 j + A * (glLength (pairGl (x i) j) / 2), 0))
        (fun q => (A * q.1 + c₁, emC X.L (q₁ q.2))) y := by
  obtain ⟨A, c₁, c₂, ϑ, q₁, q₂, e₁, e₂, hq, hx'⟩ := exists_centre_ends hB j
  refine ⟨A, c₁, q₁, e₁, fun {m δ'} h0 hm hm' ι l x k hk hx hv hr hn hR y => ?_⟩
  obtain ⟨⟨a₁, s₁⟩, d₁⟩ := e₁.amb 𝒜 h
  obtain ⟨⟨a₂, s₂⟩, d₂⟩ := e₂.amb 𝒜 h
  set M := min ((endSystem δ X.hB).w m (pairPt (j, false))) ((endSystem δ X.hB).w m (pairPt (j, true)))
  have hM : 0 ≤ M := le_min ((endSystem δ X.hB).w_pos m _).le ((endSystem δ X.hB).w_pos m _).le
  have g₁ : ContDiff ℝ ∞ fun t => ((c₁, emC X.L (q₁ t)) : ℝ × (Fin X.N → ℝ)) := contDiff_const.prodMk (e₁.smooth_loop 𝒜)
  have g₂ : ContDiff ℝ ∞ fun t => ((c₂, emC X.L (q₂ t)) : ℝ × (Fin X.N → ℝ)) := contDiff_const.prodMk (e₂.smooth_loop 𝒜)
  have key := splice_rate X.hβ hR h0 (lt_min hm hm' : δ' < M) (w := ((A, 0) : ℝ × (Fin X.N → ℝ))) (a := max a₁ a₂) (s₁.mono fun p hp => (le_max_left a₁ a₂).trans_lt hp) (s₂.mono fun p hp => (le_max_right a₁ a₂).trans_lt hp) g₁ g₂
    (fun k => end_weight hM (min_le_left _ _) (d₁ k m)) (fun k => (end_weight hM (min_le_right _ _) (d₂ k m)).congr (s₁ := 0) fun p _ => by congr 2; ext <;> simp)
    (e := fun i => (shE X.hB (x i).1 j, 0)) (ϑ := ϑ) (fun i t => by
      refine Prod.ext ?_ ?_
      · have := (hx' (x i) (hx i) (hv i) (hr i) (hn i)).1
        change shE X.hB (x i).1 j + c₂ = 2 * (glLength (pairGl (x i) j) / 2) * A + c₁
        rw [this]; ring
      · change (0 : Fin X.N → ℝ) + emC X.L (q₂ (ϑ - t)) = (2 * (glLength (pairGl (x i) j) / 2)) • (0 : Fin X.N → ℝ) + emC X.L (q₁ t)
        rw [hq, smul_zero]) y
  -- the centre near the two points of the pair
  have cen : ∀ b, ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → amb X.N (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) p)) = ambMap (emC X.L) X.B.a X.B.u ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) p) := fun b => by
    have hc : (NodedSurface.sigma X.Y).IsHolChart (X.𝓕.𝔅.chart (pairPt (j, b))) (pairPt (j, b)) := (X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (j, b))).hol
    obtain ⟨s, hs⟩ := hc.exists_polar_mem (EndSystem.eventually_ne_notMem (W := endSystem δ X.hB) (pairPt (j, b)))
    refine ⟨s, fun p hp => ?_⟩
    have hy : (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) p ∉ X.B.punct := fun hy => (hs p hp).2 (Or.inl (by exact hy))
    rw [X.h₀.1 _ hy]; rfl
  obtain ⟨t₁, ht₁⟩ := cen false
  obtain ⟨t₂, ht₂⟩ := cen true
  refine key.congr ?_ (Eventually.of_forall fun q => Prod.ext (by simp [mul_comm]) (by simp))
  have b1 : ∀ᶠ q : ℝ × ℝ in 𝓝 y, |q.1| < |y.1| + 1 := (continuous_abs.comp continuous_fst).continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [tendsto_fst.eventually (hR.eventually_gt_atTop (|y.1| + 1 + |t₁| + |t₂|)), tendsto_snd.eventually b1] with p h3 h4
  obtain ⟨i, q⟩ := p
  simp only at h3 h4 ⊢
  set r := glLength (pairGl (x i) j) / 2 with hrd
  have hr2 : glLength (pairGl (x i) j) = 2 * r := by rw [hrd]; ring
  obtain ⟨h5, h6⟩ := abs_lt.1 h4
  have h7 := abs_nonneg t₁; have h8 := abs_nonneg t₂; have h9 := le_abs_self t₁; have h10 := le_abs_self t₂
  obtain ⟨n, hn'⟩ := (hx' (x i) (hx i) (hv i) (hr i) (hn i)).2
  rw [(glueAt_pair X.hβ (hk i) (hx i) (hn i) (p := (q.1 + r, q.2)) (by simp only; linarith) (by simp only; rw [hr2]; linarith)).1, tn, nk, hv, hr2, hn']
  have e3 : (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, true))) (2 * r - (q.1 + r), ϑ + n - q.2) = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, true))) (-q.1 + r, ϑ - q.2) := by
    rw [show (2 * r - (q.1 + r), ϑ + n - q.2) = ((-q.1 + r, (ϑ - q.2) + n) : ℝ × ℝ) from Prod.ext (by ring) (by ring)]
    exact polar_int _ _ _ _
  simp only [e3, show q.1 + r - 2 * r / 2 = q.1 by ring]
  rw [← ht₁ (q.1 + r, q.2) (by simp only; linarith), ← ht₂ (-q.1 + r, ϑ - q.2) (by simp only; linarith)]
  set u := mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ _
  set v := mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ _
  have hts : ∀ (c : ℝ) (w : Tgt X.N), amb X.N (tShift c w) = amb X.N w + (c, 0) := fun c w => Prod.ext rfl (by simp [amb, tShift])
  rw [hts, map_add, map_smul, map_smul, hts]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd]; simp

end SFT.Orientation
