import SFT.Orientation.NeckMapRate

/-!
# The map of a glued building on the necks, with values in the target

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §2.6 and §4.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13 and §18.3.

The glued map of `(r, a, v₀)` has values in `ℝ × ℝᴺ`; the map of the chart is obtained from it by the smooth retraction `ℛ` to `ℝ × Q`. The retraction is the identity on the limits, so it does not change the rate.

* `RateConv.target`: the retraction in the second component.
* **`exists_neck_rate_tgt`**: on the necks the map of the chart is near the orbit cylinder, or near the point of the node, with all derivatives and with the factor `e^{δ'R}`, in coordinates which are rotated by a fixed angle.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm SFT.Glue
open GWMemoir.Neck (glLength glTwist)

noncomputable section

namespace SFT.Orientation

open EndSystem EndBundle BuildingDisks NodedSurface SFT.Filler ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The retraction to the target does not change the rate**, if the limit has values in the target. The first component may contain constants `C i`. -/
theorem RateConv.target {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {l : Filter ι} {ρ : ι → ℝ} (hρ : ∀ᶠ i in l, 1 ≤ ρ i) {c₀ : ℝ} (hc : Tendsto (fun i => (ρ i)⁻¹) l (𝓝 c₀)) {N : ℕ} {F : RN N → RN N} (hF : ContDiff ℝ ∞ F) {z : ι → P → Tgt N} {C : ι → ℝ} {g : P → ℝ} {q : P → RN N} (hq : ∀ p, F (q p) = q p) {y : P}
    (h : RateConv l ρ (fun i p => amb N (z i p) - (C i, 0)) (fun p => (g p, crdN N (q p))) y) : RateConv l ρ (fun i p => amb N ((z i p).1, F (z i p).2) - (C i, 0)) (fun p => (g p, crdN N (q p))) y := by
  have hφ : ContDiff ℝ ∞ fun w : ℝ × (Fin N → ℝ) => (w.1, crdN N (F ((crdN N).symm w.2))) := contDiff_fst.prodMk ((crdN N).contDiff.comp (hF.comp ((crdN N).symm.contDiff.comp contDiff_snd)))
  refine (h.smooth_comp hφ hρ hc).congr (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
  · refine Prod.ext rfl ?_
    change crdN N (F (z p.1 p.2).2) - 0 = crdN N (F ((crdN N).symm (crdN N (z p.1 p.2).2 - 0)))
    rw [sub_zero, sub_zero, ContinuousLinearEquiv.symm_apply_apply]
  · refine Prod.ext rfl ?_
    change crdN N (q p) = crdN N (F ((crdN N).symm (crdN N (q p))))
    rw [ContinuousLinearEquiv.symm_apply_apply, hq]

variable [T2Space Q] {δ : WeightSequence J} {X : ChartData δ} (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (𝒜 : Ambient J (emC X.L))

include h 𝒜 in
/-- **The map of the chart on the necks**, for families `(r, a) → 0` with `r > 0` and `a > 0` and the sections `v₀` of the centre. `ϑ` is the angle of the coordinates of a frame. -/
theorem exists_neck_rate_tgt (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (j : Pr X.B) : ∃ (A c₁ : ℝ) (q₁ : ℝ → Q), CylEndAt (endSystem δ X.hB) J.Jtilde X.B.a X.B.u (pairPt (j, false)) (X.𝓕.𝔅.chart (pairPt (j, false))) A c₁ q₁ ∧
    ∀ (ϑ : ℝ) {m : ℕ} {δ' : ℝ}, 0 < δ' → δ' < (endSystem δ X.hB).w m (pairPt (j, false)) → δ' < (endSystem δ X.hB).w m (pairPt (j, true)) →
    ∀ {ι : Type*} {l : Filter ι} (x : ι → (GSp δ X.hB X.N) 0) {k : ι → ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk : ∀ i c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k i c)),
      (∀ i, x i ∈ glueDom X.hB) → (∀ i, (x i).2.2 = X.v₀) → (∀ i e, 0 ≤ ((x i).2.1 e).re ∧ ((x i).2.1 e).im = 0) → (∀ i, pairGl (x i) j ≠ 0) → Tendsto (fun i => glLength (pairGl (x i) j) / 2) l atTop →
      ∀ y : ℝ × ℝ, RateConv l (fun i => Real.exp (δ' * (glLength (pairGl (x i) j) / 2)))
        (fun i q => let z := glueAt X.β X.𝓕.𝔅 X.L (hk i) (x i) ((NodedSurface.sigma X.Y).polar (rotChart ϑ (X.𝓕.𝔅.chart (pairPt (j, false)))) (q.1 + glLength (pairGl (x i) j) / 2, q.2))
          amb X.N (z.1, X.R.toFun z.2) - (flS X.hB (x i).1 j + A * (glLength (pairGl (x i) j) / 2), 0))
        (fun q => (A * q.1 + c₁, emC X.L (q₁ (q.2 + ϑ)))) y := by
  obtain ⟨A, c₁, q₁, h1, h2⟩ := exists_neck_rate h 𝒜 hB j
  refine ⟨A, c₁, q₁, h1, ?_⟩
  intro ϑ m δ' h0 w1 w2 ι l x k hk a1 a2 a3 a4 a5 y
  have key := h2 h0 w1 w2 x hk a1 a2 a3 a4 a5 (y.1, y.2 + ϑ)
  have k2 := RateConv.target (one_le_rate a5 h0.le) (tendsto_rate_inv a5 h0) X.R.smooth (q := fun p : ℝ × ℝ => X.L.emb (q₁ p.2)) (fun p => X.R.apply_emb _) key
  refine (k2.comp_right (τ := fun q : ℝ × ℝ => (q.1, q.2 + ϑ)) (Eventually.of_forall fun q => (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffAt)).congr (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun q => rfl)
  simp only [polar_rotChart]

end SFT.Orientation
