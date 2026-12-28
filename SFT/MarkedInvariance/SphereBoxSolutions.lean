import SFT.MarkedInvariance.SphereBox

/-!
# The solutions in a chart with a constant map on the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§2.4, 13.2 and 15.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13.2 and 14.

* `SphereBox.exists_value`: a solution in the chart has one value on the sphere, in the domain of the coordinates of `Q`; `SphereBox.backMap_eq`.
* `SphereBox.solution_rep`: the replacement of the value leads from solutions to solutions.
* `SphereBox.isOneSol_iff`, `isOneSol_symm`: the solutions with one floor, as parameters.
* **`SphereBox.eq_zero_of_ker`**: the derivative of the coordinates is injective on the kernels.
* **`SphereBox.exists_shift`**: the value of the sphere may be changed a little.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.SBLocalization Polyfold.MPolyfold
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 EpGroupoid

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem Building ChartData StrongPolyfoldBundle SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {k : ℕ}
  {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {e : E ≃L[ℝ] Par k} {q₁ q₀ qs : Q}

namespace SphereBox

section Params

variable {X : ChartData δ} {j : Fin (X.B.top + 1)} {hX : X.IsSphereChart j} {V' : Set X.Space} (B : SphereBox hX V' e q₁ q₀ qs)

theorem z_mem : B.z ∈ X.sph := mark_subset_sphereSet (α := bld X.hB) B.hz

theorem isMarked {p : X.Sp 0} (hpB : p ∈ B.O) (hp : p ∈ X.O) : (glued p hp).IsMarked := hX.marked_glued hp (B.areas p hpB hp)

/-- **A solution in the chart has one value on the sphere**, in the domain of the coordinates of `Q`. -/
theorem exists_value {p : X.Sp 0} (hpB : p ∈ B.O) (hp : p ∈ X.O) (hz : SphereZero (glued p hp).cr) :
    ∃ q ∈ B.Uq, (∀ y ∈ X.sph, evCLM X y p = (hX.levCLM p, X.L.emb q)) ∧ (glued p hp).HasMarkValue q := by
  obtain ⟨q, h1, h2⟩ := hX.exists_const_glued hp (B.areas p hpB hp) hz
  exact ⟨q, B.value p hpB q (congrArg Prod.snd (h1 _ B.z_mem)), h1, h2⟩

/-- The first coordinate is the value of the sphere. -/
theorem coordMap_fst {p : X.Sp 0} (hpB : p ∈ B.O) (hp : p ∈ X.O) {q : Q} (hq : (glued p hp).HasMarkValue q) : q ∈ B.Uq ∧ (hX.coordMap B.z B.g p).1 = valueChart e q₁ q := by
  have h1 := hX.emb_of_hasMarkValue hp (B.areas p hpB hp) hq B.hz
  have h2 := B.value p hpB q h1
  refine ⟨h2, ?_⟩
  change B.g (evCLM X B.z p).2 = _
  rw [h1]; exact B.g_emb q h2

theorem backMap_eq {p : X.Sp 0} (hpB : p ∈ B.O) (hp : p ∈ X.O) (hz : SphereZero (glued p hp).cr) : hX.backMap B.G (hX.coordMap B.z B.g p) = p := by
  obtain ⟨q, hq, h1, -⟩ := B.exists_value hpB hp hz
  exact hX.backMap_coordMap B.z_mem (by rw [B.g_emb q hq]; exact (B.G_value q (B.Uq_subset hq)).1) h1

/-- The second map is differentiable at the coordinates of a solution. -/
theorem differentiableAt_back {p : X.Sp 0} (hpB : p ∈ B.O) (hp : p ∈ X.O) (hz : SphereZero (glued p hp).cr) : DifferentiableAt ℝ (hX.backMap B.G) (hX.coordMap B.z B.g p) := by
  obtain ⟨q, hq, h1, h2⟩ := B.exists_value hpB hp hz
  refine hX.differentiableAt_backMap ?_
  rw [(B.coordMap_fst hpB hp h2).2]
  exact (B.G_value q (B.Uq_subset hq)).2

/-- **The replacement of the value leads from solutions to solutions.** -/
theorem solution_rep (hfree : ∀ {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked), IsSolutionFor 𝒰 Λ β → ∀ q, IsSolutionFor 𝒰 Λ (β.setSphere h q)) {p : X.Sp 0} (hpB : p ∈ B.O) (hp : p ∈ X.O) (hs : IsSolutionFor 𝒰 Λ (glued p hp)) (q : Q) (hp' : hX.rep q p ∈ X.O) :
    IsSolutionFor 𝒰 Λ (glued (hX.rep q p) hp') ∧ (glued (hX.rep q p) hp').data.top = (glued p hp).data.top ∧ buildingClass δ (glued (hX.rep q p) hp') = setSphereClass (buildingClass δ (glued p hp)) q := by
  have hm := B.isMarked hpB hp
  obtain ⟨f⟩ := hX.nonempty_iso_glued_rep hp (B.areas p hpB hp) q hp' hm
  refine ⟨(hfree hm hs q).iso ⟨f⟩, f.top_eq.symm, ?_⟩
  rw [setSphereClass_buildingClass hm]
  exact (buildingClass_eq.2 ⟨f⟩).symm

end Params

/-! ## The chart of the representative -/

variable {R : CRRep δ} {x : R.S.A.Obj} {T : ChartTriv R x} {j : Fin (T.i.X.B.top + 1)} {hX : T.i.X.IsSphereChart j} (B : SphereBox hX T.V' e q₁ q₀ qs)

/-- A solution over an object is a solution over the parameter. -/
theorem _root_.SFT.IsSolutionFor.of_class {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {α β : Building H 3 (δ.δ 0).δ} (h : IsSolutionFor 𝒰 Λ α) (he : buildingClass δ α = buildingClass δ β) : IsSolutionFor 𝒰 Λ β := h.iso (buildingClass_eq.1 he)

theorem isOneSol_iff {y : R.S.A.Obj} (hy : y ∈ T.V) : IsOneSol R 𝒰 Λ y ↔ IsSolutionFor 𝒰 Λ (glued (T.pt y).1 (T.pt y).2) ∧ (glued (T.pt y).1 (T.pt y).2).data.top = 0 := by
  constructor
  · rintro ⟨γ, h1, h2, h3⟩
    have h4 := h1.symm.trans (T.g_eq hy)
    obtain ⟨f⟩ := buildingClass_eq.1 h4
    exact ⟨h3.of_class h4, f.top_eq.symm.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, T.g_eq hy, h2, h1⟩

theorem isOneSol_symm {p : T.i.X.Sp 0} (hp : p ∈ T.i.X.O) (hV : (ULift.up ⟨p, hp⟩ : T.i.X.Space) ∈ T.V') (h1 : IsSolutionFor 𝒰 Λ (glued p hp)) (h2 : (glued p hp).data.top = 0) : IsOneSol R 𝒰 Λ (T.chart.φ.symm p) :=
  ⟨_, T.g_symm hp hV, h2, h1⟩

theorem apply_symm {p : T.i.X.Sp 0} (hp : p ∈ T.i.X.O) (hV : (ULift.up ⟨p, hp⟩ : T.i.X.Space) ∈ T.V') : (show T.i.X.Sp 0 from T.chart.φ (T.chart.φ.symm p)) = p :=
  (T.chart_apply _).trans (congrArg (fun a : T.i.X.Space => a.down.1) (T.pt_chart_symm hp hV))

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr)

include h hn hR in
/-- An object over a solution is smooth. -/
theorem _root_.SFT.IsOneSol.mem_smoothSet {y : R.S.A.Obj} (hy : IsOneSol R 𝒰 Λ y) : y ∈ R.S.A.X.PObj.smoothSet := by
  obtain ⟨γ, h1, -, h3⟩ := hy
  obtain ⟨-, -, h4, -⟩ := h.exists_level hR (isTameFredholm_rep hn hR).1 h3 h1
  exact h4

include h hn hR hz in
set_option maxHeartbeats 1000000 in
/-- **The derivative of the coordinates is injective on the kernels.** -/
theorem eq_zero_of_ker {y : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ T.V) (hyB : (T.pt (R.S.A.X.PObj.levelVal 1 y)).1 ∈ B.O) (hs : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y))
    {L : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 y}} (hL : L ∈ (linearization R.F (pullΛ R Λ) y).support) {α : R.S.A.X.PObj.tangentFiber y} (hα : L α = 0)
    (h0 : fderiv ℝ (hX.coordMap B.z B.g) (T.pt (R.S.A.X.PObj.levelVal 1 y)).1 (show T.i.X.Sp 0 from chartVec T.chart.isChart α.1) = 0) : α = 0 := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hsm := hs.mem_smoothSet h hn hR
  obtain ⟨γ, h1, h2, h3⟩ := id hs
  have hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 y)) := by rw [pullΛ_section hR hF.1.1.1 Λ h1]; exact h3.2
  obtain ⟨K⟩ := h.nonempty_kernelBranching hF hft (a := γ.cls) ⟨show R.g _ ∈ 𝒰 from h1 ▸ h3.1, (γ, none), h1.symm, rfl⟩ hpos
  obtain ⟨a, hya, hT⟩ := exists_sheet_of_mem_support hF K K.mem_U hsm hL
  have hd : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 y) = 0 := (degIndex_eq_top h1).trans h2
  have hα' : α.1 ∈ R.S.A.X.PObj.submanifoldTangent (K.M a) (R.S.A.X.PObj.levelVal 1 y) := by rw [hT]; exact ⟨α, hα, rfl⟩
  have hys : R.S.A.X.PObj.levelVal 1 y ∈ T.chart.φ.source := by rw [T.chart_source]; exact hy
  have hsol := ((isOneSol_iff hy).1 hs).1
  have g1 := B.differentiableAt_back hyB (T.pt _).2 (hz _ hsol)
  have g2 := ((hX.contDiff_coordMap B.z B.hg).differentiable (by simp)) (T.pt (R.S.A.X.PObj.levelVal 1 y)).1
  let κ : T.i.X.Sp 0 → T.i.X.Sp 0 := fun p => hX.backMap B.G (hX.coordMap B.z B.g p) - p
  let κ' : T.i.X.Sp 0 →L[ℝ] T.i.X.Sp 0 := (fderiv ℝ (hX.backMap B.G) (hX.coordMap B.z B.g (T.pt (R.S.A.X.PObj.levelVal 1 y)).1)).comp (fderiv ℝ (hX.coordMap B.z B.g) (T.pt (R.S.A.X.PObj.levelVal 1 y)).1) - ContinuousLinearMap.id ℝ _
  have hκ : HasFDerivAt κ κ' (T.pt (R.S.A.X.PObj.levelVal 1 y)).1 := (HasFDerivAt.comp (g := hX.backMap B.G) (T.pt (R.S.A.X.PObj.levelVal 1 y)).1 g1.hasFDerivAt g2.hasFDerivAt).sub (hasFDerivAt_id _)
  have hnear : ∀ᶠ a' in 𝓝[K.M a] (R.S.A.X.PObj.levelVal 1 y), κ (T.pt a').1 = 0 := by
    have e1 : ∀ᶠ a' in 𝓝 (R.S.A.X.PObj.levelVal 1 y), a' ∈ T.V := by rw [← T.chart_source]; exact T.chart.φ.isOpen_source.mem_nhds hys
    have e2 : ∀ᶠ a' in 𝓝 (R.S.A.X.PObj.levelVal 1 y), (T.pt a').1 ∈ B.O := (T.chart.φ.continuousOn_toFun.continuousAt (T.chart.φ.isOpen_source.mem_nhds hys)).eventually (B.isOpen_O.mem_nhds hyB)
    have e3 : ∀ᶠ a' in 𝓝 (R.S.A.X.PObj.levelVal 1 y), R.g a' ∈ 𝒰 := (continuous_g R).continuousAt.eventually (h.isOpen.mem_nhds (h1 ▸ h3.1))
    filter_upwards [mem_nhdsWithin_of_mem_nhds e1, mem_nhdsWithin_of_mem_nhds e2, mem_nhdsWithin_of_mem_nhds e3, self_mem_nhdsWithin] with a' h4 h5 h6 h7
    have h8 := K.pos_of_mem_M hF.1.1.1 h7
    rw [pullΛ_section hR hF.1.1.1 Λ (T.g_eq h4)] at h8
    rw [T.g_eq h4] at h6
    exact sub_eq_zero.2 (B.backMap_eq h5 (T.pt a').2 (hz _ ⟨h6, h8⟩))
  have key := MPolyfold.fderiv_chartVec_eq_zero (K.isSubmanifoldOfDim a) hya (fun β hβ => MPolyfold.isReducedVec_of_degIndex_eq_zero (isTame_rep R) hsm hd hβ.1) T.chart.isChart hys (κ := κ) (κ' := κ') hκ hnear hα'
  have key2 : (show T.i.X.Sp 0 from chartVec T.chart.isChart α.1) = 0 := by
    have h4 : fderiv ℝ (hX.backMap B.G) (hX.coordMap B.z B.g (T.pt (R.S.A.X.PObj.levelVal 1 y)).1) (fderiv ℝ (hX.coordMap B.z B.g) (T.pt (R.S.A.X.PObj.levelVal 1 y)).1 (show T.i.X.Sp 0 from chartVec T.chart.isChart α.1)) - (show T.i.X.Sp 0 from chartVec T.chart.isChart α.1) = 0 := key
    rw [h0, map_zero, zero_sub, neg_eq_zero] at h4
    exact h4
  have h5 : fiberCoord T.chart.isChart hys α = fiberCoord T.chart.isChart hys 0 := (show fiberCoord T.chart.isChart hys α = 0 from key2).trans (map_zero _).symm
  exact Subtype.ext (chartVec_injOn T.chart.isChart hys (congrArg _ α.2) (congrArg _ (0 : R.S.A.X.PObj.tangentFiber y).2) h5)

end SphereBox

end SFT
