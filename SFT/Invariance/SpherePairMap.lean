import SFT.Invariance.SphereChartPair

/-!
# The map between the charts with two values on the marked sphere

Let `X` be data for a chart which is adapted to the marked sphere, and `q`, `q'` two values with charts `X_q`, `X_{q'}`. The map `ρ_{q'}` which replaces the values on the sphere by `(ℓ_i(ũ), q')` maps the parameters of `X_q` near the centre to parameters of `X_{q'}`.

* **`isScSmooth_rep`**, `rep_rep`, `rep_centerS`.
* **`rep_mem`**: the points of `X_q` go to points of `X_{q'}`.
* **`retr_rep`**: `ρ_{q'}` commutes with the retractions of the two charts.
* **`exists_iso_glued_rep`**: the building of `X_{q'}` at `ρ_{q'}(p)` is the building of `X_q` at `p` with the constant map `q'` on the marked sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile IsCutoff fstSc sndSc)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q]

omit [T2Space Q] in
theorem levelRetr_withMaps {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} (a' : (NodedSurface.sigma Y).S → ℝ) (u' : (NodedSurface.sigma Y).S → Q) (hB : B.IsBuilding 3 (δ.δ 0).δ)
    (hB' : (B.withMaps a' u').IsBuilding 3 (δ.δ 0).δ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (A : Anchors B) (lam : Fin (B.top + 1) → ℝ) (v : (ZSp δ hB N) 0) :
    levelRetr (𝔅.withMaps a' u') (L.withMaps a' u') hB' (A.withMaps a' u') lam v = levelRetr 𝔅 L hB A lam v := by
  have e1 : ∀ c, zShift (𝔅.withMaps a' u') (L.withMaps a' u') hB' c v = zShift 𝔅 L hB c v := fun c => by
    refine Constraints.ext_mapOf (hB := hB) (𝔅 := 𝔅) (L := L) ?_ fun y hy => ?_
    · have e2 : ZSp.par (zShift 𝔅 L hB c v) = shiftPar hB c (ZSp.par v) := by unfold zShift; exact ZSp.par_mk _ _
      have e3 : ZSp.par (hB := hB') (zShift (𝔅.withMaps a' u') (L.withMaps a' u') hB' c v) = shiftPar hB' c (ZSp.par (hB := hB') v) := by unfold zShift; exact ZSp.par_mk _ _
      exact e3.trans e2.symm
    · exact (mapOf_zShift (𝔅.withMaps a' u') (L.withMaps a' u') hB' c v hy).trans (mapOf_zShift 𝔅 L hB c v hy).symm
  exact e1 (lam - anchorLevel 𝔅 L hB A v)

namespace ChartData

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i)

namespace IsSphereChart

/-! ## 1. The map on the parameters -/

theorem isScSmooth_rep (q : Q) : IsScSmooth (E := X.Sp) (F := X.Sp) univ (hX.rep q) := by
  have hu := isScDomain_univ X.Sp
  have hr : IsScSmooth (E := X.Sp) (F := ScBanach.const (Fin X.B.top → ℝ)) univ fun p => p.1.1 := ((fstSc _ _).comp (fstSc (GSp δ X.hB X.N) _)).isScSmooth hu
  have ha : IsScSmooth (E := X.Sp) (F := ScBanach.const (FloorNode X.B → ℂ)) univ fun p => p.1.2.1 := ((fstSc _ _).comp ((sndSc _ _).comp (fstSc (GSp δ X.hB X.N) _))).isScSmooth hu
  have hv : IsScSmooth (E := X.Sp) (F := ZSp δ X.hB X.N) univ fun p => p.1.2.2 := ((sndSc _ _).comp ((sndSc _ _).comp (fstSc (GSp δ X.hB X.N) _))).isScSmooth hu
  exact IsScSmooth.scPair hu (IsScSmooth.scPair hu hr (IsScSmooth.scPair hu ha (IsScSmooth.comp hu (isScDomain_univ _) (isScSmooth_replL hX.levelPart X.𝓕.𝔅 X.L q) hv (mapsTo_univ _ _))))
    ((sndSc _ _).isScSmooth hu)

theorem continuous_rep (q : Q) : Continuous (hX.rep q) := continuous_of_isScSmooth (hX.isScSmooth_rep q)

theorem rep_rep (q q' : Q) (p : X.Sp 0) : hX.rep q (hX.rep q' p) = hX.rep q p := congrArg (fun v => (((p.1.1, p.1.2.1, v), p.2) : X.Sp 0)) (replL_replL hX.levelPart X.𝓕.𝔅 X.L q q' p.1.2.2)

/-- **The centre goes to the centre.** -/
theorem rep_centerS (q q' : Q) : hX.rep q' (hX.centerS q) = hX.centerS q' := hX.rep_rep q' q X.center

theorem rep_center (q : Q) : hX.rep q X.center = hX.centerS q := rfl

theorem tgt_rep (q : Q) (p : X.Sp 0) : tgt X.hβ X.𝓕.𝔅 X.R X.hB (hX.rep q p).1 = (p.1.1, p.1.2.1, replL hX.levelPart X.𝓕.𝔅 X.L q (tgt X.hβ X.𝓕.𝔅 X.R X.hB p.1).2.2) := tgt_replL hX.levelPart X.anchorsOff q p.1

/-! ## 2. The points of the two charts -/

variable [CompactSpace Q] {q q' : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q) (hq' : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q')

theorem lam_chart : (hX.chart q hq).lam = X.lam := anchorLevel_replL hX.levelPart X.𝓕.𝔅 X.L q X.v₀

theorem tgt_chart (x : (GSp δ X.hB X.N) 0) : tgt (hX.chart q hq).hβ (hX.chart q hq).𝓕.𝔅 (hX.chart q hq).R (hX.chart q hq).hB x = tgt X.hβ X.𝓕.𝔅 X.R X.hB x := tgt_withMaps (hX.aS q) (hX.uS q) X.hB (hX.hBS q) X.𝓕.𝔅 X.L X.hβ X.R x

theorem kap_chart {v : (ZSp δ X.hB X.N) 0} (hv : v ∈ hX.KS.dom X.L X.hB) : (hX.chart q hq).K.kap (hX.chart q hq).L (hX.chart q hq).hB v = hX.KS.kap X.L X.hB v := Constraints.kap_withMaps (hX.aS q) (hX.uS q) (hB := X.hB) (hB' := hX.hBS q) (K := hX.KS) hv

set_option maxHeartbeats 1000000 in
/-- **The points of the chart with the value `q`**, in terms of the data of `X`. -/
theorem of_mem_chart {p : X.Sp 0} (hp : p ∈ (hX.chart q hq).O) : (p ∈ (hX.chart q hq).U ∧ (∀ m, 0 ≤ p.1.1 m) ∧ p.1.2.2 ∈ hX.KS.dom X.L X.hB ∧ tgt X.hβ X.𝓕.𝔅 X.R X.hB p.1 = p.1 ∧ hX.KS.kap X.L X.hB p.1.2.2 = p.1.2.2) ∧ X.level p = X.lam := by
  obtain ⟨⟨h1, -, h3, h4, h5⟩, h6⟩ := (mem_O_iff (X := hX.chart q hq) (p := p)).1 hp
  have h2 : ∀ m, 0 ≤ p.1.1 m := r_nonneg (X := hX.chart q hq) hp
  have h3' : p.1.2.2 ∈ hX.KS.dom X.L X.hB := h3
  have h4' := (hX.tgt_chart hq p.1).symm.trans h4
  have h5' := (hX.kap_chart hq h3').symm.trans h5
  have h6' : X.level p = X.lam := h6.trans (hX.lam_chart hq)
  exact ⟨⟨h1, h2, h3', h4', h5'⟩, h6'⟩

theorem mem_chart {p : X.Sp 0} (h1 : p ∈ (hX.chart q hq).U) (h2 : ∀ m, 0 ≤ p.1.1 m) (h3 : p.1.2.2 ∈ hX.KS.dom X.L X.hB) (h4 : tgt X.hβ X.𝓕.𝔅 X.R X.hB p.1 = p.1) (h5 : hX.KS.kap X.L X.hB p.1.2.2 = p.1.2.2) (h6 : X.level p = X.lam) : p ∈ (hX.chart q hq).O :=
  (mem_O_iff (X := hX.chart q hq)).2 ⟨⟨h1, ((hX.chart q hq).near p h1 h2).1.1, h3, (hX.tgt_chart hq p.1).trans h4, (hX.kap_chart hq h3).trans h5⟩, h6.trans (hX.lam_chart hq).symm⟩

/-- **The map sends points of `X_q` to points of `X_{q'}`**, if they lie in the neighbourhood of the centre. -/
theorem rep_mem {p : X.Sp 0} (hp : p ∈ (hX.chart q hq).O) (h : hX.rep q' p ∈ (hX.chart q' hq').U) : hX.rep q' p ∈ (hX.chart q' hq').O := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hX.of_mem_chart hq hp
  refine hX.mem_chart hq' h h2 (Constraints.mem_dom_replL' hX.levelPart (hK := hX.pts_notMem) q' h3) ?_ ?_ ?_
  · rw [hX.tgt_rep, h4]; rfl
  · exact (Constraints.kap_replL' hX.levelPart (hK := hX.pts_notMem) q' h3).trans (congrArg _ h5)
  · exact (anchorLevel_replL hX.levelPart X.𝓕.𝔅 X.L q' p.1.2.2).trans h6

/-- The same for the chart `X` itself. -/
theorem rep_mem_of_mem {p : X.Sp 0} (hp : p ∈ X.O) (h : hX.rep q p ∈ (hX.chart q hq).U) : hX.rep q p ∈ (hX.chart q hq).O := by
  have h7 := r_nonneg hp
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := mem_O_iff.1 hp
  refine hX.mem_chart hq h h7 (Constraints.mem_dom_replL hX.levelPart (hK := hX.pts_notMem) q h3) ?_ ?_ ?_
  · rw [hX.tgt_rep, h4]; rfl
  · exact (Constraints.kap_replL hX.levelPart (hK := hX.pts_notMem) q h3).trans (congrArg _ h5)
  · exact (anchorLevel_replL hX.levelPart X.𝓕.𝔅 X.L q p.1.2.2).trans h6

/-- The points near the centre go to points of `X_{q'}`. -/
theorem eventually_rep_mem : ∀ᶠ p in 𝓝 (hX.centerS q), p ∈ (hX.chart q hq).O → hX.rep q' p ∈ (hX.chart q' hq').O := by
  have h1 : hX.rep q' (hX.centerS q) ∈ (hX.chart q' hq').U := by rw [hX.rep_centerS]; exact (hX.chart q' hq').center_mem_U
  filter_upwards [(hX.continuous_rep q').continuousAt.eventually ((hX.chart q' hq').isOpen_U.mem_nhds h1)] with p h hp using hX.rep_mem hq hq' hp h

omit [CompactSpace Q] in
/-- **The map commutes with the retraction onto the solutions with values in `ℝ × Q` and given levels**, in terms of the data of `X`. -/
theorem ret_rep (q' : Q) {p : X.Sp 0} (h : levelRetr X.𝓕.𝔅 X.L X.hB X.A X.lam p.1.2.2 ∈ hX.KS.dom X.L X.hB) :
    X.𝓕.mRet X.hβ X.R X.hB hX.KS (X.𝓕.sRet (L := X.L) X.hB X.A X.lam (hX.rep q' p)) = hX.rep q' (X.𝓕.mRet X.hβ X.R X.hB hX.KS (X.𝓕.sRet (L := X.L) X.hB X.A X.lam p)) := by
  have h1 : X.𝓕.sRet (L := X.L) X.hB X.A X.lam (hX.rep q' p) = hX.rep q' (X.𝓕.sRet (L := X.L) X.hB X.A X.lam p) :=
    congrArg (fun v => (((p.1.1, p.1.2.1, v), p.2) : X.Sp 0)) (levelRetr_replL hX.levelPart X.lam q' p.1.2.2)
  have h2 := (kap_tgt (hβ := X.hβ) (R := X.R) (K := hX.KS) X.anchorsOff (x := ((p.1.1, p.1.2.1, levelRetr X.𝓕.𝔅 X.L X.hB X.A X.lam p.1.2.2) : (GSp δ X.hB X.N) 0)) h).1
  have h3 := hX.tgt_rep q' (X.𝓕.sRet (L := X.L) X.hB X.A X.lam p)
  rw [h1]
  refine Prod.ext ?_ rfl
  refine (congrArg (kapG X.L X.hB hX.KS) h3).trans ?_
  exact congrArg (fun v => ((p.1.1, p.1.2.1, v) : (GSp δ X.hB X.N) 0)) (Constraints.kap_replL' hX.levelPart (hK := hX.pts_notMem) q' h2)

theorem levelRetr_chart (v : (ZSp δ X.hB X.N) 0) : levelRetr (hX.chart q hq).𝓕.𝔅 (hX.chart q hq).L (hX.chart q hq).hB (hX.chart q hq).A (hX.chart q hq).lam v = levelRetr X.𝓕.𝔅 X.L X.hB X.A X.lam v :=
  (levelRetr_withMaps (hX.aS q) (hX.uS q) X.hB (hX.hBS q) X.𝓕.𝔅 X.L X.A (hX.chart q hq).lam v).trans (congrArg (fun l => levelRetr X.𝓕.𝔅 X.L X.hB X.A l v) (hX.lam_chart hq))

set_option maxHeartbeats 1000000 in
/-- The retraction of `X_q`, in terms of the data of `X`. -/
theorem retr_chart {p : X.Sp 0} (hp : p ∈ (hX.chart q hq).retr.U) : (hX.chart q hq).retr.toFun p = X.𝓕.mRet X.hβ X.R X.hB hX.KS (X.𝓕.sRet (L := X.L) X.hB X.A X.lam p) ∧ levelRetr X.𝓕.𝔅 X.L X.hB X.A X.lam p.1.2.2 ∈ hX.KS.dom X.L X.hB := by
  have h1 : levelRetr (hX.chart q hq).𝓕.𝔅 (hX.chart q hq).L (hX.chart q hq).hB (hX.chart q hq).A (hX.chart q hq).lam p.1.2.2 ∈ hX.KS.dom X.L X.hB := hp.1.1.2
  rw [hX.levelRetr_chart hq] at h1
  refine ⟨?_, h1⟩
  have h2 := (kap_tgt (hβ := X.hβ) (R := X.R) (K := hX.KS) X.anchorsOff (x := ((p.1.1, p.1.2.1, levelRetr X.𝓕.𝔅 X.L X.hB X.A X.lam p.1.2.2) : (GSp δ X.hB X.N) 0)) h1).1
  have e0 : (hX.chart q hq).retr.toFun p = ((p.1.1, p.1.2.1, (hX.chart q hq).K.kap (hX.chart q hq).L (hX.chart q hq).hB (tgt (hX.chart q hq).hβ (hX.chart q hq).𝓕.𝔅 (hX.chart q hq).R (hX.chart q hq).hB
      ((p.1.1, p.1.2.1, levelRetr (hX.chart q hq).𝓕.𝔅 (hX.chart q hq).L (hX.chart q hq).hB (hX.chart q hq).A (hX.chart q hq).lam p.1.2.2) : (GSp δ X.hB X.N) 0)).2.2), p.2) := rfl
  refine e0.trans (congrArg (fun v => (((p.1.1, p.1.2.1, v), p.2) : X.Sp 0)) ?_)
  rw [hX.levelRetr_chart hq, hX.tgt_chart hq]
  exact hX.kap_chart hq h2

/-- **The map commutes with the retractions of the two charts.** -/
theorem retr_rep {p : X.Sp 0} (hp : p ∈ (hX.chart q hq).retr.U) (hp' : hX.rep q' p ∈ (hX.chart q' hq').retr.U) : (hX.chart q' hq').retr.toFun (hX.rep q' p) = hX.rep q' ((hX.chart q hq).retr.toFun p) := by
  obtain ⟨h1, h2⟩ := hX.retr_chart hq hp
  rw [(hX.retr_chart hq' hp').1, h1]
  exact hX.ret_rep q' h2

/-! ## 3. The glued buildings -/

omit [T2Space Q] [CompactSpace Q] in
/-- Data with the same maps off the punctures are isomorphic. -/
theorem _root_.SFT.exists_iso_withMaps {X : NodedSurface} {D : BuildingData H X} {a₁ a₂ : X.S → ℝ} {u₁ u₂ : X.S → Q} (h₁ : (D.withMaps a₁ u₁).IsBuilding 3 (δ.δ 0).δ) (h₂ : (D.withMaps a₂ u₂).IsBuilding 3 (δ.δ 0).δ)
    (ha : ∀ x ∉ D.punct, a₂ x = a₁ x) (hu : ∀ x ∉ D.punct, u₂ x = u₁ x) : ∃ f : Building.Iso (⟨X, D.withMaps a₁ u₁, h₁⟩ : Building H 3 (δ.δ 0).δ) ⟨X, D.withMaps a₂ u₂, h₂⟩, ∀ x, f.φ.φ x = x := by
  have e1 : ∀ x : X.S, (NodedSurface.Iso.refl X).φ x = x := fun _ => rfl
  have e2 : ∀ s : Set X.S, (NodedSurface.Iso.refl X).φ '' s = s := fun s => image_id s
  refine ⟨⟨NodedSurface.Iso.refl X, e2 _, e2 _, e2 _, fun _ => rfl, fun z z' => ?_, hu, 0, fun x hx => (ha x hx).trans (add_zero _).symm⟩, e1⟩
  have e3 : ∀ z : X.S, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NodedSurface.Iso.refl X).φ z = ContinuousLinearMap.id ℝ E2 := fun z => mfderiv_id
  rw [e3, e3]
  exact (image_id _).symm

end IsSphereChart

end ChartData

end SFT
