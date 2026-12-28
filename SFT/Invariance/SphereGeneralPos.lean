import SFT.Invariance.SpherePairs
import SFT.Invariance.SpherePairMain
import SFT.Invariance.SphereOver
import SFT.Invariance.SphereVarLift
import SFT.Invariance.SphereMarkDerivative
import SFT.Invariance.SphereRegular
import SFT.Invariance.SphereChartAreas
import SFT.Invariance.BlockPosition

/-!
# General position after the replacement of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14, 15 and 18; for the regular values: Milnor, *Topology from the Differentiable Viewpoint*, §§2 and 3.

Let `Λ₀` be a multisection without perturbation on the marked sphere, in general position at its solutions, and let `q` be a regular value of the marked sphere on the solutions with one floor.

* `dMark_sub`: the derivative of the mean value of the marked sphere is additive on the tangent spaces.
* `ChartPair.carries_refl`: if the forms with `Λ > 0` are `0` on the marked sphere, then the identity of a chart carries `Λ` to `Λ`.
* `exists_preimage_zero_on_sphere`: at a solution for `Λ₀` with the constant value `q` on the marked sphere, every vector whose form is `0` on the marked sphere is the value of the operator at a tangent vector whose field is `0` on the marked sphere. Here the regularity of `q` is used.
* **`generalPos_viaSphere`**: `Λ₀ ∘ r_q` is in general position at its solutions with one floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData RetractBundle Building Polyfold.SBLocalization StrongPolyfoldBundle SFT.Filler
open SFT.Fredholm (Ambient tanMap)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}

/-- The derivative of a map to a vector space is additive on the tangent spaces. -/
theorem imageVec_sub {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : X → ULift.{1} W} (hf : P.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, W) W Homeomorph.ulift.{1}) f)
    {x : P.Level 1} (τ κ : P.tangentFiber x) : imageVec Homeomorph.ulift.{1} hf (τ - κ).1 = imageVec Homeomorph.ulift.{1} hf τ.1 - imageVec Homeomorph.ulift.{1} hf κ.1 := by
  obtain ⟨c⟩ := P.nonempty_presentedChart (P.levelVal 1 x)
  obtain ⟨T, hT⟩ := exists_clm_imageVec_fiber hf c.isChart c.mem_source
  have h1 : ∀ σ : P.tangentFiber x, imageVec Homeomorph.ulift.{1} hf σ.1 = T (fiberCoord c.isChart c.mem_source σ) := fun σ => (hT σ.1 (congrArg (P.levelVal 1) σ.2)).symm
  rw [h1, h1, h1, map_sub, map_sub]

/-- **The derivative of the mean value of the marked sphere** is additive on the tangent spaces. -/
theorem dMark_sub {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Φ : Q → V} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) {x : R.S.A.X.PObj.Level 1} (τ κ : R.S.A.X.PObj.tangentFiber x) :
    dMark R hΦ (τ - κ).1 = dMark R hΦ τ.1 - dMark R hΦ κ.1 := imageVec_sub _ τ κ

/-- **The identity of a chart carries `Λ` to `Λ`**, if the forms with `Λ > 0` are `0` on the marked sphere. -/
theorem ChartPair.carries_refl {𝒰 : Set (BldSpace δ)} (h𝒰 : IsOpen 𝒰) {Λ : FormSpace δ → ℚ≥0} (hΛ : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → α.IsMarked → ∀ e : α.Forms, 0 < Λ (formClass α e) → SphereZero e)
    {i : CRChart δ fun _ => True} {j : Fin (i.X.B.top + 1)} (hX : i.X.IsSphereChart j) (hA : i.X.AreaNear) (hi : buildingClass δ (bld i.X.hB) ∈ 𝒰) : (ChartPair.refl i i.X.sph).Carries Λ Λ := by
  filter_upwards [i.full.eventually_class_mem h𝒰 hi, i.full.eventually_class_mem isClopen_markedSet.isOpen (mem_markedSet.2 hX.marked), hA] with p h1 h2 h3 hp hd ξ hξ hpos
  exact ⟨hpos, fun y hy => hX.evF_eq_zero i.D.toFormData hp (hX.sphereSet_glued hp (h3 hp)) hξ (hΛ _ (h1 hp) (mem_markedSet.1 (h2 hp)) _ hpos) hy⟩

set_option maxHeartbeats 1000000 in
/-- **Preimages with the field `0` on the marked sphere.** The building at the centre of the chart is a solution with the constant value `q` on the marked sphere, the operator `L` is onto, and the derivative of the value of the marked sphere is onto on its kernel. -/
theorem exists_preimage_zero_on_sphere (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hf : R.S.A.E.IsScFredholmSectionFunctor R.F) {Λ : FormSpace δ → ℚ≥0} {i : CRChart δ fun _ => True} {j : Fin (i.X.B.top + 1)} (hX : i.X.IsSphereChart j) (hA : i.X.AreaNear)
    {x : R.S.A.X.PObj.Level 1} (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x)) (hP : (ChartPair.refl i i.X.sph).Carries Λ Λ) (hd : Nonempty (LocalLinData R.S.A (pullΛ R Λ) x)) (𝒜 : Ambient J (emC i.X.L))
    (ht : i.X.B.top = 0) (hl : ∀ m, (bld i.X.hB).IsLevel δ m) {r : ℝ} {q : Q} (ha : ∀ y ∈ i.X.sph, i.X.B.a y = r) (hu : ∀ y ∈ i.X.sph, i.X.B.u y = q) (hcr : ∀ y ∈ i.X.sph, (bld i.X.hB).crSection δ y = 0)
    {q₁ : Q} {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (hq₁ : q ∈ (chartAt E q₁).source) (hΦq : ∀ᶠ q' in 𝓝 q, Φ q' = extChartAt 𝓘(ℝ, E) q₁ q')
    {L : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization R.F (pullΛ R Λ) x).support) (hsurj : Surjective L) (hreg : dMark R hΦ '' kerCarrier L = univ)
    (w : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) (hw : ∀ y ∈ i.X.sph, evF 0 y (show i.X.Fm 0 from t.toTriv.chart.fiberLin t.mem_source w) = 0) :
    ∃ (τ : R.S.A.X.PObj.tangentFiber x) (u : i.X.Var 0), i.X.dVar u = t.coord τ ∧ L τ = w ∧ ∀ y ∈ i.X.sph, i.X.fldV u y = 0 := by
  have hs := ChartData.center_smooth_of_isLevel hl
  obtain ⟨τ₀, hτ₀⟩ := hsurj w
  obtain ⟨-, ⟨κ, hκ, rfl⟩, hκ'⟩ := hreg.superset (mem_univ (dMark R hΦ τ₀.1))
  have h1 : L (τ₀ - κ) = w := by rw [map_sub, hτ₀, show L κ = 0 from hκ, sub_zero]
  have h2 : dMark R hΦ (τ₀ - κ).1 = 0 := by rw [dMark_sub, hκ', sub_self]
  obtain ⟨u, hu'⟩ := t.exists_dVar_eq ht hs (τ₀ - κ)
  refine ⟨τ₀ - κ, u, hu', h1, ?_⟩
  have h3 : ∀ y ∈ i.X.sph, ∀ e, evF 0 y (scDeriv (E := i.X.Var) (F := i.X.Fm) i.X.varDom (fun u => i.D.s (i.X.var u)) 0 u) e = 0 := fun y hy e => by
    rw [← evF_operator (ChartPair.refl i i.X.sph) t t hR hf hP hd ht hs L hL u (τ₀ - κ) hu' y hy, h1, hw y hy]; rfl
  have hconn : IsConnected i.X.sph := ⟨hX.marked.nonempty_mark.mono (mark_subset_sphereSet (α := bld i.X.hB)), hX.preconnected⟩
  obtain ⟨c, hc1, hc2, hc3⟩ := ChartData.exists_const_of_scDeriv_eq_zero hX.isFreeSet hconn ha hu hl hcr i.D 𝒜 h3
  obtain ⟨a, ξ, rfl⟩ := 𝒜.exists_tv_of hc1
  have ha0 : a = 0 := hc3 j hX.levelPart.anchor
  subst ha0
  have h4 := dMark_of_const hf hΦ hX hA t ht hs hu (τ₀ - κ) u hu' hc2
  rw [h2] at h4
  have h5 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ q = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q₁) q := Filter.EventuallyEq.mfderiv_eq hΦq
  have h6 : ξ = 0 := by
    have h7 := (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := q₁) (y := q) (by rw [extChartAt_source]; exact hq₁)).injective
    rw [h5] at h4
    exact h7 (h4.symm.trans (map_zero _).symm)
  subst h6
  intro y hy
  rw [hc2 y hy]
  exact Prod.ext rfl (map_zero _)

/-- **A chart adapted to the marked sphere** at a given building, with the data for the bundle, such that the additional points are not mapped to `q`, and with constant areas near the centre, also for the chart with the value `q`. -/
theorem exists_sphereCRChart (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (q : Q) :
    ∃ (i : CRChart δ fun _ => True) (j : Fin (i.X.B.top + 1)) (hX : i.X.IsSphereChart j), i.X.AreaNear ∧ Nonempty (Building.Iso (bld i.X.hB) α) ∧ ∃ hq : ∀ z ∈ i.X.P, (i.X.K.type z).lev = none → i.X.B.u z ≠ q, (hX.chart q hq).AreaNear := by
  obtain ⟨X, hA₁, ⟨e⟩, j, hX, hq, hA⟩ := exists_sphereChart_areas α h q
  obtain ⟨W, hW, h1⟩ := X.exists_nhds_crData (.of_compactSpace X.L.smooth X.L.embedding.injective X.L.immersion)
  obtain ⟨U, a1, a2, a3, a4, h2, -, h3⟩ := X.exists_isFull hW
  obtain ⟨D⟩ := h1 U a1 a2 a3 a4 h2
  exact ⟨⟨X.withU U a1 a2 a3 a4, h3, trivial, D⟩, j, ⟨hX.marked, hX.anchors, hX.disj, hX.split⟩, hA₁.withU a1 a2 a3 a4, ⟨e⟩, hq, hA⟩

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i) {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)
  {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)

set_option maxHeartbeats 1000000 in
/-- The derivative of `ρ_q` along the variations of `X`, with values in the space of `X_q`. -/
theorem scDeriv_repU (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {V : Set (X.Var 0)} (hV : IsOpen V) (h0 : (0 : X.Var 0) ∈ V) (hVs : V ⊆ X.varDom) (v : X.Var 0) :
    scDeriv (E := X.Var) (F := (hX.chartU hq u1 u2 u3 u4).Sp) V (fun u => hX.repU hq u1 u2 u3 u4 (X.var u)) 0 v = scDeriv (E := X.Var) (F := X.Sp) X.varDom (fun u => hX.rep q (X.var u)) 0 v := by
  have hd := (relOpen_univ' X.isOpen_varDom).isScDomain
  have h1 : IsScSmooth (E := X.Var) (F := X.Sp) X.varDom (fun u => hX.rep q (X.var u)) := IsScSmooth.comp hd (isScDomain_univ _) (hX.isScSmooth_rep q) (X.isScSmooth_var hs) (mapsTo_univ _ _)
  have h2 := (isScSmooth_of_heq (hX.Sp_chartU hq u1 u2 u3 u4).symm (g := fun u => hX.rep q (X.var u)) (g' := fun u => hX.repU hq u1 u2 u3 u4 (X.var u)) HEq.rfl (h1.of_subset (relOpen_univ' hV).isScDomain hVs)).2 v
  rw [scDeriv_shrink hV hVs h0 h1.isSc1] at h2
  exact (eq_of_heq h2).symm

end ChartData.IsSphereChart

set_option maxHeartbeats 4000000 in
/-- **General position at a solution of `Λ₀ ∘ r_q` with one floor**, from general position and regularity at the solution of `Λ₀` with the constant value `q` on the marked sphere. -/
theorem isReducedOntoAtPt_viaSphere (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {V₀ : Set (BldSpace δ)} {Λ₀ : FormSpace δ → ℚ≥0} {q : Q} (hV₀ : IsOpen V₀)
    (hΛ : (sphereClass R).IsOver (R.over V₀) (pullΛ R Λ₀)) {x : R.S.A.X.PObj.Level 1} (hxs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hxb : R.S.A.X.PObj.levelVal 1 x ∉ R.S.A.X.PObj.boundary)
    {α : Building H 3 (δ.δ 0).δ} (hα : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (h : α.IsMarked) (ht : α.data.top = 0) (hz : SphereZero α.cr) (hαV : buildingClass δ (α.setSphere h q) ∈ V₀)
    (hnear : SphereNear R (pullΛ R (viaSphere q Λ₀)) (R.S.A.X.PObj.levelVal 1 x)) (hpos : 0 < pullΛ R (viaSphere q Λ₀) (R.F (R.S.A.X.PObj.levelVal 1 x)))
    {x₀ : R.S.A.X.PObj.Level 1} (hx₀ : R.g (R.S.A.X.PObj.levelVal 1 x₀) = buildingClass δ (α.setSphere h q)) (hgp : ∀ L ∈ (linearization R.F (pullΛ R Λ₀) x₀).support, Surjective L)
    {q₁ : Q} {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (hq₁ : q ∈ (chartAt E q₁).source) (hΦq : ∀ᶠ q' in 𝓝 q, Φ q' = extChartAt 𝓘(ℝ, E) q₁ q') (hreg : ∀ L ∈ branchOps R Λ₀ x₀, dMark R hΦ '' kerCarrier L = univ) :
    IsReducedOntoAtPt R.F (pullΛ R (viaSphere q Λ₀)) x := by
  obtain ⟨hf, -⟩ := isTameFredholm_rep hn hR
  have hsec : IsSection R.S.A.P R.F := hf.1.1.1
  obtain ⟨-, hz₀⟩ := (sphereClass_isOver_iff hV₀).1 hΛ
  -- the charts at `x` and at `x₀`
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x)
  obtain ⟨f₀⟩ := buildingClass_eq.1 (hα.symm.trans (buildingClass_bld T T.mem).symm)
  have hlα : ∀ m, α.IsLevel δ m := fun m => f₀.isLevel (T.isLevel_of_smooth T.mem hxs m)
  obtain ⟨i, j, hX, hA₁, ⟨e⟩, hq, hA⟩ := exists_sphereCRChart α h q
  obtain ⟨t⟩ := exists_trivAt (T.rep T.mem) (f₀.symm.trans e.symm)
  obtain ⟨U, u1, u2, u3, u4, F, ⟨D₂⟩⟩ := hX.exists_chartU hq
  obtain ⟨e₂⟩ := hX.nonempty_iso_chartU hq u1 u2 u3 u4
  have hX₂ := hX.chartU_isSphereChart hq u1 u2 u3 u4
  have hA₂ : (hX.chartU hq u1 u2 u3 u4).AreaNear := hA.withU u1 u2 u3 u4
  have hcl : buildingClass δ (bld (hX.chartU hq u1 u2 u3 u4).hB) = buildingClass δ (α.setSphere h q) := by
    rw [← buildingClass_eq.2 ⟨e₂⟩, ← setSphereClass_buildingClass, ← setSphereClass_buildingClass, buildingClass_eq.2 ⟨e⟩]
  obtain ⟨T₀⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x₀)
  obtain ⟨f₂⟩ := buildingClass_eq.1 ((buildingClass_bld T₀ T₀.mem).trans (hx₀.trans hcl.symm))
  obtain ⟨t'⟩ := exists_trivAt (i := (⟨hX.chartU hq u1 u2 u3 u4, F, trivial, D₂⟩ : CRChart δ fun _ => True)) (T₀.rep T₀.mem) f₂
  have hl : ∀ m, (bld i.X.hB).IsLevel δ m := fun m => e.isLevel (hlα m)
  have hl₂ : ∀ m, (bld (hX.chartU hq u1 u2 u3 u4).hB).IsLevel δ m := fun m => e₂.isLevel_near (Building.isLevel_setSphere hX.marked q (hl m))
  have hs := ChartData.center_smooth_of_isLevel hl
  have hs₂ := ChartData.center_smooth_of_isLevel hl₂
  have hti : i.X.B.top = 0 := e.top.symm.trans ht
  have hti₂ : (hX.chartU hq u1 u2 u3 u4).B.top = 0 := hti
  -- the constant values
  obtain ⟨r, q₀, ha, hu⟩ := hX.marked.exists_const (sphereZero_cr_iso e hz)
  have hcr : ∀ y ∈ i.X.sph, (bld i.X.hB).crSection δ y = 0 := fun y ⟨z, h1, h2⟩ => sphereZero_iff.1 (sphereZero_cr_iso e hz) z h1 y h2
  have hz₂ : SphereZero (bld (hX.chartU hq u1 u2 u3 u4).hB).cr := sphereZero_cr_iso e₂.symm (by rw [← setSphereForm_cr]; exact sphereZero_setSphereForm _ _)
  have hcr₂ : ∀ y ∈ (hX.chartU hq u1 u2 u3 u4).sph, (bld (hX.chartU hq u1 u2 u3 u4).hB).crSection δ y = 0 := fun y ⟨z, h1, h2⟩ => sphereZero_iff.1 hz₂ z h1 y h2
  obtain ⟨𝒜⟩ : Nonempty (Ambient J (emC i.X.L)) := SFT.Fredholm.exists_ambient J (isProperEmbedding_emC i.X.L)
  obtain ⟨𝒜₂⟩ : Nonempty (Ambient J (emC (hX.chartU hq u1 u2 u3 u4).L)) := SFT.Fredholm.exists_ambient J (isProperEmbedding_emC _)
  -- the pair of charts and the germ
  have hP := hX.carries_spherePair hq u1 u2 u3 u4 F D₂ hA₁ Λ₀
  have hP₂ := ChartPair.carries_refl hV₀ hz₀ (i := (⟨hX.chartU hq u1 u2 u3 u4, F, trivial, D₂⟩ : CRChart δ fun _ => True)) hX₂ hA₂ (hcl ▸ hαV)
  have hd : Nonempty (LocalLinData R.S.A (pullΛ R Λ₀) x₀) := nonempty_localLinData_of_hasRepNear ((sphereClass R).hasRepNear (hΛ.2 _ (by change R.g _ ∈ V₀; rw [hx₀]; exact hαV)))
  refine ((hX.spherePair hq u1 u2 u3 u4 F D₂ hA₁).germ t t' hti hs hR hsec).isReducedOntoAtPt_of_sub_mem hf ((hX.spherePair hq u1 u2 u3 u4 F D₂ hA₁).supports_germ t t' hti hs hR hsec hP) (fun _ => hd)
    (sphereFib R (R.S.A.X.PObj.levelVal 1 x) : Set _) (exists_sub_mem_sphereFib hn hR hxb hnear hpos) fun Lb hLb w hw => ?_
  have hUs := (hX.spherePair hq u1 u2 u3 u4 F D₂ hA₁).isOpen_varSet t t'
  -- the form of `w` is `0` on the marked sphere
  have hw0 : ∀ y ∈ i.X.sph, evF 0 y (show i.X.Fm 0 from t.toTriv.vec w.1) = 0 := fun y hy => by
    obtain ⟨g₁⟩ := buildingClass_eq.1 (hα.symm.trans (buildingClass_bld t.toTriv t.toTriv.mem).symm)
    have h1 := (mem_sphereVec_iff t.toTriv.mem w).1 hw (h.iso g₁ le_rfl (δ.δ 0).pos (δ.δ 0).lt)
    exact hX.evF_eq_zero i.D.toFormData (t.toTriv.pt (R.S.A.X.PObj.levelVal 1 x)).2 (ChartData.IsSphereChart.sphereSet_center _ (congrArg (fun c => c.down.1) t.center)) (t.toTriv.vec_mem t.toTriv.mem w.2) ((t.toTriv.up_form t.toTriv.mem w) ▸ h1) hy
  -- a tangent vector at `x₀`
  obtain ⟨w', hw'⟩ := (hX.spherePair hq u1 u2 u3 u4 F D₂ hA₁).exists_fib t t' w
  have hw'0 : ∀ y ∈ i.X.sph, evF (hB := hX.hBS q) 0 y (hX.cutU hq u1 u2 u3 u4 0 (t.toTriv.vec w.1)) = 0 := fun y hy => ContinuousLinearMap.ext fun e => by
    rw [hX.evF_cutU hq u1 u2 u3 u4 y _ e, show hX.cutOp 0 (t.toTriv.vec w.1) = t.toTriv.vec w.1 from hX.levelPart.free.cutF_eq_self i.X.hB hw0, hw0 y hy]; rfl
  have hsph : (hX.chartU hq u1 u2 u3 u4).sph = i.X.sph := hX.sph_chart hq
  obtain ⟨τ, u', h1, h2, h3⟩ := exists_preimage_zero_on_sphere (i := (⟨hX.chartU hq u1 u2 u3 u4, F, trivial, D₂⟩ : CRChart δ fun _ => True)) hR hf hX₂ hA₂ t' hP₂ hd 𝒜₂ hti₂ hl₂ (fun y hy => hX.aS_mem (hsph.subset hy)) (fun y hy => hX.uS_mem (hsph.subset hy)) hcr₂ hΦ hq₁ hΦq (hLb ()) (hgp _ (hLb ())) (hreg _ (hLb ())) w'
    fun y hy => (congrArg (evF (hB := hX.hBS q) 0 y) hw').trans (hw'0 y (hsph.subset hy))
  -- the variation at `x`
  obtain ⟨v, h4, h5⟩ := hX.exists_var_lift hq u1 u2 u3 u4 hl hs₂ hti i.D 𝒜 ha hu hcr u' fun y hy => h3 y (hsph.superset hy)
  refine ⟨v, fun _ => τ, fun _ => ⟨?_, ?_⟩, fun y => ?_⟩
  · refine h1.symm.trans (h4.symm.trans (hX.scDeriv_repU hq u1 u2 u3 u4 hs hUs ((hX.spherePair hq u1 u2 u3 u4 F D₂ hA₁).zero_mem_varSet t t' hs) (fun _ hu => ((hX.spherePair hq u1 u2 u3 u4 F D₂ hA₁).varSet_subset t t' hu).1) v).symm)
  · exact (congrArg (t'.toTriv.chart.fiberLin t'.mem_source) h2).trans hw'
  · exact ((hX.spherePair hq u1 u2 u3 u4 F D₂ hA₁).dY_germ t t' hti hs hR hsec y v).trans ((h5 y.1 y.2).trans (hw0 y.1 y.2).symm)

/-- **General position after the replacement of the marked sphere** (Eliashberg–Givental–Hofer, 2.3 and 2.4): if `Λ₀` is in general position over `V₀` and without perturbation on the marked sphere, and if `q` is a regular value of the marked sphere on the solutions for `Λ₀` with one floor, then `Λ₀ ∘ r_q` is in general position at its solutions with one floor. -/
theorem generalPos_viaSphere (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {V₀ : Set (BldSpace δ)} {Λ₀ : FormSpace δ → ℚ≥0} {q : Q} (hV₀ : IsOpen V₀)
    (hΛ : (sphereClass R).IsOver (R.over V₀) (pullΛ R Λ₀)) (hgp : ∀ x, R.g x ∈ V₀ → 0 < pullΛ R Λ₀ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ₀) x) (hq : IsSphereRegular R V₀ Λ₀ q) :
    ∀ x, R.g x ∈ viaU q V₀ → floors δ (R.g x) = 0 → 0 < pullΛ R (viaSphere q Λ₀) (R.F x) → IsInGeneralPositionAt R.F (pullΛ R (viaSphere q Λ₀)) x := by
  intro y hy hfl hpos
  obtain ⟨hf, -⟩ := isTameFredholm_rep hn hR
  have hf2 := (isTameFredholm_rep hn hR).1.2
  have hsec : IsSection R.S.A.P R.F := hf.1.1.1
  obtain ⟨α, hα⟩ := exists_buildingClass (R.g y)
  have h : α.IsMarked := mem_markedSet.1 (hα ▸ hy.1)
  have ht : α.data.top = 0 := by rw [← hα, floors_buildingClass] at hfl; exact hfl
  have hαV : buildingClass δ (α.setSphere h q) ∈ V₀ := by rw [← setSphereClass_buildingClass h, hα]; exact hy.2
  have h1 : 0 < viaSphere q Λ₀ (formClass α α.cr) := (pullΛ_section hR hsec (viaSphere q Λ₀) hα.symm) ▸ hpos
  have hz : SphereZero α.cr := sphereZero_of_viaSphere_pos h h1
  rw [viaSphere_formClass h, if_pos hz, setSphereForm_cr] at h1
  have h3 := (isOver_viaSphere hV₀ q hΛ).2 y hy
  have hs : y ∈ R.S.A.X.PObj.smoothSet := mem_smoothSet_of_mem_scaledSol hf2 (Θ := {1}) ((sphereClass R).hasRepNear h3) ((mem_scaledSol_one hsec).2 hpos)
  obtain ⟨x, rfl⟩ : ∃ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x = y := ⟨⟨y, mem_iInter.1 hs 1⟩, rfl⟩
  obtain ⟨q₁, Φ, hΦ, hq₁, hΦq, hreg⟩ := hq
  obtain ⟨x₀, hx₀, hreg⟩ := hreg (α.setSphere h q) (h.setSphere q) ⟨hαV, h1⟩ ht (setSphere_hasMarkValue h)
  obtain ⟨_, h5⟩ := hgp (R.S.A.X.PObj.levelVal 1 x₀) (hx₀.symm ▸ hαV) (by rw [pullΛ_section hR hsec Λ₀ hx₀]; exact h1)
  refine ⟨x.2, isReducedOntoAtPt_viaSphere hn hR hV₀ hΛ hs (fun hb => Nat.lt_irrefl 0 (((mem_boundary_iff R).1 hb).trans_eq hfl)) hα.symm h ht hz hαV h3.2 hpos hx₀ (surjective_of_isReducedOntoAtPt h5) hΦ hq₁ hΦq hreg⟩

end SFT
