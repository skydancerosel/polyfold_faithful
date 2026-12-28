import SFT.Invariance.UnionValue
import SFT.Perturbation.ProductPositionTrivAt
import SFT.Perturbation.CollarExistsPieces

/-!
# Trivializations at a building with a marked sphere and at the parts `b_c ⊔ c₀`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 13 and 14, §18.3.

* `ChartTriv.exists_blindSections`: the local section structure of an end-blind multisection near the centre of a chart, in terms of the forms on the members of the chart.
* `PreChart.Part.preimage_discPart`: the discs of a part are those of the building.
* `BlockCharts R x`: compatible charts at the building with one floor over `x`, which has a marked sphere, and at all unions of its connected parts, with trivializations; **`exists_blockCharts`**: they exist.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. End-blind sections on the members of a chart -/

/-- **The local section structure of an end-blind multisection near the centre of a chart**: the forms on the members `r` vanish near the nodes and at depth `> ℓ` at the free punctures, and they agree for two members which agree to depth `ℓ`. -/
theorem ChartTriv.exists_blindSections {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (hT : T.ψ x = T.i.X.centerPt) {Λ : FormSpace δ → ℚ≥0} (h : (ebClass R).mem (pullΛ R Λ) x) :
    ∃ (O : Set R.S.A.Obj) (k : ℕ) (s : Fin k → R.S.A.Obj → R.S.A.W) (σ : Fin k → ℚ≥0) (W : Set T.i.X.Srf.S) (ℓ : ℝ), IsOpen O ∧ x ∈ O ∧ O ⊆ T.V ∧ IsLocalRepOn R.S.A (pullΛ R Λ) O s σ ∧ IsOpen W ∧ T.i.X.Srf.nodalPts ⊆ W ∧ 0 ≤ ℓ ∧
      (∀ i, ∀ (r : T.i.X.Sp 0) (hr : r ∈ T.i.X.O), (ULift.up ⟨r, hr⟩ : T.i.X.Space) ∈ T.V' → T.objAt r ∈ O → ∀ ζ v, (T.secForm (s i) r hr).eval ζ v ≠ 0 →
        ∃ y ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar r.1), T.i.X.pr r y = ζ ∧ y ∈ (W ∪ discPart (X := T.i.X.Srf) T.i.X.𝓕.𝔅.chart T.i.X.freePts ℓ)ᶜ) ∧
      ∀ i, ∀ (r r' : T.i.X.Sp 0) (hr : r ∈ T.i.X.O) (hr' : r' ∈ T.i.X.O), (ULift.up ⟨r, hr⟩ : T.i.X.Space) ∈ T.V' → T.objAt r ∈ O → (ULift.up ⟨r', hr'⟩ : T.i.X.Space) ∈ T.V' → T.objAt r' ∈ O →
        AgreesToDepth T.i.X.𝓕.𝔅.chart ℓ ⟨r, hr⟩ ⟨r', hr'⟩ → SameForm (p := ⟨r, hr⟩) (p' := ⟨r', hr'⟩) (T.secForm (s i) r hr).down (T.secForm (s i) r' hr').down := by
  obtain ⟨L, O, k, s, σ, h1, h2, h3, h4, h5⟩ := (ebClass_mem_iff T T.i.X.isDiscs_chart).1 h
  choose W w1 w2 w3 using fun j => (h5 j).nodes
  have hc : (T.pt x).1 = T.i.X.center := by rw [ChartTriv.pt, hT]; rfl
  refine ⟨O, k, s, σ, ⋂ j, W j, max L 0, h1, h2, h3, h4, isOpen_iInter_of_finite w1, subset_iInter fun j => ?_, le_max_right _ _, fun i r hr hV hO => ?_, fun i r r' hr hr' hV hO => ?_⟩
  · refine fun z hz => w2 j ⟨hz, ?_⟩
    rw [hc]; exact CenterFam.mem_dom_center (A := T.i.X.toFam) z
  · refine T.of_objAt (P := fun r hr => ∀ ζ v, (T.secForm (s i) r hr).eval ζ v ≠ 0 →
        ∃ y ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar r.1), T.i.X.pr r y = ζ ∧ y ∈ ((⋂ j, W j) ∪ discPart (X := T.i.X.Srf) T.i.X.𝓕.𝔅.chart T.i.X.freePts (max L 0))ᶜ) hr hV fun ζ v hne => ?_
    have hP : R.S.A.P (s i (T.objAt r)) = T.objAt r := (h4.2.1 i).1 _ hO
    rw [T.secForm_pt (h3 hO) ⟨_, hP⟩ rfl] at hne
    refine exists_rep_of_ne_zero (le_max_right _ _) (((h5 i).vanish _ hO ⟨_, hP⟩ rfl).mono (discPart_anti _ _ ((sub_le_self L zero_le_one).trans (le_max_left _ _)))) ((w3 i _ hO ⟨_, hP⟩ rfl).mono (iInter_subset W i)) fun h0 => hne ?_
    exact congrArg (fun A : E2 →L[ℝ] ℝ × E => A v) h0
  · refine T.of_objAt (P := fun r hr => (ULift.up ⟨r', hr'⟩ : T.i.X.Space) ∈ T.V' → T.objAt r' ∈ O → AgreesToDepth T.i.X.𝓕.𝔅.chart (max L 0) ⟨r, hr⟩ ⟨r', hr'⟩ → SameForm (p := ⟨r, hr⟩) (p' := ⟨r', hr'⟩) (T.secForm (s i) r hr).down (T.secForm (s i) r' hr').down) hr hV fun hV' hO' => ?_
    refine T.of_objAt (P := fun r' hr' => AgreesToDepth T.i.X.𝓕.𝔅.chart (max L 0) (T.pt (T.objAt r)) ⟨r', hr'⟩ → SameForm (p := T.pt (T.objAt r)) (p' := ⟨r', hr'⟩) (T.secForm (s i) (T.pt (T.objAt r)).1 (T.pt (T.objAt r)).2).down (T.secForm (s i) r' hr').down) hr' hV' fun ha => ?_
    have hP : R.S.A.P (s i (T.objAt r)) = T.objAt r := (h4.2.1 i).1 _ hO
    have hP' : R.S.A.P (s i (T.objAt r')) = T.objAt r' := (h4.2.1 i).1 _ hO'
    rw [T.secForm_pt (h3 hO) ⟨_, hP⟩ rfl, T.secForm_pt (h3 hO') ⟨_, hP'⟩ rfl]
    exact (h5 i).same _ hO _ hO' (ha.anti (le_max_left _ _)) _ _ rfl rfl

/-! ## 2. The discs of a part -/

/-- **A point of a part which lies in a disc of the building at a free end lies in the disc of the part.** -/
theorem PreChart.Part.preimage_discPart {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
    {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
    {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e) (h0 : B.top = 0) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    e ⁻¹' discPart (X := NodedSurface.sigma Y) D.𝓕.𝔅.chart (B.neg ∪ B.pos) ℓ ⊆ discPart (X := NodedSurface.sigma Y') 𝔮.D'.𝓕.𝔅.chart (C.neg ∪ C.pos) ℓ := by
  rintro y ⟨z, hz, h1, h2⟩
  have hBf := hB.isFlat h0
  have hCf := hC.isFlat 𝔮.top
  have hzp : z ∈ B.punct := hz.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
  have hw : ‖D.𝓕.𝔅.chart z (e y)‖ ≤ 1 := h2.le.trans (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))
  obtain ⟨y₀, hy₀, rfl, w, hw', rfl⟩ := 𝔮.hR.exists_disc (𝔅' := 𝔮.D'.𝓕.𝔅) (𝔅 := D.𝓕.𝔅) 𝔮.restr.disc hzp ⟨_, mem_closedBall_zero_iff.2 hw, (D.𝓕.𝔅.chart z).left_inv h1⟩
  have ht := (𝔮.D'.𝓕.𝔅.isHolChart (Or.inl hy₀)).2 hw'
  have ht' := (D.𝓕.𝔅.isHolChart (Or.inl hzp)).2 hw'
  refine ⟨y₀, ?_, (𝔮.D'.𝓕.𝔅.chart y₀).map_target ht, ?_⟩
  · rw [← hBf.negAll, ← hBf.posAll] at hz
    rw [← hCf.negAll, ← hCf.posAll]
    exact hz.imp (𝔮.hR.negAll y₀).1 (𝔮.hR.posAll y₀).1
  · rw [(𝔮.D'.𝓕.𝔅.chart y₀).right_inv ht]
    rwa [𝔮.restr.disc y₀ (Or.inl hy₀) w hw', (D.𝓕.𝔅.chart (e y₀)).right_inv ht'] at h2

/-! ## 3. Compatible charts with trivializations -/

/-- **Compatible charts at the building over `x` and at all unions of its connected parts**, with trivializations; the building has one floor and a marked sphere `Y_{c₀}`. -/
structure BlockCharts (R : CRRep δ) (x : R.S.A.Obj) where
  I : Type
  finI : Fintype I
  Y : I → NodalSurface 0
  B : BuildingData H (NodedSurface.sigma Y)
  hB : B.IsBuilding 3 (δ.δ 0).δ
  top : B.top = 0
  c₀ : I
  N : ℕ
  L : BaseLoops B N
  P : TargetProj L
  D : PreChart δ B hB L P
  β : ℝ → ℝ
  hβ : IsCutoff β
  F : D.UnionFam β hβ
  S : D.Dom hβ
  marks : ∀ᶠ p in 𝓝 (D.chart S).center, ∀ hp : p ∈ (D.chart S).O, ∀ z ∈ (ChartData.glued p hp).data.sphereMark, z.1 = c₀
  full : (D.chart S).IsFull
  K : (D.chart S).CRData
  full' : ∀ T hT, (F.X T hT).IsFull
  K' : ∀ T hT, (F.X T hT).CRData
  t : TrivAt R ⟨D.chart S, full, trivial, K⟩ x
  x' : ∀ T : Set I, T.Nonempty → R.S.A.Obj
  t' : ∀ T hT, TrivAt R ⟨F.X T hT, full' T hT, trivial, K' T hT⟩ (x' T hT)

attribute [instance] BlockCharts.finI

/-- **Compatible charts with trivializations exist** at every object over a building with one floor and a marked sphere. -/
theorem exists_blockCharts {R : CRRep δ} {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hx : buildingClass δ α = R.g x) (h : α.IsMarked) (ht : α.data.top = 0) : Nonempty (BlockCharts R x) := by
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  obtain ⟨g⟩ := buildingClass_eq.1 (hx.trans (buildingClass_bld T T.mem).symm)
  obtain ⟨I, hI, Y, e, hB, -⟩ := Building.exists_goodData δ (T.bld x)
  let f : Building.Iso (bld hB) (T.bld x) := (T.bld x).transportIso le_rfl (δ.δ 0).pos _ e
  have hm : (bld hB).IsMarked := h.iso (g.trans f.symm) le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have h0 : (bld hB).data.top = 0 := (g.trans f.symm).top.trans ht
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, IsCutoff β := ⟨_, GWMemoir.Neck.isCutoff_stdCutoff⟩
  obtain ⟨N, L, P, D, ⟨S₀⟩, hA, F, hF⟩ := exists_unionFam hB h0 (fun z => hm.not_isTrivialCyl le_rfl (δ.δ 0).pos h0 z) hβ
  obtain ⟨S, h1, -, ⟨K⟩⟩ := S₀.exists_good (holdsForSmall_true (δ := δ))
  choose S' h1' _ h3' using fun T hT => (hF T hT).some.exists_good (holdsForSmall_true (δ := δ))
  obtain ⟨t⟩ := exists_trivAt (a := R) (i := ⟨D.chart S, h1, trivial, K⟩) (T.rep T.mem) f.symm
  choose y hy using fun (T : Set I) (hT : T.Nonempty) => exists_obj R (bld (F T hT).hC)
  have h4 : ∀ T hT, Nonempty (TrivAt R ⟨(F T hT).𝔮.D'.chart (S' T hT), h1' T hT, trivial, (h3' T hT).some⟩ (y T hT)) := fun T hT => exists_trivAt (a := R) (i := ⟨(F T hT).𝔮.D'.chart (S' T hT), h1' T hT, trivial, (h3' T hT).some⟩) (hy T hT) (Building.Iso.refl _)
  obtain ⟨z₀, hz₀, -⟩ := hm.exists_sphere le_rfl (δ.δ 0).pos
  have hz : ∀ z ∈ (bld hB).data.sphereMark, z.1 = z₀.1 := fun z hz => (NodedSurface.pieceOf_sigma z z₀).1 ((pieceOf_eq_sphereIdx hm hz).trans (pieceOf_eq_sphereIdx hm hz₀).symm)
  exact ⟨{
    I := I
    finI := hI
    Y := Y
    B := _
    hB := hB
    top := h0
    c₀ := z₀.1
    N := N
    L := L
    P := P
    D := D
    β := β
    hβ := hβ
    F := ⟨F, S'⟩
    S := S
    marks := by
      filter_upwards [hA S] with p ha hp z hz'
      rw [ChartData.sphereMark_glued hp (ha hp)] at hz'
      obtain ⟨y, hy, rfl⟩ := hz'
      exact hz y hy
    full := h1
    K := K
    full' := h1'
    K' := fun T hT => (h3' T hT).some
    t := t
    x' := y
    t' := fun T hT => (h4 T hT).some }⟩

end SFT
