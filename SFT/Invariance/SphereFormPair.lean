import SFT.Invariance.SphereFormCut

/-!
# The forms along two glued buildings which differ on one part

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 14 and 15.

Let `C` be a component of the surface before gluing without punctures and nodal points, and let `x`, `x'` be two parameters with the same gluing parameters, whose glued maps agree off `C`. Then the two glued surfaces are the same. The forms along the two buildings are compared at the points of this surface; the two bundles may be given by two projections.

* `gluedFib_congr_Pr`: the fibre does not depend on the projection.
* **`IsFreePart.fibreEquiv_cutF_pt`**: the form of `T ξ` is `0` on the image of `C`, and it is the form of `ξ` off this image. Here `T` sets the forms to `0` on `C`.
* `IsFreePart.cutF_pt`: the same for any values which satisfy the equations of the forms of `ξ` and `T ξ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile IsCutoff glLength)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle EndSystem.Necks.NeckGluing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-- The condition of the fibre does not depend on the projection. -/
theorem gluedFib_congr_Pr {hB : B.IsBuilding 3 (δ.δ 0).δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {𝔅 : BuildingDisks B} {L : BaseLoops B N}
    {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {Pr Pr' : RN N → Cx (RN N) →L[ℝ] Cx (RN N)} (a : IsCxProj J.Jtilde L.emb Pr) (b : IsCxProj J.Jtilde L.emb Pr') {x : (GSp δ hB N) 0}
    (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → wAt 𝔅 L hB hk x β y ∈ range L.emb) {ξ : (formSc N δ hB) 0} (h1 : ξ ∈ gluedFib hβ 𝔅 L hB hk Pr x) : ξ ∈ gluedFib hβ 𝔅 L hB hk Pr' x := by
  refine ⟨h1.1, fun y hy hyk v => ?_⟩
  obtain ⟨q, hq⟩ := hA y hy hyk
  obtain ⟨w, hw⟩ := a.into q (evF 0 y ξ v)
  have h2 := h1.2 y hy hyk v
  rw [← hq] at h2 ⊢
  rw [← h2, hw, b.self]

namespace IsFreePart

variable {C : Set (NodedSurface.sigma Y).S} (hC : IsFreePart B C) (hB : B.IsBuilding 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) (𝔅 : BuildingDisks B)
  (L : BaseLoops B N) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {Pr Pr' : RN N → Cx (RN N) →L[ℝ] Cx (RN N)}
  (a' : (NodedSurface.sigma Y).S → ℝ) (u' : (NodedSurface.sigma Y).S → Q) (hB' : (B.withMaps a' u').IsBuilding 3 (δ.δ 0).δ) {x : (GSp δ hB N) 0} {s' : ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)) 0}

variable (hx : x ∈ hatDom hB) (hx' : ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0) ∈ hatDom hB) (hkg : IsGoodStructure B k) (hkg' : IsGoodStructure (B.withMaps a' u') k) (h : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ)
  (h' : (glueBuilding (hB := hB') β (𝔅.withMaps a' u') (L.withMaps a' u') hk ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0)).IsBuilding 3 (δ.δ 0).δ) (hΦ : IsProperEmbedding E L.emb) (hP : IsCxProj J.Jtilde L.emb Pr) (hP' : IsCxProj J.Jtilde L.emb Pr')
  (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → wAt 𝔅 L hB hk x β y ∈ range L.emb)
  (hA' : ∀ y ∉ (endSystem δ hB').pts, y ∈ ((𝔅.withMaps a' u').necks hB').kept (hatPar (hB := hB') ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0)) → wAt (𝔅.withMaps a' u') (L.withMaps a' u') hB' (k := k) hk ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0) β y ∈ range L.emb)

include hC hx hP hP' hA' in
/-- **`T` maps the fibre over `x` to the fibre over `x'`** for the map `(a', u')`, for any two projections. -/
theorem cutF_mem_withMaps (hw : ∀ y ∉ C, wAt 𝔅 L hB hk ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0) β y = wAt 𝔅 L hB hk x β y) {ξ : (formSc N δ hB) 0} (h : ξ ∈ gluedFib hβ 𝔅 L hB hk Pr x) :
    hC.cutF N hB 0 ξ ∈ gluedFib hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' (k := k) hk Pr' ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0) := by
  have e : hatPar ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0) = hatPar x := rfl
  have h1 := hC.cutF_mem hB hβ 𝔅 L hk (x' := ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0)) hx e (fun y _ _ hy => hw y hy) h
  have h2 := (gluedFib_withMaps hB hβ 𝔅 L hk a' u' hB' (Pr := Pr) ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0)).ge h1
  exact gluedFib_congr_Pr (hB := hB') (𝔅 := 𝔅.withMaps a' u') (L := L.withMaps a' u') hβ hk hP hP' hA' h2

set_option maxHeartbeats 1000000 in
include hx hkg h hΦ hA hA' in
/-- **The operator on the forms along the glued buildings, at the points of the common surface.** Let `e` and `e'` be the values of the forms along the two buildings which belong to `ξ` and to `T ξ`. On the image of `C` the new form is `0`, and off this image it is the given form. -/
theorem cutF_pt {c : I} (hc : C = {x | x.1 = c}) (hw : ∀ y ∉ C, wAt 𝔅 L hB hk ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0) β y = wAt 𝔅 L hB hk x β y) (ξ : (formSc N δ hB) 0)
    (e e' : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S → E2 →L[ℝ] ℝ × E)
    (hv : ∀ y ∈ (𝔅.necks hB).mid (hatPar x), ∀ v, embC L.emb J.Jtilde (glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)) (e (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk y v)) = evF 0 y ξ (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j y v))
    (hv' : ∀ y ∈ (𝔅.necks hB).mid (hatPar x), ∀ v, embC L.emb J.Jtilde (glueQ (hB := hB') β (𝔅.withMaps a' u') (L.withMaps a' u') hk ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0) (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)) (e' (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk y v)) =
      evF 0 y (hC.cutF N hB 0 ξ) (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j y v))
    (ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S) :
    (ζ ∈ MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' C → e' ζ = 0) ∧ (ζ ∉ MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' C → e' ζ = e ζ) := by
  obtain ⟨y, hy, rfl⟩ := ((neckGluing_building 𝔅 L hB hk hx hkg.free h).cover_mid (hatPar_mem hx)).surj ζ
  have hD := (MultiDisks.D_bijective hk ((below_eq_dom 𝔅 hB hx).subset (Necks.NeckGluing.mid_subset (hatPar_mem hx) hy))).2
  have hmem : (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y ∈ MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' C) ↔ y ∈ C := by
    refine ⟨?_, fun h => ⟨y, h, rfl⟩⟩
    rintro ⟨z, hz, e⟩
    rw [hc] at hz ⊢
    exact (congrArg Sigma.fst e).symm.trans hz
  have h1 := fun v => hv y hy v
  have h2 := fun v => hv' y hy v
  constructor
  · intro hz
    have hyC := hmem.1 hz
    ext1 w
    obtain ⟨v, rfl⟩ := hD w
    refine embC_injective hΦ _ _ ((h2 v).trans ?_)
    exact (congrArg (fun T : E2 →L[ℝ] Cx (RN N) => T _) (hC.ev_cutF_mem hB 0 ξ hyC)).trans (map_zero _).symm
  · intro hz
    have hyC : y ∉ C := fun h => hz (hmem.2 h)
    ext1 w
    obtain ⟨v, rfl⟩ := hD w
    have h3 : evF 0 y (hC.cutF N hB 0 ξ) = evF 0 y ξ := hC.ev_cutF_notMem hB 0 ξ hyC
    have h1' := h1 v
    have h2' := (h2 v).trans (congrArg (fun T : E2 →L[ℝ] Cx (RN N) => T (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j y v)) h3)
    by_cases hyp : y ∈ (endSystem δ hB).pts
    · have h4 : evF 0 y ξ = 0 := (EndBundle.ev_mem_forms _ ξ).1.zero y hyp
      rw [h4] at h1' h2'
      exact (embC_injective hΦ _ _ (h2'.trans (map_zero _).symm)).trans (embC_injective hΦ _ _ (h1'.trans (map_zero _).symm)).symm
    · have hyk : y ∈ (𝔅.necks hB).kept (hatPar x) := mid_subset_kept 𝔅 hB hx hy
      have hA1 := hA y hyp hyk
      have hA2 := hA' y hyp hyk
      have e1 := emb_glueQ hk hA1
      have e2 := emb_glueQ (𝔅 := 𝔅.withMaps a' u') (L := L.withMaps a' u') (hB := hB') hk hA2
      have e3 : wAt (𝔅.withMaps a' u') (L.withMaps a' u') hB' (k := k) hk ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0) β y = wAt 𝔅 L hB hk ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0) β y := congrArg (fun f => (f (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2) (glueMap_withMaps a' u' hB hB' 𝔅 L hk ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0))
      have e4 : glueQ β (𝔅.withMaps a' u') (L.withMaps a' u') hk ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0) (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) = glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) :=
        hΦ.injective (e2.trans (e3.trans ((hw y hyC).trans e1.symm)))
      refine embC_injective hΦ _ _ ((congrArg (fun q' => embC L.emb J.Jtilde q' _) e4).symm.trans (h2'.trans h1'.symm))

set_option maxHeartbeats 1000000 in
/-- **The operator on the forms along the glued buildings, at the points of the common surface.** On the image of `C` the new form is `0`, and off this image it is the given form. -/
theorem fibreEquiv_cutF_pt {c : I} (hc : C = {x | x.1 = c}) (hw : ∀ y ∉ C, wAt 𝔅 L hB hk ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0) β y = wAt 𝔅 L hB hk x β y)
    (hl : (gluedB 𝔅 L hB hk h).IsLevel δ 0) (hl' : (gluedB (𝔅.withMaps a' u') (L.withMaps a' u') hB' hk h').IsLevel δ 0)
    (ξ : (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk Pr x) 0) (ξ' : (formSc N δ hB').levelSub (gluedFib hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' (k := k) hk Pr' ((x.1, x.2.1, x.2.2.1, s') : (GSp δ hB N) 0)) 0) (hξ : ξ'.1 = hC.cutF N hB 0 ξ.1)
    (ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S) :
    (ζ ∈ MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' C → (fibreEquiv hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' hk hx' hkg' h' hΦ hP' hA' hl' (Nat.zero_le 1) ξ').1 ζ = 0) ∧
    (ζ ∉ MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' C → (fibreEquiv hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' hk hx' hkg' h' hΦ hP' hA' hl' (Nat.zero_le 1) ξ').1 ζ = (fibreEquiv hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl (Nat.zero_le 1) ξ).1 ζ) := by
  refine hC.cutF_pt hB 𝔅 L hk a' u' hB' hx hkg h hΦ hA hA' hc hw ξ.1 _ _ (fun y hy v => fibreEquiv_apply hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl (Nat.zero_le 1) ξ hy v) (fun y hy v => ?_) ζ
  rw [← hξ]
  exact fibreEquiv_apply hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' hk hx' hkg' h' hΦ hP' hA' hl' (Nat.zero_le 1) ξ' (y := y) hy v

end IsFreePart

end SFT
