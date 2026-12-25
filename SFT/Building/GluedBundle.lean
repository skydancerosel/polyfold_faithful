import SFT.Building.GluedMapFamily
import SFT.Building.BuildingRetraction

/-!
# Strong bundle retractions over the glued buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 11.1 and 11.2; blueprint for the stable buildings, 14.5.

* **`exists_isStrongBundleRetraction_cxProj`**: the hat retraction followed by the projection `Pr(w_x)` onto the image of `T(ℝ × Q)` is a strong bundle retraction over every
  sc-smooth retraction of the base whose image consists of glued maps into `ℝ × Q`; every fibre element has values in the image of `T(ℝ × Q)` along `w_x`.
* **`exists_isStrongBundleRetraction_tau`**: over the coretraction `τ` of the space of all `(r, a, ũ)`, for maps with values in `ℝ × ℝᴺ`.
* `exists_bundle_ellipsoid`: an example with one interface pair and `0 < r`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))

include hβ in
/-- **The hat retraction followed by `Pr(w_x)` is a strong bundle retraction** over a base of glued maps into `ℝ × Q`. The retraction is `(x, ξ) ↦ (r(x), 𝑓̂(Pr(w_{r(x)}) · ⊕̂ξ))`. The fibre
over `x`, `r(x) = x`, consists of the `ξ` with `ρ_{a(x)} ξ = ξ` whose values at the points used for the glued surface lie in the image of `T_{w_x}(ℝ × Q)`. -/
theorem exists_isStrongBundleRetraction_cxProj {C : Set ((GSp δ hB N) 0)} (r : ScRetraction (GSp δ hB N) C) (hr : r.U ⊆ hatDom hB)
    (hA : ∀ x ∈ r.U, r x = x → ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) →
      (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2 ∈ range L.emb)
    {J' : Q → ℝ × E →L[ℝ] ℝ × E} {Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)} (hP : IsCxProj J' L.emb Pr) {ι : Type} [Fintype ι] (e : Cx (RN N) ≃L[ℝ] (ι → ℝ)) :
    ∃ R : (GSp δ hB N) 0 × (((endSystem δ hB).cxBundle (V := RN N)).sp 2 le_rfl) 0 → (GSp δ hB N) 0 × (((endSystem δ hB).cxBundle (V := RN N)).sp 2 le_rfl) 0,
      IsStrongBundleRetraction (E := GSp δ hB N) (F := ((endSystem δ hB).cxBundle (V := RN N)).sp 2 le_rfl) r.U R ∧ (∀ y, (R y).1 = r y.1) ∧
      (∀ x ∈ r.U, r x = x → ∀ ξ, ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) →
        ((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y (R (x, ξ)).2 = (Pr (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2).comp
          (((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y ((𝔅.necks hB).hatOp ((endSystem δ hB).cxBundle (V := RN N)) le_rfl e hβ (hatPar x) 0 ξ))) ∧
      ∀ x ∈ r.U, ∀ ξ, R (x, ξ) = (x, ξ) ↔ r x = x ∧ (𝔅.necks hB).hatOp ((endSystem δ hB).cxBundle (V := RN N)) le_rfl e hβ (hatPar x) 0 ξ = ξ ∧
        ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → ∀ q, L.emb q = (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2 → ∀ v, ∃ w,
          ((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y ξ v = embC L.emb J' q w := by
  obtain ⟨R, h1, h2, h3, h4⟩ := exists_isStrongBundleRetraction_glue 𝔅 L hB hβ hk r hr hA hP.smooth hP.mulI
    (by rintro _ ⟨q, rfl⟩ v; exact hP.idem q v) e
  refine ⟨R, h1, h2, h3, fun x hx ξ => (h4 x hx ξ).trans (and_congr_right fun hrx => and_congr_right fun _ => forall_congr' fun y => forall_congr' fun hy => forall_congr' fun hyk => ?_)⟩
  obtain ⟨q, hq⟩ := hA x hx hrx y hy hyk
  constructor
  · intro h q' hq' v
    have h5 := DFunLike.congr_fun h v
    rw [← hq'] at h5
    obtain ⟨w, hw⟩ := hP.into q' (((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y ξ v)
    exact ⟨w, h5.symm.trans hw⟩
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, hw⟩ := h q hq v
    change Pr _ (((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y ξ v) = _
    rw [hw, ← hq, hP.self]

lemma tauDom_subset_hatDom : tauDom hβ 𝔅 L hB ⊆ hatDom hB := fun _ hx => ⟨mem_glueDom_of_tauDom hx, hx.1.2.1⟩

/-- **The strong bundle retraction over the coretraction `τ`**, for a smooth family `c` of complex linear projections. -/
theorem exists_isStrongBundleRetraction_tau {c : RN N → Cx (RN N) →L[ℝ] Cx (RN N)} (hc : ContDiff ℝ ∞ c) (hcJ : ∀ q v, c q (mulI (RN N) v) = mulI (RN N) (c q v))
    (hcc : ∀ q v, c q (c q v) = c q v) {ι : Type} [Fintype ι] (e : Cx (RN N) ≃L[ℝ] (ι → ℝ)) :
    ∃ R : (GSp δ hB N) 0 × (((endSystem δ hB).cxBundle (V := RN N)).sp 2 le_rfl) 0 → (GSp δ hB N) 0 × (((endSystem δ hB).cxBundle (V := RN N)).sp 2 le_rfl) 0,
      IsStrongBundleRetraction (E := GSp δ hB N) (F := ((endSystem δ hB).cxBundle (V := RN N)).sp 2 le_rfl) (tauDom hβ 𝔅 L hB) R ∧ (∀ y, (R y).1 = tau hβ 𝔅 L hB y.1) ∧
      ∀ x ∈ tauDom hβ 𝔅 L hB, tau hβ 𝔅 L hB x = x → ∀ ξ, ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) →
        ((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y (R (x, ξ)).2 = (c (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2).comp
          (((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y ((𝔅.necks hB).hatOp ((endSystem δ hB).cxBundle (V := RN N)) le_rfl e hβ (hatPar x) 0 ξ)) := by
  obtain ⟨R, h1, h2, h3, -⟩ := exists_isStrongBundleRetraction_glue 𝔅 L hB hβ hk (tauRet hβ 𝔅 L hB) (A := univ) (tauDom_subset_hatDom 𝔅 L hB hβ) (fun _ _ _ _ _ _ => mem_univ _) hc hcJ
    (fun q _ v => hcc q v) e
  exact ⟨R, h1, h2, h3⟩

open Ellipsoid in
/-- **An example with one interface**: a building of height two over the ellipsoid `S³` with an interface pair, a point `x` of the image of `τ` with `0 < r`, and the strong bundle
retraction for the projection onto the subspace `ℝ ⊗ ℂ` of `(ℝ × ℝᴺ) ⊗ ℂ`: at `x` it is the projection of the hat retraction. -/
theorem exists_bundle_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (B : BuildingData (ellSH hb) (NodedSurface.sigma Y))
      (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (x : (GSp δ hB N) 0) (c : Cx (RN N) →L[ℝ] Cx (RN N))
      (e : Cx (RN N) ≃L[ℝ] (Fin (Module.finrank ℝ (Cx (RN N))) → ℝ))
      (R : (GSp δ hB N) 0 × (((endSystem δ hB).cxBundle (V := RN N)).sp 2 le_rfl) 0 → (GSp δ hB N) 0 × (((endSystem δ hB).cxBundle (V := RN N)).sp 2 le_rfl) 0),
      B.top = 1 ∧ Nonempty (IfacePair B) ∧ x ∈ tauDom Neck.isCutoff_stdCutoff 𝔅 L hB ∧ tau Neck.isCutoff_stdCutoff 𝔅 L hB x = x ∧ (∀ m, 0 < x.1 m) ∧ c ≠ 0 ∧ (∀ v, c (c v) = c v) ∧
        IsStrongBundleRetraction (E := GSp δ hB N) (F := ((endSystem δ hB).cxBundle (V := RN N)).sp 2 le_rfl) (tauDom Neck.isCutoff_stdCutoff 𝔅 L hB) R ∧
        ∀ ξ, ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → ((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y (R (x, ξ)).2 =
          c.comp (((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y
            ((𝔅.necks hB).hatOp ((endSystem δ hB).cxBundle (V := RN N)) le_rfl e Neck.isCutoff_stdCutoff (hatPar x) 0 ξ)) := by
  obtain ⟨δ, I, hI, Y, B, hB, N, 𝔅, L, x, h1, h2, h3, h4, h5⟩ := exists_tau_ellipsoid hb hirr
  let P : ℝ × RN N →L[ℝ] ℝ × RN N := (ContinuousLinearMap.inl ℝ ℝ (RN N)).comp (ContinuousLinearMap.fst ℝ ℝ (RN N))
  let c : Cx (RN N) →L[ℝ] Cx (RN N) := P.prodMap P
  have hc : ∀ v, c (c v) = c v := fun v => rfl
  have hJ : ∀ v, c (mulI (RN N) v) = mulI (RN N) (c v) := fun v => Prod.ext (map_neg P v.2) rfl
  have h0 : c ≠ 0 := fun h => one_ne_zero (congrArg (fun T : Cx (RN N) →L[ℝ] Cx (RN N) => (T ((1, 0), 0)).1.1) h)
  let e : Cx (RN N) ≃L[ℝ] (Fin (Module.finrank ℝ (Cx (RN N))) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨R, k1, -, k2⟩ := exists_isStrongBundleRetraction_tau 𝔅 L hB Neck.isCutoff_stdCutoff (fun _ => SmallDiskStructure.agreesOn_j) (c := fun _ => c) contDiff_const
    (fun _ => hJ) (fun _ => hc) e
  exact ⟨δ, I, hI, Y, B, hB, N, 𝔅, L, x, c, e, R, h1, h2, h3, h4, h5, h0, hc, k1, fun ξ y hy hyk => k2 x h3 h4 ξ y hy hyk⟩

end SFT
