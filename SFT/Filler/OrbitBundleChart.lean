import SFT.Filler.OrbitBundle

/-!
# The filled version of the Cauchy–Riemann section in a strong bundle chart of `𝓔`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), 3.7.1 and Section 3.8; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 2.6.4,
3.1.4, 3.1.6.

* **`exists_dbarChart`**: at every smooth broken curve `(0, u₀)` there is a strong bundle chart of `𝓔 = ā^* X₀^{2,δ}`, compatible with its strong bundle
  structure, over the chart of `Y` of `exists_orbitFilledChart`, with the strong bundle retraction `((v, k), ξ) ↦ ((v, π_v(h₀ + k) - h₀), π̂_{a(v)} ξ)`.  The
  principal part of the section `∂̄` in this chart is `crSec`, and `SpliceFiller.fill` is a filled version of it.
* **`exists_filledVersion_dbarY`**: the same without the coordinates.

The hypotheses are those of `exists_orbitFilledChart`; they hold at the orbits `z₂ = 0` of an irrational ellipsoid (the example in `OrbitFilledChart`).
The decorations are fixed here; for other decorations see `OrbitDecorations`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Fredholm

noncomputable section

namespace SFT.Filler

open PointedDisk DiskPair

section Filled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n n' : ℕ}
  {H : StableHamiltonian E Q n'} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

instance {D : DiskPair} {o : WOrbitRN n} {β : ℝ → ℝ} (hβ : IsCutoff β) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (G : ScBanach) :
    ParacompactSpace (TrivOver G (aD (o := o) hβ x₀ y₀)) := paracompactSpace_of_metrizableSpace _

/-- The gluing parameter of `glueO x` is `a(v)`, `x = (v, k)`. -/
lemma aD_glueO {γ : EmbeddedLoop E Q} (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (hi : Injective (c.Φ ∘ γ.1)) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ)
    {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A) {D : DiskPair} {β : ℝ → ℝ} (hβ : IsCutoff β) (p₀ : Par4)
    (h₀ : (pairSc 3 δ h0.le hmono (Option (Fin n))) 0) (x : ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0)
    (hr : x.1.1 ∈ Ico (0 : ℝ) 1) (hv : x.1 ∈ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).D) :
    (aD hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (glueO P c hi h0 hmono D hβ p₀ h₀ x) : ℂ) =
      (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a x.1 := by
  have e : glueO P c hi h0 hmono D hβ p₀ h₀ x = orbPt P c hi h0 hmono p₀ hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)
      ⟨x.1.1, hr⟩ x.1.2 (swapSc n δ h0.le hmono 0 (h₀ + x.2)) := congrArg (glueBar hβ) (Prod.ext (Subtype.ext (toIco_coe hr)) rfl)
  have hV := (mem_vSet_zdLift_iff (hatLoop_mem (P := P) c hi h0 hmono) (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) ⟨x.1.1, hr⟩ (p₀ + x.1.2)
    (swapSc n δ h0.le hmono 0 (h₀ + x.2))).2 hv
  rw [coe_aD, e]
  exact (congrArg _ (aBarY_glueBar hβ hV)).trans (coord_aBar_zdLift (hatLoop_mem (P := P) c hi h0 hmono) _ _ hV)

section Core

variable {γ : EmbeddedLoop E Q} (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (hi : Injective (c.Φ ∘ γ.1)) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A) {D : DiskPair} {β : ℝ → ℝ} (hβ : IsCutoff β) (p₀ : Par4)
  (hF : ∀ v ∈ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).D ∩ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).C, (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a v ≠ 0 →
    (c.neck γ.2 hA (k_ne_zero P) P.T p₀).IsoAt (ℓ := 2) le_rfl δ h0.le hmono hβ v)
  {h₀ : (pairSc 3 δ h0.le hmono (Option (Fin n))) 0} (hh : ∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m))
  {Ω : Set (((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0)}
  {R : ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0 →
    ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0}
  {W : Set (YD D (orbitRN P c hi h0 hmono) hβ)}
  {F : YD D (orbitRN P c hi h0 hmono) hβ → ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0}
  (h : RetractData (yPolyfold D (orbitRN P c hi h0 hmono) hβ)
    (((c.neck γ.2 hA (k_ne_zero P) P.T p₀).spliceFiller le_rfl δ h0 hmono hβ hF).C ×ˢ univ) Ω R (glueO P c hi h0 hmono D hβ p₀ h₀) W F)
  {V : Set ((ℝ × Par4) × (pairSc 3 δ h0.le hmono (Option (Fin n))) 0)}

include hh in
/-- **The splitting** which gives the strong bundle chart over a chart of `Y`. -/
theorem spliceSplit_orbit (hV : IsOpen V) (hV1 : ∀ x ∈ V, x.1.1 < 1)
    (hO : ∀ x, x ∈ h.chart.model.O ↔ x ∈ ((c.neck γ.2 hA (k_ne_zero P) P.T p₀).spliceFiller le_rfl δ h0 hmono hβ hF).cdom V h₀ ∧
      StrongRetr.r (((c.neck γ.2 hA (k_ne_zero P) P.T p₀).spliceFiller le_rfl δ h0 hmono hβ hF).retr h₀) x = x) :
    SpliceSplit Metric.isOpen_ball zeroD (isScSmoothMap_aD hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec))
      (EBun hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (orbitRN P c hi h0 hmono))
      ((c.neck γ.2 hA (k_ne_zero P) P.T p₀).spliceFiller le_rfl δ h0 hmono hβ hF) h V h₀ repE ptE where
  quadrant := isPartialQuadrant_nonneg
  isOpen := hV
  smooth_h₀ := hh
  mem_O := hO
  smooth_k := (isStrongBundleMapOn_repE (o := orbitRN P c hi h0 hmono) (hβ := hβ) (x₀ := Classical.arbitrary D.X.Dec) (y₀ := Classical.arbitrary D.Y.Dec)).mono h.smooth_F.isOpen (subset_univ _)
  smooth_l := (isStrongBundleMapOn_ptE (o := orbitRN P c hi h0 hmono) (hβ := hβ) (x₀ := Classical.arbitrary D.X.Dec) (y₀ := Classical.arbitrary D.Y.Dec)).mono h.smooth_F.isOpen (subset_univ _)
  l_k := fun e _ => ptE_repE (o := orbitRN P c hi h0 hmono) (hβ := hβ) (x₀ := Classical.arbitrary D.X.Dec) (y₀ := Classical.arbitrary D.Y.Dec) e
  k_l := fun y hy ξ => by
    have h1 := (hO (F y)).1 (h.chart.mapsTo_model y hy)
    have h2 := h.F_mem y hy
    have h3 := aD_glueO (P := P) c hi h0 hmono hA hβ (D := D) p₀ h₀ (F y) ⟨h1.1.1, hV1 (SpliceFiller.tr h₀ (F y)) h1.1.2.2.1⟩ h1.1.2.1
    rw [h2.2.2] at h3
    exact (repE_ptE (o := orbitRN P c hi h0 hmono) y ξ).trans (congrArg (fun a : ℂ => rhoOp 2 δ h0.le hmono hβ a 0 ξ) h3)

/-- The representative of `∂̄(glueO x)` is `crSec(x)`. -/
lemma repE_dbarY {x : ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0} {x₀ : D.X.Dec} {y₀ : D.Y.Dec}
    (h1 : IsCR hβ x₀ y₀ A (glueO P c hi h0 hmono D hβ p₀ h₀ x) (orbCR P c h0 hmono hA p₀ hβ (SpliceFiller.tr h₀ x))) :
    repE (dbarY hβ x₀ y₀ A (glueO P c hi h0 hmono D hβ p₀ h₀ x)) = orbCR P c h0 hmono hA p₀ hβ (SpliceFiller.tr h₀ x) := by
  refine (repE_ptE (o := orbitRN P c hi h0 hmono) _ _).trans ?_
  exact (congrArg (rhoOp 2 δ h0.le hmono hβ _ 0) h1.crY_eq).trans h1.rho

end Core

/-- **The strong bundle chart at a broken curve.**  The hypotheses and the data `Ω, R, W, F, h, V` are those of `exists_orbitFilledChart`; `x₀, y₀` are the
decorations used there.  `H : SpliceSplit …` gives the strong bundle chart `H.chart : (y, ζ) ↦ (F(y), π̂_a 𝑓̂(ζ))` of `𝓔`, with `H.chart.R = S.retr h₀`. -/
theorem exists_dbarChart (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S1 → Q) (Fin n))
    (hi : Injective (c.Φ ∘ γ.1)) (hn : n = finrank ℝ E) {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A)
    (hE : c.Extends J A) (w : WeightSequence J) (D : DiskPair) {β : ℝ → ℝ} (hβ : IsCutoff β) (p₀ : Par4) :
    let δ : ℕ → ℝ := fun m => (w.δ m).δ (some ⟨P, hP⟩)
    let h0 : 0 < δ 0 := (w.δ 0).pos _
    let hmono : StrictMono δ := w.strictMono _
    let N := c.neck γ.2 hA (k_ne_zero P) P.T p₀
    let x₀ : D.X.Dec := Classical.arbitrary _
    let y₀ : D.Y.Dec := Classical.arbitrary _
    ∃ hF : ∀ v ∈ N.D ∩ N.C, N.a v ≠ 0 → N.IsoAt le_rfl δ h0.le hmono hβ v,
      let S := N.spliceFiller le_rfl δ h0 hmono hβ hF
      ∀ {h₀ : (pairSc 3 δ h0.le hmono (Option (Fin n))) 0} (_ : ∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m)),
        ∃ (Ω : Set (((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0))
          (R : ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0 →
            ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0)
          (W : Set (YD D (orbitRN P c hi h0 hmono) hβ))
          (F : YD D (orbitRN P c hi h0 hmono) hβ → ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0)
          (h : RetractData (yPolyfold D (orbitRN P c hi h0 hmono) hβ) (S.C ×ˢ univ) Ω R (glueO P c hi h0 hmono D hβ p₀ h₀) W F)
          (V : Set ((ℝ × Par4) × (pairSc 3 δ h0.le hmono (Option (Fin n))) 0))
          (H : SpliceSplit Metric.isOpen_ball zeroD (isScSmoothMap_aD hβ x₀ y₀) (EBun hβ x₀ y₀ (orbitRN P c hi h0 hmono)) S h V h₀ repE ptE)
          (h0U : (0 : H.chart.φ.model.E 0) ∈ H.chart.U),
          (EBun hβ x₀ y₀ (orbitRN P c hi h0 hmono)).IsChart H.chart ∧
          YD.node hβ (cenZD P c hi h0 hmono D p₀ h₀) ∈ H.chart.φ.source ∧ H.chart.φ (YD.node hβ (cenZD P c hi h0 hmono D p₀ h₀)) = 0 ∧
          (∀ x ∈ H.chart.φ.model.O, H.chart.principal (dbarY hβ x₀ y₀ A) x = orbCR P c h0 hmono hA p₀ hβ (SpliceFiller.tr h₀ x)) ∧
          IsFilledVersion H.chart.relOpen H.chart.isRetraction h0U (H.chart.principal (dbarY hβ x₀ y₀ A)) (S.fill (orbCR P c h0 hmono hA p₀ hβ) h₀) ∧
          ∀ x ∈ H.chart.U, S.fill (orbCR P c h0 hmono hA p₀ hβ) h₀ x = 0 ↔
            x ∈ H.chart.φ.model.O ∧ dbarY hβ x₀ y₀ A (H.chart.φ.symm x) = ptE (H.chart.φ.symm x) 0 := by
  intro δ h0 hmono N x₀ y₀
  obtain ⟨hF, hall⟩ := exists_orbitFilledChart hP hγ c hi hn hA hE w D hβ p₀
  refine ⟨hF, ?_⟩
  intro S h₀ hh
  obtain ⟨Ω, R, W, F, h, V, hV, hm, -, hV1, -, hnode, hF0, hO, hCR, hfill, hzero⟩ := hall hh isOpen_univ (mem_univ _)
  have H := spliceSplit_orbit c hi h0 hmono hA hβ p₀ hF hh h hV hV1 hO
  have hprin : ∀ x ∈ h.chart.model.O, repE (dbarY hβ x₀ y₀ A (glueO P c hi h0 hmono D hβ p₀ h₀ x)) = orbCR P c h0 hmono hA p₀ hβ (SpliceFiller.tr h₀ x) :=
    fun x hx => repE_dbarY c hi h0 hmono hA hβ p₀ (hCR x ((hO x).1 hx).1)
  exact ⟨Ω, R, W, F, h, V, H, _, H.isChart, hnode, hF0, hprin, H.isFilledVersion hfill hprin, fun x hx => (hzero x hx).trans
    (and_congr_right fun _ => (hCR x hx).dbarY_eq_zero_iff.symm)⟩

/-- **`∂̄` has a filled version at every smooth broken curve**, in a strong bundle chart of `𝓔`; the zeros of the filled section are the zeros of `∂̄`. -/
theorem exists_filledVersion_dbarY (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S1 → Q) (Fin n))
    (hi : Injective (c.Φ ∘ γ.1)) (hn : n = finrank ℝ E) {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A)
    (hE : c.Extends J A) (w : WeightSequence J) (D : DiskPair) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    let δ : ℕ → ℝ := fun m => (w.δ m).δ (some ⟨P, hP⟩)
    let h0 : 0 < δ 0 := (w.δ 0).pos _
    let hmono : StrictMono δ := w.strictMono _
    let x₀ : D.X.Dec := Classical.arbitrary _
    let y₀ : D.Y.Dec := Classical.arbitrary _
    ∀ u₀ ∈ (zdPolyfold D (orbitRN P c hi h0 hmono)).smoothSet,
      ∃ (C : StrongBundleChart (yPolyfold D (orbitRN P c hi h0 hmono) hβ) (Eproj hβ x₀ y₀ (orbitRN P c hi h0 hmono))) (h0U : (0 : C.φ.model.E 0) ∈ C.U)
        (g : C.φ.model.E 0 → C.F 0), (EBun hβ x₀ y₀ (orbitRN P c hi h0 hmono)).IsChart C ∧ YD.node hβ u₀ ∈ C.φ.source ∧ C.φ (YD.node hβ u₀) = 0 ∧
        IsFilledVersion C.relOpen C.isRetraction h0U (C.principal (dbarY hβ x₀ y₀ A)) g ∧
        ∀ x ∈ C.U, g x = 0 ↔ x ∈ C.φ.model.O ∧ dbarY hβ x₀ y₀ A (C.φ.symm x) = ptE (C.φ.symm x) 0 := by
  intro δ h0 hmono x₀ y₀ u₀ hu
  obtain ⟨p₀, h₀, hh, rfl⟩ := exists_cenZD_eq c hi h0 hmono D hu
  obtain ⟨hF, hall⟩ := exists_dbarChart hP hγ c hi hn hA hE w D hβ p₀
  obtain ⟨Ω, R, W, F, h, V, G, h0U, h1, h2, h3, -, h4, h5⟩ := hall hh
  exact ⟨G.chart, h0U, _, h1, h2, h3, h4, h5⟩

end Filled

end SFT.Filler
