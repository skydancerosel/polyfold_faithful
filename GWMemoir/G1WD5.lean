import GWMemoir.G1WD4
import Polyfold.Chapter6.OrientationMainClean

/-!
# `P(4,6)` with a parameter: the complex orientation of `f(i, z, w, m) = (0, w)`

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 6.6.12,
6.6.16 and pp. 701–702.

The objects `(i, z, w, m)` have the complex coordinates `(z, w)`, the fibres `ℂ²` the complex
coordinates `(v₁, v₂)`.  The section `f = (0, w)` is complex linear in them.  Its linearization at
a point is `(z, w, v) ↦ (0, w)` plus any linear map, since all operators are sc⁺; consider those of
the form `C ⊕ 0`, with `C : ℂ² → ℂ²` a complex linear isomorphism and `0` on `T_m M`.  The kernel is
`T_m M`, the cokernel is `0`.

The parameter space `M` is oriented by an atlas `𝒪` (`G1wOrAtlas`).

## What is formalized (namespace `GWMemoir`)

* `g1wCx C`: a complex linear map of `ℂ²` as a real linear map of `ℝ⁴`; `det_g1wCx_pos`: its real
  determinant is positive if `C` is an isomorphism; `g1wPhi_eq_g1wCx`: `f` is complex linear.
* **`IsG1wComplex 𝒪 o`**: the family `o` of orientations induces the orientation of `M` on
  `ker (C ⊕ 0) = T_m M` for all complex linear isomorphisms `C`, at all points.
* **`existsUnique_isG1wComplex`**: there is one and only one such family; it is an orientation of
  `f` (Definition 6.6.16).
* `IsG1wComplexAt.orKer_eq`, `IsG1wComplexAt.orKer_neg`: its value at real isomorphisms `Γ ⊕ 0`: the
  orientation of `M` if `det Γ > 0`, the opposite one if `det Γ < 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module Polyfold Polyfold.MPolyfold

open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.StrongRetr AffOrient

/-! ### Complex linear maps of `ℂ²` in the coordinates `ℝ⁴` -/

section Complex

/-- **A complex linear map `C` of `ℂ² = ℂ × ℂ`** as a real linear map of `ℝ⁴`. -/
def g1wCx (C : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  (g1wCE.symm.toLinearEquiv : ℂ × ℂ →ₗ[ℝ] (Fin 4 → ℝ)) ∘ₗ C.restrictScalars ℝ ∘ₗ
    (g1wCE.toLinearEquiv : (Fin 4 → ℝ) →ₗ[ℝ] ℂ × ℂ)

theorem g1wCE_g1wCx (C : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (x : Fin 4 → ℝ) :
    g1wCE (g1wCx C x) = C (g1wCE x) := g1wCE.apply_symm_apply _

theorem g1wCx_id : g1wCx LinearMap.id = LinearMap.id :=
  LinearMap.ext fun x => g1wCE.symm_apply_apply x

theorem det_g1wCx (C : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) :
    LinearMap.det (g1wCx C) = LinearMap.det (C.restrictScalars ℝ) :=
  LinearMap.det_conj (C.restrictScalars ℝ) g1wCE.symm.toLinearEquiv

/-- **A complex linear isomorphism has positive real determinant.** -/
theorem det_g1wCx_pos {C : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ} (hC : Bijective C) :
    0 < LinearMap.det (g1wCx C) := by
  rw [det_g1wCx]; exact g1w_det_pos_of_complex C hC

/-- **The section `f = (0, w)` is complex linear** in `(z, w)` and `(v₁, v₂)`. -/
theorem g1wPhi_eq_g1wCx :
    (g1wPhi : (Fin 4 → ℝ) → (Fin 4 → ℝ)) =
      g1wCx ((LinearMap.inr ℂ ℂ ℂ) ∘ₗ (LinearMap.snd ℂ ℂ ℂ)) := by
  funext x
  rw [g1wPhi_apply]
  refine g1wCE.injective ?_
  rw [g1wCE_g1wCx]
  exact g1wCE.apply_symm_apply (((0 : ℂ), g1wSnd x))

end Complex

/-! ### An orientation of `f + s` -/

section Add

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]

/-- An orientation of `g` gives one of `f' = g + s` with the same values
(`isSectionOrientation_sectionAdd`). -/
theorem g1wd_exists_or_sectionAdd {g s f' : X → Y} (hg : B.IsScFredholmSection g)
    (hs : B.IsScPlusSection s) (h : f' = sectionAdd P g s) (hf' : B.IsScFredholmSection f')
    {og : ∀ y (hy : y ∈ PX.smoothSet), Orx g hg y hy} (ho : IsSectionOrientation g hg og) :
    ∃ o : ∀ y (hy : y ∈ PX.smoothSet), Orx f' hf' y hy, IsSectionOrientation f' hf' o ∧
      ∀ y hy (c : StrongBundleChart PX P) (hc : B.IsChart c) (hyc : y ∈ c.φ.source)
        (L : ↥(chartPtOf c hc hyc hy).T →L[ℝ] ↥(chartPtOf c hc hyc hy).K)
        (hL : L ∈ (chartPtOf c hc hyc hy).linSet f') (hL' : L ∈ (chartPtOf c hc hyc hy).linSet g),
        toChartOr hf' hy c hc hyc (o y hy) ⟨L, hL⟩ =
          toChartOr hg hy c hc hyc (og y hy) ⟨L, hL'⟩ := by
  subst h
  refine ⟨_, isSectionOrientation_sectionAdd hg hs ho, fun y hy c hc hyc L hL hL' => ?_⟩
  exact (congrArg (fun o : (chartPtOf c hc hyc hy).Or _ _ => o ⟨L, hL⟩)
    (toChartOr_orSectionAdd hg hs hy (og y hy) c hc hyc)).trans
    ((chartPtOf c hc hyc hy).orSectionAdd_apply hg hs _ hL)

/-- An orientation is determined by the orientation of the kernel of one onto linearization. -/
theorem g1wd_or_ext {f : X → Y} (hf : B.IsScFredholmSection f) {y : X} (hs : y ∈ PX.smoothSet)
    (c : StrongBundleChart PX P) (hc : B.IsChart c) (hyc : y ∈ c.φ.source) {o o' : Orx f hf y hs}
    {L : ↥(chartPtOf c hc hyc hs).T →L[ℝ] ↥(chartPtOf c hc hyc hs).K}
    (hL : L ∈ (chartPtOf c hc hyc hs).linSet f) (hLs : Surjective L)
    {N : Submodule ℝ ((chartPtOf c hc hyc hs).c.φ.model.E 0)}
    (hN : (LinearMap.ker (L : ↥(chartPtOf c hc hyc hs).T →ₗ[ℝ] ↥(chartPtOf c hc hyc hs).K)).map
      ((chartPtOf c hc hyc hs).T.subtypeL : ↥(chartPtOf c hc hyc hs).T →ₗ[ℝ]
        (chartPtOf c hc hyc hs).c.φ.model.E 0) = N)
    (h : (chartPtOf c hc hyc hs).orKer (toChartOr hf hs c hc hyc o') hL hLs hN =
      (chartPtOf c hc hyc hs).orKer (toChartOr hf hs c hc hyc o) hL hLs hN) : o' = o :=
  (toChartOr hf hs c hc hyc).injective
    (((chartPtOf c hc hyc hs).orKerEquiv hf hL hLs hN).injective h)

end Add

/-! ### The complex orientation -/

section Main

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ} (𝒪 : G1wOrAtlas PM n)
  (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM))

instance instParacompact_g1wdRn (PM : MPolyfold M) :
    ∀ k : ℕ, ParacompactSpace ((Fin k → ℝ) × (g1wAM PM).Obj) :=
  paracompactSpace_rn_prod (g1wAM PM).X.PObj

instance instParacompact_g1wdRnPull (PM : MPolyfold M) :
    ∀ k : ℕ, ParacompactSpace (pullbackSpace (g1wAM PM).P
      (Prod.snd : (Fin k → ℝ) × (g1wAM PM).Obj → (g1wAM PM).Obj)) :=
  paracompactSpace_rn_pullback (g1wAM PM).B

/-- The reading of an orientation of `f` at `y` in the chart of the slice of `y` and of a chart
`a` of `M`. -/
abbrev g1wdRead {y : G1wObj × M} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    (o : Orx (g1wFM PM) hf y hs) (a : 𝒪.ι) (ha : y.2 ∈ (𝒪.ch a).U) :
    (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).Or (g1wFM PM) hf :=
  toChartOr hf hs (g1wdCh y.1.1 (𝒪.ch a)) (isChart_g1wdCh _ _) (mem_g1wdCh.2 ⟨rfl, ha⟩) o

/-- **The complex orientation at `y`**: `o` induces the orientation of `M` on the kernel `T_m M` of
every linearization `C ⊕ 0` of `f` at `y = (i, z, w, m)` with `C` a complex linear isomorphism from
the coordinates `(z, w)` to `(v₁, v₂)`, and `0` on `T_m M`. -/
def IsG1wComplexAt {y : G1wObj × M} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    (o : Orx (g1wFM PM) hf y hs) : Prop :=
  ∀ (a : 𝒪.ι) (ha : y.2 ∈ (𝒪.ch a).U)
    (L : ↥(g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).T →L[ℝ]
      ↥(g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).K)
    (hL : L ∈ (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).linSet (g1wFM PM))
    (C : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (hC : Bijective C) (h : G1wReads L (g1wCx C)),
    (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).orKer (g1wdRead 𝒪 hf o a ha) hL
      (h.surjective (det_g1wCx_pos hC).ne') (h.map_ker (det_g1wCx_pos hC).ne') = g1wdθ n

/-- **The complex orientation of `f`**: the condition `IsG1wComplexAt` at all points. -/
def IsG1wComplex (o : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy) : Prop :=
  ∀ y hy, IsG1wComplexAt 𝒪 hf (o y hy)

variable {𝒪 hf}

/-- `(z, w) ↦ (z, 0)`, the difference of the identity and `f`. -/
def g1wPsi : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => x - g1wPhi x

theorem contDiff_g1wPsi : ContDiff ℝ ∞ g1wPsi := contDiff_id.sub contDiff_g1wPhi

/-- **At every point the identity of `ℂ²` (plus `0` on `T_m M`) is a linearization of `f`.** -/
theorem exists_reads_id {i : Fin 2} {α : G1wMChart PM n} {y : G1wObj × M}
    (hy : y ∈ (g1wdCh i α).φ.source) (hs : y ∈ (g1wAM PM).X.PObj.smoothSet)
    (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)) :
    ∃ L ∈ (g1wdPt i α hy hs).linSet (g1wFM PM), G1wReads L LinearMap.id := by
  have hh : ContDiff ℝ ∞ fun x : Fin 4 → ℝ => g1wPsi x - y.1.2 :=
    contDiff_g1wPsi.sub contDiff_const
  have hS := isScPlusSection_g1wdGr (PM := PM) hh
  have e : sectionAdd (g1wAM PM).P (g1wFM PM) (g1wdGr PM fun x : Fin 4 → ℝ => g1wPsi x - y.1.2) =
      g1wdGr PM fun x => x - y.1.2 := by
    refine (sectionAdd_g1wdGr g1wPhi _).trans (congrArg (g1wdGr PM) (funext fun x => ?_))
    change g1wPhi x + (x - g1wPhi x - y.1.2) = x - y.1.2
    abel
  have hx : IsZeroAt (g1wAM PM).P (sectionAdd (g1wAM PM).P (g1wFM PM)
      (g1wdGr PM fun x : Fin 4 → ℝ => g1wPsi x - y.1.2)) y := by
    rw [StrongBundleChart.isZeroAt_iff (g1wdCh i α) (hf.isScSmooth.1.sectionAdd hS.1) hy, e]
    refine (principal_g1wdGr _ _).trans ?_
    refine Prod.ext ?_ rfl
    refine (congrArg (fun u : (Fin 4 → ℝ) × (Fin n → ℝ) => u.1 - y.1.2)
      (g1wdCh_φ_of_mem hy)).trans ?_
    exact sub_self _
  refine ⟨_, (g1wdPt i α hy hs).stabT_mem_linSet hf hS hx hs, reads_stabT hS hx
    (D := ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin n → ℝ)) ?_ fun _ => rfl⟩
  rw [e]
  exact hasFDerivAt_fst.sub_const _

/-- The orientation of the kernel induced through `Γ ⊕ 0`, `det Γ > 0`, from its value at the
identity. -/
theorem g1wd_orKer_of_id {i : Fin 2} {α : G1wMChart PM n} {y : G1wObj × M}
    {hy : y ∈ (g1wdCh i α).φ.source} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    (o : (g1wdPt i α hy hs).Or (g1wFM PM) hf)
    {L₀ L : ↥(g1wdPt i α hy hs).T →L[ℝ] ↥(g1wdPt i α hy hs).K}
    (hL₀ : L₀ ∈ (g1wdPt i α hy hs).linSet (g1wFM PM)) (h₀ : G1wReads L₀ LinearMap.id)
    (hd : LinearMap.det (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) ≠ 0)
    (hv : (g1wdPt i α hy hs).orKer o hL₀ (h₀.surjective hd) (h₀.map_ker hd) = g1wdθ n)
    (hL : L ∈ (g1wdPt i α hy hs).linSet (g1wFM PM)) {Γ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (h : G1wReads L Γ) (hΓ : LinearMap.det Γ ≠ 0) :
    (0 < LinearMap.det Γ →
      (g1wdPt i α hy hs).orKer o hL (h.surjective hΓ) (h.map_ker hΓ) = g1wdθ n) ∧
    (LinearMap.det Γ < 0 →
      (g1wdPt i α hy hs).orKer o hL (h.surjective hΓ) (h.map_ker hΓ) = -g1wdθ n) := by
  refine ⟨fun hp => ((orKer_eq_iff_reads o hL₀ hL h₀ h hd hΓ).2 ?_).trans hv, fun hneg =>
    (orKer_eq_neg_reads o hL₀ hL h₀ h hd hΓ ?_).trans (congrArg _ hv)⟩
  · rw [LinearMap.det_id, one_mul]; exact hp
  · rw [LinearMap.det_id, one_mul]; exact hneg

theorem g1wd_det_id_ne :
    LinearMap.det (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) ≠ 0 := by
  rw [LinearMap.det_id]; exact one_ne_zero

/-- The value of a complex orientation at the identity of `ℂ²`. -/
theorem IsG1wComplexAt.orKer_id {y : G1wObj × M} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    {o : Orx (g1wFM PM) hf y hs} (ho : IsG1wComplexAt 𝒪 hf o) {a : 𝒪.ι}
    {ha : y.2 ∈ (𝒪.ch a).U}
    {L₀ : ↥(g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).T →L[ℝ]
      ↥(g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).K}
    (hL₀ : L₀ ∈ (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).linSet (g1wFM PM))
    (h₀ : G1wReads L₀ LinearMap.id) :
    (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).orKer (g1wdRead 𝒪 hf o a ha) hL₀
      (h₀.surjective g1wd_det_id_ne) (h₀.map_ker g1wd_det_id_ne) = g1wdθ n := by
  have h := h₀
  rw [← g1wCx_id] at h
  exact ho a ha L₀ hL₀ LinearMap.id bijective_id h

/-- **The value of the complex orientation at a real isomorphism `Γ ⊕ 0`, `det Γ > 0`**: the
orientation of `M`. -/
theorem IsG1wComplexAt.orKer_eq {y : G1wObj × M} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    {o : Orx (g1wFM PM) hf y hs} (ho : IsG1wComplexAt 𝒪 hf o) {a : 𝒪.ι}
    {ha : y.2 ∈ (𝒪.ch a).U}
    {L : ↥(g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).T →L[ℝ]
      ↥(g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).K}
    (hL : L ∈ (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).linSet (g1wFM PM))
    {Γ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} (h : G1wReads L Γ) (hΓ : 0 < LinearMap.det Γ) :
    (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).orKer (g1wdRead 𝒪 hf o a ha) hL
      (h.surjective hΓ.ne') (h.map_ker hΓ.ne') = g1wdθ n := by
  obtain ⟨L₀, hL₀, h₀⟩ := exists_reads_id (mem_g1wdCh.2 ⟨rfl, ha⟩) hs hf
  exact (g1wd_orKer_of_id _ hL₀ h₀ g1wd_det_id_ne (ho.orKer_id hL₀ h₀) hL h hΓ.ne').1 hΓ

/-- **The value at a real isomorphism `Γ ⊕ 0`, `det Γ < 0`**: the opposite orientation of `M`. -/
theorem IsG1wComplexAt.orKer_neg {y : G1wObj × M} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    {o : Orx (g1wFM PM) hf y hs} (ho : IsG1wComplexAt 𝒪 hf o) {a : 𝒪.ι}
    {ha : y.2 ∈ (𝒪.ch a).U}
    {L : ↥(g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).T →L[ℝ]
      ↥(g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).K}
    (hL : L ∈ (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).linSet (g1wFM PM))
    {Γ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} (h : G1wReads L Γ) (hΓ : LinearMap.det Γ < 0) :
    (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).orKer (g1wdRead 𝒪 hf o a ha) hL
      (h.surjective hΓ.ne) (h.map_ker hΓ.ne) = -g1wdθ n := by
  obtain ⟨L₀, hL₀, h₀⟩ := exists_reads_id (mem_g1wdCh.2 ⟨rfl, ha⟩) hs hf
  exact (g1wd_orKer_of_id _ hL₀ h₀ g1wd_det_id_ne (ho.orKer_id hL₀ h₀) hL h hΓ.ne).2 hΓ

/-- **An orientation at `y` with the value of the complex one at one isomorphism of positive
determinant, in one chart of `M`, is the complex one.** -/
theorem IsG1wComplexAt.eq_of_orKer {y : G1wObj × M} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    {o o' : Orx (g1wFM PM) hf y hs} (ho : IsG1wComplexAt 𝒪 hf o) {a : 𝒪.ι}
    {ha : y.2 ∈ (𝒪.ch a).U}
    {L : ↥(g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).T →L[ℝ]
      ↥(g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).K}
    (hL : L ∈ (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).linSet (g1wFM PM))
    {Γ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} (h : G1wReads L Γ) (hΓ : 0 < LinearMap.det Γ)
    (h' : (g1wdPt y.1.1 (𝒪.ch a) (mem_g1wdCh.2 ⟨rfl, ha⟩) hs).orKer (g1wdRead 𝒪 hf o' a ha) hL
      (h.surjective hΓ.ne') (h.map_ker hΓ.ne') = g1wdθ n) : o' = o := by
  have h1 := h'.trans (ho.orKer_eq (ha := ha) hL h hΓ).symm
  exact g1wd_or_ext hf hs (g1wdCh y.1.1 (𝒪.ch a)) (isChart_g1wdCh _ _) (mem_g1wdCh.2 ⟨rfl, ha⟩)
    hL (h.surjective hΓ.ne') (h.map_ker hΓ.ne') h1

/-- **Uniqueness of the complex orientation at a point.** -/
theorem IsG1wComplexAt.unique {y : G1wObj × M} {hs : y ∈ (g1wAM PM).X.PObj.smoothSet}
    {o o' : Orx (g1wFM PM) hf y hs} (ho : IsG1wComplexAt 𝒪 hf o)
    (ho' : IsG1wComplexAt 𝒪 hf o') : o' = o := by
  obtain ⟨L₀, hL₀, h₀⟩ := exists_reads_id (mem_g1wdCh.2 ⟨rfl, 𝒪.mem_ix y.2⟩) hs hf
  have hd : 0 < LinearMap.det (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
    rw [LinearMap.det_id]; exact one_pos
  exact ho.eq_of_orKer (a := 𝒪.ix y.2) (ha := 𝒪.mem_ix y.2) hL₀ h₀ hd (ho'.orKer_id hL₀ h₀)

variable (𝒪 hf) in
/-- **Existence of the complex orientation of `f`**, an orientation of `f` in the sense of
Definition 6.6.16. -/
theorem exists_isG1wComplex :
    ∃ o : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy,
      IsSectionOrientation (g1wFM PM) hf o ∧ IsG1wComplex 𝒪 hf o := by
  have : ∀ k : ℕ, ParacompactSpace ((Fin k → ℝ) × (G1wObj × M)) := instParacompact_g1wdRn PM
  have := paracompactSpace_rn_rn_prod (g1wAM PM).X.PObj
  have := paracompactSpace_rn_rn_pullback (g1wAM PM).B
  have hM := 𝒪.isLocallyRn
  have hgt := isScFredholmSectionTame_g1wdGr hM (contDiff_id (E := Fin 4 → ℝ) (𝕜 := ℝ))
  have hg := hgt.toIsScFredholmSection
  have hog := G1wAffAtlas.isSectionOrientation_or (isTame_g1wXM hM) (admitsBumpFunctions_g1wAM hM)
    hgt (g1wdAtlas 𝒪 hg)
  have hs := isScPlusSection_g1wdGr (PM := PM) (contDiff_g1wPsi.neg)
  have e : g1wFM PM = sectionAdd (g1wAM PM).P (g1wdGr PM id) (g1wdGr PM (-g1wPsi)) := by
    refine Eq.trans ?_ (sectionAdd_g1wdGr id _).symm
    refine congrArg (g1wdGr PM) (funext fun x => ?_)
    change g1wPhi x = x + -(x - g1wPhi x)
    abel
  obtain ⟨o, ho, hv⟩ := g1wd_exists_or_sectionAdd hg hs e hf hog
  refine ⟨o, ho, fun y hy a ha L hL C hC h => ?_⟩
  have hyc := (mem_g1wdCh (i := y.1.1) (α := 𝒪.ch a)).2 ⟨rfl, ha⟩
  obtain ⟨L₀, hL₀, h₀⟩ := exists_reads_id hyc hy hf
  have hlin : (g1wdPt y.1.1 (𝒪.ch a) hyc hy).linSet (g1wFM PM) =
      (g1wdPt y.1.1 (𝒪.ch a) hyc hy).linSet (g1wdGr PM id) := by
    rw [e]
    exact (g1wdPt y.1.1 (𝒪.ch a) hyc hy).linSet_sectionAdd hg.isScSmooth.1 hs
  have hL₀' := hlin ▸ hL₀
  have h1 := hv y hy (g1wdCh y.1.1 (𝒪.ch a)) (isChart_g1wdCh _ _) hyc L₀ hL₀ hL₀'
  have h2 := (g1wdAtlas 𝒪 hg).toChartOr_or (y.1.1, a) hyc hy
  have h3 : (g1wdPt y.1.1 (𝒪.ch a) hyc hy).orKer (g1wdRead 𝒪 hf (o y hy) a ha) hL₀
      (h₀.surjective g1wd_det_id_ne) (h₀.map_ker g1wd_det_id_ne) = g1wdθ n := by
    refine (congrArg _ h1).trans ?_
    refine (congrArg (fun q : (g1wdPt y.1.1 (𝒪.ch a) hyc hy).Or (g1wdGr PM id) hg =>
      (g1wdPt y.1.1 (𝒪.ch a) hyc hy).orKer q hL₀' (h₀.surjective g1wd_det_id_ne)
        (h₀.map_ker g1wd_det_id_ne)) h2).trans ?_
    exact (isAffChart_g1wdGr y.1.1 (𝒪.ch a)).orKer_orθ hg surjective_g1wdT (g1wdθ n) hyc _ _ hy
      hL₀' (fun v => Prod.ext (h₀ v) (Subsingleton.elim (α := Fin 0 → ℝ) _ _))
      (h₀.surjective g1wd_det_id_ne) (h₀.map_ker g1wd_det_id_ne)
  exact (g1wd_orKer_of_id _ hL₀ h₀ g1wd_det_id_ne h3 hL h (det_g1wCx_pos hC).ne').1
    (det_g1wCx_pos hC)

variable (𝒪 hf) in
/-- **Existence and uniqueness of the complex orientation of `f`.**  It is determined by complex
linearity in `(z, w)` and `(v₁, v₂)` and by the orientation of `M`. -/
theorem existsUnique_isG1wComplex :
    ∃! o : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy,
      IsG1wComplex 𝒪 hf o := by
  obtain ⟨o, -, ho⟩ := exists_isG1wComplex 𝒪 hf
  exact ⟨o, ho, fun o' ho' => funext fun y => funext fun hy => (ho y hy).unique (ho' y hy)⟩

/-- **The complex orientation is an orientation of `f`** (Definition 6.6.16). -/
theorem IsG1wComplex.isSectionOrientation
    {o : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy}
    (ho : IsG1wComplex 𝒪 hf o) : IsSectionOrientation (g1wFM PM) hf o := by
  obtain ⟨o', h', ho'⟩ := exists_isG1wComplex 𝒪 hf
  obtain rfl := (existsUnique_isG1wComplex 𝒪 hf).unique ho ho'
  exact h'

end Main

end GWMemoir
