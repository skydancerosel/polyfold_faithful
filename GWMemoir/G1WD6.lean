import GWMemoir.G1WD5

/-!
# `P(4,6)` with a parameter: the tangent maps of the morphisms

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 12.5.4.

A morphism `(q, m)`, `q = (p, j, λ)`, acts near `(p, m)` by `(z, w, m') ↦ (λ^k s(z), conj λ w, m')`
with `λ = λ(z)` a local root (`λ^d s'(z) = 1`), and by `conj λ` on the fibre `ℂ²`.

The tangent map is `(dz, dw) ↦ (a dz, conj λ dw + N(dz))` with `a ≠ 0` complex and
`N(dz) = w conj(dλ)`.  Both diagonal blocks are complex linear.  The block `N` is complex antilinear
in `dz`, and vanishes at `w = 0`.  So the tangent map is complex linear at the zeros of `f`, and
at the other points it is complex linear up to a triangular part, which does not enter in the
determinant: `det = |a|² |λ|² > 0`.

## What is formalized (namespace `GWMemoir`)

* `g1wd_orKer_orVia`, `g1wd_toChartOr_orMor`: `φ_*` on orientations read in charts.
* `g1w_det_tri`: the determinant of a triangular map with complex diagonal.
* `g1wd_exists_srcInv`: the sheet of a morphism; `g1wdFlow`: its base map.
* **`hasFDerivAt_g1wdFlow`**: its tangent map `(dz, dw) ↦ (a dz, conj λ dw + N(dz))`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module Polyfold Polyfold.MPolyfold

open scoped ContDiff ComplexConjugate

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.StrongRetr AffOrient

/-! ### The action of a morphism on orientations, read in charts -/

section OrVia

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {U U' : Set X} (L : LocalIso B B U U') {x x' : X}

/-- **The orientation of the kernel carried by a local isomorphism.**  If `S' A = Γ S` for the
tangent map `A` and the fibre map `Γ` of `L`, the orientation of `ker S'` induced by the carried
orientation is the image under `A` of the orientation of `ker S`. -/
theorem g1wd_orKer_orVia (hf : B.IsScFredholmSection f) (q : ChartPoint B x) (q' : ChartPoint B x')
    (a : ChartPoint B x) (ha : a.c.φ.source ⊆ U') (hx' : x' ∈ U) (hϕ : L.ϕ x' = x)
    (hlin : (L.pullPt a ha hx' hϕ).linSet f = a.linSet f) (hxs : x ∈ PX.smoothSet)
    (hx's : x' ∈ PX.smoothSet) (o : q.Or f hf) {S : ↥q.T →L[ℝ] ↥q.K} (hS : S ∈ q.linSet f)
    (hSs : Surjective S) {S' : ↥q'.T →L[ℝ] ↥q'.K} (hS' : S' ∈ q'.linSet f) (hS's : Surjective S')
    (hconj : ∀ v, S' (L.morT q q' a ha hx' hϕ v) = L.morK q q' a ha hx' hϕ (S v))
    {N : Submodule ℝ (q.c.φ.model.E 0)}
    (hN : (LinearMap.ker (S : ↥q.T →ₗ[ℝ] ↥q.K)).map
      (q.T.subtypeL : ↥q.T →ₗ[ℝ] q.c.φ.model.E 0) = N)
    {N' : Submodule ℝ (q'.c.φ.model.E 0)}
    (hN' : (LinearMap.ker (S' : ↥q'.T →ₗ[ℝ] ↥q'.K)).map
      (q'.T.subtypeL : ↥q'.T →ₗ[ℝ] q'.c.φ.model.E 0) = N') :
    q'.orKer (L.orVia hf q q' a ha hx' hϕ hlin hxs hx's o) hS' hS's hN' =
      Module.Ray.map (maxPowEquiv (conjKerEquivOfMap (L.morT q q' a ha hx' hϕ)
          (L.morK q q' a ha hx' hϕ) hconj q.T.subtypeL Subtype.val_injective hN q'.T.subtypeL
          Subtype.val_injective hN')) (q.orKer o hS hSs hN) := by
  have h1 : L.orVia hf q q' a ha hx' hϕ hlin hxs hx's o ⟨S', hS'⟩ =
      Module.Ray.map (conjDet (L.morT q q' a ha hx' hϕ) (L.morK q q' a ha hx' hϕ) hconj)
        (o ⟨S, hS⟩) :=
    (congrArg (fun t : q'.Or f hf => t ⟨S', hS'⟩)
      (L.orVia_apply hf q q' a ha hx' hϕ hlin hxs hx's o)).trans
      (LineOrientation.conj_apply (hC' := q'.isFredholm_of_mem_linSet hf) _ _ _ o hS hS' hconj)
  have h2 := surjRay_conjDet (L.morT q q' a ha hx' hϕ) (L.morK q q' a ha hx' hϕ) hSs hS's hconj
    q.T.subtypeL Subtype.val_injective hN q'.T.subtypeL Subtype.val_injective hN' (o ⟨S, hS⟩)
  exact (congrArg (surjRay hS's q'.T.subtypeL Subtype.val_injective hN') h1).trans h2

/-- `orVia` read in other chart points at the source and at the target. -/
theorem g1wd_orTransfer_orVia (hf : B.IsScFredholmSection f) (q₁ q : ChartPoint B x)
    (q₁' q' : ChartPoint B x')
    (a : ChartPoint B x) (ha : a.c.φ.source ⊆ U') (hx' : x' ∈ U) (hϕ : L.ϕ x' = x)
    (hlin : (L.pullPt a ha hx' hϕ).linSet f = a.linSet f) (hxs : x ∈ PX.smoothSet)
    (hx's : x' ∈ PX.smoothSet) (o : q₁.Or f hf) :
    q₁'.orTransfer q' hf hx's (L.orVia hf q₁ q₁' a ha hx' hϕ hlin hxs hx's o) =
      L.orVia hf q q' a ha hx' hϕ hlin hxs hx's (q₁.orTransfer q hf hxs o) := by
  have e2 := congrArg (fun e => e o) (ChartPoint.orTransfer_trans q₁ q a hf hxs)
  have e3 := congrArg (fun e => e (L.orPull hf a ha hx' hϕ hlin (q₁.orTransfer a hf hxs o)))
    (ChartPoint.orTransfer_trans (L.pullPt a ha hx' hϕ) q₁' q' hf hx's)
  exact e3.trans (congrArg (fun t => (L.pullPt a ha hx' hϕ).orTransfer q' hf hx's
    (L.orPull hf a ha hx' hϕ hlin t)) e2.symm)

end OrVia

section OrMor

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}

/-- **`φ_*` on orientations read in charts at the source and the target.** -/
theorem g1wd_toChartOr_orMor (hF : E.IsScFredholmSectionFunctor f)
    (hsec : B.HasScPlusSectionsThrough) (σ : Mor) {x x' : Obj} (hx : X.src σ = x)
    (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet)
    (o : Orx f hF.2 x hs) (c c' : StrongBundleChart X.PObj P) (hc : B.IsChart c)
    (hc' : B.IsChart c') (hxc : x ∈ c.φ.source) (hxc' : x' ∈ c'.φ.source) (a : ChartPoint B x)
    (ha : a.c.φ.source ⊆ (X.sheetAt σ).srcSet) :
    toChartOr hF.2 hs' c' hc' hxc' (E.orMor hF hsec σ hx hx' hs hs' o) =
      (E.morIso σ).orVia hF.2 (chartPtOf c hc hxc hs) (chartPtOf c' hc' hxc' hs') a ha
        (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')
        (E.linSet_pullPt_mor hF hsec σ hx hx' a ha hs hs') hs hs'
        (toChartOr hF.2 hs c hc hxc o) := by
  have e1 : E.orMor hF hsec σ hx hx' hs hs' = (E.morIso σ).orVia hF.2 (orPt B x hs) (orPt B x' hs')
      a ha (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')
      (E.linSet_pullPt_mor hF hsec σ hx hx' a ha hs hs') hs hs' :=
    (E.morIso σ).orVia_eq _ _ _ _ _ _ _ _ _ _ _
  exact (congrArg (fun e : Orx f hF.2 x hs ≃ Orx f hF.2 x' hs' =>
    toChartOr hF.2 hs' c' hc' hxc' (e o)) e1).trans
    (g1wd_orTransfer_orVia (E.morIso σ) hF.2 _ _ _ _ _ _ _ _ _ _ _ o)

end OrMor

/-! ### Triangular maps with complex diagonal -/

/-- **The real determinant of `(z, w) ↦ (a z, b w + N(z))`** is `|a|² |b|²`. -/
theorem g1w_det_tri (T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (a b : ℂ)
    (h1 : ∀ v, g1wFst (T v) = a * g1wFst v) (h2 : ∀ w, g1wSnd (T (g1wMk 0 w)) = b * w) :
    LinearMap.det T = Complex.normSq a * Complex.normSq b := by
  rw [← LinearMap.det_toMatrix']
  have e2 : (Pi.single 2 1 : Fin 4 → ℝ) = g1wMk 0 1 := by
    funext k; fin_cases k <;> simp [g1wMk]
  have e3 : (Pi.single 3 1 : Fin 4 → ℝ) = g1wMk 0 Complex.I := by
    funext k; fin_cases k <;> simp [g1wMk]
  have k0 := h1 (Pi.single 0 1)
  have k1 := h1 (Pi.single 1 1)
  have k2 := h1 (Pi.single 2 1)
  have k3 := h1 (Pi.single 3 1)
  have l2 := h2 1
  have l3 := h2 Complex.I
  rw [← e2] at l2
  rw [← e3] at l3
  simp only [g1wFst, g1wSnd, Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im] at k0 k1 k2 k3 l2 l3
  simp only [Pi.single_apply] at k0 k1 k2 k3
  simp at k0 k1 k2 k3 l2 l3
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    LinearMap.toMatrix'_apply]
  simp [Fin.succAbove, k0, k1, k2, k3, l2, l3, Complex.normSq_apply]
  ring

/-! ### The sheet of a morphism -/

section Sheet

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ}

/-- **Near the source, the sheet of `(q₀, m₀)` is `(p, m) ↦ ((p, j, r(p)), m)`** with a smooth
root `r`. -/
theorem g1wd_exists_srcInv (q₀ : G1wMor) (m₀ : M) :
    ∃ (N : Set (G1wObj × M)) (r : G1wObj → ℂ), IsOpen N ∧ (g1wSrc q₀, m₀) ∈ N ∧
      N ⊆ ((g1wXM PM).sheetAt (q₀, m₀)).srcSet ∧
      (∀ i, ContDiff ℝ ∞ fun x : Fin 4 → ℝ => r ⟨i, x⟩) ∧ r (g1wSrc q₀) = g1wL q₀ ∧
      ∀ y ∈ N, ∃ h : G1wRel y.1 (g1wJ q₀) (r y.1),
        ((g1wXM PM).sheetAt (q₀, m₀)).srcInv y = (⟨(y.1, g1wJ q₀, r y.1), h⟩, y.2) := by
  obtain ⟨U, r, hU, hq₀, hr, hUr⟩ := g1w_exists_global_sheet q₀
  set S := (g1wXM PM).sheetAt (q₀, m₀)
  have hs := S.isScDiffeoOn_src
  have hψ : S.srcInv (g1wSrc q₀, m₀) = (q₀, m₀) :=
    hs.left_inv (q₀, m₀) ((g1wXM PM).mem_sheetAt (q₀, m₀))
  have hψs : (g1wSrc q₀, m₀) ∈ S.srcSet := hs.mapsTo ((g1wXM PM).mem_sheetAt (q₀, m₀))
  have ho : IsOpen (S.srcSet ∩ S.srcInv ⁻¹' (Prod.fst ⁻¹' U)) :=
    hs.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage hs.isOpen_target
      (hU.preimage continuous_fst)
  refine ⟨_, r, ho, ⟨hψs, ?_⟩, inter_subset_left, hr, (hUr q₀ hq₀).2.symm, fun y hy => ?_⟩
  · change (S.srcInv (g1wSrc q₀, m₀)).1 ∈ U
    rw [hψ]; exact hq₀
  · obtain ⟨h1, h2⟩ := hUr _ hy.2
    have h3 : (g1wXM PM).src (S.srcInv y) = y := hs.right_inv y hy.1
    have h4 : g1wSrc (S.srcInv y).1 = y.1 := congrArg Prod.fst h3
    have h5 : (S.srcInv y).2 = y.2 := congrArg Prod.snd h3
    rw [h4] at h2
    have h6 := (S.srcInv y).1.2
    have h7 : G1wRel y.1 (g1wJ q₀) (r y.1) := by
      rw [← h1, ← h2, ← h4]; exact h6
    exact ⟨h7, Prod.ext (g1wMor_ext h4 h1 h2) h5⟩

/-- The map `x ↦ r(x) · (i, x)` into the slice `j`, in the coordinates `ℝ⁴`. -/
def g1wdFlow (i j : Fin 2) (r : G1wObj → ℂ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (g1wAct ⟨i, x⟩ j (r ⟨i, x⟩)).2

/-- `(z, w) ↦ z` as a real linear map. -/
def g1wdFstL : (Fin 4 → ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (g1wCE : (Fin 4 → ℝ) →L[ℝ] ℂ × ℂ)

/-- `(z, w) ↦ w` as a real linear map. -/
def g1wdSndL : (Fin 4 → ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (g1wCE : (Fin 4 → ℝ) →L[ℝ] ℂ × ℂ)

theorem g1wdFstL_apply (v : Fin 4 → ℝ) : g1wdFstL v = g1wFst v := rfl

theorem g1wdSndL_apply (v : Fin 4 → ℝ) : g1wdSndL v = g1wSnd v := rfl

theorem hasFDerivAt_g1wSl (i k : Fin 2) (x : Fin 4 → ℝ) :
    ∃ ε : ℂ, HasFDerivAt (fun x : Fin 4 → ℝ => g1wSl ⟨i, x⟩ k) (ε • g1wdFstL) x := by
  by_cases h : k = i
  · refine ⟨0, ?_⟩
    have e : (fun x : Fin 4 → ℝ => g1wSl ⟨i, x⟩ k) = fun _ => 1 := funext fun x => if_pos h
    rw [e, zero_smul]
    exact hasFDerivAt_const _ _
  · refine ⟨1, ?_⟩
    have e : (fun x : Fin 4 → ℝ => g1wSl ⟨i, x⟩ k) = g1wdFstL := funext fun x => if_neg h
    rw [e, one_smul]
    exact g1wdFstL.hasFDerivAt

/-- **The derivative of a local root is a complex multiple of `dz`.** -/
theorem hasFDerivAt_g1wd_root {i j : Fin 2} {r : G1wObj → ℂ} {x₀ : Fin 4 → ℝ}
    (hr : ContDiff ℝ ∞ fun x : Fin 4 → ℝ => r ⟨i, x⟩)
    (hrel : ∀ᶠ x in 𝓝 x₀, G1wRel ⟨i, x⟩ j (r ⟨i, x⟩)) :
    ∃ c : ℂ, HasFDerivAt (fun x : Fin 4 → ℝ => r ⟨i, x⟩) (c • g1wdFstL) x₀ := by
  obtain ⟨ε, hε⟩ := hasFDerivAt_g1wSl i j x₀
  have hR := ((hr.differentiable (by simp)) x₀).hasFDerivAt
  set R' := fderiv ℝ (fun x : Fin 4 → ℝ => r ⟨i, x⟩) x₀ with hR'
  have h1 := (hR.pow (g1wd j)).mul hε
  have h2 : HasFDerivAt (fun x : Fin 4 → ℝ => r ⟨i, x⟩ ^ g1wd j * g1wSl ⟨i, x⟩ j)
      (0 : (Fin 4 → ℝ) →L[ℝ] ℂ) x₀ :=
    (hasFDerivAt_const (1 : ℂ) x₀).congr_of_eventuallyEq hrel
  have h3 := h1.unique h2
  have h0 : r ⟨i, x₀⟩ ≠ 0 := hrel.self_of_nhds.ne_zero
  have hs0 : g1wSl ⟨i, x₀⟩ j ≠ 0 := hrel.self_of_nhds.sl_ne_zero
  have hd : (g1wd j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (g1wd_ne_zero j)
  refine ⟨-(r ⟨i, x₀⟩ ^ g1wd j * ε) /
    (g1wSl ⟨i, x₀⟩ j * (g1wd j * r ⟨i, x₀⟩ ^ (g1wd j - 1))), ?_⟩
  refine hR.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h4 := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℂ => L v) h3
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, nsmul_eq_mul] at h4 ⊢
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hs0 (mul_ne_zero hd (pow_ne_zero _ h0)))]
  linear_combination h4

/-- **The tangent map of a morphism**: `(dz, dw) ↦ (a dz, conj λ dw + N(dz))`. -/
theorem hasFDerivAt_g1wdFlow {i j : Fin 2} {r : G1wObj → ℂ} {x₀ : Fin 4 → ℝ}
    (hr : ContDiff ℝ ∞ fun x : Fin 4 → ℝ => r ⟨i, x⟩)
    (hrel : ∀ᶠ x in 𝓝 x₀, G1wRel ⟨i, x⟩ j (r ⟨i, x⟩)) :
    ∃ D : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ), HasFDerivAt (g1wdFlow i j r) D x₀ ∧
      (∃ a : ℂ, ∀ v, g1wFst (D v) = a * g1wFst v) ∧
      ∀ w, g1wSnd (D (g1wMk 0 w)) = conj (r ⟨i, x₀⟩) * w := by
  obtain ⟨c, hc⟩ := hasFDerivAt_g1wd_root hr hrel
  obtain ⟨ε, hε⟩ := hasFDerivAt_g1wSl i (1 - j) x₀
  have h1 := (hc.pow (g1wd (1 - j))).mul hε
  have h2 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x₀ hc).mul
    (g1wdSndL.hasFDerivAt (x := x₀))
  have h3 := g1wCE.symm.toContinuousLinearMap.hasFDerivAt.comp x₀ (h1.prodMk h2)
  refine ⟨_, h3, ⟨r ⟨i, x₀⟩ ^ g1wd (1 - j) * ε + g1wSl ⟨i, x₀⟩ (1 - j) *
    (g1wd (1 - j) * r ⟨i, x₀⟩ ^ (g1wd (1 - j) - 1) * c), fun v => ?_⟩, fun w => ?_⟩
  · refine (congrArg Prod.fst (g1wCE.apply_symm_apply _)).trans ?_
    simp [g1wdFstL_apply]
    ring
  · refine (congrArg Prod.snd (g1wCE.apply_symm_apply _)).trans ?_
    have e1 : g1wdFstL (g1wMk 0 w) = 0 := rfl
    have e2 : g1wdSndL (g1wMk 0 w) = w := rfl
    simp [e1, e2]

end Sheet

end GWMemoir
