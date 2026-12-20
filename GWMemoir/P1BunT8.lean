import GWMemoir.Torus4GlobR4d
import GWMemoir.AtlasIndForm
import GWMemoir.P1NSmTo7

/-!
# Pulling back forms by a smooth family of diffeomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (the morphisms of
`W`, `ξ ↦ ξ ∘ Tφ`, p. 7), §2.6 (Theorem 2.55, p. 56) and §3.1 (p. 66), for the fibre charts of
Section 4 (Theorem 1.12, the strong bundle transitions): the forms analogue of
`GWMemoir.t4r4_exists_blockFam`.

On a surface without nodes whose charts are onto `ℝ²`, at a constant map `u ≡ q`, let `N_κ` be
diffeomorphisms with `N_κ y = Nf (κ, y)` for `κ ∈ Λ`, `Nf` smooth at the points of `Λ × S`.
The pull-back of a form is `N_κ^* ξ = ξ(N_κ ·) ∘ dN_κ` (`p1bt8Pull`).  Read in the disc charts
`i` (at `y = discPt_i p`) and `j` (at `N_κ y`), the derivative factor is the derivative of the
chart expression `G = chart_j ∘ Nf(κ, ·) ∘ chart_i⁻¹` at `chart_i y` (`p1bt8C`):

  `T_{N y → z_j} ∘ dN_κ(y) ∘ T_{z_i → y} = DG(chart_i y)`   (**`p1bt8_tcc_mfderiv`**),

jointly smooth in `(κ, p)` (**`p1bt8_contDiffOn_C`**).  So the block `(i, d, k)` of `N_κ^* ξ` is
`∑_{j, e} discCut · (ρ_j ∘ N_κ ∘ discPt_i) / (discCut ∘ mtrans) · DG_{de} · (v_{j,e,k} ∘ mtrans)`.

## Main results

* `p1bt8G`, `p1bt8C`: the chart expression and its derivative; **`p1bt8_tcc_mfderiv`**,
  **`p1bt8_contDiffOn_C`**;
* `p1bt8β`, `p1bt8_contDiff_β`, `p1bt8_β_supp`: the coefficients `χ(κ) · t4r4_a · DG_{de}`,
  smooth on `ℂ × ℝ²` and supported in the uniform compact sets `t4r4_K`;
* `p1bt8Proj`, `p1bt8Inj`, **`p1bt8Fam`** (`∑_{o,t} ι_o ∘ rp255_core(b_{o,t}, Ψ_{o,t})(κ) ∘ π_t`
  on `fibreBlocks`, Sobolev order `2`), `p1bt8Fam_apply`, **`p1bt8Fam_isScFam`**;
* `p1bt8Pull N ξ = ξ(N ·) ∘ dN`; `p1bt8Coef`; **`p1bt8_piece_sum`**, **`p1bt8Fam_isFormRep`**: at a
  parameter where the coefficients are `mCoef · DG_{de}` and `Ψ` the transitions, the family maps
  the representatives of `ξ` to those of `N_κ^* ξ`;
* `P1Bt8Data` (the explicit data `K, b, Ψ` of the family on `B`), **`p1bt8_exists_data`**,
  `P1Bt8Data.fam`, `P1Bt8Data.isScFam`, `P1Bt8Data.isFormRep`;
* `p1bt8Mul L`: a linear map `L` of `E` on the values (for `L = J` the complex structure of the
  fibre), **`p1bt8Mul_isFormRep`** (it represents `ξ ↦ L ∘ ξ`), **`p1bt8Fam_mul`**,
  `P1Bt8Data.fam_mul`: the family commutes with it (coefficients diagonal in the coordinates);
* **`p1bt8_exists_formFam`**: near every `κ₀ ∈ Λ`, a family on the fibre blocks in `IsScFam n`
  for all `n`, the pull-back on representatives, commuting with every `p1bt8Mul L`;
* **`p1bt8_exists_thFam`**, **`p1bt8_exists_mwFam`**: the instances for `Θ_a` (`p1nsTh`) and
  `M_{W(a)}` (`p1nsMW`) of the chart `N_s`, near every `a₀` with `0 < |a₀| < 1/2`.

The coefficient multiplications by `(κ, y)`-dependent bundle maps (`Γ(ξ)⁻¹`, `dθ`), the hat
gluing of forms as a family and the assembled fibre maps `A`, `B` of `P1Bt5Amb` are not built
here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Reparam255
open GWMemoir.Neck (IsScFam isScFam_const)

noncomputable section

namespace GWMemoir

/-! ## 1. The derivative factor in the disc charts -/

section Deriv

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable {Λ : Set ℂ} {Nf : ℂ × X.S → X.S}

variable (Nf) in
/-- **The chart expression** `w ↦ chart_{z'} (Nf (κ, chart_z⁻¹ w))` at the parameter `q.1 = κ`. -/
def p1bt8G (z z' : X.S) (q : ℂ × (ℝ × ℝ)) (w : E2) : E2 :=
  extChartAt 𝓘(ℝ, E2) z' (Nf (q.1, (extChartAt 𝓘(ℝ, E2) z).symm w))

variable (Nf) in
/-- **The derivative factor**: the derivative of the chart expression at the point
`chart_z (discPt_z p) = place_z p`, `q = (κ, p)`. -/
def p1bt8C (z : X.S) (ε : ℝ) (z' : X.S) (q : ℂ × (ℝ × ℝ)) : E2 →L[ℝ] E2 :=
  fderiv ℝ (p1bt8G Nf z z' q) (X.place z ε q.2)

variable (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))

include hT hNf in
/-- The chart expression is jointly smooth in `(q, w)` where its value lies in the chart. -/
lemma p1bt8_contDiffAt_G (z z' : X.S) {q : ℂ × (ℝ × ℝ)} {w : E2} (hq : q.1 ∈ Λ)
    (hw : Nf (q.1, (extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) z').source) :
    ContDiffAt ℝ ∞ (uncurry (p1bt8G Nf z z')) (q, w) := by
  have h1 : ContMDiffAt 𝓘(ℝ, (ℂ × (ℝ × ℝ)) × E2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun x : (ℂ × (ℝ × ℝ)) × E2 => (x.1.1, (extChartAt 𝓘(ℝ, E2) z).symm x.2)) (q, w) :=
    ((contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt).prodMk
      ((contMDiff_extChartAt_symm hT z).contMDiffAt.comp _ contDiff_snd.contMDiff.contMDiffAt)
  have h2 := (hNf q.1 hq _).comp (q, w) h1
  have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z')
      (Nf (q.1, (extChartAt 𝓘(ℝ, E2) z).symm w)) :=
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)])
  exact contMDiffAt_iff_contDiffAt.1 (h3.comp (q, w) h2)

variable (Λ Nf) in
/-- The domain of the derivative factor: `κ ∈ Λ` and `Nf (κ, discPt_z p)` in the chart at
`z'` (`t4r4_U`). -/
lemma p1bt8_mem_U {z : X.S} {ε : ℝ} {z' : X.S} {q : ℂ × (ℝ × ℝ)}
    (hq : q ∈ t4r4_U Λ Nf z ε z') :
    Nf (q.1, (extChartAt 𝓘(ℝ, E2) z).symm (X.place z ε q.2)) ∈
      (extChartAt 𝓘(ℝ, E2) z').source :=
  hq.2

include hT hNf in
/-- **The derivative factor is jointly smooth** on the set where the image lies in the chart. -/
theorem p1bt8_contDiffOn_C (hΛ : IsOpen Λ) (z : X.S) (ε : ℝ) (z' : X.S) :
    ContDiffOn ℝ ∞ (p1bt8C Nf z ε z') (t4r4_U Λ Nf z ε z') := by
  intro q hq
  have hU : t4r4_U Λ Nf z ε z' ∈ 𝓝 q := (t4r4_isOpen_U hT hNf hΛ z ε z').mem_nhds hq
  have hg : ContDiffAt ℝ ∞ (fun q : ℂ × (ℝ × ℝ) => X.place z ε q.2) q :=
    ((contDiff_place z ε).comp contDiff_snd).contDiffAt
  have hf := p1bt8_contDiffAt_G hT hNf z z' hq.1.1 (p1bt8_mem_U Λ Nf hq)
  exact (ContDiffAt.fderiv (f := p1bt8G Nf z z') hf hg (by simp)).contDiffWithinAt

variable {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
  (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

include hT hNf hN in
/-- **The derivative factor is `dN_κ` read in the charts at `z` and `z'`**:
`T_{N y → z'} (dN_κ(y) (T_{z → y} v)) = p1bt8C (κ, p) v` at `y = discPt_z p`. -/
theorem p1bt8_tcc_mfderiv {z : X.S} {ε : ℝ} {z' : X.S} {q : ℂ × (ℝ × ℝ)} (hq : q.1 ∈ Λ)
    (hy : N q.1 (X.discPt z ε q.2) ∈ (extChartAt 𝓘(ℝ, E2) z').source) (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (N q.1 (X.discPt z ε q.2)) z' (N q.1 (X.discPt z ε q.2))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N q.1) (X.discPt z ε q.2)
        (tangentCoordChange 𝓘(ℝ, E2) z (X.discPt z ε q.2) (X.discPt z ε q.2) v)) =
      p1bt8C Nf z ε z' q v := by
  set y := X.discPt z ε q.2 with hydef
  have hys : y ∈ (extChartAt 𝓘(ℝ, E2) z).source := discPt_mem_source hT z ε q.2
  have hyc : y ∈ (chartAt E2 z).source := by rwa [← extChartAt_source 𝓘(ℝ, E2)]
  have hNy : N q.1 y ∈ (chartAt E2 z').source := by rwa [← extChartAt_source 𝓘(ℝ, E2)]
  have hxy : extChartAt 𝓘(ℝ, E2) z y = X.place z ε q.2 := extChartAt_discPt hT z ε q.2
  set G := p1bt8G Nf z z' q with hGdef
  -- `G ∘ chart_z = chart_{z'} ∘ N_κ` near `y`
  have hev : (G ∘ (chartAt E2 z)) =ᶠ[𝓝 y] ((chartAt E2 z') ∘ N q.1) := by
    filter_upwards [(chartAt E2 z).open_source.mem_nhds hyc] with y' hy'
    have h1 : (extChartAt 𝓘(ℝ, E2) z).symm ((chartAt E2 z) y') = y' := by
      have := (extChartAt 𝓘(ℝ, E2) z).left_inv (by rwa [extChartAt_source 𝓘(ℝ, E2)])
      simpa [extChartAt_coe] using this
    simp only [comp_apply, hGdef, p1bt8G, h1, ← hN q.1 hq, extChartAt_coe,
      modelWithCornersSelf_coe, id]
  have hwN : Nf (q.1, (extChartAt 𝓘(ℝ, E2) z).symm (X.place z ε q.2)) ∈
      (extChartAt 𝓘(ℝ, E2) z').source := by
    rw [← hxy, (extChartAt 𝓘(ℝ, E2) z).left_inv hys, ← hN q.1 hq]; exact hy
  have hGd : DifferentiableAt ℝ G (X.place z ε q.2) := by
    have h := p1bt8_contDiffAt_G hT hNf z z' hq hwN
    have h2 : ContDiffAt ℝ ∞ (fun w => uncurry (p1bt8G Nf z z') (q, w)) (X.place z ε q.2) :=
      h.comp _ (contDiffAt_const.prodMk contDiffAt_id)
    exact h2.differentiableAt (by simp)
  have hGm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G ((chartAt E2 z) y) := by
    have e : (chartAt E2 z) y = X.place z ε q.2 := by simpa [extChartAt_coe] using hxy
    rw [e]; exact hGd.mdifferentiableAt
  have hcz : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (chartAt E2 z) y :=
    mdifferentiableAt_atlas (chart_mem_atlas E2 z) hyc
  have hcz' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (chartAt E2 z') (N q.1 y) :=
    mdifferentiableAt_atlas (chart_mem_atlas E2 z') hNy
  have hNm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N q.1) y :=
    ((N q.1).contMDiff.mdifferentiable (by simp)) y
  have key : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (G ∘ (chartAt E2 z)) y =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((chartAt E2 z') ∘ N q.1) y := hev.mfderiv_eq
  rw [mfderiv_comp y hGm hcz, mfderiv_comp y hcz' hNm,
    mfderiv_chartAt_eq_tangentCoordChange hyc,
    mfderiv_chartAt_eq_tangentCoordChange hNy] at key
  have key' : tangentCoordChange 𝓘(ℝ, E2) (N q.1 y) z' (N q.1 y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N q.1) y (tangentCoordChange 𝓘(ℝ, E2) z y y v)) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G ((chartAt E2 z) y)
        (tangentCoordChange 𝓘(ℝ, E2) y z y (tangentCoordChange 𝓘(ℝ, E2) z y y v)) :=
    (DFunLike.congr_fun key (tangentCoordChange 𝓘(ℝ, E2) z y y v)).symm
  rw [key', tangentCoordChange_comp ⟨⟨hys, mem_extChartAt_source y⟩, hys⟩,
    tangentCoordChange_self hys]
  have e : (chartAt E2 z) y = X.place z ε q.2 := by simpa [extChartAt_coe] using hxy
  rw [e, mfderiv_eq_fderiv]
  rfl

end Deriv

/-! ## 2. The coefficients of the family -/

section Coef

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))

variable (Nf) in
/-- **The coefficient of the pull-back of forms** from the direction `e` of the disc
`(z', ε')` to the direction `d` of the disc `(z, ε)`: `χ(κ) · t4r4_a · DG_{de}`. -/
def p1bt8β (ρ : X.S → ℝ) (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) (χ : ℂ → ℝ) (d e : Fin 2)
    (q : ℂ × (ℝ × ℝ)) : ℝ :=
  χ q.1 * t4r4_a Nf ρ z ε z' ε' q * p1bt8C Nf z ε z' q (EuclideanSpace.single d 1) e

include hT hΛ hNf in
/-- The entries of the derivative factor are smooth on `t4r4_U`. -/
lemma p1bt8_contDiffOn_C_entry (z : X.S) (ε : ℝ) (z' : X.S) (d e : Fin 2) :
    ContDiffOn ℝ ∞ (fun q => p1bt8C Nf z ε z' q (EuclideanSpace.single d 1) e)
      (t4r4_U Λ Nf z ε z') := by
  have h := (p1bt8_contDiffOn_C hT hNf hΛ z ε z').clm_apply
    (contDiffOn_const (c := (EuclideanSpace.single d (1 : ℝ) : E2)))
  exact (EuclideanSpace.proj e : E2 →L[ℝ] ℝ).contDiff.comp_contDiffOn h

include hT hΛ hNf in
/-- **The coefficient is smooth on `ℂ × ℝ²`** (as `t4r4_contDiff_χa`, times the derivative
factor, smooth where `χ · t4r4_a` does not vanish). -/
theorem p1bt8_contDiff_β {ρ : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯} {z : X.S} {ε : ℝ} {z' : X.S}
    {ε' : ℝ} {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) {κ₀ : ℂ} {r : ℝ}
    (hχs : tsupport χ ⊆ Metric.closedBall κ₀ r) (hr : Metric.closedBall κ₀ r ⊆ Λ)
    (htube : ∀ κ ∈ Metric.closedBall κ₀ r, ∀ κ' ∈ Metric.closedBall κ₀ r, ∀ p ∈ closedDisc,
      t4r4_jm Nf z ε (κ', p) ∈ tsupport ρ → t4r4_jm Nf z ε (κ, p) ∈ discSet z' ε')
    (d e : Fin 2) : ContDiff ℝ ∞ (p1bt8β Nf ρ z ε z' ε' χ d e) := by
  set V := t4r4_U' Λ Nf z ε z' ε'
  have hVo : IsOpen V := t4r4_isOpen_U' hT hNf hΛ z ε z' ε'
  set Z := (tsupport χ ×ˢ closedDisc) ∩ t4r4_jm Nf z ε ⁻¹' tsupport (ρ : X.S → ℝ)
  have hZ : IsClosed Z :=
    (t4r4_jm_continuousOn hT hNf z ε fun q hq => hr (hχs hq.1)).preimage_isClosed_of_isClosed
      ((isClosed_tsupport χ).prod isCompact_closedDisc.isClosed) (isClosed_tsupport _)
  have hχa := t4r4_contDiff_χa hT hΛ hNf (ρ := ρ) (z := z) (ε := ε) (z' := z') (ε' := ε') hχ hχs
    hr htube
  have h0 : ∀ q ∉ Z, χ q.1 * t4r4_a Nf ρ z ε z' ε' q = 0 := by
    intro q hq
    by_cases h1 : q.1 ∈ tsupport χ
    · by_cases h2 : q.2 ∈ closedDisc
      · have h3 : t4r4_jm Nf z ε q ∉ tsupport (ρ : X.S → ℝ) := fun h => hq ⟨⟨h1, h2⟩, h⟩
        simp [t4r4_a, image_eq_zero_of_notMem_tsupport h3]
      · simp [t4r4_a, discCut_eq_zero h2]
    · simp [image_eq_zero_of_notMem_tsupport h1]
  refine t4r4_contDiff_of_open_cover hVo hZ.isOpen_compl (fun q => ?_) ?_ fun q hq => ?_
  · by_cases hq : q ∈ Z
    · exact Or.inl ⟨⟨hr (hχs hq.1.1), mem_univ _⟩,
        htube q.1 (hχs hq.1.1) q.1 (hχs hq.1.1) q.2 hq.1.2 hq.2⟩
    · exact Or.inr hq
  · exact hχa.contDiffOn.mul
      ((p1bt8_contDiffOn_C_entry hT hΛ hNf z ε z' d e).mono (t4r4_U'_sub z ε z' ε'))
  · simp only [p1bt8β, h0 q hq, zero_mul]

/-- **The coefficient vanishes off the uniform compact set.** -/
lemma p1bt8_β_supp {ρ : X.S → ℝ} {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} {χ : ℂ → ℝ} {κ₀ : ℂ}
    {r : ℝ} (hχs : tsupport χ ⊆ Metric.closedBall κ₀ r) (d e : Fin 2) (q : ℂ × (ℝ × ℝ))
    (hq : q.2 ∉ t4r4_K Nf κ₀ r z ε (tsupport ρ)) : p1bt8β Nf ρ z ε z' ε' χ d e q = 0 := by
  simp only [p1bt8β, t4r4_χa_supp hχs q hq, zero_mul]

end Coef

/-! ## 3. Disc blocks of the forms as sc-operators, and the family -/

section Ops

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (δ h0 hmono) in
/-- The projection to the disc block `t` of the forms. -/
def p1bt8Proj (t : Ix A) : ScOperator (fibreBlocks A δ h0 hmono) (Neck.Zs δ h0 hmono 2) where
  lvl _ := (ContinuousLinearMap.proj t).comp (ContinuousLinearMap.fst ℝ _ _)
  incl_comm _ _ := rfl

variable (δ h0 hmono) in
/-- The injection of the disc block `o` of the forms. -/
def p1bt8Inj (o : Ix A) : ScOperator (Neck.Zs δ h0 hmono 2) (fibreBlocks A δ h0 hmono) where
  lvl n := (ContinuousLinearMap.inl ℝ _ _).comp
    (ContinuousLinearMap.single ℝ (fun _ : Ix A => (Neck.Zs δ h0 hmono 2) n) o)
  incl_comm n x := by
    refine Prod.ext (funext fun o' => ?_) (funext fun jk => ?_)
    · change (Neck.Zs δ h0 hmono 2).incl n
          ((Pi.single o x : ∀ _ : Ix A, (Neck.Zs δ h0 hmono 2) (n + 1)) o') =
        (Pi.single o ((Neck.Zs δ h0 hmono 2).incl n x) : ∀ _ : Ix A, (Neck.Zs δ h0 hmono 2) n) o'
      by_cases h : o' = o
      · subst h; simp
      · simp [h]
    · change (Neck.Zs δ h0 hmono 2).incl n 0 = 0
      exact map_zero _

variable {K : Fin A.nd → Fin A.nd → Set (ℝ × ℝ)} (hK : ∀ i j, IsCompact (K i j))
  (hKs : ∀ i j, K i j ⊆ openStrip) (b : Ix A → Ix A → ℂ × (ℝ × ℝ) → ℝ)
  (Ψ : Fin A.nd → Fin A.nd → ℂ × (ℝ × ℝ) → ℝ × ℝ)

variable (A δ h0 hmono) in
/-- One term `ι_o ∘ rp255_core(b_{o,t}, Ψ_{o,t})(κ) ∘ π_t` on the forms. -/
def p1bt8G1 (ot : Ix A × Ix A) (κ : ℂ) :
    ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  (p1bt8Inj δ h0 hmono ot.1).comp
    ((rp255_core (hK ot.1.1 ot.2.1) (hKs ot.1.1 ot.2.1) 2 δ h0 hmono (b ot.1 ot.2)
      (Ψ ot.1.1 ot.2.1) κ).comp (p1bt8Proj δ h0 hmono ot.2))

variable (A δ h0 hmono) in
/-- **The family `κ ↦ ∑_{o,t} ι_o ∘ rp255_core(b_{o,t}, Ψ_{o,t})(κ) ∘ π_t` on the fibre
blocks** (the disc blocks; `0` on the neck blocks). -/
def p1bt8Fam (κ : ℂ) : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  t4r4_sumOp (Fintype.card (Ix A × Ix A)) fun k =>
    p1bt8G1 A δ h0 hmono hK hKs b Ψ ((Fintype.equivFin (Ix A × Ix A)).symm k) κ

lemma p1bt8Fam_apply (κ : ℂ) (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) (o : Ix A) :
    (p1bt8Fam A δ h0 hmono hK hKs b Ψ κ n v).1 o =
      ∑ t, rp255_core (hK o.1 t.1) (hKs o.1 t.1) 2 δ h0 hmono (b o t) (Ψ o.1 t.1) κ n
        (v.1 t) := by
  change p1bt8Proj δ h0 hmono o n (p1bt8Fam A δ h0 hmono hK hKs b Ψ κ n v) = _
  rw [p1bt8Fam, t4r4_sumOp_apply, map_sum, Equiv.sum_comp (Fintype.equivFin (Ix A × Ix A)).symm
    (fun ot => p1bt8Proj δ h0 hmono o n (p1bt8G1 A δ h0 hmono hK hKs b Ψ ot κ n v)),
    Fintype.sum_prod_type]
  have e : ∀ o' t, p1bt8Proj δ h0 hmono o n (p1bt8G1 A δ h0 hmono hK hKs b Ψ (o', t) κ n v) =
      (Pi.single o' (rp255_core (hK o'.1 t.1) (hKs o'.1 t.1) 2 δ h0 hmono (b o' t) (Ψ o'.1 t.1)
        κ n (v.1 t)) : ∀ _ : Ix A, (Neck.Zs δ h0 hmono 2) n) o := fun o' t => rfl
  simp only [e, Pi.single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- **The family is in the class `IsScFam n`** on `B` when every term satisfies the hypotheses
of Theorem 2.55 there. -/
theorem p1bt8Fam_isScFam {B : Set ℂ}
    (hyp : ∀ o t, rp255_Hyp (K o.1 t.1) B (b o t) (Ψ o.1 t.1)) (n : ℕ) :
    IsScFam n ℂ (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) B
      (p1bt8Fam A δ h0 hmono hK hKs b Ψ) :=
  t4r4_isScFam_sum n _ fun _ =>
    (rp255_isScFam (hK _ _) (hKs _ _) 2 δ h0 hmono n (hyp _ _)).sandwich _ _

end Ops


/-! ## 4. The pull-back of forms on representatives -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m}

/-- **The pull-back of a form by a diffeomorphism**: `(N^* ξ)(y) = ξ(N y) ∘ dN(y)` (the morphisms
of `W`, `pullbackForm`). -/
def p1bt8Pull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (ξ : Form E X) : Form E X :=
  fun y => (ξ (N y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y)

lemma p1bt8Pull_apply (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (ξ : Form E X) (y : X.S)
    (v : E2) : p1bt8Pull N ξ y v = ξ (N y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y v) := rfl

variable {q₀ : Q} {u : X.S → Q} (hu : ∀ x, u x = q₀)

include hu in
/-- At a constant map a form read in the chart at `z` is `ξ(y) ∘ T_{z → y}`. -/
lemma p1bt8_formAt_const (z : X.S) (ξ : Form E X) (y : X.S) (v : E2) :
    formAt u z ξ y v = ξ y (tangentCoordChange 𝓘(ℝ, E2) z y y v) := by
  simp only [formAt, ContinuousLinearMap.comp_apply, hu]
  exact tangentCoordChange_self (mem_extChartAt_source q₀)

variable (hT : ChartsOnto X) {Λ : Set ℂ} {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
  {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

variable (Nf) in
/-- **The coefficients of the pull-back by `N_κ` on the forms**: `mCoef · DG_{de}` on the
diagonal of the coordinates `k`. -/
def p1bt8Coef (A : SectionAtlas (E := E) X u) (ρ : Fin A.nd → X.S → ℝ) (Nκ : Diffeomorph
    𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (κ : ℂ) (o t : Ix A) (p : ℝ × ℝ) : ℝ :=
  if o.2.2 = t.2.2 then
    mCoef Nκ (ρ t.1) (A.center o.1) (A.ε o.1) (A.center t.1) (A.ε t.1) p *
      p1bt8C Nf (A.center o.1) (A.ε o.1) (A.center t.1) (κ, p) (EuclideanSpace.single o.2.1 1)
        t.2.1
  else 0

variable {A : SectionAtlas (E := E) X u}
  {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
  (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j))

include hu hT hNf hN hρ in
/-- **The pieces summed over the discs and directions: the representative of `N_κ^* ξ`.** -/
lemma p1bt8_piece_sum {κ : ℂ} (hκ : κ ∈ Λ) {ψ : Fin A.nd → Fin A.nd → ℝ × ℝ → ℝ × ℝ}
    (hψ : ∀ i j, ∀ p ∈ pieceK ((ρ j : X.S → ℝ) ∘ N κ) (A.center i) (A.ε i),
      ψ i j p = mtrans (N κ) (A.center i) (A.ε i) (A.center j) (A.ε j) p)
    (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E)) (ξ : Form E X) (p : ℝ × ℝ) :
    ∑ t : Ix A, p1bt8Coef Nf A (fun j => ρ j) (N κ) κ (i, d, k) t p *
        formDiscRep A t.1 t.2.1 t.2.2 ξ (ψ i t.1 p) =
      formDiscRep A i d k (p1bt8Pull (N κ) ξ) p := by
  set y := X.discPt (A.center i) (A.ε i) p with hy
  rw [Fintype.sum_prod_type]
  have hj : ∀ j : Fin A.nd, ∑ s : Fin 2 × Fin (Module.finrank ℝ E),
      p1bt8Coef Nf A (fun j => ρ j) (N κ) κ (i, d, k) (j, s) p *
        formDiscRep A j s.1 s.2 ξ (ψ i j p) =
      ρ j (N κ y) * formDiscRep A i d k (p1bt8Pull (N κ) ξ) p := by
    intro j
    rw [Fintype.sum_prod_type]
    have hE : ∀ e : Fin 2, ∑ l : Fin (Module.finrank ℝ E),
        p1bt8Coef Nf A (fun j => ρ j) (N κ) κ (i, d, k) (j, e, l) p *
          formDiscRep A j e l ξ (ψ i j p) =
        mCoef (N κ) (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) p *
          p1bt8C Nf (A.center i) (A.ε i) (A.center j) (κ, p) (EuclideanSpace.single d 1) e *
            formDiscRep A j e k ξ (ψ i j p) := by
      intro e
      have e' : ∀ l, p1bt8Coef Nf A (fun j => ρ j) (N κ) κ (i, d, k) (j, e, l) p *
          formDiscRep A j e l ξ (ψ i j p) = if k = l then
            mCoef (N κ) (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) p *
              p1bt8C Nf (A.center i) (A.ε i) (A.center j) (κ, p) (EuclideanSpace.single d 1) e *
                formDiscRep A j e k ξ (ψ i j p) else 0 := by
        intro l
        by_cases h : k = l
        · subst h; simp [p1bt8Coef]
        · simp [p1bt8Coef, h]
      rw [Finset.sum_congr rfl fun l _ => e' l, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl fun e _ => hE e]
    by_cases hp : p ∈ pieceK ((ρ j : X.S → ℝ) ∘ N κ) (A.center i) (A.ε i)
    · have hpD := pieceK_sub_mPieceDom (hρ j) hp
      have hne := (discCut_pos (mPieceDom_sub hpD).2).ne'
      have hy' : X.discPt (A.center j) (A.ε j)
          (mtrans (N κ) (A.center i) (A.ε i) (A.center j) (A.ε j) p) = N κ y :=
        discPt_mtrans (A.ε_pos j).ne' (mPieceDom_sub hpD).1
      have hNy : N κ y ∈ (extChartAt 𝓘(ℝ, E2) (A.center j)).source := (mPieceDom_sub hpD).1
      set w := p1bt8C Nf (A.center i) (A.ε i) (A.center j) (κ, p) (EuclideanSpace.single d 1)
      have hw : w = tangentCoordChange 𝓘(ℝ, E2) (N κ y) (A.center j) (N κ y)
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N κ) y
            (tangentCoordChange 𝓘(ℝ, E2) (A.center i) y y (EuclideanSpace.single d 1))) :=
        (p1bt8_tcc_mfderiv hT hNf hN (q := (κ, p)) hκ hNy _).symm
      set L : E2 →L[ℝ] ℝ := (crd k).toContinuousLinearMap.comp ((ξ (N κ y)).comp
        (tangentCoordChange 𝓘(ℝ, E2) (A.center j) (N κ y) (N κ y)))
      have e2 : ∀ e : Fin 2, mCoef (N κ) (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) p *
          w e * formDiscRep A j e k ξ (ψ i j p) =
          discCut p * ρ j (N κ y) * (w e * L (EuclideanSpace.single e 1)) := by
        intro e
        rw [hψ i j p hp, formDiscRep, hy', p1bt8_formAt_const hu, mCoef]
        simp only [L, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
        field_simp
        try ring
      rw [Finset.sum_congr rfl fun e _ => e2 e, ← Finset.mul_sum, sum_fin2_coord w L]
      simp only [L, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
      have hcc : ∀ v : E2, tangentCoordChange 𝓘(ℝ, E2) (A.center j) (N κ y) (N κ y)
          (tangentCoordChange 𝓘(ℝ, E2) (N κ y) (A.center j) (N κ y) v) = v := fun v => by
        rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hNy⟩, mem_extChartAt_source _⟩,
          tangentCoordChange_self (mem_extChartAt_source _)]
      rw [hw]
      erw [hcc]
      rw [formDiscRep, p1bt8_formAt_const hu, p1bt8Pull_apply, ← hy]
      ring
    · have h0 : mCoef (N κ) (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) p = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_mCoef_sub hT _ _ _ _ _ h)
      have h1 : discCut p * ρ j (N κ y) = 0 := piece_zero hp
      simp only [h0, zero_mul, Finset.sum_const_zero]
      rw [formDiscRep, ← mul_assoc, mul_comm (ρ j (N κ y)), h1, zero_mul]
  rw [Finset.sum_congr rfl fun j _ => hj j, ← Finset.sum_mul]
  have h := ρ.sum_eq_one (x := N κ y) (mem_univ _)
  rw [finsum_eq_sum_of_fintype] at h
  rw [h, one_mul]

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {K : Fin A.nd → Fin A.nd → Set (ℝ × ℝ)} {hK : ∀ i j, IsCompact (K i j)}
  {hKs : ∀ i j, K i j ⊆ openStrip} {b : Ix A → Ix A → ℂ × (ℝ × ℝ) → ℝ}
  {Ψ : Fin A.nd → Fin A.nd → ℂ × (ℝ × ℝ) → ℝ × ℝ}

include hu hT hNf hN hρ in
/-- **At a parameter where `b(κ, ·)` is `p1bt8Coef` and `Ψ(κ, ·)` the transition on the pieces,
the family maps the representatives of `ξ` to those of `N_κ^* ξ`.** -/
theorem p1bt8Fam_isFormRep (hnn : IsEmpty (Fin A.nn)) {κ : ℂ} (hκ : κ ∈ Λ)
    (hb : ∀ o t, ContDiff ℝ ∞ (fun x => b o t (κ, x)) ∧
      tsupport (fun x => b o t (κ, x)) ⊆ K o.1 t.1)
    (hcond : ∀ o t : Ix A, rp255_Cond (K o.1 t.1) fun x => Ψ o.1 t.1 (κ, x))
    (hbeq : ∀ o t, (fun x => b o t (κ, x)) = p1bt8Coef Nf A (fun j => ρ j) (N κ) κ o t)
    (hψ : ∀ i j, ∀ p ∈ pieceK ((ρ j : X.S → ℝ) ∘ N κ) (A.center i) (A.ε i),
      Ψ i j (κ, p) = mtrans (N κ) (A.center i) (A.ε i) (A.center j) (A.ε j) p)
    {ξ : Form E X} {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (A := A) (p1bt8Pull (N κ) ξ) (p1bt8Fam A δ h0 hmono hK hKs b Ψ κ 0 v) := by
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  have hd := Neck.δ_nonneg δ h0 hmono 0
  have hval : (H.val (fDiscBlock (p1bt8Fam A δ h0 hmono hK hKs b Ψ κ 0 v) i d k) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ t, (valCLM (2 + 0) hd
        (rp255_core (hK i t.1) (hKs i t.1) 2 δ h0 hmono (b (i, d, k) t) (Ψ i t.1) κ 0 (v.1 t)) :
          ℝ × ℝ → ℝ) x := by
    have e : valCLM (2 + 0) hd ((p1bt8Fam A δ h0 hmono hK hKs b Ψ κ 0 v).1 (i, d, k)) =
        ∑ t, valCLM (2 + 0) hd (rp255_core (hK i t.1) (hKs i t.1) 2 δ h0 hmono (b (i, d, k) t)
          (Ψ i t.1) κ 0 (v.1 t)) := by
      rw [p1bt8Fam_apply]
      exact map_sum (valCLM (2 + 0) hd) _ _
    change (valCLM (2 + 0) hd ((p1bt8Fam A δ h0 hmono hK hKs b Ψ κ 0 v).1 (i, d, k)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [e]
    exact Lp.coeFn_fun_finsetSum _ _
  have h2 : ∀ t : Ix A, (valCLM (2 + 0) hd
      (rp255_core (hK i t.1) (hKs i t.1) 2 δ h0 hmono (b (i, d, k) t) (Ψ i t.1) κ 0 (v.1 t)) :
        ℝ × ℝ → ℝ) =ᵐ[cyl]
          fun x => b (i, d, k) t (κ, x) * valCLM (2 + 0) hd (v.1 t) (Ψ i t.1 (κ, x)) :=
    fun t => rp255_coeFn_opH (hK i t.1) (hKs i t.1) (K := K i t.1)
      ⟨hb (i, d, k) t, hcond (i, d, k) t⟩
      hd hd (v.1 t)
  have h3 : ∀ t : Ix A,
      (fun x => b (i, d, k) t (κ, x) * valCLM (2 + 0) hd (v.1 t) (Ψ i t.1 (κ, x)))
      =ᵐ[cyl] fun x => b (i, d, k) t (κ, x) *
        formDiscRep A t.1 t.2.1 t.2.2 ξ (Ψ i t.1 (κ, x)) :=
    fun t => ChartChange.comp_congr (D := rp255_cc (hK i t.1) (hKs i t.1) (hcond (i, d, k) t))
      (hb (i, d, k) t).2 (hv.1 t.1 t.2.1 t.2.2)
  filter_upwards [hval, ae_all_iff.2 h2, ae_all_iff.2 h3] with x hx1 hx2 hx3
  rw [hx1]
  rw [← p1bt8_piece_sum hu hT hNf hN hρ hκ (ψ := fun i j x => Ψ i j (κ, x)) hψ i d k ξ x]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hx2 t, hx3 t, ← hbeq (i, d, k) t]

end Rep


/-! ## 5. The family near `κ₀` -/

section Exists

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) (hT : ChartsOnto X) {q₀ : Q}
  {u : X.S → Q} (hu : ∀ x, u x = q₀)
variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
  {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

/-- **The data of the family near `κ₀`**: the compact sets `K`, the coefficients `b` and the
transitions `Ψ` of `p1bt8Fam`, with the hypotheses of Theorem 2.55 on `B` and, at every
`κ ∈ B`, the identities which make `p1bt8Fam` the pull-back by `N_κ` on representatives. -/
structure P1Bt8Data (A : SectionAtlas (E := E) X u) (ρ : SmoothPartitionOfUnity (Fin A.nd)
    𝓘(ℝ, E2) X.S univ) (B : Set ℂ) where
  K : Fin A.nd → Fin A.nd → Set (ℝ × ℝ)
  hK : ∀ i j, IsCompact (K i j)
  hKs : ∀ i j, K i j ⊆ openStrip
  b : Ix A → Ix A → ℂ × (ℝ × ℝ) → ℝ
  Ψ : Fin A.nd → Fin A.nd → ℂ × (ℝ × ℝ) → ℝ × ℝ
  hyp : ∀ o t, rp255_Hyp (K o.1 t.1) B (b o t) (Ψ o.1 t.1)
  diag : ∀ o t q, o.2.2 ≠ t.2.2 → b o t q = 0
  kInd : ∀ i d k j e k' q, b (i, d, k) (j, e, k) q = b (i, d, k') (j, e, k') q
  beq : ∀ κ ∈ B, ∀ o t, (fun x => b o t (κ, x)) = p1bt8Coef Nf A (fun j => ρ j) (N κ) κ o t
  ψeq : ∀ κ ∈ B, ∀ i j, ∀ p ∈ pieceK ((ρ j : X.S → ℝ) ∘ N κ) (A.center i) (A.ε i),
    Ψ i j (κ, p) = mtrans (N κ) (A.center i) (A.ε i) (A.center j) (A.ε j) p

include hT hΛ hNf hN in
/-- **The data exist near every `κ₀ ∈ Λ`** (as in `t4r4_exists_blockFam`, with the derivative
factor in the coefficients). -/
theorem p1bt8_exists_data (A : SectionAtlas (E := E) X u)
    {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
    (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j)) {κ₀ : ℂ} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧ Nonempty (P1Bt8Data (Nf := Nf) (N := N) A ρ B) := by
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  obtain ⟨r, hr, hrΛ, htube⟩ := t4r4_tube hT hΛ hNf A.center A.ε
    (fun j => tsupport (ρ j : X.S → ℝ)) (fun j => discSet (A.center j) (A.ε j))
    (fun _ => isClosed_tsupport _) (fun _ => isOpen_discSet _ _) hρ' hκ₀
  set K : Fin A.nd → Fin A.nd → Set (ℝ × ℝ) := fun i j =>
    t4r4_K Nf κ₀ r (A.center i) (A.ε i) (tsupport (ρ j : X.S → ℝ)) with hKdef
  have hK : ∀ i j, IsCompact (K i j) := fun i j =>
    t4r4_isCompact_K hT hNf hrΛ _ _ (isClosed_tsupport _)
  have hKs : ∀ i j, K i j ⊆ openStrip := fun i j => t4r4_K_sub.trans closedDisc_sub
  have hC : ∀ i j, IsCompact (Metric.closedBall κ₀ r ×ˢ K i j) := fun i j =>
    (isCompact_closedBall κ₀ r).prod (hK i j)
  have hCU : ∀ i j, Metric.closedBall κ₀ r ×ˢ K i j ⊆
      t4r4_U' Λ Nf (A.center i) (A.ε i) (A.center j) (A.ε j) := fun i j q hq =>
    ⟨⟨hrΛ hq.1, mem_univ _⟩, t4r4_K_tube (htube i j) hq.1 hq.2⟩
  choose Ψ hΨ O hO hCO hOU hΨO using fun i j =>
    t4r4_exists_Ψ hT hΛ hNf (A.center i) (A.ε i) (A.center j) (A.ε j) (hC i j) (hCU i j)
  let χ : ContDiffBump κ₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχ : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contDiff
  have hχs : tsupport (χ : ℂ → ℝ) ⊆ Metric.closedBall κ₀ r := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_closedBall (by change r / 2 ≤ r; linarith)
  have hχ1 : ∀ κ ∈ Metric.ball κ₀ (r / 4), χ κ = 1 := fun κ hκ =>
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hκ)
  set B := Metric.ball κ₀ (r / 4) with hBdef
  have hBr : B ⊆ Metric.closedBall κ₀ r :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  set b : Ix A → Ix A → ℂ × (ℝ × ℝ) → ℝ := fun o t q => if o.2.2 = t.2.2 then
    p1bt8β Nf (ρ t.1) (A.center o.1) (A.ε o.1) (A.center t.1) (A.ε t.1) χ o.2.1 t.2.1 q else 0
    with hbdef
  have hyp : ∀ o t, rp255_Hyp (K o.1 t.1) B (b o t) (Ψ o.1 t.1) := fun o t =>
    { isOpen := Metric.isOpen_ball
      smooth_b := by
        by_cases h : o.2.2 = t.2.2
        · have e : b o t = p1bt8β Nf (ρ t.1) (A.center o.1) (A.ε o.1) (A.center t.1) (A.ε t.1)
              χ o.2.1 t.2.1 := funext fun q => by simp only [hbdef, if_pos h]
          rw [e]
          exact p1bt8_contDiff_β hT hΛ hNf hχ hχs hrΛ (htube o.1 t.1) _ _
        · have e : b o t = fun _ => 0 := funext fun q => by simp only [hbdef, if_neg h]
          rw [e]
          exact contDiff_const
      supp_b := fun q hq => by
        simp only [hbdef]
        split_ifs
        · exact p1bt8_β_supp hχs _ _ q hq
        · rfl
      smooth_Ψ := hΨ o.1 t.1
      cond := fun κ hκ => t4r4_cond hT hN (A.ε_pos _).ne' (A.ε_pos _).ne' (hΨ _ _) (hO _ _)
        (hOU _ _) (hΨO _ _) fun p hp => hCO _ _ ⟨hBr hκ, hp⟩ }
  refine ⟨B, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), hBr.trans hrΛ,
    ⟨{ K := K
       hK := hK
       hKs := hKs
       b := b
       Ψ := Ψ
       hyp := hyp
       diag := fun o t q h => by simp only [hbdef, if_neg h]
       kInd := fun i d k j e k' q => by simp only [hbdef, if_pos rfl]
       beq := fun κ hκ o t => ?_
       ψeq := fun κ hκ i j p hp => ?_ }⟩⟩
  · have hκΛ : κ ∈ Λ := hrΛ (hBr hκ)
    funext x
    simp only [hbdef, p1bt8Coef, p1bt8β]
    split_ifs
    · rw [congrFun (t4r4_χa_eq hN hκΛ (hχ1 κ hκ)) x]
    · rfl
  · have hκΛ : κ ∈ Λ := hrΛ (hBr hκ)
    have hsub : pieceK ((ρ j : X.S → ℝ) ∘ N κ) (A.center i) (A.ε i) ⊆ K i j := fun p hp => by
      have h2 := hp.2
      rw [mem_preimage, tsupport_comp_N] at h2
      refine t4r4_mem_K (hBr hκ) hp.1 ?_
      change Nf (κ, X.discPt (A.center i) (A.ε i) p) ∈ _
      rw [← hN κ hκΛ]
      exact h2
    rw [hΨO i j _ (hCO i j ⟨hBr hκ, hsub hp⟩), t4r4_mt_eq hN hκΛ]

variable {A : SectionAtlas (E := E) X u} {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {B : Set ℂ}

variable (δ h0 hmono) in
/-- **The family of the data** on the fibre blocks. -/
def P1Bt8Data.fam (D : P1Bt8Data (Nf := Nf) (N := N) A ρ B) (κ : ℂ) :
    ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  p1bt8Fam A δ h0 hmono D.hK D.hKs D.b D.Ψ κ

/-- **The family of the data is in the class `IsScFam n`** on `B`, for every `n`. -/
theorem P1Bt8Data.isScFam (D : P1Bt8Data (Nf := Nf) (N := N) A ρ B) (n : ℕ) :
    IsScFam n ℂ (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) B (D.fam δ h0 hmono) :=
  p1bt8Fam_isScFam D.hK D.hKs D.b D.Ψ D.hyp n

include hX hT hu hNf hN in
/-- **The family of the data is the pull-back by `N_κ` on representatives**, `κ ∈ B ⊆ Λ`. -/
theorem P1Bt8Data.isFormRep (D : P1Bt8Data (Nf := Nf) (N := N) A ρ B) (hBΛ : B ⊆ Λ)
    (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j)) {κ : ℂ} (hκ : κ ∈ B)
    {ξ : Form E X} {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (A := A) (p1bt8Pull (N κ) ξ) (D.fam δ h0 hmono κ 0 v) :=
  p1bt8Fam_isFormRep hu hT hNf hN hρ (isEmpty_neck_of_nodes_empty hX A) (hBΛ hκ)
    (fun o t => ⟨rp255_contDiff_slice (D.hyp o t).smooth_b κ,
      rp255_tsupport_slice (D.hK _ _).isClosed (D.hyp o t).supp_b κ⟩)
    (fun o t => (D.hyp o t).cond κ hκ)
    (D.beq κ hκ) (D.ψeq κ hκ) hv

end Exists


/-! ## 6. Linear maps on the values: the complex structure -/

section Mul

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The matrix entry `e_k*(L e_l)` of a linear map of `E` in the basis `Module.finBasis ℝ E`. -/
def p1bt8c (L : E →L[ℝ] E) (k l : Fin (Module.finrank ℝ E)) : ℝ :=
  crd k (L (Module.finBasis ℝ E l))

variable (A δ h0 hmono) in
/-- `L` on the disc blocks of one level. -/
def p1bt8MulD (L : E →L[ℝ] E) (n : ℕ) :
    (∀ _ : Ix A, (Neck.Zs δ h0 hmono 2) n) →L[ℝ] (∀ _ : Ix A, (Neck.Zs δ h0 hmono 2) n) :=
  ContinuousLinearMap.pi fun o : Ix A => ∑ l, p1bt8c L o.2.2 l •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ix A => (Neck.Zs δ h0 hmono 2) n)
      (o.1, o.2.1, l)

lemma p1bt8MulD_apply (L : E →L[ℝ] E) (n : ℕ) (w : ∀ _ : Ix A, (Neck.Zs δ h0 hmono 2) n)
    (o : Ix A) : p1bt8MulD A δ h0 hmono L n w o = ∑ l, p1bt8c L o.2.2 l • w (o.1, o.2.1, l) := by
  simp [p1bt8MulD, ContinuousLinearMap.sum_apply]

variable (A δ h0 hmono) in
/-- `L` on the neck blocks of one level. -/
def p1bt8MulN (L : E →L[ℝ] E) (n : ℕ) :
    (∀ _ : Fin A.nn × Fin (Module.finrank ℝ E), (Neck.Zs δ h0 hmono 2) n) →L[ℝ]
      (∀ _ : Fin A.nn × Fin (Module.finrank ℝ E), (Neck.Zs δ h0 hmono 2) n) :=
  ContinuousLinearMap.pi fun jk : Fin A.nn × Fin (Module.finrank ℝ E) => ∑ l,
    p1bt8c L jk.2 l • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => (Neck.Zs δ h0 hmono 2) n) (jk.1, l)

lemma p1bt8MulN_apply (L : E →L[ℝ] E) (n : ℕ)
    (w : ∀ _ : Fin A.nn × Fin (Module.finrank ℝ E), (Neck.Zs δ h0 hmono 2) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    p1bt8MulN A δ h0 hmono L n w jk = ∑ l, p1bt8c L jk.2 l • w (jk.1, l) := by
  simp [p1bt8MulN, ContinuousLinearMap.sum_apply]

variable (A δ h0 hmono) in
/-- **A linear map `L` of `E` acting on the values of the forms**, on the fibre blocks:
`(L v)_{·,k} = ∑_l e_k*(L e_l) v_{·,l}` on the disc and the neck blocks.  For `L = J` (`J² = -1`)
it is the complex structure of the fibre. -/
def p1bt8Mul (L : E →L[ℝ] E) : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono)
    where
  lvl n := (p1bt8MulD A δ h0 hmono L n).prodMap (p1bt8MulN A δ h0 hmono L n)
  incl_comm n x := by
    refine Prod.ext (funext fun o => ?_) (funext fun jk => ?_)
    · change (Neck.Zs δ h0 hmono 2).incl n (p1bt8MulD A δ h0 hmono L (n + 1) x.1 o) =
        p1bt8MulD A δ h0 hmono L n (fun o' => (Neck.Zs δ h0 hmono 2).incl n (x.1 o')) o
      erw [p1bt8MulD_apply, p1bt8MulD_apply, map_sum]
      simp only [map_smul]
    · change (Neck.Zs δ h0 hmono 2).incl n (p1bt8MulN A δ h0 hmono L (n + 1) x.2 jk) =
        p1bt8MulN A δ h0 hmono L n (fun o' => (Neck.Zs δ h0 hmono 2).incl n (x.2 o')) jk
      erw [p1bt8MulN_apply, p1bt8MulN_apply, map_sum]
      simp only [map_smul]

lemma p1bt8Mul_fst (L : E →L[ℝ] E) (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) (o : Ix A) :
    (p1bt8Mul A δ h0 hmono L n v).1 o = ∑ l, p1bt8c L o.2.2 l • v.1 (o.1, o.2.1, l) :=
  p1bt8MulD_apply L n v.1 o

lemma p1bt8Mul_snd (L : E →L[ℝ] E) (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (p1bt8Mul A δ h0 hmono L n v).2 jk = ∑ l, p1bt8c L jk.2 l • v.2 (jk.1, l) :=
  p1bt8MulN_apply L n v.2 jk

variable {q₀ : Q} (hu : ∀ x, u x = q₀)

include hu in
/-- **`p1bt8Mul L` represents `ξ ↦ L ∘ ξ`** at a constant map, on a surface without nodes. -/
theorem p1bt8Mul_isFormRep (hnn : IsEmpty (Fin A.nn)) (L : E →L[ℝ] E) {ξ : Form E X}
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (A := A) (fun y => L.comp (ξ y)) (p1bt8Mul A δ h0 hmono L 0 v) := by
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  have hd := Neck.δ_nonneg δ h0 hmono 0
  have e : valCLM (2 + 0) hd ((p1bt8Mul A δ h0 hmono L 0 v).1 (i, d, k)) =
      ∑ l, p1bt8c L k l • valCLM (2 + 0) hd (v.1 (i, d, l)) := by
    rw [p1bt8Mul_fst]
    change valCLM (2 + 0) hd (∑ l, p1bt8c L k l • v.1 (i, d, l)) = _
    erw [map_sum]
    exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
  change (valCLM (2 + 0) hd ((p1bt8Mul A δ h0 hmono L 0 v).1 (i, d, k)) : ℝ × ℝ → ℝ)
    =ᵐ[cyl] _
  rw [e]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun l => p1bt8c L k l • valCLM (2 + 0) hd (v.1 (i, d, l))),
    ae_all_iff.2 fun l => Lp.coeFn_smul (p1bt8c L k l) (valCLM (2 + 0) hd (v.1 (i, d, l))),
    ae_all_iff.2 fun l => hv.1 i d l] with x h1 h2 h3
  have h3' : ∀ l, (valCLM (2 + 0) hd (v.1 (i, d, l)) : ℝ × ℝ → ℝ) x =
      formDiscRep A i d l ξ x := fun l => h3 l
  rw [h1, Finset.sum_congr rfl fun l _ => h2 l]
  simp only [Pi.smul_apply, smul_eq_mul, h3']
  simp only [formDiscRep, p1bt8_formAt_const hu, ContinuousLinearMap.comp_apply, p1bt8c]
  rw [← sum_crd_basis L k]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

variable {K : Fin A.nd → Fin A.nd → Set (ℝ × ℝ)} (hK : ∀ i j, IsCompact (K i j))
  (hKs : ∀ i j, K i j ⊆ openStrip)

omit hu in
lemma p1bt8_core_zero {b : ℂ × (ℝ × ℝ) → ℝ} {ψ : ℂ × (ℝ × ℝ) → ℝ × ℝ} {κ : ℂ} {i j : Fin A.nd}
    (hb : ∀ x, b (κ, x) = 0) (n : ℕ) (x : (Neck.Zs δ h0 hmono 2) n) :
    rp255_core (hK i j) (hKs i j) 2 δ h0 hmono b ψ κ n x = 0 := by
  rw [rp255_core, rp255_opSc_apply]
  by_cases h : rp255_Ok (K := K i j) (fun x => b (κ, x)) (fun x => ψ (κ, x))
  · refine H_ext_ae ?_
    filter_upwards [rp255_coeFn_opH (hK i j) (hKs i j) h (Neck.δ_nonneg δ h0 hmono n)
      (Neck.δ_nonneg δ h0 hmono n) x, val_zero_ae (k := 2 + n)
        (hd := Neck.δ_nonneg δ h0 hmono n)] with p h1 h2
    change _ = (H.val (0 : H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) : ℝ × ℝ → ℝ) p
    rw [h2]
    exact h1.trans (by simp [hb])
  · rw [rp255_opH_not (hK i j) (hKs i j) h]; rfl

variable (b : Ix A → Ix A → ℂ × (ℝ × ℝ) → ℝ) (Ψ : Fin A.nd → Fin A.nd → ℂ × (ℝ × ℝ) → ℝ × ℝ)

omit hu in
lemma p1bt8Fam_snd (κ : ℂ) (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (p1bt8Fam A δ h0 hmono hK hKs b Ψ κ n v).2 = 0 := by
  rw [p1bt8Fam, t4r4_sumOp_apply]
  erw [Prod.snd_sum]
  exact Finset.sum_eq_zero fun _ _ => rfl

omit hu in
/-- **The family commutes with every linear map `L` on the values** when its coefficients are
diagonal in the coordinates `k` and do not depend on `k`; in particular with the complex
structure `J`. -/
theorem p1bt8Fam_mul (hdiag : ∀ o t q, o.2.2 ≠ t.2.2 → b o t q = 0)
    (hkInd : ∀ i d k j e k' q, b (i, d, k) (j, e, k) q = b (i, d, k') (j, e, k') q)
    (L : E →L[ℝ] E) (κ : ℂ) (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    p1bt8Fam A δ h0 hmono hK hKs b Ψ κ n (p1bt8Mul A δ h0 hmono L n v) =
      p1bt8Mul A δ h0 hmono L n (p1bt8Fam A δ h0 hmono hK hKs b Ψ κ n v) := by
  have hz : ∀ (o t : Ix A), o.2.2 ≠ t.2.2 → ∀ w,
      rp255_core (hK o.1 t.1) (hKs o.1 t.1) 2 δ h0 hmono (b o t) (Ψ o.1 t.1) κ n w = 0 :=
    fun o t h w => p1bt8_core_zero hK hKs (fun x => hdiag o t (κ, x) h) n w
  refine Prod.ext (funext fun o => ?_) ?_
  · obtain ⟨i, d, k⟩ := o
    rw [p1bt8Fam_apply, p1bt8Mul_fst]
    simp only [p1bt8Fam_apply, p1bt8Mul_fst, map_sum, map_smul]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have hL : ∀ j e, ∑ k' : Fin (Module.finrank ℝ E), ∑ l, p1bt8c L k' l •
        rp255_core (hK i j) (hKs i j) 2 δ h0 hmono (b (i, d, k) (j, e, k')) (Ψ i j) κ n
          (v.1 (j, e, l)) = ∑ l, p1bt8c L k l •
        rp255_core (hK i j) (hKs i j) 2 δ h0 hmono (b (i, d, k) (j, e, k)) (Ψ i j) κ n
          (v.1 (j, e, l)) := fun j e =>
      Finset.sum_eq_single k (fun k' _ hk' => Finset.sum_eq_zero fun l _ => by
        rw [hz (i, d, k) (j, e, k') (Ne.symm hk'), smul_zero]) (by simp)
    have hR : ∀ l j e, ∑ k' : Fin (Module.finrank ℝ E),
        rp255_core (hK i j) (hKs i j) 2 δ h0 hmono (b (i, d, l) (j, e, k')) (Ψ i j) κ n
          (v.1 (j, e, k')) =
        rp255_core (hK i j) (hKs i j) 2 δ h0 hmono (b (i, d, k) (j, e, k)) (Ψ i j) κ n
          (v.1 (j, e, l)) := fun l j e => by
      rw [Finset.sum_eq_single l (fun k' _ hk' => hz (i, d, l) (j, e, k') (Ne.symm hk') _)
        (by simp)]
      have : b (i, d, l) (j, e, l) = b (i, d, k) (j, e, k) :=
        funext fun q => hkInd i d l j e k q
      rw [this]
    simp only [hL, hR, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  · rw [p1bt8Fam_snd]
    funext jk
    rw [p1bt8Mul_snd, p1bt8Fam_snd]
    exact (Finset.sum_eq_zero fun l _ => smul_zero _).symm

end Mul


/-! ## 7. The main statement -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) (hT : ChartsOnto X) {q₀ : Q}
  {u : X.S → Q} (hu : ∀ x, u x = q₀)
variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
  {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))
variable {A : SectionAtlas (E := E) X u} {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {B : Set ℂ}

/-- **The family of the data commutes with every linear map `L` on the values** (with the
complex structure `J` in particular). -/
theorem P1Bt8Data.fam_mul (D : P1Bt8Data (Nf := Nf) (N := N) A ρ B) (L : E →L[ℝ] E) (κ : ℂ)
    (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    D.fam δ h0 hmono κ n (p1bt8Mul A δ h0 hmono L n v) =
      p1bt8Mul A δ h0 hmono L n (D.fam δ h0 hmono κ n v) :=
  p1bt8Fam_mul D.hK D.hKs D.b D.Ψ D.diag D.kInd L κ n v

include hX hT hu hΛ hNf hN in
/-- **The forms analogue of Theorem 2.55 for a smooth family of diffeomorphisms**: near every
`κ₀ ∈ Λ` a family of sc-operators of the fibre blocks in the class `IsScFam n` for every `n`,
mapping the representatives of `ξ` to those of `N_κ^* ξ = ξ(N_κ ·) ∘ dN_κ`, and commuting with
every linear map `L` of `E` on the values (`p1bt8Mul`, which represents `ξ ↦ L ∘ ξ`). -/
theorem p1bt8_exists_formFam (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) {κ₀ : ℂ} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ F : ℂ → ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono),
        (∀ n, IsScFam n ℂ (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) B F) ∧
        (∀ κ ∈ B, ∀ (ξ : Form E X) (v : (fibreBlocks A δ h0 hmono) 0), IsFormRep ξ v →
          IsFormRep (A := A) (p1bt8Pull (N κ) ξ) (F κ 0 v)) ∧
        ∀ (L : E →L[ℝ] E) κ n (v : (fibreBlocks A δ h0 hmono) n),
          F κ n (p1bt8Mul A δ h0 hmono L n v) = p1bt8Mul A δ h0 hmono L n (F κ n v) := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  obtain ⟨B, hBo, hκB, hBΛ, ⟨D⟩⟩ := p1bt8_exists_data hT hΛ hNf hN A hρ hκ₀
  exact ⟨B, hBo, hκB, hBΛ, D.fam δ h0 hmono, fun n => D.isScFam n,
    fun κ hκ ξ v hv => D.isFormRep hX hT hu hNf hN hBΛ hρ hκ hv,
    fun L κ n v => D.fam_mul L κ n v⟩

end Main


/-! ## 8. The families of the chart `N_s`: `Θ_a` and `M_{W(a)}` on the forms -/

section NChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}

/-- **The pull-back of forms by `Θ_a`** (`p1nsTh`, the identification of the chart map of
`N_s`) on the fibre blocks of a constant atlas of `sphere3`, near every `a₀` with
`0 < |a₀| < 1/2`: `IsScFam n` for every `n`, `ξ ↦ Θ_a^* ξ` on representatives, commuting with
the linear maps on the values. -/
theorem p1bt8_exists_thFam (s : Fin 3) (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
    (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ F : ℂ → ScOperator (fibreBlocks As δs h0s hmonos) (fibreBlocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (fibreBlocks As δs h0s hmonos) (fibreBlocks As δs h0s hmonos) B F) ∧
        (∀ a ∈ B, ∀ (ξ : Form E sphere3) (v : (fibreBlocks As δs h0s hmonos) 0),
          IsFormRep ξ v → IsFormRep (A := As) (p1bt8Pull (p1nsTh s a) ξ) (F a 0 v)) ∧
        ∀ (L : E →L[ℝ] E) a n (v : (fibreBlocks As δs h0s hmonos) n),
          F a n (p1bt8Mul As δs h0s hmonos L n v) = p1bt8Mul As δs h0s hmonos L n (F a n v) :=
  p1bt8_exists_formFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := p1nsThf s) (N := p1nsTh s)
    (fun _ hκ y => contMDiffAt_p1nsThf s hκ y) (fun _ hκ y => p1nsTh_eq_f s hκ y) As δs h0s
    hmonos ha₀

/-- **The pull-back of forms by `M_{W(a)}`** on the fibre blocks of a constant atlas of
`sphere3`, near every `a₀` with `0 < |a₀| < 1/2`. -/
theorem p1bt8_exists_mwFam (s : Fin 3) (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
    (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ F : ℂ → ScOperator (fibreBlocks As δs h0s hmonos) (fibreBlocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (fibreBlocks As δs h0s hmonos) (fibreBlocks As δs h0s hmonos) B F) ∧
        (∀ a ∈ B, ∀ (ξ : Form E sphere3) (v : (fibreBlocks As δs h0s hmonos) 0),
          IsFormRep ξ v → IsFormRep (A := As) (p1bt8Pull (p1nsMW s a) ξ) (F a 0 v)) ∧
        ∀ (L : E →L[ℝ] E) a n (v : (fibreBlocks As δs h0s hmonos) n),
          F a n (p1bt8Mul As δs h0s hmonos L n v) = p1bt8Mul As δs h0s hmonos L n (F a n v) :=
  p1bt8_exists_formFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := fun q : ℂ × S2 => p1Mob (p1nsW s q.1) q.2) (N := p1nsMW s)
    (fun _ hκ y => contMDiffAt_p1nsMob s hκ y) (fun _ _ _ => rfl) As δs h0s hmonos ha₀

end NChart

end GWMemoir
