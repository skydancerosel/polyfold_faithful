import GWMemoir.P1OrSm2Pt
import GWMemoir.TorusOrientModel

/-!
# The chart changes of `Conf₃(S²)` and the orientation `p1OrMz` read in a given chart

HWZ, Memoirs AMS 248 no. 1179, Theorem 1.12 (p. 9); 2021 book, Definition 6.6.16 (p. 225),
Theorem 6.6.17 and the remarks after it (p. 275), for `Z_{0,3}(ℙ¹, [ℙ¹])`, smooth chart `O_sm`.

`p1OrMz p ∈ Or_{(p,0)}^f` (`GWMemoir.P1OrSm2Pt`) is defined through the chart `p1OrC p` centred
at `p`.  Here it is read in the chart `C₀ = p1OrC p₀` of a given point `p₀`.

* `p1o3Chart p`: the chart of `Conf₃(S²)` at `p`; `p1o3_mem_source_iff`, `p1o3_tri_apply`,
  `p1o3_symm_pt`: it is the product of the charts `chartAt (pᵢ)` of `S²`.
* **`p1o3_hasFDerivAt_trans`**: the chart change from `p` to `p₀` has derivative
  `p1o3D p₀ p = ⊕ᵢ tangentCoordChange (pᵢ) (p₀ᵢ) (pᵢ)` at `p`; **`p1o3_baseDeriv`**: the tangent
  map of the transition `p1OrC p → p1OrC p₀` at `(p, 0)` is `(u, ξ) ↦ (p1o3D p₀ p u, ξ)`.
* `p1o3Sig p₀ p = ∏ᵢ (inChart ω (p₀ᵢ))(φ_{p₀ᵢ}(pᵢ))(e₀, e₁)`: the complex volume of `(S²)³` at `p`
  read in the chart at `p₀` on the standard frame; **`p1o3_sig_eventually`**: near `p₀` it has
  the sign of `p1o3Sig p₀ p₀ = ∏ᵢ ω_{p₀ᵢ}(e₀, e₁) ≠ 0`.
* **`p1o3_orEv_map`**: near `p₀`, the tangent map of the transition carries `p1OrEv p` to
  `p1OrEv p₀` (on `ker S`).
* **`p1o3_tangentOr_mz`**: near `p₀`, the tangent orientation of `p1OrMz p` read in `C₀` is the
  ray of the wedge of the basis `p1KerBasis p₀` (the vectors are in `ker f'(p, 0) = ker S`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Metric Module Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold MPolyfold Polyfold.StrongRetr Polyfold.StrongBundle

/-! ## 1. The charts of `Conf₃(S²)` -/

section Conf

/-- The chart of `Conf₃(S²)` at `p` (the first factor of `p1SmChart p`). -/
abbrev p1o3Chart (p : p1Conf3) : MChart p1Conf3 :=
  manifoldChart p1I3 (Homeomorph.refl p1Conf3) (chartAt _ p)

lemma p1o3_mem_source_iff (p₀ q : p1Conf3) :
    q ∈ (p1o3Chart p₀).source ↔ ∀ i, p1Pt q i ∈ (chartAt E2 (p1Pt p₀ i)).source := by
  constructor
  · intro h i
    fin_cases i
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · intro h
    exact ⟨mem_univ _, h 0, h 1, h 2⟩

lemma p1o3_tri_apply (p₀ q : p1Conf3) (i : Fin 3) :
    p1Tri (p1o3Chart p₀ q) i = extChartAt 𝓘(ℝ, E2) (p1Pt p₀ i) (p1Pt q i) := by
  fin_cases i <;> rfl

lemma p1o3_isOpen_O (p : p1Conf3) :
    IsOpen ((chartAt (ModelProd E2 (ModelProd E2 E2)) p).extend p1I3).target :=
  (chartAt _ p).isOpen_extend_target

/-- The points of the chart `p1o3Chart p` are read by the charts of `S²` at the `pᵢ`. -/
lemma p1o3_symm_pt (p : p1Conf3) {v : E2 × E2 × E2} (hv : v ∈ (p1o3Chart p).model.O) (i : Fin 3) :
    p1Pt ((p1o3Chart p).symm v) i = (extChartAt 𝓘(ℝ, E2) (p1Pt p i)).symm (p1Tri v i) := by
  have hs : (p1o3Chart p).symm v ∈ (p1o3Chart p).source := (p1o3Chart p).symm_mapsTo hv
  have hq : p1o3Chart p ((p1o3Chart p).symm v) = v := (p1o3Chart p).apply_symm_apply hv
  have hsi : p1Pt ((p1o3Chart p).symm v) i ∈ (extChartAt 𝓘(ℝ, E2) (p1Pt p i)).source := by
    rw [extChartAt_source]; exact (p1o3_mem_source_iff p _).1 hs i
  have h1 := p1o3_tri_apply p ((p1o3Chart p).symm v) i
  have h2 : p1Tri (p1o3Chart p ((p1o3Chart p).symm v)) i = p1Tri v i := by
    rw [show (p1o3Chart p ((p1o3Chart p).symm v) : E2 × E2 × E2) = v from hq]
  rw [← h2, h1]
  exact ((extChartAt 𝓘(ℝ, E2) (p1Pt p i)).left_inv hsi).symm

/-- `(Fin 3 → E2) → E2 × E2 × E2`, the inverse of `p1Tri`. -/
def p1o3Untri : (Fin 3 → E2) →L[ℝ] (E2 × E2 × E2) :=
  (ContinuousLinearMap.proj 0).prod ((ContinuousLinearMap.proj 1).prod (ContinuousLinearMap.proj 2))

lemma p1o3_tri_untri (x : Fin 3 → E2) : p1Tri (p1o3Untri x) = x := by
  funext i; fin_cases i <;> rfl

lemma p1o3_untri_tri (u : E2 × E2 × E2) : p1o3Untri (p1Tri u) = u := rfl

/-- **The derivative of the chart change of `Conf₃(S²)` from `p` to `p₀`** at `p`:
`⊕ᵢ tangentCoordChange (pᵢ) (p₀ᵢ) (pᵢ)`, read through `p1Tri`. -/
def p1o3D (p₀ p : p1Conf3) : (E2 × E2 × E2) →L[ℝ] (E2 × E2 × E2) :=
  p1o3Untri.comp ((ContinuousLinearMap.piMap fun i =>
    tangentCoordChange 𝓘(ℝ, E2) (p1Pt p i) (p1Pt p₀ i) (p1Pt p i)).comp p1Tri)

lemma p1o3_tri_D (p₀ p : p1Conf3) (u : E2 × E2 × E2) (i : Fin 3) :
    p1Tri (p1o3D p₀ p u) i =
      tangentCoordChange 𝓘(ℝ, E2) (p1Pt p i) (p1Pt p₀ i) (p1Pt p i) (p1Tri u i) := by
  rw [p1o3D, ContinuousLinearMap.comp_apply, p1o3_tri_untri]
  rfl

/-- **The chart change of `Conf₃(S²)` from `p` to `p₀` is differentiable at `p`**, with
derivative `p1o3D p₀ p`. -/
theorem p1o3_hasFDerivAt_trans (p₀ p : p1Conf3) (hp : p ∈ (p1o3Chart p₀).source) :
    HasFDerivAt (fun v => p1o3Chart p₀ ((p1o3Chart p).symm v)) (p1o3D p₀ p) (p1o3Chart p p) := by
  have hpi := (p1o3_mem_source_iff p₀ p).1 hp
  set T : Fin 3 → E2 → E2 := fun i =>
    extChartAt 𝓘(ℝ, E2) (p1Pt p₀ i) ∘ (extChartAt 𝓘(ℝ, E2) (p1Pt p i)).symm with hT
  have hTd : ∀ i, HasFDerivAt (T i)
      (tangentCoordChange 𝓘(ℝ, E2) (p1Pt p i) (p1Pt p₀ i) (p1Pt p i))
      (extChartAt 𝓘(ℝ, E2) (p1Pt p i) (p1Pt p i)) := fun i => by
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E2)) (x := p1Pt p i)
      (y := p1Pt p₀ i) (z := p1Pt p i)
      ⟨mem_extChartAt_source _, by rw [extChartAt_source]; exact hpi i⟩
    exact h.hasFDerivAt (by rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
  have hG : HasFDerivAt (fun v : E2 × E2 × E2 => fun i => T i (p1Tri v i))
      (ContinuousLinearMap.pi fun i =>
        (tangentCoordChange 𝓘(ℝ, E2) (p1Pt p i) (p1Pt p₀ i) (p1Pt p i)).comp
          ((ContinuousLinearMap.proj i).comp p1Tri)) (p1o3Chart p p) := by
    refine hasFDerivAt_pi.2 fun i => ?_
    have hL : HasFDerivAt (fun v : E2 × E2 × E2 => p1Tri v i)
        ((ContinuousLinearMap.proj i).comp p1Tri) (p1o3Chart p p) :=
      ((ContinuousLinearMap.proj i).comp p1Tri).hasFDerivAt
    have h' : HasFDerivAt (T i)
        (tangentCoordChange 𝓘(ℝ, E2) (p1Pt p i) (p1Pt p₀ i) (p1Pt p i))
        (p1Tri (p1o3Chart p p) i) := by rw [p1o3_tri_apply]; exact hTd i
    exact h'.comp (p1o3Chart p p) hL
  have hD : p1o3D p₀ p = p1o3Untri.comp (ContinuousLinearMap.pi fun i =>
      (tangentCoordChange 𝓘(ℝ, E2) (p1Pt p i) (p1Pt p₀ i) (p1Pt p i)).comp
        ((ContinuousLinearMap.proj i).comp p1Tri)) := by
    exact ContinuousLinearMap.ext fun u => rfl
  rw [hD]
  refine (p1o3Untri.hasFDerivAt.comp _ hG).congr_of_eventuallyEq ?_
  have hmem : p1o3Chart p p ∈ (p1o3Chart p).model.O :=
    (p1o3Chart p).mapsTo_model _ (mem_manifoldChart_chartAt_source (I := p1I3)
      (Homeomorph.refl p1Conf3) p)
  filter_upwards [(p1o3_isOpen_O p).mem_nhds hmem] with v hv
  change p1o3Chart p₀ ((p1o3Chart p).symm v) = p1o3Untri (fun i => T i (p1Tri v i))
  rw [← p1o3_untri_tri (p1o3Chart p₀ _)]
  congr 1
  funext i
  rw [p1o3_tri_apply, p1o3_symm_pt p hv]
  rfl

/-! ### The sign of the chart change -/

/-- The chart change of `S²` from `p₀ᵢ` to `pᵢ` at `pᵢ`, on the three factors:
`(Fin 3 → E2) → (Fin 3 → E2)`. -/
def p1o3L (p₀ p : p1Conf3) : (Fin 3 → E2) →L[ℝ] (Fin 3 → E2) :=
  ContinuousLinearMap.piMap fun i =>
    tangentCoordChange 𝓘(ℝ, E2) (p1Pt p₀ i) (p1Pt p i) (p1Pt p i)

/-- **The complex volume of `(S²)³` at `p`, read in the chart at `p₀` on the standard frame**:
`∏ᵢ (inChart ω (p₀ᵢ))(φ_{p₀ᵢ}(pᵢ))(e₀, e₁)`. -/
def p1o3Sig (p₀ p : p1Conf3) : ℝ :=
  ∏ i, inChart omS2Map (p1Pt p₀ i) (extChartAt 𝓘(ℝ, E2) (p1Pt p₀ i) (p1Pt p i))
    (p1Basis2 0) (p1Basis2 1)

lemma p1o3_inChart {z x : S2} (hx : x ∈ (chartAt E2 z).source) (a b : E2) :
    inChart omS2Map z (extChartAt 𝓘(ℝ, E2) z x) a b =
      omS2Map x (tangentCoordChange 𝓘(ℝ, E2) z x x a) (tangentCoordChange 𝓘(ℝ, E2) z x x b) := by
  have hx' : x ∈ (extChartAt 𝓘(ℝ, E2) z).source := by rwa [extChartAt_source]
  simp only [inChart]
  rw [(extChartAt 𝓘(ℝ, E2) z).left_inv hx']
  rfl

/-- **`p1o3Sig p₀ p` is the complex volume form of `(S²)³` at `p` on the frame `L(B)`**, `L` the
chart change from `p₀` to `p` (`p1CxDet3_block`). -/
theorem p1o3_sig_eq (p₀ p : p1Conf3) (hp : p ∈ (p1o3Chart p₀).source) :
    p1o3Sig p₀ p = p1CxDet3 (p1Pt p) (fun j => p1o3L p₀ p (p1Basis j)) := by
  have hpi := (p1o3_mem_source_iff p₀ p).1 hp
  set u : Fin 3 → Fin 2 → E2 := fun i a =>
    tangentCoordChange 𝓘(ℝ, E2) (p1Pt p₀ i) (p1Pt p i) (p1Pt p i) (p1Basis2 a) with hu
  have e : (fun j => p1o3L p₀ p (p1Basis j)) =
      fun j => Pi.single (p1Idx.symm j).1 (u (p1Idx.symm j).1 (p1Idx.symm j).2) := by
    funext j
    rw [p1Basis_eq_block, p1o3L, P1DiscData.piMap_single]
  rw [e, p1CxDet3_block, p1o3Sig]
  exact Finset.prod_congr rfl fun i _ => p1o3_inChart (hpi i) _ _

lemma p1o3_L_self (p₀ : p1Conf3) (x : Fin 3 → E2) : p1o3L p₀ p₀ x = x := by
  funext i
  exact tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source _)

/-- At the centre, `p1o3Sig p₀ p₀ = ∏ᵢ ω_{p₀ᵢ}(e₀, e₁) ≠ 0`. -/
theorem p1o3_sig_self_ne (p₀ : p1Conf3) : p1o3Sig p₀ p₀ ≠ 0 := by
  rw [p1o3Sig]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [p1o3_inChart (mem_chart_source E2 (p1Pt p₀ i)),
    tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source _),
    tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source _)]
  exact omS2_basis_ne (p1Pt p₀ i)

lemma p1o3_continuous_pt (i : Fin 3) : Continuous fun p : p1Conf3 => p1Pt p i := by
  fin_cases i
  · exact continuous_fst.comp continuous_subtype_val
  · exact (continuous_fst.comp continuous_snd).comp continuous_subtype_val
  · exact (continuous_snd.comp continuous_snd).comp continuous_subtype_val

/-- `p ↦ p1o3Sig p₀ p` is continuous at `p₀`. -/
theorem p1o3_sig_continuousAt (p₀ : p1Conf3) : ContinuousAt (p1o3Sig p₀) p₀ := by
  have hF : ∀ i, ContinuousAt (fun p : p1Conf3 => inChart omS2Map (p1Pt p₀ i)
      (extChartAt 𝓘(ℝ, E2) (p1Pt p₀ i) (p1Pt p i)) (p1Basis2 0) (p1Basis2 1)) p₀ := by
    intro i
    have h1 : ContinuousAt (fun p : p1Conf3 => extChartAt 𝓘(ℝ, E2) (p1Pt p₀ i) (p1Pt p i)) p₀ :=
      (continuousAt_extChartAt (I := 𝓘(ℝ, E2)) (p1Pt p₀ i)).comp
        (f := fun p : p1Conf3 => p1Pt p i) (p1o3_continuous_pt i).continuousAt
    have h2 : ContinuousAt (fun p : p1Conf3 => inChart omS2Map (p1Pt p₀ i)
        (extChartAt 𝓘(ℝ, E2) (p1Pt p₀ i) (p1Pt p i))) p₀ :=
      (contDiff_inChart_omS2Map (p1Pt p₀ i)).continuous.continuousAt.comp h1
    exact (h2.clm_apply continuousAt_const).clm_apply continuousAt_const
  exact tendsto_finsetProd _ fun i _ => hF i

/-- **Near `p₀`, `p1o3Sig p₀ p` has the sign of `p1o3Sig p₀ p₀`.** -/
theorem p1o3_sig_eventually (p₀ : p1Conf3) :
    ∀ᶠ p in 𝓝 p₀, 0 < p1o3Sig p₀ p * p1o3Sig p₀ p₀ := by
  have h : ContinuousAt (fun p => p1o3Sig p₀ p * p1o3Sig p₀ p₀) p₀ :=
    (p1o3_sig_continuousAt p₀).mul continuousAt_const
  have hpos : 0 < p1o3Sig p₀ p₀ * p1o3Sig p₀ p₀ := mul_self_pos.2 (p1o3_sig_self_ne p₀)
  exact h.eventually (lt_mem_nhds hpos)

end Conf

/-! ## 2. The tangent map of the transition `p1OrC p → p1OrC p₀` at `(p, 0)` -/

section Trans

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

lemma p1o3_mz_mem_source_iff (p₀ p : p1Conf3) :
    p1Mz hA δ h0 hmono hr p ∈ (p1SmChart hA δ h0 hmono hr p₀).source ↔
      p ∈ (p1o3Chart p₀).source :=
  ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

/-- **The tangent map of the transition from `p1OrC p` to `p1OrC p₀` at `(p, 0)`** is
`(u, ξ) ↦ (p1o3D p₀ p u, ξ)`. -/
theorem p1o3_baseDeriv (p₀ p : p1Conf3)
    (hp : p1Mz hA δ h0 hmono hr p ∈ (p1SmChart hA δ h0 hmono hr p₀).source)
    (hs : p1Mz hA δ h0 hmono hr p ∈ (ΨS).P.smoothSet) (v : (p1SmX hA δ h0 hmono) 0) :
    (chartPtOf (p1OrC hA δ h0 hmono hr hrR d p) (p1OrC_isChart hA δ h0 hmono hr hrR d p)
        (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p)) hs).baseDeriv
      (chartPtOf (p1OrC hA δ h0 hmono hr hrR d p₀) (p1OrC_isChart hA δ h0 hmono hr hrR d p₀) hp
        hs) v = (p1o3D p₀ p v.1, v.2) := by
  set D : (p1SmX hA δ h0 hmono) 0 →L[ℝ] (p1SmX hA δ h0 hmono) 0 :=
    (p1o3D p₀ p).prodMap (ContinuousLinearMap.id ℝ ((p1H0 hA δ h0 hmono) 0)) with hDdef
  refine DFunLike.congr_fun (ChartPoint.baseDeriv_eq_of_hasFDerivAt
    (chartPtOf (p1OrC hA δ h0 hmono hr hrR d p) (p1OrC_isChart hA δ h0 hmono hr hrR d p)
      (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p)) hs)
    (chartPtOf (p1OrC hA δ h0 hmono hr hrR d p₀) (p1OrC_isChart hA δ h0 hmono hr hrR d p₀) hp
      hs) (D := D) ?_) v
  have hp1 : p ∈ (p1o3Chart p₀).source := hp.1
  have h1 := p1o3_hasFDerivAt_trans p₀ p hp1
  have h2 := h1.prodMap (p1o3Chart p p, (0 : (p1H0 hA δ h0 hmono) 0))
    (hasFDerivAt_id (0 : (p1H0 hA δ h0 hmono) 0))
  change HasFDerivAt _ D ((p1o3Chart p p, (0 : (p1H0 hA δ h0 hmono) 0)))
  refine h2.congr_of_eventuallyEq ?_
  have hmem : p1o3Chart p p ∈ ((chartAt (ModelProd E2 (ModelProd E2 E2)) p).extend p1I3).target :=
    (p1o3Chart p).mapsTo_model _ (mem_manifoldChart_chartAt_source (I := p1I3)
      (Homeomorph.refl p1Conf3) p)
  have hball : (0 : (p1H0 hA δ h0 hmono) 0) ∈ p1SmB hA δ h0 hmono r := mem_ball_self hr
  filter_upwards [((p1o3_isOpen_O p).prod isOpen_ball).mem_nhds
    (show (p1o3Chart p p, (0 : (p1H0 hA δ h0 hmono) 0)) ∈ _ ×ˢ p1SmB hA δ h0 hmono r from
      ⟨hmem, hball⟩)] with w hw
  change (p1o3Chart p₀ ((p1o3Chart p).symm w.1),
    ((saURetractChart (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, mem_ball_self hr⟩).symm
      w.2).down.1) = (p1o3Chart p₀ ((p1o3Chart p).symm w.1), w.2)
  congr 1
  classical
  change ((if h : w.2 ∈ p1SmB hA δ h0 hmono r then ULift.up ⟨w.2, h⟩ else
    ULift.up ⟨0, mem_ball_self hr⟩ : ULift.{1} (p1SmB hA δ h0 hmono r)).down.1) = w.2
  rw [dif_pos hw.2]

/-- The tangent map of the chart change carries the frame `L(B)` (read at `p`) to `B`. -/
lemma p1o3_D_untri_L (p₀ p : p1Conf3) (hp : p ∈ (p1o3Chart p₀).source) (x : Fin 3 → E2) :
    p1o3D p₀ p (p1o3Untri (p1o3L p₀ p x)) = p1o3Untri x := by
  have hpi := (p1o3_mem_source_iff p₀ p).1 hp
  rw [← p1o3_untri_tri (p1o3D p₀ p _)]
  congr 1
  funext i
  rw [p1o3_tri_D, p1o3_tri_untri]
  have h₀ : p1Pt p i ∈ (extChartAt 𝓘(ℝ, E2) (p1Pt p₀ i)).source := by
    rw [extChartAt_source]; exact hpi i
  have h₁ : p1Pt p i ∈ (extChartAt 𝓘(ℝ, E2) (p1Pt p i)).source := mem_extChartAt_source _
  change tangentCoordChange 𝓘(ℝ, E2) (p1Pt p i) (p1Pt p₀ i) (p1Pt p i)
    (tangentCoordChange 𝓘(ℝ, E2) (p1Pt p₀ i) (p1Pt p i) (p1Pt p i) (x i)) = x i
  rw [tangentCoordChange_comp (I := 𝓘(ℝ, E2)) ⟨⟨h₀, h₁⟩, h₀⟩,
    tangentCoordChange_self (I := 𝓘(ℝ, E2)) h₀]

/-- The kernel vectors `(L(Bⱼ), 0)` (chart at `p`, frame `B` in the chart at `p₀`). -/
def p1o3F (p₀ p : p1Conf3) (j : Fin 6) : p1KerS hA G δ h0 hmono :=
  ⟨(p1o3Untri (p1o3L p₀ p (p1Basis j)), 0), (p1_mem_kerS_iff hA G δ h0 hmono _).2 rfl⟩

/-- The kernel vectors `(Bⱼ, 0)`. -/
def p1o3G (j : Fin 6) : p1KerS hA G δ h0 hmono :=
  ⟨(p1o3Untri (p1Basis j), 0), (p1_mem_kerS_iff hA G δ h0 hmono _).2 rfl⟩

lemma p1o3_evKer_F (p₀ p : p1Conf3) (j : Fin 6) :
    p1EvKer hA G δ h0 hmono (p1o3F hA G δ h0 hmono p₀ p j) = p1o3L p₀ p (p1Basis j) :=
  p1o3_tri_untri _

lemma p1o3_evKer_G (j : Fin 6) :
    p1EvKer hA G δ h0 hmono (p1o3G hA G δ h0 hmono j) = p1Basis j :=
  p1o3_tri_untri _

/-- Two orientations `x₁, x₂` agree if some orientation `y` equals `x₁` iff it equals `x₂`. -/
lemma p1o3_or_eq_of_iff {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (hM : finrank ℝ M = 6) {x₁ x₂ y : Orientation ℝ M (Fin 6)} (h : y = x₁ ↔ y = x₂) :
    x₁ = x₂ := by
  have hc : Fintype.card (Fin 6) = finrank ℝ M := by rw [hM, Fintype.card_fin]
  rcases y.eq_or_eq_neg x₁ hc with h1 | h1
  · exact h1.symm.trans (h.1 h1)
  · have h2 : y ≠ x₂ := fun h2 => by
      have h3 := h.2 h2
      rw [h3] at h1
      exact Module.Ray.ne_neg_self x₁ h1
    rcases y.eq_or_eq_neg x₂ hc with h3 | h3
    · exact absurd h3 h2
    · exact neg_inj.1 (h1.symm.trans h3)

/-- **The tangent map of the chart change carries `p1OrEv p` to `p1OrEv p₀`** near `p₀`: for
linear isomorphisms `e, e'` of `ker S` onto a space `M` with `e (L(Bⱼ), 0) = e' (Bⱼ, 0)`, and
`p1o3Sig p₀ p` of the sign of `p1o3Sig p₀ p₀`, `e_* (p1OrEv p) = e'_* (p1OrEv p₀)`. -/
theorem p1o3_orEv_map {M : Type*} [AddCommGroup M] [Module ℝ M] (p₀ p : p1Conf3)
    (hp : p ∈ (p1o3Chart p₀).source) (hsig : 0 < p1o3Sig p₀ p * p1o3Sig p₀ p₀)
    (e e' : p1KerS hA G δ h0 hmono ≃ₗ[ℝ] M)
    (he : ∀ j, e (p1o3F hA G δ h0 hmono p₀ p j) = e' (p1o3G hA G δ h0 hmono j)) :
    Orientation.map (Fin 6) e (p1OrEv hA G δ h0 hmono p) =
      Orientation.map (Fin 6) e' (p1OrEv hA G δ h0 hmono p₀) := by
  have : FiniteDimensional ℝ M := e.finiteDimensional
  have hM : finrank ℝ M = 6 := e.finrank_eq.symm.trans (p1_finrank_kerS hA G δ h0 hmono)
  have hc : Fintype.card (Fin 6) = finrank ℝ (p1KerS hA G δ h0 hmono) := by
    rw [p1_finrank_kerS, Fintype.card_fin]
  have hσ := pos_and_pos_or_neg_and_neg_of_mul_pos hsig
  have hσp : p1o3Sig p₀ p ≠ 0 := by rcases hσ with h | h; exacts [h.1.ne', h.1.ne]
  have hσ₀ : p1o3Sig p₀ p₀ ≠ 0 := p1o3_sig_self_ne p₀
  have hF : (fun j => p1EvKer hA G δ h0 hmono (p1o3F hA G δ h0 hmono p₀ p j)) =
      fun j => p1o3L p₀ p (p1Basis j) := funext (p1o3_evKer_F hA G δ h0 hmono p₀ p)
  have hG : (fun j => p1EvKer hA G δ h0 hmono (p1o3G hA G δ h0 hmono j)) =
      fun j => p1o3L p₀ p₀ (p1Basis j) := by
    funext j; rw [p1o3_evKer_G, p1o3_L_self]
  have hsF : p1CxDet3 (p1Pt p) (fun j => p1EvKer hA G δ h0 hmono (p1o3F hA G δ h0 hmono p₀ p j)) =
      p1o3Sig p₀ p := by rw [hF, p1o3_sig_eq p₀ p hp]
  have hsG : p1CxDet3 (p1Pt p₀) (fun j => p1EvKer hA G δ h0 hmono (p1o3G hA G δ h0 hmono j)) =
      p1o3Sig p₀ p₀ := by
    rw [hG, p1o3_sig_eq p₀ p₀ (mem_manifoldChart_chartAt_source (I := p1I3)
      (Homeomorph.refl p1Conf3) p₀)]
  have hliF : LinearIndependent ℝ (p1o3F hA G δ h0 hmono p₀ p) :=
    p1os_linearIndependent ((p1CxDet3 (p1Pt p)).compLinearMap
      (p1EvKer hA G δ h0 hmono : p1KerS hA G δ h0 hmono →ₗ[ℝ] (Fin 3 → E2)))
      (by rw [AlternatingMap.compLinearMap_apply]; exact hsF.trans_ne hσp)
  have hliG : LinearIndependent ℝ (p1o3G hA G δ h0 hmono) :=
    p1os_linearIndependent ((p1CxDet3 (p1Pt p₀)).compLinearMap
      (p1EvKer hA G δ h0 hmono : p1KerS hA G δ h0 hmono →ₗ[ℝ] (Fin 3 → E2)))
      (by rw [AlternatingMap.compLinearMap_apply]; exact hsG.trans_ne hσ₀)
  set bF := basisOfLinearIndependentOfCardEqFinrank hliF hc
  set bG := basisOfLinearIndependentOfCardEqFinrank hliG hc
  have hbF : ⇑bF = p1o3F hA G δ h0 hmono p₀ p := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hbG : ⇑bG = p1o3G hA G δ h0 hmono := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hbb : bF.map e = bG.map e' := Module.Basis.eq_of_apply_eq fun j => by
    rw [Module.Basis.map_apply, Module.Basis.map_apply, hbF, hbG]; exact he j
  refine p1o3_or_eq_of_iff hM (y := (bF.map e).orientation) ?_
  have h1 : (bF.map e).orientation = Orientation.map (Fin 6) e (p1OrEv hA G δ h0 hmono p) ↔
      0 < p1o3Sig p₀ p := by
    rw [Module.Basis.orientation_map, (Orientation.map (Fin 6) e).injective.eq_iff, p1OrEv_iff,
      hbF, hsF]
  have h2 : (bF.map e).orientation = Orientation.map (Fin 6) e' (p1OrEv hA G δ h0 hmono p₀) ↔
      0 < p1o3Sig p₀ p₀ := by
    rw [hbb, Module.Basis.orientation_map, (Orientation.map (Fin 6) e').injective.eq_iff,
      p1OrEv_iff, hbG, hsG]
  rw [h1, h2]
  rcases hσ with h | h
  · exact iff_of_true h.1 h.2
  · exact iff_of_false h.1.not_gt h.2.not_gt

end Trans

/-! ## 3. `p1OrMz p` read in the chart `p1OrC p₀` -/

section Read

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

/-- Rays of wedges of equal families are equal. -/
lemma p1o3_ray_wedge_congr {M : Type*} [AddCommGroup M] [Module ℝ M] {k : ℕ}
    {v v' : Fin k → M} (h : v = v') (hk : k = finrank ℝ M) (hk' : k = finrank ℝ M)
    (hv : wedge v hk ≠ 0) (hv' : wedge v' hk' ≠ 0) :
    rayOfNeZero ℝ (wedge v hk) hv = rayOfNeZero ℝ (wedge v' hk') hv' := by
  subst h; rfl

/-- **Transport of rays of wedges of bases**: if `(K ∘ e₁)_* [b] = e₂_* [b₀]` as orientations,
then `λ(K) λ(e₁) [∧ b] = λ(e₂) [∧ b₀]`. -/
lemma p1o3_ray_map_eq {N M₁ M₂ : Type*} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup M₂] [Module ℝ M₂] {k : ℕ}
    (b b₀ : Basis (Fin k) ℝ N) (hk : k = finrank ℝ N) (e₁ : N ≃ₗ[ℝ] M₁) (K : M₁ ≃ₗ[ℝ] M₂)
    (e₂ : N ≃ₗ[ℝ] M₂)
    (h : Orientation.map (Fin k) (e₁.trans K) b.orientation =
      Orientation.map (Fin k) e₂ b₀.orientation) :
    Module.Ray.map (maxPowEquiv K) (Module.Ray.map (maxPowEquiv e₁)
        (rayOfNeZero ℝ (wedge b hk) (wedge_basis_ne_zero' b hk))) =
      Module.Ray.map (maxPowEquiv e₂)
        (rayOfNeZero ℝ (wedge b₀ hk) (wedge_basis_ne_zero' b₀ hk)) := by
  have : FiniteDimensional ℝ M₂ := e₂.finiteDimensional
  have hk₂ : k = finrank ℝ M₂ := hk.trans e₂.finrank_eq
  rw [Module.Ray.map_apply, Module.Ray.map_apply, Module.Ray.map_apply]
  simp only [maxPowEquiv_wedge]
  rw [← Module.Basis.orientation_map, ← Module.Basis.orientation_map] at h
  calc _ = rayOfNeZero ℝ (wedge ⇑(b.map (e₁.trans K)) hk₂) (wedge_basis_ne_zero' _ hk₂) :=
        p1o3_ray_wedge_congr (funext fun j => (Module.Basis.map_apply _ _ _).symm) _ _ _ _
    _ = rayOfNeZero ℝ (wedge ⇑(b₀.map e₂) hk₂) (wedge_basis_ne_zero' _ hk₂) :=
        (p1g_ray_wedge_eq_iff _ _ hk₂).2 h
    _ = _ := p1o3_ray_wedge_congr (funext fun j => Module.Basis.map_apply _ _ _) _ _ _ _

/-- **`ker f'(p, 0) = ker S` in the chart `p1OrC p₀`.** -/
theorem p1o3_linKer (p₀ p : p1Conf3)
    (hp : p1Mz hA δ h0 hmono hr p ∈ (p1SmChart hA δ h0 hmono hr p₀).source)
    (hs : p1Mz hA δ h0 hmono hr p ∈ (ΨS).P.smoothSet) :
    (p1OrC hA δ h0 hmono hr hrR d p₀).linKer (p1OrSec hA G δ h0 hmono hr hrR d)
        (chartPtOf (p1OrC hA δ h0 hmono hr hrR d p₀) (p1OrC_isChart hA δ h0 hmono hr hrR d p₀) hp
          hs).z = p1KerS hA G δ h0 hmono := by
  obtain ⟨hzU, hzs, hP⟩ := p1Mz_lift hA δ h0 hmono hr p₀ p hp
    (chartPtOf (p1OrC hA δ h0 hmono hr hrR d p₀) (p1OrC_isChart hA δ h0 hmono hr hrR d p₀) hp
      hs).toBase_z
  exact p1OrC_linKer hA G δ h0 hmono hr hrR d p₀ hzU hzs hP

/-- The tangent map of the transition carries `(L(Bⱼ), 0)` to `(Bⱼ, 0)`. -/
lemma p1o3_K_F (p₀ p : p1Conf3)
    (hp : p1Mz hA δ h0 hmono hr p ∈ (p1SmChart hA δ h0 hmono hr p₀).source)
    (h₁ : p1KerS hA G δ h0 hmono = (p1OrC hA δ h0 hmono hr hrR d p).linKer
      (p1OrSec hA G δ h0 hmono hr hrR d)
      (chartPtOf (p1OrC hA δ h0 hmono hr hrR d p) (p1OrC_isChart hA δ h0 hmono hr hrR d p)
        (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p))
        (p1Mz_mem_smoothSet hA δ h0 hmono hr p)).z) (j : Fin 6) :
    Subtype.val (((chartPtOf (p1OrC hA δ h0 hmono hr hrR d p)
        (p1OrC_isChart hA δ h0 hmono hr hrR d p)
        (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p))
        (p1Mz_mem_smoothSet hA δ h0 hmono hr p)).tangentKerEquiv
      (chartPtOf (p1OrC hA δ h0 hmono hr hrR d p₀) (p1OrC_isChart hA δ h0 hmono hr hrR d p₀) hp
        (p1Mz_mem_smoothSet hA δ h0 hmono hr p))
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
      (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p)
      (LinearEquiv.ofEq _ _ h₁ (p1o3F hA G δ h0 hmono p₀ p j)))) =
      (p1o3G hA G δ h0 hmono j).1 := by
  refine (ChartPoint.coe_tangentKerEquiv
    (chartPtOf (p1OrC hA δ h0 hmono hr hrR d p) (p1OrC_isChart hA δ h0 hmono hr hrR d p)
      (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p))
      (p1Mz_mem_smoothSet hA δ h0 hmono hr p))
    (chartPtOf (p1OrC hA δ h0 hmono hr hrR d p₀) (p1OrC_isChart hA δ h0 hmono hr hrR d p₀) hp
      (p1Mz_mem_smoothSet hA δ h0 hmono hr p))
    (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
    (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p)
    (LinearEquiv.ofEq _ _ h₁ (p1o3F hA G δ h0 hmono p₀ p j))).trans ?_
  refine (p1o3_baseDeriv hA δ h0 hmono hr hrR d p₀ p hp _ _).trans ?_
  exact Prod.ext (p1o3_D_untri_L p₀ p hp.1 _) rfl

/-- **`p1OrMz p` read in the chart `p1OrC p₀`**: for `p` in the chart at `p₀` with
`p1o3Sig p₀ p` of the sign of `p1o3Sig p₀ p₀` (all `p` near `p₀`, `p1o3_sig_eventually`), the
tangent orientation of `p1OrMz p` in `p1OrC p₀` is `p1KerRay p₀`, the ray of the wedge of the
basis `p1KerBasis p₀` of `ker S = ker f'(p, 0)`.  (`tangentOrAt_toChartOr`, `p1o3_baseDeriv`,
`p1o3_orEv_map`.) -/
theorem p1o3_tangentOr_mz (p₀ p : p1Conf3)
    (hp : p1Mz hA δ h0 hmono hr p ∈ (p1SmChart hA δ h0 hmono hr p₀).source)
    (hsig : 0 < p1o3Sig p₀ p * p1o3Sig p₀ p₀) :
    tangentOrAt (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
      (p1OrC hA δ h0 hmono hr hrR d p₀) (p1OrC_isChart hA δ h0 hmono hr hrR d p₀) hp
      (p1Mz_mem_smoothSet hA δ h0 hmono hr p) (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p)
      (p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p)
      (toChartOr (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
        (p1Mz_mem_smoothSet hA δ h0 hmono hr p) (p1OrC hA δ h0 hmono hr hrR d p₀)
        (p1OrC_isChart hA δ h0 hmono hr hrR d p₀) hp
        (p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p)) =
      Module.Ray.map (maxPowEquiv (LinearEquiv.ofEq _ _
        (p1o3_linKer hA G δ h0 hmono hr hrR d p₀ p hp
          (p1Mz_mem_smoothSet hA δ h0 hmono hr p)).symm))
        (p1KerRay hA G δ h0 hmono p₀) := by
  refine (tangentOrAt_toChartOr
    (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
    (p1Mz_mem_smoothSet hA δ h0 hmono hr p) (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p)
    (p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p) (p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p)
    (p1OrC_isChart hA δ h0 hmono hr hrR d p) (p1OrC_isChart hA δ h0 hmono hr hrR d p₀)
    (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p)) hp).trans ?_
  refine (congrArg (Module.Ray.map (maxPowEquiv _))
    (p1OrMz_tangentOr hA G δ h0 hmono hr hrR d hδ hrS p)).trans ?_
  refine p1o3_ray_map_eq _ _ _ _ _ _ ?_
  rw [p1KerBasis_orientation, p1KerBasis_orientation]
  refine p1o3_orEv_map hA G δ h0 hmono p₀ p hp.1 hsig _ _ fun j => Subtype.ext ?_
  refine Eq.trans ?_ (LinearEquiv.coe_ofEq_apply (p1o3_linKer hA G δ h0 hmono hr hrR d p₀ p hp
    (p1Mz_mem_smoothSet hA δ h0 hmono hr p)).symm (p1o3G hA G δ h0 hmono j)).symm
  have key := p1o3_K_F hA G δ h0 hmono hr hrR d hδ hrS p₀ p hp
    (p1MzPt_linKer hA G δ h0 hmono hr hrR d p (p1Mz_mem_smoothSet hA δ h0 hmono hr p)).symm j
  exact key

end Read

end GWMemoir
