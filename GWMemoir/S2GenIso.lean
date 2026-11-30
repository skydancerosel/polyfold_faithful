import GWMemoir.S2GenMat

/-!
# The section spaces and fibres at two centres of `S²` related by a bundle map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and pp. 7, 51,
on `sphere3`, `Q = S²`.  For smooth centres `u, u'`, bundle maps `L : u*TS² → u'*TS²` and
`L' : u'*TS² → u*TS²` inverse to each other, smooth in the charts and intertwining `jStd`, and an
atlas `A` of `u` with discs in the charts, the atlas `A' = reAtlas u' A` of `u'` has the same disc
charts, and

* `bunSecOp`, **`bunSecOp_isRep`**: the block multiplier `(T v)_{i,k} = ∑_l χ N^{kl}_{zᵢ} v_{i,l}`
  maps the representatives of `η` in `A` to those of `L η` in `A'`;
* `bunFibOp`, **`bunFibOp_isFormRep`**: the same on the fibre blocks, `ξ ↦ L ∘ ξ`;
* **`exists_bunSecIso`**: `H^{3,δ₀}_c(S, u*TS²) ≅ H^{3,δ₀}_c(S, u'*TS²)` by an sc-isomorphism
  mapping the representatives of `η` to those of `L η`;
* **`exists_bunFibIso`**: the fibres of `W` over `u` and over `u'` are sc-isomorphic, the
  representatives of `ξ` going to those of `L ∘ ξ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Op

variable {u u' : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {L : sphere3.S → E2 →L[ℝ] E2} (hN : BunSmooth u u' L) {hch : BunCharts u u'}
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The bundle map on the section blocks**, from the blocks of `A` to those of `A'`. -/
def bunSecOp : ScOperator (blocks A δ h0 hmono) (blocks (reAtlas u' A hch) δ h0 hmono) :=
  tSc (A := reAtlas u' A hch) (B := reAtlas u' A hch) δ h0 hmono (fun _ _ => idCC)
    (bunCoef u' A L hch) (contDiff_bunCoef hA hu.continuous hN) tsupport_bunCoef
    (isEmpty_neck_of_nodes_empty rfl _)

/-- **The bundle map on the fibre blocks**, from the blocks of `A` to those of `A'`. -/
def bunFibOp :
    ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks (reAtlas u' A hch) δ h0 hmono) :=
  fTSc (A := reAtlas u' A hch) (B := reAtlas u' A hch) δ h0 hmono (fun _ _ => idCC)
    (fbunCoef u' A L hch) (contDiff_fbunCoef hA hu.continuous hN) tsupport_fbunCoef
    (isEmpty_neck_of_nodes_empty rfl _)

variable {δ h0 hmono}

/-- **`T` represents `η ↦ L η`.** -/
theorem bunSecOp_isRep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hv : IsRep η v) :
    IsRep (A := reAtlas u' A hch) (fun y => L y (η y)) (bunSecOp hu hN hA δ h0 hmono 0 v) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (reAtlas u' A hch)).elim j⟩
  have e : bunSecOp hu hN hA δ h0 hmono 0 v = tOp (A := reAtlas u' A hch)
      (B := reAtlas u' A hch) δ h0 hmono (fun _ _ => idCC) (bunCoef u' A L hch)
      (contDiff_bunCoef hA hu.continuous hN) tsupport_bunCoef 0 v := by
    unfold bunSecOp; rw [tSc_zero]; rfl
  rw [e]
  filter_upwards [coeFn_tOp (A := reAtlas u' A hch) (B := reAtlas u' A hch) (fun _ _ => idCC)
      (bunCoef u' A L hch) (contDiff_bunCoef hA hu.continuous hN) tsupport_bunCoef v (i, k),
    ae_all_iff.2 fun t : SIx (reAtlas u' A hch) => hv.1 t.1 t.2] with x h1 h2
  refine h1.trans ((Finset.sum_congr rfl fun t _ => ?_).trans (sum_bunCoef_rep η (i, k) x))
  rw [← h2 t]; rfl

/-- **`T` represents `ξ ↦ L ∘ ξ` on the fibre blocks.** -/
theorem bunFibOp_isFormRep {ξ : Form E2 sphere3} {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : IsFormRep ξ v) :
    IsFormRep (A := reAtlas u' A hch) (fun y => (L y).comp (ξ y))
      (bunFibOp hu hN hA δ h0 hmono 0 v) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (reAtlas u' A hch)).elim j⟩
  have e : bunFibOp hu hN hA δ h0 hmono 0 v = fTOp (A := reAtlas u' A hch)
      (B := reAtlas u' A hch) δ h0 hmono (fun _ _ => idCC) (fbunCoef u' A L hch)
      (contDiff_fbunCoef hA hu.continuous hN) tsupport_fbunCoef 0 v := by
    unfold bunFibOp; rw [fTSc_zero]; rfl
  rw [e]
  filter_upwards [coeFn_fTOp (A := reAtlas u' A hch) (B := reAtlas u' A hch) (fun _ _ => idCC)
      (fbunCoef u' A L hch) (contDiff_fbunCoef hA hu.continuous hN) tsupport_fbunCoef v
      (i, d, k),
    ae_all_iff.2 fun t : Ix (reAtlas u' A hch) => hv.1 t.1 t.2.1 t.2.2] with x h1 h2
  refine h1.trans ((Finset.sum_congr rfl fun t _ => ?_).trans
    (sum_fbunCoef_rep ξ (i, d, k) x))
  rw [← h2 t]; rfl

end Op

/-! ## The sc-isomorphisms -/

section Iso

variable {u u' : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u')
  {L L' : sphere3.S → E2 →L[ℝ] E2} (hN : BunSmooth u u' L) (hN' : BunSmooth u' u L')
  (hLL : ∀ y v, L' y (L y v) = v) (hLL' : ∀ y v, L y (L' y v) = v)
  {hch : BunCharts u u'} (hch' : BunCharts u' u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hu hu' hN hN' hLL hLL' hch' hA in
/-- **The section spaces at `u` and at `u'` are sc-isomorphic** by `η ↦ L η`. -/
theorem exists_bunSecIso (hdA : SectionsDense A δ h0 hmono)
    (hdA' : SectionsDense (reAtlas u' A hch) δ h0 hmono) :
    ∃ I : ScIso (sectionSc A δ h0 hmono hdA) (sectionSc (reAtlas u' A hch) δ h0 hmono hdA'),
      ∀ (η : Section E2 sphere3) (v : (sectionSc A δ h0 hmono hdA) 0),
        IsRep η v.1 → IsRep (A := reAtlas u' A hch) (fun y => L y (η y)) (I 0 v).1 := by
  set T := bunSecOp hu hN hA δ h0 hmono
  let S : ScOperator (blocks (reAtlas u' A hch) δ h0 hmono) (blocks A δ h0 hmono) :=
    bunSecOp (hch := hch') hu' hN' (discsInCharts_reAtlas hA) δ h0 hmono
  have hS : ∀ {ζ : Section E2 sphere3} {w : (blocks (reAtlas u' A hch) δ h0 hmono) 0},
      IsRep ζ w → IsRep (A := A) (fun y => L' y (ζ y)) (S 0 w) := fun hw =>
    bunSecOp_isRep (hch := hch') hu' hN' (discsInCharts_reAtlas hA) hw
  have eA := sectionSpace_eq_of_nodes_empty hu.continuous rfl A δ h0 hmono
  have eA' := sectionSpace_eq_of_nodes_empty hu'.continuous rfl (reAtlas u' A hch) δ h0 hmono
  have hm : ∀ {x y : sphere3.S}, s(x, y) ∉ sphere3.nodes := fun h => notMem_empty _ h
  refine ⟨ScIso.ofInverse hdA hdA' T S (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
    (fun y hy => ?_), fun η v hv => bunSecOp_isRep hu hN hA hv⟩
  · rw [eA] at hx; rw [eA']
    obtain ⟨η, hc, -, hr⟩ := hx
    exact ⟨_, isCont_bun hu.continuous hN hc, fun x y h => absurd h hm,
      bunSecOp_isRep hu hN hA hr⟩
  · rw [eA'] at hy; rw [eA]
    obtain ⟨ζ, hc, -, hr⟩ := hy
    exact ⟨_, isCont_bun hu'.continuous hN' hc, fun x y h => absurd h hm, hS hr⟩
  · rw [eA] at hx
    obtain ⟨η, -, -, hr⟩ := hx
    have h := hS (bunSecOp_isRep hu hN hA hr)
    have e : (fun y => L' y (L y (η y))) = η := funext fun y => hLL y (η y)
    rw [e] at h
    exact secRep_unique h hr
  · rw [eA'] at hy
    obtain ⟨ζ, -, -, hr⟩ := hy
    have h := bunSecOp_isRep (hch := hch) hu hN hA (hS hr)
    have e : (fun y => L y (L' y (ζ y))) = ζ := funext fun y => hLL' y (ζ y)
    rw [e] at h
    exact secRep_unique h hr

variable (hJ : ∀ y v, jStdMap (u' y) (L y v) = L y (jStdMap (u y) v))
  (hJ' : ∀ y v, jStdMap (u y) (L' y v) = L' y (jStdMap (u' y) v))

include hu hu' hN hN' hLL hLL' hch' hA hJ hJ' in
/-- **The fibres of `W` over `u` and over `u'` are sc-isomorphic** by `ξ ↦ L ∘ ξ`. -/
theorem exists_bunFibIso (hfA : FormsDense jStd A δ h0 hmono)
    (hfA' : FormsDense jStd (reAtlas u' A hch) δ h0 hmono) :
    ∃ K : ScIso (fibreSc jStd A δ h0 hmono hfA)
      (fibreSc jStd (reAtlas u' A hch) δ h0 hmono hfA'),
      ∀ (ξ : Form E2 sphere3) (v : (fibreSc jStd A δ h0 hmono hfA) 0),
        IsFormRep ξ v.1 → IsFormRep (A := reAtlas u' A hch) (fun y => (L y).comp (ξ y))
          (K 0 v).1 := by
  set T := bunFibOp hu hN hA δ h0 hmono
  let S : ScOperator (fibreBlocks (reAtlas u' A hch) δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
    bunFibOp (hch := hch') hu' hN' (discsInCharts_reAtlas hA) δ h0 hmono
  have hS : ∀ {ζ : Form E2 sphere3} {w : (fibreBlocks (reAtlas u' A hch) δ h0 hmono) 0},
      IsFormRep ζ w → IsFormRep (A := A) (fun y => (L' y).comp (ζ y)) (S 0 w) := fun hw =>
    bunFibOp_isFormRep (hch := hch') hu' hN' (discsInCharts_reAtlas hA) hw
  have eA := fibreSpace_eq_formsSub jStd A δ h0 hmono
  have eA' := fibreSpace_eq_formsSub jStd (reAtlas u' A hch) δ h0 hmono
  refine ⟨ScIso.ofInverse hfA hfA' T S (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
    (fun y hy => ?_), fun ξ v hv => bunFibOp_isFormRep hu hN hA hv⟩
  · rw [eA] at hx; rw [eA']
    obtain ⟨ξ, ha, hr⟩ := hx
    exact ⟨_, isAntiOff_bun hJ ha, bunFibOp_isFormRep hu hN hA hr⟩
  · rw [eA'] at hy; rw [eA]
    obtain ⟨ζ, ha, hr⟩ := hy
    exact ⟨_, isAntiOff_bun hJ' ha, hS hr⟩
  · rw [eA] at hx
    obtain ⟨ξ, -, hr⟩ := hx
    have h := hS (bunFibOp_isFormRep hu hN hA hr)
    have e : (fun y => (L' y).comp ((L y).comp (ξ y))) = ξ :=
      funext fun y => ContinuousLinearMap.ext fun v => hLL y _
    rw [e] at h
    exact h.unique hr
  · rw [eA'] at hy
    obtain ⟨ζ, -, hr⟩ := hy
    have h := bunFibOp_isFormRep (hch := hch) hu hN hA (hS hr)
    have e : (fun y => (L y).comp ((L' y).comp (ζ y))) = ζ :=
      funext fun y => ContinuousLinearMap.ext fun v => hLL' y _
    rw [e] at h
    exact h.unique hr

end Iso

end GWMemoir
