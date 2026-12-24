import SFT.Filler.LinearDescent
import SFT.Filler.RetractChart
import SFT.Filler.OrbitNeck
import SFT.Orbit.OrbitPolyfold

/-!
# The splicing core as a chart of the space of maps near a broken periodic orbit

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorems 3.20, 3.53; *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), §11.4 and §18.3.  `Y = yPolyfold D o hβ` is the M-polyfold of maps near a broken orbit, `⊕̄ : V → Y` the gluing map.

* `linK`, `linW`: the coretraction `y ↦ (r, linZD r u)`, `(r, u) = K(y)`, on an open neighbourhood of `∂Z` in `Y`; `node_mem_linW`, **`isScSmoothOn_linK`**,
  **`glueBar_linK`**, `linK_glueBar`, `linK_mem_linCore`.
* `exists_sheet`: the coordinates `(p, h)` on an open subset of `Z_D`.
* **`linChart`**, **`isChart_linChart`**: near every point `(0, u₀)` of `∂Z` the inverse of the gluing map is a chart of `Y`; its image
  is a relatively open subset of `{((r, p), h) | r ≥ 0, π_{(r, p)} h = h}` in the partial quadrant `{r ≥ 0}` of `ℝ × ℝ⁴ × H^{3,δ}(D, ℝ × ℝᴺ)`
  (`linChart_image`, `linChart_symm`).  It is a chart of the structure `yPolyfold`, so it is compatible with the charts given by `coreZD`.
* **`exists_linChart`**: the summary, for every weighted periodic orbit in `ℝᴺ` and every point of `∂Z`.
* **`linProj_eq_orbitNeck`**, `coreLoops`: `π_{(r, p₀ + p)}` is the projection of the data `orbitNeck` for the loops `X = (1, 0), (0, γ₀')`; so the core
  of this chart is the one in `NeckData.isFilledVersion`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT.Filler

open PointedDisk DiskPair

/-! ## 1. The coretraction on `Y` -/

section Coretraction

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (A : AveragingCoordinate (orbitLoop hγ₀)) (B : PhaseNorm (orbitLoop hγ₀)) (hk : (o.k : ℤ) ≠ 0) {ε : ℝ}
  (hε : PhaseRadius (contDiff_orbitLoop hγ₀) B o.k ε)

/-- **The coretraction** `y ↦ (r, linZD r u)`, `(r, u) = K(y)`; the coretraction `K` of the text is used only to find one preimage of `y`. -/
def linK (y : YD D o hβ) : Ico (0 : ℝ) 1 × ZD D o :=
  ((corK hβ hγ₀ A y).1, linZD hγ₀ hβ B hk (corK hβ hγ₀ A y).1 (corK hβ hγ₀ A y).2)

variable (D ε) in
/-- The domain of `linK`. -/
def linW : Set (YD D o hβ) := wSet hβ hγ₀ A ∩ corK hβ hγ₀ A ⁻¹' coreZSmall D hγ₀ ε

theorem isOpen_linW : IsOpen (linW D hγ₀ hβ A ε) :=
  (continuousOn_corK hβ hγ₀ A).isOpen_inter_preimage (isOpen_wSet hβ hγ₀ A) (isOpen_coreZSmall hγ₀ hβ)

include hε in
/-- **The domain contains `∂Z`.** -/
theorem node_mem_linW (u : ZD D o) : YD.node hβ u ∈ linW D hγ₀ hβ A ε := by
  refine ⟨node_mem_wSet hβ hγ₀ A u, ?_⟩
  change corK hβ hγ₀ A (YD.node hβ u) ∈ coreZSmall D hγ₀ ε
  rw [corK_node]
  exact zero_mem_coreZSmall hγ₀ hβ B hε rfl u

include hε in
/-- **It is a section of the gluing map**, with values in `V`. -/
theorem glueBar_linK {y : YD D o hβ} (hy : y ∈ linW D hγ₀ hβ A ε) :
    linK hγ₀ hβ A B hk y ∈ vSet D o ∧ glueBar hβ (linK hγ₀ hβ A B hk y) = y :=
  ⟨linZD_mem_vSet hγ₀ hβ B hk hε hy.2, (glueBar_linZD hγ₀ hβ B hk hε hy.2).trans (glueBar_corK hβ hγ₀ A y)⟩

include hε in
/-- **`K_lin ⊕̄ (r, u) = (r, linZD r u)`.** -/
theorem linK_glueBar {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ coreZSmall D hγ₀ ε) (hy : glueBar hβ q ∈ linW D hγ₀ hβ A ε) :
    linK hγ₀ hβ A B hk (glueBar hβ q) = (q.1, linZD hγ₀ hβ B hk q.1 q.2) := by
  have h1 : (corK hβ hγ₀ A (glueBar hβ q)).1 = q.1 := (rBar_corK hβ hγ₀ A _).trans (rBarY_glueBar hβ q)
  exact Prod.ext h1 (linZD_eq_of_glueBar_eq hγ₀ hβ B hk hε hy.2 hq (glueBar_corK hβ hγ₀ A _))

include hε in
/-- **The values lie in the splicing core.** -/
theorem linK_mem_linCore {y : YD D o hβ} (hy : y ∈ linW D hγ₀ hβ A ε) : linK hγ₀ hβ A B hk y ∈ linCore D hγ₀ hβ B hk :=
  linZD_mem_linCore hγ₀ hβ B hk hε hy.2

include hε in
/-- **The coretraction is sc-smooth** for the structure `yPolyfold`, the points of `∂Z` included. -/
theorem isScSmoothOn_linK : (yPolyfold D o hβ).IsScSmoothOn (izPolyfold D o) (linK hγ₀ hβ A B hk) (linW D hγ₀ hβ A ε) := by
  have h1 := (isScSmoothOn_corK (D := D) hβ hγ₀ A).mono (isOpen_linW (ε := ε) hγ₀ hβ A) inter_subset_left
  have h2 := IsScSmoothOn.comp (isScSmoothMap_fst icoPolyfold (zdPolyfold D o)) h1 (mapsTo_univ _ _)
  have h3 := IsScSmoothOn.comp (isScSmoothOn_linZD hγ₀ hβ B hk hε) h1 fun y hy => hy.2
  exact IsScSmoothOn.prodMk h2 h3

include hε in
/-- **`K_lin ∘ ⊕̄` is sc-smooth** on `V ∩ ⊕̄⁻¹(linW)`: the property of a coretraction in the definition of an imprinting. -/
theorem isScSmoothOn_linK_glueBar : (izPolyfold D o).IsScSmoothOn (izPolyfold D o) (linK hγ₀ hβ A B hk ∘ glueBar hβ)
    (vSet D o ∩ glueBar hβ ⁻¹' linW D hγ₀ hβ A ε) :=
  (isScSmoothOn_yd_iff hβ (isOpen_linW hγ₀ hβ A)).1 (isScSmoothOn_linK hγ₀ hβ A B hk hε)

end Coretraction

/-! ## 2. The coordinates of `Z_D` -/

section Sheet

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)

lemma eq_of_coe_eq {x y : ℝ} (h : (x : S1) = (y : S1)) (h1 : |x - y| < 1) : x = y := by
  have h2 : ((x - y : ℝ) : S1) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
  rw [zsmul_eq_mul, mul_one] at hn
  rw [← hn] at h1
  have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [h3, Int.cast_zero] at hn
  linarith

variable (D) in
/-- **A sheet of the coordinates** `(p, h) ↦ u`: an open set `Θ` which is mapped bijectively to an open set `W` of `Z_D`, with the sc-smooth inverse `κ`. -/
structure Sheet (Θ : Set ((zdSc o) 0)) (W : Set (ZD D o)) (κ : ZD D o → (zdSc o) 0) : Prop where
  isOpen : IsOpen Θ
  smooth : (zdPolyfold D o).IsScSmoothOn (scPolyfold (zdSc o)) κ W
  mem : ∀ u ∈ W, κ u ∈ Θ ∧ zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (κ u) = u
  inv : ∀ v ∈ Θ, zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) v ∈ W ∧
    κ (zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) v) = v

/-- **There is a sheet at every point.** -/
theorem exists_sheet (u₀ : ZD D o) : ∃ Θ W κ, u₀ ∈ W ∧ Sheet D hγ₀ Θ W κ := by
  set x₀ := Classical.arbitrary D.X.Dec
  set y₀ := Classical.arbitrary D.Y.Dec
  obtain ⟨W, κ, hu, hκ, hl⟩ := exists_zdLift_section (o := o) hγ₀ x₀ y₀ u₀
  have hc : Continuous (zdLift (D := D) hγ₀ x₀ y₀) := continuousOn_univ.1 (isScSmoothMap_zdLift hγ₀ x₀ y₀).continuousOn
  have hO : IsOpen (zdLift (D := D) hγ₀ x₀ y₀ ⁻¹' W) := hκ.isOpen.preimage hc
  have hc2 : ContinuousOn (fun v => κ (zdLift hγ₀ x₀ y₀ v)) (zdLift (D := D) hγ₀ x₀ y₀ ⁻¹' W) :=
    hκ.continuousOn.comp hc.continuousOn fun _ hv => hv
  have c1 : Continuous fun v : (zdSc o) 0 => (v.1 : Par4) := continuous_fst
  have c2 : ContinuousOn (fun v => ((κ (zdLift hγ₀ x₀ y₀ v)).1 : Par4)) (zdLift (D := D) hγ₀ x₀ y₀ ⁻¹' W) :=
    continuous_fst.comp_continuousOn hc2
  have q1 : Continuous fun p : Par4 => p.2.2.1 := by fun_prop
  have q2 : Continuous fun p : Par4 => p.2.2.2 := by fun_prop
  have d1 := (((q1.comp_continuousOn c2).sub (q1.comp c1).continuousOn).abs).isOpen_inter_preimage hO (isOpen_Iio (a := (1 : ℝ)))
  have d2 := (((q2.comp_continuousOn c2).sub (q2.comp c1).continuousOn).abs).isOpen_inter_preimage hO (isOpen_Iio (a := (1 : ℝ)))
  refine ⟨_, W, κ, hu, d1.inter d2, hκ, fun u hx => ⟨?_, hl u hx⟩, fun v hv => ⟨hv.1.1, ?_⟩⟩
  · have e : zdLift hγ₀ x₀ y₀ (κ u) = u := hl u hx
    have h1 : zdLift hγ₀ x₀ y₀ (κ u) ∈ W := by rw [e]; exact hx
    refine ⟨⟨h1, ?_⟩, h1, ?_⟩
    · change |((κ (zdLift hγ₀ x₀ y₀ (κ u))).1 : Par4).2.2.1 - ((κ u).1 : Par4).2.2.1| < 1
      rw [e, sub_self, abs_zero]; exact one_pos
    · change |((κ (zdLift hγ₀ x₀ y₀ (κ u))).1 : Par4).2.2.2 - ((κ u).1 : Par4).2.2.2| < 1
      rw [e, sub_self, abs_zero]; exact one_pos
  · obtain ⟨⟨h1, h2⟩, -, h3⟩ := hv
    have e := hl _ h1
    obtain ⟨p, w⟩ := v
    obtain ⟨⟨p', w'⟩, hκv⟩ : ∃ v', κ (zdLift hγ₀ x₀ y₀ (p, w)) = v' := ⟨_, rfl⟩
    change |((κ (zdLift hγ₀ x₀ y₀ (p, w))).1 : Par4).2.2.1 - p.2.2.1| < 1 at h2
    change |((κ (zdLift hγ₀ x₀ y₀ (p, w))).1 : Par4).2.2.2 - p.2.2.2| < 1 at h3
    rw [hκv] at e h2 h3 ⊢
    obtain ⟨⟨e1, e2, e3, e4⟩, e5⟩ := (zdLift_eq_iff hγ₀ x₀ x₀ y₀ y₀ p p' w w').1 e
    simp only [vsub_self, neg_zero, smul_zero, add_zero, sub_zero] at e3 e4 e5
    refine Prod.ext (Prod.ext e1 (Prod.ext e2 (Prod.ext (eq_of_coe_eq e3 h2) (eq_of_coe_eq e4 h3)))) ?_
    exact e5.trans (rotSc_zero_apply _)

end Sheet

/-! ## 3. The chart -/

section Chart

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `r ∈ [0, 1)` as an element of the interval; `0` for the other values. -/
def toIco (r : ℝ) : Ico (0 : ℝ) 1 := if h : r ∈ Ico (0 : ℝ) 1 then ⟨r, h⟩ else ⟨0, le_rfl, one_pos⟩

lemma toIco_coe {r : ℝ} (h : r ∈ Ico (0 : ℝ) 1) : (toIco r : ℝ) = r := by rw [toIco, dif_pos h]

variable (D) in
/-- The point `(r, u)` with the coordinates `((r, p), h)`. -/
def ptZ (x : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0) : Ico (0 : ℝ) 1 × ZD D o :=
  (toIco x.1.1, zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) ((x.1 : ℝ × Par4).2, x.2))

variable (D) in
/-- **The gluing map in the coordinates**: `((r, p), h) ↦ ⊕̄(r, q_p + h)`. -/
def glueC (x : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0) : YD D o hβ := glueBar hβ (ptZ D hγ₀ x)

/-- The partial quadrant `{r ≥ 0}`. -/
def posC (o : WOrbitRN N) : Set ((coreSc N o.δ o.δ_pos.le o.δ_mono) 0) := {x | 0 ≤ (x.1 : ℝ × Par4).1}

theorem isPartialQuadrant_posC : IsPartialQuadrant (coreSc N o.δ o.δ_pos.le o.δ_mono) (posC o) := by
  have h := (isPartialQuadrant_nonneg (W := Par4)).prod_univ (WeightedOrbit.sc o)
  have e : posC o = {q : ℝ × Par4 | 0 ≤ q.1} ×ˢ (univ : Set ((WeightedOrbit.sc o) 0)) := Set.ext fun x => ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  rw [e]; exact h

variable (A : AveragingCoordinate (orbitLoop hγ₀)) (B : PhaseNorm (orbitLoop hγ₀)) (hk : (o.k : ℤ) ≠ 0) {ε : ℝ}
  (hε : PhaseRadius (contDiff_orbitLoop hγ₀) B o.k ε) {Θ : Set ((zdSc o) 0)} {W : Set (ZD D o)} {κ : ZD D o → (zdSc o) 0} (hS : Sheet D hγ₀ Θ W κ)

variable (ε Θ) in
/-- The open set in the coordinates: `r < 1`, the middle curve is small, and `(p, h)` lies in the sheet. -/
def chartΩ : Set ((coreSc N o.δ o.δ_pos.le o.δ_mono) 0) :=
  coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε ∩ {x | (x.1 : ℝ × Par4).1 < 1 ∧ (((x.1 : ℝ × Par4).2, x.2) : (zdSc o) 0) ∈ Θ}

variable (ε W) in
/-- The domain of the chart in `Y`. -/
def chartS : Set (YD D o hβ) := linW D hγ₀ hβ A ε ∩ linK hγ₀ hβ A B hk ⁻¹' (coreZSmall D hγ₀ ε ∩ Prod.snd ⁻¹' W)

/-- The chart map: the coordinates `((r, p), h)` of `linK y`. -/
def chartF (κ : ZD D o → (zdSc o) 0) (y : YD D o hβ) : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0 :=
  ((((linK hγ₀ hβ A B hk y).1 : ℝ), (κ (linK hγ₀ hβ A B hk y).2).1), (κ (linK hγ₀ hβ A B hk y).2).2)


include hS in
theorem isOpen_chartΩ : IsOpen (chartΩ ε Θ) := by
  refine (isOpen_coreSmall o.T ε).inter (IsOpen.inter ?_ ?_)
  · exact isOpen_lt (continuous_fst.comp continuous_fst) continuous_const
  · exact hS.isOpen.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

lemma ptZ_fst {x : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0} (hx : x ∈ chartΩ ε Θ ∩ posC o) :
    ((ptZ D hγ₀ x).1 : ℝ) = (x.1 : ℝ × Par4).1 := toIco_coe ⟨hx.2, hx.1.2.1⟩

include hβ in
lemma ptZ_mem {x : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0} (hx : x ∈ chartΩ ε Θ ∩ posC o) : ptZ D hγ₀ x ∈ coreZSmall D hγ₀ ε := by
  refine (mem_coreZSmall_iff hγ₀ hβ _ _ _ _ _).2 ?_
  rw [toIco_coe ⟨hx.2, hx.1.2.1⟩]; exact hx.1.1

include hε in
/-- The gluing map in the coordinates does not change under `linMap`. -/
lemma glueC_linMap {x : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0} (hx : x ∈ chartΩ ε Θ ∩ posC o) :
    glueC D hγ₀ hβ (linO hγ₀ hβ B hk x) = glueC D hγ₀ hβ x := by
  have h1 := glueBar_linZD hγ₀ hβ B hk hε (ptZ_mem (D := D) hγ₀ hβ hx)
  refine Eq.trans ?_ h1
  have h2 := linZD_zdLift hγ₀ hβ B hk hε (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) hx.2 hx.1.1
  refine congrArg (glueBar hβ) (Prod.ext rfl ?_)
  change _ = linZD hγ₀ hβ B hk (ptZ D hγ₀ x).1 _
  rw [ptZ_fst hγ₀ hx]
  exact h2.symm

/-- The gluing map in the coordinates is sc-smooth. -/
theorem isScSmoothMap_glueC (hC : IsPartialQuadrant (coreSc N o.δ o.δ_pos.le o.δ_mono) (posC o)) (hΩ : IsOpen (chartΩ ε Θ))
    (hne : (chartΩ ε Θ ∩ posC o).Nonempty) :
    ((relOpen_inter hC hΩ).toMPolyfold hne).IsScSmoothMap (yPolyfold D o hβ) fun x => glueC D hγ₀ hβ x := by
  have hv := isScSmoothMap_val (relOpen_inter hC hΩ) hne
  let π₁ : ScOperator (ScBanach.const (ℝ × Par4)) (ScBanach.const ℝ) := ⟨fun _ => ContinuousLinearMap.fst ℝ ℝ Par4, fun _ _ => rfl⟩
  let π₂ : ScOperator (ScBanach.const (ℝ × Par4)) (ScBanach.const Par4) := ⟨fun _ => ContinuousLinearMap.snd ℝ ℝ Par4, fun _ _ => rfl⟩
  have h1 := IsScSmoothOn.comp (isScSmoothMap_op (π₁.comp (fstSc (ScBanach.const (ℝ × Par4)) (WeightedOrbit.sc o)))) hv (mapsTo_univ _ _)
  have h2 := IsScSmoothOn.comp (isScSmoothMap_op (pairOp (π₂.comp (fstSc (ScBanach.const (ℝ × Par4)) (WeightedOrbit.sc o)))
    (sndSc _ _))) hv (mapsTo_univ _ _)
  have h3 := IsScSmoothOn.comp (isScSmoothMap_zdLift (D := D) hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)) h2
    (mapsTo_univ _ _)
  have h4 : ((relOpen_inter hC hΩ).toMPolyfold hne).IsScSmoothOn icoPolyfold (fun x => (ptZ D hγ₀ x.1).1) univ :=
    isScSmoothOn_ico_iff.2 (h1.congr fun x _ => (ptZ_fst hγ₀ x.2).symm)
  exact IsScSmoothOn.comp (isScSmoothOn_glueBar hβ) (IsScSmoothOn.prodMk h4 h3) fun x _ =>
    coreZSmall_subset hγ₀ hβ (ptZ_mem (D := D) hγ₀ hβ x.2)

include hε hS in
lemma chartF_spec {y : YD D o hβ} (hy : y ∈ chartS hγ₀ hβ A B hk ε W) : ptZ D hγ₀ (chartF hγ₀ hβ A B hk κ y) = linK hγ₀ hβ A B hk y := by
  refine Prod.ext (Subtype.ext (toIco_coe (linK hγ₀ hβ A B hk y).1.2)) ?_
  exact (hS.mem _ hy.2.2).2

include hε hS in
/-- **The data of the chart.** -/
theorem retractData (hne : (chartΩ ε Θ ∩ posC o).Nonempty) : RetractData (yPolyfold D o hβ) (posC o) (chartΩ ε Θ)
    (linO hγ₀ hβ B hk) (glueC D hγ₀ hβ) (chartS hγ₀ hβ A B hk ε W) (chartF hγ₀ hβ A B hk κ) := by
  have hΩ := isOpen_chartΩ (ε := ε) hγ₀ hS
  have hd : IsScDomain (coreSc N o.δ o.δ_pos.le o.δ_mono) (chartΩ ε Θ) := Orbit.isScDomain_of_isOpen hΩ
  have hSo : IsOpen (chartS hγ₀ hβ A B hk ε W) := (isScSmoothOn_linK hγ₀ hβ A B hk hε).continuousOn.isOpen_inter_preimage
    (isOpen_linW hγ₀ hβ A) ((isOpen_coreZSmall hγ₀ hβ).inter (hS.smooth.isOpen.preimage continuous_snd))
  refine ⟨isPartialQuadrant_posC, hΩ, hne, ?_, fun x hx => hx.2, fun x hx h1 => ?_, isScSmoothMap_glueC hγ₀ hβ isPartialQuadrant_posC hΩ hne,
    fun x hx _ => glueC_linMap hγ₀ hβ B hk hε hx, ?_, fun y hy => ?_, fun x hx h1 h2 => ?_⟩
  · exact IsScSmooth.comp hd (Orbit.isScDomain_of_isOpen (isOpen_coreSmall o.T ε)) (isScSmooth_linMap hβ (contDiff_orbitLoop hγ₀) hk hε o.δ_pos)
      ((ScOperator.id _).isScSmooth hd) fun x hx => hx.1
  · exact linMap_idem hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos hx.2 ⟨hx.1.1, h1.1⟩
  · have g1 := (isScSmoothOn_linK hγ₀ hβ A B hk hε).mono hSo inter_subset_left
    have g2 := IsScSmoothOn.comp hS.smooth (IsScSmoothOn.comp (isScSmoothMap_snd icoPolyfold (zdPolyfold D o)) g1 (mapsTo_univ _ _))
      fun y hy => hy.2.2
    have g3 := IsScSmoothOn.comp isScSmoothMap_ico_val (IsScSmoothOn.comp (isScSmoothMap_fst icoPolyfold (zdPolyfold D o)) g1
      (mapsTo_univ _ _)) (mapsTo_univ _ _)
    have g4 := IsScSmoothOn.comp (isScSmoothMap_op (fstSc (ScBanach.const Par4) (WeightedOrbit.sc o))) g2 (mapsTo_univ _ _)
    have g5 := IsScSmoothOn.comp (isScSmoothMap_op (sndSc (ScBanach.const Par4) (WeightedOrbit.sc o))) g2 (mapsTo_univ _ _)
    exact isScSmoothOn_sc_pair (IsScSmoothOn.comp (isScSmoothMap_op (constProdOp ℝ Par4)) (isScSmoothOn_sc_pair g3 g4) (mapsTo_univ _ _)) g5
  · obtain ⟨k1, k2⟩ := hS.mem _ hy.2.2
    have h1 := chartF_spec hγ₀ hβ A B hk hε hS hy
    have h2 : (linK hγ₀ hβ A B hk y).2 = zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)
        ((κ (linK hγ₀ hβ A B hk y).2).1, (κ (linK hγ₀ hβ A B hk y).2).2) := k2.symm
    have h3 : ((linK hγ₀ hβ A B hk y).1, (linK hγ₀ hβ A B hk y).2) ∈ coreZSmall D hγ₀ ε := hy.2.1
    have h4 : ((linK hγ₀ hβ A B hk y).1, (linK hγ₀ hβ A B hk y).2) ∈ linCore D hγ₀ hβ B hk := linK_mem_linCore hγ₀ hβ A B hk hε hy.1
    rw [h2] at h3 h4
    have h5 := (mem_coreZSmall_iff hγ₀ hβ _ _ _ _ _).1 h3
    have h6 := (mem_linCore_iff hγ₀ hβ B hk _ _ _ _ _).1 h4
    have h7 : (0 : ℝ) ≤ (linK hγ₀ hβ A B hk y).1 := (linK hγ₀ hβ A B hk y).1.2.1
    refine ⟨⟨⟨h5, (linK hγ₀ hβ A B hk y).1.2.2, k1⟩, h7⟩, ?_, ?_⟩
    · exact (linMap_eq_self_iff hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos (x := chartF hγ₀ hβ A B hk κ y) h7 h5).2 h6.2
    · rw [glueC, h1]; exact (glueBar_linK hγ₀ hβ A B hk hε hy.1).2
  · have h3 := linK_glueBar hγ₀ hβ A B hk hε (ptZ_mem (D := D) hγ₀ hβ hx) h2.1
    have h4 : linZD hγ₀ hβ B hk (ptZ D hγ₀ x).1 (ptZ D hγ₀ x).2 = (ptZ D hγ₀ x).2 := by
      have h5 := linZD_zdLift hγ₀ hβ B hk hε (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) hx.2 hx.1.1
      rw [ptZ_fst hγ₀ hx]
      refine h5.trans ?_
      have h6 : linO hγ₀ hβ B hk ((x.1.1, x.1.2), x.2) = x := h1
      rw [h6]; rfl
    have h5 : linK hγ₀ hβ A B hk (glueC D hγ₀ hβ x) = ptZ D hγ₀ x := h3.trans (Prod.ext rfl h4)
    have h6 : κ (ptZ D hγ₀ x).2 = ((x.1 : ℝ × Par4).2, x.2) := (hS.inv _ hx.1.2.2).2
    rw [chartF, h5, h6, ptZ_fst hγ₀ hx]

/-- **The chart**: on `chartS` it is `y ↦ ((r, p), h)`, the coordinates of `linK y`. -/
def linChart (hne : (chartΩ ε Θ ∩ posC o).Nonempty) : MChart (YD D o hβ) := (retractData hγ₀ hβ A B hk hε hS hne).chart

/-- **It is a chart of the M-polyfold `Y`.** -/
theorem isChart_linChart (hne : (chartΩ ε Θ ∩ posC o).Nonempty) :
    (yPolyfold D o hβ).IsChart (linChart hγ₀ hβ A B hk hε hS hne) := (retractData hγ₀ hβ A B hk hε hS hne).isChart

/-- **The inverse of the chart is the gluing map.** -/
theorem linChart_symm (hne : (chartΩ ε Θ ∩ posC o).Nonempty) (x : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0) :
    (linChart hγ₀ hβ A B hk hε hS hne).symm x = glueC D hγ₀ hβ x := rfl

/-- **The image of the chart is the splicing core** `{((r, p), h) | r ≥ 0, π_{(r, p)} h = h}`, restricted to an open set. -/
theorem linChart_image (hne : (chartΩ ε Θ ∩ posC o).Nonempty) : (linChart hγ₀ hβ A B hk hε hS hne).model.O =
    {x | x ∈ chartΩ ε Θ ∩ posC o ∧ glueC D hγ₀ hβ x ∈ chartS hγ₀ hβ A B hk ε W ∧ projO hγ₀ hβ B hk x.1 x.2 = x.2} := by
  ext x
  refine and_congr_right fun h1 => and_congr_right fun _ => ?_
  exact linMap_eq_self_iff hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos (x := x) h1.2 h1.1.1

include hε hS in
/-- The chart is defined at `(0, u₀)`. -/
theorem node_mem_chartS {u₀ : ZD D o} (hu : u₀ ∈ W) : YD.node hβ u₀ ∈ chartS hγ₀ hβ A B hk ε W ∧ (chartΩ ε Θ ∩ posC o).Nonempty := by
  have h1 : linK hγ₀ hβ A B hk (YD.node hβ u₀) = (⟨0, le_rfl, one_pos⟩, u₀) := by
    have e : (corK hβ hγ₀ A (YD.node hβ u₀)).1 = ⟨0, le_rfl, one_pos⟩ := congrArg Prod.fst (corK_node hβ hγ₀ A u₀)
    refine Prod.ext e ?_
    change linZD hγ₀ hβ B hk (corK hβ hγ₀ A (YD.node hβ u₀)).1 (corK hβ hγ₀ A (YD.node hβ u₀)).2 = u₀
    rw [corK_node]; exact linZD_zero hγ₀ hβ B hk hε u₀
  have h2 : YD.node hβ u₀ ∈ chartS hγ₀ hβ A B hk ε W := by
    refine ⟨node_mem_linW hγ₀ hβ A B hε u₀, ?_⟩
    change linK hγ₀ hβ A B hk (YD.node hβ u₀) ∈ coreZSmall D hγ₀ ε ∩ Prod.snd ⁻¹' W
    rw [h1]
    exact ⟨zero_mem_coreZSmall hγ₀ hβ B hε rfl u₀, hu⟩
  refine ⟨h2, (((0 : ℝ), (κ u₀).1), (κ u₀).2), ⟨?_, one_pos, (hS.mem _ hu).1⟩, le_refl (0 : ℝ)⟩
  exact zero_mem_coreSmall' (contDiff_orbitLoop hγ₀) hε o.T_pos _ _

/-- **Summary**: for every weighted periodic orbit in `ℝᴺ`, all weights, and every `u₀ ∈ Z_D` there are an open set `Ω`, an sc-smooth map `R` on `Ω`
which is a retraction on `Ω ∩ {r ≥ 0}` with the fixed points `{((r, p), h) | π_{(r, p)} h = h}`, and an open neighbourhood `S` of the broken curve
`(0, u₀)` in `Y`, such that the inverse `S → {x ∈ Ω | r ≥ 0, π_{(r, p)} h = h, glueC x ∈ S}` of the gluing map
`glueC : ((r, p), h) ↦ ⊕̄(r, q_p + h)` is a chart of the M-polyfold `Y`. -/
theorem exists_linChart (u₀ : ZD D o) : ∃ (B : PhaseNorm (orbitLoop hγ₀)) (hk : (o.k : ℤ) ≠ 0)
    (Ω : Set ((coreSc N o.δ o.δ_pos.le o.δ_mono) 0)) (R : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0 → (coreSc N o.δ o.δ_pos.le o.δ_mono) 0)
    (S : Set (YD D o hβ)) (F : YD D o hβ → (coreSc N o.δ o.δ_pos.le o.δ_mono) 0)
    (h : RetractData (yPolyfold D o hβ) (posC o) Ω R (glueC D hγ₀ hβ) S F),
    YD.node hβ u₀ ∈ S ∧ (yPolyfold D o hβ).IsChart h.chart ∧
      ∀ x ∈ Ω ∩ posC o, R x = x ↔ projO hγ₀ hβ B hk x.1 x.2 = x.2 := by
  obtain ⟨hk, A, B, ε, -, hε⟩ := nonempty_linData hγ₀
  obtain ⟨Θ, W, κ, hu, hS⟩ := exists_sheet hγ₀ u₀
  obtain ⟨h1, hne⟩ := node_mem_chartS hγ₀ hβ A B hk hε hS hu
  exact ⟨B, hk, _, _, _, _, retractData hγ₀ hβ A B hk hε hS hne, h1, RetractData.isChart _,
    fun x hx => linMap_eq_self_iff hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos (x := x) hx.2 hx.1.1⟩

end Chart

/-! ## 4. The splicing of `orbitNeck` -/

section Neck

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'] {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The projection depends only on the gluing parameter and on the loops `X`, `Y` at the point.** -/
theorem projOp_congr (N : NeckData P (Option (Fin n)) κ) (N' : NeckData P' (Option (Fin n)) κ) {p : P} {p' : P'} (hp : p ∈ N.D ∩ N.C)
    (hp' : p' ∈ N'.D ∩ N'.C) (ha : N'.a p' = N.a p) (hXx : ∀ i j t, N'.Xx.B i j (p', t) = N.Xx.B i j (p, t))
    (hXy : ∀ i j t, N'.Xy.B i j (p', t) = N.Xy.B i j (p, t)) (hYx : ∀ j i t, N'.Yx.B j i (p', t) = N.Yx.B j i (p, t))
    (h : (orbitSc n δ h0 hmono) 0) :
    swapSc n δ h0 hmono 0 (N'.projOp (ℓ := 3) (by norm_num) δ h0 hmono hβ p' 0 (unswapSc n δ h0 hmono 0 h)) =
      swapSc n δ h0 hmono 0 (N.projOp (ℓ := 3) (by norm_num) δ h0 hmono hβ p 0 (unswapSc n δ h0 hmono 0 h)) := by
  by_cases ha0 : N.a p = 0
  · rw [N.projOp_of_zero (ℓ := 3) (by norm_num) hβ ha0, N'.projOp_of_zero (ℓ := 3) (by norm_num) hβ (ha.trans ha0)]
  have ha0' : N'.a p' ≠ 0 := by rwa [ha]
  have key : ∀ {b c : ℂ} (e : b = c) (hb : b ≠ 0) (hc : c ≠ 0) (hb' : ‖b‖ < 1 / 4) (hc' : ‖c‖ < 1 / 4) (t : S1),
      midVal hb hb' h t = midVal hc hc' h t := by rintro b _ rfl _ _ _ _ _; rfl
  have hl : N'.lam (ℓ := 3) (by norm_num) δ h0 hmono p' 0 (unswapSc n δ h0 hmono 0 h) =
      N.lam (ℓ := 3) (by norm_num) δ h0 hmono p 0 (unswapSc n δ h0 hmono 0 h) := funext fun j => by
    rw [lam_mid N ha0 (N.small p hp.1) (fun i j t => N.match_Y p hp ha0 j i t) h j,
      lam_mid N' ha0' (N'.small p' hp'.1) (fun i j t => N'.match_Y p' hp' ha0' j i t) h j]
    refine intervalIntegral.integral_congr fun t _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hYx, key ha ha0' ha0]
  have g1 : ∀ (b c : ℂ) (e : b = c) (z : HalfP) (S : ℝ) (i : Option (Fin n)),
      (if hz : z.1.1 ≤ glLength b then F3 (β (z.1.1 - glLength b / 2)) * (crd i (glueVal β b h z hz) - S) else 0) =
        if hz : z.1.1 ≤ glLength c then F3 (β (z.1.1 - glLength c / 2)) * (crd i (glueVal β c h z hz) - S) else 0 := by
    rintro b _ rfl z S i; rfl
  have g2 : ∀ (b c : ℂ) (e : b = c) (z : HalfN) (S : ℝ) (i : Option (Fin n)),
      (if hz : -glLength b ≤ z.1.1 then F3 (β (-z.1.1 - glLength b / 2)) *
        (crd i (glueVal β b h (upPt (glLength b) (glTwist b : S1) z hz) (upPt_le hz)) - S) else 0) =
      if hz : -glLength c ≤ z.1.1 then F3 (β (-z.1.1 - glLength c / 2)) *
        (crd i (glueVal β c h (upPt (glLength c) (glTwist c : S1) z hz) (upPt_le hz)) - S) else 0 := by
    rintro b _ rfl z S i; rfl
  refine val_ext (funext fun z => crd_ext fun i => ?_) (funext fun z => crd_ext fun i => ?_)
  · obtain ⟨t, ht⟩ := coeCircle_surj z.2
    rw [valP_projOp N hβ ha0 (N.small p hp.1) h z ht.symm i, valP_projOp N' hβ ha0' (N'.small p' hp'.1) h z ht.symm i, hl]
    simp only [hXx]
    exact g1 _ _ ha z _ i
  · obtain ⟨t, ht⟩ := coeCircle_surj z.2
    rw [valN_projOp N hβ ha0 (N.small p hp.1) h z ht.symm i, valN_projOp N' hβ ha0' (N'.small p' hp'.1) h z ht.symm i, hl]
    simp only [hXy]
    exact g2 _ _ ha z _ i

variable {γ : C(S1, RN n)} (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (B : PhaseNorm γ)

/-- **The loops along `γ₀`**: `X = (1, 0), (0, γ₀')`, `Y = (1, 0), (0, γ₀' / ‖γ₀'‖²)`, with any `J`, `S`. -/
structure IsCoreLoops (L : OrbitLoops (Option (Fin n)) (Fin 2)) : Prop where
  X_zero : ∀ i u, L.X i 0 u = if i = none then 1 else 0
  X_one : ∀ i u, L.X i 1 u = tgtForm n i (loopVel γ u)
  Y_zero : ∀ i u, L.Y 0 i u = if i = none then 1 else 0
  Y_one : ∀ i u, L.Y 1 i u = B.ρ 0 * tgtForm n i (loopVel γ u)

/-- **The splicing of this folder is the one of `orbitNeck`**: `π_{(r, p₀ + p)}` is `projOp` for the data `orbitNeck` at the
parameter `(r, p)`, `r ≥ 0`. -/
theorem linProj_eq_orbitNeck {k : ℤ} (hk : k ≠ 0) (T : ℝ) {L : OrbitLoops (Option (Fin n)) (Fin 2)} (hL : IsCoreLoops B L) (p₀ : Par4)
    {v : ℝ × Par4} (hv : v ∈ (orbitNeck L hk T p₀).D) (hr : 0 ≤ v.1) (h : (orbitSc n δ h0 hmono) 0) :
    linProj hβ hγ B hk T (cenPar p₀ v) h =
      swapSc n δ h0 hmono 0 ((orbitNeck L hk T p₀).projOp (ℓ := 3) (by norm_num) δ h0 hmono hβ v 0 (unswapSc n δ h0 hmono 0 h)) := by
  have hB : |(0 : ℝ)| < B.η := by rw [abs_zero]; exact B.η_pos
  refine projOp_congr hβ (orbitNeck L hk T p₀) (shiftNeck hγ B T hk) (p := v) (p' := (cenPar p₀ v, 0)) ⟨hv, hr⟩ ⟨⟨hv, hB⟩, hr⟩ rfl
    (fun i j t => ?_) (fun i j t => ?_) (fun j i t => ?_) h
  · fin_cases j
    · exact (hL.X_zero i _).symm
    · refine Eq.trans ?_ (hL.X_one i _).symm
      exact congrArg (tgtForm n i) (velAverage_zero _ _)
  · fin_cases j
    · exact (hL.X_zero i _).symm
    · refine Eq.trans ?_ (hL.X_one i _).symm
      exact congrArg (tgtForm n i) (velAverage_zero _ _)
  · fin_cases j
    · exact (hL.Y_zero i _).symm
    · refine Eq.trans ?_ (hL.Y_one i _).symm
      exact congrArg (fun u => B.ρ 0 * tgtForm n i (loopVel γ u)) (add_zero _)

variable (S J : Option (Fin n) → Option (Fin n) → ℝ → ℝ)

/-- **Such loops exist**, for all smooth periodic `J`, `S`. -/
def coreLoops (hJ : ∀ i j, ContDiff ℝ ∞ (J i j)) (hS : ∀ i j, ContDiff ℝ ∞ (S i j)) (pJ : ∀ i j, Function.Periodic (J i j) 1)
    (pS : ∀ i j, Function.Periodic (S i j) 1) : OrbitLoops (Option (Fin n)) (Fin 2) where
  J := J
  S := S
  X i j u := if j = 0 then (if i = none then 1 else 0) else tgtForm n i (loopVel γ u)
  Y j i u := if j = 0 then (if i = none then 1 else 0) else B.ρ 0 * tgtForm n i (loopVel γ u)
  smooth_J := hJ
  smooth_S := hS
  smooth_X i j := by
    split_ifs
    · exact contDiff_const
    · exact contDiff_const
    · exact (tgtForm n i).contDiff.comp (contDiff_loopVel hγ)
  smooth_Y j i := by
    split_ifs
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const.mul ((tgtForm n i).contDiff.comp (contDiff_loopVel hγ))
  periodic_J := pJ
  periodic_S := pS
  periodic_X i j u := by simp only [loopVel_add_one]
  periodic_Y j i u := by simp only [loopVel_add_one]
  dual i j := by
    have h1 : ∫ u in Ioc (0 : ℝ) 1, inner ℝ (loopVel γ u) (loopVel γ u) = velG γ 0 := by
      rw [velG, intervalIntegral.integral_of_le zero_le_one]
      simp only [velAverage_zero, add_zero]
    fin_cases i <;> fin_cases j
    · simp
    · simp [tgtForm]
    · simp [tgtForm]
    · have h2 : ∀ u : ℝ, ∑ l, (B.ρ 0 * tgtForm n l (loopVel γ u)) * tgtForm n l (loopVel γ u) =
          B.ρ 0 * inner ℝ (loopVel γ u) (loopVel γ u) := fun u => by
        rw [← sum_tgtForm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hB : |(0 : ℝ)| < B.η := by rw [abs_zero]; exact B.η_pos
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false, h2]
      rw [MeasureTheory.integral_const_mul, h1, B.eq _ hB]; simp

theorem isCoreLoops_coreLoops (hJ : ∀ i j, ContDiff ℝ ∞ (J i j)) (hS : ∀ i j, ContDiff ℝ ∞ (S i j))
    (pJ : ∀ i j, Function.Periodic (J i j) 1) (pS : ∀ i j, Function.Periodic (S i j) 1) :
    IsCoreLoops B (coreLoops hγ B S J hJ hS pJ pS) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Neck

end SFT.Filler
