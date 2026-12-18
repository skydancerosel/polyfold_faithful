import GWMemoir.P1OrChartCov
import GWMemoir.P1BunSm
import GWMemoir.P1FinalBd

/-!
# The orientation of the Cauchy–Riemann section on the smooth chart of `Z_{0,3}(ℙ¹, [ℙ¹])`:
reduction to the Möbius stratum

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), with
genus `0`, three marked points and `Q = ℙ¹ = S²`, read through the 2021 book, Definition 6.6.16
(p. 225) and the remarks after Theorem 6.6.17 (p. 275), on the smooth chart
`O_sm = Conf₃(S²) × (H₀ ∩ B_r)` with the trivial bundle `O_sm × F₀` and the section
`(p, ξ) ↦ s2F ξ` of `GWMemoir.P1BunSm`.

`Conf₃(S²)` is connected but not simply connected, so an orientation cannot be propagated from
one point alone; the ball factor is contracted instead.

## Standing hypotheses on the smooth chart

* `p1Or_isTame` (`d ≡ 0`, `p1_degIndex_sm`), `p1Or_bump` (sc-smooth bump functions,
  `p1_chartGood_sm`), **`p1Or_fredholmTame`** (the section is sc-Fredholm with tame germs, from
  Propositions 4.7, 4.23, 4.25, `isScFredholmSection_of_chartProps`), `p1Or_twoPointed`;
  `p1OrL`: the local transport `Γ_f` of the section (Theorem 6.6.13).

## The radial deformation

* `p1SmScale t (p, ξ) = (p, t ξ)`; `p1SmScale_mem_smoothSet`.
* **`p1SmHtpy`**: `(t, (p, ξ)) ↦ (p, t ξ)` as a continuous map `[0, 1] × O_∞ → O_∞` (the
  topology of `O_∞` is that of Theorem 2.3.10, through the levels; continuity is checked in the
  product charts, `continuousAt_levelLift_comp`, `continuousAt_of_levelLift`).
  `p1SmHtpy_one` (`H₁ = id`), `p1SmHtpy_stat` (the identity on `Conf₃ × {0}` for every `t`),
  `p1SmHtpy_zero`.

## Main results

* **`p1_sm_contOr_iff`** (B1 on the smooth chart, reduced to the Möbius stratum): an
  orientation `o₀` agrees on `Conf₃ × {0}` with a continuous orientation over `O_sm` iff
  `(p, ξ) ↦ ((p, 0), o₀(p, 0))` is continuous (`OrCov.exists_isContOrOn_univ_iff`).
* **`p1_sm_sectionOr_iff`**: the same with an orientation in the sense of Definition 6.6.16
  (`IsSectionOrientation`).
* `p1OrSm_witness`: the hypotheses (`0 < δ₀`, `r ≤ s2RegRad A`, `r ≤ p1SmRad`) can be met.

## What is not formalized here

The continuity along `Conf₃ × {0}` of the orientation read from `p1OrEv` at the solutions
(option (B), B2) is the remaining input: it needs the comparison of `p1OrEv` under the changes
of the charts of `Conf₃` and the continuity of the kernel orientation of a continuous
orientation along the solutions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Metric

noncomputable section

namespace GWMemoir

open Polyfold

universe u

/-! ## 1. Continuity into a level, checked in a chart -/

section Level

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}

/-- A map into the level `X_m` composed with the chart lift `x ↦ φ(x) ∈ E_m` is continuous at a
point whose image lies in the chart domain. -/
theorem continuousAt_levelLift_comp {Z : Type*} [TopologicalSpace Z] {m : ℕ} {φ : MChart X}
    (hφ : PX.IsChart φ) {F : Z → PX.Level m} {z₀ : Z} (hF : ContinuousAt F z₀)
    (hz₀ : PX.levelVal m (F z₀) ∈ φ.source) :
    ContinuousAt (fun z => MPolyfold.levelLift φ m (PX.levelVal m (F z))) z₀ := by
  classical
  set S : Set (PX.Level m) := PX.levelVal m ⁻¹' φ.source with hSdef
  have hS : IsOpen S := φ.isOpen_source.preimage (PX.continuous_levelVal m)
  have hev : ∀ᶠ z in 𝓝 z₀, F z ∈ S := hF.preimage_mem_nhds (hS.mem_nhds hz₀)
  let G : Z → S := fun z => if h : F z ∈ S then ⟨F z, h⟩ else ⟨F z₀, hz₀⟩
  have hGv : (fun z => (G z : PX.Level m)) =ᶠ[𝓝 z₀] F := by
    filter_upwards [hev] with z hz
    simp only [G, dif_pos hz]
  have hG : ContinuousAt G z₀ :=
    (Topology.IsInducing.subtypeVal.continuousAt_iff).2 (hF.congr hGv.symm)
  have he := (PX.isEmbedding_levelLift hφ m).continuous
  refine (he.continuousAt.comp hG).congr ?_
  filter_upwards [hev] with z hz
  simp only [Function.comp_apply, G, dif_pos hz]

/-- A map into the level `X_m` which near `z₀` takes values in the chart domain is continuous at
`z₀` if its chart lift is. -/
theorem continuousAt_of_levelLift {Z : Type*} [TopologicalSpace Z] {m : ℕ} {φ : MChart X}
    (hφ : PX.IsChart φ) {F : Z → PX.Level m} {z₀ : Z}
    (hev : ∀ᶠ z in 𝓝 z₀, PX.levelVal m (F z) ∈ φ.source)
    (hc : ContinuousAt (fun z => MPolyfold.levelLift φ m (PX.levelVal m (F z))) z₀) :
    ContinuousAt F z₀ := by
  classical
  set S : Set (PX.Level m) := PX.levelVal m ⁻¹' φ.source with hSdef
  have hz₀ : F z₀ ∈ S := hev.self_of_nhds
  let G : Z → S := fun z => if h : F z ∈ S then ⟨F z, h⟩ else ⟨F z₀, hz₀⟩
  have hGv : (fun z => (G z : PX.Level m)) =ᶠ[𝓝 z₀] F := by
    filter_upwards [hev] with z hz
    simp only [G, dif_pos (show F z ∈ S from hz)]
  have he := PX.isEmbedding_levelLift hφ m
  have hG : ContinuousAt G z₀ := by
    refine he.isInducing.continuousAt_iff.2 (hc.congr ?_)
    filter_upwards [hev] with z hz
    simp only [Function.comp_apply, G, dif_pos (show F z ∈ S from hz)]
  exact (continuous_subtype_val.continuousAt.comp hG).congr hGv

end Level

/-! ## 2. The radial deformation of `O_sm` -/

section Htpy

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)

lemma p1SmScale_mem (t : unitInterval) (ξ : p1SmB hA δ h0 hmono r) :
    (t : ℝ) • (ξ : (p1H0 hA δ h0 hmono) 0) ∈ p1SmB hA δ h0 hmono r := by
  have hξ := mem_ball_zero_iff.1 ξ.2
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  calc (t : ℝ) * ‖(ξ : (p1H0 hA δ h0 hmono) 0)‖ ≤ 1 * ‖(ξ : (p1H0 hA δ h0 hmono) 0)‖ :=
        mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
    _ = _ := one_mul _
    _ < r := hξ

/-- **`(p, ξ) ↦ (p, t ξ)`** on `O_sm = Conf₃ × B_r`, `t ∈ [0, 1]`. -/
def p1SmScale (t : unitInterval) (z : p1SmO hA δ h0 hmono r) : p1SmO hA δ h0 hmono r :=
  (z.1, ULift.up ⟨(t : ℝ) • (z.2.down : (p1H0 hA δ h0 hmono) 0),
    p1SmScale_mem hA δ h0 hmono t z.2.down⟩)

lemma p1SmScale_fst (t : unitInterval) (z : p1SmO hA δ h0 hmono r) :
    (p1SmScale hA δ h0 hmono t z).1 = z.1 := rfl

lemma p1SmScale_one (z : p1SmO hA δ h0 hmono r) : p1SmScale hA δ h0 hmono 1 z = z := by
  obtain ⟨p, ⟨ξ⟩⟩ := z
  simp [p1SmScale]

lemma p1SmScale_zero_zero (t : unitInterval) (z : p1SmO hA δ h0 hmono r) :
    p1SmScale hA δ h0 hmono t (p1SmScale hA δ h0 hmono 0 z) = p1SmScale hA δ h0 hmono 0 z := by
  obtain ⟨p, ⟨ξ⟩⟩ := z
  simp [p1SmScale]

lemma p1SmScale_mem_source_iff (t : unitInterval) (p : p1Conf3) (z : p1SmO hA δ h0 hmono r) :
    p1SmScale hA δ h0 hmono t z ∈ (p1SmChart hA δ h0 hmono hr p).source ↔
      z ∈ (p1SmChart hA δ h0 hmono hr p).source := by
  change (z.1 ∈ _ ∧ _ ∈ (univ : Set _)) ↔ (z.1 ∈ _ ∧ _ ∈ (univ : Set _))
  simp

lemma p1SmChart_scale (t : unitInterval) (p : p1Conf3) (z : p1SmO hA δ h0 hmono r) :
    p1SmChart hA δ h0 hmono hr p (p1SmScale hA δ h0 hmono t z) =
      ((p1SmChart hA δ h0 hmono hr p z).1, (t : ℝ) • (p1SmChart hA δ h0 hmono hr p z).2) := rfl

/-- The level lift of `(p, t ξ)` in the product chart is `(c, t η)` for the lift `(c, η)` of
`(p, ξ)`. -/
lemma levelLift_p1SmScale {m : ℕ} (t : unitInterval) (p : p1Conf3) {z : p1SmO hA δ h0 hmono r}
    (hz : z ∈ (p1SmChart hA δ h0 hmono hr p).source)
    (hzm : z ∈ (p1SmPoly hA δ h0 hmono hr).levelSet m)
    (hzm' : p1SmScale hA δ h0 hmono t z ∈ (p1SmPoly hA δ h0 hmono hr).levelSet m) :
    MPolyfold.levelLift (p1SmChart hA δ h0 hmono hr p) m (p1SmScale hA δ h0 hmono t z) =
      ((MPolyfold.levelLift (p1SmChart hA δ h0 hmono hr p) m z).1,
        (t : ℝ) • (MPolyfold.levelLift (p1SmChart hA δ h0 hmono hr p) m z).2) := by
  have hφ := p1SmChart_isChart hA δ h0 hmono hr p
  have hz' := (p1SmScale_mem_source_iff hA δ h0 hmono hr t p z).2 hz
  apply (p1SmChart hA δ h0 hmono hr p).model.E.toBase_injective m
  rw [(p1SmPoly hA δ h0 hmono hr).toBase_levelLift hφ hz' hzm', p1SmChart_scale]
  have h1 := (p1SmPoly hA δ h0 hmono hr).toBase_levelLift hφ hz hzm
  rw [← h1]
  erw [ScBanach.prod_toBase, ScBanach.prod_toBase]
  simp only [map_smul]
  rfl

lemma p1SmScale_mem_levelSet {m : ℕ} (t : unitInterval) {z : p1SmO hA δ h0 hmono r}
    (hz : z ∈ (p1SmPoly hA δ h0 hmono hr).levelSet m) :
    p1SmScale hA δ h0 hmono t z ∈ (p1SmPoly hA δ h0 hmono hr).levelSet m := by
  have hφ := p1SmChart_isChart hA δ h0 hmono hr z.1
  have hx := mem_p1SmChart_source hA δ h0 hmono hr z
  have hx' := (p1SmScale_mem_source_iff hA δ h0 hmono hr t z.1 z).2 hx
  obtain ⟨y, hy⟩ := ((p1SmPoly hA δ h0 hmono hr).mem_levelSet_iff hφ hx).1 hz
  refine ((p1SmPoly hA δ h0 hmono hr).mem_levelSet_iff hφ hx').2 ⟨(y.1, (t : ℝ) • y.2), ?_⟩
  rw [p1SmChart_scale, ← hy]
  erw [ScBanach.prod_toBase, ScBanach.prod_toBase]
  simp only [map_smul]
  rfl

lemma p1SmScale_mem_smoothSet (t : unitInterval) {z : p1SmO hA δ h0 hmono r}
    (hz : z ∈ (p1SmPoly hA δ h0 hmono hr).smoothSet) :
    p1SmScale hA δ h0 hmono t z ∈ (p1SmPoly hA δ h0 hmono hr).smoothSet :=
  mem_iInter.2 fun m => p1SmScale_mem_levelSet hA δ h0 hmono hr t (mem_iInter.1 hz m)

/-- **The radial deformation of `O_sm`**: `(t, (p, ξ)) ↦ (p, t ξ)` on the smooth points, as a
continuous map `[0, 1] × O_∞ → O_∞`. -/
def p1SmHtpy :
    C(unitInterval × (p1SmPoly hA δ h0 hmono hr).SmoothLevel,
      (p1SmPoly hA δ h0 hmono hr).SmoothLevel) where
  toFun q := (p1SmPoly hA δ h0 hmono hr).smoothMk
    (p1SmScale hA δ h0 hmono q.1 ((p1SmPoly hA δ h0 hmono hr).smoothVal q.2))
    (p1SmScale_mem_smoothSet hA δ h0 hmono hr q.1 ((p1SmPoly hA δ h0 hmono hr).smoothVal_mem q.2))
  continuous_toFun := by
    set PX := p1SmPoly hA δ h0 hmono hr with hPX
    refine continuous_induced_rng.2 (continuous_pi fun m => ?_)
    refine continuous_iff_continuousAt.2 fun q₀ => ?_
    set p₀ := (PX.smoothVal q₀.2).1 with hp₀
    have hφ := p1SmChart_isChart hA δ h0 hmono hr p₀
    have hsrc : ∀ᶠ q in 𝓝 q₀, PX.smoothVal q.2 ∈ (p1SmChart hA δ h0 hmono hr p₀).source :=
      (PX.continuous_smoothVal.comp continuous_snd).continuousAt.preimage_mem_nhds
        ((p1SmChart hA δ h0 hmono hr p₀).isOpen_source.mem_nhds
          (mem_p1SmChart_source hA δ h0 hmono hr _))
    refine continuousAt_of_levelLift hφ (hsrc.mono fun q hq =>
      (p1SmScale_mem_source_iff hA δ h0 hmono hr q.1 p₀ _).2 hq) ?_
    -- the chart lift of `x`, continuous at `q₀.2`
    have hL : ContinuousAt (fun x : PX.SmoothLevel =>
        MPolyfold.levelLift (p1SmChart hA δ h0 hmono hr p₀) m
          (PX.levelVal m (PX.smoothIncl x m))) q₀.2 :=
      continuousAt_levelLift_comp hφ (PX.continuous_smoothIncl m).continuousAt
        (mem_p1SmChart_source hA δ h0 hmono hr _)
    have hL2 := hL.comp (f := Prod.snd) continuous_snd.continuousAt
    have hpair : ContinuousAt (fun q : unitInterval × PX.SmoothLevel =>
        (((MPolyfold.levelLift (p1SmChart hA δ h0 hmono hr p₀) m (PX.smoothVal q.2)).1,
          (q.1 : ℝ) • (MPolyfold.levelLift (p1SmChart hA δ h0 hmono hr p₀) m
            (PX.smoothVal q.2)).2) : (p1SmChart hA δ h0 hmono hr p₀).model.E m)) q₀ :=
      hL2.fst.prodMk ((continuous_subtype_val.comp continuous_fst).continuousAt.smul hL2.snd)
    refine hpair.congr ?_
    filter_upwards [hsrc] with q hq
    exact (levelLift_p1SmScale hA δ h0 hmono hr q.1 p₀ hq
      (mem_iInter.1 (PX.smoothVal_mem q.2) m)
      (mem_iInter.1 (p1SmScale_mem_smoothSet hA δ h0 hmono hr q.1 (PX.smoothVal_mem q.2)) m)).symm

lemma p1SmHtpy_val (q : unitInterval × (p1SmPoly hA δ h0 hmono hr).SmoothLevel) :
    (p1SmPoly hA δ h0 hmono hr).smoothVal (p1SmHtpy hA δ h0 hmono hr q) =
      p1SmScale hA δ h0 hmono q.1 ((p1SmPoly hA δ h0 hmono hr).smoothVal q.2) := rfl

/-- `H(1, ·) = id`. -/
lemma p1SmHtpy_one (x : (p1SmPoly hA δ h0 hmono hr).SmoothLevel) :
    p1SmHtpy hA δ h0 hmono hr (1, x) = x := by
  apply Subtype.ext
  exact p1SmScale_one hA δ h0 hmono _

/-- `H(t, ·)` is the identity on the points `(p, 0)` of the Möbius stratum. -/
lemma p1SmHtpy_stat (x : (p1SmPoly hA δ h0 hmono hr).SmoothLevel) (t : unitInterval) :
    p1SmHtpy hA δ h0 hmono hr (t, p1SmHtpy hA δ h0 hmono hr (0, x)) =
      p1SmHtpy hA δ h0 hmono hr (0, x) := by
  apply Subtype.ext
  exact p1SmScale_zero_zero hA δ h0 hmono t _

/-- `H(0, (p, ξ)) = (p, 0)`. -/
lemma p1SmHtpy_zero (x : (p1SmPoly hA δ h0 hmono hr).SmoothLevel) :
    (p1SmPoly hA δ h0 hmono hr).smoothVal (p1SmHtpy hA δ h0 hmono hr (0, x)) =
      (((p1SmPoly hA δ h0 hmono hr).smoothVal x).1, ULift.up ⟨0, mem_ball_self hr⟩) := by
  change (_, _) = (_, _)
  simp

end Htpy

/-! ## 3. The standing hypotheses on the smooth chart and the reduction -/

section Or

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

/-- The strong bundle `O_sm × F₀` of the smooth chart. -/
abbrev p1OrBun := (p1BunData_sm hA δ h0 hmono (ΨS)).B

/-- The Cauchy–Riemann section `(p, ξ) ↦ s2F ξ` of `O_sm × F₀`. -/
abbrev p1OrSec :=
  fun z : (ΨS).O => (p1BunData_sm hA δ h0 hmono (ΨS)).lift z (p1G_sm hA G δ h0 hmono hr hrR d z)

/-- **`O_sm` has no boundary**: it is tame (`d ≡ 0`). -/
theorem p1Or_isTame : (ΨS).P.IsTame :=
  (ΨS).P.isTame_of_degIndex_eq_zero (p1_degIndex_sm hA δ h0 hmono hr)

/-- **`O_sm` admits sc-smooth bump functions** (`p1_chartGood_sm`). -/
theorem p1Or_bump : (ΨS).P.AdmitsBumpFunctions :=
  MPolyfold.admitsBumpFunctions_of_quadDominated fun x => by
    obtain ⟨-, φ, hφ, hx, hq⟩ := p1_chartGood_sm hA δ h0 hmono hr x
    exact ⟨φ, hφ, hx, hq⟩

include hδ hrS in
/-- **The section of the smooth chart is sc-Fredholm with tame germs** (Propositions 4.7, 4.23,
4.25, `isScFredholmSection_of_chartProps`). -/
theorem p1Or_fredholmTame :
    (p1OrBun hA δ h0 hmono hr hrR d).IsScFredholmSectionTame
      (p1OrSec hA G δ h0 hmono hr hrR d) :=
  (isScFredholmSection_of_chartProps (p1_h47_sm hA G δ h0 hmono hrR d hδ hrS)
    (p1_hch_sm hA G δ h0 hmono hrR d hδ hrS)).2

/-- Every `Or_x^f` on the smooth chart has two elements. -/
theorem p1Or_twoPointed :
    IsTwoPointed (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection :=
  isTwoPointed_of_hasScPlusSectionsThrough (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS)
    (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough

/-- **The local transport `Γ_f` of the section of the smooth chart** (Theorem 6.6.13). -/
abbrev p1OrL :
    LocalTransport (ΨS).P fun x hs => Orx (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection x hs :=
  haveI := paracompactSpace_rn_prod (ΨS).P
  haveI := paracompactSpace_rn_pullback (p1OrBun hA δ h0 hmono hr hrR d)
  haveI := paracompactSpace_rn_rn_prod (ΨS).P
  haveI := paracompactSpace_rn_rn_pullback (p1OrBun hA δ h0 hmono hr hrR d)
  orLocalTransport (p1Or_isTame hA δ h0 hmono hr hrR d) (p1Or_bump hA δ h0 hmono hr hrR d)
    (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS)
    (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough

/-- **B1 on the smooth chart, reduced to the Möbius stratum**: an orientation `o₀` of the
section of `O_sm` agrees at the points `(p, 0)` with a continuous orientation over `O_sm`
(carried along by `Γ_f` on every sc-smooth path) iff `(p, ξ) ↦ ((p, 0), o₀(p, 0))` is continuous
for the topology of Theorem 6.6.17.  The ball factor is contracted (`p1SmHtpy`) and the
orientation is lifted along the contraction (`OrCov.exists_isContOrOn_univ_iff`). -/
theorem p1_sm_contOr_iff
    (o₀ : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy) :
    (∃ o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d)
        (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy,
      IsContOrOn (p1OrL hA G δ h0 hmono hr hrR d hδ hrS) univ o ∧
        ∀ x : (ΨS).P.SmoothLevel,
          o ((ΨS).P.smoothVal (p1SmHtpy hA δ h0 hmono hr (0, x))) ((ΨS).P.smoothVal_mem _) =
            o₀ ((ΨS).P.smoothVal (p1SmHtpy hA δ h0 hmono hr (0, x))) ((ΨS).P.smoothVal_mem _)) ↔
      @Continuous _ _ _ (orTopology (p1OrL hA G δ h0 hmono hr hrR d hδ hrS))
        fun x => orSec o₀ (p1SmHtpy hA δ h0 hmono hr (0, x)) :=
  OrCov.exists_isContOrOn_univ_iff (p1OrL hA G δ h0 hmono hr hrR d hδ hrS)
    (p1Or_twoPointed hA G δ h0 hmono hr hrR d hδ hrS) (p1SmHtpy hA δ h0 hmono hr)
    (p1SmHtpy_one hA δ h0 hmono hr) (fun x t => p1SmHtpy_stat hA δ h0 hmono hr x t) o₀

/-- `o` is an orientation of the section of `O_sm` in the sense of Definition 6.6.16. -/
abbrev P1SmIsSectionOr
    (o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy) : Prop :=
  haveI := paracompactSpace_rn_prod (ΨS).P
  haveI := paracompactSpace_rn_pullback (p1OrBun hA δ h0 hmono hr hrR d)
  IsSectionOrientation (p1OrSec hA G δ h0 hmono hr hrR d)
    (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection o

/-- **B1 on the smooth chart in the form of Definition 6.6.16**: `o₀` agrees at the points
`(p, 0)` with an orientation of the section of `O_sm` (`IsSectionOrientation`) iff
`(p, ξ) ↦ ((p, 0), o₀(p, 0))` is continuous. -/
theorem p1_sm_sectionOr_iff
    (o₀ : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy) :
    (∃ o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d)
        (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy,
      P1SmIsSectionOr hA G δ h0 hmono hr hrR d hδ hrS o ∧
        ∀ x : (ΨS).P.SmoothLevel,
          o ((ΨS).P.smoothVal (p1SmHtpy hA δ h0 hmono hr (0, x))) ((ΨS).P.smoothVal_mem _) =
            o₀ ((ΨS).P.smoothVal (p1SmHtpy hA δ h0 hmono hr (0, x))) ((ΨS).P.smoothVal_mem _)) ↔
      @Continuous _ _ _ (orTopology (p1OrL hA G δ h0 hmono hr hrR d hδ hrS))
        fun x => orSec o₀ (p1SmHtpy hA δ h0 hmono hr (0, x)) := by
  have := paracompactSpace_rn_prod (ΨS).P
  have := paracompactSpace_rn_pullback (p1OrBun hA δ h0 hmono hr hrR d)
  have := paracompactSpace_rn_rn_prod (ΨS).P
  have := paracompactSpace_rn_rn_pullback (p1OrBun hA δ h0 hmono hr hrR d)
  rw [← p1_sm_contOr_iff hA G δ h0 hmono hr hrR d hδ hrS o₀]
  have key : ∀ o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy,
      IsSectionOrientation (p1OrSec hA G δ h0 hmono hr hrR d)
          (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection o ↔
        IsContOrOn (p1OrL hA G δ h0 hmono hr hrR d hδ hrS) univ o := fun o =>
    (isSectionOrientation_iff_continuous (p1Or_isTame hA δ h0 hmono hr hrR d)
      (p1Or_bump hA δ h0 hmono hr hrR d) (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS)
      (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough o).trans
      (continuous_orSec_iff _ (p1Or_twoPointed hA G δ h0 hmono hr hrR d hδ hrS) o)
  exact exists_congr fun o => and_congr_left fun _ => key o

end Or

/-- **The hypotheses of this file can be met**: an atlas with discs in the charts, glue data,
the weights `δ_n = n + 1` (`0 < δ₀`) and `0 < r ≤ min (p1SmRad, s2RegRad A)`; for these, the
section of the smooth chart is sc-Fredholm with tame germs on a tame M-polyfold with bump
functions. -/
theorem p1OrSm_witness :
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A) (_ : GlueData A)
      (r : ℝ) (_ : 0 < r) (_ : r ≤ p1SmRad hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono),
      0 < s2EtaW8 0 ∧ r ≤ s2RegRad A := by
  obtain ⟨A, hA, G, r, hr, hrR, hδ, hrS, -⟩ := p1_sm_witness
  exact ⟨A, hA, G, r, hr, hrR, hδ, hrS⟩

end GWMemoir
