import GWMemoir.P1Sm
import GWMemoir.P1Reg
import GWMemoir.NodeQHComp
import GWMemoir.SaGoodLoc

/-!
# `M ∘ ex_id(ξ)` is of class `H³_loc` for every section `ξ` of class `(3, δ₀)` at `u = id`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1 and 1.4
(pp. 3–4) and §3.1 (p. 66), for `sphere3`, `Q = S²` with the radial local addition, at the
centre `u = id` (`ncMU`), for a section atlas `A` whose discs lie in the charts of `S²`.  This is
the field `regular` of the stable maps `(sphere3, M_p ∘ ex_id(ξ))` of the smooth chart `Ψ_sm`.

In the chart `ψ` of `S²` at a disc centre `z_i`, the section reads `c̃_i = s2C z_i ξ`, and
`ex_id(ξ)(ψ⁻¹ x) = s2Ex z_i (x, c̃_i(x))` (`s2Ex_s2C`).  So the chart reading of `M ∘ ex_id(ξ)`
is `T(x, c̃_i(x))` with `T(x, c) = ψ'(M(s2Ex z_i (x, c)))` smooth near the value, and local `H³`
of `c̃_i` (from the disc blocks) passes to the composite (`nodeQH_sobInvAt_comp`, `k ≥ 3`).

* `p1sr_isHlocNear_of`: on a noded surface whose charts are onto `ℝ²`, a map into a manifold
  `Q`, continuous at `x`, whose reading in the chart of `Q` at `u(x)` is of class `SobInvHloc k`
  at `x`, is of class `IsHlocNear k` at `x`;
* `p1sr_sobInvAt_s2C`: `c̃_i` is of class `SobInvAt 3` at every point of the disc core
  `r² ≤ 1/16`;
* `p1sr_sobInvAt_pair`: so is `x ↦ (x, c̃_i(x))`;
* **`p1sr_isHlocNear`**: for every smooth `M : S² → S²` and every continuous section `ξ`
  represented by a block tuple, `M ∘ ex_id(ξ)` is of class `H³_loc` at every point of `S²`; no
  smallness of `ξ` is needed;
* **`p1sr_continuous`**: `M ∘ ex_id(ξ)` is continuous;
* `p1SmU_isHlocNear`, `p1SmU_continuous`: the case `M = M_p`, `ξ ∈ H₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. From the chart reading to `IsHlocNear` -/

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Local `H^k` of a map into a manifold from its chart reading**: on a noded surface whose
charts are onto `ℝ²`, if `u` is continuous at `x` and `y ↦ φ_{u(x)}(u(y))` is of class
`SobInvHloc k` at `x`, then `u` is of class `IsHlocNear k` at `x`. -/
theorem p1sr_isHlocNear_of {m : ℕ} (X : NodalSurface m)
    (hX : ∀ x : X.S, (extChartAt 𝓘(ℝ, E2) x).target = univ) {k : ℕ} {u : X.S → Q} {x : X.S}
    (hu : ContinuousAt u x)
    (h : SobInvHloc k (fun y => extChartAt 𝓘(ℝ, E) (u x) (u y)) x) :
    X.IsHlocNear (E := E) k u x := by
  set κ := extChartAt 𝓘(ℝ, E2) x with hκdef
  set ψ := extChartAt 𝓘(ℝ, E) (u x) with hψ
  have hκ : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
  have hcs : ContinuousAt κ.symm (κ x) := continuousAt_extChartAt_symm x
  have hsrc : ∀ᶠ y in 𝓝 (κ x), u (κ.symm y) ∈ ψ.source := by
    have hcc : ContinuousAt (u ∘ κ.symm) (κ x) := by
      refine ContinuousAt.comp ?_ hcs
      rw [hκ]; exact hu
    refine hcc.preimage_mem_nhds ((isOpen_extChartAt_source (u x)).mem_nhds ?_)
    simp only [Function.comp, hκ]
    exact mem_extChartAt_source _
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 hsrc
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r₀ := nhdsWithin_le_nhds (gt_mem_nhds hr₀)
  obtain ⟨ε, ⟨hgood, hε, hεr⟩⟩ :=
    (h.2.and ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and hev)).exists
  have hε : 0 < ε := hε
  refine ⟨ε, hε, fun p hp => ⟨by rw [hX]; trivial, hball ?_⟩, fun ℓ => ?_⟩
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (nodeQ_norm_place_le X x ε hε.le p) ?_
    have := nodeQ_abs_add_lt (p := p) (by linarith)
    have hεr' : ε < r₀ := hεr
    nlinarith
  · have := (hgood ℓ).memH
    convert this using 1
    funext p
    rfl

end Generic

/-! ## 2. The section in the chart at a disc centre is locally `H³` -/

section Disc

variable {A : SectionAtlas (E := E2) sphere3 ncMU}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0}

/-- `x ↦ x` is of class `SobInvAt k`. -/
lemma p1sr_sobInvAt_id {k : ℕ} (w : E2) : SobInvAt sobInv_LE2 k (fun x : E2 => x) w :=
  ⟨continuousAt_id, Eventually.of_forall fun ε ℓ =>
    sobInvGood_smooth (ℓ.contDiff.comp (sobInv_contDiff_pl sobInv_LE2 w ε))⟩

/-- `SobInvAt` is preserved by continuous linear maps of the target. -/
lemma p1sr_sobInvAt_clm {k : ℕ} {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {g : E2 → F} {w : E2}
    (hg : SobInvAt sobInv_LE2 k g w) (T : F →L[ℝ] F') :
    SobInvAt sobInv_LE2 k (fun x => T (g x)) w :=
  ⟨T.continuous.continuousAt.comp hg.1, hg.2.mono fun _ hε ℓ => hε (ℓ.comp T)⟩

/-- **The pair `x ↦ (x, g(x))`** is of class `SobInvAt k` when `g` is. -/
lemma p1sr_sobInvAt_pair {k : ℕ} {g : E2 → E2} {w : E2} (hg : SobInvAt sobInv_LE2 k g w) :
    SobInvAt sobInv_LE2 k (fun x => (x, g x)) w := by
  have h1 := p1sr_sobInvAt_clm (p1sr_sobInvAt_id (k := k) w) (ContinuousLinearMap.inl ℝ E2 E2)
  have h2 := p1sr_sobInvAt_clm hg (ContinuousLinearMap.inr ℝ E2 E2)
  have h := h1.add h2
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp

variable (A) in
/-- **The section read in the chart at a disc centre is locally `H³` on the disc core**:
`c̃_i = s2C z_i ξ` is of class `SobInvAt 3` at `place_i(p₁)`, `r²(p₁) ≤ 1/16`. -/
theorem p1sr_sobInvAt_s2C (hA : DiscsInCharts A) (hc : IsContSection ncMU η) (hr : IsRep η v)
    (i : Fin A.nd) {p₁ : ℝ × ℝ} (hp₁ : p₁.1 ^ 2 + (p₁.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    SobInvAt sobInv_LE2 3 (s2C (A.center i) η) (sphere3.place (A.center i) (A.ε i) p₁) := by
  set c := A.center i
  set ε := A.ε i
  set e := extChartAt 𝓘(ℝ, E2) c
  set g : E2 → E2 := s2C c η
  set z := e c
  have hd : 0 ≤ δ 0 := Neck.δ_nonneg δ h0 hmono 0
  have hk : ∀ k, (H.val (discBlock v i k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      sobInv_cut sobInv_LE2 g (crdL k) z ε := fun k =>
    (hr.1 i k).trans (Eventually.of_forall fun p => by
      simp only [discRep_eq_cU, cU_eq_s2C, sobInv_cut, crdL_apply, sobInv_place_eq]
      rfl)
  have hℓ : ∀ ℓ : E2 →L[ℝ] ℝ, SobInvGood 3 (sobInv_cut sobInv_LE2 g ℓ z ε) := fun ℓ =>
    saG_good_of_ae hd _ ((saG_val_sum hd Finset.univ (fun k => ℓ (Module.finBasis ℝ E2 k))
      (fun k => discBlock v i k) hk).trans (Eventually.of_forall fun p => by
        simp only [sobInv_cut, crdL_apply]
        rw [saG_clm_expand ℓ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring))
  set w₁ := sobInv_pl sobInv_LE2 z ε p₁
  have hre : ∀ ℓ : E2 →L[ℝ] ℝ, SobInvGood 3 (sobInv_cut sobInv_LE2 g ℓ w₁ (ε * (1 / 16))) :=
    fun ℓ => saG_recentre (hℓ ℓ) hp₁
  have hw₁ : w₁ = sphere3.place c ε p₁ := (sobInv_place_eq sphere3 c ε p₁).symm
  have hcont : ContinuousAt g w₁ := by
    rw [hw₁]
    exact (p1r_contDiffAt_s2C hA hc hr i (by
      rw [placeInv_place _ (A.ε_pos i).ne']; exact mem_discD_of_core hp₁)).continuousAt
  have hAt : SobInvAt sobInv_LE2 3 g w₁ :=
    saG_sobInvAt_of_cut hcont (mul_pos (A.ε_pos i) (by norm_num)) hre
  rw [← hw₁]
  exact hAt

end Disc

/-! ## 3. `M ∘ ex_id(ξ)` is locally `H³` -/

section Reg

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {η : Section E2 sphere3} (hc : IsContSection ncMU η) {v : (blocks A δ h0 hmono) 0}
  (hr : IsRep η v)

/-- `ex_id(ξ)` read in the chart at `z`: `ex_id(ξ)(ψ⁻¹ x) = s2Ex z (x, c̃(x))`. -/
lemma p1sr_ex_chart (z : S2) (x : E2) :
    p1SmEx η ((extChartAt 𝓘(ℝ, E2) z).symm x) = s2Ex z (x, s2C z η x) :=
  (s2Ex_s2C z η x).symm

/-- Near a point of its source, `ex_id(ξ) = s2Ex z ∘ (ψ, c̃ ∘ ψ)`. -/
lemma p1sr_ex_eventually (z y : S2) (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    ∀ᶠ y' in 𝓝 y, p1SmEx η y' =
      s2Ex z (extChartAt 𝓘(ℝ, E2) z y', s2C z η (extChartAt 𝓘(ℝ, E2) z y')) := by
  filter_upwards [(isOpen_extChartAt_source z).mem_nhds hy] with y' hy'
  rw [← p1sr_ex_chart, (extChartAt 𝓘(ℝ, E2) z).left_inv hy']

include hA hc hr in
/-- **`ex_id(ξ)` is continuous** for a continuous section represented by a block tuple. -/
theorem p1sr_continuous_ex : Continuous (p1SmEx η) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  rcases A.cover y₀ with ⟨i, p₁, hp₁, rfl⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j
  set z := A.center i
  set ψ := extChartAt 𝓘(ℝ, E2) z
  have hy : sphere3.discPt z (A.ε i) p₁ ∈ ψ.source := discPt_mem_source sphere3_chartsOnto _ _ _
  have hψy : ψ (sphere3.discPt z (A.ε i) p₁) = sphere3.place z (A.ε i) p₁ :=
    extChartAt_discPt sphere3_chartsOnto _ _ _
  have hcd : ContinuousAt (s2C z η) (sphere3.place z (A.ε i) p₁) :=
    (p1r_contDiffAt_s2C hA hc hr i (by
      rw [placeInv_place _ (A.ε_pos i).ne']; exact mem_discD_of_core hp₁)).continuousAt
  have hψc : ContinuousAt ψ (sphere3.discPt z (A.ε i) p₁) := continuousAt_extChartAt' hy
  have hpair : ContinuousAt (fun y => (ψ y, s2C z η (ψ y))) (sphere3.discPt z (A.ε i) p₁) :=
    hψc.prodMk (by
      have h1 : ContinuousAt (s2C z η) (ψ (sphere3.discPt z (A.ε i) p₁)) := by
        rw [hψy]; exact hcd
      exact h1.comp hψc)
  have h2 : ContinuousAt (fun y => s2Ex z (ψ y, s2C z η (ψ y)))
      (sphere3.discPt z (A.ε i) p₁) :=
    (contMDiff_s2Ex z).continuous.continuousAt.comp hpair
  have h3 : (fun y => s2Ex z (ψ y, s2C z η (ψ y))) =ᶠ[𝓝 (sphere3.discPt z (A.ε i) p₁)]
      p1SmEx η := by
    filter_upwards [p1sr_ex_eventually (η := η) z _ hy] with y hy'
    exact hy'.symm
  exact h2.congr h3

variable {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M)

include hA hc hr hM in
/-- **`M ∘ ex_id(ξ)` is of class `H³_loc` at every point**: for every smooth `M : S² → S²` and
every continuous section `ξ` represented by a block tuple, at every point of `S²`. -/
theorem p1sr_isHlocNear (y₀ : sphere3.S) :
    sphere3.IsHlocNear (E := E2) 3 (fun y => M (p1SmEx η y)) y₀ := by
  set u : sphere3.S → S2 := fun y => M (p1SmEx η y) with hudef
  have hucont : Continuous u := hM.continuous.comp (p1sr_continuous_ex hA hc hr)
  rcases A.cover y₀ with ⟨i, p₁, hp₁, rfl⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j
  set z := A.center i
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set y₀ := sphere3.discPt z (A.ε i) p₁
  set x₀ := sphere3.place z (A.ε i) p₁
  set ψ' := extChartAt 𝓘(ℝ, E2) (u y₀)
  have hy : y₀ ∈ ψ.source := discPt_mem_source sphere3_chartsOnto _ _ _
  have hψy : ψ y₀ = x₀ := extChartAt_discPt sphere3_chartsOnto _ _ _
  have hy₀ : ψ.symm x₀ = y₀ := by rw [← hψy]; exact ψ.left_inv hy
  -- the section and the pair
  have hs : SobInvAt sobInv_LE2 3 (s2C z η) x₀ := p1sr_sobInvAt_s2C A hA hc hr i hp₁
  have hg := p1sr_sobInvAt_pair hs
  -- the smooth map `T`
  set T : E2 × E2 → E2 := fun xc => ψ' (M (s2Ex z xc)) with hT
  set U : Set (E2 × E2) := (fun xc => M (s2Ex z xc)) ⁻¹' ψ'.source with hU
  have hUo : IsOpen U :=
    (isOpen_extChartAt_source (u y₀)).preimage (hM.continuous.comp (contMDiff_s2Ex z).continuous)
  have hgU : (x₀, s2C z η x₀) ∈ U := by
    have e : s2Ex z (x₀, s2C z η x₀) = p1SmEx η y₀ := by
      rw [← hy₀]; exact (p1sr_ex_chart z x₀).symm
    change M (s2Ex z (x₀, s2C z η x₀)) ∈ ψ'.source
    rw [e]
    exact mem_extChartAt_source _
  have hTs : ∀ xc ∈ U, ContDiffAt ℝ ∞ T xc := fun xc hxc => by
    have h1 : ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ (fun xc => M (s2Ex z xc)) xc :=
      (hM _).comp xc (contMDiff_s2Ex z xc)
    have h2 := (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E2)) (n := ∞)
      (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hxc)).comp xc h1
    exact contMDiffAt_iff_contDiffAt.1 h2
  have hcomp := nodeQH_sobInvAt_comp (by norm_num) hg hUo hgU hTs
  -- back to the chart at `y₀`
  have hφ : ∀ x ∈ (chartAt E2 z).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 z) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := z)).contMDiffAt
      ((chartAt E2 z).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 z).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 z).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := z)).contMDiffAt
      ((chartAt E2 z).open_target.mem_nhds hw)
  have hys : y₀ ∈ (chartAt E2 z).source := by rwa [← extChartAt_source (I := 𝓘(ℝ, E2))]
  have hH : SobInvHloc 3 (fun y => ψ' (u y)) y₀ := by
    refine (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 z) hφ hφs hys _).2 ?_
    have e1 : (⇑(chartAt E2 z) : S2 → E2) = ⇑ψ := by simp [ψ]
    have e2 : (⇑(chartAt E2 z).symm : E2 → S2) = ⇑ψ.symm := by simp [ψ]
    rw [e1, e2, hψy]
    refine hcomp.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, hT, hudef]
    exact congrArg (fun q => ψ' (M q)) (p1sr_ex_chart z x).symm
  exact p1sr_isHlocNear_of sphere3 sphere3_chartsOnto hucont.continuousAt hH

include hA hc hr hM in
/-- `M ∘ ex_id(ξ)` is continuous. -/
theorem p1sr_continuous : Continuous fun y => M (p1SmEx η y) :=
  hM.continuous.comp (p1sr_continuous_ex hA hc hr)

end Reg

/-! ## 4. The maps of the smooth chart -/

section SmU

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **`M_p ∘ ex_id(ξ)` is of class `H³_loc` at every point**, for `p ∈ Conf₃(S²)` and
`ξ ∈ H₀`. -/
theorem p1SmU_isHlocNear (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0) (y : sphere3.S) :
    sphere3.IsHlocNear (E := E2) 3 (p1SmU hA δ h0 hmono p ξ) y :=
  p1sr_isHlocNear hA (p1H0Sec_spec hA δ h0 hmono ξ.1).1 (p1H0Sec_spec hA δ h0 hmono ξ.1).2
    (contMDiff_p1Mob_left p) y

/-- `M_p ∘ ex_id(ξ)` is continuous. -/
theorem p1SmU_continuous (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0) :
    Continuous (p1SmU hA δ h0 hmono p ξ) :=
  p1sr_continuous hA (p1H0Sec_spec hA δ h0 hmono ξ.1).1 (p1H0Sec_spec hA δ h0 hmono ξ.1).2
    (contMDiff_p1Mob_left p)

end SmU

end GWMemoir
