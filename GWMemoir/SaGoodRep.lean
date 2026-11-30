import GWMemoir.SaGoodLoc
import GWMemoir.CokernelNodesNeck
import GWMemoir.CompletenessNodes

/-!
# The block reading of `H^{3,δ₀}_c` gives the chart reading

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4) and the space `H^{3,δ₀}_c(S, u*TQ)` with its semi-norms (p. 66), at the constant map
`u ≡ q` from two spheres joined at a node, `Q = E`.

A point `v` of the block space is read through a section `η` by `IsRep η v`: the disc blocks are
the cut-offs `χ e_k*(η)` at the centres of the disc charts, the neck blocks the constants
`e_k*(η(x_j))` and the remainders `β(s) e_k*(η(σ_j(s + s₀, t)) - η(x_j))`
(`GWMemoir.SectionSpaces`).
The chart reading of the class `(k, δ)` is `SobInvSec k δ η` (`GWMemoir.SobInvGlued`): the class
`(k, δ)` of Definition 1.1 (`IsClassNear`) at the nodal points and local `H^k` (`IsHlocNear`)
everywhere else.

* **`saGood_isClassNear`**: the neck blocks give the class `(3, δ₀)` at the nodal points, in the
  neck chart of the atlas.
* **`saGood_hloc_disc`**: a disc block gives local `H³` at every point of the region where its
  cut-off is `1` (re-centring, `saG_recentre`, and the change of chart `sobInvHloc_iff_chart`).
* **`saGood_hloc_neck`**: a neck block gives local `H³` at every point with `s ≥ s₀ + 1`
  (`saG_neck_sobInvAt`, the logarithmic chart `saG_sobInvAt_expPolar`, and the charts `σ₋₁` of
  the spheres), for the standard neck charts (`IsStdNeck`).
* **`saGood_sobInvSec`**: for a continuous section `η` represented by `v`, `η` is of class
  `(3, δ₀)`: **`SobInvSec 3 δ₀ η`**.  With the covering condition of the atlas every point is
  reached.
* `saGood_isRep_unique`: the tuple `v` is determined by `η`.
* **`saGood_of_mem`**: every point of `H^{3,δ₀}_c` (`sectionSpace`) is represented by a
  continuous section with matching values at the node which is of class `(3, δ₀)`.

The converse reading (a section of class `(3, δ₀)` has its blocks in the block space) is not
formalized here; the class at the nodal points is independent of the holomorphic chart
(`GWMemoir.AreaRClass`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {v : (blocks A δ h0 hmono) 0} {η : Section E twoSpheres}

lemma saG_memH_congr {k : ℕ} {d : ℝ} {f g : ℝ × ℝ → ℝ} (h : MemH k d f) (hfg : f =ᵐ[cyl] g) :
    MemH k d g :=
  fun a b hab => let ⟨w, hw, hw'⟩ := h a b hab; ⟨w, hw.congr_ae hfg (ae_eq_refl _), hw'⟩

/-! ## 1. The nodal points -/

/-- The shifted neck block of coordinate `k` is `β(s - s₀) e_k*(η(σ_j(s, t)) - η(x_j))`. -/
lemma saGood_shH_neck (hr : IsRep η v) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    (H.val (Neck.shH (A.s0 j) 0 (neckBlock v j k).2) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      Real.smoothTransition (p.1 - A.s0 j) *
        (crd k (η (twoSpheres.polar (A.hol j) p)) - crd k (η (A.node j))) := by
  have h1 : (H.val (Neck.shH (A.s0 j) 0 (neckBlock v j k).2) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => (H.val (neckBlock v j k).2 : ℝ × ℝ → ℝ) (Neck.shT (A.s0 j) 0 x) :=
    Neck.val_shH _ _ _
  have h2 := (Neck.measurePreserving_shT (A.s0 j) 0).quasiMeasurePreserving.ae_eq_comp
    (hr.2 j k).2
  refine h1.trans (h2.trans (Eventually.of_forall fun p => ?_))
  obtain ⟨n, hn⟩ := Neck.rot_int 0 p.2
  simp only [Function.comp, Neck.shT, neckRep_const, vPolar]
  rw [hn, polar_add_int, sub_zero, sub_add_cancel]

variable (A) in
/-- **The class `(3, δ₀)` at the nodal points from the neck blocks**: for `v` representing `η`,
`η` is of class `(3, δ₀)` (`IsClassNear`, Definition 1.1) at every nodal point, read in the neck
chart of the atlas. -/
theorem saGood_isClassNear (hr : IsRep η v) (j : Fin A.nn) :
    twoSpheres.IsClassNear (E := E) 3 (δ 0) η (A.node j) := by
  refine ⟨A.hol j, A.isHol j, A.s0 j, fun p hp => ⟨(A.neck_chart j p hp).1, ?_⟩, fun ℓ => ?_⟩
  · rw [extChartAt_model_space_eq_id]; trivial
  have hd : 0 ≤ δ 0 := Neck.δ_nonneg δ h0 hmono 0
  have hs := saG_val_sum hd Finset.univ (fun k => ℓ (Module.finBasis ℝ E k))
    (fun k => Neck.shH (A.s0 j) 0 (neckBlock v j k).2) (saGood_shH_neck hr j)
  have hm : MemH 3 (δ 0) (H.val (∑ k, ℓ (Module.finBasis ℝ E k) •
      Neck.shH (A.s0 j) 0 (neckBlock v j k).2) : ℝ × ℝ → ℝ) := (H.toSub _).2
  refine saG_memH_congr hm (hs.trans (Eventually.of_forall fun p => ?_))
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id]
  rw [saG_clm_expand ℓ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sub]
  ring

/-! ## 2. The discs -/

lemma saG_chart_coe (c : twoSpheres.S) :
    (⇑(chartAt E2 c) : twoSpheres.S → E2) = ⇑(extChartAt 𝓘(ℝ, E2) c) := by
  simp

lemma saG_chart_symm_coe (c : twoSpheres.S) :
    (⇑(chartAt E2 c).symm : E2 → twoSpheres.S) = ⇑(extChartAt 𝓘(ℝ, E2) c).symm := by
  simp

/-- The class `SobInvAt` read in the chart at `c` gives local `H^k` at the points of its source. -/
lemma saG_hloc_of_chart {k : ℕ} {c y : twoSpheres.S} (hy : y ∈ (chartAt E2 c).source)
    {f : twoSpheres.S → E}
    (h : SobInvAt sobInv_LE2 k (f ∘ (extChartAt 𝓘(ℝ, E2) c).symm) (extChartAt 𝓘(ℝ, E2) c y)) :
    twoSpheres.IsHlocNear (E := E) k f y := by
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  have h' := (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy f).2 (by
    rw [saG_chart_coe, saG_chart_symm_coe]; exact h)
  exact isHlocNear_of_sobInvHloc twoSpheres twoSpheres_target h'

variable (A) in
/-- **Local `H³` from a disc block**, at every point of the region where the cut-off is `1`. -/
theorem saGood_hloc_disc (hc : Continuous η) (hr : IsRep η v) (i : Fin A.nd) {p₁ : ℝ × ℝ}
    (hp₁ : p₁.1 ^ 2 + (p₁.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    twoSpheres.IsHlocNear (E := E) 3 η (twoSpheres.discPt (A.center i) (A.ε i) p₁) := by
  set c := A.center i
  set ε := A.ε i
  set e := extChartAt 𝓘(ℝ, E2) c
  set g : E2 → E := η ∘ e.symm
  set z := e c
  have hd : 0 ≤ δ 0 := Neck.δ_nonneg δ h0 hmono 0
  have hk : ∀ k, (H.val (discBlock v i k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      sobInv_cut sobInv_LE2 g (crdL k) z ε := fun k =>
    (hr.1 i k).trans (Eventually.of_forall fun p => by
      simp only [discRep, sobInv_cut, tcc_const, crdL_apply, NodalSurface.discPt,
        sobInv_place_eq]
      rfl)
  have hℓ : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood 3 (sobInv_cut sobInv_LE2 g ℓ z ε) := fun ℓ =>
    saG_good_of_ae hd _ ((saG_val_sum hd Finset.univ (fun k => ℓ (Module.finBasis ℝ E k))
      (fun k => discBlock v i k) hk).trans (Eventually.of_forall fun p => by
        simp only [sobInv_cut, crdL_apply]
        rw [saG_clm_expand ℓ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring))
  set w₁ := sobInv_pl sobInv_LE2 z ε p₁
  have hre : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood 3 (sobInv_cut sobInv_LE2 g ℓ w₁ (ε * (1 / 16))) :=
    fun ℓ => saG_recentre (hℓ ℓ) hp₁
  have hcs : Continuous e.symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) c
    rw [twoSpheres_target] at this
    exact continuousOn_univ.1 this
  have hAt : SobInvAt sobInv_LE2 3 g w₁ :=
    saG_sobInvAt_of_cut (hc.comp hcs).continuousAt (mul_pos (A.ε_pos i) (by norm_num)) hre
  have hy : twoSpheres.discPt c ε p₁ = e.symm w₁ := by
    simp only [NodalSurface.discPt, sobInv_place_eq]; rfl
  have hw₁ : w₁ ∈ e.target := by rw [twoSpheres_target]; trivial
  have hys : twoSpheres.discPt c ε p₁ ∈ (chartAt E2 c).source := by
    rw [hy, ← extChartAt_source (I := 𝓘(ℝ, E2))]
    exact e.map_target hw₁
  refine saG_hloc_of_chart hys ?_
  rw [hy, e.right_inv hw₁]
  exact hAt

/-! ## 3. The necks -/

variable (A) in
/-- **Local `H³` from a neck block**, at every point with `s ≥ s₀ + 1`, for the standard neck
charts. -/
theorem saGood_hloc_neck (hA : IsStdNeck A) (hc : Continuous η) (hr : IsRep η v)
    (j : Fin A.nn) {p₀ : ℝ × ℝ} (hp₀ : A.s0 j + 1 ≤ p₀.1) :
    twoSpheres.IsHlocNear (E := E) 3 η (twoSpheres.polar (A.hol j) p₀) := by
  have hd : 0 ≤ δ 0 := Neck.δ_nonneg δ h0 hmono 0
  set f : ℝ × ℝ → E := fun p => η (twoSpheres.polar (A.hol j) p)
  have hper : ∀ s t (n : ℤ), f (s, t + n) = f (s, t) := fun s t n => by
    simp only [f, polar_add_int]
  have hcont : ContinuousAt f p₀ := by
    have hU : {p : ℝ × ℝ | A.s0 j ≤ p.1} ∈ 𝓝 p₀ :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show A.s0 j < p₀.1 by linarith)) fun p (hp : A.s0 j < p.1) =>
        (le_of_lt hp : A.s0 j ≤ p.1)
    exact hc.continuousAt.comp ((A.continuousOn_polar j).continuousAt hU)
  have hu : ∀ k, (H.val (neckBlock v j k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      Real.smoothTransition p.1 * (crd k (f (p.1 + A.s0 j, p.2)) - crd k (η (A.node j))) :=
    fun k => (hr.2 j k).2.trans (Eventually.of_forall fun p => by
      simp only [neckRep_const, vPolar, f])
  have hS := saG_neck_sobInvAt hp₀ hper hcont hd (fun k => (neckBlock v j k).2) hu
  have hL : SobInvAt sobInv_Lℂ 3 (η ∘ (A.hol j).symm) (expPolar p₀) :=
    saG_sobInvAt_expPolar (F := η ∘ (A.hol j).symm) hS
  set y' := nodeU_chart.symm (expPolar p₀)
  rcases A.node_cases j with hj | hj
  · have hh : A.hol j = holChartInl := by rw [hA j, hj]; rfl
    have hL' : SobInvAt sobInv_Lℂ 3 ((η ∘ Sum.inl) ∘ (holChart (-1) (by norm_num)).symm)
        (expPolar p₀) := hL.congr (Eventually.of_forall fun w => by
          change η ((A.hol j).symm w) = η (Sum.inl ((holChart (-1) _).symm w))
          rw [hh]; exact congrArg η (nodeSec_holChartInl_symm w))
    have h1 : SobInvHloc 3 (η ∘ Sum.inl) y' := by
      refine (sobInvHloc_iff_hol (-1) (by norm_num) (nodeSa_chi_symm_mem _) _).2 ?_
      have e2 : holChart (-1) (by norm_num) y' = expPolar p₀ := nodeSa_chi_chi_symm _
      rw [e2]; exact hL'
    have h2 : SobInvHloc 3 η (Sum.inl y' : S22) := (sobInvHloc_inl_iff η y').2 h1
    have e3 : twoSpheres.polar (A.hol j) p₀ = (Sum.inl y' : S22) := by
      rw [hh]; exact nodeSec_holChartInl_symm (expPolar p₀)
    rw [e3]
    exact isHlocNear_of_sobInvHloc twoSpheres twoSpheres_target h2
  · have hh : A.hol j = holChartInr := by rw [hA j, hj]; rfl
    have hL' : SobInvAt sobInv_Lℂ 3 ((η ∘ Sum.inr) ∘ (holChart (-1) (by norm_num)).symm)
        (expPolar p₀) := hL.congr (Eventually.of_forall fun w => by
          change η ((A.hol j).symm w) = η (Sum.inr ((holChart (-1) _).symm w))
          rw [hh]; exact congrArg η (nodeSec_holChartInr_symm w))
    have h1 : SobInvHloc 3 (η ∘ Sum.inr) y' := by
      refine (sobInvHloc_iff_hol (-1) (by norm_num) (nodeSa_chi_symm_mem _) _).2 ?_
      have e2 : holChart (-1) (by norm_num) y' = expPolar p₀ := nodeSa_chi_chi_symm _
      rw [e2]; exact hL'
    have h2 : SobInvHloc 3 η (Sum.inr y' : S22) := (sobInvHloc_inr_iff η y').2 h1
    have e3 : twoSpheres.polar (A.hol j) p₀ = (Sum.inr y' : S22) := by
      rw [hh]; exact nodeSec_holChartInr_symm (expPolar p₀)
    rw [e3]
    exact isHlocNear_of_sobInvHloc twoSpheres twoSpheres_target h2

/-! ## 4. The class `(3, δ₀)` -/

variable (A) in
/-- **The block reading gives the chart reading**: for the standard neck charts, a continuous
section `η` represented by a tuple `v` of the block space (blocks of class `H^{3,δ₀}`) is of
class `(3, δ₀)`: `SobInvSec 3 δ₀ η`. -/
theorem saGood_sobInvSec (hA : IsStdNeck A) (hc : IsContSection (fun _ => q) η)
    (hr : IsRep η v) : SobInvSec 3 (δ 0) η := by
  have hη : Continuous η := continuous_of_isContSection (X := twoSpheres) (fun _ => rfl) hc
  refine ⟨hη, fun p hp x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, rfl⟩ := A.nodal_node p hp x hx
    exact saGood_isClassNear A hr j
  · rcases A.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
    · exact saGood_hloc_disc A hη hr i hp
    · obtain ⟨p, hp, hjp⟩ := A.node_nodal j
      exact absurd hjp (hx p hp)
    · exact saGood_hloc_neck A hA hη hr j hp

/-- **The tuple is determined by the section.** -/
theorem saGood_isRep_unique {v' : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (hr' : IsRep η v') :
    v = v' := by
  have hH : ∀ {a b : H 3 (Neck.δ_nonneg δ h0 hmono 0)} {F : ℝ × ℝ → ℝ},
      (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] F → (H.val b : ℝ × ℝ → ℝ) =ᵐ[cyl] F → a = b :=
    fun ha hb => valCLM_injective (Lp.ext (ha.trans hb.symm))
  refine Prod.ext (funext fun ik => hH (hr.1 ik.1 ik.2) (hr'.1 ik.1 ik.2))
    (funext fun jk => Prod.ext ((hr.2 jk.1 jk.2).1.trans (hr'.2 jk.1 jk.2).1.symm)
      (hH (hr.2 jk.1 jk.2).2 (hr'.2 jk.1 jk.2).2))

variable (A δ h0 hmono) in
/-- **Every point of `H^{3,δ₀}_c` is a section of class `(3, δ₀)`**: for the standard neck
charts, every `v ∈ H^{3,δ₀}_c(S, u*TQ)` is represented by a continuous section `η` with
`η(x) = η(y)` at the node, of class `(3, δ₀)`. -/
theorem saGood_of_mem (hA : IsStdNeck A) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    ∃ η : Section E twoSpheres, IsContSection (fun _ => q) η ∧ IsMatchingSection twoSpheres η ∧
      IsRep η v ∧ SobInvSec 3 (δ 0) η := by
  rw [sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono] at hv
  obtain ⟨η, hc, hm, hr⟩ := hv
  exact ⟨η, hc, hm, hr, saGood_sobInvSec A hA hc hr⟩

end GWMemoir
