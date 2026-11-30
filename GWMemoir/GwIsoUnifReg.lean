import GWMemoir.GwIsoKDenseWit
import GWMemoir.SaGoodRep
import GWMemoir.AreaQDecay

/-!
# The points of `H^{3,δ₀}_c` at the self-node are stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4) and the space `H^{3,δ₀}_c(S, u*TQ)` of p. 66, for the sphere with one nodal pair
`{e₂, -e₂}` (`sphereNode`) and the constant map `u ≡ 0` into `Q = E`.  A point `v` of the block
space is read through a section `η` by `IsRep η v` (`GWMemoir.SectionSpaces`).  The atlases are
those with stereographic neck charts (`gwIso2_IsStd`) and with `gwIsoKI_Far`, as in
`GWMemoir.GwIsoKDenseWit`.

* `gwIsoU_memH_neck`, **`gwIsoU_isClassNear`**: the neck blocks give the class `(3, δ₀)` of
  Definition 1.1 at the nodal points, in the neck chart of the atlas.
* `gwIsoU_hloc_disc`, `gwIsoU_hloc_neck`, **`gwIsoU_hloc`**: local `H³` at every point which is
  not nodal.
* `gwIsoU_decay_ext`, **`gwIsoU_decayAt`**: power decay at the nodal points in the charts of
  `S²`, for `0 < δ₀ ≤ 2π`; **`gwIsoU_area`**: the area `∫_C η*ω` vanishes on every component,
  for every symplectic form `ω` on `E` (Stokes with punctures).
* **`gwIsoU_eq_of_isRep`**: two continuous sections with the same representative are equal (the
  disc, nodal and neck readings together).
* **`gwIsoU_stableMap`**: a continuous section with matching values represented by a tuple of the
  block space is a stable map of class `(3, δ₀)` on `sphereNode`; **`gwIsoU_exists_rep`**: every
  point of `H^{3,δ₀}_c` is represented by such a section.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {v : (blocks A δ h0 hmono) 0} {η : Section E sphereNode}

/-! ## 1. The nodal points -/

/-- The shifted neck block of coordinate `k` is `β(s - s₀) e_k*(η(σ_j(s, t)) - η(x_j))`. -/
lemma gwIsoU_shH_neck (hr : IsRep η v) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    (H.val (Neck.shH (A.s0 j) 0 (neckBlock v j k).2) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      Real.smoothTransition (p.1 - A.s0 j) *
        (crd k (η (sphereNode.polar (A.hol j) p)) - crd k (η (A.node j))) := by
  have h1 : (H.val (Neck.shH (A.s0 j) 0 (neckBlock v j k).2) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => (H.val (neckBlock v j k).2 : ℝ × ℝ → ℝ) (Neck.shT (A.s0 j) 0 x) :=
    Neck.val_shH _ _ _
  have h2 := (Neck.measurePreserving_shT (A.s0 j) 0).quasiMeasurePreserving.ae_eq_comp
    (hr.2 j k).2
  refine h1.trans (h2.trans (Eventually.of_forall fun p => ?_))
  obtain ⟨n, hn⟩ := Neck.rot_int 0 p.2
  simp only [Function.comp, Neck.shT, neckRep_const, vPolar]
  rw [hn, polar_add_int, sub_zero, sub_add_cancel]

/-- **The polar readings at a nodal point are of class `H^{3,δ₀}`**: for `v` representing `η`,
`β(s - s₀) ℓ(η(σ_j(s, t)) - η(x_j)) ∈ H^{3,δ₀}` for every `ℓ`. -/
theorem gwIsoU_memH_neck (hr : IsRep η v) (j : Fin A.nn) (ℓ : E →L[ℝ] ℝ) :
    MemH 3 (δ 0) fun p => Real.smoothTransition (p.1 - A.s0 j) *
      ℓ (η (sphereNode.polar (A.hol j) p) - η (A.node j)) := by
  have hd : 0 ≤ δ 0 := Neck.δ_nonneg δ h0 hmono 0
  have hs := saG_val_sum hd Finset.univ (fun k => ℓ (Module.finBasis ℝ E k))
    (fun k => Neck.shH (A.s0 j) 0 (neckBlock v j k).2) (gwIsoU_shH_neck hr j)
  have hm : MemH 3 (δ 0) (H.val (∑ k, ℓ (Module.finBasis ℝ E k) •
      Neck.shH (A.s0 j) 0 (neckBlock v j k).2) : ℝ × ℝ → ℝ) := (H.toSub _).2
  refine saG_memH_congr hm (hs.trans (Eventually.of_forall fun p => ?_))
  simp only
  rw [saG_clm_expand ℓ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sub]
  ring

/-- **The class `(3, δ₀)` at the nodal points** (Definition 1.1), read in the neck chart. -/
theorem gwIsoU_isClassNear (hr : IsRep η v) (j : Fin A.nn) :
    sphereNode.IsClassNear (E := E) 3 (δ 0) η (A.node j) := by
  refine ⟨A.hol j, A.isHol j, A.s0 j, fun p hp => ⟨(A.neck_chart j p hp).1, ?_⟩, fun ℓ => ?_⟩
  · rw [extChartAt_model_space_eq_id]; trivial
  · convert gwIsoU_memH_neck hr j ℓ using 1
    funext p
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id]

/-! ## 2. Local `H³` away from the nodal points -/

lemma gwIsoU_chart_coe (c : S2) :
    (⇑(chartAt E2 c) : S2 → E2) = ⇑(extChartAt 𝓘(ℝ, E2) c) := by
  simp

lemma gwIsoU_chart_symm_coe (c : S2) :
    (⇑(chartAt E2 c).symm : E2 → S2) = ⇑(extChartAt 𝓘(ℝ, E2) c).symm := by
  simp

/-- The class `SobInvAt` read in the chart at `c` gives local `H^k` at the points of its
source. -/
lemma gwIsoU_hloc_of_chart {k : ℕ} {c y : S2} (hy : y ∈ (chartAt E2 c).source) {f : S2 → E}
    (h : SobInvAt sobInv_LE2 k (f ∘ (extChartAt 𝓘(ℝ, E2) c).symm) (extChartAt 𝓘(ℝ, E2) c y)) :
    sphereNode.IsHlocNear (E := E) k f y := by
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  have h' := (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy f).2 (by
    rw [gwIsoU_chart_coe, gwIsoU_chart_symm_coe]; exact h)
  exact isHlocNear_of_sobInvHloc (X := sphereNode) S2_target h'

variable (A) in
/-- **Local `H³` from a disc block**, at every point of the region where the cut-off is `1`. -/
theorem gwIsoU_hloc_disc (hc : Continuous η) (hr : IsRep η v) (i : Fin A.nd) {p₁ : ℝ × ℝ}
    (hp₁ : p₁.1 ^ 2 + (p₁.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    sphereNode.IsHlocNear (E := E) 3 η (sphereNode.discPt (A.center i) (A.ε i) p₁) := by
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
  have ht : e.target = univ := S2_target c
  have hcs : Continuous e.symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) c
    rw [ht] at this
    exact continuousOn_univ.1 this
  have hAt : SobInvAt sobInv_LE2 3 g w₁ :=
    saG_sobInvAt_of_cut (hc.comp hcs).continuousAt (mul_pos (A.ε_pos i) (by norm_num)) hre
  have hy : sphereNode.discPt c ε p₁ = e.symm w₁ := by
    simp only [NodalSurface.discPt, sobInv_place_eq]; rfl
  have hw₁ : w₁ ∈ e.target := by rw [ht]; trivial
  have hys : sphereNode.discPt c ε p₁ ∈ (chartAt E2 c).source := by
    rw [hy, ← extChartAt_source (I := 𝓘(ℝ, E2))]
    exact e.map_target hw₁
  refine gwIsoU_hloc_of_chart hys ?_
  rw [hy]
  exact (congrArg (SobInvAt sobInv_LE2 3 g) (e.right_inv hw₁)).mpr hAt

variable (A) in
/-- **Local `H³` from a neck block**, at every point with `s ≥ s₀ + 1`, for stereographic neck
charts. -/
theorem gwIsoU_hloc_neck (hS : gwIso2_IsStd A) (hc : Continuous η) (hr : IsRep η v)
    (j : Fin A.nn) {p₀ : ℝ × ℝ} (hp₀ : A.s0 j + 1 ≤ p₀.1) :
    sphereNode.IsHlocNear (E := E) 3 η (sphereNode.polar (A.hol j) p₀) := by
  have hd : 0 ≤ δ 0 := Neck.δ_nonneg δ h0 hmono 0
  set f : ℝ × ℝ → E := fun p => η (sphereNode.polar (A.hol j) p)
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
  have hSA := saG_neck_sobInvAt hp₀ hper hcont hd (fun k => (neckBlock v j k).2) hu
  have hL : SobInvAt sobInv_Lℂ 3 (η ∘ (A.hol j).symm) (expPolar p₀) :=
    saG_sobInvAt_expPolar (F := η ∘ (A.hol j).symm) hSA
  obtain ⟨⟨s, hs, hh⟩, -⟩ := hS j
  have hy : sphereNode.polar (A.hol j) p₀ = (holChart s hs).symm (expPolar p₀) := by
    rw [NodalSurface.polar_eq, hh]; rfl
  have hmem : (holChart s hs).symm (expPolar p₀) ∈ (holChart s hs).source :=
    (holChart s hs).map_target (mem_univ _)
  have h1 : SobInvHloc 3 η ((holChart s hs).symm (expPolar p₀)) := by
    refine (sobInvHloc_iff_hol s hs hmem η).2 ?_
    rw [(holChart s hs).right_inv (mem_univ _)]
    rw [hh] at hL
    exact hL
  rw [hy]
  exact isHlocNear_of_sobInvHloc (X := sphereNode) S2_target h1

/-- A point of a nodal pair of `sphereNode` is `e₂` or `-e₂`. -/
lemma gwIsoU_mem_node {x : S2} {p : Sym2 S2} (hp : p ∈ sphereNode.nodes) (hx : x ∈ p) :
    x = pt 2 ∨ x = -pt 2 := by
  rw [show p = s(pt 2, -pt 2) from hp] at hx
  exact Sym2.mem_iff.1 hx

variable (A) in
/-- **Local `H³` at every point which is not nodal.** -/
theorem gwIsoU_hloc (hS : gwIso2_IsStd A) (hc : Continuous η) (hr : IsRep η v) {x : S2}
    (hx : ∀ p ∈ sphereNode.nodes, x ∉ p) : sphereNode.IsHlocNear (E := E) 3 η x := by
  rcases A.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact gwIsoU_hloc_disc A hc hr i hp
  · obtain ⟨p, hp, hjp⟩ := A.node_nodal j
    exact absurd hjp (hx p hp)
  · exact gwIsoU_hloc_neck A hS hc hr j hp

/-! ## 3. Decay at the nodal points and the area -/

/-- **From the coordinate `σ_s` to the chart of `S²`** at its centre `c`. -/
theorem gwIsoU_decay_ext (s : ℝ) (hs : s ^ 2 = 1) {c : S2} (hcs : c ∈ (holChart s hs).source)
    (hc0 : holChart s hs c = 0) {g : S2 → E}
    (hdec : AreaPDecayAt (g ∘ (holChart s hs).symm) 0) :
    AreaPDecayAt (g ∘ (extChartAt 𝓘(ℝ, E2) c).symm) (extChartAt 𝓘(ℝ, E2) c c) := by
  have hsm := contMDiff_holChart_symm s hs
  set y₀ := extChartAt 𝓘(ℝ, E2) c c with hy₀
  set τ : E2 → ℂ := fun y => holChart s hs ((extChartAt 𝓘(ℝ, E2) c).symm y) with hτdef
  set σ : ℂ → E2 := fun w => extChartAt 𝓘(ℝ, E2) c ((holChart s hs).symm w) with hσdef
  have hsymm0 : (extChartAt 𝓘(ℝ, E2) c).symm y₀ = c := extChartAt_to_inv _
  have hsrc' : (extChartAt 𝓘(ℝ, E2) c).symm y₀ ∈ (holChart s hs).source := by
    rw [hsymm0]; exact hcs
  have htgt : (extChartAt 𝓘(ℝ, E2) c).target ∈ 𝓝 y₀ := by
    rw [S2_target]; exact univ_mem
  have hsymmC : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) c).symm y₀ :=
    (contMDiffOn_extChartAt_symm c).contMDiffAt htgt
  have hτ : ContDiffAt ℝ 1 τ y₀ :=
    contMDiffAt_iff_contDiffAt.1
      (((contMDiffAt_holChart s hs hsrc').comp y₀ hsymmC).of_le (by simp))
  have hsym0 : (holChart s hs).symm 0 = c := by
    rw [← hc0]; exact (holChart s hs).left_inv hcs
  have hext : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) c)
      ((holChart s hs).symm 0) := by
    rw [hsym0]; exact contMDiffAt_extChartAt
  have hσ : ContDiffAt ℝ 1 σ 0 :=
    contMDiffAt_iff_contDiffAt.1 ((hext.comp 0 hsm.contMDiffAt).of_le (by simp))
  have h0 : τ y₀ = 0 := by
    simp only [τ]; rw [hsymm0]; exact hc0
  have hnear : ∀ᶠ y in 𝓝 y₀, (extChartAt 𝓘(ℝ, E2) c).symm y ∈ (holChart s hs).source :=
    hsymmC.continuousAt.preimage_mem_nhds ((holChart s hs).open_source.mem_nhds hsrc')
  have hστ : ∀ᶠ y in 𝓝 y₀, σ (τ y) = y := by
    filter_upwards [hnear] with y hy
    simp only [σ, τ]
    rw [(holChart s hs).left_inv hy]
    exact PartialEquiv.right_inv _ (by rw [S2_target]; trivial)
  refine (hdec.comp hτ hσ h0 hστ).congr ?_
  filter_upwards [hnear] with y hy
  simp only [Function.comp, τ]
  rw [(holChart s hs).left_inv hy]

variable (A) in
/-- **Power decay at the nodal points**, in the chart of `S²`, for `η` represented by `v`,
`0 < δ₀ ≤ 2π`. -/
theorem gwIsoU_decayAt (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (hc : Continuous η)
    (hr : IsRep η v) (hδ0 : 0 < δ 0) (hδ' : δ 0 ≤ 2 * Real.pi) (j : Fin A.nn) :
    AreaPDecayAt (η ∘ (extChartAt 𝓘(ℝ, E2) (A.node j)).symm)
      (extChartAt 𝓘(ℝ, E2) (A.node j) (A.node j)) := by
  obtain ⟨⟨s, hs, hh⟩, hs0⟩ := hS j
  have hnode := A.isHol j
  rw [hh] at hnode
  set f : ℂ → E := η ∘ (holChart s hs).symm with hfdef
  have hcs : Continuous (holChart s hs).symm :=
    continuousOn_univ.1 ((holChart s hs).continuousOn_symm)
  have hC1 : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → ContDiffAt ℝ 1 f w := by
    intro w hw _
    set y := (holChart s hs).symm w
    have hys : y ∈ (holChart s hs).source := (holChart s hs).map_target (mem_univ _)
    have hyn : ∀ p ∈ sphereNode.nodes, y ∉ p := by
      intro p hp hyp
      obtain ⟨j', hj'⟩ := A.nodal_node p hp y hyp
      by_cases hjj : j' = j
      · subst hjj
        apply hw
        have : holChart s hs y = holChart s hs (A.node j') := by rw [hj']
        rw [(holChart s hs).right_inv (mem_univ _)] at this
        exact this.trans hnode.2.1
      · have := hF.apart j j' hjj
        rw [hh, hj'] at this
        exact this hys
    have hηC : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun z : S2 => η z) y :=
      sphereNode.contMDiffAt_of_isHlocNear S2_target le_rfl hc (gwIsoU_hloc A hS hc hr hyn)
    have hgC : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1 (holChart s hs).symm w :=
      ((contMDiff_holChart_symm s hs).of_le (by simp)).contMDiffAt
    have hcomp := hηC.comp w hgC
    exact contMDiffAt_iff_contDiffAt.1 hcomp
  have hsym0 : (holChart s hs).symm 0 = A.node j := by
    rw [← hnode.2.1]; exact (holChart s hs).left_inv hnode.1
  have hH : ∀ ℓ : E →L[ℝ] ℝ, MemH 3 (δ 0) (areaPPolar f 0 ℓ) := by
    intro ℓ
    convert gwIsoU_memH_neck hr j ℓ using 1
    funext p
    simp only [areaPPolar, hfdef, Function.comp, hsym0]
    rw [hs0, hh]; rfl
  have hdec : AreaPDecayAt f 0 :=
    areaQ_decayAt_of_polar_local (S := univ) (s₀ := 0) isOpen_univ (hc.comp hcs).continuousOn
      (mem_univ _) (fun _ _ => mem_univ _) one_pos (subset_univ _) hC1 hδ0 hδ' hH
  exact gwIsoU_decay_ext s hs hnode.1 hnode.2.1 hdec

/-- The two nodal points `e₂`, `-e₂`, as a finite set. -/
def gwIsoU_P : Finset sphereNode.S := by
  classical
  exact {pt 2, -pt 2}

lemma gwIsoU_mem_P {x : sphereNode.S} : x ∈ gwIsoU_P ↔ x = pt 2 ∨ x = -pt 2 := by
  classical
  exact Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)

variable (A) in
/-- **`η` is of the class of Stokes with punctures**: continuous, `C¹` off `e₂, -e₂` and of power
decay at them, for `0 < δ₀ ≤ 2π`. -/
theorem gwIsoU_adm (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (hc : Continuous η)
    (hr : IsRep η v) (hδ0 : 0 < δ 0) (hδ' : δ 0 ≤ 2 * Real.pi) :
    sphereNode.AreaPAdm gwIsoU_P η := by
  refine ⟨hc, fun x hx => ?_, fun p hp => ?_⟩
  · have hx' : ∀ p ∈ sphereNode.nodes, x ∉ p := fun p hp hxp =>
      hx (gwIsoU_mem_P.2 (gwIsoU_mem_node hp hxp))
    exact sphereNode.contMDiffAt_of_isHlocNear S2_target le_rfl hc (gwIsoU_hloc A hS hc hr hx')
  · have hpn : p ∈ s(pt 2, -pt 2) := by
      rcases gwIsoU_mem_P.1 hp with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    obtain ⟨j, rfl⟩ := A.nodal_node s(pt 2, -pt 2) (Set.mem_singleton _) p hpn
    exact gwIsoU_decayAt A hS hF hc hr hδ0 hδ' j

variable (A) in
/-- **The area of `η` vanishes on every component**, for every symplectic form on `E`. -/
theorem gwIsoU_area (om : SymplecticForm E E) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
    (hc : Continuous η) (hr : IsRep η v) (hδ0 : 0 < δ 0) (hδ' : δ 0 ≤ 2 * Real.pi)
    (x : sphereNode.S) : sphereNode.area om η x = 0 :=
  sphereNode.area_eq_zero_of_punct om (gwIsoU_adm A hS hF hc hr hδ0 hδ') x

/-! ## 4. A section is determined by its representative -/

/-- **Two continuous sections with the same representative are equal**: on the discs by the disc
blocks, at the nodal points by the constants, and on the necks by the neck blocks and the
periodicity in `t`. -/
theorem gwIsoU_eq_of_isRep {η η' : Section E sphereNode}
    (hc : IsContSection (fun _ => (0 : E)) η) (hc' : IsContSection (fun _ => (0 : E)) η')
    (h : IsRep η v) (h' : IsRep η' v) : η = η' := by
  have hcη : Continuous η := continuous_of_isContSection (fun _ => rfl) hc
  have hcη' : Continuous η' := continuous_of_isContSection (fun _ => rfl) hc'
  funext y
  refine (Module.finBasis ℝ E).ext_elem fun k => ?_
  change crd k (η y) = crd k (η' y)
  rcases A.cover y with ⟨i, p₀, hp₀, rfl⟩ | ⟨j, rfl | ⟨p₀, hp₀, rfl⟩⟩
  · have hp₀D : p₀ ∈ discD := mem_discD_of_core hp₀
    have hp2 : 1 / 4 ≤ p₀.2 ∧ p₀.2 ≤ 3 / 4 := by
      constructor <;> nlinarith [sq_nonneg p₀.1, sq_nonneg (p₀.2 - 1 / 4),
        sq_nonneg (p₀.2 - 3 / 4)]
    have hca := ((continuousOn_discRep A continuous_const hc i k).continuousAt
      (isOpen_discD.mem_nhds hp₀D)).sub ((continuousOn_discRep A continuous_const hc' i k
        ).continuousAt (isOpen_discD.mem_nhds hp₀D))
    have hae : (fun p => discRep A i k η p - discRep A i k η' p) =ᵐ[cyl] 0 := by
      filter_upwards [h.1 i k, h'.1 i k] with p h1 h2
      rw [← h1, ← h2, sub_self]; rfl
    have := eq_zero_of_ae_of_continuousAt (by linarith) (by linarith) hca hae
    rw [Pi.sub_apply, discRep_const (fun _ => rfl), discRep_const (fun _ => rfl),
      discCut_eq_one hp₀, one_mul, one_mul, sub_eq_zero] at this
    exact this
  · exact (h.2 j k).1.symm.trans (h'.2 j k).1
  · have hcst : crd k (η (A.node j)) = crd k (η' (A.node j)) :=
      (h.2 j k).1.symm.trans (h'.2 j k).1
    set s := p₀.1
    have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
    have key : ∀ t ∈ Ioo (0 : ℝ) 1, crd k (η (sphereNode.polar (A.hol j) (s, t))) -
        crd k (η' (sphereNode.polar (A.hol j) (s, t))) = 0 := by
      intro t ht
      have hq0 : ((s - A.s0 j, t) : ℝ × ℝ) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
        ⟨show (0 : ℝ) < s - A.s0 j by linarith, trivial⟩
      have hca := ((continuousOn_neckRep A continuous_const hc j k).continuousAt
        (hO.mem_nhds hq0)).sub ((continuousOn_neckRep A continuous_const hc' j k).continuousAt
          (hO.mem_nhds hq0))
      have hae : (fun p => neckRep A j k η p - neckRep A j k η' p) =ᵐ[cyl] 0 := by
        filter_upwards [(h.2 j k).2, (h'.2 j k).2] with p h1 h2
        rw [← h1, ← h2, sub_self]; rfl
      have := eq_zero_of_ae_of_continuousAt ht.1 ht.2 hca hae
      simp only [Pi.sub_apply, neckRep_const, vPolar] at this
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul, sub_add_cancel,
        hcst] at this
      linarith
    have hpc : Continuous fun t : ℝ => sphereNode.polar (A.hol j) (s, t) :=
      (A.continuousOn_polar j).comp_continuous (continuous_const.prodMk continuous_id)
        fun t => (show A.s0 j ≤ s by linarith)
    have hF : Continuous fun t : ℝ => crd k (η (sphereNode.polar (A.hol j) (s, t))) -
        crd k (η' (sphereNode.polar (A.hol j) (s, t))) :=
      ((crd k).continuous_of_finiteDimensional.comp (hcη.comp hpc)).sub
        ((crd k).continuous_of_finiteDimensional.comp (hcη'.comp hpc))
    have hcl := closure_minimal (fun t ht => key t ht) (isClosed_eq hF continuous_const)
    rw [closure_Ioo zero_ne_one] at hcl
    have hfr := hcl ⟨Int.fract_nonneg p₀.2, (Int.fract_lt_one p₀.2).le⟩
    have hp : sphereNode.polar (A.hol j) (s, Int.fract p₀.2) = sphereNode.polar (A.hol j) p₀ := by
      rw [← polar_add_int (A.hol j) s (Int.fract p₀.2) ⌊p₀.2⌋, Int.fract_add_floor]
    rw [← hp]
    exact sub_eq_zero.1 hfr

/-! ## 5. The stable maps -/

/-- **Every point of `H^{3,δ₀}_c` at the self-node is represented by a continuous section with
matching values at the nodal pair.** -/
theorem gwIsoU_exists_rep (hv : v ∈ sectionSpace A δ h0 hmono) :
    ∃ η : Section E sphereNode, IsContSection (fun _ => (0 : E)) η ∧
      IsMatchingSection sphereNode η ∧ IsRep η v := by
  rw [sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono] at hv
  exact hv

variable (A) in
/-- **A section represented in `H^{3,δ₀}_c` is a stable map** (Definitions 1.1, 1.4): for an
atlas with stereographic neck charts and `gwIsoKI_Far`, `0 < δ₀ ≤ 2π` and every symplectic form
`ω` on `E`, a continuous section `η` with matching values represented by a tuple of the block
space is a stable map `sphereNode → (E, ω)` of class `(3, δ₀)`; its area vanishes. -/
def gwIsoU_stableMap (om : SymplecticForm E E) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
    (hδ0 : 0 < δ 0) (hδ' : δ 0 ≤ 2 * Real.pi) (hc : IsContSection (fun _ => (0 : E)) η)
    (hm : IsMatchingSection sphereNode η) (hr : IsRep η v) : StableMap om 1 3 (δ 0) where
  dom := sphereNode
  u := η
  continuous := continuous_of_isContSection (fun _ => rfl) hc
  nodal p hp x hx := by
    obtain ⟨j, rfl⟩ := A.nodal_node p hp x hx
    exact gwIsoU_isClassNear hr j
  regular x hx := gwIsoU_hloc A hS (continuous_of_isContSection (fun _ => rfl) hc) hr hx
  matching x y h := hm x y h
  area_nonneg x := (gwIsoU_area A om hS hF (continuous_of_isContSection (fun _ => rfl) hc) hr
    hδ0 hδ' x).symm.le
  stable x h := absurd h (sphereNode_not_unstable x)

end GWMemoir
