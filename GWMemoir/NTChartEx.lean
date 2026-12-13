import GWMemoir.NTSec
import GWMemoir.NTCompTr

/-!
# Existence of the data of a nodal chart on a tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68), for
genus `0`, `Q = ℙ¹ = S²` and a tree of round spheres `T`, at the centre `NTCentre.std T main h`
(the identity on the main components, the constant `e₂` on the others): the data `NTChart` exist
for the atlas of `SphTree.exists_glueDataN`, the local addition `p1NLoc`, the weights
`nodeWeights` (`δ_m = π − 1/(m+2)`) and any stabilization points on the main components off the
caps of height `19/25`.

* `ntE2_source`: the chart of `S²` at `e₂` has source `S² ∖ {-e₂}`; `ntE2_mem_source`.
* **`ntStd_hdisc`**: at the centre `NTCentre.std`, every disc point is mapped into the chart of
  `S²` at the image of its centre (the charts of `S²` are onto `ℝ²`); so `hdisc` holds for every
  atlas.
* **`ntStd_hcap`**: at the centre `NTCentre.std`, the points of height `> -1` from a nodal point
  are mapped into the chart at `e₂` (on a main component the nodal points are at `e₂`).
* **`nt_mem_disc_of_not_cap`**: for an atlas with the standard neck charts and `s₀ ≥ 1`, a point
  off the caps of height `a ≤ 9/10` lies in a disc of the atlas (the nodal points and the necks
  lie in the caps).
* **`nt_exists_chart`**: the data of a chart exist.
* `nt_exists_chart_sphTree2` (`σ = inl e₁`, the centre `ntCentre2`) and
  `nt_exists_chart_chain3` (`σ = (e₀, e₁)` on the first sphere, the centre `ntCentre3`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The chart of `S²` at `e₂` -/

/-- The source of the chart of `S²` at `e₂` is `S² ∖ {-e₂}`. -/
lemma ntE2_source : (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source = {-(pt 2 : S2)}ᶜ := by
  rw [extChartAt_source]
  change (stereographic' 2 (-(pt 2 : S2))).source = _
  rw [stereographic'_source]

/-- The points of `S²` with `z₂ > -1` lie in the chart at `e₂`. -/
lemma ntE2_mem_source {z : S2} (hz : -1 < (z : E3) 2) :
    z ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
  rw [ntE2_source]
  rintro rfl
  have h : ((-(pt 2 : S2) : S2) : E3) 2 = -1 := by
    rw [coe_neg_sphere]; simp [pt]
  rw [h] at hz
  exact lt_irrefl _ hz

/-! ## 2. The conditions `hdisc`, `hcap` at the centre `NTCentre.std` -/

section Std

variable {m : ℕ} (T : SphTree m) (main : Finset (Fin (T.k + 1)))
  (h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts)

/-- **Every disc point is mapped into the chart at the image of its centre** by the centre
`NTCentre.std`: on a main component the map is the identity and the charts of `S²` are onto
`ℝ²`; on the other components it is constant. -/
theorem ntStd_hdisc (z : T.X.S) (ε : ℝ) (p : ℝ × ℝ) :
    (NTCentre.std T main h).fold (T.X.discPt z ε p) ∈
      (extChartAt 𝓘(ℝ, E2) ((NTCentre.std T main h).fold z)).source := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp z
  rw [ntDiscPt_comp, NTCentre.fold_comp_apply]
  erw [NTCentre.fold_comp_apply]
  by_cases hv : v ∈ main
  · rw [NTCentre.std_u_main hv]
    exact discPt_mem_source sphere3_chartsOnto _ _ p
  · rw [(NTCentre.std T main h).u_ghost hv]
    exact mem_extChartAt_source _

/-- **The points of height `> -1` from a nodal point are mapped into the chart at `e₂`** by the
centre `NTCentre.std`. -/
theorem ntStd_hcap (vb : Fin (T.k + 1) × Bool) (hn : T.endPt vb ∈ T.X.nodalPts) (z : S2)
    (hz : -1 < ntHt vb.2 z) :
    (NTCentre.std T main h).u vb.1 z ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
  obtain ⟨v, b⟩ := vb
  by_cases hv : v ∈ main
  · rw [NTCentre.std_u_main hv]
    cases b
    · exact absurd hn (h v hv)
    · exact ntE2_mem_source hz
  · rw [(NTCentre.std T main h).u_ghost hv]
    exact mem_extChartAt_source _

end Std

/-! ## 3. Points off the caps lie in the discs -/

section Disc

variable {m : ℕ} {T : SphTree m}

/-- A point `z` of a component with `|z₂| < a` lies off every cap of height `a`. -/
theorem nt_comp_not_mem_ntCap {a : ℝ} {v : Fin (T.k + 1)} {z : S2} (hz : |(z : E3) 2| < a)
    (vb : Fin (T.k + 1) × Bool) : NTSph.comp T.k v z ∉ ntCap T a vb := by
  rw [mem_ntCap_comp]
  rintro ⟨-, hz'⟩
  obtain ⟨v, b⟩ := vb
  cases b
  · simp only [ntHt_false] at hz'
    linarith [neg_abs_le ((z : E3) 2)]
  · simp only [ntHt_true] at hz'
    linarith [le_abs_self ((z : E3) 2)]

/-- **A point off the caps of height `a ≤ 9/10` lies in a disc** of an atlas with the standard
neck charts and `s₀ ≥ 1`: the nodal points lie in the caps of height `1`, the necks in the caps
of height `9/10` (`nt_neck_ht`). -/
theorem nt_mem_disc_of_not_cap {A : SectionAtlas (E := E2) T.X (fun _ => (pt 2 : S2))}
    (hA : T.IsStdNeck A) (hs0 : ∀ j, 1 ≤ A.s0 j) {a : ℝ} (ha : a ≤ 9 / 10) {y : T.X.S}
    (hy : ∀ vb, y ∉ ntCap T a vb) : ∃ i, y ∈ discSet (A.center i) (A.ε i) := by
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact ⟨i, nt_discPt_mem_discSet i hp⟩
  · obtain ⟨vb, hvb⟩ := nt_node_endPt (A := A) j
    refine absurd ?_ (hy vb)
    rw [hvb, SphTree.endPt, mem_ntCap_comp]
    exact ⟨rfl, by rw [ntHt_signPt]; linarith⟩
  · obtain ⟨vb, hvb⟩ := nt_node_endPt (A := A) j
    obtain ⟨z, hz, hh⟩ := nt_neck_ht hA hs0 j hvb p (by linarith)
    refine absurd ?_ (hy vb)
    rw [hz, mem_ntCap_comp]
    exact ⟨rfl, ha.trans hh⟩

end Disc

/-! ## 4. The data of a chart -/

/-- **The data of a nodal chart exist** at the centre `NTCentre.std T main h`, with the atlas of
`SphTree.exists_glueDataN`, the local addition `p1NLoc` (affine on `|φ| < 1`), the weights
`nodeWeights` and given stabilization points `σ`, distinct, on the main components and off the
caps of height `19/25`. -/
theorem nt_exists_chart {m : ℕ} (T : SphTree m) (main : Finset (Fin (T.k + 1)))
    (h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts) {s : ℕ} (σ : Fin s → T.X.S)
    (hσinj : Injective σ) (hσmain : ∀ l, (NTSph.proj T.k (σ l)).1 ∈ main)
    (hσcap : ∀ l vb, σ l ∉ ntCap T (19 / 25) vb) :
    ∃ C : NTChart T (NTCentre.std T main h), NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ ∃ e : C.s = s, C.σ = σ ∘ Fin.cast e := by
  obtain ⟨A, hA, hinj, hav, hs⟩ := T.exists_ntGlue_atlas (E := E2) (pt 2 : S2)
  have hs' : ∀ j, 0 < A.s0 j := fun j => lt_of_lt_of_le one_pos (hs j)
  obtain ⟨G, hK⟩ := T.exists_glueDataN_of_atlas hA hinj hav hs'
  obtain ⟨hw0, hwm, hw⟩ := nodeWeights_spec
  exact ⟨{
    A := A
    hA := hA
    hG := T.ntGlueCharts hA hinj hav hs'
    hs0 := hs
    G := G
    hK := hK
    L := p1NLoc
    ρ := 1
    hL := p1NLoc_affine
    δ := nodeWeights
    hδ0 := hw0
    hmono := hwm
    hδ := hw
    s := s
    σ := σ
    hσinj := hσinj
    hσmain := hσmain
    hσdisc := fun l => nt_mem_disc_of_not_cap hA hs (by norm_num) (hσcap l)
    hσcap := hσcap
    hdisc := fun i p _ => ntStd_hdisc T main h _ _ p
    hcap := fun vb hn z hz => ntStd_hcap T main h vb hn z (by linarith) },
    T.neckSmooth_of_isStdNeck hA, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Two instances -/

/-- The stabilization point `e₁` of the first sphere of `sphTree2`. -/
def ntSig2 : Fin 1 → sphTree2.X.S := fun _ => NTSph.comp sphTree2.k 0 (pt 1)

lemma ntSig2_eq (l : Fin 1) : ntSig2 l = (Sum.inl (pt 1) : S2 ⊕ S2) := rfl

/-- **The data of a chart on `sphTree2`** at the centre `ntCentre2` (`= p1NFold`), with the
stabilization point `inl e₁`. -/
theorem nt_exists_chart_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ ∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e :=
  nt_exists_chart sphTree2 {0} _ ntSig2 (fun l l' _ => Subsingleton.elim l l')
    (fun l => by simp [ntSig2, NTSph.proj_comp])
    (fun l vb => nt_comp_not_mem_ntCap (by rw [nt_pt_coe2 (by decide), abs_zero]; norm_num) vb)

/-- The stabilization points `e₀, e₁` of the first sphere of `chain3`. -/
def ntSig3 : Fin 2 → chain3.X.S := fun l => NTSph.comp chain3.k 0 (pt (Fin.castSucc l))

lemma ntSig3_inj : Injective ntSig3 := fun l l' hl => by
  obtain ⟨-, h2⟩ := NTSph.comp_inj.1 hl
  exact Fin.castSucc_injective _ (pt_injective h2)

/-- **The data of a chart on the chain of three spheres** at the centre `ntCentre3` (the
identity on the first sphere), with the stabilization points `e₀, e₁` of the first sphere. -/
theorem nt_exists_chart_chain3 :
    ∃ C : NTChart chain3 ntCentre3, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e :=
  nt_exists_chart chain3 {0} _ ntSig3 ntSig3_inj
    (fun l => by simp [ntSig3, NTSph.proj_comp])
    (fun l vb => nt_comp_not_mem_ntCap (by
      rw [nt_pt_coe2 (fun h => absurd h (Fin.castSucc_ne_last l)), abs_zero]; norm_num) vb)

end GWMemoir
