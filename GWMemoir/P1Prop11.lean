import GWMemoir.P1Prop10
import GWMemoir.P1CSmFin1
import GWMemoir.P1CptEtaC

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: bounds for the field `smAt` at the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (the chart
family is Hausdorff and proper), for the family `P1GData2` and the field `smAt` of `P1G2Proper`
at the corner charts `C_{s,j}`: the bounds that give a lower bound for the margin of the glued
maps of type `11` uniformly over the points of the corner chart of norm `< r`.

* `p1prop11_eta_pt`: at every point `y` of a nodal surface, `‖η(y)‖ ≤ C_y ‖v‖` for every
  continuous section `η` represented by `v` (`p1nz_disc_bound`, `p1nz_neck_bound`, the cover of
  the surface, read back by the coordinate change of the tangent bundle);
* `p1prop11_ghost`: on the two ghost spheres of the chain, `‖η_x(y)‖ ≤ K ‖x‖` for the sections
  `η_x` of the points `x` of `E_c` (there the readings are the vectors themselves);
* `p1prop11_nmargin`: a lower bound for the margin of the one-node glued map
  `⊕_a exp_{u₀}(η)` at `y`, given bounds of `η` at `inl y` and on the ghost sphere (as
  `p1prop8_margin_lb`);
* **`p1prop11_margin_lb`**: for every `y` there is `m > 0` with
  `m ≤ 1 + ⟨c(y), G_{a₁,a₂}(η_x)(S_{a₁}⁻¹ y)⟩` for all `‖x‖ ≤ R` and `a₁, a₂ ∈ Λ`, where
  `G_{a₁,a₂}` is the glued map of type `11` (`p1cgGl11`).  Away from the second neck the glued map
  is the one-node glued map of `(η_A, η_B)` at `y`; near it, `φ⁻¹(G_{a₂}(η_B, η_C))` with the values
  of `η` on the ghosts in a fixed ball.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. A pointwise bound for represented sections -/

section Pt

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) X u}
  (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- A section is read back from its reading in the chart at `u(z)`. -/
lemma p1prop11_secAt_inv {y z : X.S} (η : Section E2 X)
    (hz : u y ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source) :
    η y = tangentCoordChange 𝓘(ℝ, E2) (u z) (u y) (u y) (secAt u z η y) := by
  change η y = tangentCoordChange 𝓘(ℝ, E2) (u z) (u y) (u y)
    (tangentCoordChange 𝓘(ℝ, E2) (u y) (u z) (u y) (η y))
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hz⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_self (mem_extChartAt_source _)]

include hT hu hA in
/-- **A pointwise bound for represented sections**: at every point `y`, `‖η(y)‖ ≤ C ‖v‖` for
every continuous section `η` represented by `v`. -/
theorem p1prop11_eta_pt (y : X.S) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (η : Section E2 X) (v : (blocks A δ h0 hmono) 0), IsContSection u η → IsRep η v →
      ‖η y‖ ≤ C * ‖v‖ := by
  obtain ⟨K, hK, hb⟩ := p1nz_disc_bound hT hu hA δ h0 hmono
  set K₂ : ℝ := 3 * ∑ k, ‖Module.finBasis ℝ E2 k‖ with hK₂
  have hK₂0 : 0 ≤ K₂ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · have hs : u (X.discPt (A.center i) (A.ε i) p) ∈
        (extChartAt 𝓘(ℝ, E2) (u (A.center i))).source :=
      (A.disc_chart i p (by linarith)).2
    refine ⟨‖tangentCoordChange 𝓘(ℝ, E2) (u (A.center i))
      (u (X.discPt (A.center i) (A.ε i) p))
      (u (X.discPt (A.center i) (A.ε i) p))‖ * K, by positivity, fun η v hc hr => ?_⟩
    rw [p1prop11_secAt_inv η hs]
    have h2 : ‖secAt u (A.center i) η (X.discPt (A.center i) (A.ε i) p)‖ ≤ K * ‖v‖ :=
      (hb η v hc hr i p hp).2.1
    calc _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by ring
  · exact ⟨K₂, hK₂0, fun η v hc hr => (p1nz_neck_bound hu.continuous hc hr j).1⟩
  · have hs : u (X.polar (A.hol j) p) ∈ (extChartAt 𝓘(ℝ, E2) (u (A.node j))).source :=
      (A.neck_chart j p (show A.s0 j ≤ p.1 by linarith)).2
    refine ⟨‖tangentCoordChange 𝓘(ℝ, E2) (u (A.node j))
      (u (X.polar (A.hol j) p)) (u (X.polar (A.hol j) p))‖ * (2 * K₂), by positivity,
      fun η v hc hr => ?_⟩
    rw [p1prop11_secAt_inv η hs]
    obtain ⟨h1, h2⟩ := p1nz_neck_bound hu.continuous hc hr j
    have h3 : ‖secAt u (A.node j) η (X.polar (A.hol j) p)‖ ≤ 2 * K₂ * ‖v‖ := by
      have := norm_sub_norm_le (secAt u (A.node j) η (X.polar (A.hol j) p)) (η (A.node j))
      linarith [h2 p hp]
    calc _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = _ := by ring

end Pt

/-! ## 2. The sections of the corner chart -/

section Corner

variable (C : NTChart chain3 ntCentre3)

/-- **A pointwise bound for the sections `η_x` of the corner chart**: at every point `y`,
`‖η_x(y)‖ ≤ C_y ‖x‖`. -/
theorem p1prop11_corner_pt (y : chain3.X.S) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ x : (ntEuSc C) 0, ‖ntocEta C x y‖ ≤ K * ‖x‖ := by
  obtain ⟨K, hK, hb⟩ := p1prop11_eta_pt chain3.chartsOnto ntCentre3.contMDiff_fold
    (nt_discsInCharts C) C.δ C.h0 C.hmono y
  refine ⟨K, hK, fun x => ?_⟩
  obtain ⟨hc, -, hr, -⟩ := ntocEta_spec C x
  exact hb _ x.1 hc hr

/-- **The sup bound of the sections `η_x` of the corner chart on the ghost spheres**:
`‖η_x(y)‖ ≤ K ‖x‖` at every point `y` of the components `1`, `2`. -/
theorem p1prop11_ghost : ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : (ntEuSc C) 0) (v : Fin (chain3.k + 1)),
    v ≠ 0 → ∀ z : S2, ‖ntocEta C x (NTSph.comp chain3.k v z)‖ ≤ K * ‖x‖ := by
  obtain ⟨K, hK, hd⟩ := p1nz_disc_bound chain3.chartsOnto ntCentre3.contMDiff_fold
    (nt_discsInCharts C) C.δ C.h0 C.hmono
  set K₂ : ℝ := 3 * ∑ k, ‖Module.finBasis ℝ E2 k‖ with hK₂
  have hK₂0 : 0 ≤ K₂ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨K + 2 * K₂, by positivity, fun x v hv z => ?_⟩
  obtain ⟨hc, -, hr, -⟩ := ntocEta_spec C x
  set η := ntocEta C x with hη
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hKx : 0 ≤ K * ‖x‖ := mul_nonneg hK hx0
  have hK₂x : 0 ≤ K₂ * ‖x‖ := mul_nonneg hK₂0 hx0
  have hsrc : (pt 2 : S2) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := mem_extChartAt_source _
  have hfz : ntCentre3.fold (NTSph.comp chain3.k v z) = pt 2 := p1cec_fold_ghost hv z
  rcases (C.ntAtlas).cover (NTSph.comp chain3.k v z) with ⟨i, p, hp, hy⟩ | ⟨j, hy | ⟨p, hp, hy⟩⟩
  · obtain ⟨-, h2, -⟩ := hd η x.1 hc hr i p hp
    obtain ⟨v', z', hc'⟩ := NTSph.exists_comp (k := chain3.k) ((C.ntAtlas).center i)
    have hv' : v' = v := by
      have e := congrArg (NTSph.proj chain3.k) hy
      change NTSph.proj chain3.k (NTSph.comp chain3.k v z) =
        NTSph.proj chain3.k (chain3.X.discPt ((C.ntAtlas).center i) ((C.ntAtlas).ε i) p) at e
      rw [← hc', p1cec_discPt_comp, NTSph.proj_comp, NTSph.proj_comp] at e
      exact (congrArg Prod.fst e).symm
    have hfc : ntCentre3.fold ((C.ntAtlas).center i) = pt 2 := by
      rw [← hc', hv']; exact p1cec_fold_ghost hv z'
    have e : p1nzRd ntCentre3.fold ((C.ntAtlas).center i) η
        (chain3.X.place ((C.ntAtlas).center i) ((C.ntAtlas).ε i) p) =
        η (NTSph.comp chain3.k v z) := by
      change tangentCoordChange 𝓘(ℝ, E2)
        (ntCentre3.fold (chain3.X.discPt ((C.ntAtlas).center i) ((C.ntAtlas).ε i) p))
        (ntCentre3.fold ((C.ntAtlas).center i))
        (ntCentre3.fold (chain3.X.discPt ((C.ntAtlas).center i) ((C.ntAtlas).ε i) p))
        (η (chain3.X.discPt ((C.ntAtlas).center i) ((C.ntAtlas).ε i) p)) = _
      rw [← hy, hfz, hfc]
      exact tangentCoordChange_self hsrc
    have h2' : ‖η (NTSph.comp chain3.k v z)‖ ≤ K * ‖x.1‖ := e ▸ h2
    have h2'' : ‖η (NTSph.comp chain3.k v z)‖ ≤ K * ‖x‖ := h2'
    nlinarith
  · obtain ⟨h1, -⟩ := p1nz_neck_bound ntCentre3.contMDiff_fold.continuous hc hr j
    rw [← hK₂] at h1
    rw [hy]
    have h1' : ‖η ((C.ntAtlas).node j)‖ ≤ K₂ * ‖x‖ := h1
    nlinarith
  · obtain ⟨h1, h2⟩ := p1nz_neck_bound ntCentre3.contMDiff_fold.continuous hc hr j
    have h3 := h2 p hp
    rw [← hK₂] at h1 h3
    rw [← hy] at h3
    have e : secAt ntCentre3.fold ((C.ntAtlas).node j) η (NTSph.comp chain3.k v z) =
        η (NTSph.comp chain3.k v z) := by
      change tangentCoordChange 𝓘(ℝ, E2) (ntCentre3.fold (NTSph.comp chain3.k v z))
        (ntCentre3.fold (C.A.node j)) (ntCentre3.fold (NTSph.comp chain3.k v z)) _ = _
      rw [hfz, C.fold_node j]
      exact tangentCoordChange_self hsrc
    rw [e] at h3
    have h4 := norm_le_insert' (η (NTSph.comp chain3.k v z)) (η ((C.ntAtlas).node j))
    have h1' : ‖η ((C.ntAtlas).node j)‖ ≤ K₂ * ‖x‖ := h1
    have h3' : ‖η (NTSph.comp chain3.k v z) - η ((C.ntAtlas).node j)‖ ≤ K₂ * ‖x‖ := h3
    nlinarith

end Corner

/-! ## 3. Lower bounds for the margins of the glued maps -/

section Margin

/-- **A lower bound for the margin of the one-node glued map at `y`**, uniform over the sections
with `‖η(inl y)‖ ≤ B₁` and `‖η‖ ≤ B₂` on the ghost sphere, and over `a ∈ Λ`. -/
theorem p1prop11_nmargin {β : ℝ → ℝ} (hβ : IsCutoff β) (y : S2) (B₁ B₂ : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ η : Section E2 twoSpheres, ‖η (Sum.inl y)‖ ≤ B₁ →
      (∀ z, ‖η (Sum.inr z)‖ ≤ B₂) → ∀ a ∈ t4kΛ,
        m ≤ 1 + inner ℝ (p1lCen (y : E3)) ((p1NGl β a (p1NPre p1NLoc η) y : S2) : E3) := by
  by_cases hy : p1nsHt y ≤ 4 / 5
  · set g : E2 → ℝ := fun v => 1 + inner ℝ (p1lCen (y : E3)) ((p1NLoc.ex ⟨y, v⟩ : S2) : E3)
      with hg
    have hgc : Continuous g := by
      have e : g = fun v => 1 + inner ℝ (p1lCen (y : E3)) (p1lG (p1lCen y) y (incD y v)) := by
        funext v; rw [hg]; simp only [p1NLoc_ex_coe]
      rw [e]
      refine continuous_const.add (continuous_const.inner ?_)
      refine continuous_iff_continuousAt.2 fun v => ?_
      have hq := contDiffAt_p1lG (q := ((p1lCen (y : E3), (y : E3), incD y v) : E3 × E3 × E3))
        (p1lCen_ne y)
      exact hq.continuousAt.comp (f := fun v : E2 => ((p1lCen (y : E3), (y : E3), incD y v) :
        E3 × E3 × E3)) (continuous_const.prodMk (continuous_const.prodMk
          (incD y).continuous)).continuousAt
    have hgp : ∀ v, 0 < g v := fun v =>
      p1nfi_pos_of_ne (norm_p1lCen y) (norm_eq_of_mem_sphere _) (p1NLocEx_mem_img y v)
    obtain ⟨m, hm, hmb⟩ := p1prop8_min_ball hgc hgp B₁
    refine ⟨m, hm, fun η h1 _ a ha => ?_⟩
    rw [p1ns_gl_far hβ ha _ hy]
    exact hmb _ (mem_closedBall_zero_iff.2 h1)
  · have hy' : 1 / 2 ≤ p1nsHt y := by linarith
    have hy2 : y ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
    set L := tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y with hL
    set B : ℝ := ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ + (‖L‖ * B₁ + B₂) with hB
    set g : E2 → ℝ := fun w =>
      1 + inner ℝ ((pt 2 : S2) : E3) (((extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm w : S2) : E3)
      with hg
    have hgc : Continuous g :=
      continuous_const.add (continuous_const.inner
        (continuous_subtype_val.comp p1ng_continuous_symm))
    have hgp : ∀ w, 0 < g w := fun w => by
      refine p1prop8_pos_of_ne_neg (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _) ?_
      intro e
      exact p1ng_symm_ne w (Subtype.ext (by rw [e]; rfl))
    obtain ⟨m, hm, hmb⟩ := p1prop8_min_ball hgc hgp B
    refine ⟨m, hm, fun η h1 h2 a ha => ?_⟩
    have hB₁ : 0 ≤ B₁ := (norm_nonneg _).trans h1
    have hB₂ : 0 ≤ B₂ := (norm_nonneg _).trans (h2 y)
    rw [p1ns_cen_eq hy', p1ns_gl_neck β a η (ζ := p1nfiZ η) (fun _ _ => rfl) (fun _ => rfl) hy']
    refine hmb _ (mem_closedBall_zero_iff.2 ?_)
    set b := nodeSec_b β (glLength a) (nodeU_chart y)
    obtain ⟨hb0, hb1⟩ := p1prop8_b_mem hβ (glLength a) (nodeU_chart y)
    have hZl : ‖p1nfiZ η (Sum.inl y)‖ ≤ ‖L‖ * B₁ := by
      change ‖L (η (Sum.inl y))‖ ≤ _
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    have hZr : ∀ z : S2, ‖p1nfiZ η (Sum.inr z)‖ ≤ B₂ := fun z => h2 z
    have hG : ‖nodeSec_G β a (p1nfiZ η) y‖ ≤ ‖L‖ * B₁ + B₂ := by
      have hLC : 0 ≤ ‖L‖ * B₁ := le_trans (norm_nonneg _) hZl
      unfold nodeSec_G
      rw [if_neg hy2]
      split_ifs
      · exact (hZr _).trans (by linarith)
      · refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg (by linarith)]
        have := hZr (nodeU_chart.symm (nodeSa_c a / nodeU_chart y))
        nlinarith
    have hbφ : ‖b • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ ≤
        ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hb0]
      exact mul_le_of_le_one_left (norm_nonneg _) hb1
    exact (norm_add_le _ _).trans (by rw [hB]; linarith)

/-- **A lower bound for the margin of the glued maps of type `11`** read through `S_{a₁}`, at
`y`, uniform over the sections with `‖η(A y)‖ ≤ B₁` and `‖η‖ ≤ B₂` on the two ghost spheres, and
over `a₁, a₂ ∈ Λ`. -/
theorem p1prop11_margin_lb {β : ℝ → ℝ} (hβ : IsCutoff β) (y : S2) (B₁ B₂ : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ η : Section E2 chain3.X, ‖η (NTSph.comp chain3.k 0 y)‖ ≤ B₁ →
      (∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ z, ‖η (NTSph.comp chain3.k v z)‖ ≤ B₂) →
      ∀ a₁ a₂ : ℂ, a₁ ∈ t4kΛ → a₂ ∈ t4kΛ →
        m ≤ 1 + inner ℝ (p1lCen (y : E3))
          ((p1cgGl11 (ntExp ntCentre3 p1NLoc η) β a₁ a₂ ((p1tsS a₁).symm y) : S2) : E3) := by
  obtain ⟨m₁, hm₁, hb₁⟩ := p1prop11_nmargin hβ y B₁ B₂
  set g : E2 → ℝ := fun w =>
    1 + inner ℝ ((pt 2 : S2) : E3) (((extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm w : S2) : E3)
    with hg
  have hgc : Continuous g :=
    continuous_const.add (continuous_const.inner
      (continuous_subtype_val.comp p1ng_continuous_symm))
  have hgp : ∀ w, 0 < g w := fun w => by
    refine p1prop8_pos_of_ne_neg (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _) ?_
    intro e
    exact p1ng_symm_ne w (Subtype.ext (by rw [e]; rfl))
  obtain ⟨m₂, hm₂, hb₂⟩ := p1prop8_min_ball hgc hgp B₂
  refine ⟨min m₁ m₂, lt_min hm₁ hm₂, fun η h1 h2 a₁ a₂ ha₁ ha₂ => ?_⟩
  have hB₂ : 0 ≤ B₂ := (norm_nonneg _).trans (h2 1 (by decide) y)
  set w := (p1tsS a₁).symm y with hw
  have hSw : p1tsS a₁ w = y := Diffeomorph.apply_symm_apply _ _
  by_cases hcase : w = -pt 2 ∨ 1 ≤ ‖nodeU_chart w‖
  · have hfar : w = -pt 2 ∨ Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart w‖ :=
      hcase.imp_right fun h => (p1ci_exp_le_one ha₂).trans h
    rw [p1cg11_eq_10 _ hβ hfar, p1cgGl10_inl, p1cgSc_eq_S ha₁, hSw, p1cg_W1_eq]
    exact (min_le_left _ _).trans (hb₁ (p1cgSec1 η) h1 (fun z => h2 1 (by decide) z) a₁ ha₁)
  · push Not at hcase
    obtain ⟨hy, h1'⟩ := hcase
    rw [p1cg11_neck2 (L := p1NLoc) (hR := p1cgRead_loc η) hβ ha₁.1 ha₁.2 a₂ hy h1'.le]
    have hht : 1 / 2 ≤ p1nsHt y := by
      rw [← hSw]; linarith [p1ci_ht_S ha₁ hy h1'.le]
    rw [p1ns_cen_eq hht]
    refine (min_le_right _ _).trans (hb₂ _ (mem_closedBall_zero_iff.2 ?_))
    obtain ⟨hb0, hb1⟩ := p1prop8_b_mem hβ (glLength a₂) (nodeU_chart w)
    unfold nodeSec_G
    rw [if_neg hy]
    split_ifs
    · exact h2 2 (by decide) _
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg (by linarith)]
      have e1 := h2 1 (by decide) (rotS ntFlip w)
      have e2 := h2 2 (by decide) (nodeU_chart.symm (nodeSa_c a₂ / nodeU_chart w))
      change nodeSec_b β (glLength a₂) (nodeU_chart w) * ‖η (NTSph.comp chain3.k 1
          (rotS ntFlip w))‖ + (1 - nodeSec_b β (glLength a₂) (nodeU_chart w)) *
          ‖η (NTSph.comp chain3.k 2 (nodeU_chart.symm (nodeSa_c a₂ / nodeU_chart w)))‖ ≤ B₂
      nlinarith

end Margin

end GWMemoir
