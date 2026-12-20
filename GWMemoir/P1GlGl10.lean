import GWMemoir.P1GlGl9

/-!
# The change of centre on the section spaces: an sc-smooth map between the models at two centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the section
spaces `H^{3,δ₀}(S², u*TS²)` at smooth maps `u` and the change of atlas), Proposition 4.12 and
Theorem 5.7 (pp. 107, 164–169: composition with smooth functions), and Lemmas 3.14–3.17
(pp. 72–75), for genus `0`, three marked points and `Q = S²` with the radial local addition.

For two smooth centres `C`, `C'` (`P1ggCentre`: maps `u, u'`, atlases `A, A'`, weights `δ, δ'`)
the change of centre is `η ↦ η' = ex_{u'}⁻¹ ∘ ex(u, η)`.  Here it is realized as a map

  `p1g10F C C' hm : H^{3,δ₀}(S², u*TS²) → H^{3,δ'₀}(S², u'*TS²)`

which is sc-smooth on the whole section space (**`isScSmooth_p1g10F`**) and equals the change of
centre wherever `⟪u'(y), u(y) + ι η(y)⟫ ≥ m` for all `y` (**`p1g10F_isRep`**).  It is the
composition, on every level, of

* the change of atlas `T₁` from `A` to an atlas `A₂` of `u` whose discs lie in the charts for
  `u` and `u'` (`exists_secTransfer`, `exists_atlas_two`);
* the composition operator of `GWMemoir.P1GlGl9` on the blocks of `A₂`, followed by the cut-off
  `β` into the weight `δ'` (`p1g10SB`; `ChartChange.op` changes the weight of the compactly
  supported disc blocks);
* the change of atlas `T₂` from `A₂`, read as an atlas of `u'` (`reAtlasD`), to `A'`;
* the projection onto the section space at `C'` (`exists_secProj`).

## Tools at a general centre

* `p1g10K`, **`p1g10_incD_le`**: `‖ι η(y)‖ ≤ K ‖v‖` for a continuous section `η` represented by
  `v` (from `S2DegLin.s2_sup_bound`);
* **`p1g10_rep_eq`**: the continuous representative is unique;
* `p1g10_continuous_incD`, `p1g10_continuous_ex`: `y ↦ ι η(y)` and `y ↦ ex(u(y), η(y))` are
  continuous;
* **`p1g10_exists_margin`**: if `ex(u(y), η(y))` lies in the hemisphere of `u'(y)` for all `y`,
  then `⟪u'(y), u(y) + ι η(y)⟫ ≥ 2m` for some `m > 0` (compactness of `S²`);
* `p1g10_isCont_chg`: the section `η'` is continuous along `u'`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The sup bound and the uniqueness of the continuous representative -/

section Sup

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (A : SectionAtlas (E := E2) sphere3 u) (hA : DiscsInCharts A)

include hu hA in
lemma p1g10_exists_fderiv_bound (i : Fin A.nd) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ KP,
    ‖fderiv ℝ (s2Inc (u (A.center i)))
      (extChartAt 𝓘(ℝ, E2) (u (A.center i)) (u (sphere3.discPt (A.center i) (A.ε i) p)))‖ ≤
      M := by
  have hc : ContinuousOn (fun p => extChartAt 𝓘(ℝ, E2) (u (A.center i))
      (u (sphere3.discPt (A.center i) (A.ε i) p))) KP :=
    (continuousOn_extChartAt (u (A.center i))).comp
      (hu.continuous.comp (continuous_discPt sphere3_chartsOnto _ _)).continuousOn
      (fun p hp => hA i p hp)
  obtain ⟨C, hC⟩ := (isCompact_KP.image_of_continuousOn hc).exists_bound_of_continuousOn
    ((contDiff_s2Inc (u (A.center i))).continuous_fderiv (by simp)).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun p hp => (hC _ ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩

/-- The constant of the sup bound in `ℝ³` at the centre `u`. -/
def p1g10K : ℝ :=
  (∑ i, (p1g10_exists_fderiv_bound hu A hA i).choose) * S2DegLin.s2SupK hu A hA

lemma p1g10K_nonneg : 0 ≤ p1g10K hu A hA :=
  mul_nonneg (Finset.sum_nonneg fun i _ => (p1g10_exists_fderiv_bound hu A hA i).choose_spec.1)
    (S2DegLin.s2SupK_nonneg hu A hA)

variable {A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The sup bound in `ℝ³` at the centre `u`**: if `v` represents a continuous section `η`
along `u`, then `‖ι η(y)‖ ≤ K ‖v‖` for every `y`. -/
theorem p1g10_incD_le {η : Section E2 sphere3} (hc : IsContSection u η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (y : S2) :
    ‖incD (u y) (η y)‖ ≤ p1g10K hu A hA * ‖v‖ := by
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j
  have hpK : p ∈ KP := discD_sub_KP (mem_discD_of_core hp)
  have hy := hA i p hpK
  have e : incD (u (sphere3.discPt (A.center i) (A.ε i) p))
      (η (sphere3.discPt (A.center i) (A.ε i) p)) =
      fderiv ℝ (s2Inc (u (A.center i)))
        (extChartAt 𝓘(ℝ, E2) (u (A.center i)) (u (sphere3.discPt (A.center i) (A.ε i) p)))
        (S2DegLin.s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) := by
    rw [p1g9_incD_eq hy]; rfl
  rw [e]
  obtain ⟨hM0, hM⟩ := (p1g10_exists_fderiv_bound hu A hA i).choose_spec
  have hs := S2DegLin.s2_sup_bound hu hA hc hr i hpK
  have hMle : (p1g10_exists_fderiv_bound hu A hA i).choose ≤
      ∑ i, (p1g10_exists_fderiv_bound hu A hA i).choose :=
    Finset.single_le_sum (f := fun i => (p1g10_exists_fderiv_bound hu A hA i).choose)
      (fun i _ => (p1g10_exists_fderiv_bound hu A hA i).choose_spec.1) (Finset.mem_univ i)
  have hK := S2DegLin.s2SupK_nonneg hu A hA
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  calc _ ≤ (p1g10_exists_fderiv_bound hu A hA i).choose *
        (S2DegLin.s2SupK hu A hA * ‖v‖) := mul_le_mul (hM p hpK) hs (norm_nonneg _) hM0
    _ ≤ (∑ i, (p1g10_exists_fderiv_bound hu A hA i).choose) *
        (S2DegLin.s2SupK hu A hA * ‖v‖) :=
        mul_le_mul_of_nonneg_right hMle (mul_nonneg hK (norm_nonneg _))
    _ = p1g10K hu A hA * ‖v‖ := by rw [p1g10K, mul_assoc]

/-- `incD q` is injective. -/
lemma p1g10_incD_inj {q : S2} {v w : E2} (h : incD q v = incD q w) : v = w := by
  rw [← retrD_incD q v, h, retrD_incD]

include hu hA in
/-- **The continuous representative is unique** at a general centre. -/
theorem p1g10_rep_eq {η η' : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0}
    (hc : IsContSection u η) (hr : IsRep η v) (hc' : IsContSection u η')
    (hr' : IsRep η' v) : η = η' := by
  funext y
  have e1 : η - η' = η + (-1 : ℝ) • η' := by rw [neg_one_smul, sub_eq_add_neg]
  have e2 : v + (-1 : ℝ) • v = 0 := by rw [neg_one_smul, add_neg_cancel]
  have hrd : IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (η - η') 0 := by
    rw [e1, ← e2]; exact hr.add (hr'.smul (-1))
  have hcd : IsContSection (X := sphere3) u (η - η') := by
    rw [e1]; exact hc.add (hc'.smul (-1))
  have h := p1g10_incD_le hu hA hcd hrd y
  rw [norm_zero, mul_zero] at h
  have h' : incD (u y) ((η - η') y) = incD (u y) 0 := by
    rw [norm_le_zero_iff.1 h, map_zero]
  have h'' := p1g10_incD_inj h'
  rw [Pi.sub_apply, sub_eq_zero] at h''
  exact h''

end Sup

/-! ## 2. Continuity and the margin -/

section Cont

variable {u u' : sphere3.S → S2} {η : Section E2 sphere3}

/-- **`y ↦ ι η(y)` is continuous** for a continuous section along a continuous `u`. -/
theorem p1g10_continuous_incD (hu : Continuous u) (hc : IsContSection u η) :
    Continuous fun y : S2 => incD (u y) (η y) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  set z := u y₀
  have hsrc : ∀ᶠ y in 𝓝 y₀, u y ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
    hu.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source z).mem_nhds (mem_extChartAt_source z))
  have h2 : ContinuousAt (fun y : S2 => extChartAt 𝓘(ℝ, E2) z (u y)) y₀ :=
    (continuousAt_extChartAt z).comp hu.continuousAt
  have h3 : ContinuousAt (fun y : S2 => fderiv ℝ (s2Inc z) (extChartAt 𝓘(ℝ, E2) z (u y))
      (tangentCoordChange 𝓘(ℝ, E2) (u y) z (u y) (η y))) y₀ :=
    (((contDiff_s2Inc z).continuous_fderiv (by simp)).continuousAt.comp h2).clm_apply (hc y₀)
  refine h3.congr ?_
  filter_upwards [hsrc] with y hy
  exact (p1g9_incD_eq hy (η y)).symm

/-- **`y ↦ ex(u(y), η(y))` is continuous.** -/
theorem p1g10_continuous_ex (hu : Continuous u) (hc : IsContSection u η) :
    Continuous fun y : S2 => (ncM_localAddition.ex ⟨u y, η y⟩ : S2) := by
  have hW : Continuous fun y : S2 => ((u y : S2) : E3) + incD (u y) (η y) :=
    (continuous_subtype_val.comp hu).add (p1g10_continuous_incD hu hc)
  refine continuous_induced_rng.2 ?_
  have e : ((↑) : S2 → E3) ∘ (fun y : S2 => (ncM_localAddition.ex ⟨u y, η y⟩ : S2)) =
      fun y => ‖((u y : S2) : E3) + incD (u y) (η y)‖⁻¹ •
        (((u y : S2) : E3) + incD (u y) (η y)) := funext fun y => p1g9_ex_coe (u y) (η y)
  rw [e]
  exact (hW.norm.inv₀ fun y => norm_ne_zero_iff.2 (ncM_lift_ne_zero (u y) (η y))).smul hW

/-- `⟪q', q + ι v⟫ > 0` iff `ex(q, v)` lies in the hemisphere of `q'`. -/
lemma p1g10_inner_pos_of_hemi {q q' : S2} {v : E2}
    (h : ncM_localAddition.ex ⟨q, v⟩ ∈ ncM_hemi q') :
    0 < inner ℝ (q' : E3) ((q : E3) + incD q v) := by
  have h' : 0 < inner ℝ (q' : E3) ((ncM_localAddition.ex ⟨q, v⟩ : S2) : E3) := h
  rw [p1g9_ex_coe, inner_smul_right] at h'
  have hn : 0 < ‖(q : E3) + incD q v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (ncM_lift_ne_zero q v))
  exact pos_of_mul_pos_right h' hn.le

/-- **The margin by compactness**: if `ex(u(y), η(y))` lies in the hemisphere of `u'(y)` for
every `y`, then `⟪u'(y), u(y) + ι η(y)⟫ ≥ 2m` for some `m > 0`. -/
theorem p1g10_exists_margin (hu : Continuous u) (hu' : Continuous u') (hc : IsContSection u η)
    (hh : ∀ y, ncM_localAddition.ex ⟨u y, η y⟩ ∈ ncM_hemi (u' y)) :
    ∃ m : ℝ, 0 < m ∧ ∀ y, 2 * m ≤ inner ℝ ((u' y : S2) : E3)
      (((u y : S2) : E3) + incD (u y) (η y)) := by
  set f : S2 → ℝ := fun y => inner ℝ ((u' y : S2) : E3) (((u y : S2) : E3) + incD (u y) (η y))
  have hf : Continuous f :=
    (continuous_subtype_val.comp hu').inner
      ((continuous_subtype_val.comp hu).add (p1g10_continuous_incD hu hc))
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  refine ⟨f y₀ / 2, half_pos (p1g10_inner_pos_of_hemi (hh y₀)), fun y => ?_⟩
  have h1 : f y₀ ≤ f y := hy₀ (mem_univ y)
  change 2 * (f y₀ / 2) ≤ f y
  linarith

/-- **The change of centre of a continuous section is continuous** along `u'`. -/
theorem p1g10_isCont_chg (hu : Continuous u) (hu' : Continuous u') (hc : IsContSection u η)
    (hh : ∀ y, ncM_localAddition.ex ⟨u y, η y⟩ ∈ ncM_hemi (u' y)) :
    IsContSection (X := sphere3) u' (p1g9Sec u u' η) :=
  p1g6_isContSection hu' (p1g10_continuous_ex hu hc) hh

/-- `ex(q, v)` lies in the hemisphere of `q`. -/
lemma p1g10_ex_mem_hemi (q : S2) (v : E2) : ncM_localAddition.ex ⟨q, v⟩ ∈ ncM_hemi q := by
  refine p1g9_hemi_of_inner ?_
  rw [ncM_inner_lift]; exact one_pos

end Cont

end GWMemoir
