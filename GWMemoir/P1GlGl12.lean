import GWMemoir.P1GlGl11

/-!
# The change of centre as a local sc-diffeomorphism of the models; one centre per point suffices

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points, read through the smooth parametrizations), §3.1 (p. 66), for genus `0`, three marked
points and `Q = S²`.

Let a stable map `α` be represented in the model at a centre `C` at `z` and in the model at a
centre `C'` at `z'` (`p1ggcRep`, `GWMemoir.P1GlGl4`).  With the continuous representatives
`η₀` of `z` and `η₀'` of `z'`, `ex(u, η₀) = ex(u', η₀')`, so `ex(u(y), η₀(y))` lies in the
hemisphere of `u'(y)` and conversely; compactness gives margins `m₀, m₁ > 0`
(`p1g10_exists_margin`).  The maps `F = p1g10F C C' m₀` and `G = p1g10F C' C m₁` of
`GWMemoir.P1GlGl11` are inverse to each other near `z` and `z'`:

* **`p1g10_margin_ball`**: the margin persists on a ball (`p1g10_incD_le`);
* **`p1g10_inv`**: `G (F x) = x` near `x₀`;
* `p1g10Bm`: a map of the section spaces read between two ball models;
* **`p1g10_exists_chg`**: an sc-diffeomorphism `κ` of a neighbourhood `U` of `z` onto its image,
  carrying every stable map represented at `b ∈ U` (centre `C`) to one represented at `κ b`
  (centre `C'`).

## Local charts

* **`p1g10_locChart_chg`**: a local chart of a uniformizer `Ψ` at `q` into the model at `C`
  gives one into the model at `C'` whenever `Ψ(q)` is represented at `C'`;
* **`p1g10_chartAt_chg`**: the same for `P1gcChartAt`.

## The per-chart condition of `GWMemoir.P1GlGl5`

* `P1g10CChartsOne D i`: every point `q ∉ V_i` represented at some centre has a local chart into
  the model at some centre (one centre per point);
* **`p1g10_cChartsOff_of_one`**: it implies `P1g2CChartsOff D i` (every centre at which `q` is
  represented);
* `p1g10_cChartsOne_sm`: witness for `Ψ_sm`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The margin on a ball and the inverse -/

section Inv

variable (C C' : P1ggCentre)

/-- The constant of the sup bound at a centre. -/
abbrev p1g10KC : ℝ := p1g10K C.hu C.A C.hA

/-- **The margin persists on a ball**: if `⟪u'(y), u(y) + ι η₀(y)⟫ ≥ 2m` and
`K ‖x − x₀‖ ≤ m`, then `⟪u'(y), u(y) + ι η(y)⟫ ≥ m` for the continuous representative `η` of
`x`. -/
theorem p1g10_margin_ball {m : ℝ} {x₀ x : C.W 0} {η₀ η : Section E2 sphere3}
    (hc₀ : IsContSection C.u η₀) (hr₀ : IsRep η₀ x₀.1)
    (h2m : ∀ y, 2 * m ≤ inner ℝ ((C'.u y : S2) : E3) (((C.u y : S2) : E3) + incD (C.u y) (η₀ y)))
    (hc : IsContSection C.u η) (hr : IsRep η x.1) (hx : p1g10KC C * ‖x - x₀‖ ≤ m) (y : S2) :
    m ≤ inner ℝ ((C'.u y : S2) : E3) (((C.u y : S2) : E3) + incD (C.u y) (η y)) := by
  have e1 : η - η₀ = η + (-1 : ℝ) • η₀ := by rw [neg_one_smul, sub_eq_add_neg]
  have e2 : (x - x₀).1 = x.1 + (-1 : ℝ) • x₀.1 := by
    rw [neg_one_smul, ← sub_eq_add_neg]; rfl
  have hrd : IsRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (η - η₀) (x - x₀).1 := by
    rw [e1, e2]; exact hr.add (hr₀.smul (-1))
  have hcd : IsContSection (X := sphere3) C.u (η - η₀) := by
    rw [e1]; exact hc.add (hc₀.smul (-1))
  have hb := p1g10_incD_le C.hu C.hA hcd hrd y
  have hn : ‖(x - x₀).1‖ = ‖x - x₀‖ := rfl
  rw [hn] at hb
  have hsplit : incD (C.u y) (η y) = incD (C.u y) (η₀ y) + incD (C.u y) ((η - η₀) y) := by
    rw [← map_add]
    congr 1
    change η y = η₀ y + (η y - η₀ y)
    abel
  have hcs := abs_real_inner_le_norm ((C'.u y : S2) : E3) (incD (C.u y) ((η - η₀) y))
  have hn1 : ‖((C'.u y : S2) : E3)‖ = 1 := norm_eq_of_mem_sphere _
  rw [hn1, one_mul] at hcs
  have h2 := h2m y
  rw [hsplit, ← add_assoc, inner_add_right]
  have h3 := neg_abs_le (inner ℝ ((C'.u y : S2) : E3) (incD (C.u y) ((η - η₀) y)))
  linarith

variable {C C'}

/-- **The change of centre back and forth is the identity near `x₀`.** -/
theorem p1g10_inv {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m') {x₀ : C.W 0} {y₀ : C'.W 0}
    {η₀ η₀' : Section E2 sphere3} (hc₀ : IsContSection C.u η₀) (hr₀ : IsRep η₀ x₀.1)
    (h2m : ∀ y, 2 * m ≤ inner ℝ ((C'.u y : S2) : E3) (((C.u y : S2) : E3) + incD (C.u y) (η₀ y)))
    (hc₀' : IsContSection C'.u η₀') (hr₀' : IsRep η₀' y₀.1)
    (h2m' : ∀ y, 2 * m' ≤
      inner ℝ ((C.u y : S2) : E3) (((C'.u y : S2) : E3) + incD (C'.u y) (η₀' y)))
    {x : C.W 0} (hx : p1g10KC C * ‖x - x₀‖ ≤ m)
    (hy : p1g10KC C' * ‖p1g10F C C' hm x - y₀‖ ≤ m') :
    p1g10F C' C hm' (p1g10F C C' hm x) = x := by
  obtain ⟨η, hc, hr⟩ := S2Deg.deg_exists_rep C.hu C.hA C.δ C.h0 C.hmono x
  have hin := p1g10_margin_ball C C' hc₀ hr₀ h2m hc hr hx
  obtain ⟨hc', hr'⟩ := p1g10F_isRep C C' hm hc hr hin
  have hin' := p1g10_margin_ball C' C hc₀' hr₀' h2m' hc' hr' hy
  obtain ⟨-, hr''⟩ := p1g10F_isRep C' C hm' hc' hr' hin'
  have hh : ∀ y, ncM_localAddition.ex ⟨C.u y, η y⟩ ∈ ncM_hemi (C'.u y) := fun y =>
    p1g9_hemi_of_inner (lt_of_lt_of_le hm (hin y))
  have e : p1g9Sec C'.u C.u (p1g9Sec C.u C'.u η) = η :=
    funext fun y => p1g9_chg_chg (hh y)
  rw [e] at hr''
  exact Subtype.ext (secRep_unique hr'' hr)

end Inv

/-! ## 2. Maps between ball models -/

section Bm

variable {W W' : ScBanach}

/-- **A map of the section spaces read between the ball models** `B_R → B_{R'}`: `f` where its
value lies in `B_{R'}`, `0` elsewhere. -/
def p1g10Bm (f : W 0 → W' 0) {R : ℝ} (R' : ℝ) (hR' : 0 < R') (b : p1ggcO W R) : p1ggcO W' R' := by
  classical
  exact ULift.up (if h : ‖f b.down.1‖ < R' then ⟨f b.down.1, mem_ball_zero_iff.2 h⟩
    else ⟨0, mem_ball_self hR'⟩)

lemma p1g10Bm_val {f : W 0 → W' 0} {R R' : ℝ} {hR' : 0 < R'} {b : p1ggcO W R}
    (h : ‖f b.down.1‖ < R') : (p1g10Bm f R' hR' b).down.1 = f b.down.1 := by
  simp only [p1g10Bm, dif_pos h]

lemma p1g10_continuous_down {R : ℝ} : Continuous fun b : p1ggcO W R => b.down.1 :=
  continuous_subtype_val.comp continuous_uliftDown

end Bm

/-! ## 3. The local sc-diffeomorphism -/

section Chg

variable {C C' : P1ggCentre} {d : ℝ}

lemma p1g10_continuous_F {m : ℝ} (hm : 0 < m) : Continuous (p1g10F C C' hm) :=
  continuousOn_univ.1 ((isScSmooth_p1g10F C C' hm) 0).continuousOn_base

/-- **The change of centre between the models at `C` and `C'`** near a point represented in both:
an sc-diffeomorphism `κ` of a neighbourhood `U` of `z` onto its image, carrying every stable map
represented at `b ∈ U` to one represented at `κ b`. -/
theorem p1g10_exists_chg {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') {α : StableMap omS2 3 3 d}
    {z : p1ggcO C.W R} {z' : p1ggcO C'.W R'} (hz : p1ggcRep C R α z)
    (hz' : p1ggcRep C' R' α z') :
    ∃ (U : Set (p1ggcO C.W R)) (κ : p1ggcO C.W R → p1ggcO C'.W R')
      (κ' : p1ggcO C'.W R' → p1ggcO C.W R), z ∈ U ∧
      (p1ggcPoly C.W hR).IsScDiffeoOn (p1ggcPoly C'.W hR') κ κ' U (κ '' U) ∧
      ∀ b ∈ U, ∀ β : StableMap omS2 3 3 d, p1ggcRep C R β b → p1ggcRep C' R' β (κ b) := by
  obtain ⟨⟨η₀, hc₀, hr₀⟩, φ, hφ⟩ := hz
  obtain ⟨⟨η₀', hc₀', hr₀'⟩, φ', hφ'⟩ := hz'
  -- the two readings of `α` agree on `S²`
  have hex : ∀ y, ncM_localAddition.ex ⟨C.u y, η₀ y⟩ = ncM_localAddition.ex ⟨C'.u y, η₀' y⟩ := by
    intro y
    have hid := p1sm_sphere3_iso_apply (φ.symm.trans φ') y
    have h1 := hφ η₀ hc₀ hr₀ (φ.symm.φ y)
    have h2 := hφ' η₀' hc₀' hr₀' (φ.symm.φ y)
    rw [NodalSurface.Iso.apply_symm_apply] at h1
    change φ'.φ (φ.symm.φ y) = y at hid
    rw [hid] at h2
    exact h1.trans h2.symm
  have hh : ∀ y, ncM_localAddition.ex ⟨C.u y, η₀ y⟩ ∈ ncM_hemi (C'.u y) := fun y => by
    rw [hex]; exact p1g10_ex_mem_hemi _ _
  have hh' : ∀ y, ncM_localAddition.ex ⟨C'.u y, η₀' y⟩ ∈ ncM_hemi (C.u y) := fun y => by
    rw [← hex]; exact p1g10_ex_mem_hemi _ _
  obtain ⟨m₀, hm₀, h2m₀⟩ := p1g10_exists_margin C.hu.continuous C'.hu.continuous hc₀ hh
  obtain ⟨m₁, hm₁, h2m₁⟩ := p1g10_exists_margin C'.hu.continuous C.hu.continuous hc₀' hh'
  have hsec : p1g9Sec C.u C'.u η₀ = η₀' := funext fun y => by
    change ncM_exInv (C'.u y) (ncM_localAddition.ex ⟨C.u y, η₀ y⟩) = η₀' y
    rw [hex]; exact ncM_exInv_ex _ _
  set F := p1g10F C C' hm₀ with hF
  set G := p1g10F C' C hm₁ with hG
  set x₀ : C.W 0 := z.down.1
  set y₀ : C'.W 0 := z'.down.1
  set K := p1g10KC C
  set K' := p1g10KC C'
  have hK := p1g10K_nonneg C.hu C.A C.hA
  have hK' := p1g10K_nonneg C'.hu C'.A C'.hA
  have hm₀' : ∀ y, m₀ ≤ inner ℝ ((C'.u y : S2) : E3) (((C.u y : S2) : E3) + incD (C.u y) (η₀ y)) :=
    fun y => by linarith [h2m₀ y]
  have hFx₀ : F x₀ = y₀ := by
    obtain ⟨-, hr⟩ := p1g10F_isRep C C' hm₀ hc₀ hr₀ hm₀'
    rw [hsec] at hr
    exact Subtype.ext (secRep_unique hr hr₀')
  -- the inverses
  have hGF : ∀ x : C.W 0, K * ‖x - x₀‖ ≤ m₀ → K' * ‖F x - y₀‖ ≤ m₁ → G (F x) = x :=
    fun x hx hy => p1g10_inv hm₀ hm₁ hc₀ hr₀ h2m₀ hc₀' hr₀' h2m₁ hx hy
  have hFG : ∀ y : C'.W 0, K' * ‖y - y₀‖ ≤ m₁ → K * ‖G y - x₀‖ ≤ m₀ → F (G y) = y :=
    fun y hy hx => p1g10_inv hm₁ hm₀ hc₀' hr₀' h2m₁ hc₀ hr₀ h2m₀ hy hx
  -- the open sets
  set U : Set (p1ggcO C.W R) := {b | K * ‖b.down.1 - x₀‖ < m₀} ∩
    ({b | K' * ‖F b.down.1 - y₀‖ < m₁} ∩ {b | ‖F b.down.1‖ < R'}) with hU
  set V : Set (p1ggcO C'.W R') := {b | K' * ‖b.down.1 - y₀‖ < m₁} ∩
    ({b | K * ‖G b.down.1 - x₀‖ < m₀} ∩ {b | ‖G b.down.1‖ < R}) with hV
  have hFc := p1g10_continuous_F (C := C) (C' := C') hm₀
  have hGc := p1g10_continuous_F (C := C') (C' := C) hm₁
  have hUo : IsOpen U :=
    (isOpen_lt (continuous_const.mul ((p1g10_continuous_down).sub continuous_const).norm)
      continuous_const).inter
      ((isOpen_lt (continuous_const.mul ((hFc.comp p1g10_continuous_down).sub
        continuous_const).norm) continuous_const).inter
      (isOpen_lt (hFc.comp p1g10_continuous_down).norm continuous_const))
  have hVo : IsOpen V :=
    (isOpen_lt (continuous_const.mul ((p1g10_continuous_down).sub continuous_const).norm)
      continuous_const).inter
      ((isOpen_lt (continuous_const.mul ((hGc.comp p1g10_continuous_down).sub
        continuous_const).norm) continuous_const).inter
      (isOpen_lt (hGc.comp p1g10_continuous_down).norm continuous_const))
  set κ := p1g10Bm F R' hR' (R := R) with hκ
  set κ' := p1g10Bm G R hR (R := R') with hκ'
  have hmaps : MapsTo κ U V := fun b hb => by
    have hv : (κ b).down.1 = F b.down.1 := p1g10Bm_val hb.2.2
    have hgf := hGF _ hb.1.le hb.2.1.le
    refine ⟨?_, ?_, ?_⟩
    · change K' * ‖(κ b).down.1 - y₀‖ < m₁; rw [hv]; exact hb.2.1
    · change K * ‖G (κ b).down.1 - x₀‖ < m₀; rw [hv, hgf]; exact hb.1
    · change ‖G (κ b).down.1‖ < R; rw [hv, hgf]; exact p1ggc_lt b
  have hmaps' : MapsTo κ' V U := fun b hb => by
    have hv : (κ' b).down.1 = G b.down.1 := p1g10Bm_val hb.2.2
    have hfg := hFG _ hb.1.le hb.2.1.le
    refine ⟨?_, ?_, ?_⟩
    · change K * ‖(κ' b).down.1 - x₀‖ < m₀; rw [hv]; exact hb.2.1
    · change K' * ‖F (κ' b).down.1 - y₀‖ < m₁; rw [hv, hfg]; exact hb.1
    · change ‖F (κ' b).down.1‖ < R'; rw [hv, hfg]; exact p1ggc_lt b
  have hd : (p1ggcPoly C.W hR).IsScDiffeoOn (p1ggcPoly C'.W hR') κ κ' U V := by
    refine ⟨?_, ?_, hmaps, hmaps', fun b hb => ?_, fun b hb => ?_⟩
    · exact saC_isScSmoothOn_retract _ _ _ _ hUo (isScDomain_univ _) (isScSmooth_p1g10F C C' hm₀)
        (fun _ _ => trivial) fun b hb => p1g10Bm_val hb.2.2
    · exact saC_isScSmoothOn_retract _ _ _ _ hVo (isScDomain_univ _) (isScSmooth_p1g10F C' C hm₁)
        (fun _ _ => trivial) fun b hb => p1g10Bm_val hb.2.2
    · refine ULift.ext _ _ (Subtype.ext ?_)
      have hv : (κ b).down.1 = F b.down.1 := p1g10Bm_val hb.2.2
      have hv' : (κ' (κ b)).down.1 = G (κ b).down.1 := p1g10Bm_val (hmaps hb).2.2
      rw [hv', hv, hGF _ hb.1.le hb.2.1.le]
    · refine ULift.ext _ _ (Subtype.ext ?_)
      have hv : (κ' b).down.1 = G b.down.1 := p1g10Bm_val hb.2.2
      have hv' : (κ (κ' b)).down.1 = F (κ' b).down.1 := p1g10Bm_val (hmaps' hb).2.2
      rw [hv', hv, hFG _ hb.1.le hb.2.1.le]
  have hzU : z ∈ U := by
    refine ⟨?_, ?_, ?_⟩
    · change K * ‖x₀ - x₀‖ < m₀; rw [sub_self, norm_zero, mul_zero]; exact hm₀
    · change K' * ‖F x₀ - y₀‖ < m₁; rw [hFx₀, sub_self, norm_zero, mul_zero]; exact hm₁
    · change ‖F x₀‖ < R'; rw [hFx₀]; exact p1ggc_lt z'
  refine ⟨U, κ, κ', hzU, by rw [hd.image_eq]; exact hd, fun b hb β hβ => ?_⟩
  -- the representation
  obtain ⟨⟨η, hc, hr⟩, ψ, hψ⟩ := hβ
  have hv : (κ b).down.1 = F b.down.1 := p1g10Bm_val hb.2.2
  have hin := p1g10_margin_ball C C' hc₀ hr₀ h2m₀ hc hr hb.1.le
  obtain ⟨hc', hr'⟩ := p1g10F_isRep C C' hm₀ hc hr hin
  have hb' : C'.blk (κ b) = (F b.down.1).1 := by
    change (κ b).down.1.1 = _; rw [hv]
  have hr'' : IsRep (A := C'.A) (p1g9Sec C.u C'.u η) (C'.blk (κ b)) := by rw [hb']; exact hr'
  refine ⟨⟨_, hc', hr''⟩, ψ, fun η' hcη hrη x => ?_⟩
  have e : η' = p1g9Sec C.u C'.u η := p1g10_rep_eq C'.hu C'.hA hcη hrη hc' hr''
  subst e
  have hh1 : ncM_localAddition.ex ⟨C.u (ψ.φ x), η (ψ.φ x)⟩ ∈ ncM_hemi (C'.u (ψ.φ x)) :=
    p1g9_hemi_of_inner (lt_of_lt_of_le hm₀ (hin _))
  change ncM_localAddition.ex ⟨C'.u (ψ.φ x), p1g9Chg (C.u (ψ.φ x)) (C'.u (ψ.φ x)) (η (ψ.φ x))⟩ =
    β.u x
  rw [p1g9_ex_chg hh1]
  exact hψ η hc hr x

end Chg

/-! ## 4. Local charts into the models at two centres -/

section Chart

variable {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {C C' : P1ggCentre}

/-- **The change of centre of a local chart**: a local chart of `Ψ` at `q` into the model at
`C` gives one into the model at `C'` when `Ψ(q)` is represented at `C'`. -/
theorem p1g10_locChart_chg {Φ : (t4gCat Ob haut).Uniformizer} {q : Φ.O} {R R' : ℝ}
    (hR : 0 < R) (hR' : 0 < R') (H : P1ggLocChart Φ (p1ggcPoly C.W hR) (p1ggcRep C R) q)
    {z' : p1ggcO C'.W R'} (hz' : p1ggcRep C' R' (Φ.obj q).1 z') :
    P1ggLocChart Φ (p1ggcPoly C'.W hR') (p1ggcRep C' R') q := by
  obtain ⟨W, τ₀, g₀, hqW, hd, hr⟩ := H
  obtain ⟨U, κ, κ', hqU, hdκ, hrκ⟩ := p1g10_exists_chg hR hR' (hr q hqW) hz'
  set W' := W ∩ τ₀ ⁻¹' U with hW'
  have hW'o : IsOpen W' :=
    hd.isScSmoothOn.continuousOn.isOpen_inter_preimage hd.isOpen_source hdκ.isOpen_source
  have hd₁ := hd.restrict hW'o inter_subset_left
  set Y := τ₀ '' W ∩ g₀ ⁻¹' W' with hY
  have hYo : IsOpen Y :=
    hd.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage hd.isOpen_target hW'o
  have hYsub : Y ⊆ U := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := hy.1
    have h1 := hy.2
    rw [mem_preimage, hd.left_inv p hp] at h1
    exact h1.2
  have hd₂ := hdκ.restrict hYo hYsub
  have hc := hd₂.comp hd₁
  refine ⟨W', κ ∘ τ₀, g₀ ∘ κ', ⟨hqW, hqU⟩, ?_,
    fun q' hq' => hrκ _ hq'.2 _ (hr q' hq'.1)⟩
  rw [hc.image_eq]
  exact hc

/-- **The change of centre of `P1gcChartAt`.** -/
theorem p1g10_chartAt_chg {Φ : (t4gCat Ob haut).Uniformizer} {q : Φ.O} (H : P1gcChartAt C Φ q)
    {R' : ℝ} {z' : p1ggcO C'.W R'} (hz' : p1ggcRep C' R' (Φ.obj q).1 z') :
    P1gcChartAt C' Φ q := by
  obtain ⟨R, hR, h⟩ := H
  have hR' : 0 < R' := lt_of_le_of_lt (norm_nonneg _) (p1ggc_lt z')
  exact ⟨R', hR', p1g10_locChart_chg hR hR' h hz'⟩

end Chart

/-! ## 5. The per-chart condition from one centre per point -/

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **One centre per point**: every point `q ∉ V_i` represented at some smooth centre has a local
chart into the model at some smooth centre. -/
def P1g10CChartsOne (i : P1GIdx nN nT nC) : Prop :=
  ∀ q, q ∉ p1g2V D i → P1g2CRep D i q → ∃ C : P1ggCentre, P1gcChartAt C (p1g2Psi D i) q

/-- **The per-chart condition `P1g2CChartsOff` from one centre per point.** -/
theorem p1g10_cChartsOff_of_one {i : P1GIdx nN nT nC} (H : P1g10CChartsOne D i) :
    P1g2CChartsOff D i := fun q hq C' R' z' hz' => by
  obtain ⟨C, hC⟩ := H q hq ⟨C', R', z', hz'⟩
  exact p1g10_chartAt_chg hC hz'

/-- **Witness**: one centre per point for `Ψ_sm` (every point lies in `V_sm`). -/
theorem p1g10_cChartsOne_sm : P1g10CChartsOne D .sm :=
  fun z hz => absurd (p1g2_mem_V_sm D z) hz

end Glob

end GWMemoir
