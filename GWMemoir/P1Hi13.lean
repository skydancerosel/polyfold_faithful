import GWMemoir.P1Hi12

/-!
# Countably many charts for the stable maps with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22, for the types
`nod s` of the stable maps of the class `[ℙ¹]`.

* `P1hiSmN Q`: the condition `Q` on a chart holds for all small radii of the sections, and then for
  all small bounds of the gluing parameter, which may depend on the chart;
* `p1hiGoodN w`: the maps on two spheres of class `(3, δ₀)`, with matching values, of areas `∫ ω`,
  `0`, which are normalized at the slice point `e₁` with the value `w`;
* `p1hi_norm_nod`: every stable map of the type `nod s` is of this form up to an automorphism, with
  `w` in a given dense set;
* **`p1hi_countable_nod`**: countably many charts with the conditions `P1hfOK` and `Q` contain every
  stable map of the types `nod s` over the gluing parameter `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-- The continuous maps of a surface to `S²` form a second countable space. -/
lemma p1hi_sc_maps {m : ℕ} (X : NodalSurface m) : SecondCountableTopology C(X.S, S2) := by
  have : SecondCountableTopology X.S := ChartedSpace.secondCountable_of_sigmaCompact E2 X.S
  infer_instance

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **A condition on the charts which holds for all small radii**: there is `r₁ > 0` such that for
every chart `D` with `P1hfOK` and `r ≤ r₁` the condition holds after lowering the bound `s` of the
gluing parameter below some `s₀(D) > 0`. -/
def P1hiSmN (Q : P1hfDat → Prop) : Prop :=
  ∃ r₁ > 0, ∀ D : P1hfDat, P1hfOK hA δ h0 hmono hD D → D.r ≤ r₁ →
    ∃ s₀ > 0, ∀ (s : ℝ) (hs : 0 < s), s ≤ s₀ → s ≤ D.s → Q { D with s := s, spos := hs }

lemma P1hiSmN.and {Q Q' : P1hfDat → Prop} (h : P1hiSmN hA δ h0 hmono hD Q)
    (h' : P1hiSmN hA δ h0 hmono hD Q') : P1hiSmN hA δ h0 hmono hD fun D => Q D ∧ Q' D := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h'⟩ := h'
  refine ⟨min r r', lt_min hr hr', fun D hO hD => ?_⟩
  obtain ⟨s, hs, k⟩ := h D hO (hD.trans (min_le_left _ _))
  obtain ⟨s', hs', k'⟩ := h' D hO (hD.trans (min_le_right _ _))
  exact ⟨min s s', lt_min hs hs', fun t ht h1 h2 => ⟨k t ht (h1.trans (min_le_left _ _)) h2,
    k' t ht (h1.trans (min_le_right _ _)) h2⟩⟩

/-- A condition on the radius `r` alone. -/
lemma p1hiSmN_of_rad {Q : ℝ → Prop} {r₁ : ℝ} (hr : 0 < r₁) (h : ∀ r, 0 < r → r ≤ r₁ → Q r) :
    P1hiSmN hA δ h0 hmono hD fun D => Q D.r :=
  ⟨r₁, hr, fun D _ hD => ⟨1, one_pos, fun _ _ _ _ => h _ D.pos hD⟩⟩

/-- **The normalized maps on two spheres with the value `w` at the slice point.** -/
def p1hiGoodN (d : ℝ) (w : S2) : Set C(twoSpheres.S, S2) :=
  {u | P1jcReg twoSpheres 3 d u ∧ u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)) ∧
    twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA ∧
    twoSpheres.area omS2 u (Sum.inr (pt 0)) = 0 ∧ P1hiLow (fun z => u (Sum.inl z)) (pt 1) ∧
    u (Sum.inl (pt 1)) ≠ u (Sum.inl (pt 0)) ∧ u (Sum.inl (pt 1)) ≠ u (Sum.inl (pt 2)) ∧
    u (Sum.inl (pt 1)) = w}

/-- **The normalization of a stable map with one node**: up to an automorphism of the nodal domain
it has the slice point `e₁`, with a value in a given dense set. -/
theorem p1hi_norm_nod {d : ℝ} (hd : 0 < d) (hd' : d ≤ 2 * Real.pi) {W : Set S2} (hW : Dense W)
    (lab : Fin 3) {u : S22 → S2} (hreg : P1jcReg (p1NDom0 lab) 3 d u)
    (hm : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)))
    (hmain : (p1NDom0 lab).area omS2 u (Sum.inl (pt 0) : S22) = p1soA)
    (hghost : (p1NDom0 lab).area omS2 u (Sum.inr (pt 0) : S22) = 0) :
    ∃ w ∈ W, ∃ u' ∈ p1hiGoodN d w, ∃ f : (p1NDom0 lab).Iso (p1NDom0 lab),
      ∀ z : S22, u' z = u (f.φ z) := by
  have hreg2 : P1jcReg twoSpheres 3 d u := ⟨hreg.1, hreg.2, hreg.3⟩
  obtain ⟨q₀, hq00, hq02, hC0, hinj0, hv00, hv02⟩ := p1hi_exists_slice hreg2 hd hd' hmain
  have hcu : ContinuousAt (fun z : S2 => u (Sum.inl z)) q₀ := hC0.continuousAt
  obtain ⟨q, ⟨⟨hq0, hq2⟩, hv0, hv2⟩, hqW, hC, hinj⟩ := p1hi_slice_dense hC0 hinj0 hW
    (P := fun q => (q ≠ pt 0 ∧ q ≠ pt 2) ∧ u (Sum.inl q) ≠ u (Sum.inl (pt 0)) ∧
      u (Sum.inl q) ≠ u (Sum.inl (pt 2)))
    (((continuousAt_id.eventually_ne hq00).and (continuousAt_id.eventually_ne hq02)).and
      ((hcu.eventually_ne hv00).and (hcu.eventually_ne hv02)))
  set f := p1nnDom lab q hq0 hq2 with hf
  set u' : S22 → S2 := fun z => u (f.φ z) with hu'
  have hfl : ∀ z : S2, u' (Sum.inl z) = u (Sum.inl (p1nnMu q hq0 hq2 z)) := fun z => rfl
  have hfr : ∀ z : S2, u' (Sum.inr z) = u (Sum.inr z) := fun z => rfl
  have hr1 := p1hc_reg_comp f hreg
  have hr' : P1jcReg twoSpheres 3 d u' := ⟨hr1.1, hr1.2, hr1.3⟩
  have hm' : twoSpheres.area omS2 u' (Sum.inl (pt 0)) = p1soA := by
    refine (p1hc_area_comp f le_rfl hd hd' hreg (Sum.inl (pt 0) : S22)).trans ?_
    change (p1NDom0 lab).area omS2 u (Sum.inl (p1nnMu q hq0 hq2 (pt 0)) : S22) = _
    rw [p1nnMu_e0]; exact hmain
  have hg' : twoSpheres.area omS2 u' (Sum.inr (pt 0)) = 0 :=
    (p1hc_area_comp f le_rfl hd hd' hreg (Sum.inr (pt 0) : S22)).trans hghost
  have hmt : u' (Sum.inl (pt 2)) = u' (Sum.inr (pt 2)) := by rw [hfl, hfr, p1nnMu_e2]; exact hm
  have hq1 : (p1MobAut (p1nnConf q hq0 hq2)).φ (pt 1) = q := p1nnMu_e1
  have hlow : P1hiLow (fun z => u' (Sum.inl z)) (pt 1) :=
    p1hi_low_comp (f := fun z => u (Sum.inl z)) (p1MobAut (p1nnConf q hq0 hq2)) p1np_pt1_ne_pt2
      (by rw [hq1]; exact hC.mdifferentiableAt one_ne_zero) (by rw [hq1]; exact hinj)
  exact ⟨u (Sum.inl q), hqW, ⟨u', hr'.continuous⟩,
    ⟨hr', hmt, hm', hg', hlow, by
      change u' _ ≠ u' _
      rw [hfl, hfl, p1nnMu_e1, p1nnMu_e0]; exact hv0, by
      change u' _ ≠ u' _
      rw [hfl, hfl, p1nnMu_e1, p1nnMu_e2]; exact hv2, by
      change u' _ = _
      rw [hfl, p1nnMu_e1]⟩, f, fun z => rfl⟩

/-- The maps in the chart `D` over the gluing parameter `0`. -/
def p1hiCovN (D : P1hfDat) : Set (S22 → S2) :=
  {u | ∃ y : (p1NEuSc hA δ h0 hmono hD) 0, ‖y‖ < D.r ∧
    p1hfMap0 D.A (p1NEta hA δ h0 hmono hD y) = u}

variable (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0)

include hG hσ hδ0 in
/-- **Countably many charts for the normalized maps with a given value at the slice point.** -/
theorem p1hi_countable_goodN (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ : δ 0 < 2 * Real.pi) {Q : P1hfDat → Prop}
    (hQ : P1hiSmN hA δ h0 hmono hD Q) (lab : Fin 3) (w : S2) :
    ∃ T : Set {D : P1hfDat // (P1hfOK hA δ h0 hmono hD D ∧ Q D) ∧ D.lab = lab}, T.Countable ∧
      ∀ u ∈ p1hiGoodN (δ 0) w, ∃ D ∈ T, ⇑u ∈ p1hiCovN hA δ h0 hmono hD D.1 := by
  have := p1hi_secondCountable (p1NEuSc hA δ h0 hmono hD)
  have := p1hi_sc_maps twoSpheres
  obtain ⟨r₁, hr₁, hQ⟩ := hQ
  refine p1hi_lindelof (p1hi_move_two hA hG δ h0 hmono hD hσ)
    (fun D : {D : P1hfDat // (P1hfOK hA δ h0 hmono hD D ∧ Q D) ∧ D.lab = lab} => p1hiCovN hA δ h0 hmono hD D.1)
    (p1hiGoodN (δ 0) w) {B | B.act p1NFold (Sum.inl (pt 1)) = w} (fun B => p1hiNear B p1NFold)
    (fun B => p1hi_isOpen_near B contMDiff_p1NFold.continuous) ?_ ?_ ?_
  · rintro u ⟨hreg, hm, hmain, hghost, -, -, -, hw⟩
    obtain ⟨K, hK, h1⟩ := p1hi_exists_near_two hreg hδ0 hδ.le hm hmain hghost
    obtain ⟨e, he, h2⟩ := p1hi_near_img hK
    obtain ⟨B, hB, hd, hv⟩ := h1 e he
    exact ⟨B, hv.trans hw, h2 B p1NFold u hB hd⟩
  · rintro B hB u ⟨hreg, hm, -, -, -, -, -, hw⟩ huB
    have hW := p1hf_reg0 B.inv h0 (p1hi_reg_of hreg hm)
    have hW1 : B.inv.act u (Sum.inl (pt 1)) = pt 1 := by
      have h3 := congrFun (B.inv_act_act p1NFold) (Sum.inl (pt 1))
      change p1Mob _ (B.act p1NFold (Sum.inl (pt 1))) = _ at h3
      rw [show B.act p1NFold (Sum.inl (pt 1)) = u (Sum.inl (pt 1)) from
        (show B.act p1NFold (Sum.inl (pt 1)) = w from hB).trans hw.symm] at h3
      exact h3
    obtain ⟨x, hx⟩ := p1hi_two hA hG δ h0 hmono hD hδ hW huB hW1
    have h4 : p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) = B.inv.act u := funext hx
    exact ⟨x, (congrArg B.act h4).trans (B.act_inv_act u)⟩
  · rintro u ⟨hreg, hm, hmain, hghost, ⟨c, hc, t, ht, hlow⟩, hv0, hv2, -⟩ K hK
    obtain ⟨r₀, hr₀, hok⟩ := p1hi_ok_unif hA δ h0 hmono hD hs0 hδ0 hδ hreg hmain hghost hc ht hlow
      hv0 hv2 hK
    have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
    refine ⟨min r₀ r₁, hr, fun S hS y hy he => ?_⟩
    obtain ⟨s₁, s₀, hs₀, hok⟩ := hok S hS y (hy.trans_le (min_le_left _ _)) he lab
    obtain ⟨s₂, hs₂, hq⟩ := hQ _ (hok _ s₀ hr hs₀ (min_le_left _ _) le_rfl) (min_le_right _ _)
    have hs : 0 < min s₀ s₂ := lt_min hs₀ hs₂
    exact ⟨⟨_, ⟨hok (min r₀ r₁) (min s₀ s₂) hr hs (min_le_left _ _) (min_le_left _ _),
      hq (min s₀ s₂) hs (min_le_right _ _) (min_le_left _ _)⟩, rfl⟩, fun y' hy' => ⟨y', hy', rfl⟩⟩

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **Countably many charts for the stable maps with one node.**  Let `Q` be a condition on the
charts which holds for all small radii.  There is a countable set `𝒯` of charts with `P1hfOK` and `Q`
such that every stable map of one of the types `nod s` is isomorphic to an object over `a = 0` of a
chart of `𝒯`. -/
theorem p1hi_countable_nod (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ : δ 0 < 2 * Real.pi) {Q : P1hfDat → Prop}
    (hQ : P1hiSmN hA δ h0 hmono hD Q) : ∃ 𝒯 : Set P1hfDat, 𝒯.Countable ∧
      (∀ D ∈ 𝒯, P1hfOK hA δ h0 hmono hD D ∧ Q D) ∧
      ∀ {α : StableMap omS2 3 3 (δ 0)} {s : Fin 3}, P1hcForm (.nod s) α →
        ∃ D ∈ 𝒯, ∃ (h : P1hfOK hA δ h0 hmono hD D)
          (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D), D.lab = s ∧ x.1.1 = 0 ∧
            Nonempty (α.Iso (p1hfObj h x)) := by
  choose T hT hTc using fun (lab : Fin 3) (w : S2) => p1hi_countable_goodN hA δ h0 hmono hD hG hσ
    hδ0 hs0 hδ hQ lab w
  obtain ⟨W, hWc, hWd⟩ := exists_countable_dense S2
  refine ⟨⋃ lab, ⋃ w ∈ W, Subtype.val '' T lab w, countable_iUnion fun lab =>
    hWc.biUnion fun w _ => (hT lab w).image _, fun D hD' => ?_, fun {α s} hα => ?_⟩
  · obtain ⟨lab, hD'⟩ := mem_iUnion.1 hD'
    obtain ⟨w, -, D', -, rfl⟩ := mem_iUnion₂.1 hD'
    exact D'.2.1
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd
  have hgh : p1soK (p1NDom0 s) (Sum.inr (pt 0) : S22) ≠ p1soK (p1NDom0 s) (Sum.inl (pt 2) : S22) :=
    fun e => by
      have h1 := p1soK_eq'.1 e
      have h2 : (Sum.inr (pt 0) : S22) ∈ connectedComponent (Sum.inl (pt 2) : S22) :=
        h1 ▸ mem_connectedComponent
      rw [connectedComponent_inl] at h2
      obtain ⟨z, hz⟩ := h2
      exact absurd hz (by simp)
  obtain ⟨w, hw, u', hu', f, hf⟩ := p1hi_norm_nod hδ0 hδ.le hWd s U.reg (U.matching _ _ rfl)
    ((p1so_area_congr_comp (X := p1NDom0 s) (p1hf_inl_comp _ _)).trans U.main) (U.ghost _ hgh)
  obtain ⟨⟨D, ⟨hOK, hq⟩, rfl⟩, hDT, y, hy, he⟩ := hTc s w u' hu'
  have hx : ((0, y) : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) ∈
      p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D :=
    ⟨(mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2
      ⟨by change ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact saA1_pos hG,
        p1NProj_zero hA δ h0 hmono hD hG hσ hβ y, hy⟩,
      by change ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact D.spos⟩
  obtain ⟨g1, g2⟩ := p1hfObj_zero_dom_u hOK ⟨_, hx⟩ rfl
  obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl g1 g2 f
    fun z => (congrFun he z).trans (hf z)
  exact ⟨D, mem_iUnion.2 ⟨D.lab, mem_biUnion hw ⟨_, hDT, rfl⟩⟩, hOK, ⟨_, hx⟩, rfl, rfl,
    ⟨F.trans G⟩⟩

end GWMemoir
