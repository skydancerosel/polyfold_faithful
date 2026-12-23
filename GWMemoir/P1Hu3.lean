import GWMemoir.P1Hu2
import GWMemoir.P1TTa8

/-!
# The charts at twisted triple points: isomorphisms and relations of the maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12, for two charts at twisted triple points with the data `D`, `D'`.

* **`p1hu3_iso_zero`**, **`p1hu3_iso_ne`**: the relations of the maps by domain maps which carry
  the marked points to each other give isomorphisms of the objects;
* **`p1hu3_rel_of_iso`**: an isomorphism of an object over `a = 0` with an object of the other chart
  gives `a' = 0`, `κ = κ'` and the relation `P1huRel0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {D D' : P1hgDat} (h : P1hgOK hA δ h0 hmono hD D) (h' : P1hgOK hA δ h0 hmono hD D')
  (p : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D) (p' : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D')

local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- The maps on the ghost sphere are continuous. -/
lemma p1hu3_cont_ghost (T : P1hdTw twoSpheres) (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    Continuous fun y : S2 => p1hfMap0 T (ηe x) (Sum.inr y) := by
  have h1 := (p1hf_smooth_inr T).continuous
  have h2 := (p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x).1).comp continuous_inr
  have h3 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘ fun y : S2 =>
      (T.c (Sum.inr y), p1NPre p1NLoc (ηe x) (Sum.inr y))) :=
    contMDiff_p1Mob.continuous.comp (h1.prodMk h2)
  exact h3

/-- **Over `a = a' = 0` the relation gives an isomorphism of the objects.** -/
theorem p1hu3_iso_zero (ha : p.x.1.1 = 0) (ha' : p'.x.1.1 = 0) (hκ : p'.κ = p.κ) {e : p1Conf3}
    (hrel : P1huRel0 hA hD D.l D'.l D.A D'.A p.x.1.2 p'.x.1.2 e) :
    Nonempty ((p1hgObj h p).Iso (p1hgObj h' p')) := by
  obtain ⟨he, hin, hgh⟩ := hrel
  have hL := p1hgOK_lam h p
  have hL' := p1hgOK_lam h' p'
  have hl := p1tco_lam_ne_zero hL
  have hl' := p1tco_lam_ne_zero hL'
  have hμ : D.l / D'.l ≠ 0 := div_ne_zero hl hl'
  have hgh' : ∀ y, p1hfMap0 D'.A (ηe p'.x.1.2) (Sum.inr y) =
      p1hfMap0 D.A (ηe p.x.1.2) (Sum.inr (p1ttSc hμ y)) := by
    refine p1ng1_eq_of_chi (p1hu3_cont_ghost D'.A p'.x.1.2)
      ((p1hu3_cont_ghost D.A p.x.1.2).comp (p1ttSc hμ).contMDiff.continuous)
      (F := ∅) finite_empty fun z _ => ?_
    change _ = p1hfMap0 D.A (ηe p.x.1.2) (Sum.inr (p1ttSc hμ (nodeU_chart.symm z)))
    rw [p1ttSc_chi]
    exact hgh z
  have hdom : ∀ (k k' : ℂ) (hk : P1TripLam D.l k) (hk' : P1TripLam D'.l k'), k' = k →
      ∃ f : (p1TripDom0F D'.l k' hk').Iso (p1TripDom0F D.l k hk),
        (∀ y : S2, f.φ (Sum.inl y : S22) = (Sum.inl (p1Mob e y) : S22)) ∧
        ∀ y : S2, f.φ (Sum.inr y : S22) = (Sum.inr (p1ttSc hμ y) : S22) := by
    rintro k _ hk hk' rfl
    exact ⟨p1ttIso0 hk hk' he hμ (div_mul_cancel₀ _ hl'), fun _ => rfl, fun _ => rfl⟩
  obtain ⟨f, f1, f2⟩ := hdom p.κ p'.κ hL hL' hκ
  have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hgObj0 h p → α' = p1hgObj0 h' p' →
      Nonempty (α'.Iso α) := by
    rintro _ _ rfl rfl
    refine ⟨⟨f, ?_⟩⟩
    rintro (y | y)
    · exact (congrArg (p1hfMap0 D.A (ηe p.x.1.2)) (f1 y)).trans (hin y).symm
    · exact (congrArg (p1hfMap0 D.A (ηe p.x.1.2)) (f2 y)).trans (hgh' y).symm
  obtain ⟨g⟩ := key _ _ (p1hgObj_of_zero h p ha) (p1hgObj_of_zero h' p' ha')
  exact ⟨g.symm⟩

/-- **Over `a, a' ≠ 0` the relation of the glued maps gives an isomorphism of the objects.** -/
theorem p1hu3_iso_ne (ha : p.x.1.1 ≠ 0) (ha' : p'.x.1.1 ≠ 0) {dd : p1Conf3} {C : S2 → S2}
    (hrel : ∀ y, p1hfGl D'.A β p'.x.1.1 (p1NPre p1NLoc (ηe p'.x.1.2)) y =
      p1hfGl D.A β p.x.1.1 (p1NPre p1NLoc (ηe p.x.1.2)) (p1Mob dd y))
    (hconj : ∀ y, p1Mob dd (p1ng1Inv (nodeSa_c p'.x.1.1) y) =
      p1ng1Inv (nodeSa_c p.x.1.1) (C y))
    (hC0 : C (nodeU_chart.symm D'.l) = nodeU_chart.symm D.l) (hC1 : C (-pt 2) = -pt 2)
    (hC2 : C (nodeU_chart.symm (D'.l * p'.κ)) = nodeU_chart.symm (D.l * p.κ)) :
    Nonempty ((p1hgObj h p).Iso (p1hgObj h' p')) := by
  have hL := p1hgOK_lam h p
  have hL' := p1hgOK_lam h' p'
  have hs := p1hg_a_half p
  have hs' := p1hg_a_half p'
  have hdd : ∀ i, p1MAutDiffeo (p1MobAut dd) (p1ttQ p'.x.1.1 hL' i) = p1ttQ p.x.1.1 hL i := by
    obtain ⟨a0, a1, a2⟩ := p1ttQ_eq p.x.1.1 hL
    obtain ⟨b0, b1, b2⟩ := p1ttQ_eq p'.x.1.1 hL'
    intro i
    change p1Mob dd _ = _
    fin_cases i
    · change p1Mob dd (p1ttQ p'.x.1.1 hL' 0) = p1ttQ p.x.1.1 hL 0
      rw [a0, b0, hconj, hC0]
    · change p1Mob dd (p1ttQ p'.x.1.1 hL' 1) = p1ttQ p.x.1.1 hL 1
      rw [a1, b1, hconj, hC1]
    · change p1Mob dd (p1ttQ p'.x.1.1 hL' 2) = p1ttQ p.x.1.1 hL 2
      rw [a2, b2, hconj, hC2]
  set f : (p1TripDomSaF p'.x.1.1 D'.l p'.κ ha' hs' hL').Iso
      (p1TripDomSaF p.x.1.1 D.l p.κ ha hs hL) :=
    (p1ttNm ha' hs' hL').symm.trans ((p1tdSphIso (hu := p1ttQ_injective ha' hs' hL')
      (hv := p1ttQ_injective ha hs hL) (p1MAutDiffeo (p1MobAut dd))
      (p1tt_mob_holo dd) hdd).trans (p1ttNm ha hs hL)) with hf
  have hfv : ∀ w : S2, @Eq S2 (f.φ (nodeSa_mob (nodeSa_c p'.x.1.1) w))
      (nodeSa_mob (nodeSa_c p.x.1.1) (p1Mob dd w)) := fun w => by
    have e1 : (p1ttNm ha' hs' hL').φ w = nodeSa_mob (nodeSa_c p'.x.1.1) w :=
      nodeSaMfd_mobC_apply (nodeSa_c_ne_one ha' hs') (nodeSa_c_ne_I ha' hs') w
    have e2 : (p1ttNm ha' hs' hL').symm.φ (nodeSa_mob (nodeSa_c p'.x.1.1) w) = w := by
      rw [← e1]; exact NodalSurface.Iso.symm_apply_apply _ _
    change nodeSaMfd_mobC (nodeSa_c_ne_one ha hs) (nodeSa_c_ne_I ha hs)
      (p1Mob dd ((p1ttNm ha' hs' hL').symm.φ (nodeSa_mob (nodeSa_c p'.x.1.1) w))) = _
    rw [e2, nodeSaMfd_mobC_apply]
  have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hgObjSa h p ha → α' = p1hgObjSa h' p' ha' →
      Nonempty (α'.Iso α) := by
    rintro _ _ rfl rfl
    refine ⟨⟨f, fun y => ?_⟩⟩
    obtain ⟨w, rfl⟩ : ∃ w : S2, nodeSa_mob (nodeSa_c p'.x.1.1) w = y :=
      (nodeSa_mob_bijective (nodeSa_c_ne_one ha' hs') (nodeSa_c_ne_I ha' hs')).2 y
    refine (congrArg (p1hfMapSa D.A β p.x.1.1 (ηe p.x.1.2)) (hfv w)).trans ?_
    change p1hfGl D.A β p.x.1.1 (p1NPre p1NLoc (ηe p.x.1.2)) (nodeSa_mobInv (nodeSa_c p.x.1.1)
        (nodeSa_mob (nodeSa_c p.x.1.1) (p1Mob dd w))) =
      p1hfGl D'.A β p'.x.1.1 (p1NPre p1NLoc (ηe p'.x.1.2)) (nodeSa_mobInv (nodeSa_c p'.x.1.1)
        (nodeSa_mob (nodeSa_c p'.x.1.1) w))
    rw [nodeSa_mobInv_mob (nodeSa_c_ne_one ha hs) (nodeSa_c_ne_I ha hs),
      nodeSa_mobInv_mob (nodeSa_c_ne_one ha' hs') (nodeSa_c_ne_I ha' hs'), hrel]
  obtain ⟨g⟩ := key _ _ (p1hgObj_of_ne h p ha) (p1hgObj_of_ne h' p' ha')
  exact ⟨g.symm⟩

/-- A nodal object of one chart is not isomorphic to a glued object of the other. -/
theorem p1hu3_type (f : (p1hgObj h p).Iso (p1hgObj h' p')) : p.x.1.1 = 0 ↔ p'.x.1.1 = 0 := by
  have key : ∀ (D D' : P1hgDat) (h : P1hgOK hA δ h0 hmono hD D) (h' : P1hgOK hA δ h0 hmono hD D')
      (p : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D)
      (p' : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D'),
      (p1hgObj h p).Iso (p1hgObj h' p') → p.x.1.1 = 0 → p'.x.1.1 = 0 :=
    fun D D' h h' p p' f ha => by
      by_contra ha'
      have hn := p1cd_nodes_ncard f.φ
      rw [(p1hgObj_zero_dom_u h p ha).1, (p1hgObj_ne_dom_u h' p' ha').1] at hn
      have h1 : (p1TripDom0F D.l p.κ (p1hgOK_lam h p)).nodes.ncard = 1 := Set.ncard_singleton _
      have h2 : (p1TripDomSaF p'.x.1.1 D'.l p'.κ ha' (p1hg_a_half p')
        (p1hgOK_lam h' p')).nodes.ncard = 0 := Set.ncard_empty _
      rw [h1, h2] at hn
      exact absurd hn one_ne_zero
  exact ⟨key _ _ h h' p p' f, key _ _ h' h p' p f.symm⟩

/-- **An isomorphism over `a = 0` gives the relation.** -/
theorem p1hu3_rel_of_iso (ha : p.x.1.1 = 0) (f : (p1hgObj h p).Iso (p1hgObj h' p')) :
    p'.x.1.1 = 0 ∧ p.κ = p'.κ ∧ ∃ e, P1huRel0 hA hD D.l D'.l D.A D'.A p.x.1.2 p'.x.1.2 e := by
  have ha' := (p1hu3_type h h' p p' f).1 ha
  have hL := p1hgOK_lam h p
  have hL' := p1hgOK_lam h' p'
  have hl := p1tco_lam_ne_zero hL
  have hl' := p1tco_lam_ne_zero hL'
  refine ⟨ha', ?_⟩
  have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hgObj0 h p → α' = p1hgObj0 h' p' →
      α.Iso α' → p.κ = p'.κ ∧
        ∃ e, P1huRel0 hA hD D.l D'.l D.A D'.A p.x.1.2 p'.x.1.2 e := by
    rintro _ _ rfl rfl g
    let gφ : (p1TripDom0F D.l p.κ hL).Iso (p1TripDom0F D'.l p'.κ hL') := g.φ
    have hcomm : ∀ z, p1hfMap0 D'.A (ηe p'.x.1.2) (gφ.φ z) = p1hfMap0 D.A (ηe p.x.1.2) z := g.comm
    obtain ⟨hκ, hgh⟩ := p1off2_T0_ghost hL hL' gφ
    obtain ⟨μ, hol, hμ2, hmain⟩ := p1off2_T0_main hL hL' gφ
    obtain ⟨h01, h02, h12, hmob⟩ := p1off2_symm_eq_mob μ hol hμ2
    have keyL : ∀ w, p1hfMap0 D'.A (ηe p'.x.1.2) (Sum.inl (μ w)) =
        p1hfMap0 D.A (ηe p.x.1.2) (Sum.inl w) :=
      fun w => (congrArg (p1hfMap0 D'.A (ηe p'.x.1.2)) (hmain w)).symm.trans (hcomm _)
    have keyR : ∀ w, p1hfMap0 D'.A (ηe p'.x.1.2)
        (Sum.inr ((p1off2ScIso (p1off2_ratio_ne hL hL')).φ w)) =
          p1hfMap0 D.A (ηe p.x.1.2) (Sum.inr w) :=
      fun w => (congrArg (p1hfMap0 D'.A (ηe p'.x.1.2)) (hgh w)).symm.trans (hcomm _)
    refine ⟨hκ, ⟨(μ.symm (pt 0), μ.symm (pt 1), pt 2), h01, h02, h12⟩, p1Mob_eval _ 2,
      fun y => ?_, fun z => ?_⟩
    · have := keyL (μ.symm y); rw [μ.apply_symm_apply] at this; rw [← hmob y]; exact this
    · have h3 := keyR (nodeU_chart.symm (D.l / D'.l * z))
      rw [p1off2Sc_chi] at h3
      have h4 : D'.l / D.l * (D.l / D'.l * z) = z := by field_simp
      rw [h4] at h3
      exact h3
  exact key _ _ (p1hgObj_of_zero h p ha) (p1hgObj_of_zero h' p' ha') f

end GWMemoir
