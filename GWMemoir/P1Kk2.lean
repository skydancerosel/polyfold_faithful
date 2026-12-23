import GWMemoir.P1Kk1
import GWMemoir.P1Hu4

/-!
# Two charts at twisted triple points with two tree charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 and
Theorem 3.13: two good uniformizing families at maps with one node and the three marked points on
the ghost sphere, built with two atlases `A`, `A'` of the constant map, are compatible near every
pair of points with `a = 0` and isomorphic objects.

* `P1kkRel0`: the relation of the maps over `a = 0`, for two sections;
* `p1kk2_iso_zero`, `p1kk2_iso_ne`, `p1kk2_type`, `p1kk2_rel_of_iso`: the relation and the
  isomorphisms of the objects, for two atlases;
* `p1kk2_isoLift`: the sc-smooth lift of the isomorphisms near a nodal point; it is the lift for
  the second tree chart composed with the sc-operator of `p1kk_exists_T`;
* **`p1kk2_locAt`**: the local comparison at the points over `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The relation and the isomorphisms -/

/-- **The relation over `a = 0`** of the maps of two charts at twisted triple points, for two
sections. -/
def P1kkRel0 (l l' : ℂ) (T T' : P1hdTw twoSpheres) (η η' : Section E2 twoSpheres) (e : p1Conf3) :
    Prop :=
  p1Mob e (pt 2) = pt 2 ∧
    (∀ y, p1hfMap0 T' η' (Sum.inl y) = p1hfMap0 T η (Sum.inl (p1Mob e y))) ∧
    ∀ z, p1hfMap0 T' η' (Sum.inr (nodeU_chart.symm z)) =
      p1hfMap0 T η (Sum.inr (nodeU_chart.symm (l / l' * z)))

section Two

variable {A A' : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hA' : IsStdNeck A'} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hD : P1NDense hA δ h0 hmono} {hD' : P1NDense hA' δ h0 hmono}
  {hG : GlueCharts A} {hG' : GlueCharts A'} {hσ : P1NSigDisc A} {hσ' : P1NSigDisc A'}
  {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {D D' : P1hgDat} (h : P1hgOK hA δ h0 hmono hD D) (h' : P1hgOK hA' δ h0 hmono hD' D')
  (p : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D)
  (p' : P1hgPar hA' δ h0 hmono hD' hG' hσ' hδ0 hβ D')

local notation "ηe" => p1NEta hA δ h0 hmono hD
local notation "ηe'" => p1NEta hA' δ h0 hmono hD'

/-- **Over `a = a' = 0` the relation gives an isomorphism of the objects.** -/
theorem p1kk2_iso_zero (ha : p.x.1.1 = 0) (ha' : p'.x.1.1 = 0) (hκ : p'.κ = p.κ) {e : p1Conf3}
    (hrel : P1kkRel0 D.l D'.l D.A D'.A (ηe p.x.1.2) (ηe' p'.x.1.2) e) :
    Nonempty ((p1hgObj h p).Iso (p1hgObj h' p')) := by
  obtain ⟨he, hin, hgh⟩ := hrel
  have hL := p1hgOK_lam h p
  have hL' := p1hgOK_lam h' p'
  have hl := p1tco_lam_ne_zero hL
  have hl' := p1tco_lam_ne_zero hL'
  have hμ : D.l / D'.l ≠ 0 := div_ne_zero hl hl'
  have hgh' : ∀ y, p1hfMap0 D'.A (ηe' p'.x.1.2) (Sum.inr y) =
      p1hfMap0 D.A (ηe p.x.1.2) (Sum.inr (p1ttSc hμ y)) := by
    refine p1ng1_eq_of_chi (p1hu3_cont_ghost D'.A p'.x.1.2)
      ((p1hu3_cont_ghost D.A p.x.1.2).comp (p1ttSc hμ).contMDiff.continuous)
      (F := ∅) finite_empty fun z _ => ?_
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
theorem p1kk2_iso_ne (ha : p.x.1.1 ≠ 0) (ha' : p'.x.1.1 ≠ 0) {dd : p1Conf3} {C : S2 → S2}
    (hrel : ∀ y, p1hfGl D'.A β p'.x.1.1 (p1NPre p1NLoc (ηe' p'.x.1.2)) y =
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
      p1hfGl D'.A β p'.x.1.1 (p1NPre p1NLoc (ηe' p'.x.1.2)) (nodeSa_mobInv (nodeSa_c p'.x.1.1)
        (nodeSa_mob (nodeSa_c p'.x.1.1) w))
    rw [nodeSa_mobInv_mob (nodeSa_c_ne_one ha hs) (nodeSa_c_ne_I ha hs),
      nodeSa_mobInv_mob (nodeSa_c_ne_one ha' hs') (nodeSa_c_ne_I ha' hs'), hrel]
  obtain ⟨g⟩ := key _ _ (p1hgObj_of_ne h p ha) (p1hgObj_of_ne h' p' ha')
  exact ⟨g.symm⟩

/-- An object isomorphic to a nodal object is a nodal object. -/
theorem p1kk2_type_aux (f : (p1hgObj h p).Iso (p1hgObj h' p')) (ha : p.x.1.1 = 0) :
    p'.x.1.1 = 0 := by
  by_contra ha'
  have hn := p1cd_nodes_ncard f.φ
  rw [(p1hgObj_zero_dom_u h p ha).1, (p1hgObj_ne_dom_u h' p' ha').1] at hn
  have h1 : (p1TripDom0F D.l p.κ (p1hgOK_lam h p)).nodes.ncard = 1 := Set.ncard_singleton _
  have h2 : (p1TripDomSaF p'.x.1.1 D'.l p'.κ ha' (p1hg_a_half p')
    (p1hgOK_lam h' p')).nodes.ncard = 0 := Set.ncard_empty _
  rw [h1, h2] at hn
  exact absurd hn one_ne_zero

/-- A nodal object of one chart is not isomorphic to a glued object of the other. -/
theorem p1kk2_type (f : (p1hgObj h p).Iso (p1hgObj h' p')) : p.x.1.1 = 0 ↔ p'.x.1.1 = 0 := by
  exact ⟨p1kk2_type_aux h h' p p' f, p1kk2_type_aux h' h p' p f.symm⟩

/-- **An isomorphism over `a = 0` gives the relation.** -/
theorem p1kk2_rel_of_iso (ha : p.x.1.1 = 0) (f : (p1hgObj h p).Iso (p1hgObj h' p')) :
    p'.x.1.1 = 0 ∧ p.κ = p'.κ ∧ ∃ e, P1kkRel0 D.l D'.l D.A D'.A (ηe p.x.1.2) (ηe' p'.x.1.2) e := by
  have ha' := (p1kk2_type h h' p p' f).1 ha
  have hL := p1hgOK_lam h p
  have hL' := p1hgOK_lam h' p'
  have hl := p1tco_lam_ne_zero hL
  have hl' := p1tco_lam_ne_zero hL'
  refine ⟨ha', ?_⟩
  have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hgObj0 h p → α' = p1hgObj0 h' p' →
      α.Iso α' → p.κ = p'.κ ∧
        ∃ e, P1kkRel0 D.l D'.l D.A D'.A (ηe p.x.1.2) (ηe' p'.x.1.2) e := by
    rintro _ _ rfl rfl g
    let gφ : (p1TripDom0F D.l p.κ hL).Iso (p1TripDom0F D'.l p'.κ hL') := g.φ
    have hcomm : ∀ z, p1hfMap0 D'.A (ηe' p'.x.1.2) (gφ.φ z) = p1hfMap0 D.A (ηe p.x.1.2) z := g.comm
    obtain ⟨hκ, hgh⟩ := p1off2_T0_ghost hL hL' gφ
    obtain ⟨μ, hol, hμ2, hmain⟩ := p1off2_T0_main hL hL' gφ
    obtain ⟨h01, h02, h12, hmob⟩ := p1off2_symm_eq_mob μ hol hμ2
    have keyL : ∀ w, p1hfMap0 D'.A (ηe' p'.x.1.2) (Sum.inl (μ w)) =
        p1hfMap0 D.A (ηe p.x.1.2) (Sum.inl w) :=
      fun w => (congrArg (p1hfMap0 D'.A (ηe' p'.x.1.2)) (hmain w)).symm.trans (hcomm _)
    have keyR : ∀ w, p1hfMap0 D'.A (ηe' p'.x.1.2)
        (Sum.inr ((p1off2ScIso (p1off2_ratio_ne hL hL')).φ w)) =
          p1hfMap0 D.A (ηe p.x.1.2) (Sum.inr w) :=
      fun w => (congrArg (p1hfMap0 D'.A (ηe' p'.x.1.2)) (hgh w)).symm.trans (hcomm _)
    refine ⟨hκ, ⟨(μ.symm (pt 0), μ.symm (pt 1), pt 2), h01, h02, h12⟩, p1Mob_eval _ 2,
      fun y => ?_, fun z => ?_⟩
    · have := keyL (μ.symm y); rw [μ.apply_symm_apply] at this; rw [← hmob y]; exact this
    · have h3 := keyR (nodeU_chart.symm (D.l / D'.l * z))
      rw [p1off2Sc_chi] at h3
      have h4 : D'.l / D.l * (D.l / D'.l * z) = z := by field_simp
      rw [h4] at h3
      exact h3
  exact key _ _ (p1hgObj_of_zero h p ha) (p1hgObj_of_zero h' p' ha') f

end Two

/-! ## 2. The lift for two tree charts -/

section Pair

variable {C C₀ : NTChart sphTree2 ntCentre2}

set_option hygiene false in
local notation "C'" => p1kkRe C C₀

set_option hygiene false in
local notation "EA" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option hygiene false in
local notation "EB" => p1NEuSc (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C')
set_option hygiene false in
local notation "EN" => (ScBanach.const ℂ).prod EB
set_option hygiene false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)
set_option hygiene false in
local notation "ET'" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C')
set_option hygiene false in
local notation "ηA" => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option hygiene false in
local notation "ηB" => p1NEta (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C')

/-- The parameters unchanged and the operator `S` on the sections. -/
def p1kkPar {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {E F : ScBanach} (S : ScOperator E F) (z : (parDom P E) 0) : (parDom P F) 0 := (z.1, S 0 z.2)

lemma p1kkPar_continuous {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {E F : ScBanach} (S : ScOperator E F) :
    Continuous (p1kkPar (P := P) S) :=
  continuous_fst.prodMk ((S 0).continuous.comp continuous_snd)

lemma p1kkPar_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {E F : ScBanach} (S : ScOperator E F) {U : Set ((parDom P E) 0)}
    (hU : IsOpen U) : IsScSmooth (E := parDom P E) (F := parDom P F) U (p1kkPar (P := P) S) := by
  have hd := p1nsi_isScDomain (Y := parDom P E) hU
  exact ((ScBanach.fstOp (ScBanach.const P) E).isScSmooth hd).scPair hd
    ((S.comp (ScBanach.sndOp (ScBanach.const P) E)).isScSmooth hd)

variable {hle : P1NBLe C} {hE : P1TripObjE0 C} {h1 : ∀ j, (ntA2 C).s0 j = 1}
  {hle' : P1NBLe C'} {hE' : P1TripObjE0 C'} (hEc' : P1TripEc C') {h1' : ∀ j, (ntA2 C').s0 j = 1}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {D D' : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  (h' : P1hgOK (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C') D')

variable {S : ScOperator (ntEuSc C) (ntEuSc C')}
  (hS : ∀ x, ηB (p1nbIncl C' hle' (S 0 x)) = ηA (p1nbIncl C hle x))
  {x₀ x₀' : EB 0} {v : EB 0 → ℂ × ℂ} {V : Set (EN 0)} {F : EN 0 → EN 0}
  (L : P1huLift (p1nb_isStdNeck C') (p1nb_dense C') (p1nb_glueCharts C') (p1nb_sigDisc C') β hβ
    D.l D'.l D.A D'.A {x | ‖x‖ < D'.r} x₀ x₀' v V F)

include hEc' hS L in
/-- **The ambient map of a lift, composed with the comparison of the section spaces, identifies
the objects.** -/
theorem p1kk2_iso_of_lift {q : p1hgO C hβ D} {q' : p1hgO C' hβ D'}
    (hq : p1kkPar S q.1 ∈ p1hu4U hle' D D' v V F)
    (hq' : q'.1 = p1hu4F hle' D D' v F (p1kkPar S q.1)) :
    Nonempty ((p1hgObj h (p1hgParC hle hE q)).Iso (p1hgObj h' (p1hgParC hle' hE' q'))) := by
  set p := p1hgParC hle hE q with hp
  set p' := p1hgParC hle' hE' q' with hp'
  set w := p1ttJ C' hle' (p1kkPar S q.1) with hw
  have hl := p1tco_lam_ne_zero (p1hgOK_lam h p)
  have hl' := p1tco_lam_ne_zero (p1hgOK_lam h' p')
  have hV : w ∈ V := hq.1
  have hEm := p1hu4_mem_ntEu hEc' L hV
  have hX1 : p.x.1.1 = w.1 := rfl
  have hX2 : ηA p.x.1.2 = ηB w.2 := (hS q.1.2).symm
  have hX' : p'.x.1 = F w := by
    have e : p'.x.1 = p1ttJ C' hle' q'.1 := rfl
    rw [e, hq']
    exact p1ttJ_Fm hEm
  have hk : p'.κ = p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v w) p.κ := by
    change D'.κ₀ + q'.1.1.1 = _
    rw [hq', p1ttFm_par]
    exact add_sub_cancel _ _
  by_cases ha : w.1 = 0
  · have ha' : p'.x.1.1 = 0 := by rw [hX']; exact (L.zero_iff _ hV).1 ha
    refine p1kk2_iso_zero h h' p p' (hX1.trans ha) ha' ?_
      (e := p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA D.l D'.l) v w)) ?_
    · rw [hk, p1ttKp, ← L.fst _ hV, ← hX', ha', sdnl_cZ_zero, mul_zero, zero_div, mul_zero,
        add_zero]
    · rw [hX2, hX']
      exact L.rel0 hl hl' hV ha
  · have ha' : p'.x.1.1 ≠ 0 := by
      rw [hX']; exact fun h => ha ((L.zero_iff _ hV).2 h)
    obtain ⟨m1, m2, m3⟩ := L.marks hl hl' hV p.κ
    refine p1kk2_iso_ne h h' p p' (hX1 ▸ ha) ha'
      (dd := p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA D.l D'.l) v w))
      (C := p1ttC D.l D'.l (p1ttPar (p1ttA D.l D'.l) v w)) ?_ ?_ m2 m1 ?_
    · rw [hX2, hX1, hX']; exact L.rel_ne _ hV ha
    · rw [hX1, hX']; exact L.conj _ hV ha
    · rw [hk]; exact m3

variable {hδ : ∀ m, C.δ m < 2 * Real.pi} {κw Dw : ℝ} {hW : P1ndtWt C.δ κw Dw}

include hEc' h1 h1' hδ hW in
/-- **The lift of the isomorphisms near a nodal point**, for two tree charts. -/
theorem p1kk2_isoLift
    (hN : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
    (hN' : P1hkNeck (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C') D'.r)
    (q : p1hgO C hβ D) (q' : p1hgO C' hβ D') (hq : q.1.1.2 = 0)
    (hi : Nonempty ((p1hgObj h (p1hgParC hle hE q)).Iso (p1hgObj h' (p1hgParC hle' hE' q')))) :
    q'.1.1.2 = 0 ∧ ∃ (U : Set (ET 0)) (G : ET 0 → ET' 0), IsOpen U ∧ q.1 ∈ U ∧
      IsScSmooth (E := ET) (F := ET') U G ∧ G q.1 = q'.1 ∧
      (∀ y ∈ U, y ∈ p1hgO C hβ D → G y ∈ p1hgO C' hβ D') ∧
      ∀ (y : p1hgO C hβ D) (y' : p1hgO C' hβ D'), y.1 ∈ U → y'.1 = G y.1 →
        Nonempty ((p1hgObj h (p1hgParC hle hE y)).Iso (p1hgObj h' (p1hgParC hle' hE' y'))) := by
  set p := p1hgParC hle hE q with hp
  set p' := p1hgParC hle' hE' q' with hp'
  obtain ⟨S, hS⟩ := p1kk_exists_T hle hE h1 hle' hEc' h1' hW
  obtain ⟨T, hT⟩ := p1kk_exists_one (p1nb_isStdNeck C') (p1nb_isStdNeck C) C.h0 C.hmono
    (p1nb_dense C') (p1nb_dense C) (p1nb_glueCharts C') (p1nb_glueCharts C) h1' h1 C.hδ0 hδ hW
  have ha : p.x.1.1 = 0 := congrFun hq p1nbJ
  obtain ⟨f⟩ := id hi
  obtain ⟨ha', hk, e, hrel⟩ := p1kk2_rel_of_iso h h' p p' ha f
  have hl := p1tco_lam_ne_zero (p1hgOK_lam h p)
  set x₁ : EB 0 := p1nbIncl C' hle' (S 0 q.1.2) with hx₁
  have hx₁e : ηB x₁ = ηA p.x.1.2 := hS q.1.2
  have hx₁T : T 0 x₁ = p.x.1.2 := p1kk_eta_inj _ _ _ _ _ ((hT x₁).trans hx₁e)
  rw [← hx₁e] at hrel
  obtain ⟨v, V, F, L⟩ := p1hu2_lift (p1nb_isStdNeck C') (p1nb_dense C') (p1nb_glueCharts C')
    (p1nb_sigDisc C') h1' C.hδ0 hδ hW hβ hl (p1hgOK_lam h' p').2.2.1 D.A D'.A hrel p'.zero
    (fun s hs => h'.nondeg (p1nb_glueCharts C') h1' (p1hg_norm_lt p') p'.zero hs)
    (N₁ := {x | ‖T 0 x‖ < D.r}) (N₂ := {x | ‖x‖ < D'.r})
    (isOpen_lt (T 0).continuous.norm continuous_const)
    (isOpen_lt continuous_norm continuous_const)
    (fun x hx => by have := hN (T 0 x) hx; rw [hT] at this; exact this)
    (fun x hx => (hN' x hx).imp fun _ k => k.1) (by
      change ‖T 0 x₁‖ < D.r
      rw [hx₁T]; exact p1hg_norm_lt p)
    (p1hg_norm_lt p')
  obtain ⟨hUo, hUs⟩ := p1hu4_domU_smooth (hle := hle') hEc' L
  have hJ : p1ttJ C' hle' (p1kkPar S q.1) = ((0 : ℂ), x₁) := Prod.ext ha rfl
  have hV : p1ttJ C' hle' (p1kkPar S q.1) ∈ V := by rw [hJ]; exact L.mem
  have hF : F (p1ttJ C' hle' (p1kkPar S q.1)) = ((0 : ℂ), p'.x.1.2) := by rw [hJ, L.base]
  have hF1 : (F (p1ttJ C' hle' (p1kkPar S q.1))).1 = 0 := by rw [hF]
  have hkp : p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C' hle' (p1kkPar S q.1)))
      (D.κ₀ + (p1kkPar S q.1).1.1) = D'.κ₀ + q'.1.1.1 := by
    rw [p1ttKp, ← L.fst _ hV, hF1, sdnl_cZ_zero, mul_zero, zero_div, mul_zero, add_zero]
    exact hk
  have hqU : p1kkPar S q.1 ∈ p1hu4U hle' D D' v V F := by
    refine ⟨hV, ?_, ?_⟩
    · rw [p1ttFm_par, add_sub_cancel, hkp]
      exact p'.mem
    · rw [p1ttFm_par]
      change ‖(F (p1ttJ C' hle' (p1kkPar S q.1))).1‖ < _
      rw [hF1, norm_zero]
      exact lt_min D'.spos (ntSpA1_pos C')
  have ha2 : q'.1.1.2 = 0 := funext fun j => by rw [p1nb_fin_eq j]; exact ha'
  have hUo' := hUo.preimage (p1kkPar_continuous (P := ℂ × (Fin sphTree2.k → ℂ)) S)
  refine ⟨ha2, _, fun z => p1hu4F hle' D D' v F (p1kkPar S z), hUo', hqU,
    IsScSmooth.comp (p1nsi_isScDomain hUo') (p1nsi_isScDomain hUo) hUs
      (p1kkPar_smooth S hUo') fun _ hz => hz, ?_, fun y hy _ => p1hu4_mem_O hEc' L hy,
    fun y y' hy hy' => p1kk2_iso_of_lift hEc' h h' hS L hy hy'⟩
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [p1ttFm_par, hkp, add_sub_cancel_left, hF1]
    exact Prod.ext rfl ha2.symm
  · rw [p1ttFm_val (p1hu4_mem_ntEu hEc' L hV)]
    change (F (p1ttJ C' hle' (p1kkPar S q.1))).2.1 = _
    rw [hF]
    exact p1nbIncl_val C' hle' q'.1.2

end Pair

/-! ## 3. The local comparison -/

section LocAt

variable {C C₀ : NTChart sphTree2 ntCentre2}

set_option hygiene false in
local notation "C'" => p1kkRe C C₀

variable {hle : P1NBLe C} {hE : P1TripObjE0 C} (hEc : P1TripEc C)
  {h1 : ∀ j, (ntA2 C).s0 j = 1}
  {hle' : P1NBLe C'} {hE' : P1TripObjE0 C'} (hEc' : P1TripEc C') {h1' : ∀ j, (ntA2 C').s0 j = 1}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {D D' : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  (h' : P1hgOK (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C') D')
  {hδ : ∀ m, C.δ m < 2 * Real.pi} {κw Dw : ℝ} {hW : P1ndtWt C.δ κw Dw}

include hEc hEc' hδ hW in
/-- **Two charts at twisted triple points with two tree charts are locally comparable at the nodal
points.** -/
theorem p1kk2_locAt
    (hN : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
    (hN' : P1hkNeck (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C') D'.r)
    (q : (p1hgUnif C hle hE h1 hβ h).O) (q' : (p1hgUnif C' hle' hE' h1' hβ h').O)
    (hq : q.down.1.1.2 = 0)
    (hi : Nonempty (StableMap.Iso ((p1hgUnif C hle hE h1 hβ h).obj q).1
      ((p1hgUnif C' hle' hE' h1' hβ h').obj q').1)) :
    P1zfLocAt (p1hgUnif C hle hE h1 hβ h).P (fun q => ((p1hgUnif C hle hE h1 hβ h).obj q).1)
      (p1hgUnif C' hle' hE' h1' hβ h').P (fun q => ((p1hgUnif C' hle' hE' h1' hβ h').obj q).1)
      q q' := by
  obtain ⟨hq', U, F, k1, k2, k3, k4, k5, k6⟩ :=
    p1kk2_isoLift (h1 := h1) (h1' := h1') (hδ := hδ) (hW := hW) hEc' h h' hN hN' q.down q'.down
      hq hi
  obtain ⟨-, U', G, m1, m2, m3, m4, m5, m6⟩ :=
    p1kk2_isoLift (C := C') (C₀ := C) (h1 := h1') (h1' := h1) (hδ := hδ) (hW := hW) hEc h' h
      hN' hN q'.down q.down hq' (hi.map fun f => f.symm)
  exact p1hk4_locAt (p1hg_isScRetract C hβ D) _ (p1hg_isScRetract C' hβ D') _
    (ob₁ := fun q => p1hgObj h (p1hgParC hle hE q.down))
    (ob₂ := fun q => p1hgObj h' (p1hgParC hle' hE' q.down)) univ_prod_univ univ_prod_univ
    (fun x x' hx => ULift.ext _ _ ((p1hg_iso_iff C hle hE h1 hβ h _ _).1 hx))
    (fun x x' hx => ULift.ext _ _ ((p1hg_iso_iff C' hle' hE' h1' hβ h' _ _).1 hx))
    k1 k2 k3 k4 k5 (fun x x' hx hx' => k6 x.down x'.down hx hx') m1 m2 m3 m5
    fun x x' hx hx' => m6 x.down x'.down hx hx'

end LocAt

end GWMemoir
