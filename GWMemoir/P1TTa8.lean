import GWMemoir.P1TTa7
import GWMemoir.P1Off2TT

/-!
# Isomorphisms between the objects of two charts at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 and
Section 3 (transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps).

* `p1ttIso0`: the isomorphism `M_e ⊔ S_μ` between the nodal domains with the marked points of two charts;
* **`p1tt_iso_zero`**: over `a = a′ = 0` the relation `P1ttRel0` gives an isomorphism of the objects;
* **`p1tt_rel0_of_iso`**: an isomorphism over `a = 0` gives `a′ = 0`, `κ = κ′` and `P1ttRel0`;
* `p1ttQ`: the marked points on the main-sphere model of the glued sphere;
* **`p1tt_iso_ne`**: over `a, a′ ≠ 0` the relation of the glued maps, with domain maps `D`, `C`
  corresponding to each other and `C` mapping the marked points to the marked points, gives an
  isomorphism of the objects.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The nodal domains -/

section Dom0

/-- The scaling `S_μ : χ⁻¹z ↦ χ⁻¹(μz)` of `S²`. -/
def p1ttSc {μ : ℂ} (hμ : μ ≠ 0) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := (p1off2ScIso hμ).φ

lemma p1ttSc_chi {μ : ℂ} (hμ : μ ≠ 0) (z : ℂ) :
    p1ttSc hμ (nodeU_chart.symm z) = nodeU_chart.symm (μ * z) := p1off2Sc_chi hμ z

lemma p1ttSc_neg {μ : ℂ} (hμ : μ ≠ 0) : p1ttSc hμ (-pt 2) = -pt 2 := p1off2Sc_neg hμ

lemma p1ttSc_holo {μ : ℂ} (hμ : μ ≠ 0) (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ttSc hμ) x).comp (jStdMap x) =
      (jStdMap (p1ttSc hμ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ttSc hμ) x) :=
  (p1off2ScIso hμ).holo x

lemma p1tt_mob_holo (e : p1Conf3) (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MAutDiffeo (p1MobAut e)) x).comp (jStdMap x) =
      (jStdMap (p1MAutDiffeo (p1MobAut e) x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MAutDiffeo (p1MobAut e)) x) :=
  ContinuousLinearMap.ext fun v => ((p1MobAut e).holo x v).symm

variable {l l' κ : ℂ} (h : P1TripLam l κ) (h' : P1TripLam l' κ) {e : p1Conf3}
  (he : p1Mob e (pt 2) = pt 2) {μ : ℂ} (hμ : μ ≠ 0) (hμl : μ * l' = l)

/-- **The isomorphism `M_e ⊔ S_μ`** of the nodal domains, `M_e(e₂) = e₂`, `S_μ(χ⁻¹z) = χ⁻¹(μz)`,
`μλ′ = λ`. -/
def p1ttIso0 : (p1TripDom0F l' κ h').Iso (p1TripDom0F l κ h) where
  φ := Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e)) (p1ttSc hμ)
  holo := by
    rintro (x | x)
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e))
          (p1ttSc hμ)) (Sum.inl x)).comp (jStdMap x) =
        (jStdMap (p1MAutDiffeo (p1MobAut e) x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e)) (p1ttSc hμ)) (Sum.inl x))
      rw [nodeProp24_mfderiv_sum_inl]
      exact p1tt_mob_holo e x
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e))
          (p1ttSc hμ)) (Sum.inr x)).comp (jStdMap x) =
        (jStdMap ((p1ttSc hμ) x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e)) (p1ttSc hμ)) (Sum.inr x))
      rw [nodeProp24_mfderiv_sum_inr]
      exact p1ttSc_holo hμ x
  marked i := by
    fin_cases i
    · change Sum.inr ((p1ttSc hμ) (nodeU_chart.symm l')) =
        (Sum.inr (nodeU_chart.symm l) : S22)
      rw [p1ttSc_chi, hμl]
    · change Sum.inr ((p1ttSc hμ) (-pt 2)) = (Sum.inr (-pt 2) : S22)
      rw [p1ttSc_neg]
    · change Sum.inr ((p1ttSc hμ) (nodeU_chart.symm (l' * κ))) =
        (Sum.inr (nodeU_chart.symm (l * κ)) : S22)
      rw [p1ttSc_chi, ← mul_assoc, hμl]
  nodes := by
    change Sym2.map (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e)) (p1ttSc hμ)) ''
      {s(Sum.inl (pt 2), Sum.inr (pt 2))} = {s(Sum.inl (pt 2), Sum.inr (pt 2))}
    rw [image_singleton, Sym2.map_mk]
    change {s(Sum.inl (p1Mob e (pt 2)), Sum.inr ((p1ttSc hμ) (pt 2)))} = _
    have h2 : (p1ttSc hμ) (pt 2) = pt 2 := by
      have := p1ttSc_chi hμ 0
      rwa [mul_zero, nodeSa_chi_symm_zero] at this
    rw [he, h2]

lemma p1ttIso0_inl (y : S2) :
    (p1ttIso0 h h' he hμ hμl).φ (Sum.inl y) = Sum.inl (p1Mob e y) := rfl

lemma p1ttIso0_inr (y : S2) :
    (p1ttIso0 h h' he hμ hμl).φ (Sum.inr y) = Sum.inr (p1ttSc hμ y) := rfl

end Dom0

/-! ## 2. The objects over `a = 0` -/

section Obj

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {l κ l' κ' : ℂ} (h : P1TripLam l κ) (h' : P1TripLam l' κ') {c c' : p1Conf3} {r r' : ℝ}
  (hR : P1NFRad hA δ h0 hmono hD c r) (hR' : P1NFRad hA δ h0 hmono hD c' r')
  (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r')

local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **Over `a = a′ = 0` the relation gives an isomorphism of the objects.** -/
theorem p1tt_iso_zero (ha : x.1.1 = 0) (ha' : x'.1.1 = 0) (hκ : κ' = κ) {e : p1Conf3}
    (hrel : P1ttRel0 hA hD l l' c c' x.1.2 x'.1.2 e) :
    Nonempty ((p1TripObjF h hR x).Iso (p1TripObjF h' hR' x')) := by
  subst hκ
  obtain ⟨he, hin, hgh⟩ := hrel
  have hl := p1tco_lam_ne_zero h
  have hl' := p1tco_lam_ne_zero h'
  have hμ : l / l' ≠ 0 := div_ne_zero hl hl'
  -- the relation on the ghost sphere
  have hgh' : ∀ y, p1nnU0 c' x'.1.2 (Sum.inr y) =
      p1nnU0 c x.1.2 (Sum.inr (p1ttSc hμ y)) := by
    have hcp : ∀ (c : p1Conf3) (v : (p1NEuSc hA δ h0 hmono hD) 0),
        Continuous fun y : S2 => p1nnU0 c v (Sum.inr y) := fun c v =>
      (contMDiff_p1Mob_left c).continuous.comp
        ((p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD v).1).comp continuous_inr)
    have hc2 : Continuous fun y : S2 => p1nnU0 c x.1.2 (Sum.inr (p1ttSc hμ y)) :=
      (hcp c x.1.2).comp (p1ttSc hμ).contMDiff.continuous
    refine p1ng1_eq_of_chi (f := fun y => p1nnU0 c' x'.1.2 (Sum.inr y))
      (g := fun y => p1nnU0 c x.1.2 (Sum.inr (p1ttSc hμ y))) (hcp c' x'.1.2) hc2
      (F := ∅) finite_empty fun z _ => ?_
    simp only
    rw [p1ttSc_chi]
    exact hgh z
  have hB := p1to_lt x
  have hB' := p1to_lt x'
  have key : ∀ (α α' : StableMap omS2 5 3 (δ 0)),
      α = p1toObj0 h (δ 0) (p1NMap0 p1NLoc c (ηe x.1.2)) (hR.zero x.1.2 (p1to_lt x)).1
        (hR.zero x.1.2 (p1to_lt x)).2 →
      α' = p1toObj0 h' (δ 0) (p1NMap0 p1NLoc c' (ηe x'.1.2)) (hR'.zero x'.1.2 (p1to_lt x')).1
        (hR'.zero x'.1.2 (p1to_lt x')).2 →
      ∀ hs hs', Nonempty ((α'.forgetMarked p1TripLab hs').Iso (α.forgetMarked p1TripLab hs)) := by
    rintro _ _ rfl rfl hs hs'
    refine ⟨⟨p1ttIso0 h h' he hμ (div_mul_cancel₀ _ hl'), ?_⟩⟩
    rintro (y | y)
    · exact (hin y).symm
    · exact (hgh' y).symm
  obtain ⟨f⟩ := key _ _ (p1TripObj_of_zero h hR x ha) (p1TripObj_of_zero h' hR' x' ha')
    (p1TripObj_forget_stable h hR x) (p1TripObj_forget_stable h' hR' x')
  exact ⟨f.symm⟩

/-- **An isomorphism over `a = 0` gives the relation.** -/
theorem p1tt_rel0_of_iso (ha : x.1.1 = 0)
    (f : (p1TripObjF h hR x).Iso (p1TripObjF h' hR' x')) :
    x'.1.1 = 0 ∧ κ = κ' ∧ ∃ e, P1ttRel0 hA hD l l' c c' x.1.2 x'.1.2 e := by
  have hl := p1tco_lam_ne_zero h
  have hl' := p1tco_lam_ne_zero h'
  obtain ⟨h1, h2, q₀, q₁, h01, h02, h12, e1, e2, -, -⟩ :=
    p1off2_TT_zero hβ hβ hR hR' h h' x x' ha f
  refine ⟨h1, h2, ⟨(q₀, q₁, pt 2), h01, h02, h12⟩, p1Mob_eval _ 2, e1, fun z => ?_⟩
  have h3 := e2 (nodeU_chart.symm (l / l' * z))
  rw [p1off2Sc_chi] at h3
  have h4 : l' / l * (l / l' * z) = z := by field_simp
  rw [h4] at h3
  exact h3

/-! ## 3. The objects over `a ≠ 0` -/

/-- **The marked points of the glued sphere in the coordinate of the main sphere.** -/
def p1ttQ (a : ℂ) (h : P1TripLam l κ) (i : Fin 3) : S2 :=
  p1tdQ a (p1TripMarked l κ) (p1TripMarked_core h) (p1TripLab i)

/-- They are the images of the marked points of the ghost sphere under `I_c`. -/
lemma p1ttQ_eq (a : ℂ) (h : P1TripLam l κ) :
    p1ttQ a h 0 = p1ng1Inv (nodeSa_c a) (nodeU_chart.symm l) ∧
      p1ttQ a h 1 = p1ng1Inv (nodeSa_c a) (-pt 2) ∧
      p1ttQ a h 2 = p1ng1Inv (nodeSa_c a) (nodeU_chart.symm (l * κ)) := by
  have hl := p1tco_lam_ne_zero h
  have hgen : ∀ z : ℂ, z ≠ 0 → nodeU_chart.symm (nodeSa_c a * sig (nodeU_chart.symm z)) =
      p1ng1Inv (nodeSa_c a) (nodeU_chart.symm z) := fun z hz => by
    rw [sdlJ_sig_chi_symm hz, p1ng1_inv_of _ (nodeSa_chi_symm_ne _)
      (by rwa [nodeSa_chi_chi_symm]), nodeSa_chi_chi_symm, div_eq_mul_inv]
  refine ⟨hgen l hl, ?_, hgen _ (mul_ne_zero hl h.1)⟩
  change nodeU_chart.symm (nodeSa_c a * sig (-pt 2)) = _
  rw [nodeSa_sig_neg_pt2, mul_zero, p1ng1Inv, nodeSaMfd_mob_neg, zero_div]

lemma p1ttQ_injective {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) :
    Injective (p1ttQ a h) :=
  (p1tdQ_injective ha0 ha (p1TripMarked_adm_lam h).inj).comp p1TripLab.injective

/-- **The normalization** `M_c : (S², Q) ≅ S_a` with the marked points. -/
def p1ttNm {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) :
    (p1nmSph (p1ttQ a h) (p1ttQ_injective ha0 ha h)).Iso (p1TripDomSaF a l κ ha0 ha h) :=
  p1tdSphIso (hu := p1ttQ_injective ha0 ha h)
    (hv := (p1TripDomSaF a l κ ha0 ha h).marked.injective)
    (nodeSaMfd_mobC (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha))
    (nodeSaMfd_mobC_holo _ _) (fun _ => nodeSaMfd_mobC_apply _ _ _)

/-- **Over `a, a′ ≠ 0` the relation of the glued maps gives an isomorphism of the objects.** -/
theorem p1tt_iso_ne (ha : x.1.1 ≠ 0) (ha' : x'.1.1 ≠ 0) {dd : p1Conf3} {C : S2 → S2}
    (hrel : ∀ y, p1NGl β x'.1.1 (p1NPre p1NLoc (ηe x'.1.2)) y =
      p1ng1Tg c c' (p1NGl β x.1.1 (p1NPre p1NLoc (ηe x.1.2)) (p1Mob dd y)))
    (hconj : ∀ y, p1Mob dd (p1ng1Inv (nodeSa_c x'.1.1) y) = p1ng1Inv (nodeSa_c x.1.1) (C y))
    (hC0 : C (nodeU_chart.symm l') = nodeU_chart.symm l) (hC1 : C (-pt 2) = -pt 2)
    (hC2 : C (nodeU_chart.symm (l' * κ')) = nodeU_chart.symm (l * κ)) :
    Nonempty ((p1TripObjF h hR x).Iso (p1TripObjF h' hR' x')) := by
  have hs := p1to_half x
  have hs' := p1to_half x'
  have hdd : ∀ i, p1MAutDiffeo (p1MobAut dd) (p1ttQ x'.1.1 h' i) = p1ttQ x.1.1 h i := by
    obtain ⟨a0, a1, a2⟩ := p1ttQ_eq x.1.1 h
    obtain ⟨b0, b1, b2⟩ := p1ttQ_eq x'.1.1 h'
    intro i
    change p1Mob dd _ = _
    fin_cases i
    · change p1Mob dd (p1ttQ x'.1.1 h' 0) = p1ttQ x.1.1 h 0
      rw [a0, b0, hconj, hC0]
    · change p1Mob dd (p1ttQ x'.1.1 h' 1) = p1ttQ x.1.1 h 1
      rw [a1, b1, hconj, hC1]
    · change p1Mob dd (p1ttQ x'.1.1 h' 2) = p1ttQ x.1.1 h 2
      rw [a2, b2, hconj, hC2]
  set f : (p1TripDomSaF x'.1.1 l' κ' ha' hs' h').Iso (p1TripDomSaF x.1.1 l κ ha hs h) :=
    (p1ttNm ha' hs' h').symm.trans ((p1tdSphIso (hu := p1ttQ_injective ha' hs' h')
      (hv := p1ttQ_injective ha hs h) (p1MAutDiffeo (p1MobAut dd))
      (p1tt_mob_holo dd) hdd).trans
        (p1ttNm ha hs h)) with hf
  have hfv : ∀ w : S2, @Eq S2 (f.φ (nodeSa_mob (nodeSa_c x'.1.1) w))
      (nodeSa_mob (nodeSa_c x.1.1) (p1Mob dd w)) := fun w => by
    have e1 : (p1ttNm ha' hs' h').φ w = nodeSa_mob (nodeSa_c x'.1.1) w :=
      nodeSaMfd_mobC_apply (nodeSa_c_ne_one ha' hs') (nodeSa_c_ne_I ha' hs') w
    have e2 : (p1ttNm ha' hs' h').symm.φ (nodeSa_mob (nodeSa_c x'.1.1) w) = w := by
      rw [← e1]; exact NodalSurface.Iso.symm_apply_apply _ _
    change nodeSaMfd_mobC (nodeSa_c_ne_one ha hs) (nodeSa_c_ne_I ha hs)
      (p1Mob dd ((p1ttNm ha' hs' h').symm.φ (nodeSa_mob (nodeSa_c x'.1.1) w))) = _
    rw [e2, nodeSaMfd_mobC_apply]
  have key : ∀ (α α' : StableMap omS2 5 3 (δ 0)),
      α = p1toObjSa h ha hs (δ 0) (p1NMapSa p1NLoc c β x.1.1 (ηe x.1.2))
        ((hR.glu x.1.2 (p1to_lt x)).regSa hβ p1NLoc_affine c ha hs (p1ng_small_of p1nf_small ha hs))
        ((hR.glu x.1.2 (p1to_lt x)).areaSa hβ p1NLoc_affine c ha hs
          (p1ng_small_of p1nf_small ha hs)) →
      α' = p1toObjSa h' ha' hs' (δ 0) (p1NMapSa p1NLoc c' β x'.1.1 (ηe x'.1.2))
        ((hR'.glu x'.1.2 (p1to_lt x')).regSa hβ p1NLoc_affine c' ha' hs'
          (p1ng_small_of p1nf_small ha' hs'))
        ((hR'.glu x'.1.2 (p1to_lt x')).areaSa hβ p1NLoc_affine c' ha' hs'
          (p1ng_small_of p1nf_small ha' hs')) →
      ∀ hs hs', Nonempty ((α'.forgetMarked p1TripLab hs').Iso (α.forgetMarked p1TripLab hs)) := by
    rintro _ _ rfl rfl _ _
    refine ⟨⟨f, fun y => ?_⟩⟩
    obtain ⟨w, rfl⟩ : ∃ w : S2, nodeSa_mob (nodeSa_c x'.1.1) w = y :=
      (nodeSa_mob_bijective (nodeSa_c_ne_one ha' hs') (nodeSa_c_ne_I ha' hs')).2 y
    refine (congrArg (p1NMapSa p1NLoc c β x.1.1 (ηe x.1.2)) (hfv w)).trans ?_
    change p1Mob c (p1NGl β x.1.1 (p1NPre p1NLoc (ηe x.1.2)) (nodeSa_mobInv (nodeSa_c x.1.1)
        (nodeSa_mob (nodeSa_c x.1.1) (p1Mob dd w)))) =
      p1Mob c' (p1NGl β x'.1.1 (p1NPre p1NLoc (ηe x'.1.2)) (nodeSa_mobInv (nodeSa_c x'.1.1)
        (nodeSa_mob (nodeSa_c x'.1.1) w)))
    rw [nodeSa_mobInv_mob (nodeSa_c_ne_one ha hs) (nodeSa_c_ne_I ha hs),
      nodeSa_mobInv_mob (nodeSa_c_ne_one ha' hs') (nodeSa_c_ne_I ha' hs'), hrel, p1ng1Tg,
      p1Mob_p1MobInv]
  obtain ⟨g⟩ := key _ _ (p1TripObj_of_ne h hR x ha) (p1TripObj_of_ne h' hR' x' ha')
    (p1TripObj_forget_stable h hR x) (p1TripObj_forget_stable h' hR' x')
  exact ⟨g.symm⟩

end Obj

end GWMemoir
