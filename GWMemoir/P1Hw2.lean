import GWMemoir.P1Hw1
import GWMemoir.P1Hu3
import GWMemoir.P1TCa15

/-!
# The twists of the chain with one node, and the normal form with three points on the ghost sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12.

* `p1hwT10`, `p1hwT01`: the twists of the chain `A – B – C` over `a₁ ≠ 0 = a₂` and over
  `a₁ = 0 ≠ a₂` as families in the gluing parameter; **`p1hw_tw10`**, **`p1hw_tw01`**: they are
  families of twists in the sense of `P1hwTw`;
* **`p1hw_C11`**: over `a₁, a₂ ≠ 0` the twist of the chain is the cut of the twist over `a₂ ≠ 0` at
  the first neck, `C(a₁, a₂)(y) = C_{a₁}(T(a₂))(c(a₁) y)`; **`p1hw_map11`**: so the map over
  `a₁, a₂ ≠ 0` is the twisted glued map of the map over `a₂ ≠ 0`;
* `P1hwNF F E a w α`: the normal form of an object with the three marked points `w` on the ghost
  sphere, with the map `F` over `a = 0` and `E` on the glued sphere; `p1hw_iso_of_rel`,
  `p1hw_rel_of_iso`: isomorphisms and relations of the maps;
* **`p1hw_nf_T`**, **`p1hw_nf_C01`**: the normal forms of the objects of the charts at twisted
  triple points, and of the objects with `a₂ ≠ 0` of the charts on the chain.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The twists over `a₁ ≠ 0 = a₂` and over `a₁ = 0 ≠ a₂` -/

section Tw

variable {A : P1hdTw chain3.X} {ρ : ℝ} (hA : P1hhFlat A ρ)

open Classical in
/-- **The twist over `a₁ ≠ 0 = a₂`** as a family in `a₁`. -/
def p1hwT10 (a : ℂ) : P1hdTw twoSpheres :=
  if h : Real.exp (-Real.pi * glLength a) ≤ ρ then p1hhT10 hA h else p1hhT1 A

open Classical in
/-- **The twist over `a₁ = 0 ≠ a₂`** as a family in `a₂`. -/
def p1hwT01 (a : ℂ) : P1hdTw twoSpheres :=
  if h : Real.exp (-Real.pi * glLength a) ≤ ρ then p1hhT01 hA h else p1hhT1 A

lemma p1hwT10_eq {a : ℂ} (h : Real.exp (-Real.pi * glLength a) ≤ ρ) :
    p1hwT10 hA a = p1hhT10 hA h := dif_pos h

lemma p1hwT01_eq {a : ℂ} (h : Real.exp (-Real.pi * glLength a) ≤ ρ) :
    p1hwT01 hA a = p1hhT01 hA h := dif_pos h

lemma p1hw_c_le {a : ℂ} (hρ1 : ρ ≤ 1) (h : Real.exp (-Real.pi * glLength a) ≤ ρ) :
    ‖nodeSa_c a‖ ≤ 1 := by
  have h0 := (Real.exp_pos (-Real.pi * glLength a)).trans_le h
  have h1 := p1hf_c_div_lt h
  rw [div_lt_iff₀ h0] at h1
  nlinarith

/-- The parameters `0 < |a| < min(σ, 1/2)`. -/
def p1hwL (σ : ℝ) : Set ℂ := t4kΛ ∩ {a | ‖a‖ < σ}

lemma p1hw_isOpen_L (σ : ℝ) : IsOpen (p1hwL σ) :=
  isOpen_t4kΛ.inter (isOpen_lt continuous_norm continuous_const)

variable {σ : ℝ} (hσ : ∀ a : ℂ, a ≠ 0 → ‖a‖ < σ → Real.exp (-Real.pi * glLength a) ≤ ρ)

include hσ in
lemma p1hw_thin_L {a : ℂ} (h : a ∈ p1hwL σ) : Real.exp (-Real.pi * glLength a) ≤ ρ :=
  hσ a h.1.1 h.2

lemma p1hw_chi_pt2 : ‖nodeU_chart (pt 2 : S2)‖ = 0 := by
  rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, norm_zero]

include hσ in
/-- **The twists over `a₁ = 0 ≠ a₂` are a family.** -/
theorem p1hw_tw01 (hρ1 : ρ ≤ 1) : P1hwTw (p1hwT01 hA) (p1hwL σ) ρ where
  isOpen := p1hw_isOpen_L σ
  main_smooth a ha y := by
    have h1 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞ (fun q : ℂ × S2 => p1hhCmp A 0 q.2)
        (a, y) := ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := p1hhCmp A 0) (f := fun q : ℂ × S2 => q.2)
      (a, y) (p1hhCmp_smooth A 0 _) contMDiffAt_snd
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually ((p1hw_isOpen_L σ).mem_nhds ha)] with q hq
    rw [p1hwT01_eq hA (p1hw_thin_L hσ hq)]; rfl
  ghost_smooth a ha y := by
    have hf : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
        (fun q : ℂ × S2 => ((q.1, gwIso_R q.2) : ℂ × S2)) (a, y) :=
      contMDiffAt_fst.prodMk (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := gwIso_R)
        (f := fun q : ℂ × S2 => q.2) (a, y) (gwIso_R.contMDiff _) contMDiffAt_snd)
    have h1 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
        (fun q : ℂ × S2 => p1hfC (p1hhT2 A) q.1 (gwIso_R q.2)) (a, y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))
        (g := fun q : ℂ × S2 => p1hfC (p1hhT2 A) q.1 q.2)
        (f := fun q : ℂ × S2 => ((q.1, gwIso_R q.2) : ℂ × S2)) (a, y)
        (p1hw_hfC_smooth hA.snd ha.1.1 (Filter.eventually_of_mem ((p1hw_isOpen_L σ).mem_nhds ha)
          fun b hb => p1hw_thin_L hσ hb) _) hf
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually ((p1hw_isOpen_L σ).mem_nhds ha)] with q hq
    rw [p1hwT01_eq hA (p1hw_thin_L hσ hq)]; rfl
  flat a ha := by
    have h := p1hw_thin_L hσ ha
    rw [p1hwT01_eq hA h]; exact p1hh_flat01 hA h (p1hw_c_le hρ1 h)
  node := ⟨p1hhCmp A 0 (pt 2), fun a ha => by rw [p1hwT01_eq hA (p1hw_thin_L hσ ha)]; rfl⟩

include hσ in
/-- **The twists over `a₁ ≠ 0 = a₂` are a family.** -/
theorem p1hw_tw10 (hρ1 : ρ ≤ 1) : P1hwTw (p1hwT10 hA) (p1hwL σ) ρ where
  isOpen := p1hw_isOpen_L σ
  main_smooth a ha y := by
    have hf : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
        (fun q : ℂ × S2 => ((q.1, p1cgSc q.1 q.2) : ℂ × S2)) (a, y) :=
      contMDiffAt_fst.prodMk (contMDiffAt_p1cgSc ha.1 y)
    have h1 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
        (fun q : ℂ × S2 => p1hfC (p1hhT1 A) q.1 (p1cgSc q.1 q.2)) (a, y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))
        (g := fun q : ℂ × S2 => p1hfC (p1hhT1 A) q.1 q.2)
        (f := fun q : ℂ × S2 => ((q.1, p1cgSc q.1 q.2) : ℂ × S2)) (a, y)
        (p1hw_hfC_smooth hA.fst ha.1.1 (Filter.eventually_of_mem ((p1hw_isOpen_L σ).mem_nhds ha)
          fun b hb => p1hw_thin_L hσ hb) _) hf
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually ((p1hw_isOpen_L σ).mem_nhds ha)] with q hq
    rw [p1hwT10_eq hA (p1hw_thin_L hσ hq)]; rfl
  ghost_smooth a ha y := by
    have h1 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞ (fun q : ℂ × S2 => p1hhCmp A 2 q.2)
        (a, y) := ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := p1hhCmp A 2) (f := fun q : ℂ × S2 => q.2)
      (a, y) (p1hhCmp_smooth A 2 _) contMDiffAt_snd
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually ((p1hw_isOpen_L σ).mem_nhds ha)] with q hq
    rw [p1hwT10_eq hA (p1hw_thin_L hσ hq)]; rfl
  flat a ha := by
    have h := p1hw_thin_L hσ ha
    rw [p1hwT10_eq hA h]; exact p1hh_flat10 hA h (p1hw_c_le hρ1 h)
  node := ⟨p1hhCmp A 1 (rotS ntFlip (pt 2)), fun a ha => by
    rw [p1hwT10_eq hA (p1hw_thin_L hσ ha)]
    refine p1hhC10_near hA (pt_ne_neg 2) ?_
    rw [p1hw_chi_pt2, mul_zero]; exact hA.pos.le⟩

end Tw

/-! ## 2. The twist over `a₁, a₂ ≠ 0` as a cut at the first neck -/

section Cut

variable {A : P1hdTw chain3.X} {ρ : ℝ} (hA : P1hhFlat A ρ)

/-- **The twist over `a₁, a₂ ≠ 0` is the cut of the twist over `a₂ ≠ 0` at the first neck.** -/
theorem p1hw_C11 {a₁ a₂ : ℂ} (h₁ : ‖nodeSa_c a₁‖ ≤ 1) (h₂ : ‖nodeSa_c a₂‖ ≤ 1)
    (h : Real.exp (-Real.pi * glLength a₂) ≤ ρ) (y : S2) :
    p1hhC11 A a₁ a₂ y = p1hfC (p1hwT01 hA a₂) a₁ (p1cgSc a₁ y) := by
  rw [p1hwT01_eq hA h]
  have hR : p1hhC01 A a₂ (Sum.inr (p1cgTheta a₁ (p1cgSc a₁ y))) = p1hfC (p1hhT2 A) a₂ y := by
    rw [p1cgTheta_Sc, p1hhC01_inr, gwIso_R_R]
  have hF : p1hhCmp A 1 (rotS ntFlip y) = p1hhCmp A 1 (p1cgTheta a₁ (p1cgSc a₁ y)) := by
    rw [p1cgTheta_Sc, p1cg_R_eq_flip]
  by_cases hy : y = -pt 2
  · have hz : p1cgSc a₁ y = -pt 2 := by rw [hy, p1cgSc_neg]
    rw [p1hhC11, if_pos (Or.inl hy), p1hfC, if_pos (Or.inl hz), p1hfC, if_pos (Or.inl hz)]
    rfl
  have hz := p1cgSc_ne a₁ hy
  have hn := p1hh_norm_Sc a₁ hy
  have hc := p1hh_norm_c_pos a₁
  by_cases hm : ‖nodeSa_c a₁‖ ≤ ‖nodeU_chart (p1cgSc a₁ y)‖ ^ 2
  · -- the main sphere
    have h1 : 1 ≤ ‖nodeU_chart y‖ ^ 2 := by
      rw [hn, mul_pow] at hm
      have h3 : 0 ≤ ‖nodeU_chart y‖ ^ 2 := by positivity
      by_contra hlt
      push Not at hlt
      nlinarith [mul_lt_mul_of_pos_left hlt (pow_pos hc 2)]
    rw [p1hhC11, if_pos (Or.inr (h₂.trans h1)), p1hfC, if_pos (Or.inr hm), p1hfC,
      if_pos (Or.inr hm)]
    rfl
  · have hm' : ¬ (p1cgSc a₁ y = -pt 2 ∨ ‖nodeSa_c a₁‖ ≤ ‖nodeU_chart (p1cgSc a₁ y)‖ ^ 2) :=
      fun e => e.elim hz hm
    have e2 : p1hfC (p1hhT01 hA h) a₁ (p1cgSc a₁ y) = p1hfC (p1hhT2 A) a₂ y := by
      rw [p1hfC, if_neg hm']; exact hR
    rw [e2]
    by_cases h' : y = -pt 2 ∨ ‖nodeSa_c a₂‖ ≤ ‖nodeU_chart y‖ ^ 2
    · rw [p1hhC11, if_pos h', p1hfC, if_neg hm', p1hfC, if_pos h']; exact hF.symm
    · rw [p1hhC11, if_neg h', p1hfC, if_neg h']; rfl

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc)

lemma p1hw_U_eq (hL : C.L = p1NLoc) (ξ : (ntEuSc C) 0) : p1hhU C ξ = p1ccUx ξ := by
  rw [p1hhU, hL]; rfl

include hL in
/-- **The map over `a₁ = 0 ≠ a₂`** is the twisted map of the glued section. -/
theorem p1hw_map01 {a₂ : ℂ} (h : Real.exp (-Real.pi * glLength a₂) ≤ ρ) (ξ : (ntEuSc C) 0)
    (x : twoSpheres.S) : p1hhMap01 A stdCutoff a₂ (p1hhU C ξ) x =
      p1hfMap0 (p1hwT01 hA a₂) (p1tcGs a₂ (ntocEta C ξ)) x := by
  rw [p1hwT01_eq hA h, p1hw_U_eq hL]
  change p1Mob _ _ = p1Mob _ (p1NPre p1NLoc _ x)
  rw [p1tc1_pre_Gs]; rfl

include hL in
/-- **The map over `a₁, a₂ ≠ 0`** is the twisted glued map of the glued section. -/
theorem p1hw_map11 {a₁ a₂ : ℂ} (ha₁ : a₁ ≠ 0) (h₁ : ‖a₁‖ < 1 / 2) (ha₂ : a₂ ≠ 0)
    (h₂ : ‖a₂‖ < 1 / 2) (hρ1 : ρ ≤ 1) (h : Real.exp (-Real.pi * glLength a₁) ≤ ρ)
    (h' : Real.exp (-Real.pi * glLength a₂) ≤ ρ) (ξ : (ntEuSc C) 0) (y : S2) :
    p1hhMap11 A stdCutoff a₁ a₂ (p1hhU C ξ) y = p1hfGl (p1hwT01 hA a₂) stdCutoff a₁
      (p1NPre p1NLoc (p1tcGs a₂ (ntocEta C ξ))) (p1cgSc a₁ y) := by
  have hv : p1NPre p1NLoc (p1tcGs a₂ (ntocEta C ξ)) = p1cgGl01 (p1ccUx ξ) stdCutoff a₂ :=
    funext fun p => p1tc1_pre_Gs _ _ _ p
  rw [p1hw_U_eq hL]
  change p1Mob _ _ = p1Mob _ _
  rw [p1hw_C11 hA (p1hw_c_le hρ1 h) (p1hw_c_le hρ1 h') h',
    p1tc1_gl11 isCutoff_stdCutoff (p1ccUx ξ) ha₁ h₁ ha₂ h₂
      (fun z => p1cc_Ux_ne ξ (by decide) z) (fun z => ?_), hv]
  rw [← hv]
  intro e
  have h := p1ng1_inr_source (p1tcGs a₂ (ntocEta C ξ)) z
  rw [e, extChartAt_source] at h
  change -pt 2 ∈ (stereographic' 2 (-(pt 2 : S2))).source at h
  rw [stereographic'_source] at h
  exact h rfl

end Cut

/-! ## 3. The normal form -/

/-- **The normal form** with the three marked points `w` on the ghost sphere: the map `F` on the two
spheres over `a = 0`, and the map `E` on the glued sphere over `a ≠ 0`. -/
def P1hwNF (F : twoSpheres.S → S2) (E : S2 → S2) (a : ℂ) (w : Fin 3 → ℂ) {d : ℝ}
    (α : StableMap omS2 3 3 d) : Prop :=
  (a = 0 → ∃ (hz : P1NMarkAdm fun i => (Sum.inr (p1ttU (w i)) : S22))
    (f : (p1NDomM _ hz).Iso α.dom), ∀ y : S22, α.u (f.φ y) = F y) ∧
  (a ≠ 0 → ∃ (hQ : Injective fun i => p1ng1Inv (nodeSa_c a) (p1ttU (w i)))
    (f : (p1nmSph _ hQ).Iso α.dom), ∀ y : S2, α.u (f.φ y) = E y)

section Iso

variable {a a' : ℂ} {F F' : twoSpheres.S → S2} {E E' : S2 → S2} {w w' : Fin 3 → ℂ}
  {d : ℝ} {α α' : StableMap omS2 3 3 d}

lemma P1hwNF.congr (H : P1hwNF F E a w α) {a₁ : ℂ} {F₁ : twoSpheres.S → S2} {E₁ : S2 → S2}
    {w₁ : Fin 3 → ℂ} (ha : a = a₁) (hF : F = F₁) (hE : E = E₁) (hw : w = w₁) :
    P1hwNF F₁ E₁ a₁ w₁ α := by
  subst ha hF hE hw; exact H

/-- Over `a = 0` the normal form is the one of the charts without twist. -/
lemma P1hwNF.zero (H : P1hwNF F E a w α) (ha : a = 0) {β : ℝ → ℝ} : P1tcNF β p1Std a F w α :=
  ⟨fun h => by simpa only [p1Mob_std] using H.1 h, fun h => absurd ha h⟩

/-- **The relations give an isomorphism.** -/
theorem p1hw_iso_of_rel (H : P1hwNF F E a w α) (H' : P1hwNF F' E' a' w' α')
    (ha : a = 0 ↔ a' = 0) {e f : p1Conf3} (hm : ∀ i, p1Mob f (p1ttU (w' i)) = p1ttU (w i))
    (h0 : a = 0 → p1Mob e (pt 2) = pt 2 ∧ p1Mob f (pt 2) = pt 2 ∧
      (∀ y, F' (Sum.inl y) = F (Sum.inl (p1Mob e y))) ∧
      ∀ y, F' (Sum.inr y) = F (Sum.inr (p1Mob f y)))
    (h1 : a ≠ 0 → (∀ y, E' y = E (p1Mob e y)) ∧
      ∀ y, p1Mob e (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (p1Mob f y)) :
    Nonempty (α.Iso α') := by
  by_cases h : a = 0
  · have hT : ∀ p, p1ng1Tg p1Std p1Std p = p := fun p => by
      rw [p1ng1Tg, p1Mob_std]
      conv_lhs => rw [← p1Mob_std p]
      exact p1MobInv_p1Mob _ _
    obtain ⟨h2, h3, r1, r2⟩ := h0 h
    exact p1tc1_iso_of_rel (β := stdCutoff) (H.zero h) (H'.zero (ha.1 h)) ha hm
      (fun _ => ⟨h2, h3, fun y => (r1 y).trans (hT _).symm, fun y => (r2 y).trans (hT _).symm⟩)
      fun h' => absurd h h'
  · suffices h : Nonempty (α'.Iso α) by obtain ⟨g⟩ := h; exact ⟨g.symm⟩
    obtain ⟨hz, G, hG⟩ := H.2 h
    obtain ⟨hz', G', hG'⟩ := H'.2 fun h' => h (ha.2 h')
    obtain ⟨r1, r2⟩ := h1 h
    let M := p1tdSphIso (hu := hz') (hv := hz) (p1MAutDiffeo (p1MobAut e)) (p1tt_mob_holo e)
      fun i => (r2 _).trans (congrArg _ (hm i))
    refine ⟨⟨G'.symm.trans (M.trans G), fun x => ?_⟩⟩
    obtain ⟨y, rfl⟩ : ∃ y : S2, G'.φ y = x := ⟨G'.φ.symm x, G'.φ.apply_symm_apply x⟩
    refine (congrArg (fun z => α.u (G.φ (M.φ z))) (G'.φ.symm_apply_apply y)).trans ?_
    refine (hG _).trans (Eq.trans ?_ (hG' y).symm)
    exact (r1 y).symm

/-- **Over `a = 0` an isomorphism gives the relations.** -/
theorem p1hw_rel_of_iso (H : P1hwNF F E a w α) (H' : P1hwNF F' E' a' w' α') (ha : a = 0)
    (g : α.Iso α') : a' = 0 ∧ ∃ e f : p1Conf3, p1Mob e (pt 2) = pt 2 ∧ p1Mob f (pt 2) = pt 2 ∧
      (∀ i, p1Mob f (p1ttU (w' i)) = p1ttU (w i)) ∧
      (∀ y, F' (Sum.inl y) = F (Sum.inl (p1Mob e y))) ∧
      ∀ y, F' (Sum.inr y) = F (Sum.inr (p1Mob f y)) := by
  have ha' : a' = 0 := by
    obtain ⟨hz, G, -⟩ := H.1 ha
    by_contra h
    obtain ⟨hz', G', -⟩ := H'.2 h
    have hn := p1cd_nodes_ncard (G.trans (g.φ.trans G'.symm))
    have h1 : (p1NDomM _ hz).nodes.ncard = 1 := Set.ncard_singleton _
    have h2 : (p1nmSph _ hz').nodes.ncard = 0 := Set.ncard_empty _
    rw [h1, h2] at hn
    exact absurd hn one_ne_zero
  obtain ⟨-, e, f, h1, h2, h3, h4, h5⟩ := p1tc1_rel_of_iso (β := stdCutoff) (H.zero ha)
    (H'.zero ha') ha g
  simp only [p1Mob_std] at h4 h5
  exact ⟨ha', e, f, h1, h2, h3, h4, h5⟩

end Iso

/-! ## 4. The objects at twisted triple points -/

section T

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {D : P1hgDat} (h : P1hgOK hA δ h0 hmono hD D) (p : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D)

/-- **The normal form of the objects at twisted triple points.** -/
theorem p1hw_nf_T : P1hwNF (p1hfMap0 D.A (p1NEta hA δ h0 hmono hD p.x.1.2))
    (p1hfGl D.A β p.x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD p.x.1.2))) p.x.1.1
    (p1tcMT D.l p.κ) (p1hgObj h p) := by
  have hL := p1hgOK_lam h p
  have hl := p1tco_lam_ne_zero hL
  obtain ⟨m0, m1, m2⟩ := p1tcMT_U hl hL.1
  by_cases ha : p.x.1.1 = 0
  · rw [p1hgObj_of_zero h p ha]
    have key : ∀ (α : StableMap omS2 5 3 (δ 0)), α = p1hgObj50 h p →
        ∀ hs, P1tcNF β p1Std p.x.1.1 (p1hfMap0 D.A (p1NEta hA δ h0 hmono hD p.x.1.2))
        (p1tcMT D.l p.κ) (α.forgetMarked p1TripLab hs) := by
      rintro _ rfl hs
      refine p1tc1_nf_two (hz := p1TripMarked_adm_lam hL) p1TripLab ha (fun i => ?_)
        (fun y => (p1Mob_std _).symm) hs
      fin_cases i
      · exact congrArg Sum.inr m0.symm
      · exact congrArg Sum.inr m1.symm
      · exact congrArg Sum.inr m2.symm
    have hnf := key _ rfl (p1hgObj50_stable h p)
    refine ⟨fun h' => ?_, fun h' => absurd ha h'⟩
    have h2 := hnf.1 h'
    simp only [p1Mob_std] at h2
    exact h2
  · rw [p1hgObj_of_ne h p ha]
    have hs := p1hg_a_half p
    refine ⟨fun h' => absurd h' ha, fun _ => ?_⟩
    obtain ⟨q0, q1, q2⟩ := p1ttQ_eq p.x.1.1 hL
    have hQ : (fun i => p1ng1Inv (nodeSa_c p.x.1.1) (p1ttU (p1tcMT D.l p.κ i))) =
        p1ttQ p.x.1.1 hL := by
      funext i
      fin_cases i
      · exact (congrArg _ m0).trans q0.symm
      · exact (congrArg _ m1).trans q1.symm
      · exact (congrArg _ m2).trans q2.symm
    have main : ∀ Q : Fin 3 → S2, Q = p1ttQ p.x.1.1 hL → ∃ (hQ : Injective Q)
        (f : (p1nmSph Q hQ).Iso (p1TripDomSaF p.x.1.1 D.l p.κ ha hs hL)), ∀ y : S2,
        p1hfMapSa D.A β p.x.1.1 (p1NEta hA δ h0 hmono hD p.x.1.2) (f.φ y) =
          p1hfGl D.A β p.x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD p.x.1.2)) y := by
      rintro _ rfl
      refine ⟨p1ttQ_injective ha hs hL, p1ttNm ha hs hL, fun y => ?_⟩
      have e1 : (p1ttNm ha hs hL).φ y = nodeSa_mob (nodeSa_c p.x.1.1) y :=
        nodeSaMfd_mobC_apply (nodeSa_c_ne_one ha hs) (nodeSa_c_ne_I ha hs) y
      refine (congrArg (p1hfMapSa D.A β p.x.1.1 (p1NEta hA δ h0 hmono hD p.x.1.2)) e1).trans ?_
      change p1hfGl D.A β p.x.1.1 _ (nodeSa_mobInv (nodeSa_c p.x.1.1)
        (nodeSa_mob (nodeSa_c p.x.1.1) y)) = _
      rw [nodeSa_mobInv_mob (nodeSa_c_ne_one ha hs) (nodeSa_c_ne_I ha hs)]
    exact main _ hQ

end T

/-! ## 5. The objects with `a₂ ≠ 0` on the chain -/

section C

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) {D : P1hhDat} (h : P1hhOK C D)
  {ρ : ℝ} (hA : P1hhFlat D.A ρ) (q : p1hhO C isCutoff_stdCutoff D)

include hL in
/-- **The normal form of the objects with `a₂ ≠ 0` of a chart on the chain of three spheres.** -/
theorem p1hw_nf_C01 (h₂ : q.1.1.2 ≠ 0) (hρ1 : ρ ≤ 1)
    (hσ : ∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s → Real.exp (-Real.pi * glLength a) ≤ ρ) :
    P1hwNF (p1hfMap0 (p1hwT01 hA q.1.1.2) (p1tcGs q.1.1.2 (ntocEta C q.1.2)))
      (p1hfGl (p1hwT01 hA q.1.1.2) stdCutoff q.1.1.1
        (p1NPre p1NLoc (p1tcGs q.1.1.2 (ntocEta C q.1.2)))) q.1.1.1
      (p1tcMC D.lab (nodeSa_c q.1.1.2)) (p1hhObj h q) := by
  have hc := nodeSa_c_ne_zero q.1.1.2
  have hI := Complex.I_ne_zero
  have t₂ := hσ _ h₂ (p1hh_lt₂ q)
  by_cases h₁ : q.1.1.1 = 0
  · have key : ∀ (α : StableMap omS2 5 3 (C.δ 0)), α = p1hhObj01 h q h₂ →
        ∀ hs, P1tcNF stdCutoff p1Std q.1.1.1
          (p1hfMap0 (p1hwT01 hA q.1.1.2) (p1tcGs q.1.1.2 (ntocEta C q.1.2)))
          (p1tcMC D.lab (nodeSa_c q.1.1.2)) (α.forgetMarked (p1cdLab D.lab) hs) := by
      rintro _ rfl hs
      refine p1tc1_nf_two (p1cdLab D.lab) h₁ (fun i => ?_) (fun y => ?_) hs
      · rw [p1cdLab_apply, p1tcMC]
        generalize D.lab i = j
        fin_cases j
        · change Sum.inr (p1cdP _) = (Sum.inr (p1ttU (nodeSa_c q.1.1.2)) : S22)
          rw [p1ttU_of hc]; rfl
        · change Sum.inr (p1cdQ _) = (Sum.inr (p1ttU (-Complex.I * nodeSa_c q.1.1.2)) : S22)
          rw [p1ttU_of (mul_ne_zero (neg_ne_zero.2 hI) hc), p1cdQ]
          congr 2
          rw [div_eq_div_iff hc (mul_ne_zero (neg_ne_zero.2 hI) hc)]
          linear_combination -(nodeSa_c q.1.1.2) * Complex.I_sq
        · change Sum.inr (pt 0) = (Sum.inr (p1ttU 1) : S22)
          rw [p1ttU_one]
      · rw [p1Mob_std]; exact p1hw_map01 hA hL t₂ _ y
    refine ⟨fun h' => ?_, fun h' => absurd h₁ h'⟩
    have h3 := (key _ (p1hhObj5_of_01 h q h₁ h₂) (p1hhObj5_forget h q D.lab)).1 h'
    simp only [p1Mob_std] at h3
    exact h3
  · have t₁ := hσ _ h₁ (p1hh_lt₁ q)
    have key : ∀ (α : StableMap omS2 5 3 (C.δ 0)), α = p1hhObj11 h q h₁ h₂ →
        ∀ hs, P1hwNF (p1hfMap0 (p1hwT01 hA q.1.1.2) (p1tcGs q.1.1.2 (ntocEta C q.1.2)))
          (p1hfGl (p1hwT01 hA q.1.1.2) stdCutoff q.1.1.1
            (p1NPre p1NLoc (p1tcGs q.1.1.2 (ntocEta C q.1.2)))) q.1.1.1
          (p1tcMC D.lab (nodeSa_c q.1.1.2)) (α.forgetMarked (p1cdLab D.lab) hs) := by
      rintro _ rfl hs
      refine ⟨fun h' => absurd h' h₁, fun _ => ?_⟩
      have hc₁ := nodeSa_c_ne_zero q.1.1.1
      have hμ := inv_ne_zero hc₁
      have hSc : ∀ y, p1cgSc q.1.1.1 (p1ttSc hμ y) = y := fun y => by
        by_cases hy : y = -pt 2
        · rw [hy, p1ttSc_neg, p1cgSc_neg]
        · rw [← nodeSa_chi_symm_chi hy, p1ttSc_chi, p1cgSc_chi, mul_inv_cancel_left₀ hc₁]
      have hm : ∀ i, p1ttSc hμ (p1ng1Inv (nodeSa_c q.1.1.1)
          (p1ttU (p1tcMC D.lab (nodeSa_c q.1.1.2) i))) =
            p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) (p1cdLab D.lab i) := fun i => by
        rw [p1tc1_inv_U, p1ttSc_chi, inv_mul_cancel_left₀ hc₁, p1cdW, p1cdLab_apply, p1cdV_lab]
        rfl
      have hinj := (p1cdW_injective (p1cdPar_c h₁ (p1hh_half₁ q))
        (p1cdPar_c h₂ (p1hh_half₂ q))).comp (p1cdLab D.lab).injective
      have hQ : Injective fun i => p1ng1Inv (nodeSa_c q.1.1.1)
          (p1ttU (p1tcMC D.lab (nodeSa_c q.1.1.2) i)) := fun i j e => hinj (by
        have e' := congrArg (p1ttSc hμ) e
        exact (hm i).symm.trans (e'.trans (hm j)))
      let f := p1tdSphIso (hu := hQ) (hv := hinj) (p1ttSc hμ) (p1ttSc_holo hμ) hm
      refine ⟨hQ, ⟨f.φ, f.holo, f.marked, f.nodes⟩, fun y => ?_⟩
      change p1hhMap11 D.A stdCutoff q.1.1.1 q.1.1.2 (p1hhU C q.1.2) (p1ttSc hμ y) = _
      rw [p1hw_map11 hA hL h₁ (p1hh_half₁ q) h₂ (p1hh_half₂ q) hρ1 t₁ t₂, hSc]
    exact key _ (p1hhObj5_of_11 h q h₁ h₂) (p1hhObj5_forget h q D.lab)

end C

end GWMemoir
