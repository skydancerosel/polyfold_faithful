import GWMemoir.P1CCa18

/-!
# The corner charts near two nodes: isomorphisms from the relation of the maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3, for the corner
charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a stable map on the chain `A – B – C`.

* `P1ccNd.mark_E`, `P1ccNd.mark_C`: `E` fixes the marked point `z_k = e₀` of `B`, and `D_C` fixes
  the marked points `z_i = e₀`, `z_j = e₁` of `C`;
* `p1ccIsoTwo`, `p1cc_iso_sph`: isomorphisms of the objects on two spheres and on one sphere;
* **`p1cc_iso_of_ccRel`**: the relation `P1ccRel` of the maps gives an isomorphism of the objects
  with three marked points, for each of the four types `00`, `10`, `01`, `11`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

/-! ## 1. The marked points -/

section Marks

variable {AB : ℂ × ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}
  (H : P1ccNd AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N) {q : ℂ × p1ccPar} (hq : q ∈ N)

include H hq

/-- **`E` fixes the marked point of `B`.** -/
theorem P1ccNd.mark_E : p1Mob (p1ttCf L1 L2 Ep (p1ccSw q)) (pt 0) = pt 0 := by
  have h := H.ok q hq
  rw [← nodeSa_chi_symm_one, H.cf_chi hq (by rw [mul_one]; exact p1ccOk.F_ne h),
    p1cc_DB_one h]

/-- **`D_C` fixes the marked points of `C`.** -/
theorem P1ccNd.mark_C : p1Mob (p1ttCg L1 L2 Em (p1ccSw q)) (pt 0) = pt 0 ∧
    p1Mob (p1ttCg L1 L2 Em (p1ccSw q)) (pt 1) = pt 1 := by
  have h := H.ok q hq
  have hA := p1ccOk.A_ne h
  have hE := p1ccOk.E_ne h
  have hU := (H.ua q hq).1
  have hla : 1 - p1ccK21 mI kI (p1ccSw q) * p1ccK22 (p1ccSw q) * sdnl_cZ q.2.1 ≠ 0 := by
    have := H.la2 q hq
    change 1 - L1 (p1ccSw q) * L2 (p1ccSw q) * sdnl_cZ (p1ccSw q).1 ≠ 0 at this
    rw [H.l1 q hq, H.l2 q hq] at this
    exact this
  have hla' : 1 - sdnl_cZ q.1 * sdnl_cZ q.2.1 * p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1)
      q.2.2.1 q.2.2.2 * (q.2.2.2 * (sdnl_cZ q.1 * sdnl_cZ q.2.1) / q.2.2.1) ≠ 0 := by
    refine fun e => hla (Eq.trans ?_ e)
    change 1 - sdnl_cZ q.1 * sdnl_cZ q.2.1 * p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1)
      q.2.2.1 q.2.2.2 * (q.2.2.2 * sdnl_cZ q.1 / q.2.2.1) * sdnl_cZ q.2.1 = _
    ring
  have hSE : p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 *
      p1ccE kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 = mI * q.2.2.2 := by
    rw [p1ccS, div_mul_cancel₀ _ hE]
  have hEe : p1ccE kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 =
    q.2.2.1 + kI * q.2.2.2 * (sdnl_cZ q.1 * sdnl_cZ q.2.1) := rfl
  have key := fun (t : ℂ) ht => p1mx_domC (m := mI) (k := kI) (q := p1ccMx q) hU
    (K1 := fun _ => L1 (p1ccSw q)) (K2 := fun _ => L2 (p1ccSw q)) (Dm := fun _ => Em (p1ccSw q))
    (H.l1 q hq) (H.l2 q hq) (H.em q hq) (H.la2 q hq) (t := t) ht
  change ∀ t : ℂ, 1 + sdnl_cZ q.1 * sdnl_cZ q.2.1 * p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1)
      q.2.2.1 q.2.2.2 * t ≠ 0 → p1Mob (p1ttCg L1 L2 Em (p1ccSw q)) (nodeU_chart.symm t) =
    nodeU_chart.symm (p1ccDC mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 t) at key
  have h1 : 1 + sdnl_cZ q.1 * sdnl_cZ q.2.1 * p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1)
      q.2.2.1 q.2.2.2 ≠ 0 := by
    intro e
    refine hla' ?_
    generalize sdnl_cZ q.1 * sdnl_cZ q.2.1 = p at *
    generalize p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 = S at *
    rw [hEe] at hSE
    have e2 : q.2.2.1 + q.2.2.2 * p = 0 := by
      linear_combination (q.2.2.1 + kI * q.2.2.2 * p) * e - p * hSE
    field_simp
    linear_combination e2 - q.2.2.2 * p * e
  have h2 : 1 + sdnl_cZ q.1 * sdnl_cZ q.2.1 * p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1)
      q.2.2.1 q.2.2.2 * mI ≠ 0 := by
    intro e
    refine hla' ?_
    generalize sdnl_cZ q.1 * sdnl_cZ q.2.1 = p at *
    generalize p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 = S at *
    rw [hEe] at hSE
    have hI := Complex.I_sq
    have e2 : q.2.2.1 - q.2.2.2 * p * mI = 0 := by
      linear_combination (q.2.2.1 + kI * q.2.2.2 * p) * e - p * mI * hSE - q.2.2.2 * p * hI
    have e3 : p * S = mI := by linear_combination -mI * e + p * S * hI
    rw [e3]
    field_simp
    linear_combination e2
  refine ⟨?_, ?_⟩
  · rw [← nodeSa_chi_symm_one, key 1 (by rw [mul_one]; exact h1),
      p1cc_DC_one h (by ring) h1]
  · rw [← nodeSa_chi_symm_I, key mI h2, p1cc_DC_I h h2]

end Marks

/-! ## 2. Isomorphisms of the domains -/

/-- **The isomorphism `M_e ⊔ M_f`** of two spheres joined at `e₂`, with marked points. -/
def p1ccIsoTwo {n : ℕ} {z z' : Fin n → S22} (hz : P1NMarkAdm z) (hz' : P1NMarkAdm z')
    {e f : p1Conf3} (he : p1Mob e (pt 2) = pt 2) (hf : p1Mob f (pt 2) = pt 2)
    {m : ℕ} (lab : Fin m ↪ Fin n)
    (hm : ∀ i, Sum.map (p1Mob e) (p1Mob f) (z' (lab i)) = z (lab i)) :
    ((p1NDomM z' hz').forgetMarked lab).Iso ((p1NDomM z hz).forgetMarked lab) where
  φ := Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e)) (p1MAutDiffeo (p1MobAut f))
  holo := by
    rintro (x | x)
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e))
          (p1MAutDiffeo (p1MobAut f))) (Sum.inl x)).comp (jStdMap x) =
        (jStdMap (p1MAutDiffeo (p1MobAut e) x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e)) (p1MAutDiffeo (p1MobAut f)))
          (Sum.inl x))
      rw [nodeProp24_mfderiv_sum_inl]
      exact p1tt_mob_holo e x
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e))
          (p1MAutDiffeo (p1MobAut f))) (Sum.inr x)).comp (jStdMap x) =
        (jStdMap (p1MAutDiffeo (p1MobAut f) x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e)) (p1MAutDiffeo (p1MobAut f)))
          (Sum.inr x))
      rw [nodeProp24_mfderiv_sum_inr]
      exact p1tt_mob_holo f x
  marked i := by
    refine Eq.trans ?_ (hm i)
    change Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e)) (p1MAutDiffeo (p1MobAut f))
      (z' (lab i)) = _
    rcases z' (lab i) with y | y <;> rfl
  nodes := by
    change Sym2.map (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut e))
      (p1MAutDiffeo (p1MobAut f))) '' {s(Sum.inl (pt 2), Sum.inr (pt 2))} =
      {s(Sum.inl (pt 2), Sum.inr (pt 2))}
    rw [image_singleton, Sym2.map_mk]
    change {s(Sum.inl (p1Mob e (pt 2)), Sum.inr (p1Mob f (pt 2)))} = _
    rw [he, hf]

/-- **Objects on two spheres** with maps related by `M_e ⊔ M_f` are isomorphic. -/
theorem p1cc_iso_two {n : ℕ} {z z' : Fin n → S22} {hz : P1NMarkAdm z} {hz' : P1NMarkAdm z'}
    {e f : p1Conf3} (he : p1Mob e (pt 2) = pt 2) (hf : p1Mob f (pt 2) = pt 2)
    {m : ℕ} (lab : Fin m ↪ Fin n) (hm : ∀ i, Sum.map (p1Mob e) (p1Mob f) (z' (lab i)) = z (lab i))
    {d : ℝ} {u u' : twoSpheres.S → S2} {hr : P1NReg0 d u} {har : P1NArea0 u} {hr' : P1NReg0 d u'}
    {har' : P1NArea0 u'} (h1 : ∀ y, u' (Sum.inl y) = u (Sum.inl (p1Mob e y)))
    (h2 : ∀ y, u' (Sum.inr y) = u (Sum.inr (p1Mob f y))) (hs hs') :
    Nonempty (((p1NObjM d u' z' hz' hr' har').forgetMarked lab hs').Iso
      ((p1NObjM d u z hz hr har).forgetMarked lab hs)) := by
  refine ⟨⟨p1ccIsoTwo hz hz' he hf lab hm, ?_⟩⟩
  rintro (y | y)
  · exact (h1 y).symm
  · exact (h2 y).symm

/-- **Objects on one sphere** with maps related by `M_e` are isomorphic. -/
theorem p1cc_iso_sph {n : ℕ} {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0}
    {ha' : ‖a'‖ < 1 / 2} {w w' : Fin n → S2} {hw : Injective w} {hw' : Injective w'} {h3 : 3 ≤ n}
    {e : p1Conf3} {m : ℕ} (lab : Fin m ↪ Fin n) (hm : ∀ i, p1Mob e (w' (lab i)) = w (lab i))
    {d : ℝ} {u u' : S2 → S2} {hr : P1NRegSa a ha0 ha u} {har : P1NAreaSa a ha0 ha u}
    {hr' : P1NRegSa a' ha0' ha' u'} {har' : P1NAreaSa a' ha0' ha' u'}
    (h1 : ∀ y, u' y = u (p1Mob e y)) (hs hs') :
    Nonempty (((p1NObjSphM ha0' ha' d u' w' hw' h3 hr' har').forgetMarked lab hs').Iso
      ((p1NObjSphM ha0 ha d u w hw h3 hr har).forgetMarked lab hs)) :=
  ⟨⟨p1tdSphIso (hu := hw'.comp lab.injective) (hv := hw.comp lab.injective)
    (p1MAutDiffeo (p1MobAut e)) (p1tt_mob_holo e) hm, fun y => (h1 y).symm⟩⟩

/-! ## 3. The isomorphisms of the four types -/

section Types

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) {κ κ' : p1Conf3} {r r' : ℝ}
  (hR : P1coRad C κ r) (hR' : P1coRad C κ' r') {β : ℝ → ℝ} (hβ : IsCutoff β)
  (q : p1coO C r) (q' : p1coO C r') {eA eB eC eE : p1Conf3}

/-- The marked points `χ⁻¹(1/c)`, `χ⁻¹(i/c)` as images of `e₀`, `e₁` under `I_c` and `r`. -/
lemma p1cc_P_eq {c : ℂ} (hc : c ≠ 0) : p1cdP c = gwIso_R (p1ng1Inv c (pt 0)) ∧
    p1cdQ c = gwIso_R (p1ng1Inv c (pt 1)) := by
  have hI := Complex.I_ne_zero
  constructor
  · rw [← nodeSa_chi_symm_one, p1ng1_inv_of _ (nodeSa_chi_symm_ne _) (by
      rw [nodeSa_chi_chi_symm]; exact one_ne_zero), nodeSa_chi_chi_symm, div_one,
      p1cg_R_chi hc, p1cdP, one_div]
  · rw [← nodeSa_chi_symm_I, p1ng1_inv_of _ (nodeSa_chi_symm_ne _) (by
      rw [nodeSa_chi_chi_symm]; exact hI), nodeSa_chi_chi_symm,
      p1cg_R_chi (div_ne_zero hc hI), p1cdQ, inv_div]

/-- The marked points `χ⁻¹(c)`, `χ⁻¹(-ic)` as images of `e₀`, `e₁` under `I_c`. -/
lemma p1cc_V_eq {c : ℂ} : nodeU_chart.symm c = p1ng1Inv c (pt 0) ∧
    nodeU_chart.symm (-Complex.I * c) = p1ng1Inv c (pt 1) := by
  have hI := Complex.I_ne_zero
  constructor
  · rw [← nodeSa_chi_symm_one, p1ng1_inv_of _ (nodeSa_chi_symm_ne _) (by
      rw [nodeSa_chi_chi_symm]; exact one_ne_zero), nodeSa_chi_chi_symm, div_one]
  · rw [← nodeSa_chi_symm_I, p1ng1_inv_of _ (nodeSa_chi_symm_ne _) (by
      rw [nodeSa_chi_chi_symm]; exact hI), nodeSa_chi_chi_symm]
    congr 1
    rw [eq_div_iff hI]
    linear_combination -c * Complex.I_sq

/-- The value `M_{κ'} g(p) = M_κ(p)`. -/
lemma p1cc_mob_g (p : S2) : p1Mob κ' (p1ng1Tg κ κ' p) = p1Mob κ p := p1Mob_p1MobInv κ' _

include hL in
/-- **The relation of the maps gives an isomorphism of the objects**, for each of the four
types. -/
theorem p1cc_iso_of_ccRel (s : Fin 3)
    (hrel : P1ccRel β (p1ng1Tg κ κ') (p1Mob eA) (p1Mob eB) (p1Mob eC) (p1Mob eE) q.1.1 q'.1.1
      (p1ccUx q.1.2) (p1ccUx q'.1.2))
    (z1 : q'.1.1.1 = 0 ↔ q.1.1.1 = 0) (z2 : q'.1.1.2 = 0 ↔ q.1.1.2 = 0)
    (hcomp : ∀ y, p1Mob eE (gwIso_R y) = gwIso_R (p1Mob eB y))
    (hE0 : p1Mob eE (pt 0) = pt 0) (hC0 : p1Mob eC (pt 0) = pt 0) (hC1 : p1Mob eC (pt 1) = pt 1)
    (hA2 : q.1.1.1 = 0 → p1Mob eA (pt 2) = pt 2) (hB : q.1.1.1 = 0 → ∀ y, p1Mob eB y = y)
    (hE2 : q.1.1.2 = 0 → p1Mob eE (pt 2) = pt 2) (hC : q.1.1.2 = 0 → ∀ y, p1Mob eC y = y)
    (hconj : q.1.1.2 ≠ 0 → ∀ z, p1Mob eE (p1ng1Inv (nodeSa_c q'.1.1.2) z) =
      p1ng1Inv (nodeSa_c q.1.1.2) (p1Mob eC z)) :
    Nonempty ((p1CObjF hR hβ q (p1cdTau s)).Iso (p1CObjF hR' hβ q' (p1cdTau s))) := by
  have hr0 : gwIso_R (pt 0) = pt 0 := by
    rw [← nodeSa_chi_symm_one, p1cg_R_chi one_ne_zero, inv_one]
  have hB0 : p1Mob eB (pt 0) = pt 0 := by
    have h := hcomp (pt 0)
    rw [hr0, hE0] at h
    rw [← gwIso_R_R (p1Mob eB (pt 0)), ← h, hr0]
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · -- type `00`
      refine p1cc_iso_of_rel hR hR' hβ q q' s h₁ h₂ (z1.2 h₁) (z2.2 h₂) (D := p1MobAut eA)
        ⟨hA2 h₁, fun y => ?_, fun y => ?_, fun y => ?_⟩
      · exact (p1cc_E00 hL κ' q'.1.2 _).trans (((congrArg (p1Mob κ') (hrel.A h₁ y)).trans
          (p1cc_mob_g _)).trans (p1cc_E00 hL κ q.1.2 _).symm)
      · have e := hrel.B h₁ h₂ y
        rw [hB h₁] at e
        exact (p1cc_E00 hL κ' q'.1.2 _).trans (((congrArg (p1Mob κ') e).trans
          (p1cc_mob_g _)).trans (p1cc_E00 hL κ q.1.2 _).symm)
      · have e := hrel.C h₂ y
        rw [hC h₂] at e
        exact (p1cc_E00 hL κ' q'.1.2 _).trans (((congrArg (p1Mob κ') e).trans
          (p1cc_mob_g _)).trans (p1cc_E00 hL κ q.1.2 _).symm)
    · -- type `01`
      have h₁' := z1.2 h₁
      have h₂' : q'.1.1.2 ≠ 0 := fun h => h₂ (z2.1 h)
      have key : ∀ (α α' : StableMap omS2 5 3 (C.δ 0)),
          α = p1CObj01 (hR.adm _ (p1co_lt q)) hβ κ h₂ (p1co_half₂ q) →
          α' = p1CObj01 (hR'.adm _ (p1co_lt q')) hβ κ' h₂' (p1co_half₂ q') →
          ∀ hs hs', Nonempty ((α'.forgetMarked (p1cdLab (p1cdTau s)) hs').Iso
            (α.forgetMarked (p1cdLab (p1cdTau s)) hs)) := by
        rintro _ _ rfl rfl hs hs'
        refine p1cc_iso_two (e := eA) (f := eB) (hA2 h₁) (hB h₁ _) _ (fun i => ?_) (fun y => ?_)
          (fun y => ?_) _ _
        · rw [p1cdLab_apply]
          obtain ⟨p1, p2⟩ := p1cc_P_eq (nodeSa_c_ne_zero q.1.1.2)
          obtain ⟨p1', p2'⟩ := p1cc_P_eq (nodeSa_c_ne_zero q'.1.1.2)
          generalize p1cdTau s i = j
          fin_cases j
          · change Sum.inr (p1Mob eB (p1cdP (nodeSa_c q'.1.1.2))) =
              (Sum.inr (p1cdP (nodeSa_c q.1.1.2)) : S22)
            rw [p1, p1', ← gwIso_R_R (p1Mob eB _), ← hcomp, gwIso_R_R, hconj h₂, hC0]
          · change Sum.inr (p1Mob eB (p1cdQ (nodeSa_c q'.1.1.2))) =
              (Sum.inr (p1cdQ (nodeSa_c q.1.1.2)) : S22)
            rw [p2, p2', ← gwIso_R_R (p1Mob eB _), ← hcomp, gwIso_R_R, hconj h₂, hC1]
          · change Sum.inr (p1Mob eB (pt 0)) = (Sum.inr (pt 0) : S22)
            rw [hB0]
        · rw [hL]
          exact (congrArg (p1Mob κ') (hrel.A h₁ y)).trans (p1cc_mob_g _)
        · rw [hL]
          refine (congrArg (p1Mob κ') (hrel.BC h₁ h₂ (gwIso_R y))).trans ((p1cc_mob_g _).trans ?_)
          rw [hcomp]; rfl
      obtain ⟨f⟩ := key _ _ (p1CObj_of_01 hR hβ q h₁ h₂) (p1CObj_of_01 hR' hβ q' h₁' h₂')
        (p1CObj_forget hR hβ q _) (p1CObj_forget hR' hβ q' _)
      exact ⟨f.symm⟩
  · have h₁' : q'.1.1.1 ≠ 0 := fun h => h₁ (z1.1 h)
    by_cases h₂ : q.1.1.2 = 0
    · -- type `10`
      have h₂' := z2.2 h₂
      have key : ∀ (α α' : StableMap omS2 5 3 (C.δ 0)),
          α = p1CObj10 (hR.adm _ (p1co_lt q)) hβ κ h₁ (p1co_half₁ q) →
          α' = p1CObj10 (hR'.adm _ (p1co_lt q')) hβ κ' h₁' (p1co_half₁ q') →
          ∀ hs hs', Nonempty ((α'.forgetMarked (p1cdLab (p1cdTau s)) hs').Iso
            (α.forgetMarked (p1cdLab (p1cdTau s)) hs)) := by
        rintro _ _ rfl rfl hs hs'
        refine p1cc_iso_two (e := eE) (f := eC) (hE2 h₂) (hC h₂ _) _ (fun i => ?_) (fun y => ?_)
          (fun y => ?_) _ _
        · rw [p1cdLab_apply]
          generalize p1cdTau s i = j
          fin_cases j
          · change Sum.inr (p1Mob eC (pt 0)) = (Sum.inr (pt 0) : S22)
            rw [hC0]
          · change Sum.inr (p1Mob eC (pt 1)) = (Sum.inr (pt 1) : S22)
            rw [hC1]
          · change Sum.inl (p1Mob eE (pt 0)) = (Sum.inl (pt 0) : S22)
            rw [hE0]
        · rw [hL]
          exact (congrArg (p1Mob κ') (hrel.AB h₁ h₂ y)).trans (p1cc_mob_g _)
        · rw [hL]
          exact (congrArg (p1Mob κ') (hrel.C h₂ y)).trans (p1cc_mob_g _)
      obtain ⟨f⟩ := key _ _ (p1CObj_of_10 hR hβ q h₁ h₂) (p1CObj_of_10 hR' hβ q' h₁' h₂')
        (p1CObj_forget hR hβ q _) (p1CObj_forget hR' hβ q' _)
      exact ⟨f.symm⟩
    · -- type `11`
      have h₂' : q'.1.1.2 ≠ 0 := fun h => h₂ (z2.1 h)
      have key : ∀ (α α' : StableMap omS2 5 3 (C.δ 0)),
          α = p1CObj11 (hR.adm _ (p1co_lt q)) hβ κ h₁ (p1co_half₁ q) h₂ (p1co_half₂ q) →
          α' = p1CObj11 (hR'.adm _ (p1co_lt q')) hβ κ' h₁' (p1co_half₁ q') h₂' (p1co_half₂ q') →
          ∀ hs hs', Nonempty ((α'.forgetMarked (p1cdLab (p1cdTau s)) hs').Iso
            (α.forgetMarked (p1cdLab (p1cdTau s)) hs)) := by
        rintro _ _ rfl rfl hs hs'
        refine p1cc_iso_sph (e := eE) _ (fun i => ?_) (fun y => ?_) _ _
        · rw [p1cdLab_apply]
          obtain ⟨p1, p2⟩ := p1cc_V_eq (c := nodeSa_c q.1.1.2)
          obtain ⟨p1', p2'⟩ := p1cc_V_eq (c := nodeSa_c q'.1.1.2)
          generalize p1cdTau s i = j
          fin_cases j
          · change p1Mob eE (nodeU_chart.symm (nodeSa_c q'.1.1.2)) =
              nodeU_chart.symm (nodeSa_c q.1.1.2)
            rw [p1, p1', hconj h₂, hC0]
          · change p1Mob eE (nodeU_chart.symm (-Complex.I * nodeSa_c q'.1.1.2)) =
              nodeU_chart.symm (-Complex.I * nodeSa_c q.1.1.2)
            rw [p2, p2', hconj h₂, hC1]
          · change p1Mob eE (nodeU_chart.symm 1) = nodeU_chart.symm 1
            rw [nodeSa_chi_symm_one, hE0]
        · rw [hL]
          exact (congrArg (p1Mob κ') (hrel.ABC h₁ h₂ y)).trans (p1cc_mob_g _)
      obtain ⟨f⟩ := key _ _ (p1CObj_of_11 hR hβ q h₁ h₂) (p1CObj_of_11 hR' hβ q' h₁' h₂')
        (p1CObj_forget hR hβ q _) (p1CObj_forget hR' hβ q' _)
      exact ⟨f.symm⟩

end Types

end GWMemoir
