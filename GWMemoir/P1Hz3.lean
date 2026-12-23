import GWMemoir.P1Hz2
import GWMemoir.P1BunU8
import GWMemoir.P1BunY8

/-!
# The transport of the twist term along the glued maps of the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 49–52), Definition
3.9 (pp. 65–66) and §4.3 (pp. 83–84), for genus `0`, `Q = ℙ¹ = S²`.

Let `A` be a family of Möbius maps on the chain `A – B – C`, constant on discs at the points of both
nodes, `s_A` its term along `u₀`, and `H` the gluing of the forms over the gluing parameters
`(a₁, a₂) ≠ 0`.  Then `H s_A = z_{A_a}(·, G)`, `G` the glued map and `A_a` the glued family.

* **`p1hz_Pf_Z`**: the statement for one node and an arbitrary pair of maps;
* **`p1hz_H10`**, **`p1hz_H01`**, **`p1hz_H11`**: the statement for the three types;
* `P1byGl.BZ_rep`: then `B (z_{A_a}(·, G))` is represented by `s_A(η)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. One node -/

section Node

variable {a : ℂ} (ha : a ∈ t4kΛ) {T : P1hdTw twoSpheres} {ρ : ℝ} (hT : P1hfFlat T ρ)
  (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ) {W : twoSpheres.S → S2}
  (hW : ∀ w : S2, W (Sum.inr w) ∈ (φp).source)

/-- `z_T(·, W)` on two spheres. -/
def p1hzZW (T : P1hdTw twoSpheres) (W : twoSpheres.S → S2) : Form E2 twoSpheres := fun x =>
  p1htZ twoSpheres T.c x (W x)

include hT in
lemma p1hzZW_inl_zero {z : S2} (hz : z ≠ -pt 2) (h : ‖nodeU_chart z‖ < ρ) :
    p1hzZW T W (Sum.inl z) = 0 := by
  have h1 : ∀ᶠ b in 𝓝 z, T.c (Sum.inl b) = T.c (Sum.inl (pt 2)) := by
    filter_upwards [(p1hf_isOpen_disc ρ).mem_nhds ⟨hz, h⟩] with b hb
    exact hT.main b hb.1 hb.2.le
  have h2 : map (Sum.inl : S2 → S2 ⊕ S2) (𝓝 z) = 𝓝 (Sum.inl z) :=
    Topology.IsOpenEmbedding.inl.map_nhds_eq z
  exact p1htZ_of_const (X := twoSpheres) (c₀ := T.c (Sum.inl (pt 2))) (h2 ▸ h1) _

include hT in
lemma p1hzZW_inr_zero {z : S2} (hz : z ≠ -pt 2) (h : ‖nodeU_chart z‖ < ρ) :
    p1hzZW T W (Sum.inr z) = 0 := by
  have h1 : ∀ᶠ b in 𝓝 z, T.c (Sum.inr b) = T.c (Sum.inl (pt 2)) := by
    filter_upwards [(p1hf_isOpen_disc ρ).mem_nhds ⟨hz, h⟩] with b hb
    exact hT.ghost b hb.1 hb.2.le
  have h2 : map (Sum.inr : S2 → S2 ⊕ S2) (𝓝 z) = 𝓝 (Sum.inr z) :=
    Topology.IsOpenEmbedding.inr.map_nhds_eq z
  exact p1htZ_of_const (X := twoSpheres) (c₀ := T.c (Sum.inl (pt 2))) (h2 ▸ h1) _

include ha hT hρ hW in
/-- **The glued form of `z_T(·, W)` is `z_{T_a}(·, ⊕_a W)`.** -/
theorem p1hz_Pf_Z (z : S2) : p1bucPf a W (p1hzZW T W) z =
    p1htZ sphere3 (p1hfC T a) z (p1NGl stdCutoff a W z) := by
  have hc0 : 0 < ‖nodeSa_c a‖ := norm_pos_iff.2 (nodeSa_c_ne_zero a)
  by_cases hf : z = -pt 2 ∨ ρ ≤ ‖nodeU_chart z‖
  · -- the first sphere
    have hf' : z = -pt 2 ∨ ‖nodeSa_c a‖ / ρ < ‖nodeU_chart z‖ :=
      hf.imp id fun h => (p1hf_c_div_lt hρ).trans_le h
    have hb : zyB a z = 1 := by
      by_cases h2 : z = -pt 2
      · rw [h2]; exact t4kG_neg _
      · exact (p1bz11_far ha (Or.inr ⟨h2, hρ.trans (hf.resolve_left h2)⟩)).1
    have hm := p1buc6_mfar (W := W) (b := a) (Or.inr hb)
    rw [p1buc6_Pm1 ha.1] at hm
    rw [p1buc6_far (Or.inr hb), hm]
    refine (p1htZ_side T.c true z _).trans (p1htZ_congr (X := sphere3) ?_ _).symm
    filter_upwards [(p1hf_isOpen_far _).mem_nhds hf'] with b hb'
    exact p1hfC_main hT hρ (hb'.imp id le_of_lt)
  · have hz : z ≠ -pt 2 := fun e => hf (Or.inl e)
    have hzρ : ‖nodeU_chart z‖ < ρ := not_le.1 fun e => hf (Or.inr e)
    by_cases hm : ‖nodeSa_c a‖ / ρ < ‖nodeU_chart z‖
    · -- the middle of the neck: both sides vanish
      have h0 : nodeU_chart z ≠ 0 := norm_pos_iff.1 ((div_pos hc0 hT.pos).trans hm)
      have h1 := p1hzZW_inl_zero (W := W) hT hz hzρ
      have h2 : p1hzZW T W (Sum.inr (t4kI a z)) = 0 := by
        rw [p1ht_I_theta ha hz]
        refine p1hzZW_inr_zero hT (p1hf_theta_ne h0 hz) ?_
        rw [p1hf_norm_theta h0 hz, div_lt_iff₀ (norm_pos_iff.2 h0)]
        rwa [div_lt_iff₀ hT.pos, mul_comm] at hm
      have e1 : p1bucPf a W (p1hzZW T W) z = 0 := by
        by_cases hb : zyB a z = 1
        · rw [p1buc6_far (Or.inr hb), h1]
        · have e2 : p1bucTp W (p1hzZW T W) z = 0 := by
            change (p1bxTo (W (Sum.inl z))).comp (p1hzZW T W (Sum.inl z)) = 0
            rw [h1, ContinuousLinearMap.comp_zero]
          have e3 : zwPull (t4kI a) (p1bucTm W (p1hzZW T W)) z = 0 := by
            change ((p1bxTo (W (Sum.inr (t4kI a z)))).comp (p1hzZW T W (Sum.inr (t4kI a z)))).comp
              (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z : E2 →L[ℝ] E2) = 0
            rw [h2, ContinuousLinearMap.comp_zero]
            exact ContinuousLinearMap.zero_comp _
          rw [p1buc6_ne ha.1 hb, e2, e3, smul_zero, smul_zero, add_zero,
            ContinuousLinearMap.comp_zero]
      rw [e1]
      refine (p1htZ_of_const (X := sphere3) (c₀ := T.c (Sum.inl (pt 2))) ?_ _).symm
      have h3 : z = -pt 2 ∨ ‖nodeSa_c a‖ / ρ < ‖nodeU_chart z‖ := Or.inr hm
      filter_upwards [(p1hf_isOpen_far _).mem_nhds h3,
        (p1hf_isOpen_disc ρ).mem_nhds ⟨hz, hzρ⟩] with b hb hb'
      exact p1hfC_mid hT hρ hb'.1 (hb.resolve_left hb'.1).le hb'.2.le
    · -- the second sphere
      set w := t4kI a z with hw
      have hIw : t4kI a w = z := t4kI_invol ha z
      have hb : zyB a (t4kI a w) = 0 := by
        rw [hIw, zyB, t4kG_of hz]
        exact nodeSec_b_eq_zero isCutoff_stdCutoff ((not_lt.1 hm).trans (p1hf_c_div_le hρ))
      have hG := p1buc6_mfar' (W := W) ha.2 (hW w) (Or.inr hb)
      rw [p1buc6_Mm1 ha.1, hIw] at hG
      have hH := p1buc6_far' (W := W) (Φ := p1hzZW T W) ha.2 (hW w) (Or.inr hb)
      rw [p1buc6_Mf1 ha.1] at hH
      have h1 : p1bucPf a W (p1hzZW T W) z =
          (zwPull (t4kI a) (p1bucPf a W (p1hzZW T W)) w).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z : E2 →L[ℝ] E2) :=
        (congrFun (zwPull_I_I ha _) z).symm
      have h0 : p1hzZW T W (Sum.inr w) =
          p1htZ sphere3 (fun b : S2 => T.c (Sum.inr b)) w (W (Sum.inr w)) :=
        p1htZ_side T.c false w _
      rw [h1, hH, hG, h0]
      have h2 : p1htZ sphere3 (p1hfC T a) z (W (Sum.inr w)) =
          p1htZ sphere3 ((fun b : S2 => T.c (Sum.inr b)) ∘ (t4kI a)) z (W (Sum.inr w)) := by
        refine p1htZ_congr (X := sphere3) ?_ _
        filter_upwards [(p1hf_isOpen_disc ρ).mem_nhds ⟨hz, hzρ⟩] with b hb
        rw [p1hfC_ghost hT hb.1 hb.2.le]
        exact congrArg (fun q : S2 => T.c (Sum.inr q)) (p1ht_I_theta ha hb.1).symm
      rw [h2]
      exact (p1htZ_comp (X := sphere3) (Y := sphere3) (Θ := (t4kI a : S2 → S2))
        (p1hf_smooth_inr T _) ((t4kI a).mdifferentiable (by simp) z)
        (zr_t4kN_holo _ _ _ _ a z) _).symm

end Node

/-! ## 2. The three types -/

section Types

variable {A : P1hdTw chain3.X} {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y))

/-- `z_A(·, exp_{u₀}(η))` on the chain. -/
def p1hzZU (A : P1hdTw chain3.X) (η : Section E2 chain3.X) : Form E2 chain3.X := fun y =>
  p1htZ chain3.X A.c y (p1byU η y)

include hη in
/-- `Γ s_A = z_A(·, exp_{u₀}(η))`. -/
lemma p1hz_L_S : p1bucL η (p1hzS A η) = p1hzZU A η := by
  refine funext fun y => ContinuousLinearMap.ext fun v => ?_
  exact congrArg (fun T : E2 →L[ℝ] E2 => T (p1hzZU A η y v)) (p1byLg_Li hη y)

lemma p1hzZU_cmp (v : Fin (chain3.k + 1)) (z : S2) :
    p1byCmp v (p1hzZU A η) z = p1htZ sphere3 (p1hhCmp A v) z (p1cgCmp (p1byU η) v z) :=
  p1hzZ_cmp A.c v z _

/-- The pair at the first node. -/
lemma p1hz_pull0 : p1byPull0 (p1hzZU A η) = p1hzZW (p1hhT1 A) (p1cgW1 (p1byU η)) := by
  funext x
  rcases x with z | z
  · exact (p1hzZU_cmp 0 z).trans (p1htZ_side (p1hhT1 A).c true z _).symm
  · exact (p1hzZU_cmp 1 z).trans (p1htZ_side (p1hhT1 A).c false z _).symm

/-- The pair at the second node. -/
lemma p1hz_pull1 : p1byPull1 (p1hzZU A η) = p1hzZW (p1hhT2 A) (p1cgW2 (p1byU η)) := by
  funext x
  rcases x with z | z
  · refine Eq.trans ?_ (p1htZ_side (p1hhT2 A).c true z _).symm
    have e : (gwIso_R z : S2) = rotS ntFlip z := p1cg_R_eq_flip z
    have ec : (p1hhT2 A).c ∘ t4kkι true = p1hhCmp A 1 ∘ gwIso_R := funext fun y => by
      change p1hhCmp A 1 (rotS ntFlip y) = p1hhCmp A 1 (gwIso_R y)
      rw [p1cg_R_eq_flip]
    have h := p1htZ_comp (X := sphere3) (Y := sphere3) (Θ := (gwIso_R : S2 → S2)) (y := z)
      (p1hhCmp_smooth A 1 (gwIso_R z)) (gwIso_R.contMDiff.mdifferentiableAt (by simp))
      (gwIso_R_holo _) (p1cgCmp (p1byU η) 1 (rotS ntFlip z))
    refine Eq.trans ?_ (h.symm.trans (congrArg (fun c : S2 → p1Conf3 =>
      p1htZ sphere3 c z (p1cgCmp (p1byU η) 1 (rotS ntFlip z))) ec.symm))
    refine congrArg (fun T : E2 →L[ℝ] E2 => T.comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2)) ?_
    refine (p1hzZU_cmp 1 (gwIso_R z)).trans ?_
    rw [e]
  · exact (p1hzZU_cmp 2 z).trans (p1htZ_side (p1hhT2 A).c false z _).symm

variable {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) {ρ : ℝ} (hA : P1hhFlat A ρ)
  (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ)

lemma p1hz_src1 (w : S2) : p1cgW1 (p1byU η) (Sum.inr w) ∈ (φp).source :=
  p1by_src_ghost η (by decide) w

lemma p1hz_src2 (w : S2) : p1cgW2 (p1byU η) (Sum.inr w) ∈ (φp).source :=
  p1by_src_ghost η (by decide) w

include ha₁ hA hρ₁ in
/-- The pull-back of the glued form at the first node. -/
lemma p1hz_S2_pull (y : S2) : zwPull (p1byS2 a₁) (p1bucPf a₁ (p1cgW1 (p1byU η))
    (p1hzZW (p1hhT1 A) (p1cgW1 (p1byU η)))) y =
      p1htZ twoSpheres (p1hhC10 A a₁) (Sum.inl y)
        (p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl y)) := by
  refine Eq.trans ?_ (p1htZ_side (p1hhC10 A a₁) true y _).symm
  have h := p1htZ_comp (X := sphere3) (Y := sphere3) (Θ := (p1byS2 a₁ : S2 → S2)) (y := y)
    (p1hfC_smooth hA.fst hρ₁ (p1byS2 a₁ y)) ((p1byS2 a₁).contMDiff.mdifferentiableAt (by simp))
    (sdlJ_scale_holo _ _) (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)) (p1byS2 a₁ y))
  refine Eq.trans ?_ h.symm
  exact congrArg (fun T : E2 →L[ℝ] E2 => T.comp
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1byS2 a₁) y : E2 →L[ℝ] E2))
    (p1hz_Pf_Z ha₁ hA.fst hρ₁ p1hz_src1 (p1byS2 a₁ y))

include ha₁ hA hρ₁ in
/-- **`H s_A = z_{A_a}(·, G)` over `(a₁, 0)`.** -/
theorem p1hz_H10 : p1byH10 hη ha₁ (p1hzS A η) = fun x : twoSpheres.S =>
    p1htZ twoSpheres (p1hhC10 A a₁) x (p1cgGl10 (p1byU η) stdCutoff a₁ x) := by
  rw [p1buc8_H10 hη ha₁, p1hz_L_S hη]
  funext x
  rcases x with y | w
  · refine Eq.trans ?_ (p1hz_S2_pull ha₁ hA hρ₁ y)
    change zwPull (p1byS2 a₁) (p1bucPf a₁ (p1cgW1 (p1byU η)) (p1byPull0 (p1hzZU A η))) y = _
    rw [p1hz_pull0]
  · exact (p1hzZU_cmp 2 w).trans (p1htZ_side (p1hhC10 A a₁) false w _).symm

include ha₂ hA hρ₂ in
/-- **`H s_A = z_{A_a}(·, G)` over `(0, a₂)`.** -/
theorem p1hz_H01 : p1byH01 hη ha₂ (p1hzS A η) = fun x : twoSpheres.S =>
    p1htZ twoSpheres (p1hhC01 A a₂) x (p1cgGl01 (p1byU η) stdCutoff a₂ x) := by
  rw [p1buc8_H01 hη ha₂, p1hz_L_S hη]
  funext x
  rcases x with y | y
  · exact (p1hzZU_cmp 0 y).trans (p1htZ_side (p1hhC01 A a₂) true y _).symm
  · refine Eq.trans ?_ (p1htZ_side (p1hhC01 A a₂) false y _).symm
    have h := p1htZ_comp (X := sphere3) (Y := sphere3) (Θ := (gwIso_R : S2 → S2)) (y := y)
      (p1hfC_smooth hA.snd hρ₂ (gwIso_R y)) (gwIso_R.contMDiff.mdifferentiableAt (by simp))
      (gwIso_R_holo _) (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) (gwIso_R y))
    refine Eq.trans ?_ h.symm
    refine congrArg (fun T : E2 →L[ℝ] E2 => T.comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y : E2 →L[ℝ] E2)) ?_
    change p1bucPf a₂ (p1cgW2 (p1byU η)) (p1byPull1 (p1hzZU A η)) (gwIso_R y) = _
    rw [p1hz_pull1]
    exact p1hz_Pf_Z ha₂ hA.snd hρ₂ p1hz_src2 (gwIso_R y)

include ha₁ ha₂ hA hρ₁ hρ₂ in
/-- **`H s_A = z_{A_a}(·, G)` over `(a₁, a₂)`.** -/
theorem p1hz_H11 (hc : ‖nodeSa_c a₁‖ ≤ 1) : p1byH11 hη ha₁ ha₂ (p1hzS A η) = fun y : S2 =>
    p1htZ sphere3 (p1hhC11 A a₁ a₂) y (p1cgGl11 (p1byU η) stdCutoff a₁ a₂ y) := by
  rw [p1buc8_H11 hη ha₁ ha₂, p1hz_L_S hη]
  have e : p1bucGf a₁ (p1byU η) (p1hzZU A η) =
      p1hzZW (p1hhT10 hA hρ₁) (p1cgGl10 (p1byU η) stdCutoff a₁) := by
    rw [← p1hz_L_S hη, ← p1buc8_H10 hη ha₁, p1hz_H10 hη ha₁ hA hρ₁]
    rfl
  funext y
  change p1bucPf a₂ (p1cgGl10 (p1byU η) stdCutoff a₁) (p1bucGf a₁ (p1byU η) (p1hzZU A η)) y = _
  rw [e, p1hhC11_eq hA hρ₁]
  have hW : ∀ w : S2, p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inr w) ∈ (φp).source := fun w =>
    p1by_src_ghost η (by decide) w
  exact p1hz_Pf_Z ha₂ (p1hh_flat10 hA hρ₁ hc) hρ₂ hW y

end Types

/-! ## 3. The representatives -/

section Rep

/-- **`B (H s_A)` is represented by the value of `p1hzOp`** at a point representing `η`, when the
necks are longer than the part on which `A` varies. -/
theorem p1hz_BZ_rep {C : NTChart chain3 ntCentre3} (h1 : ∀ o, C.A.s0 o = 1) {A : P1hdTw chain3.X}
    {s₁ : ℝ} (hA : P1hhFlat A (p1hfRho s₁)) {a : Fin chain3.k → ℂ} (hs : ‖a‖ < ntSpA1 C)
    (hh : ∀ j, ‖a j‖ < 1 / 2) (hR : ∀ j, a j ≠ 0 → s₁ + 1 ≤ glLength (a j) / 2)
    {m : ℕ} {X : NodalSurface m} {G : X.S → S2} {s : (ntFib C) 0} (Q : P1byGl C a X G s)
    {η : Section E2 chain3.X} {x : (ntEuSc C) 0}
    (hx : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (Q.B (Q.H (p1hzS A η))) (p1hzOp A C h1 x).1 :=
  p1by_BH_rep h1 hs hh Q (p1hzOp_rho C h1 hA a hR x) (p1hzOp_rep A C h1 hx)

end Rep

end GWMemoir
