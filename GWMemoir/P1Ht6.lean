import GWMemoir.P1Ht5
import GWMemoir.P1BunX10
import GWMemoir.P1BunZ12

/-!
# The twist term along the glued maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), (4.2) (p. 102) and (4.17)–(4.18) (p. 116), for the charts at a twisted nodal centre.

Over `a ≠ 0` the map of the object is `y ↦ M_{C_a(y)}(G(y))`, `G` the glued map and `C_a` the
glued twist, so `∂̄` of it is `dM (∂̄G + z_{C_a}(y, G(y)))`.

* `p1htZ_comp`: `z_{A ∘ Θ}(y, q) = z_A(Θ y, q) ∘ dΘ(y)` for a holomorphic `Θ`;
* **`p1ht_H_S`**: if the neck is thinner than the discs on which `A` is constant, the transport `H`
  along `G` carries `s_A` to `z_{C_a}(·, G(·))`;
* **`p1ht_BZ_rep`**: hence `B (z_{C_a}(·, G))` is represented by the value of `p1htOp C A`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff)

/-! ## 1. Naturality of the term -/

section Nat

variable {m m' : ℕ} {X : NodalSurface m} {Y : NodalSurface m'}

/-- The derivative of the twist after a change of the domain. -/
lemma p1htD_comp {c : Y.S → p1Conf3} {Θ : X.S → Y.S} {y : X.S}
    (hc : ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ c (Θ y)) (hΘ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y)
    (q : S2) : p1htD (X := X) (c ∘ Θ) y q =
      (p1htD (X := Y) c (Θ y) q).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y) := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun b => p1MobInv (c (Θ y)) (p1Mob (c b) q)) (Θ y) :=
    p1hd_mobInv_smoothAt contMDiffAt_const (p1hd_mob_smoothAt hc contMDiffAt_const)
  exact mfderiv_comp (I' := 𝓘(ℝ, E2)) y (h1.mdifferentiableAt (by simp)) hΘ

/-- **`z_{A ∘ Θ}(y, q) = z_A(Θ y, q) ∘ dΘ(y)`** for a holomorphic `Θ`. -/
theorem p1htZ_comp {c : Y.S → p1Conf3} {Θ : X.S → Y.S} {y : X.S}
    (hc : ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ c (Θ y)) (hΘ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y)
    (hj : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y : E2 →L[ℝ] E2).comp (X.j.J y) =
      (Y.j.J (Θ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y : E2 →L[ℝ] E2)) (q : S2) :
    p1htZ X (c ∘ Θ) y q =
      (p1htZ Y c (Θ y) q).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y : E2 →L[ℝ] E2) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have e := congrArg (fun T : E2 →L[ℝ] E2 => T v) hj
  have e1 : ∀ w, p1htD (X := X) (c ∘ Θ) y q w =
      p1htD (X := Y) c (Θ y) q ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y : E2 →L[ℝ] E2) w) := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (p1htD_comp hc hΘ q)
  change (1 / 2 : ℝ) • (p1htD (X := X) (c ∘ Θ) y q v +
    jStd.J q (p1htD (X := X) (c ∘ Θ) y q (X.j.J y v))) = (1 / 2 : ℝ) • (_ + jStd.J q (_))
  rw [e1, e1]
  exact congrArg (fun r : E2 => (1 / 2 : ℝ) • (p1htD (X := Y) c (Θ y) q
    ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y : E2 →L[ℝ] E2) v) + jStd.J q (p1htD (X := Y) c (Θ y) q r))) e

/-- The term depends on the family near the point only. -/
lemma p1htZ_congr {c c' : X.S → p1Conf3} {y : X.S} (h : c =ᶠ[𝓝 y] c') (q : S2) :
    p1htZ X c y q = p1htZ X c' y q := by
  have e : p1htD c y q = p1htD c' y q := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    have h0 := h.self_of_nhds
    filter_upwards [h] with b hb
    rw [hb, h0]
  rw [p1htZ, p1htZ, e]

end Nat

/-! ## 2. The transport of the term -/

section Glue

/-- `I_a = Θ_a` off `-e₂`. -/
lemma p1ht_I_theta {a : ℂ} (ha : a ∈ t4kΛ) {y : S2} (hy : y ≠ -pt 2) :
    t4kI a y = p1cgTheta a y := by
  by_cases h0 : nodeU_chart y = 0
  · have e : y = pt 2 := by
      rw [← nodeSa_chi_symm_chi hy, h0, nodeSa_chi_symm_zero]
    rw [e, p1cgTheta_pt2]
    exact t4kI_pt2 ha
  · rw [t4kI_of ha hy h0, p1cgTheta_of a hy h0]

variable {a : ℂ} (ha : a ∈ t4kΛ) {A : P1hdTw twoSpheres} {ρ : ℝ} (hA : P1hfFlat A ρ)
  (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ) (η : Section E2 twoSpheres)

include hA in
/-- The term vanishes on the first sphere at the points of the disc. -/
lemma p1ht_S_inl_zero {z : S2} (hz : z ≠ -pt 2) (h : ‖nodeU_chart z‖ < ρ) :
    p1htS (X := twoSpheres) p1NLoc A.c p1NFold η (Sum.inl z) = 0 := by
  refine p1htS_of_const (X := twoSpheres) p1NLoc p1NFold η (c₀ := A.c (Sum.inl (pt 2))) ?_
  have h1 : ∀ᶠ b in 𝓝 z, A.c (Sum.inl b) = A.c (Sum.inl (pt 2)) := by
    filter_upwards [(p1hf_isOpen_disc ρ).mem_nhds ⟨hz, h⟩] with b hb
    exact hA.main b hb.1 hb.2.le
  have h2 : map (Sum.inl : S2 → S2 ⊕ S2) (𝓝 z) = 𝓝 (Sum.inl z) :=
    Topology.IsOpenEmbedding.inl.map_nhds_eq z
  exact h2 ▸ h1

include hA in
/-- The term vanishes on the second sphere at the points of the disc. -/
lemma p1ht_S_inr_zero {z : S2} (hz : z ≠ -pt 2) (h : ‖nodeU_chart z‖ < ρ) :
    p1htS (X := twoSpheres) p1NLoc A.c p1NFold η (Sum.inr z) = 0 := by
  refine p1htS_of_const (X := twoSpheres) p1NLoc p1NFold η (c₀ := A.c (Sum.inl (pt 2))) ?_
  have h1 : ∀ᶠ b in 𝓝 z, A.c (Sum.inr b) = A.c (Sum.inl (pt 2)) := by
    filter_upwards [(p1hf_isOpen_disc ρ).mem_nhds ⟨hz, h⟩] with b hb
    exact hA.ghost b hb.1 hb.2.le
  have h2 : map (Sum.inr : S2 → S2 ⊕ S2) (𝓝 z) = 𝓝 (Sum.inr z) :=
    Topology.IsOpenEmbedding.inr.map_nhds_eq z
  exact h2 ▸ h1

/-- `M(z) s_A(z) = z_A(z, ex(z, η z))` on the first sphere. -/
lemma p1ht_M_S (z : S2) : (p1bu1M η z).comp
    (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η (Sum.inl z)) =
      p1htZ sphere3 (fun b : S2 => A.c (Sum.inl b)) z (p1NPre p1NLoc η (Sum.inl z)) := by
  have hU := p1bu1_hU η z
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : ∀ x, p1bu1M η z (Ring.inverse (p1bu1M η z) x) = x := fun x =>
    congrArg (fun T : E2 →L[ℝ] E2 => T x) (Ring.mul_inverse_cancel _ hU)
  have h2 : p1htZ twoSpheres A.c (Sum.inl z) (p1NPre p1NLoc η (Sum.inl z)) =
      p1htZ sphere3 (fun b : S2 => A.c (Sum.inl b)) z (p1NPre p1NLoc η (Sum.inl z)) :=
    p1htZ_side A.c true z _
  exact (h1 _).trans (congrArg (fun T : E2 →L[ℝ] E2 => T v) h2)

/-- `K(w) s_A(w) = z_A(w, ex(e₂, η w))` on the second sphere. -/
lemma p1ht_K_S (w : S2) : (p1bxKM η w).comp
    (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η (Sum.inr w)) =
      p1htZ sphere3 (fun b : S2 => A.c (Sum.inr b)) w (p1NPre p1NLoc η (Sum.inr w)) := by
  have hs : (pt 2 : S2) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := mem_extChartAt_source _
  have h2 : (1 / 2 : ℝ) ≤ p1nsHt (pt 2) := by rw [p1nsHt_pt2]; norm_num
  have e : p1NLoc.transport jStd (pt 2 : S2) (η (Sum.inr w)) = p1bxKM η w := by
    refine (nt_transport_chart (L := p1NLoc) (Eventually.of_forall fun v =>
      ⟨hs, p1NLoc_chart hs (p1ns_cen_eq h2) v⟩)).trans ?_
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg (p1bxKM η w) (tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2))
      (z := (pt 2 : S2)) (mem_extChartAt_source _))
  have hU : IsUnit (p1NLoc.transport jStd (pt 2 : S2) (η (Sum.inr w))) :=
    p1bu1_isUnit_NLoc (pt 2) (η (Sum.inr w))
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : ∀ x, p1bxKM η w (Ring.inverse (p1NLoc.transport jStd (pt 2 : S2)
      (η (Sum.inr w))) x) = x := fun x => by
    rw [← e]
    exact congrArg (fun T : E2 →L[ℝ] E2 => T x) (Ring.mul_inverse_cancel _ hU)
  have h3 : p1htZ twoSpheres A.c (Sum.inr w) (p1NPre p1NLoc η (Sum.inr w)) =
      p1htZ sphere3 (fun b : S2 => A.c (Sum.inr b)) w (p1NPre p1NLoc η (Sum.inr w)) :=
    p1htZ_side A.c false w _
  exact (h1 _).trans (congrArg (fun T : E2 →L[ℝ] E2 => T v) h3)

local notation "TN" => p1bu1TrN ha η (p1bu1_hU η)

include hA hρ in
/-- **`H s_A = z_{C_a}(·, G(·))`**: the transport of the twist term along the glued map. -/
theorem p1ht_H_S (z : S2) : (TN).H (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η) z =
    p1htZ sphere3 (p1hfC A a) z (p1bu1G a η z) := by
  have hc0 : 0 < ‖nodeSa_c a‖ := norm_pos_iff.2 (nodeSa_c_ne_zero a)
  by_cases hf : z = -pt 2 ∨ ρ ≤ ‖nodeU_chart z‖
  · -- the main side
    have hf' : z = -pt 2 ∨ ‖nodeSa_c a‖ / ρ < ‖nodeU_chart z‖ :=
      hf.imp id fun h => (p1hf_c_div_lt hρ).trans_le h
    have hb : zyB a z = 1 := by
      by_cases h2 : z = -pt 2
      · rw [h2]; exact t4kG_neg _
      · exact (p1bz11_far ha (Or.inr ⟨h2, hρ.trans (hf.resolve_left h2)⟩)).1
    have hG : p1bu1G a η z = p1NPre p1NLoc η (Sum.inl z) := p1bx10_G_one η hb
    rw [p1bx10_H_one ha η hb, p1ht_M_S, hG]
    refine (p1htZ_congr (X := sphere3) ?_ _).symm
    filter_upwards [(p1hf_isOpen_far _).mem_nhds hf'] with b hb'
    exact p1hfC_main hA hρ (hb'.imp id le_of_lt)
  · have hz : z ≠ -pt 2 := fun e => hf (Or.inl e)
    have hzρ : ‖nodeU_chart z‖ < ρ := not_le.1 fun e => hf (Or.inr e)
    by_cases hm : ‖nodeSa_c a‖ / ρ < ‖nodeU_chart z‖
    · -- the middle of the neck: both sides vanish
      have h0 : nodeU_chart z ≠ 0 :=
        norm_pos_iff.1 ((div_pos hc0 hA.pos).trans hm)
      have hI : t4kI a z = p1cgTheta a z := p1ht_I_theta ha hz
      have h1 := p1ht_S_inl_zero hA η hz hzρ
      have h2 : p1htS (X := twoSpheres) p1NLoc A.c p1NFold η (Sum.inr (t4kI a z)) = 0 := by
        rw [hI]
        refine p1ht_S_inr_zero hA η (p1hf_theta_ne h0 hz) ?_
        rw [p1hf_norm_theta h0 hz, div_lt_iff₀ (norm_pos_iff.2 h0)]
        rwa [div_lt_iff₀ hA.pos, mul_comm] at hm
      have e1 : (TN).H (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η) z = 0 := by
        refine ContinuousLinearMap.ext fun v => (p1bz12_H_apply (TN) _ z v).trans ?_
        rw [h1, h2]
        have h3 : ∀ w : E2, (0 : E2 →L[ℝ] E2) w = 0 := fun _ => rfl
        simp only [h3, map_zero, smul_zero]
        exact (zero_add _).trans ((congrArg (fun r : E2 => (TN).χ z • (TN).K z r)
          ((congrArg (fun r : E2 => (0 : E2) + (1 - zyB a z) • r) rfl).trans
            ((zero_add _).trans (smul_zero (1 - zyB a z))))).trans (by simp))
      rw [e1]
      refine (p1htZ_of_const (X := sphere3) (c₀ := A.c (Sum.inl (pt 2))) ?_ _).symm
      have h3 : z = -pt 2 ∨ ‖nodeSa_c a‖ / ρ < ‖nodeU_chart z‖ := Or.inr hm
      filter_upwards [(p1hf_isOpen_far _).mem_nhds h3,
        (p1hf_isOpen_disc ρ).mem_nhds ⟨hz, hzρ⟩] with b hb hb'
      exact p1hfC_mid hA hρ hb'.1 (hb.resolve_left hb'.1).le hb'.2.le
    · -- the ghost side
      set w := t4kI a z with hw
      have hIw : t4kI a w = z := t4kI_invol ha z
      have hb : zyB a (t4kI a w) = 0 := by
        rw [hIw, zyB, t4kG_of hz]
        exact nodeSec_b_eq_zero isCutoff_stdCutoff ((not_lt.1 hm).trans (p1hf_c_div_le hρ))
      have hG : p1bu1G a η z = p1NPre p1NLoc η (Sum.inr w) := by
        have h := p1bx10_G_zero ha η hb
        rwa [hIw] at h
      have hH := p1bx10_H_zero ha η hb (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η)
      rw [p1ht_K_S] at hH
      have h1 : (TN).H (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η) z =
          (zwPull (t4kI a) ((TN).H (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η)) w).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z : E2 →L[ℝ] E2) :=
        (congrFun (zwPull_I_I ha _) z).symm
      rw [h1, hH, hG]
      have h2 : p1htZ sphere3 (p1hfC A a) z (p1NPre p1NLoc η (Sum.inr w)) =
          p1htZ sphere3 ((fun b : S2 => A.c (Sum.inr b)) ∘ (t4kI a)) z
            (p1NPre p1NLoc η (Sum.inr w)) := by
        refine p1htZ_congr (X := sphere3) ?_ _
        filter_upwards [(p1hf_isOpen_disc ρ).mem_nhds ⟨hz, hzρ⟩] with b hb
        rw [p1hfC_ghost hA hb.1 hb.2.le]
        exact congrArg (fun q : S2 => A.c (Sum.inr q)) (p1ht_I_theta ha hb.1).symm
      rw [h2]
      exact (p1htZ_comp (X := sphere3) (Y := sphere3) (Θ := (t4kI a : S2 → S2))
        (p1hf_smooth_inr A _) ((t4kI a).mdifferentiable (by simp) z)
        (zr_t4kN_holo _ _ _ _ a z) _).symm

/-- `B (g + g') = B g + B g'`. -/
lemma p1ht_B_add (T : P1Bu1Tr E2 a) (g g' : Form E2 sphere3) (x : twoSpheres.S) :
    T.B (fun z => g z + g' z) x = T.B g x + T.B g' x := by
  rcases x with z | w
  · by_cases h : T.χ z = 1
    · rw [T.B_inl_of_eq h, T.B_inl_of_eq h, T.B_inl_of_eq h, ContinuousLinearMap.comp_add, smul_add,
        ContinuousLinearMap.comp_add]
    · rw [T.B_inl_of_ne h, T.B_inl_of_ne h, T.B_inl_of_ne h, ContinuousLinearMap.comp_add]
  · refine (T.B_inr _ w).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (T.B_inr g w) (T.B_inr g' w)).symm
    refine (p1bu1Cut_inr a _ w).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (p1bu1Cut_inr a _ w) (p1bu1Cut_inr a _ w)).symm
    refine ContinuousLinearMap.ext fun v => ?_
    set y : S2 := t4kI a w
    set r : E2 := (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w : E2 →L[ℝ] E2) v
    change Neck.F4 (zyB a y) • T.Ki y (g y r + g' y r) =
      Neck.F4 (zyB a y) • T.Ki y (g y r) + Neck.F4 (zyB a y) • T.Ki y (g' y r)
    rw [map_add, smul_add]

variable {s₁ : ℝ}

/-- **`B (z_{C_a}(·, G(·)))` is represented by the value of `p1htOp C A`** at a point representing
`η`, when the neck is longer than the part on which `A` varies. -/
theorem p1ht_BZ_rep (C : NTChart sphTree2 ntCentre2) (h1 : ∀ o, C.A.s0 o = 1)
    (hs : ‖a‖ < ntSpA1 C) {A : P1hdTw twoSpheres} (hA : P1hfFlat A (p1hfRho s₁))
    (hR : s₁ + 1 ≤ glLength a / 2) {x : (ntEuSc C) 0}
    (hx : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (η : Section E2 sphTree2.X) x.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      ((TN).B (fun z : S2 => p1htZ sphere3 (p1hfC A a) z (p1bu1G a η z)) : Form E2 sphTree2.X)
      (p1htOp C A x).1 := by
  have h := p1bz11_BH_rep ha η (p1bu1_hU η) C h1 hs
    (F := p1htS (X := twoSpheres) p1NLoc A.c p1NFold η) (w := p1htOp C A x) (p1htOp_rep C A hx)
  rw [p1htOp_rho C hA (fun _ => a) (fun _ _ => hR) x] at h
  have e : (TN).H (p1htS (X := twoSpheres) p1NLoc A.c p1NFold η) =
      fun z : S2 => p1htZ sphere3 (p1hfC A a) z (p1bu1G a η z) :=
    funext fun z : S2 => p1ht_H_S ha hA (p1hf_thin hR) η z
  rwa [e] at h

end Glue

end GWMemoir
