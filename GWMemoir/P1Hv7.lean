import GWMemoir.P1Hv6
import GWMemoir.P1Hv2
import GWMemoir.P1Hw2
import GWMemoir.P1Hu6
import GWMemoir.P1Hu5
import GWMemoir.P1CSmInv10

/-!
# The twisted charts on the chain at glued points: the twist as a family, and the parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 69–75), for genus `0`, three marked points and `Q = S²`.

At `a₁, a₂ ≠ 0` the object of a twisted chart on the chain `A – B – C` has, on the sphere with the
marked points `e₀, e₁, e₂`, the map `y ↦ M_{C₁₁(Θ(a₂) y)}(T(y))`, where `Θ(a₂)` is the Möbius map
from this sphere to the glued sphere, `C₁₁` the glued twist (`p1hhC11`) and `T` the glued map of
the chart without twist.

* `p1hv7_cut`: the cut of a smooth family of twists is smooth in the family parameter, the gluing
  parameter and the point;
* `p1hv7B A τ (a₁, a₂) y = C₁₁(Θ(a₂) y)`, `p1hv7Bi` its inverse; **`p1hv7_tw`**, **`p1hv7_twInv`**:
  smooth families in the sense of `P1hkTw`;
* `p1hv7Tx`: the glued map of the twisted chart; **`p1hv7_Tx_eq`**, **`p1hv7_rep`**;
* `p1hv7_val`, **`p1hv7_inj`**: the values and the derivatives at the two slice points;
* **`p1hv7_param`**: the parameters `(a₁, a₂)` as an sc-smooth function on the smooth charts, with
  uniqueness near the base point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The cut of a family of twists -/

section Cut

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {T : Q → P1hdTw twoSpheres}
  {Λ : Set Q} {ρ : ℝ}

/-- **The cut of a smooth family of twists is smooth** in the parameter of the family, the gluing
parameter `a ≠ 0` and the point. -/
theorem p1hv7_cut (hT : P1hwTw T Λ ρ) {κ : Q} (hκ : κ ∈ Λ) {a : ℂ} (ha : a ≠ 0)
    (hσ : ∀ᶠ b in 𝓝 a, Real.exp (-Real.pi * glLength b) ≤ ρ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, Q × ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : (Q × ℂ) × S2 => p1hfC (T q.1.1) q.1.2 q.2) ((κ, a), y) := by
  have hfst : ContinuousAt (fun q : (Q × ℂ) × S2 => q.1.1) ((κ, a), y) :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hmid : ContinuousAt (fun q : (Q × ℂ) × S2 => q.1.2) ((κ, a), y) :=
    (continuous_snd.comp continuous_fst).continuousAt
  have hsnd : ContinuousAt (fun q : (Q × ℂ) × S2 => q.2) ((κ, a), y) := continuousAt_snd
  have m1 : ContMDiffAt (𝓘(ℝ, Q × ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, Q) ∞
      (fun q : (Q × ℂ) × S2 => q.1.1) ((κ, a), y) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, Q × ℂ)) (g := fun q : Q × ℂ => q.1)
      (f := fun q : (Q × ℂ) × S2 => q.1) ((κ, a), y) contDiff_fst.contMDiff.contMDiffAt
      contMDiffAt_fst
  have m2 : ContMDiffAt (𝓘(ℝ, Q × ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Q × ℂ) × S2 => q.1.2) ((κ, a), y) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, Q × ℂ)) (g := fun q : Q × ℂ => q.2)
      (f := fun q : (Q × ℂ) × S2 => q.1) ((κ, a), y) contDiff_snd.contMDiff.contMDiffAt
      contMDiffAt_fst
  have hΛ : ∀ᶠ q : (Q × ℂ) × S2 in 𝓝 ((κ, a), y), q.1.1 ∈ Λ :=
    hfst.eventually (hT.isOpen.mem_nhds hκ)
  have hL : ∀ᶠ q : (Q × ℂ) × S2 in 𝓝 ((κ, a), y), Real.exp (-Real.pi * glLength q.1.2) ≤ ρ :=
    hmid.eventually hσ
  have hρa := hσ.self_of_nhds
  by_cases h : y = -pt 2 ∨ ‖nodeSa_c a‖ / ρ < ‖nodeU_chart y‖
  · -- the first sphere
    obtain ⟨k, hk1, hk2⟩ : ∃ k, ‖nodeSa_c a‖ / ρ < k ∧ (y = -pt 2 ∨ k < ‖nodeU_chart y‖) := by
      rcases h with h | h
      · exact ⟨‖nodeSa_c a‖ / ρ + 1, by linarith, Or.inl h⟩
      · obtain ⟨k, h1, h2⟩ := exists_between h
        exact ⟨k, h1, Or.inr h2⟩
    have hcc : ContinuousAt (fun q : (Q × ℂ) × S2 => ‖nodeSa_c q.1.2‖ / ρ) ((κ, a), y) :=
      ContinuousAt.comp (g := fun b : ℂ => ‖nodeSa_c b‖ / ρ) (f := fun q : (Q × ℂ) × S2 => q.1.2)
        ((p1cs_contDiffAt_c ha).continuousAt.norm.div_const ρ) hmid
    have h1 : ContMDiffAt (𝓘(ℝ, Q × ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
        (fun q : (Q × ℂ) × S2 => (T q.1.1).c (Sum.inl q.2 : S22)) ((κ, a), y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod 𝓘(ℝ, E2))
        (g := fun q : Q × S2 => (T q.1).c (Sum.inl q.2 : S22))
        (f := fun q : (Q × ℂ) × S2 => ((q.1.1, q.2) : Q × S2)) ((κ, a), y)
        (hT.main_smooth κ hκ y) (m1.prodMk contMDiffAt_snd)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hΛ, hL, hcc.eventually_lt_const hk1,
      hsnd.preimage_mem_nhds ((p1hf_isOpen_far k).mem_nhds hk2)] with q q0 hq hq1 hq2
    exact p1hfC_main (hT.flat _ q0) hq (hq2.imp id fun h => (hq1.trans h).le)
  · -- the second sphere
    have hy : y ≠ -pt 2 := fun e => h (Or.inl e)
    have h' : ‖nodeU_chart y‖ < ρ :=
      (not_lt.1 fun e => h (Or.inr e)).trans_lt (p1hf_c_div_lt hρa)
    have hK : ContMDiffAt (𝓘(ℝ, Q × ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
        (fun q : (Q × ℂ) × S2 => p1hk7K q.1.2) ((κ, a), y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := p1hk7K) (f := fun q : (Q × ℂ) × S2 => q.1.2)
        ((κ, a), y) (p1hk7K_smooth ha) m2
    have hM := p1hd_mob_smoothAt hK (contMDiffAt_snd (I := 𝓘(ℝ, Q × ℂ)) (J := 𝓘(ℝ, E2)) (n := ∞)
      (p := (((κ, a), y) : (Q × ℂ) × S2)))
    have h1 : ContMDiffAt (𝓘(ℝ, Q × ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
        (fun q : (Q × ℂ) × S2 =>
          (T q.1.1).c (Sum.inr (p1Mob (p1hk7K q.1.2) q.2) : S22)) ((κ, a), y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod 𝓘(ℝ, E2))
        (g := fun q : Q × S2 => (T q.1).c (Sum.inr q.2 : S22))
        (f := fun q : (Q × ℂ) × S2 => ((q.1.1, p1Mob (p1hk7K q.1.2) q.2) : Q × S2)) ((κ, a), y)
        (hT.ghost_smooth κ hκ _) (m1.prodMk hM)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hΛ, hsnd.preimage_mem_nhds ((p1hf_isOpen_disc ρ).mem_nhds ⟨hy, h'⟩)]
      with q q0 hq2
    rw [p1hk7_mobK]
    exact p1hfC_ghost (hT.flat _ q0) hq2.1 (le_of_lt hq2.2)

end Cut

/-! ## 2. The twist as a family -/

section Tw

/-- The twist over `a₁, a₂ ≠ 0`, read on the sphere with the marked points `e₀, e₁, e₂`. -/
def p1hv7B (A : P1hdTw chain3.X) (τ : Equiv.Perm (Fin 3)) (p : ℂ × ℂ) (y : S2) : p1Conf3 :=
  p1hhC11 A p.1 p.2 (p1csTh τ p.2 y)

/-- The inverse twist. -/
def p1hv7Bi (A : P1hdTw chain3.X) (τ : Equiv.Perm (Fin 3)) (p : ℂ × ℂ) (y : S2) : p1Conf3 :=
  p1hdInv (p1hv7B A τ p y)

/-- The parameters `(a₁, a₂)` with `0 < |a₁|, |a₂| < min(σ, 1/2)`. -/
def p1hv7L (σ : ℝ) : Set (ℂ × ℂ) := p1hwL σ ×ˢ p1hwL σ

lemma p1hv7_isOpen_L (σ : ℝ) : IsOpen (p1hv7L σ) := (p1hw_isOpen_L σ).prod (p1hw_isOpen_L σ)

variable {A : P1hdTw chain3.X} {ρ σ : ℝ}

/-- **The twist is a smooth family.** -/
theorem p1hv7_tw (hA : P1hhFlat A ρ) (hρ1 : ρ ≤ 1)
    (hσ : ∀ a : ℂ, a ≠ 0 → ‖a‖ < σ → Real.exp (-Real.pi * glLength a) ≤ ρ)
    (τ : Equiv.Perm (Fin 3)) : P1hkTw (p1hv7B A τ) (p1hv7L σ) where
  isOpen := p1hv7_isOpen_L σ
  smooth p hp y := by
    have m2 : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
        (fun q : (ℂ × ℂ) × S2 => q.1.2) (p, y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℂ)) (g := fun q : ℂ × ℂ => q.2)
        (f := fun q : (ℂ × ℂ) × S2 => q.1) (p, y) contDiff_snd.contMDiff.contMDiffAt
        contMDiffAt_fst
    have hΘ : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun q : (ℂ × ℂ) × S2 => p1csTh τ q.1.2 q.2) (p, y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))
        (g := fun q : ℂ × S2 => p1Mob (p1csW τ q.1) q.2)
        (f := fun q : (ℂ × ℂ) × S2 => ((q.1.2, q.2) : ℂ × S2)) (p, y)
        (contMDiffAt_p1csMobW τ hp.2.1 y) (m2.prodMk contMDiffAt_snd)
    have hc := p1hv7_cut (p1hw_tw10 hA hσ hρ1) hp.1 hp.2.1.1
      (Filter.eventually_of_mem ((p1hw_isOpen_L σ).mem_nhds hp.2) fun b hb => p1hw_thin_L hσ hb)
      (p1csTh τ p.2 y)
    have h1 : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
        (fun q : (ℂ × ℂ) × S2 => p1hfC (p1hwT10 hA q.1.1) q.1.2 (p1csTh τ q.1.2 q.2)) (p, y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, E2))
        (g := fun q : (ℂ × ℂ) × S2 => p1hfC (p1hwT10 hA q.1.1) q.1.2 q.2)
        (f := fun q : (ℂ × ℂ) × S2 => ((q.1, p1csTh τ q.1.2 q.2) : (ℂ × ℂ) × S2)) (p, y) hc
        (contMDiffAt_fst.prodMk hΘ)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually ((p1hv7_isOpen_L σ).mem_nhds hp)] with q hq
    rw [p1hwT10_eq hA (p1hw_thin_L hσ hq.1)]
    rfl

/-- **The inverse twist is a smooth family.** -/
theorem p1hv7_twInv (hA : P1hhFlat A ρ) (hρ1 : ρ ≤ 1)
    (hσ : ∀ a : ℂ, a ≠ 0 → ‖a‖ < σ → Real.exp (-Real.pi * glLength a) ≤ ρ)
    (τ : Equiv.Perm (Fin 3)) : P1hkTw (p1hv7Bi A τ) (p1hv7L σ) where
  isOpen := p1hv7_isOpen_L σ
  smooth p hp y := p1hdInv_smoothAt ((p1hv7_tw hA hρ1 hσ τ).smooth p hp y)

lemma p1hv7_Bi_B (A : P1hdTw chain3.X) (τ : Equiv.Perm (Fin 3)) (p : ℂ × ℂ) (y w : S2) :
    p1Mob (p1hv7Bi A τ p y) (p1Mob (p1hv7B A τ p y) w) = w := by
  rw [p1hv7Bi, p1Mob_p1hdInv, p1MobInv_p1Mob]

lemma p1hv7_B_Bi (A : P1hdTw chain3.X) (τ : Equiv.Perm (Fin 3)) (p : ℂ × ℂ) (y w : S2) :
    p1Mob (p1hv7B A τ p y) (p1Mob (p1hv7Bi A τ p y) w) = w := by
  rw [p1hv7Bi, p1Mob_p1hdInv, p1Mob_p1MobInv]

/-- **Near the slice points the twist is the one of the main sphere** at the point `Θ_C(y)`. -/
theorem p1hv7_B_far (hA : P1hhFlat A ρ) (τ : Equiv.Perm (Fin 3)) {p : ℂ × ℂ} (h₁ : p.1 ∈ t4kΛ)
    (r₁ : Real.exp (-Real.pi * glLength p.1) ≤ ρ)
    (r₂ : Real.exp (-Real.pi * glLength p.2) ≤ ρ) {y : S2}
    (k₁ : p1csTh τ p.2 y = -pt 2 ∨ ρ < ‖nodeU_chart (p1csTh τ p.2 y)‖)
    (k₂ : p1csThm τ p.1 p.2 y = -pt 2 ∨ ρ < ‖nodeU_chart (p1csThm τ p.1 p.2 y)‖) :
    p1hv7B A τ p y = p1hhCmp A 0 (p1csThm τ p.1 p.2 y) := by
  have e : p1cgSc p.1 (p1csTh τ p.2 y) = p1csThm τ p.1 p.2 y := p1cgSc_eq_S h₁ _
  rw [p1hv7B, p1hhC11_main hA r₁ (p1hf_norm_c_lt_one h₁.1 h₁.2).le r₂
    (k₁.imp id fun h => ((p1hf_c_div_lt r₂).trans h).le), p1hhC10_inl, e,
    p1hfC_main hA.fst r₁ (k₂.imp id fun h => ((p1hf_c_div_lt r₁).trans h).le), p1hhT1_inl]

end Tw

/-! ## 3. The glued map of the twisted chart -/

section Tx

variable (C : NTChart chain3 ntCentre3)

/-- **The glued map of the twisted chart** at a point of the ambient space, on the sphere with the
marked points `e₀, e₁, e₂`. -/
def p1hv7Tx (D : P1hhDat) (z : (parDom (ℂ × ℂ) (ntEuSc C)) 0) (y : S2) : S2 :=
  p1Mob (p1hv7B D.A D.lab z.1 y) (p1g49Tx C D.lab p1Std z y)

variable {C} (hL : C.L = p1NLoc) {D : P1hhDat} (h : P1hhOK C D)

include hL in
/-- The glued map of the twisted chart in terms of the glued sections. -/
theorem p1hv7_Tx_eq {z : (parDom (ℂ × ℂ) (ntEuSc C)) 0} (hz : z.1 ∈ t4kΛ ×ˢ t4kΛ) (y : S2) :
    p1hv7Tx C D z y =
      p1hhMap11 D.A stdCutoff z.1.1 z.1.2 (p1hhU C z.2) (p1csTh D.lab z.1.2 y) := by
  rw [p1hv7Tx, p1g51_Tx_eq C D.lab p1Std hL hz y]
  exact congrArg _ (p1Mob_std _)

include hL in
/-- **The object of a point with `a₁, a₂ ≠ 0` of the twisted chart is represented at a smooth
centre** by every point whose blocks represent the section of the glued map. -/
theorem p1hv7_rep (q : p1hhO C isCutoff_stdCutoff D) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0)
    {C' : P1ggCentre} {R : ℝ} {z : p1ggcO C'.W R} (hh : ∀ y, p1hv7Tx C D q.1 y ∈ ncM_hemi (C'.u y))
    (hc : IsContSection (X := sphere3) C'.u (p1g6Eta C'.u (p1hv7Tx C D q.1)))
    (hrr : IsRep (p1g6Eta C'.u (p1hv7Tx C D q.1)) (C'.blk z)) :
    p1ggcRep C' R (p1hhObj h q) z := by
  obtain ⟨d, u⟩ := p1hhObj_dom_u_11 h q h₁ h₂
  refine p1g38_rep_sph (d.trans (p1CDom11F_eq_sph D.lab h₁ (p1hh_half₁ q) h₂ (p1hh_half₂ q))) u
    (p1csW D.lab q.1.1.2) (fun i => ?_)
    (fun y => p1hv7_Tx_eq hL (p1hv6_mem q.2 h₁ h₂) y) hh hc hrr
  rw [← p1cstW_eq_csW D.lab h₁ (p1hh_half₁ q) h₂ (p1hh_half₂ q)]
  exact p1Pt_p1cstWc D.lab _ _ i

include h in
lemma p1hv7_rho : ∃ ρ, P1hhFlat D.A ρ ∧ ρ < 1 ∧
    ∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s → Real.exp (-Real.pi * glLength a) ≤ ρ := by
  obtain ⟨κ, e, ε, H⟩ := h
  refine ⟨_, H.flat, ?_, fun a h0 hs => H.exp_le h0 hs⟩
  have h2 := mul_pos (mul_pos two_pos Real.pi_pos) (add_pos_of_nonneg_of_pos H.len one_pos)
  exact (Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero

/-! ## 4. The slice points -/

lemma p1hv7_chi (l : Fin 2) : ‖nodeU_chart (pt (Fin.castSucc l))‖ = 1 := by
  fin_cases l
  · exact p1hu5_chi_pt (Or.inl rfl)
  · exact p1hu5_chi_pt (Or.inr rfl)

/-- The point `Θ(a₂)(Θ_C⁻¹(e_l))` lies outside the unit disc. -/
lemma p1hv7_far (τ : Equiv.Perm (Fin 3)) {a₁ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (a₂ : ℂ) (l : Fin 2) :
    1 < ‖nodeU_chart (p1csTh τ a₂ (p1csThi τ a₁ a₂ (pt (Fin.castSucc l))))‖ := by
  rw [p1g53_Th_thi, p1cs_S_symm_pt ha₁, nodeSa_chi_chi_symm, norm_div, p1hv7_chi, lt_div_iff₀
    (norm_pos_iff.2 (nodeSa_c_ne_zero a₁)), one_mul]
  exact p1hf_norm_c_lt_one ha₁.1 ha₁.2

variable (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  {x : (parDom (ℂ × ℂ) (ntEuSc C)) 0} (hx : x ∈ p1hhO C isCutoff_stdCutoff D)
  (h₁ : x.1.1 ≠ 0) (h₂ : x.1.2 ≠ 0)

include h hx h₁ h₂ in
/-- **The twist near the slice points.** -/
theorem p1hv7_ev (l : Fin 2) :
    ∀ᶠ y in 𝓝 (p1csThi D.lab x.1.1 x.1.2 (pt (Fin.castSucc l))),
      p1hv7B D.A D.lab x.1 y = p1hhCmp D.A 0 (p1csThm D.lab x.1.1 x.1.2 y) := by
  obtain ⟨ρ, hA, hρ1, hthin⟩ := p1hv7_rho h
  have ha := p1hv6_mem hx h₁ h₂
  have c1 := (continuous_p1csTh D.lab x.1.2).continuousAt
    (x := p1csThi D.lab x.1.1 x.1.2 (pt (Fin.castSucc l)))
  have c2 := (continuous_p1csThm D.lab x.1.1 x.1.2).continuousAt
    (x := p1csThi D.lab x.1.1 x.1.2 (pt (Fin.castSucc l)))
  filter_upwards [c1.preimage_mem_nhds ((p1hf_isOpen_far ρ).mem_nhds
      (Or.inr (hρ1.trans (p1hv7_far D.lab ha.1 x.1.2 l)))),
    c2.preimage_mem_nhds ((p1hf_isOpen_far ρ).mem_nhds
      (Or.inr (by rw [p1csThm_p1csThi, p1hv7_chi]; exact hρ1)))] with y y1 y2
  exact p1hv7_B_far hA D.lab ha.1 (hthin _ h₁ (p1hh_lt₁ ⟨x, hx⟩)) (hthin _ h₂ (p1hh_lt₂ ⟨x, hx⟩))
    y1 y2

include hL hσ hx h₁ h₂ in
/-- The values of the maps without twist at the slice points. -/
theorem p1hv7_val0 (l : Fin 2) : p1g49Tx C D.lab p1Std x
    (p1csThi D.lab x.1.1 x.1.2 (pt (Fin.castSucc l))) = pt (Fin.castSucc l) := by
  obtain ⟨e, he⟩ := hσ
  exact (p1g53_Tx_Ys C D.lab p1Std hL he (p1hv6_mem hx h₁ h₂) l).trans (p1Mob_std _)

include hL h hσ hx h₁ h₂ in
/-- The values of the twisted maps at the slice points. -/
theorem p1hv7_val (l : Fin 2) : p1hv7Tx C D x
    (p1csThi D.lab x.1.1 x.1.2 (pt (Fin.castSucc l))) =
      p1Mob (p1hhCmp D.A 0 (pt (Fin.castSucc l))) (pt (Fin.castSucc l)) := by
  rw [p1hv7Tx, p1hv7_val0 hL hσ hx h₁ h₂ l, (p1hv7_ev h hx h₁ h₂ l).self_of_nhds,
    p1csThm_p1csThi]

include hL h hσ hx h₁ h₂ in
/-- **The twisted glued map has an injective derivative at the slice points.** -/
theorem p1hv7_inj (h1 : ∀ j, C.A.s0 j = 1) (l : Fin 2) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hv7Tx C D x)
      (p1csThi D.lab x.1.1 x.1.2 (pt (Fin.castSucc l)))) := by
  have ha := p1hv6_mem hx h₁ h₂
  have hk : (pt (Fin.castSucc l) : S2) = pt 0 ∨ (pt (Fin.castSucc l) : S2) = pt 1 := by
    fin_cases l
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hk2 : (pt (Fin.castSucc l) : S2) ≠ pt 2 := by
    fin_cases l <;> exact fun h => absurd (pt_injective h) (by decide)
  set Θ := p1g53ThD D.lab ha.1 x.1.2
  have hΘe : (Θ : S2 → S2) = p1csThm D.lab x.1.1 x.1.2 := p1g53ThD_eq D.lab ha.1 x.1.2
  set y₀ := p1csThi D.lab x.1.1 x.1.2 (pt (Fin.castSucc l)) with hy₀
  have hΘ : Θ y₀ = pt (Fin.castSucc l) := by rw [hΘe]; exact p1csThm_p1csThi _ _ _ _
  set U := p1hk1U (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) (p1hhCmp D.A 0)
    (p1ccOA hσ 0 x.2) with hU
  have hev : p1hv7Tx C D x =ᶠ[𝓝 y₀] (U ∘ Θ) := by
    have hc1 : ContinuousAt (fun y => p1nsHt (p1csTh D.lab x.1.2 y)) y₀ :=
      p1g26_continuous_Ht.continuousAt.comp (continuous_p1csTh D.lab x.1.2).continuousAt
    have hc2 : ContinuousAt (fun y => p1nsHt (Θ y)) y₀ :=
      p1g26_continuous_Ht.continuousAt.comp Θ.continuous.continuousAt
    have hlt1 : p1nsHt (p1csTh D.lab x.1.2 y₀) < 1 / 2 := by
      rw [p1g53_Th_thi]
      exact (p1g53_ht_neg ha.1 l).trans_lt (by norm_num)
    have hlt2 : p1nsHt (Θ y₀) < 4 / 5 := by
      rw [hΘ]
      fin_cases l
      · simp [p1nsHt_pt0]
      · simp [p1nsHt_pt1]
    filter_upwards [hc1.preimage_mem_nhds (Iio_mem_nhds hlt1),
      hc2.preimage_mem_nhds (Iio_mem_nhds hlt2), p1hv7_ev h hx h₁ h₂ l] with y hy1 hy2 hy3
    have hy2' : p1nsHt (p1csThm D.lab x.1.1 x.1.2 y) ≤ 4 / 5 := by
      rw [← hΘe]; exact le_of_lt hy2
    rw [p1hv7Tx, hy3, p1g53_Tx_local C D.lab p1Std hL ha hy1 hy2', p1Mob_std]
    change _ = U (Θ y)
    rw [hU, p1hv2_UA, ← p1hv2_U hL, hΘe, p1g52P_eq_cmp]
    rfl
  have hΘd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y₀ := Θ.contMDiff.mdifferentiableAt (by simp)
  have hUd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U (Θ y₀) := by
    rw [hΘ]
    exact p1hk2_mdiff (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) (p1csA1_glueCharts C)
      (p1ciA1_s0 h1) (p1hhCmp_smooth D.A 0) _ hk2
  rw [hev.mfderiv_eq, mfderiv_comp y₀ hUd hΘd]
  have hUi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U (Θ y₀)) := by
    rw [hΘ]
    exact h.nondeg hσ h1 hL (p1hh_norm_lt ⟨x, hx⟩) hk
  exact hUi.comp (p1g26_mfderiv_diffeo_inj Θ y₀)

end Tx

/-! ## 5. The parameters on a smooth chart -/

section Par

variable {C : P1ggCentre}

/-- **The parameters `(a₁, a₂)` near a point of the model.** -/
theorem p1hv7_param (hat : P1hkAt C) (τ : Equiv.Perm (Fin 3)) {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ p1cvΛ)
    {v₀ : C.W 0} {t₀ t₁ : S2} (ht0 : p1hk8E C v₀ (p1csThi τ p₀.1 p₀.2 (pt 0)) = t₀)
    (ht1 : p1hk8E C v₀ (p1csThi τ p₀.1 p₀.2 (pt 1)) = t₁)
    (hd0 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C v₀) (p1csThi τ p₀.1 p₀.2 (pt 0))))
    (hd1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C v₀) (p1csThi τ p₀.1 p₀.2 (pt 1)))) :
    ∃ (O : Set (C.W 0)) (α : C.W 0 → (ScBanach.const (ℂ × ℂ)) 0), IsOpen O ∧ v₀ ∈ O ∧
      α v₀ = p₀ ∧ IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O α ∧
      (∀ v ∈ O, α v ∈ p1cvΛ ∧ p1hk8E C v (p1csThi τ (α v).1 (α v).2 (pt 0)) = t₀ ∧
        p1hk8E C v (p1csThi τ (α v).1 (α v).2 (pt 1)) = t₁) ∧
      ∀ᶠ p : C.W 0 × (ℂ × ℂ) in 𝓝 (v₀, p₀), p1hk8E C p.1 (p1csThi τ p.2.1 p.2.2 (pt 0)) = t₀ →
        p1hk8E C p.1 (p1csThi τ p.2.1 p.2.2 (pt 1)) = t₁ → α p.1 = p.2 := by
  obtain ⟨i₀, hys0, hok0, hinj0, hsrc0, hτ0⟩ := p1hu6_ok hat v₀ _ hd0
  obtain ⟨i₁, hys1, hok1, hinj1, hsrc1, hτ1⟩ := p1hu6_ok hat v₀ _ hd1
  rw [ht0] at hτ0 hsrc0
  rw [ht1] at hτ1 hsrc1
  obtain ⟨O, α, hO, hv₀O, hαv₀, hsol, hsm⟩ :=
    p1g54_exists_aOf i₀ i₁ τ hp₀.1 hp₀.2 hys0 hys1 hok0 hinj0 hτ0 hok1 hinj1 hτ1
  have hαv₀' : α v₀ = p₀ := hαv₀
  have hαc : ContinuousAt α v₀ := (hsm 0).continuousOn_base.continuousAt (hO.mem_nhds hv₀O)
  have hαΛ : ∀ᶠ v in 𝓝 v₀, α v ∈ p1cvΛ :=
    Filter.mem_of_superset (hO.mem_nhds hv₀O) fun v hv => ⟨(hsol v hv).1, (hsol v hv).2.1⟩
  have hg := fun k => p1g57_continuousAt_thi τ hαc hαΛ (pt k)
  have e0 := p1hu6_ok_near (v := fun v : C.W 0 => v) (x₀ := v₀) continuousAt_id (hg 0)
    (by rw [hαv₀']; exact hys0) (by rw [hαv₀']; exact hok0)
  have e1 := p1hu6_ok_near (v := fun v : C.W 0 => v) (x₀ := v₀) continuousAt_id (hg 1)
    (by rw [hαv₀']; exact hys1) (by rw [hαv₀']; exact hok1)
  obtain ⟨N, hN, hNo, hvN⟩ := _root_.mem_nhds_iff.1 (e0.and e1)
  have hsol' : ∀ v ∈ O ∩ N, α v ∈ p1cvΛ ∧ p1hk8E C v (p1csThi τ (α v).1 (α v).2 (pt 0)) = t₀ ∧
      p1hk8E C v (p1csThi τ (α v).1 (α v).2 (pt 1)) = t₁ := fun v hv => by
    obtain ⟨s1, s2, -, s4, -, s6⟩ := hsol v hv.1
    obtain ⟨n0, n1⟩ := hN hv.2
    exact ⟨⟨s1, s2⟩, p1hu6_val n0.1 n0.2 hsrc0 s4, p1hu6_val n1.1 n1.2 hsrc1 s6⟩
  refine ⟨O ∩ N, α, hO.inter hNo, ⟨hv₀O, hvN⟩, hαv₀',
    IsScSmooth.of_subset (p1nsi_isScDomain (hO.inter hNo)) inter_subset_left hsm, hsol', ?_⟩
  -- the uniqueness
  obtain ⟨S₁, T₁, μ₁, hSo₁, -, ha₁S, -, hST₁, -, hμl₁, -, -⟩ :=
    t4n_lam_localInv hp₀.1.1 hp₀.1.2
  obtain ⟨S₂, T₂, μ₂, hSo₂, -, ha₂S, -, hST₂, -, hμl₂, -, -⟩ :=
    t4n_lam_localInv hp₀.2.1 hp₀.2.2
  have c1 : ContinuousAt (fun p : C.W 0 × (ℂ × ℂ) => p.1) (v₀, p₀) := continuousAt_fst
  have c2 : ContinuousAt (fun p : C.W 0 × (ℂ × ℂ) => p.2) (v₀, p₀) := continuousAt_snd
  have cα : ContinuousAt (fun p : C.W 0 × (ℂ × ℂ) => α p.1) (v₀, p₀) :=
    ContinuousAt.comp (g := α) (f := fun p : C.W 0 × (ℂ × ℂ) => p.1) hαc c1
  have hI : ∀ k : Fin 3, Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C v₀)
        (p1csThi τ p₀.1 p₀.2 (pt k))) → ∀ᶠ p : C.W 0 × (ℂ × ℂ) in 𝓝 (v₀, p₀),
      p1hk8E C p.1 (p1csThi τ (α p.1).1 (α p.1).2 (pt k)) =
        p1hk8E C p.1 (p1csThi τ p.2.1 p.2.2 (pt k)) →
      p1csThi τ (α p.1).1 (α p.1).2 (pt k) = p1csThi τ p.2.1 p.2.2 (pt k) := fun k hk => by
    have g1 := p1g57_continuousAt_thi τ (α := fun p : C.W 0 × (ℂ × ℂ) => α p.1) cα
      (c1.eventually hαΛ) (pt k)
    have g2 := p1g57_continuousAt_thi τ (α := fun p : C.W 0 × (ℂ × ℂ) => p.2) c2
      (c2.eventually (isOpen_p1cvΛ.mem_nhds hp₀)) (pt k)
    have hc := c1.prodMk (g1.prodMk g2)
    have h : ∀ᶠ z : C.W 0 × (S2 × S2) in 𝓝 (v₀, (p1csThi τ (α v₀).1 (α v₀).2 (pt k),
        p1csThi τ p₀.1 p₀.2 (pt k))),
        p1hk8E C z.1 z.2.1 = p1hk8E C z.1 z.2.2 → z.2.1 = z.2.2 := by
      rw [hαv₀']; exact p1hu6_inj hat v₀ _ hk
    exact Filter.Tendsto.eventually hc h
  have hS : ∀ᶠ p : ℂ × ℂ in 𝓝 p₀, p ∈ S₁ ×ˢ S₂ := (hSo₁.prod hSo₂).mem_nhds ⟨ha₁S, ha₂S⟩
  have hA : ∀ᶠ p : C.W 0 × (ℂ × ℂ) in 𝓝 (v₀, p₀), (α p.1 : ℂ × ℂ) ∈ S₁ ×ˢ S₂ :=
    cα.eventually (by
      change ∀ᶠ p : ℂ × ℂ in 𝓝 (α v₀), p ∈ S₁ ×ˢ S₂
      rw [hαv₀']; exact hS)
  filter_upwards [c1.eventually ((hO.inter hNo).mem_nhds ⟨hv₀O, hvN⟩), hI 0 hd0, hI 1 hd1, hA,
    c2.eventually (isOpen_p1cvΛ.mem_nhds hp₀), c2.eventually hS]
    with p p1 p2 p3 p4 p5 p6 h0 h1
  obtain ⟨s1, s2, s3⟩ := hsol' p.1 p1
  have hY : p1crYs τ (α p.1).1 (α p.1).2 = p1crYs τ p.2.1 p.2.2 :=
    Prod.ext (p2 (s2.trans h0.symm)) (p3 (s3.trans h1.symm))
  have k1 := p1crAK_Ys (τ := τ) s1.1 s1.2 (hST₁ p4.1) (hST₂ p4.2) (hμl₁ _ p4.1) (hμl₂ _ p4.2)
  have k2 := p1crAK_Ys (τ := τ) p5.1 p5.2 (hST₁ p6.1) (hST₂ p6.2) (hμl₁ _ p6.1) (hμl₂ _ p6.2)
  rw [hY] at k1
  exact k1.symm.trans k2

end Par

end GWMemoir
