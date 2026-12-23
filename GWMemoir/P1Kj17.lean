import GWMemoir.P1Kj16
import GWMemoir.P1Hh4

/-!
# The memoir's glued maps on the chain over the coordinate change

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 2.51, for the chain `A – B – C`.

* `p1kjc_disc`: beyond the second neck the first glued sphere is `B`;
* `p1kjc_twist`: the twist of the glued maps on the parts of the glued surfaces;
* `P1kjcSameMap`: the maps of the twisted chart are the memoir's glued maps `⊕_a exp_u(Θη)`, for
  the four types of `a = (a₁, a₂)`.  This holds over the relation of the coordinate change
  (`p1kjc_formula` in `GWMemoir.P1Kj18`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The parts of the glued surfaces -/

section Parts

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ}

include hβ in
/-- **The unit disc at the second node lies in `B`**, beyond the first neck. -/
lemma p1kjc_disc (h₁ : a₁ ≠ 0) (k₁ : ‖a₁‖ < 1 / 2) {y : S2} (hy : y ≠ -pt 2)
    (hy1 : ‖nodeU_chart y‖ ≤ 1) :
    ¬ p1heSide β a₁ (p1cgSc a₁ y) ∧ p1kjB β a₁ (p1cgSc a₁ y) = 0 := by
  have hs : p1cgSc a₁ y ≠ -pt 2 := p1cgSc_ne a₁ hy
  have hb : p1kjB β a₁ (p1cgSc a₁ y) = 0 := by
    refine nodeSec_b_eq_zero hβ ?_
    rw [p1cgSc_chi_apply a₁ hy, norm_mul, nodeSa_norm_c]
    refine le_trans ?_ (p1cg_exp_le' h₁ k₁)
    calc Real.exp (-2 * Real.pi * (glLength a₁ + 2)) * ‖nodeU_chart y‖
        ≤ Real.exp (-2 * Real.pi * (glLength a₁ + 2)) * 1 :=
          mul_le_mul_of_nonneg_left hy1 (Real.exp_pos _).le
      _ ≤ Real.exp (-2 * Real.pi * (glLength a₁ + 1)) := by
          rw [mul_one]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  refine ⟨fun h => ?_, hb⟩
  rcases h with h | h
  · exact hs h
  · exact one_ne_zero (h.symm.trans hb)

include hβ in
/-- A point beyond the second neck lies in the unit disc. -/
lemma p1kjc_not_disc (h₂ : a₂ ≠ 0) (k₂ : ‖a₂‖ < 1 / 2) {y : S2} (hy : ¬ p1heSide β a₂ y) :
    y ≠ -pt 2 ∧ ‖nodeU_chart y‖ ≤ 1 := by
  obtain ⟨y1, y2⟩ := p1he_not_side_disc hβ le_rfl hy
  exact ⟨y1, y2.trans (Real.exp_le_one_iff.2 (by
    have := Neck.four_lt_glLength h₂ k₂
    nlinarith [Real.pi_pos]))⟩

include hβ in
/-- Beyond the second neck the function on the first glued sphere is the one on `B`. -/
lemma p1kjc_Gm_disc {X : Type} (GA GB : S2 → X) (h₁ : a₁ ≠ 0) (k₁ : ‖a₁‖ < 1 / 2) {y : S2}
    (hy : y ≠ -pt 2) (hy1 : ‖nodeU_chart y‖ ≤ 1) : p1kjcGm β a₁ GA GB y = GB (gwIso_R y) := by
  rw [p1kjcGm, if_neg h₁, if_neg (p1kjc_disc hβ h₁ k₁ hy hy1).1]

/-- Beyond the second neck the memoir's glueing at the first node plays no role. -/
lemma p1kjc_kj_not {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {w : chain3.X.S → S2} (h₁ : a₁ ≠ 0)
    (k₁ : ‖a₁‖ < 1 / 2) (h₂ : a₂ ≠ 0) (k₂ : ‖a₂‖ < 1 / 2) {y : S2}
    (hy : ¬ p1heSide stdCutoff a₂ y) :
    p1kjGl11 ψ₁ ψ₂ w a₁ a₂ y = p1kjGl ψ₂ stdCutoff a₂ (p1cgW2 w) y := by
  obtain ⟨y1, y2⟩ := p1kjc_not_disc isCutoff_stdCutoff h₂ k₂ hy
  obtain ⟨d1, d2⟩ := p1kjc_disc isCutoff_stdCutoff h₁ k₁ y1 y2
  have e : p1kjGl10 ψ₁ w a₁ (Sum.inl y) = p1cgW2 w (Sum.inl y) := by
    change p1kjGl ψ₁ stdCutoff a₁ (p1cgW1 w) (p1cgSc a₁ y) = p1cgCmp w 1 (rotS ntFlip y)
    rw [p1kjGl, if_neg d1, if_pos d2, p1hv1_inv_Sc, p1cg_R_eq_flip]; rfl
  have e' : ∀ z, p1kjGl10 ψ₁ w a₁ (Sum.inr z) = p1cgW2 w (Sum.inr z) := fun _ => rfl
  unfold p1kjGl11
  rw [p1kjGl, p1kjGl, e, e']

end Parts

/-! ## 2. The twist -/

section Twist

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (T : P1hdTw chain3.X)

include hβ in
/-- **The twist of the glued maps**, on the parts of the glued surfaces. -/
theorem p1kjc_twist : ∃ s > 0, ∀ a₁ a₂ : ℂ, ‖a₁‖ < s → ‖a₂‖ < s →
    (a₁ ≠ 0 → ∀ y, p1hhC10 T a₁ (Sum.inl y) = p1kjcGm β a₁ (p1hhCmp T 0) (p1hhCmp T 1) y) ∧
    (a₂ ≠ 0 → ∀ y, (p1heSide β a₂ y → p1hfC (p1hhT2 T) a₂ y = p1hhCmp T 1 (gwIso_R y)) ∧
      (¬ p1heSide β a₂ y → p1hfC (p1hhT2 T) a₂ y = p1hhCmp T 2 (p1ng1Inv (nodeSa_c a₂) y))) ∧
    (a₁ ≠ 0 → a₂ ≠ 0 → ∀ y,
      (p1heSide β a₂ y →
        p1hhC11 T a₁ a₂ y = p1kjcGm β a₁ (p1hhCmp T 0) (p1hhCmp T 1) y) ∧
      (¬ p1heSide β a₂ y → p1hhC11 T a₁ a₂ y = p1hhCmp T 2 (p1ng1Inv (nodeSa_c a₂) y))) := by
  obtain ⟨s₁, hs₁, H₁⟩ := p1kj_twist hβ (p1hhT1 T)
  obtain ⟨s₂, hs₂, H₂⟩ := p1kj_twist hβ (p1hhT2 T)
  refine ⟨min (min s₁ s₂) (1 / 2), by positivity, fun a₁ a₂ ha₁ ha₂ => ?_⟩
  have k1 := ha₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have k2 := ha₂.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have l1 := ha₁.trans_le (min_le_right _ _)
  have l2 := ha₂.trans_le (min_le_right _ _)
  have A1 : a₁ ≠ 0 → ∀ y, p1hfC (p1hhT1 T) a₁ (p1cgSc a₁ y) =
      p1kjcGm β a₁ (p1hhCmp T 0) (p1hhCmp T 1) y := fun h₁ y => by
    obtain ⟨t1, t2⟩ := H₁ a₁ h₁ k1 (p1cgSc a₁ y)
    rw [p1hv1_inv_Sc] at t2
    rw [p1kjcGm, if_neg h₁]
    split_ifs with hs
    · exact t1 hs
    · exact t2 hs
  have A2 : a₂ ≠ 0 → ∀ y, (p1heSide β a₂ y → p1hfC (p1hhT2 T) a₂ y = p1hhCmp T 1 (gwIso_R y)) ∧
      (¬ p1heSide β a₂ y → p1hfC (p1hhT2 T) a₂ y = p1hhCmp T 2 (p1ng1Inv (nodeSa_c a₂) y)) :=
    fun h₂ y => by
      rw [p1cg_R_eq_flip]; exact H₂ a₂ h₂ k2 y
  refine ⟨A1, A2, fun h₁ h₂ y => ?_⟩
  obtain ⟨t1, t2⟩ := A2 h₂ y
  by_cases hf : y = -pt 2 ∨ ‖nodeSa_c a₂‖ ≤ ‖nodeU_chart y‖ ^ 2
  · have e : p1hhC11 T a₁ a₂ y = p1hfC (p1hhT1 T) a₁ (p1cgSc a₁ y) := if_pos hf
    have e2 : p1hfC (p1hhT2 T) a₂ y = p1hhCmp T 1 (gwIso_R y) := by
      rw [p1cg_R_eq_flip]; exact if_pos hf
    refine ⟨fun _ => by rw [e, A1 h₁], fun hs => ?_⟩
    obtain ⟨y1, y2⟩ := p1kjc_not_disc hβ h₂ l2 hs
    rw [e, A1 h₁, p1kjc_Gm_disc hβ _ _ h₁ l1 y1 y2, ← e2, t2 hs]
  · have e : p1hhC11 T a₁ a₂ y = p1hhCmp T 2 (p1cgTheta a₂ y) := if_neg hf
    have e2 : p1hfC (p1hhT2 T) a₂ y = p1hhCmp T 2 (p1cgTheta a₂ y) := if_neg hf
    refine ⟨fun hs => ?_, fun hs => by rw [e, ← e2, t2 hs]⟩
    have y1 : y ≠ -pt 2 := fun h => hf (Or.inl h)
    have y2 : ‖nodeU_chart y‖ ≤ 1 := by
      by_contra h
      refine hf (Or.inr ((nodeSa_norm_c_lt h₂ l2).le.trans ?_))
      nlinarith [not_le.1 h]
    rw [e, ← e2, t1 hs, p1kjc_Gm_disc hβ _ _ h₁ l1 y1 y2]

end Twist

/-! ## 3. The families on the first glued sphere -/

section Gm

variable {β : ℝ → ℝ} {a₁ : ℂ} {TA TB : S2 → p1Conf3} {GA GB FA FB : S2 → S2 → S2} {cA cB : S2 → S2}
  {ρ : ℝ}

/-- The twist of the target families, on the first glued sphere. -/
lemma p1kjc_Gm_mob (hA : ∀ y z, dist z (cA y) < ρ → p1Mob (TA y) (GA y z) = FA y z)
    (hB : ∀ y z, dist z (cB y) < ρ → p1Mob (TB y) (GB y z) = FB y z) (y z : S2)
    (hz : dist z (p1kjcGm β a₁ cA cB y) < ρ) :
    p1Mob (p1kjcGm β a₁ TA TB y) (p1kjcGm β a₁ GA GB y z) = p1kjcGm β a₁ FA FB y z := by
  unfold p1kjcGm at hz ⊢
  split_ifs at hz ⊢
  · exact hB _ _ hz
  · exact hA _ _ hz
  · exact hB _ _ hz

end Gm

/-! ## 4. The formula -/

section Formula

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc)

/-- **The memoir's maps over the coordinate change**: the maps of the twisted chart are the glued
maps `⊕_a exp_u(Θη)` of the memoir in the charts `ψ₁`, `ψ₂`, for the four types of `a`. -/
def P1kjcSameMap (T : P1hdTw chain3.X) (L : LocalAddition E2 S2) (u : chain3.X.S → S2)
    (Θ : chain3.X.S → E2 →L[ℝ] E2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2) (a : ℂ × ℂ)
    (η : Section E2 chain3.X) (U : chain3.X.S → S2) : Prop :=
  (a.1 = 0 → a.2 = 0 → T.act U = p1kjMC L u Θ η) ∧
  (a.1 ≠ 0 → a.2 = 0 → p1hhMap10 T stdCutoff a.1 U = p1kjGl10 ψ₁ (p1kjMC L u Θ η) a.1) ∧
  (a.1 = 0 → a.2 ≠ 0 → p1hhMap01 T stdCutoff a.2 U = p1kjGl01 ψ₂ (p1kjMC L u Θ η) a.2) ∧
  (a.1 ≠ 0 → a.2 ≠ 0 →
    p1hhMap11 T stdCutoff a.1 a.2 U = p1kjGl11 ψ₁ ψ₂ (p1kjMC L u Θ η) a.1 a.2)

/-- The component `i` of the section `η_x`. -/
abbrev p1kjcE (b : (ntEuSc C) 0) (i : Fin (chain3.k + 1)) (y : S2) : E2 :=
  ntocEta C b (NTSph.comp chain3.k i y)

/-- The base map of the component `i`: the identity on `A`, the constant map `e₂` on `B`, `C`. -/
abbrev p1kjcBs (i : Fin (chain3.k + 1)) (y : S2) : S2 := ntCentre3.fold (NTSph.comp chain3.k i y)

/-- The target family of the memoir's maps on the component `i`. -/
abbrev p1kjcF (L : LocalAddition E2 S2) (u : chain3.X.S → S2) (Θ : chain3.X.S → E2 →L[ℝ] E2)
    (b : (ntEuSc C) 0) (i : Fin (chain3.k + 1)) : S2 → S2 → S2 :=
  p1kjF L (p1kjcBs i) (p1cgCmp u i) (p1kjFr Θ i) (p1kjcE b i)

/-- The memoir's maps are given by the target families. -/
lemma p1kjc_M_eq (L : LocalAddition E2 S2) (u : chain3.X.S → S2) (Θ : chain3.X.S → E2 →L[ℝ] E2)
    (b x : (ntEuSc C) 0) (i : Fin (chain3.k + 1)) (y : S2) :
    p1cgCmp (p1kjMC L u Θ (ntocEta C x)) i y =
      p1kjcF L u Θ b i y (p1cgCmp (p1ccUx (x + b)) i y) := by
  have h : p1cgCmp (p1ccUx (x + b)) i y =
      p1NLoc.ex ⟨p1kjcBs i y, p1kjcE x i y + p1kjcE b i y⟩ := by
    change p1NLoc.ex ⟨_, ntocEta C (x + b) _⟩ = _
    rw [p1kjc_eta_add]; rfl
  exact (p1kjF_ex (b := p1kjcBs i) (u := p1cgCmp u i) (Θ := p1kjFr Θ i) (e := p1kjcE b i) y
    _).symm.trans (congrArg (p1kjcF L u Θ b i y) h.symm)

/-- The value `x` at `e₂`, `y` at the other points. -/
def p1kjcSel {X : Type*} (x y : X) (p : S2) : X := open Classical in if p = pt 2 then x else y

lemma p1kjcSel_pt2 {X : Type*} (x y : X) : p1kjcSel x y (pt 2) = x := if_pos rfl

lemma p1kjcSel_neg {X : Type*} (x y : X) : p1kjcSel x y (-pt 2) = y :=
  if_neg (pt_ne_neg 2).symm

/-- **The comparison data of a centre and a base point `b`** on the three components. -/
structure P1kjcCmp (L : LocalAddition E2 S2) (u : chain3.X.S → S2)
    (Θ : chain3.X.S → E2 →L[ℝ] E2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2) (b : (ntEuSc C) 0)
    (κ₁ κ₂ : E2) : Prop where
  A : P1kjCmp L (p1kjcBs 0) (p1cgCmp u 0) (p1kjFr Θ 0) (p1kjcE b 0) {pt 2} (fun _ => ψ₁)
    (fun _ => κ₁)
  B : P1kjCmp L (p1kjcBs 1) (p1cgCmp u 1) (p1kjFr Θ 1) (p1kjcE b 1) {pt 2, -pt 2}
    (p1kjcSel ψ₁ ψ₂) (p1kjcSel κ₁ κ₂)
  C : P1kjCmp L (p1kjcBs 2) (p1cgCmp u 2) (p1kjFr Θ 2) (p1kjcE b 2) {pt 2} (fun _ => ψ₂)
    (fun _ => κ₂)

variable {L : LocalAddition E2 S2} {u : chain3.X.S → S2} {Θ : chain3.X.S → E2 →L[ℝ] E2}
  {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {b : (ntEuSc C) 0} {κ₁ κ₂ : E2}

/-- The families of `B` near the two nodal points. -/
lemma P1kjcCmp.B_near (h : P1kjcCmp L u Θ ψ₁ ψ₂ b κ₁ κ₂) :
    (∃ ρ > 0, ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ z, dist z (p1cgCmp (p1ccUx b) 1 (pt 2)) < ρ →
      p1kjcF L u Θ b 1 y z = ψ₁.symm (φ₂ z + κ₁)) ∧
    ∃ ρ > 0, ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ z, dist z (p1cgCmp (p1ccUx b) 1 (-pt 2)) < ρ →
      p1kjcF L u Θ b 1 (rotS ntFlip y) z = ψ₂.symm (φ₂ z + κ₂) := by
  obtain ⟨ρ₁, hρ₁, F₁⟩ := h.B.F_near (p := pt 2) (Finset.mem_insert_self _ _)
  obtain ⟨ρ₂, hρ₂, F₂⟩ := h.B.F_near (p := -pt 2)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [p1kjcSel_pt2, p1kjcSel_pt2] at F₁
  rw [p1kjcSel_neg, p1kjcSel_neg] at F₂
  refine ⟨⟨ρ₁, hρ₁, F₁.mono fun y hy z hz => (hy z hz).2⟩, ρ₂, hρ₂, ?_⟩
  have hf := p1cg_continuous_flip.tendsto (pt 2 : S2)
  rw [p1cd_flip_pt2] at hf
  exact (hf.eventually F₂).mono fun y hy z hz => (hy z hz).2

/-- The translation constants at the two nodes. -/
lemma P1kjcCmp.target (h : P1kjcCmp L u Θ ψ₁ ψ₂ b κ₁ κ₂) :
    φ₂ (p1cgCmp (p1ccUx b) 0 (pt 2)) + κ₁ ∈ ψ₁.target ∧
      φ₂ (p1cgCmp (p1ccUx b) 1 (-pt 2)) + κ₂ ∈ ψ₂.target := by
  have m1 := Finset.mem_singleton_self (pt 2 : S2)
  have m2 : (-pt 2 : S2) ∈ ({pt 2, -pt 2} : Finset S2) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  constructor
  · have h1 : φ₂ (p1cgCmp (p1ccUx b) 0 (pt 2)) = -κ₁ := h.A.c_node m1
    obtain ⟨c1, c2⟩ := h.A.chart _ m1
    rw [h1, neg_add_cancel, ← c2]; exact ψ₁.map_source c1
  · have h1 : φ₂ (p1cgCmp (p1ccUx b) 1 (-pt 2)) = -p1kjcSel κ₁ κ₂ (-pt 2) := h.B.c_node m2
    obtain ⟨c1, c2⟩ := h.B.chart _ m2
    rw [p1kjcSel_neg] at h1 c1 c2
    rw [h1, neg_add_cancel, ← c2]; exact ψ₂.map_source c1

/-- **The memoir's glued maps at each node**, in terms of the target families. -/
theorem p1kjc_gl_nodes (h : P1kjcCmp L u Θ ψ₁ ψ₂ b κ₁ κ₂) :
    ∃ e > 0, ∃ s > 0, ∀ x : (ntEuSc C) 0, (∀ y, dist (p1ccUx (x + b) y) (p1ccUx b y) < e) →
      (∀ a₁ : ℂ, a₁ ≠ 0 → ‖a₁‖ < s → ∀ y,
        p1kjGl10 ψ₁ (p1kjMC L u Θ (ntocEta C x)) a₁ (Sum.inl y) =
          p1kjcGm stdCutoff a₁ (p1kjcF L u Θ b 0) (p1kjcF L u Θ b 1) y
            (p1cgGl10 (p1ccUx (x + b)) stdCutoff a₁ (Sum.inl y))) ∧
      ∀ a₂ : ℂ, a₂ ≠ 0 → ‖a₂‖ < s → ∀ y,
        (p1heSide stdCutoff a₂ y →
          p1kjGl ψ₂ stdCutoff a₂ (p1cgW2 (p1kjMC L u Θ (ntocEta C x))) y =
            p1kjcF L u Θ b 1 (gwIso_R y)
              (p1NGl stdCutoff a₂ (p1cgW2 (p1ccUx (x + b))) y)) ∧
        (¬ p1heSide stdCutoff a₂ y →
          p1kjGl ψ₂ stdCutoff a₂ (p1cgW2 (p1kjMC L u Θ (ntocEta C x))) y =
            p1kjcF L u Θ b 2 (p1ng1Inv (nodeSa_c a₂) y)
              (p1NGl stdCutoff a₂ (p1cgW2 (p1ccUx (x + b))) y)) := by
  have m1 := Finset.mem_singleton_self (pt 2 : S2)
  obtain ⟨c1, c2, n1, n2⟩ := p1kjc_W C b
  obtain ⟨t1, t2⟩ := h.target
  obtain ⟨ρA, hρA, FA⟩ := h.A.F_near m1
  obtain ⟨ρC, hρC, FC⟩ := h.C.F_near m1
  obtain ⟨⟨ρ₁, hρ₁, F₁⟩, ρ₂, hρ₂, F₂⟩ := h.B_near
  obtain ⟨mt1, mt2⟩ := p1kjc_match C b
  have ef : p1cgCmp (p1ccUx b) 1 (rotS ntFlip (pt 2)) = p1cgCmp (p1ccUx b) 1 (-pt 2) := by
    rw [p1cd_flip_pt2]
  obtain ⟨e₁, he₁, s₁, hs₁, K₁⟩ := p1kj_gl_family (β := stdCutoff) isCutoff_stdCutoff c1 n1
    (fun y => p1kjc_src C b (by decide) y) (ψ := ψ₁) (κ := κ₁) t1 (ρ := min ρA ρ₁) (lt_min hρA hρ₁)
    (Fm := p1kjcF L u Θ b 0) (Fg := p1kjcF L u Θ b 1)
    (FA.mono fun y hy z hz => (hy z (hz.trans_le (min_le_left _ _))).2)
    (F₁.mono fun y hy z hz => hy z (by
      have h := hz.trans_le (min_le_right _ _)
      rwa [n1] at h))
  obtain ⟨e₂, he₂, s₂, hs₂, K₂⟩ := p1kj_gl_family (β := stdCutoff) isCutoff_stdCutoff c2 n2
    (fun y => p1kjc_src C b (by decide) y) (ψ := ψ₂) (κ := κ₂)
    (by
      change φ₂ (p1cgCmp (p1ccUx b) 1 (rotS ntFlip (pt 2))) + κ₂ ∈ ψ₂.target
      rw [ef]; exact t2) (ρ := min ρ₂ ρC) (lt_min hρ₂ hρC)
    (Fm := fun y => p1kjcF L u Θ b 1 (rotS ntFlip y)) (Fg := p1kjcF L u Θ b 2)
    (F₂.mono fun y hy z hz => hy z (by
      have h := hz.trans_le (min_le_left _ _)
      change dist z (p1cgCmp (p1ccUx b) 1 (rotS ntFlip (pt 2))) < ρ₂ at h
      rwa [ef] at h))
    (FC.mono fun y hy z hz => (hy z (by
      have h := hz.trans_le (min_le_right _ _)
      rwa [n2] at h)).2)
  refine ⟨min e₁ e₂, lt_min he₁ he₂, min s₁ s₂, lt_min hs₁ hs₂, fun x hx => ⟨?_, ?_⟩⟩
  · intro a₁ h₁ ha₁ y
    obtain ⟨k1, k2⟩ := K₁ a₁ h₁ (ha₁.trans_le (min_le_left _ _)) (p1cgW1 (p1ccUx (x + b)))
      (p1cgW1 (p1kjMC L u Θ (ntocEta C x))) (fun y => p1kjc_src C _ (by decide) y)
      (fun z => by
        rcases z with z | z
        · exact (hx _).trans_le (min_le_left _ _)
        · exact (hx _).trans_le (min_le_left _ _))
      (fun y => p1kjc_M_eq L u Θ b x 0 y) (fun y => p1kjc_M_eq L u Θ b x 1 y) (p1cgSc a₁ y)
    rw [p1hv1_inv_Sc] at k2
    rw [p1kjcGm, if_neg h₁]
    split_ifs with hs
    · exact k1 hs
    · exact k2 hs
  · intro a₂ h₂ ha₂ y
    have k := K₂ a₂ h₂ (ha₂.trans_le (min_le_right _ _)) (p1cgW2 (p1ccUx (x + b)))
      (p1cgW2 (p1kjMC L u Θ (ntocEta C x))) (fun y => p1kjc_src C _ (by decide) y)
      (fun z => by
        rcases z with z | z
        · exact (hx _).trans_le (min_le_right _ _)
        · exact (hx _).trans_le (min_le_right _ _))
      (fun y => p1kjc_M_eq L u Θ b x 1 (rotS ntFlip y)) (fun y => p1kjc_M_eq L u Θ b x 2 y) y
    rw [p1cg_R_eq_flip]; exact k

end Formula

end GWMemoir
