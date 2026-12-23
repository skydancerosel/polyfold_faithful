import GWMemoir.P1He10
import GWMemoir.P1CCa16

/-!
# The corner charts near two nodes: the relation of the maps, for target maps depending on the
point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 and Lemmas 3.14–3.17, for
the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a stable map on the chain `A – B – C`.

* `p1heSide`: the points of a glued sphere which belong to the first sphere;
* **`P1heCcRel`**: the relation `GWMemoir.P1ccRel` with the change of target `G_A`, `G_B`, `G_C` at
  the points of the three spheres; for one map `g` it is `P1ccRel` (`p1he_ccRel_const`);
* `P1heCcPre`: the data of the new sections near the two nodes and away from them, at one point;
* **`P1heCcPre.rel`**: these data give the relation for the inserted section.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The two sides of a glued sphere -/

/-- **The points of the sphere glued with `a` which belong to the first sphere**: the pole and the
points where the weight of the first sphere is `1`. -/
def p1heSide (β : ℝ → ℝ) (a : ℂ) (y : S2) : Prop :=
  y = -pt 2 ∨ nodeSec_b β (glLength a) (nodeU_chart y) = 1

/-- `z ↦ c/z` is an involution. -/
lemma p1he_inv_inv (a : ℂ) (z : S2) :
    p1ng1Inv (nodeSa_c a) (p1ng1Inv (nodeSa_c a) z) = z := by
  by_cases h : z = pt 2
  · rw [h, p1he_inv_pt2, p1ng1_inv_neg]
  by_cases h' : z = -pt 2
  · rw [h', p1ng1_inv_neg, p1he_inv_pt2]
  obtain ⟨s, t, rfl⟩ := p1cc_exists_pt h h'
  rw [p1mx_inv_pt, p1mx_inv_pt, sub_sub_cancel, sub_sub_cancel]

section Side

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}

lemma p1he_not_side_pt2 : ¬ p1heSide β a (pt 2) := by
  rintro (h | h)
  · exact pt_ne_neg 2 h
  · rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, nodeSec_b, if_pos rfl] at h
    exact zero_ne_one h

include hβ in
lemma p1he_side_pt {s t : ℝ} (h : p1heSide β a (p1ng1Pt s t)) : s < glLength a / 2 + 1 :=
  p1he_b_one hβ (h.resolve_left (p1ng1_pt_ne s t))

include hβ in
lemma p1he_not_side_pt {s t : ℝ} (h : ¬ p1heSide β a (p1ng1Pt s t)) : glLength a / 2 - 1 < s :=
  p1he_b_ne hβ fun e => h (Or.inr e)

include hβ in
/-- The points below the neck belong to the first sphere. -/
lemma p1he_side_low {b : ℝ} (hb : b + 1 ≤ glLength a / 2) {y : S2}
    (hy : p1nsHt y < p1nsHt (p1ng1Pt b 0)) : p1heSide β a y := by
  by_contra h
  by_cases h2 : y = pt 2
  · rw [h2, p1nsHt_pt2] at hy
    exact absurd hy (not_lt.2 (p1ng1_ht_pt_lt_one _).le)
  obtain ⟨s, t, rfl⟩ := p1cc_exists_pt h2 fun e => h (Or.inl e)
  have h1 := p1he_not_side_pt hβ h
  have h3 := (p1ng1_ht_pt_lt _ _).1 hy
  linarith

include hβ in
/-- The points beyond the neck do not belong to the first sphere. -/
lemma p1he_not_side_high {b : ℝ} (hb : b + 1 ≤ glLength a / 2) {z : S2}
    (hz : p1nsHt z < p1nsHt (p1ng1Pt b 0)) : ¬ p1heSide β a (p1ng1Inv (nodeSa_c a) z) := by
  by_cases h2 : z = pt 2
  · rw [h2, p1nsHt_pt2] at hz
    exact absurd hz (not_lt.2 (p1ng1_ht_pt_lt_one _).le)
  by_cases h2' : z = -pt 2
  · rw [h2', p1ng1_inv_neg]; exact p1he_not_side_pt2
  obtain ⟨s, t, rfl⟩ := p1cc_exists_pt h2 h2'
  rw [p1mx_inv_pt]
  intro h
  have h1 := p1he_side_pt hβ h
  have h3 := (p1ng1_ht_pt_lt _ _).1 hz
  linarith

include hβ in
/-- **The relation of the glued maps at one node, on a part of the sphere**, with the change of
target `G₁` on the first and `G₂` on the second sphere, both equal to `g` near the node. -/
theorem p1he_gl_rel {a' : ℂ} (ha0' : a' ≠ 0) {b b₁ σ : ℝ} {g D C : S2 → S2}
    {G₁ G₂ : S2 → S2 → S2}
    (hnear : ∀ s, σ < s → ∀ t w, G₁ (p1ng1Pt s t) w = g w ∧ G₂ (p1ng1Pt s t) w = g w)
    (hb : b + 1 ≤ glLength a / 2) (hb' : b₁ + 1 ≤ glLength a' / 2) (hσ : σ < b₁)
    {W W' : twoSpheres.S → S2}
    (h1 : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt b₁ 0) → p1nsHt (D y) < p1nsHt (p1ng1Pt b 0))
    (h2 : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt b₁ 0) → p1nsHt (C y) < p1nsHt (p1ng1Pt b 0))
    (hDC : ∀ z, D (p1ng1Inv (nodeSa_c a') z) = p1ng1Inv (nodeSa_c a) (C z))
    {P₁ P₂ : Set S2} (hT : ∀ y ∈ P₁, p1nsHt y < p1nsHt (p1ng1Pt b₁ 0) →
      W' (Sum.inl y) = G₁ y (W (Sum.inl (D y))))
    (hTg : ∀ z ∈ P₂, p1nsHt z < p1nsHt (p1ng1Pt b₁ 0) →
      W' (Sum.inr z) = G₂ z (W (Sum.inr (C z))))
    (hW : ∀ z, W (Sum.inr z) ≠ -pt 2) (hW' : ∀ z, W' (Sum.inr z) ≠ -pt 2)
    (hK : ∀ s ∈ Ioo σ (glLength a' - σ), ∀ t, p1NGl β a' W' (p1ng1Pt s t) =
      g (p1NGl β a W (D (p1ng1Pt s t)))) (y : S2)
    (hy₁ : p1nsHt y < p1nsHt (p1ng1Pt b₁ 0) → y ∈ P₁)
    (hy₂ : ∀ z, p1nsHt z < p1nsHt (p1ng1Pt b₁ 0) → y = p1ng1Inv (nodeSa_c a') z → z ∈ P₂) :
    (p1heSide β a' y → p1NGl β a' W' y = G₁ y (p1NGl β a W (D y))) ∧
    (¬ p1heSide β a' y →
      p1NGl β a' W' y = G₂ (p1ng1Inv (nodeSa_c a') y) (p1NGl β a W (D y))) := by
  rcases p1ng1_three ha0' b₁ y with hy | ⟨s, t, hs, hs', e⟩ | ⟨z, hz, e⟩
  · refine ⟨fun _ => ?_, fun h => absurd (p1he_side_low hβ hb' hy) h⟩
    rw [p1ng1_gl_low hβ _ hb' hy, p1ng1_gl_low hβ _ hb (h1 _ hy), hT _ (hy₁ hy) hy]
  · have k := hK s ⟨by linarith, by linarith⟩ t
    rw [e, p1mx_inv_pt]
    exact ⟨fun _ => k.trans (hnear s (by linarith) t _).1.symm,
      fun _ => k.trans (hnear _ (by linarith) _ _).2.symm⟩
  · refine ⟨fun h => absurd (e ▸ h) (p1he_not_side_high hβ hb' hz), fun _ => ?_⟩
    have hz' := hy₂ z hz e
    rw [e, p1he_inv_inv, p1cc_gl_ghost hβ _ hb' hz (hW' z), hDC,
      p1cc_gl_ghost hβ _ hb (h2 z hz) (hW _)]
    exact hTg z hz' hz

end Side

/-! ## 2. The relation -/

/-- **The relation of two maps of the chain and of their glued maps**, with the domain maps `D_A`,
`D_B`, `D_C`, `E` and the changes of target `G_A`, `G_B`, `G_C` on the three spheres.  A point `w`
of a glued sphere containing `B` is the point `S_{c₁} w` in the coordinate of `A`, `R w` in the
coordinate of `B` at the first node, and `c₂/w` in the coordinate of `C`; the change of target is
the one of the sphere to which the point belongs. -/
structure P1heCcRel (β : ℝ → ℝ) (GA GB GC : S2 → S2 → S2) (DA DB DC E : S2 → S2) (a a' : ℂ × ℂ)
    (u u' : chain3.X.S → S2) : Prop where
  A : a.1 = 0 → ∀ y, u' (NTSph.comp chain3.k 0 y) = GA y (u (NTSph.comp chain3.k 0 (DA y)))
  B : a.1 = 0 → a.2 = 0 → ∀ y,
    u' (NTSph.comp chain3.k 1 y) = GB y (u (NTSph.comp chain3.k 1 (DB y)))
  C : a.2 = 0 → ∀ y, u' (NTSph.comp chain3.k 2 y) = GC y (u (NTSph.comp chain3.k 2 (DC y)))
  AB_main : a.1 ≠ 0 → a.2 = 0 → ∀ w, p1heSide β a'.1 (p1cgSc a'.1 w) →
    p1NGl β a'.1 (p1cgW1 u') (p1cgSc a'.1 w) =
      GA (p1cgSc a'.1 w) (p1NGl β a.1 (p1cgW1 u) (p1cgSc a.1 (E w)))
  AB_ghost : a.1 ≠ 0 → a.2 = 0 → ∀ w, ¬ p1heSide β a'.1 (p1cgSc a'.1 w) →
    p1NGl β a'.1 (p1cgW1 u') (p1cgSc a'.1 w) =
      GB (gwIso_R w) (p1NGl β a.1 (p1cgW1 u) (p1cgSc a.1 (E w)))
  BC_main : a.1 = 0 → a.2 ≠ 0 → ∀ w, p1heSide β a'.2 w →
    p1NGl β a'.2 (p1cgW2 u') w = GB (gwIso_R w) (p1NGl β a.2 (p1cgW2 u) (E w))
  BC_ghost : a.1 = 0 → a.2 ≠ 0 → ∀ w, ¬ p1heSide β a'.2 w →
    p1NGl β a'.2 (p1cgW2 u') w =
      GC (p1ng1Inv (nodeSa_c a'.2) w) (p1NGl β a.2 (p1cgW2 u) (E w))
  ABC_A : a.1 ≠ 0 → a.2 ≠ 0 → ∀ w, p1heSide β a'.1 (p1cgSc a'.1 w) →
    p1cgGl11 u' β a'.1 a'.2 w = GA (p1cgSc a'.1 w) (p1cgGl11 u β a.1 a.2 (E w))
  ABC_B : a.1 ≠ 0 → a.2 ≠ 0 → ∀ w, ¬ p1heSide β a'.1 (p1cgSc a'.1 w) → p1heSide β a'.2 w →
    p1cgGl11 u' β a'.1 a'.2 w = GB (gwIso_R w) (p1cgGl11 u β a.1 a.2 (E w))
  ABC_C : a.1 ≠ 0 → a.2 ≠ 0 → ∀ w, ¬ p1heSide β a'.2 w →
    p1cgGl11 u' β a'.1 a'.2 w = GC (p1ng1Inv (nodeSa_c a'.2) w) (p1cgGl11 u β a.1 a.2 (E w))

/-- For one map `g` the relation is `GWMemoir.P1ccRel`. -/
theorem p1he_ccRel_const {β : ℝ → ℝ} {g DA DB DC E : S2 → S2} {a a' : ℂ × ℂ}
    {u u' : chain3.X.S → S2} :
    P1heCcRel β (fun _ => g) (fun _ => g) (fun _ => g) DA DB DC E a a' u u' ↔
      P1ccRel β g DA DB DC E a a' u u' :=
  ⟨fun h => ⟨h.A, h.B, h.C,
    fun ha hb w => by
      by_cases hw : p1heSide β a'.1 (p1cgSc a'.1 w)
      · exact h.AB_main ha hb w hw
      · exact h.AB_ghost ha hb w hw,
    fun ha hb w => by
      by_cases hw : p1heSide β a'.2 w
      · exact h.BC_main ha hb w hw
      · exact h.BC_ghost ha hb w hw,
    fun ha hb w => by
      by_cases hw : p1heSide β a'.1 (p1cgSc a'.1 w)
      · exact h.ABC_A ha hb w hw
      · by_cases hw' : p1heSide β a'.2 w
        · exact h.ABC_B ha hb w hw hw'
        · exact h.ABC_C ha hb w hw'⟩,
    fun h => ⟨h.A, h.B, h.C, fun ha hb w _ => h.AB ha hb w, fun ha hb w _ => h.AB ha hb w,
      fun ha hb w _ => h.BC ha hb w, fun ha hb w _ => h.BC ha hb w,
      fun ha hb w _ => h.ABC ha hb w, fun ha hb w _ _ => h.ABC ha hb w,
      fun ha hb w _ => h.ABC ha hb w⟩⟩

/-! ## 3. The data at one point -/

section Pre

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)

/-- **The data at one point**: the section `T` away from the nodes, the sections `P₁`, `P₂` near the
two nodes, the source sections `X₁` at the first and `p1ccPB x` at the second node; the target maps
`G_A`, `G_B`, `G_C` are `g₁` near the first and `g₂` near the second node. -/
structure P1heCcPre (β : ℝ → ℝ) (g₁ g₂ : S2 → S2) (GA GB GC : S2 → S2 → S2)
    (DA DB DC E : S2 → S2) (a a' : ℂ × ℂ) (σ σ' b τ : ℝ) (x T : (ntEuSc C) 0) (X₁ P₁ : (p1ccE1 C) 0)
    (P₂ : (p1ccE2 C) 0) : Prop where
  near₁ : (∀ w, GA (pt 2) w = g₁ w ∧ GB (pt 2) w = g₁ w) ∧
    ∀ s, σ < s → ∀ t w, GA (p1ng1Pt s t) w = g₁ w ∧ GB (p1ng1Pt s t) w = g₁ w
  near₂ : (∀ w, GB (-pt 2) w = g₂ w ∧ GC (pt 2) w = g₂ w) ∧
    ∀ s, σ' < s → ∀ t w, GB (gwIso_R (p1ng1Pt s t)) w = g₂ w ∧ GC (p1ng1Pt s t) w = g₂ w
  far : P1heCcFar GA GB GC DA DB DC τ x T
  sig₁ : 1 ≤ σ ∧ 1599 / 1600 ≤ p1nsHt (p1ng1Pt σ 0)
  sig₂ : 1 ≤ σ' ∧ 1599 / 1600 ≤ p1nsHt (p1ng1Pt σ' 0)
  tau₁ : p1nsHt (p1ng1Pt (σ + 1) 0) ≤ τ
  tau₂ : p1nsHt (p1ng1Pt (σ' + 1) 0) ≤ τ
  compat : ∀ y, E (gwIso_R y) = gwIso_R (DB y)
  low₁ : P1mxLow (p1ccEt1 C (p1ccOA hσ 0 T)) (p1ccEt1 C P₁) (σ + 1)
  low₂ : P1mxLow (p1ccEt2 C (p1ccPB hs1 T)) (p1ccEt2 C P₂) (σ' + 1)
  srcA : ∀ y, p1NPre p1NLoc (p1ccEt1 C X₁) (Sum.inl y) = p1ccUx x (NTSph.comp chain3.k 0 y)
  srcB : ∀ y, -9 / 10 ≤ p1nsHt y →
    p1NPre p1NLoc (p1ccEt1 C X₁) (Sum.inr y) = p1ccUx x (NTSph.comp chain3.k 1 y)
  side₁ : a.1 = 0 → DA (pt 2) = pt 2 ∧ DB (pt 2) = pt 2 ∧
    P1mxSidesC g₁ DA DB (p1ccEt1 C X₁) (p1ccEt1 C P₁) σ
  side₂ : a.2 = 0 → DB (-pt 2) = -pt 2 ∧ DC (pt 2) = pt 2 ∧
    P1mxSidesC g₂ E DC (p1ccEt2 C (p1ccPB hs1 x)) (p1ccEt2 C P₂) σ'
  glue₁ : a.1 ≠ 0 → ∀ s ∈ Ioo σ (glLength a'.1 - σ), ∀ t,
    p1NGl β a'.1 (p1NPre p1NLoc (p1ccEt1 C P₁)) (p1ng1Pt s t) =
      g₁ (p1NGl β a.1 (p1NPre p1NLoc (p1ccEt1 C X₁)) (DA (p1ng1Pt s t)))
  glue₂ : a.2 ≠ 0 → ∀ s ∈ Ioo σ' (glLength a'.2 - σ'), ∀ t,
    p1NGl β a'.2 (p1NPre p1NLoc (p1ccEt2 C P₂)) (p1ng1Pt s t) =
      g₂ (p1NGl β a.2 (p1NPre p1NLoc (p1ccEt2 C (p1ccPB hs1 x))) (E (p1ng1Pt s t)))
  htB : ∀ y, |p1nsHt (DB y) - p1nsHt y| < 1 / 1600
  htE : ∀ y, |p1nsHt (E y) - p1nsHt y| < 1 / 1600
  bA : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (DA y) < p1nsHt (p1ng1Pt b 0)
  bB : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (DB y) < p1nsHt (p1ng1Pt b 0)
  bE : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ' + 1) 0) → p1nsHt (E y) < p1nsHt (p1ng1Pt b 0)
  bC : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ' + 1) 0) → p1nsHt (DC y) < p1nsHt (p1ng1Pt b 0)
  len₁ : a.1 ≠ 0 → a'.1 ≠ 0 ∧ b + 1 ≤ glLength a.1 / 2 ∧ σ + 2 ≤ glLength a'.1 / 2 ∧
    ‖a.1‖ < 1 / 2 ∧ ‖a'.1‖ < 1 / 2
  len₂ : a.2 ≠ 0 → a'.2 ≠ 0 ∧ b + 1 ≤ glLength a.2 / 2 ∧ σ' + 2 ≤ glLength a'.2 / 2 ∧
    ‖a.2‖ < 1 / 2 ∧ ‖a'.2‖ < 1 / 2
  conj₁ : a.1 ≠ 0 → ∀ z, DA (p1ng1Inv (nodeSa_c a'.1) z) = p1ng1Inv (nodeSa_c a.1) (DB z)
  conj₂ : a.2 ≠ 0 → ∀ z, E (p1ng1Inv (nodeSa_c a'.2) z) = p1ng1Inv (nodeSa_c a.2) (DC z)

namespace P1heCcPre

variable {hσ hs1} {β : ℝ → ℝ} {g₁ g₂ : S2 → S2} {GA GB GC : S2 → S2 → S2}
  {DA DB DC E : S2 → S2} {a a' : ℂ × ℂ} {σ σ' b τ : ℝ}
  {x T : (ntEuSc C) 0} {X₁ P₁ : (p1ccE1 C) 0} {P₂ : (p1ccE2 C) 0}
  (H : P1heCcPre hσ hs1 β g₁ g₂ GA GB GC DA DB DC E a a' σ σ' b τ x T X₁ P₁ P₂) (hβ : IsCutoff β)

include H

local notation "U'" => p1ccUx (p1ccIns hσ hs1 T P₁ P₂)
local notation "h₁'" => p1nsHt (p1ng1Pt (σ + 1) 0)
local notation "h₂'" => p1nsHt (p1ng1Pt (σ' + 1) 0)

lemma s1 : 0 ≤ σ + 1 := by linarith [H.sig₁.1]

lemma s2 : 0 ≤ σ' + 1 := by linarith [H.sig₂.1]

lemma hh_gt : 1599 / 1600 < h₁' :=
  lt_of_le_of_lt H.sig₁.2 ((p1ng1_ht_pt_lt 0 0).2 (by linarith))

lemma hh_gt' : 1599 / 1600 < h₂' :=
  lt_of_le_of_lt H.sig₂.2 ((p1ng1_ht_pt_lt 0 0).2 (by linarith))

/-- The two bounds below the smaller height. -/
lemma lowm : ∃ m, 0 ≤ m ∧ 1599 / 1600 < p1nsHt (p1ng1Pt m 0) ∧
    P1mxLow (p1ccEt1 C (p1ccOA hσ 0 T)) (p1ccEt1 C P₁) m ∧
    P1mxLow (p1ccEt2 C (p1ccPB hs1 T)) (p1ccEt2 C P₂) m := by
  have key : ∀ {m m' : ℝ}, m ≤ m' → ∀ y, p1nsHt y < p1nsHt (p1ng1Pt m 0) →
      p1nsHt y < p1nsHt (p1ng1Pt m' 0) := fun {m m'} hm y hy => by
    rcases hm.eq_or_lt with rfl | hm
    · exact hy
    · exact hy.trans ((p1ng1_ht_pt_lt 0 0).2 hm)
  rcases le_total σ σ' with h | h
  · exact ⟨σ + 1, H.s1, H.hh_gt, H.low₁, fun y hy => H.low₂ y (key (by linarith) y hy)⟩
  · exact ⟨σ' + 1, H.s2, H.hh_gt', fun y hy => H.low₁ y (key (by linarith) y hy), H.low₂⟩

/-- The relation on `A`. -/
theorem relA (hg : Continuous fun q : S2 × S2 => GA q.1 q.2) (hA : Continuous DA) (y : S2)
    (hy : a.1 = 0 ∨ p1nsHt y < h₁') :
    U' (NTSph.comp chain3.k 0 y) = GA y (p1ccUx x (NTSph.comp chain3.k 0 (DA y))) := by
  have hlow : ∀ y, p1nsHt y < h₁' →
      U' (NTSph.comp chain3.k 0 y) = GA y (p1ccUx x (NTSph.comp chain3.k 0 (DA y))) :=
      fun y hy => by
    rw [p1ccIns_A H.s1 H.low₁ y, ← H.far.A y (hy.le.trans H.tau₁), ← p1ccUx_OA_inl hσ T y]
    exact congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) (H.low₁ y hy).1
  rcases hy with h0 | hy
  · obtain ⟨-, -, hS⟩ := H.side₁ h0
    refine p1cc_eq_of_pt (p1cc_Ux_cont hσ _ 0) (hg.comp (continuous_id.prodMk
      ((p1cc_Ux_cont hσ x 0).comp hA)))
      (fun y h h' => ?_) y
    by_cases hy : p1nsHt y < h₁'
    · exact hlow y hy
    · obtain ⟨s, t, hs, rfl⟩ := P1ccPre.pt_high h h' (not_lt.1 hy)
      rw [p1ccIns_A H.s1 H.low₁, (hS s hs t).1, H.srcA]
      exact (H.near₁.2 s hs t _).1.symm
  · exact hlow y hy

/-- The relation on `C`. -/
theorem relC (hg : Continuous fun q : S2 × S2 => GC q.1 q.2) (hC : Continuous DC) (y : S2)
    (hy : a.2 = 0 ∨ p1nsHt y < h₂') :
    U' (NTSph.comp chain3.k 2 y) = GC y (p1ccUx x (NTSph.comp chain3.k 2 (DC y))) := by
  have hlow : ∀ y, p1nsHt y < h₂' →
      U' (NTSph.comp chain3.k 2 y) = GC y (p1ccUx x (NTSph.comp chain3.k 2 (DC y))) :=
      fun y hy => by
    rw [p1ccIns_C H.s2 H.low₂ y, ← H.far.C y (hy.le.trans H.tau₂), ← p1ccUx_PB_inr hs1 T y]
    exact congrArg (fun v : E2 => p1NLoc.ex ⟨pt 2, v⟩) (H.low₂ y hy).2
  rcases hy with h0 | hy
  · obtain ⟨-, -, hS⟩ := H.side₂ h0
    refine p1cc_eq_of_pt (p1cc_Ux_cont hσ _ 2) (hg.comp (continuous_id.prodMk
      ((p1cc_Ux_cont hσ x 2).comp hC)))
      (fun y h h' => ?_) y
    by_cases hy : p1nsHt y < h₂'
    · exact hlow y hy
    · obtain ⟨s, t, hs, rfl⟩ := P1ccPre.pt_high h h' (not_lt.1 hy)
      rw [p1ccIns_C H.s2 H.low₂, (hS s hs t).2, p1ccUx_PB_inr]
      exact (H.near₂.2 s hs t _).2.symm
  · exact hlow y hy

/-- The relation on `B`. -/
theorem relB (hgA : Continuous fun q : S2 × S2 => GA q.1 q.2)
    (hgC : Continuous fun q : S2 × S2 => GC q.1 q.2) (hA : Continuous DA) (hC : Continuous DC)
    (z : S2) (hz : a.1 = 0 ∨ p1nsHt z < h₁') (hz' : a.2 = 0 ∨ -h₂' < p1nsHt z) :
    U' (NTSph.comp chain3.k 1 z) = GB z (p1ccUx x (NTSph.comp chain3.k 1 (DB z))) := by
  have h16 := H.hh_gt
  have h16' := H.hh_gt'
  obtain ⟨m, hm0, hm, hm1, hm2⟩ := H.lowm
  have hE : ∀ w, E w = gwIso_R (DB (gwIso_R w)) := fun w => by
    rw [← H.compat, gwIso_R_R]
  by_cases h2 : z = pt 2
  · have h0 : a.1 = 0 := hz.resolve_right fun h => by
      rw [h2, p1nsHt_pt2] at h
      exact absurd h (not_lt.2 (p1ng1_ht_lt_one (p1cc_pt_ne _ _)).le)
    obtain ⟨e1, e2, -⟩ := H.side₁ h0
    rw [h2, e2, (p1cc_Ux_match _).1, (p1cc_Ux_match _).1, H.relA hgA hA _ (Or.inl h0), e1,
      (H.near₁.1 _).1, (H.near₁.1 _).2]
  by_cases h2' : z = -pt 2
  · have h0 : a.2 = 0 := hz'.resolve_right fun h => by
      rw [h2', p1nsHt_neg_two] at h
      have := p1ng1_ht_lt_one (p1cc_pt_ne (σ' + 1) 0)
      linarith
    obtain ⟨e1, e2, -⟩ := H.side₂ h0
    rw [h2', e1, (p1cc_Ux_match _).2, (p1cc_Ux_match _).2, H.relC hgC hC _ (Or.inl h0),
      e2, (H.near₂.1 _).1, (H.near₂.1 _).2]
  by_cases h0 : 0 ≤ p1nsHt z
  · rw [p1ccIns_Bu hm0 hm1 hm2 h0]
    by_cases hlow : p1nsHt z < h₁'
    · rw [← H.far.B z (hlow.le.trans H.tau₁) (by linarith [H.tau₁]),
        ← p1ccUx_OA_inr hσ T (by linarith)]
      exact congrArg (fun v : E2 => p1NLoc.ex ⟨pt 2, v⟩) (H.low₁ z hlow).2
    · obtain ⟨s, t, hs, rfl⟩ := P1ccPre.pt_high h2 h2' (not_lt.1 hlow)
      rw [((H.side₁ (hz.resolve_right hlow)).2.2 s hs t).2, H.srcB, (H.near₁.2 s hs t _).2]
      have := abs_lt.1 (H.htB (p1ng1Pt s t))
      linarith
  · have h0' := not_le.1 h0
    by_cases hmid : p1nsHt (gwIso_R z) < 399 / 400
    · have h3 : -(399 / 400) < p1nsHt z := by rw [p1nsHt_R] at hmid; linarith
      rw [p1ccIns_Bm hm0 hm1 hm2 (by linarith) (by linarith)]
      exact H.far.B z (by linarith [H.tau₁]) (by linarith [H.tau₂])
    have hmid := not_lt.1 hmid
    have e' : z = gwIso_R (gwIso_R z) := (gwIso_R_R z).symm
    by_cases hlow : p1nsHt (gwIso_R z) < h₂'
    · have e1 := p1ccIns_Bl hm0 hm1 hm2 hmid
      rw [gwIso_R_R] at e1
      rw [e1]
      have e2 : p1NPre p1NLoc (p1ccEt2 C P₂) (Sum.inl (gwIso_R z)) =
          p1NPre p1NLoc (p1ccEt2 C (p1ccPB hs1 T)) (Sum.inl (gwIso_R z)) :=
        congrArg (fun v : E2 => p1NLoc.ex ⟨gwIso_R z, v⟩) (H.low₂ _ hlow).1
      rw [e2, p1ccUx_PB_inl hs1 T hmid, gwIso_R_R]
      rw [p1nsHt_R] at hlow
      exact H.far.B z (by linarith [H.tau₁]) (by linarith [H.tau₂])
    · have hR2 : gwIso_R z ≠ pt 2 := fun e => h2' (by rw [← gwIso_R_R z, e, gwIso_R_pt2])
      have hR2' : gwIso_R z ≠ -pt 2 := fun e => h2 (by rw [← gwIso_R_R z, e, gwIso_R_neg_pt2])
      obtain ⟨s, t, hs, e⟩ := P1ccPre.pt_high hR2 hR2' (not_lt.1 hlow)
      have h5 : a.2 = 0 := hz'.resolve_right fun h => hlow (by rw [p1nsHt_R]; linarith)
      have e' : z = gwIso_R (p1ng1Pt s t) := by rw [← e, gwIso_R_R]
      have h6 := abs_lt.1 (H.htE (p1ng1Pt s t))
      have h7 : h₂' ≤ p1nsHt (p1ng1Pt s t) := by rw [← e]; exact not_lt.1 hlow
      rw [e', p1ccIns_Bl hm0 hm1 hm2 (by linarith), ((H.side₂ h5).2.2 s hs t).1,
        p1ccUx_PB_inl _ _ (by linarith), hE, gwIso_R_R, (H.near₂.2 s hs t _).1]

/-- The relation of the maps glued at the node `A ∼ B`, on the part `ht ≤ 1/2` or, for `a₂ = 0`,
on the whole sphere. -/
theorem relAB (hβ : IsCutoff β) (hgA : Continuous fun q : S2 × S2 => GA q.1 q.2)
    (hgC : Continuous fun q : S2 × S2 => GC q.1 q.2) (hA : Continuous DA) (hC : Continuous DC)
    (h₁ : a.1 ≠ 0) (w : S2) (hw : a.2 = 0 ∨ p1nsHt w ≤ 1 / 2) :
    (p1heSide β a'.1 (p1cgSc a'.1 w) → p1NGl β a'.1 (p1cgW1 U') (p1cgSc a'.1 w) =
      GA (p1cgSc a'.1 w) (p1NGl β a.1 (p1cgW1 (p1ccUx x)) (p1cgSc a.1 (E w)))) ∧
    (¬ p1heSide β a'.1 (p1cgSc a'.1 w) → p1NGl β a'.1 (p1cgW1 U') (p1cgSc a'.1 w) =
      GB (gwIso_R w) (p1NGl β a.1 (p1cgW1 (p1ccUx x)) (p1cgSc a.1 (E w)))) := by
  obtain ⟨h0', hb, hb', -, -⟩ := H.len₁ h₁
  have h16 := H.hh_gt'
  obtain ⟨m, hm0, -, hm1, hm2⟩ := H.lowm
  have hlt : p1nsHt (p1ng1Pt (σ + 1 / 2) 0) < h₁' := (p1ng1_ht_pt_lt 0 0).2 (by linarith)
  have hS : ∀ (c : ℂ) (w : S2), p1cgSc c w = p1ng1Inv (nodeSa_c c) (gwIso_R w) := fun c w => by
    rw [p1cc_inv_eq, gwIso_R_R]
  have hSE : p1cgSc a.1 (E w) = DA (p1cgSc a'.1 w) := by
    rw [hS a'.1, H.conj₁ h₁, p1cc_inv_eq, ← H.compat, gwIso_R_R]
  have hRw : gwIso_R w = p1ng1Inv (nodeSa_c a'.1) (p1cgSc a'.1 w) := by
    rw [hS a'.1, p1he_inv_inv]
  rw [hSE, hRw]
  refine p1he_gl_rel hβ h0' (g := g₁) (G₁ := GA) (G₂ := GB) H.near₁.2
    (b := b) (b₁ := σ + 1 / 2) (σ := σ) hb (by linarith) (by linarith)
    (C := DB) (fun y hy => H.bA y (hy.trans hlt)) (fun y hy => H.bB y (hy.trans hlt)) (H.conj₁ h₁)
    (P₁ := univ) (P₂ := {z | a.2 = 0 ∨ -h₂' < p1nsHt z})
    (fun y _ hy => H.relA hgA hA y (Or.inr (hy.trans hlt)))
    (fun z hz hz' => H.relB hgA hgC hA hC z (Or.inr (hz'.trans hlt)) hz)
    (fun z => p1cc_Ux_ne _ (by decide) z) (fun z => p1cc_Ux_ne _ (by decide) z)
    (fun s hs t => ?_) _ (fun _ => mem_univ _) (fun z _ e => ?_)
  · have hs2 : s + 1 ≤ glLength a'.1 := by linarith [hs.2, H.sig₁.1]
    have hθ := p1cc_theta_pt hs2 t
    have e1 : p1NGl β a'.1 (p1cgW1 U') (p1ng1Pt s t) =
        p1NGl β a'.1 (p1NPre p1NLoc (p1ccEt1 C P₁)) (p1ng1Pt s t) :=
      p1cc_gl_congr β _ (p1ccIns_A H.s1 H.low₁ _) (p1ccIns_Bu hm0 hm1 hm2 hθ)
    rw [e1, H.glue₁ h₁ s hs t]
    refine congrArg g₁ (p1cc_gl_congr β _ (H.srcA _) ?_)
    have e2 : p1ng1Pt s t = p1ng1Inv (nodeSa_c a'.1) (p1cgTheta a'.1 (p1ng1Pt s t)) := by
      have h0 : nodeU_chart (p1ng1Pt s t) ≠ 0 := by
        rw [p1ng1Pt, nodeSa_chi_chi_symm]; exact expPolar_ne_zero _
      have hc := nodeSa_c_ne_zero a'.1
      rw [p1cgTheta_of _ (p1ng1_pt_ne s t) h0, p1ng1_inv_of _ (nodeSa_chi_symm_ne _) (by
        rw [nodeSa_chi_chi_symm]; exact div_ne_zero hc h0), nodeSa_chi_chi_symm,
        div_div_cancel₀ hc, nodeSa_chi_symm_chi (p1ng1_pt_ne s t)]
    have e3 : p1cgTheta a.1 (DA (p1ng1Pt s t)) = DB (p1cgTheta a'.1 (p1ng1Pt s t)) := by
      conv_lhs => rw [e2, H.conj₁ h₁, p1cc_inv_eq, p1cgTheta_Sc, gwIso_R_R]
    rw [e3]
    refine H.srcB _ ?_
    have := abs_lt.1 (H.htB (p1cgTheta a'.1 (p1ng1Pt s t)))
    linarith
  · refine hw.imp_right fun hw => ?_
    have ez : z = gwIso_R w := by
      rw [p1cc_inv_eq] at e
      rw [← p1cgTheta_Sc a'.1 w, e, p1cgTheta_Sc, gwIso_R_R]
    rw [ez, p1nsHt_R]; linarith

/-- The relation of the maps glued at the node `B ∼ C`, on the part `ht ≥ -1/2` or, for `a₁ = 0`,
on the whole sphere. -/
theorem relBC (hβ : IsCutoff β) (hgA : Continuous fun q : S2 × S2 => GA q.1 q.2)
    (hgC : Continuous fun q : S2 × S2 => GC q.1 q.2) (hA : Continuous DA) (hC : Continuous DC)
    (h₂ : a.2 ≠ 0) (w : S2) (hw : a.1 = 0 ∨ -(1 / 2) ≤ p1nsHt w) :
    (p1heSide β a'.2 w → p1NGl β a'.2 (p1cgW2 U') w =
      GB (gwIso_R w) (p1NGl β a.2 (p1cgW2 (p1ccUx x)) (E w))) ∧
    (¬ p1heSide β a'.2 w → p1NGl β a'.2 (p1cgW2 U') w =
      GC (p1ng1Inv (nodeSa_c a'.2) w) (p1NGl β a.2 (p1cgW2 (p1ccUx x)) (E w))) := by
  obtain ⟨h0', hb, hb', -, -⟩ := H.len₂ h₂
  have h16 := H.hh_gt
  obtain ⟨m, hm0, hm, hm1, hm2⟩ := H.lowm
  have hlt : p1nsHt (p1ng1Pt (σ' + 1 / 2) 0) < h₂' := (p1ng1_ht_pt_lt 0 0).2 (by linarith)
  have hE : ∀ w, gwIso_R (E w) = DB (gwIso_R w) := fun w => by
    rw [← gwIso_R_R (DB (gwIso_R w)), ← H.compat, gwIso_R_R]
  have hW : ∀ (u : chain3.X.S → S2) y,
      p1cgW2 u (Sum.inl y) = u (NTSph.comp chain3.k 1 (gwIso_R y)) := fun u y => by
    rw [p1cg_R_eq_flip]; rfl
  refine p1he_gl_rel hβ h0' (g := g₂) (G₁ := fun y => GB (gwIso_R y)) (G₂ := GC) H.near₂.2
    (b := b) (b₁ := σ' + 1 / 2) (σ := σ') hb (by linarith) (by linarith)
    (C := DC) (fun y hy => H.bE y (hy.trans hlt)) (fun y hy => H.bC y (hy.trans hlt)) (H.conj₂ h₂)
    (P₁ := {y | a.1 = 0 ∨ -h₁' < p1nsHt y}) (P₂ := univ) (fun y hy hy' => ?_)
    (fun z _ hz' => H.relC hgC hC z (Or.inr (hz'.trans hlt)))
    (fun z => p1cc_Ux_ne _ (by decide) z) (fun z => p1cc_Ux_ne _ (by decide) z)
    (fun s hs t => ?_) w (fun _ => hw.imp_right fun h => by linarith) (fun _ _ _ => mem_univ _)
  · rw [hW, hW, hE]
    refine H.relB hgA hgC hA hC _ (hy.imp_right fun h => ?_) (Or.inr ?_)
    · rw [p1nsHt_R]; linarith
    · rw [p1nsHt_R]; linarith [hy'.trans hlt]
  · have hs' : 1599 / 1600 < p1nsHt (p1ng1Pt s t) :=
      lt_of_le_of_lt H.sig₂.2 ((p1ng1_ht_pt_lt 0 t).2 hs.1)
    have h6 := abs_lt.1 (H.htE (p1ng1Pt s t))
    have e1 : p1NGl β a'.2 (p1cgW2 U') (p1ng1Pt s t) =
        p1NGl β a'.2 (p1NPre p1NLoc (p1ccEt2 C P₂)) (p1ng1Pt s t) :=
      p1cc_gl_congr β _ ((hW _ _).trans (p1ccIns_Bl hm0 hm1 hm2 (by linarith)))
        (p1ccIns_C H.s2 H.low₂ _)
    rw [e1, H.glue₂ h₂ s hs t]
    refine congrArg g₂ (p1cc_gl_congr β _ ?_ (p1ccUx_PB_inr hs1 x _))
    exact (p1ccUx_PB_inl hs1 x (by linarith)).trans (hW _ _).symm

/-- **The relation of the maps glued at both nodes.** -/
theorem relABC (hβ : IsCutoff β) (hgA : Continuous fun q : S2 × S2 => GA q.1 q.2)
    (hgC : Continuous fun q : S2 × S2 => GC q.1 q.2) (hA : Continuous DA) (hC : Continuous DC)
    (h₁ : a.1 ≠ 0) (h₂ : a.2 ≠ 0) (w : S2) :
    (p1heSide β a'.1 (p1cgSc a'.1 w) → p1cgGl11 U' β a'.1 a'.2 w =
      GA (p1cgSc a'.1 w) (p1cgGl11 (p1ccUx x) β a.1 a.2 (E w))) ∧
    (¬ p1heSide β a'.1 (p1cgSc a'.1 w) → p1heSide β a'.2 w → p1cgGl11 U' β a'.1 a'.2 w =
      GB (gwIso_R w) (p1cgGl11 (p1ccUx x) β a.1 a.2 (E w))) ∧
    (¬ p1heSide β a'.2 w → p1cgGl11 U' β a'.1 a'.2 w =
      GC (p1ng1Inv (nodeSa_c a'.2) w) (p1cgGl11 (p1ccUx x) β a.1 a.2 (E w))) := by
  obtain ⟨h1', -, hl1, ha1, ha1'⟩ := H.len₁ h₁
  obtain ⟨h2', -, hl2, ha2, ha2'⟩ := H.len₂ h₂
  have h6 := abs_lt.1 (H.htE w)
  have s1 := H.sig₁
  have s2 := H.sig₂
  have hgh : ∀ (x' : (ntEuSc C) 0) (w : S2), 0 < p1nsHt w → ∀ {c c' : ℂ}, c ≠ 0 → ‖c‖ < 1 / 2 →
      p1cgGl11 (p1ccUx x') β c c' w = p1NGl β c' (p1cgW2 (p1ccUx x')) w := by
    intro x' w hw c c' hc hc2
    obtain ⟨g1, g2⟩ := p1cs_ht_pos hw
    refine (p1cg11_eq_01 (p1ccUx x') hβ hc hc2 g1 g2 (p1cc_Ux_ne x' (by decide) _)).trans ?_
    rw [p1cgGl01_inr, gwIso_R_R]
  have hlo : ∀ (x' : (ntEuSc C) 0) (w : S2), p1nsHt w ≤ 1 / 2 → ∀ {c c' : ℂ}, c' ≠ 0 →
      ‖c'‖ < 1 / 2 → p1cgGl11 (p1ccUx x') β c c' w =
        p1NGl β c (p1cgW1 (p1ccUx x')) (p1cgSc c w) := by
    intro x' w hw c c' hc hc2
    refine (p1cg11_eq_10 _ hβ ?_).trans (p1cgGl10_inl _ _ _ _)
    by_cases hn : w = -pt 2
    · exact Or.inl hn
    · refine Or.inr ((p1cg_exp_le hc hc2).trans ?_)
      have h1 : p1nsHt w = (1 - ‖nodeU_chart w‖ ^ 2) / (1 + ‖nodeU_chart w‖ ^ 2) := by
        conv_lhs => rw [← nodeSa_chi_symm_chi hn]
        exact p1nsHt_symm _
      rw [h1, div_le_iff₀ (by positivity)] at hw
      have h3 : Real.exp (-2 * Real.pi) = Real.exp (-(2 * Real.pi)) := by ring_nf
      have h4 := p1np_exp_lt_half
      have h5 := norm_nonneg (nodeU_chart w)
      rw [h3]
      nlinarith
  by_cases hw : 1 / 4 ≤ p1nsHt w
  · rw [hgh _ w (by linarith) h1' ha1', hgh _ (E w) (by linarith) h₁ ha1]
    obtain ⟨k1, k2⟩ := H.relBC hβ hgA hgC hA hC h₂ w (Or.inr (by linarith))
    have hn : ¬ p1heSide β a'.1 (p1cgSc a'.1 w) := by
      have e : p1cgSc a'.1 w = p1ng1Inv (nodeSa_c a'.1) (gwIso_R w) := by
        rw [p1cc_inv_eq, gwIso_R_R]
      rw [e]
      exact p1he_not_side_high hβ (b := σ) (by linarith) (by rw [p1nsHt_R]; linarith)
    exact ⟨fun h => absurd h hn, fun _ => k1, k2⟩
  · have hw := not_le.1 hw
    rw [hlo _ w (by linarith) h2' ha2', hlo _ (E w) (by linarith) h₂ ha2]
    obtain ⟨k1, k2⟩ := H.relAB hβ hgA hgC hA hC h₁ w (Or.inr (by linarith))
    exact ⟨k1, fun h _ => k2 h, fun h => absurd (p1he_side_low hβ (b := σ') (by linarith)
      (by linarith)) h⟩

/-- **The relation of the maps** of `x` over `a` and of the inserted section over `a'`. -/
theorem rel (hβ : IsCutoff β) (hgA : Continuous fun q : S2 × S2 => GA q.1 q.2)
    (hgC : Continuous fun q : S2 × S2 => GC q.1 q.2) (hA : Continuous DA) (hC : Continuous DC) :
    P1heCcRel β GA GB GC DA DB DC E a a' (p1ccUx x) U' where
  A h y := H.relA hgA hA y (Or.inl h)
  B h h' y := H.relB hgA hgC hA hC y (Or.inl h) (Or.inl h')
  C h y := H.relC hgC hC y (Or.inl h)
  AB_main h h' w := (H.relAB hβ hgA hgC hA hC h w (Or.inl h')).1
  AB_ghost h h' w := (H.relAB hβ hgA hgC hA hC h w (Or.inl h')).2
  BC_main h h' w := (H.relBC hβ hgA hgC hA hC h' w (Or.inl h)).1
  BC_ghost h h' w := (H.relBC hβ hgA hgC hA hC h' w (Or.inl h)).2
  ABC_A h h' w := (H.relABC hβ hgA hgC hA hC h h' w).1
  ABC_B h h' w := (H.relABC hβ hgA hgC hA hC h h' w).2.1
  ABC_C h h' w := (H.relABC hβ hgA hgC hA hC h h' w).2.2

end P1heCcPre

end Pre

end GWMemoir
