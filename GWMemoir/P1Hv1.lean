import GWMemoir.P1He14
import GWMemoir.P1He12
import GWMemoir.P1Hh6

/-!
# The relation of two twisted charts at a chain of three spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.  The maps of a
twisted chart at the chain `A – B – C` are `y ↦ M_{A(y)}(u(y))` over `a = 0` and the glued maps
`p1hhMap10`, `p1hhMap01`, `p1hhMap11`, with one cut of the twist in the middle of each neck.  The
relation `P1heCcRel` compares two untwisted (glued) maps with target maps `G_A`, `G_B`, `G_C` on the
three spheres.

* `p1hv1_cut`: the pointwise form of the comparison at one neck;
* `P1hvDom`: the conditions on the domain maps `D_A`, `D_B`, `D_C`, `E`;
* **`p1hv1_A`**, **`p1hv1_B`**, **`p1hv1_C`**, **`p1hv1_map10`**, **`p1hv1_map01`**,
  **`p1hv1_map11`**: for the target maps
  `p1hdG` of two twists and small gluing parameters the relation `P1heCcRel` is the equality of the
  twisted glued maps up to the domain maps, for each of the four types.  The values of the twists at
  the two nodes of the middle sphere are arbitrary.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. One neck -/

section Cut

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **The cut of a twist at one point.**  `w` is the image of `y`, and `z'` the image of the partner
point `c(a')/y`; the points are small in the coordinate of the sphere to which `y` does not
belong. -/
theorem p1hv1_cut {A A' : P1hdTw twoSpheres} {ρ ρ' : ℝ} (hA : P1hfFlat A ρ)
    (hA' : P1hfFlat A' ρ') {a a' : ℂ} (h : Real.exp (-Real.pi * glLength a) ≤ ρ)
    (h' : Real.exp (-Real.pi * glLength a') ≤ ρ') {y w z' : S2}
    (hc : w = p1ng1Inv (nodeSa_c a) z')
    (hd : p1heSide β a' y → z' ≠ -pt 2 ∧ ‖nodeU_chart z'‖ ≤ ρ)
    (hd' : ¬ p1heSide β a' y → w ≠ -pt 2 ∧ ‖nodeU_chart w‖ ≤ ρ) {v v' : S2}
    (h₁ : p1heSide β a' y → p1Mob (A'.c (Sum.inl y)) v' = p1Mob (A.c (Sum.inl w)) v)
    (h₂ : ¬ p1heSide β a' y → p1Mob (A'.c (Sum.inr (p1ng1Inv (nodeSa_c a') y))) v' =
      p1Mob (A.c (Sum.inr z')) v) :
    p1Mob (p1hfC A' a' y) v' = p1Mob (p1hfC A a w) v := by
  by_cases hs : p1heSide β a' y
  · obtain ⟨z1, z2⟩ := p1he_side_disc hβ h' hs
    obtain ⟨d1, d2⟩ := hd hs
    have e1 : p1hfC A' a' y = A'.c (Sum.inl y) := p1hfC_main hA' h' (by
      have := p1he_inv_far (a := a') z1 z2
      rwa [p1he_inv_inv] at this)
    have e2 : p1hfC A a w = A.c (Sum.inl w) := p1hfC_main hA h (by
      rw [hc]; exact p1he_inv_far d1 d2)
    rw [e1, e2]; exact h₁ hs
  · obtain ⟨y1, y2⟩ := p1he_not_side_disc hβ h' hs
    obtain ⟨d1, d2⟩ := hd' hs
    have e1 : p1hfC A' a' y = A'.c (Sum.inr (p1ng1Inv (nodeSa_c a') y)) := by
      rw [p1hfC_ghost hA' y1 y2, p1he_theta]
    have e2 : p1hfC A a w = A.c (Sum.inr z') := by
      rw [p1hfC_ghost hA d1 d2, p1he_theta, hc, p1he_inv_inv]
    rw [e1, e2]; exact h₂ hs

lemma p1hv1_Sc_inv (c : ℂ) (w : S2) : p1cgSc c w = p1ng1Inv (nodeSa_c c) (gwIso_R w) := by
  rw [p1cc_inv_eq, gwIso_R_R]

lemma p1hv1_inv_Sc (c : ℂ) (w : S2) : p1ng1Inv (nodeSa_c c) (p1cgSc c w) = gwIso_R w := by
  rw [p1hv1_Sc_inv, p1he_inv_inv]

end Cut

/-! ## 2. The domain maps -/

/-- **The conditions on the domain maps**: `D_B` in the coordinate of the glued sphere is `E`, the
maps on the two sides of an open neck are conjugate through the gluing identification, and the disc
of radius `r` at the nodes is mapped into the disc of radius `ρ`. -/
structure P1hvDom (DA DB DC E : S2 → S2) (a a' : ℂ × ℂ) (ρ r : ℝ) : Prop where
  compat : ∀ y, E (gwIso_R y) = gwIso_R (DB y)
  conj₁ : a.1 ≠ 0 → ∀ z, DA (p1ng1Inv (nodeSa_c a'.1) z) = p1ng1Inv (nodeSa_c a.1) (DB z)
  conj₂ : a.2 ≠ 0 → ∀ z, E (p1ng1Inv (nodeSa_c a'.2) z) = p1ng1Inv (nodeSa_c a.2) (DC z)
  dA : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r → DA y ≠ -pt 2 ∧ ‖nodeU_chart (DA y)‖ ≤ ρ
  dB : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r → DB y ≠ -pt 2 ∧ ‖nodeU_chart (DB y)‖ ≤ ρ
  dC : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r → DC y ≠ -pt 2 ∧ ‖nodeU_chart (DC y)‖ ≤ ρ
  dE : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r → E y ≠ -pt 2 ∧ ‖nodeU_chart (E y)‖ ≤ ρ

namespace P1hvDom

variable {DA DB DC E : S2 → S2} {a a' : ℂ × ℂ} {ρ r : ℝ}

/-- The domain map of the glued sphere in the coordinate of `A`. -/
lemma sc (H : P1hvDom DA DB DC E a a' ρ r) (h : a.1 ≠ 0) (w : S2) :
    p1cgSc a.1 (E w) = DA (p1cgSc a'.1 w) := by
  rw [p1hv1_Sc_inv a'.1, H.conj₁ h, p1cc_inv_eq, ← H.compat, gwIso_R_R]

lemma e_R (H : P1hvDom DA DB DC E a a' ρ r) (w : S2) : E w = gwIso_R (DB (gwIso_R w)) := by
  rw [← H.compat, gwIso_R_R]

end P1hvDom

/-! ## 3. The four types -/

section Rel

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {A A' : P1hdTw chain3.X} {ρ ρ' r : ℝ}
  {Pa : Type} {dA dB dC : Pa → p1Conf3} {κ : Pa} {E : S2 → S2} {a a' : ℂ × ℂ}
  {u u' : chain3.X.S → S2}

local notation "REL" => P1heCcRel β (p1hdG (p1hhCmp A 0) (p1hhCmp A' 0) dA κ)
  (p1hdG (p1hhCmp A 1) (p1hhCmp A' 1) dB κ) (p1hdG (p1hhCmp A 2) (p1hhCmp A' 2) dC κ)
  (p1Mob (dA κ)) (p1Mob (dB κ)) (p1Mob (dC κ)) E a a' u u'

lemma p1hv1_act (A : P1hdTw chain3.X) (u : chain3.X.S → S2) (v : Fin (chain3.k + 1)) (y : S2) :
    A.act u (NTSph.comp chain3.k v y) = p1Mob (p1hhCmp A v y) (u (NTSph.comp chain3.k v y)) := rfl

/-- The relation with the target map `p1hdG`, in the direction used here. -/
lemma p1hv1_hdG {c c' : S2 → p1Conf3} {cf : Pa → p1Conf3} {y v w : S2}
    (h : v = p1hdG c c' cf κ y w) : p1Mob (c' y) v = p1Mob (c (p1Mob (cf κ) y)) w :=
  p1he_hdG_iff.1 h

/-- On `A`, for `a₁ = 0`. -/
theorem p1hv1_A (H : REL) (h₁ : a.1 = 0) (y : S2) :
    A'.act u' (NTSph.comp chain3.k 0 y) = A.act u (NTSph.comp chain3.k 0 (p1Mob (dA κ) y)) := by
  have e := p1hv1_hdG (H.A h₁ y)
  rw [p1hv1_act, p1hv1_act]
  exact e

/-- On `C`, for `a₂ = 0`. -/
theorem p1hv1_C (H : REL) (h₂ : a.2 = 0) (y : S2) :
    A'.act u' (NTSph.comp chain3.k 2 y) = A.act u (NTSph.comp chain3.k 2 (p1Mob (dC κ) y)) := by
  have e := p1hv1_hdG (H.C h₂ y)
  rw [p1hv1_act, p1hv1_act]
  exact e

/-- On `B`, for `a₁ = a₂ = 0`. -/
theorem p1hv1_B (H : REL) (h₁ : a.1 = 0) (h₂ : a.2 = 0) (y : S2) :
    A'.act u' (NTSph.comp chain3.k 1 y) = A.act u (NTSph.comp chain3.k 1 (p1Mob (dB κ) y)) := by
  have e := p1hv1_hdG (H.B h₁ h₂ y)
  rw [p1hv1_act, p1hv1_act]
  exact e

variable (hA : P1hhFlat A ρ) (hA' : P1hhFlat A' ρ')
  (HD : P1hvDom (p1Mob (dA κ)) (p1Mob (dB κ)) (p1Mob (dC κ)) E a a' ρ r)

include hβ hA hA' HD in
/-- The cut at the first neck, on the glued sphere. -/
theorem p1hv1_first (h₁ : a.1 ≠ 0) (t : Real.exp (-Real.pi * glLength a.1) ≤ ρ)
    (t' : Real.exp (-Real.pi * glLength a'.1) ≤ ρ') (tr : Real.exp (-Real.pi * glLength a'.1) ≤ r)
    {w v v' : S2}
    (e₁ : p1heSide β a'.1 (p1cgSc a'.1 w) →
      v' = p1hdG (p1hhCmp A 0) (p1hhCmp A' 0) dA κ (p1cgSc a'.1 w) v)
    (e₂ : ¬ p1heSide β a'.1 (p1cgSc a'.1 w) →
      v' = p1hdG (p1hhCmp A 1) (p1hhCmp A' 1) dB κ (gwIso_R w) v) :
    p1Mob (p1hhC10 A' a'.1 (Sum.inl w)) v' = p1Mob (p1hhC10 A a.1 (Sum.inl (E w))) v := by
  have hy := p1hv1_inv_Sc a'.1 w
  rw [p1hhC10_inl, p1hhC10_inl]
  refine p1hv1_cut hβ hA.fst hA'.fst t t' (z' := p1Mob (dB κ) (gwIso_R w)) ?_ (fun hs => ?_)
    (fun hs => ?_) (fun hs => ?_) (fun hs => ?_)
  · rw [HD.e_R, p1hv1_Sc_inv, gwIso_R_R]
  · obtain ⟨z1, z2⟩ := p1he_side_disc hβ tr hs
    rw [hy] at z1 z2
    exact HD.dB _ z1 z2
  · obtain ⟨z1, z2⟩ := p1he_not_side_disc hβ tr hs
    rw [HD.sc h₁]
    exact HD.dA _ z1 z2
  · rw [HD.sc h₁]
    have e := p1hv1_hdG (e₁ hs)
    exact e
  · rw [hy]
    have e := p1hv1_hdG (e₂ hs)
    exact e

include hβ hA hA' HD in
/-- **The relation of the twisted maps over `a₁ ≠ 0 = a₂`.** -/
theorem p1hv1_map10 (H : REL) (h₁ : a.1 ≠ 0) (h₂ : a.2 = 0)
    (t : Real.exp (-Real.pi * glLength a.1) ≤ ρ) (t' : Real.exp (-Real.pi * glLength a'.1) ≤ ρ')
    (tr : Real.exp (-Real.pi * glLength a'.1) ≤ r) :
    (∀ w, p1hhMap10 A' β a'.1 u' (Sum.inl w) = p1hhMap10 A β a.1 u (Sum.inl (E w))) ∧
    ∀ w, p1hhMap10 A' β a'.1 u' (Sum.inr w) =
      p1hhMap10 A β a.1 u (Sum.inr (p1Mob (dC κ) w)) :=
  ⟨fun w => p1hv1_first hβ hA hA' HD h₁ t t' tr (H.AB_main h₁ h₂ w) (H.AB_ghost h₁ h₂ w),
    fun w => p1hv1_C H h₂ w⟩

include hβ hA hA' HD in
/-- **The relation of the twisted maps over `a₁ = 0 ≠ a₂`.** -/
theorem p1hv1_map01 (H : REL) (h₁ : a.1 = 0) (h₂ : a.2 ≠ 0)
    (t : Real.exp (-Real.pi * glLength a.2) ≤ ρ) (t' : Real.exp (-Real.pi * glLength a'.2) ≤ ρ')
    (tr : Real.exp (-Real.pi * glLength a'.2) ≤ r) :
    (∀ w, p1hhMap01 A' β a'.2 u' (Sum.inl w) =
      p1hhMap01 A β a.2 u (Sum.inl (p1Mob (dA κ) w))) ∧
    ∀ w, p1hhMap01 A' β a'.2 u' (Sum.inr w) =
      p1hhMap01 A β a.2 u (Sum.inr (p1Mob (dB κ) w)) := by
  refine ⟨fun w => p1hv1_A H h₁ w, fun w => ?_⟩
  change p1Mob (p1hfC (p1hhT2 A') a'.2 (gwIso_R w)) (p1NGl β a'.2 (p1cgW2 u') (gwIso_R w)) =
    p1Mob (p1hfC (p1hhT2 A) a.2 (gwIso_R (p1Mob (dB κ) w)))
      (p1NGl β a.2 (p1cgW2 u) (gwIso_R (p1Mob (dB κ) w)))
  rw [← HD.compat]
  refine p1hv1_cut hβ hA.snd hA'.snd t t'
    (z' := p1Mob (dC κ) (p1ng1Inv (nodeSa_c a'.2) (gwIso_R w))) ?_ (fun hs => ?_)
    (fun hs => ?_) (fun hs => ?_) (fun hs => ?_)
  · rw [← HD.conj₂ h₂, p1he_inv_inv]
  · obtain ⟨z1, z2⟩ := p1he_side_disc hβ tr hs
    exact HD.dC _ z1 z2
  · obtain ⟨z1, z2⟩ := p1he_not_side_disc hβ tr hs
    exact HD.dE _ z1 z2
  · have e := p1hv1_hdG (H.BC_main h₁ h₂ _ hs)
    rw [p1hhT2_inl, p1hhT2_inl, ← p1cg_R_eq_flip, ← p1cg_R_eq_flip, HD.compat, gwIso_R_R,
      gwIso_R_R]
    rw [gwIso_R_R, HD.compat] at e
    exact e
  · have e := p1hv1_hdG (H.BC_ghost h₁ h₂ _ hs)
    exact e

include hβ hA hA' HD in
/-- **The relation of the twisted maps over `a₁, a₂ ≠ 0`.** -/
theorem p1hv1_map11 (H : REL) (h₁ : a.1 ≠ 0) (h₂ : a.2 ≠ 0)
    (t₁ : Real.exp (-Real.pi * glLength a.1) ≤ ρ) (t₁' : Real.exp (-Real.pi * glLength a'.1) ≤ ρ')
    (tr₁ : Real.exp (-Real.pi * glLength a'.1) ≤ r)
    (t₂ : Real.exp (-Real.pi * glLength a.2) ≤ ρ) (t₂' : Real.exp (-Real.pi * glLength a'.2) ≤ ρ')
    (tr₂ : Real.exp (-Real.pi * glLength a'.2) ≤ r) (c : ‖nodeSa_c a.1‖ ≤ 1)
    (c' : ‖nodeSa_c a'.1‖ ≤ 1) (w : S2) :
    p1hhMap11 A' β a'.1 a'.2 u' w = p1hhMap11 A β a.1 a.2 u (E w) := by
  unfold p1hhMap11
  rw [p1hhC11_eq hA' t₁', p1hhC11_eq hA t₁]
  refine p1hv1_cut hβ (p1hh_flat10 hA t₁ c) (p1hh_flat10 hA' t₁' c') t₂ t₂'
    (z' := p1Mob (dC κ) (p1ng1Inv (nodeSa_c a'.2) w)) ?_ (fun hs => ?_)
    (fun hs => ?_) (fun hs => ?_) (fun hs => ?_)
  · rw [← HD.conj₂ h₂, p1he_inv_inv]
  · obtain ⟨z1, z2⟩ := p1he_side_disc hβ tr₂ hs
    exact HD.dC _ z1 z2
  · obtain ⟨z1, z2⟩ := p1he_not_side_disc hβ tr₂ hs
    exact HD.dE _ z1 z2
  · exact p1hv1_first hβ hA hA' HD h₁ t₁ t₁' tr₁ (fun h => H.ABC_A h₁ h₂ w h)
      fun h => H.ABC_B h₁ h₂ w h hs
  · have e := p1hv1_hdG (H.ABC_C h₁ h₂ w hs)
    exact e

end Rel

end GWMemoir
