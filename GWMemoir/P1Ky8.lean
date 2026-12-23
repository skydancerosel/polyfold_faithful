import GWMemoir.P1Ky7

/-!
# Glued maps and glued forms on a chain, read on the three spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and §4.4.

* `P1kyNa.gl_own`: the form glued in the chart at `e₂` satisfies `GWMemoir.P1kyGl`;
* `P1kyNa.mp_gl`: the map glued in the charts at the nodal values, on the parts which are used;
* `P1kyHc`, **`P1kyNa.hc`**: the memoir's hat gluing on the three spheres; `p1ky_hat_eq`: the hat
  gluing at a point depends on the data at the two points which are glued there;
* `P1kyNa.exists_hat`: the hat gluing exists.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Asm

variable {a : ℂ × ℂ} (L : P1kyLg a)

include L in
/-- **A form on the first glued sphere, seen from `A` and `B`.** -/
lemma p1ky_asm (h₁ : a.1 ≠ 0) {P Ψ : Form E2 sphere3}
    (hΨ : ∀ y, a.2 = 0 ∨ zyB a.2 y = 1 → Ψ y = zwPull (p1byS2 a.1) P y) :
    (∀ z ∈ p1bxWp a.1, zwPull (t4kI a.1) (p1byRot Ψ) z = P z) ∧
      (∀ w, -1 / 2 ≤ p1nsHt w → p1byRot Ψ w = zwPull (t4kI a.1) P w) ∧
      ∀ z, a.2 = 0 ∨ zyB a.2 z = 1 → Ψ z = p1byRot (zwPull (t4kI a.1) P) z := by
  have ha : a.1 ∈ t4kΛ := ⟨h₁, L.half₁⟩
  have k : ∀ w, a.2 = 0 ∨ zyB a.2 (gwIso_R w) = 1 → p1byRot Ψ w = zwPull (t4kI a.1) P w :=
    fun w hw => (p1ky_rot_eq (hΨ _ hw)).trans (by rw [p1buc7_S ha, p1byRot_rot])
  refine ⟨fun z hz => ?_, fun w hh => k w (p1ky_u2 L hh), fun z hz => ?_⟩
  · rw [p1ky_pull_eq (k _ (p1ky_u1 L h₁ hz)), zwPull_I_I ha]
  · rw [hΨ z hz, p1buc7_S ha]

end Asm

section Own

variable {T : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2}
  {a : ℂ × ℂ} {N : P1kyNf} (L : P1kyLg a) {U : chain3.X.S → S2}
  (hB : ∀ w, p1cgCmp U 1 w ∈ (φp).source) (hC : ∀ w, p1cgCmp U 2 w ∈ (φp).source)

include L hB hC in
/-- **The form glued in the chart at `e₂`.** -/
theorem P1kyNa.gl_own (h : P1kyNa T τ ψ₁ ψ₂ a N) (Φ : Form E2 chain3.X) :
    P1kyGl a U Φ (N.cp (N.own U Φ)) := by
  have low1 : ∀ z : S2, -1 / 2 ≤ p1nsHt z → p1byRot (p1bucMf a.1 (p1cgW1 U) (p1byPull0 Φ)) z =
      p1byRot (p1byCmp 1 Φ) z := fun z hh =>
    p1ky_rot_eq (p1buc6_far' L.half₁ (hB _) (p1ky_u3 L hh).2)
  have low2 : ∀ w : S2, -1 / 2 ≤ p1nsHt w →
      p1byRot (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ)) w = p1byCmp 1 Φ w := fun w hh =>
    (p1ky_rot_eq (ζ := p1byRot (p1byCmp 1 Φ)) (p1buc6_far (p1ky_u2 L hh))).trans
      (congrFun (p1byRot_rot _) w)
  cases h with
  | n00 h₁ h₂ =>
    change P1kyGl a U Φ ((p1kyNf00 T τ).cp Φ)
    rw [p1ky_cp00]
    exact ⟨fun z _ => p1buc6_far (Or.inl h₁), fun w _ _ => congrFun (p1buc6_Mf0 h₁) w,
      fun z _ _ => p1buc6_far (Or.inl h₂), fun w _ => congrFun (p1buc6_Mf0 h₂) w⟩
  | n01 h₁ h₂ hm =>
    have e := p1ky_cp01 (T := T) (τ := τ) (ψ₂ := ψ₂) hm (p1byCmp 0 Φ)
      (p1byRot (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ)))
    refine Eq.subst (motive := P1kyGl a U Φ) e.symm ⟨fun z _ => p1buc6_far (Or.inl h₁),
      fun w _ hh => (congrFun (p1buc6_Mf0 h₁) w).trans (low2 w hh).symm,
      fun z _ _ => (congrFun (p1byRot_rot _) z).symm, fun w _ => ?_⟩
    change _ = zwPull (t4kI a.2) (p1byRot (p1byRot _)) w
    rw [p1byRot_rot, p1buc6_Mf1 h₂]
  | n10 h₁ h₂ hm =>
    have e := p1ky_cp10 (T := T) (τ := τ) (ψ₁ := ψ₁) hm
      (zwPull (p1byS2 a.1) (p1bucPf a.1 (p1cgW1 U) (p1byPull0 Φ))) (p1byCmp 2 Φ)
    obtain ⟨k1, k2, k3⟩ := p1ky_asm L h₁ (P := p1bucPf a.1 (p1cgW1 U) (p1byPull0 Φ)) fun _ _ => rfl
    refine Eq.subst (motive := P1kyGl a U Φ) e.symm ⟨fun z hz => (k1 z hz).symm,
      fun w _ hh => ?_, fun z _ hh => ?_, fun w _ => congrFun (p1buc6_Mf0 h₂) w⟩
    · rw [p1buc6_Mf1 h₁]; exact (k2 w hh).symm
    · change _ = p1byRot (p1byRot _) z
      rw [p1byRot_rot, k3 z (Or.inl h₂), ← p1buc6_Mf1 h₁, low1 z hh]
      exact p1buc6_far (Or.inl h₂)
  | n11 h₁ h₂ hm =>
    have e := p1ky_cp11 (T := T) (τ := τ) (ψ₁ := ψ₁) (ψ₂ := ψ₂) hm (p1bucGl a.1 a.2 U Φ)
    obtain ⟨k1, k2, k3⟩ := p1ky_asm L h₁ (P := p1bucPf a.1 (p1cgW1 U) (p1byPull0 Φ))
      (Ψ := p1bucGl a.1 a.2 U Φ) fun _ hy => p1buc6_far hy
    have near : ∀ y : S2, P1byNr y → p1bucGl a.1 a.2 U Φ y =
        p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ) y :=
      fun y hy => (p1buc7_near ⟨h₁, L.half₁⟩ hB L.half₂ hy).2
    refine Eq.subst (motive := P1kyGl a U Φ) e.symm ⟨fun z hz => (k1 z hz).symm,
      fun w _ hh => ?_, fun z _ hh => ?_, fun w hw => ?_⟩
    · rw [p1buc6_Mf1 h₁]; exact (k2 w hh).symm
    · change _ = p1byRot (p1byRot _) z
      rw [p1byRot_rot]
      by_cases hn : 0 < p1nsHt z
      · exact (near z (p1by_nr_ht hn)).symm
      · have hl := p1ky_lowP L.len₂ (z := z) (by linarith)
        rw [k3 z hl, ← p1buc6_Mf1 h₁, low1 z hh]
        exact p1buc6_far hl
    · rw [p1buc6_Mf1 h₂]
      exact (p1ky_pull_eq (near _ (p1ky_u4 L h₂ hw))).symm

end Own

/-! ## 2. The map glued in the charts at the nodal values -/

open Classical in
/-- The glued map on the first sphere. -/
def p1kyGP (ψ : OpenPartialHomeomorph S2 E2) (b : ℂ) (W : twoSpheres.S → S2) (z : S2) : S2 :=
  if b = 0 then W (Sum.inl z) else p1kjGl ψ stdCutoff b W z

open Classical in
/-- The glued map on the second sphere. -/
def p1kyGM (ψ : OpenPartialHomeomorph S2 E2) (b : ℂ) (W : twoSpheres.S → S2) (w : S2) : S2 :=
  if b = 0 then W (Sum.inr w) else p1kjGl ψ stdCutoff b W (t4kI b w)

section Gl

variable {ψ : OpenPartialHomeomorph S2 E2} {b : ℂ} {W W' : twoSpheres.S → S2} {z w : S2}

lemma p1kyGP0 (h : b = 0) : p1kyGP ψ b W z = W (Sum.inl z) := if_pos h
lemma p1kyGP1 (h : b ≠ 0) : p1kyGP ψ b W z = p1kjGl ψ stdCutoff b W z := if_neg h
lemma p1kyGM0 (h : b = 0) : p1kyGM ψ b W w = W (Sum.inr w) := if_pos h
lemma p1kyGM1 (h : b ≠ 0) : p1kyGM ψ b W w = p1kjGl ψ stdCutoff b W (t4kI b w) := if_neg h

lemma p1kyGP_far (h : b = 0 ∨ zyB b z = 1) : p1kyGP ψ b W z = W (Sum.inl z) := by
  by_cases h0 : b = 0
  · exact p1kyGP0 h0
  · rw [p1kyGP1 h0, p1kwGl_one (h.resolve_left h0)]

lemma p1kyGM_far (hb : ‖b‖ < 1 / 2) (h : b = 0 ∨ zyB b (t4kI b w) = 0) :
    p1kyGM ψ b W w = W (Sum.inr w) := by
  by_cases h0 : b = 0
  · exact p1kyGM0 h0
  · rw [p1kyGM1 h0, p1kwGl_zero ⟨h0, hb⟩ (h.resolve_left h0), t4kI_invol ⟨h0, hb⟩]

/-- The glued map at `y` depends on the values at `y` and at `I_b y`. -/
lemma p1kwGl_congr (hb : b ∈ t4kΛ) {y : S2}
    (h1 : zyB b y ≠ 0 → W (Sum.inl y) = W' (Sum.inl y))
    (h2 : zyB b y ≠ 1 → W (Sum.inr (t4kI b y)) = W' (Sum.inr (t4kI b y))) :
    p1kjGl ψ stdCutoff b W y = p1kjGl ψ stdCutoff b W' y := by
  by_cases e1 : zyB b y = 1
  · rw [p1kwGl_one e1, p1kwGl_one e1, h1 (by rw [e1]; exact one_ne_zero)]
  by_cases e0 : zyB b y = 0
  · rw [p1kwGl_zero hb e0, p1kwGl_zero hb e0, h2 e1]
  · rw [p1kwGl_mid hb e0 e1, p1kwGl_mid hb e0 e1, h1 e0, h2 e1]

end Gl

section Map

variable {T : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2}
  {a : ℂ × ℂ} {N : P1kyNf} (L : P1kyLg a) (u : chain3.X.S → S2)

include L in
/-- The map of type `10` near the second node. -/
lemma p1ky_gl10_inl (h₁ : a.1 ≠ 0) {z : S2} (hh : -1 / 2 ≤ p1nsHt z) :
    p1kjGl10 ψ₁ u a.1 (Sum.inl z) = p1cgW2 u (Sum.inl z) := by
  have ha : a.1 ∈ t4kΛ := ⟨h₁, L.half₁⟩
  change p1kjGl ψ₁ stdCutoff a.1 (p1cgW1 u) (p1byS2 a.1 z) = _
  rw [p1buc7_S_pt ha, p1kwGl_zero ha ((p1ky_u3 L hh).2.resolve_left h₁), t4kI_invol ha]
  exact congrArg (p1cgCmp u 1) (p1cg_R_eq_flip z)

include L in
/-- **The map glued in the charts at the nodal values.** -/
theorem P1kyNa.mp_gl (h : P1kyNa T τ ψ₁ ψ₂ a N) :
    P1kyMp a (fun z => N.gl u (N.pA z)) (fun z => N.gl u (N.pB z)) (fun z => N.gl u (N.pC z))
      (p1kyGP ψ₁ a.1 (p1cgW1 u)) (p1kyGM ψ₁ a.1 (p1cgW1 u)) (p1kyGP ψ₂ a.2 (p1cgW2 u))
      (p1kyGM ψ₂ a.2 (p1cgW2 u)) := by
  have fl : ∀ z : S2, p1cgCmp u 1 (gwIso_R z) = p1cgW2 u (Sum.inl z) := fun z =>
    congrArg (p1cgCmp u 1) (p1cg_R_eq_flip z)
  have r1 : ∀ w : S2, -1 / 2 ≤ p1nsHt w → p1kyGP ψ₂ a.2 (p1cgW2 u) (gwIso_R w) = p1cgCmp u 1 w :=
    fun w hh => by rw [p1kyGP_far (p1ky_u2 L hh), ← fl, gwIso_R_R]
  have r2 : ∀ z : S2, -1 / 2 ≤ p1nsHt z →
      p1kyGM ψ₁ a.1 (p1cgW1 u) (gwIso_R z) = p1cgW2 u (Sum.inl z) :=
    fun z hh => (p1kyGM_far L.half₁ (p1ky_u3 L hh).2).trans (fl z)
  cases h with
  | n00 h₁ h₂ =>
    exact ⟨fun z _ => (p1kyGP0 (W := p1cgW1 u) h₁).symm,
      fun w _ _ => (p1kyGM0 (W := p1cgW1 u) h₁).symm,
      fun z _ _ => (fl z).trans (p1kyGP0 (W := p1cgW2 u) h₂).symm,
      fun w _ => (p1kyGM0 (W := p1cgW2 u) h₂).symm⟩
  | n01 h₁ h₂ hm =>
    refine ⟨fun z _ => (p1kyGP0 (W := p1cgW1 u) h₁).symm, fun w _ hh => ?_, fun z _ _ => ?_,
      fun w _ => ?_⟩
    · change p1kjGl ψ₂ stdCutoff a.2 (p1cgW2 u) (gwIso_R w) = _
      rw [← p1kyGP1 h₂, r1 w hh, p1kyGM0 h₁]; rfl
    · change p1kjGl ψ₂ stdCutoff a.2 (p1cgW2 u) (gwIso_R (gwIso_R z)) = _
      rw [gwIso_R_R, p1kyGP1 h₂]
    · change p1kjGl ψ₂ stdCutoff a.2 (p1cgW2 u) (gwIso_R (gwIso_R (t4kI a.2 w))) = _
      rw [gwIso_R_R, p1kyGM1 h₂]
  | n10 h₁ h₂ hm =>
    refine ⟨fun z _ => ?_, fun w _ _ => ?_, fun z _ hh => ?_,
      fun w _ => (p1kyGM0 (W := p1cgW2 u) h₂).symm⟩
    · change p1kjGl ψ₁ stdCutoff a.1 (p1cgW1 u) (p1byS2 a.1 (gwIso_R (t4kI a.1 z))) = _
      rw [p1ky_S_r h₁ L.half₁, t4kI_invol ⟨h₁, L.half₁⟩, p1kyGP1 h₁]
    · change p1kjGl ψ₁ stdCutoff a.1 (p1cgW1 u) (p1byS2 a.1 (gwIso_R w)) = _
      rw [p1ky_S_r h₁ L.half₁, p1kyGM1 h₁]
    · change p1kjGl ψ₁ stdCutoff a.1 (p1cgW1 u) (p1byS2 a.1 (gwIso_R (gwIso_R z))) = _
      rw [p1ky_S_r h₁ L.half₁, ← p1kyGM1 h₁, r2 z hh, p1kyGP0 h₂]
  | n11 h₁ h₂ hm =>
    have low : ∀ y : S2, zyB a.2 y = 1 → p1kjGl11 ψ₁ ψ₂ u a.1 a.2 y =
        p1kjGl ψ₁ stdCutoff a.1 (p1cgW1 u) (p1byS2 a.1 y) := fun y hy => p1kwGl_one hy
    have near : ∀ y : S2, 0 < p1nsHt y → p1kjGl11 ψ₁ ψ₂ u a.1 a.2 y =
        p1kjGl ψ₂ stdCutoff a.2 (p1cgW2 u) y := fun y hy =>
      p1kwGl_congr ⟨h₂, L.half₂⟩ (fun _ => p1ky_gl10_inl L u h₁ (by linarith)) fun _ => rfl
    refine ⟨fun z hz => ?_, fun w _ hh => ?_, fun z _ hh => ?_, fun w hw => ?_⟩
    · change p1kjGl11 ψ₁ ψ₂ u a.1 a.2 (gwIso_R (t4kI a.1 z)) = _
      rw [low _ ((p1ky_u1 L h₁ hz).resolve_left h₂), p1ky_S_r h₁ L.half₁,
        t4kI_invol ⟨h₁, L.half₁⟩, p1kyGP1 h₁]
    · change p1kjGl11 ψ₁ ψ₂ u a.1 a.2 (gwIso_R w) = _
      rw [low _ ((p1ky_u2 L hh).resolve_left h₂), p1ky_S_r h₁ L.half₁, p1kyGM1 h₁]
    · change p1kjGl11 ψ₁ ψ₂ u a.1 a.2 (gwIso_R (gwIso_R z)) = _
      by_cases hn : 0 < p1nsHt z
      · rw [gwIso_R_R, near z hn, p1kyGP1 h₂]
      · have hl := p1ky_lowP L.len₂ (z := z) (by linarith)
        rw [low _ (by rw [gwIso_R_R]; exact hl.resolve_left h₂), p1ky_S_r h₁ L.half₁,
          ← p1kyGM1 h₁, r2 z hh, p1kyGP_far hl]
    · change p1kjGl11 ψ₁ ψ₂ u a.1 a.2 (t4kI a.2 w) = _
      rw [near _ (by linarith [p1ky_high (L.len₂ h₂) (hw.resolve_left h₂)]), p1kyGM1 h₂]

end Map

/-! ## 3. The hat gluing -/

/-- **The hat gluing at a point** depends on the data at the two points which are glued there. -/
theorem p1ky_hat_eq {T : P1hdTw twoSpheres} {ψ : OpenPartialHomeomorph S2 E2} {S : ℝ} {c₀ : p1Conf3}
    {r : ℝ} {u u' : twoSpheres.S → S2} (H : P1kwNb T ψ S c₀ r u) {b : ℂ} (hb : b ∈ t4kΛ)
    (hR : 2 * S + 8 ≤ glLength b) {ξ ξ' : Form E2 twoSpheres} {Ξ Ξ' : Form E2 sphere3}
    (h : P1kwHat ψ b u ξ Ξ) (h' : P1kwHat ψ b u' ξ' Ξ') {y : S2}
    (e1 : zyB b y ≠ 0 → u (Sum.inl y) = u' (Sum.inl y) ∧ ξ (Sum.inl y) = ξ' (Sum.inl y))
    (e2 : zyB b y ≠ 1 → u (Sum.inr (t4kI b y)) = u' (Sum.inr (t4kI b y)) ∧
      ξ (Sum.inr (t4kI b y)) = ξ' (Sum.inr (t4kI b y))) : Ξ y = Ξ' y := by
  by_cases h1 : zyB b y = 1
  · rw [h.one y h1, h'.one y h1, (e1 (by rw [h1]; exact one_ne_zero)).2]
  have ep : zwPull (t4kI b) (zwSide Sum.inr ξ) y = zwPull (t4kI b) (zwSide Sum.inr ξ') y :=
    p1ky_pull_eq (e2 h1).2
  by_cases h0 : zyB b y = 0
  · rw [h.zero y h0, h'.zero y h0, ep]
  obtain ⟨p, rfl, -, -, -, -, hs⟩ := H.mid hb hR h0 h1
  have eg : p1kjGl ψ stdCutoff b u (zyPS p) = p1kjGl ψ stdCutoff b u' (zyPS p) :=
    p1kwGl_congr hb (fun h => (e1 h).1) fun h => (e2 h).1
  have k := h.mid p h0 h1
  have k' := h'.mid p h0 h1
  have a' := h'.anti (zyPS p)
  rw [← eg] at a' k'
  rw [← (e1 h0).1, ← (e1 h0).2, ← (e2 h1).1, ← ep] at k'
  exact p1kw_anti_eq (h.anti _) a' (p1kw_DS_ne p) (p1kj_atlas_inj H.atlas hs (k.trans k'.symm))

/-- **The memoir's hat gluing on the three spheres**: at the first node it is the hat gluing of
`(ξ_A, ξ_B)`, at the second node the hat gluing of a pair which is `(ξ_B ∘ dr, ξ_C)` on the part
which is used. -/
structure P1kyHc (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2) (a : ℂ × ℂ) (u : chain3.X.S → S2)
    (ξ Θ : Form E2 chain3.X) : Prop where
  n₁ : ∃ ΞP ΞM, P1kwHats ψ₁ a.1 (p1cgW1 u) (p1byPull0 ξ) ΞP ΞM ∧
    (∀ z ∈ p1bxWp a.1, p1byCmp 0 Θ z = ΞP z) ∧
    ∀ w ∈ p1bxWm a.1, -1 / 2 ≤ p1nsHt w → p1byCmp 1 Θ w = ΞM w
  n₂ : ∃ u' ξ' ΞP ΞM, P1kwHats ψ₂ a.2 u' ξ' ΞP ΞM ∧
    (∀ z : S2, -1 / 2 ≤ p1nsHt z → u' (Sum.inl z) = p1cgW2 u (Sum.inl z) ∧
      ξ' (Sum.inl z) = p1byPull1 ξ (Sum.inl z)) ∧
    (∀ w : S2, u' (Sum.inr w) = p1cgW2 u (Sum.inr w) ∧ ξ' (Sum.inr w) = p1byPull1 ξ (Sum.inr w)) ∧
    (∀ z ∈ p1bxWp a.2, -1 / 2 ≤ p1nsHt z → p1byRot (p1byCmp 1 Θ) z = ΞP z) ∧
    ∀ w ∈ p1bxWm a.2, p1byCmp 2 Θ w = ΞM w

section Hc

variable {T : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2}
  {a : ℂ × ℂ} {N : P1kyNf} (L : P1kyLg a) {u : chain3.X.S → S2} {ξ : Form E2 chain3.X}

lemma p1ky_hats0 {ψ : OpenPartialHomeomorph S2 E2} {b : ℂ} (h : b = 0) (u : twoSpheres.S → S2)
    (α β : Form E2 sphere3) : P1kwHats ψ b u (p1byTwo α β) α β :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun h' => absurd h h'⟩

lemma p1ky_hats1 {ψ : OpenPartialHomeomorph S2 E2} {b : ℂ} (h : b ≠ 0) {u : twoSpheres.S → S2}
    {ξ : Form E2 twoSpheres} {Ξ : Form E2 sphere3} (hh : P1kwHat ψ b u ξ Ξ) :
    P1kwHats ψ b u ξ Ξ (zwPull (t4kI b) Ξ) :=
  ⟨fun h' => absurd h' h, fun _ => ⟨hh, rfl⟩⟩

include L in
/-- The first glued form near the second node. -/
lemma p1ky_hat_low (h₁ : a.1 ≠ 0) {Ξ₁ : Form E2 sphere3}
    (h : P1kwHat ψ₁ a.1 (p1cgW1 u) (p1byPull0 ξ) Ξ₁) {z : S2} (hh : -1 / 2 ≤ p1nsHt z) :
    zwPull (p1byS2 a.1) Ξ₁ z = p1byRot (p1byCmp 1 ξ) z := by
  have ha : a.1 ∈ t4kΛ := ⟨h₁, L.half₁⟩
  rw [p1buc7_S ha]
  refine p1ky_rot_eq ?_
  rw [p1ky_pull_eq (h.zero _ ((p1ky_u3 L hh).2.resolve_left h₁)), zwPull_I_I ha]
  rfl

include L in
/-- **The memoir's hat gluing on the glued surface, read on the three spheres.** -/
theorem P1kyNa.hc (h : P1kyNa T τ ψ₁ ψ₂ a N) {Ξ : Form E2 N.Y} (hh : N.hat u ξ Ξ) :
    P1kyHc ψ₁ ψ₂ a u ξ (N.cp Ξ) := by
  cases h with
  | n00 h₁ h₂ =>
    obtain rfl : Ξ = ξ := hh
    refine Eq.subst (motive := P1kyHc ψ₁ ψ₂ a u Ξ) (p1ky_cp00 (T := T) (τ := τ) Ξ).symm
      ⟨⟨_, _, p1ky_hats0 h₁ _ (p1byCmp 0 Ξ) (p1byCmp 1 Ξ), fun _ _ => rfl, fun _ _ _ => rfl⟩,
        _, _, _, _, p1ky_hats0 h₂ (p1cgW2 u) (p1byRot (p1byCmp 1 Ξ)) (p1byCmp 2 Ξ),
        fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | n01 h₁ h₂ hm =>
    obtain ⟨Ξ₂, k, rfl⟩ := hh
    have hr : ∀ w : S2, -1 / 2 ≤ p1nsHt w → p1byRot Ξ₂ w = p1byCmp 1 ξ w := fun w hw =>
      (p1ky_rot_eq (ζ := p1byRot (p1byCmp 1 ξ)) (k.one _ ((p1ky_u2 L hw).resolve_left h₂))).trans
        (congrFun (p1byRot_rot _) w)
    refine Eq.subst (motive := P1kyHc ψ₁ ψ₂ a u ξ)
      (p1ky_cp01 (T := T) (τ := τ) (ψ₂ := ψ₂) hm (p1byCmp 0 ξ) (p1byRot Ξ₂)).symm
      ⟨⟨_, _, p1ky_hats0 h₁ _ (p1byCmp 0 ξ) (p1byCmp 1 ξ), fun _ _ => rfl, fun w _ hw => hr w hw⟩,
        _, _, _, _, p1ky_hats1 h₂ k, fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
        fun z _ _ => congrFun (p1byRot_rot Ξ₂) z, fun w _ => ?_⟩
    change zwPull (t4kI a.2) (p1byRot (p1byRot Ξ₂)) w = _
    rw [p1byRot_rot]
  | n10 h₁ h₂ hm =>
    obtain ⟨Ξ₁, k, rfl⟩ := hh
    obtain ⟨k1, k2, k3⟩ := p1ky_asm L h₁ (P := Ξ₁) fun _ _ => rfl
    exact Eq.subst (motive := P1kyHc ψ₁ ψ₂ a u ξ)
      (p1ky_cp10 (T := T) (τ := τ) (ψ₁ := ψ₁) hm (zwPull (p1byS2 a.1) Ξ₁) (p1byCmp 2 ξ)).symm
      ⟨⟨_, _, p1ky_hats1 h₁ k, k1, fun w _ hw => k2 w hw⟩,
        _, _, _, _, p1ky_hats0 h₂ (p1cgW2 u) (p1byRot (p1byCmp 1 ξ)) (p1byCmp 2 ξ),
        fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
        fun z _ hz => (congrFun (p1byRot_rot _) z).trans (p1ky_hat_low L h₁ k hz), fun _ _ => rfl⟩
  | n11 h₁ h₂ hm =>
    obtain ⟨Ξ₁, k, k'⟩ := hh
    obtain ⟨k1, k2, k3⟩ := p1ky_asm L h₁ (P := Ξ₁) (Ψ := Ξ) fun y hy =>
      k'.one y (hy.resolve_left h₂)
    exact Eq.subst (motive := P1kyHc ψ₁ ψ₂ a u ξ)
      (p1ky_cp11 (T := T) (τ := τ) (ψ₁ := ψ₁) (ψ₂ := ψ₂) hm Ξ).symm
      ⟨⟨_, _, p1ky_hats1 h₁ k, k1, fun w _ hw => k2 w hw⟩,
        _, _, _, _, p1ky_hats1 h₂ k', fun z hz => ⟨p1ky_gl10_inl L u h₁ hz, p1ky_hat_low L h₁ k hz⟩,
        fun _ => ⟨rfl, rfl⟩, fun z _ _ => congrFun (p1byRot_rot Ξ) z, fun _ _ => rfl⟩

/-! ## 4. Existence -/

variable {S₁ S₂ : ℝ} {c₁ c₂ : p1Conf3} {r₁ r₂ : ℝ}

/-- The data near a node for another map with the same values there. -/
lemma P1kwNb.congr' {T : P1hdTw twoSpheres} {ψ : OpenPartialHomeomorph S2 E2} {S : ℝ} {c₀ : p1Conf3}
    {r : ℝ} {u u' : twoSpheres.S → S2} (H : P1kwNb T ψ S c₀ r u)
    (e : ∀ z : S2, 999 / 1000 < p1nsHt z → u' (Sum.inl z) = u (Sum.inl z) ∧
      u' (Sum.inr z) = u (Sum.inr z)) : P1kwNb T ψ S c₀ r u' where
  hS := H.hS
  atlas := H.atlas
  tw := H.tw
  ball := H.ball
  src z hz := by
    obtain ⟨e1, e2⟩ := e z ((p1ky_Hs H.hS).trans hz)
    rw [e1, e2]; exact H.src z hz

include L in
/-- **The hat gluing exists.** -/
theorem P1kyNa.exists_hat (h : P1kyNa T τ ψ₁ ψ₂ a N)
    (H₁ : P1kwNb (p1hhT1 T) ψ₁ S₁ c₁ r₁ (p1cgW1 u)) (H₂ : P1kwNb (p1hhT2 T) ψ₂ S₂ c₂ r₂ (p1cgW2 u))
    (hl₁ : a.1 ≠ 0 → 2 * S₁ + 8 ≤ glLength a.1) (hl₂ : a.2 ≠ 0 → 2 * S₂ + 8 ≤ glLength a.2)
    (hξ : ∀ v (z : S2), p1byCmp v ξ z ∈ sphere3.antiLinearForms jStd (p1cgCmp u v z) z) :
    ∃ Ξ, N.hat u ξ Ξ := by
  have hr : ∀ z : S2, p1byRot (p1byCmp 1 ξ) z ∈
      sphere3.antiLinearForms jStd (p1cgW2 u (Sum.inl z)) z := fun z => by
    have k := p1ky_rot_anti (hξ 1 (gwIso_R z))
    rwa [show p1cgCmp u 1 (gwIso_R z) = p1cgW2 u (Sum.inl z) from
      congrArg (p1cgCmp u 1) (p1cg_R_eq_flip z)] at k
  cases h with
  | n00 h₁ h₂ => exact ⟨ξ, rfl⟩
  | n01 h₁ h₂ hm =>
    obtain ⟨Ξ, k⟩ := H₂.exists_hat (ξ := p1byPull1 ξ) ⟨h₂, L.half₂⟩ (hl₂ h₂) hr (hξ 2)
    exact ⟨_, Ξ, k, rfl⟩
  | n10 h₁ h₂ hm =>
    obtain ⟨Ξ, k⟩ := H₁.exists_hat (ξ := p1byPull0 ξ) ⟨h₁, L.half₁⟩ (hl₁ h₁) (hξ 0) (hξ 1)
    exact ⟨_, Ξ, k, rfl⟩
  | n11 h₁ h₂ hm =>
    have ha : a.1 ∈ t4kΛ := ⟨h₁, L.half₁⟩
    obtain ⟨Ξ, k⟩ := H₁.exists_hat (ξ := p1byPull0 ξ) ha (hl₁ h₁) (hξ 0) (hξ 1)
    have H₂' : P1kwNb (p1hhT2 T) ψ₂ S₂ c₂ r₂ (p1kjGl10 ψ₁ u a.1) :=
      H₂.congr' fun z hz => ⟨p1ky_gl10_inl L u h₁ (by linarith), rfl⟩
    obtain ⟨Ξ', k'⟩ := H₂'.exists_hat (ξ := p1byTwo (zwPull (p1byS2 a.1) Ξ) (p1byCmp 2 ξ))
      ⟨h₂, L.half₂⟩ (hl₂ h₂) (fun z => by
        change zwPull (p1byS2 a.1) Ξ z ∈ sphere3.antiLinearForms jStd
          (p1kjGl ψ₁ stdCutoff a.1 (p1cgW1 u) (p1byS2 a.1 z)) z
        rw [p1buc7_S ha, p1buc7_S_pt ha]
        exact p1ky_rot_anti (p1kw_pull_anti (k.anti _))) (hξ 2)
    exact ⟨Ξ', Ξ, k, k'⟩

end Hc

end GWMemoir
