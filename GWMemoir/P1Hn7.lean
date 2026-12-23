import GWMemoir.P1Hn6
import GWMemoir.P1BunU13
import GWMemoir.P1He12

/-!
# The glued forms of the corner charts, for target maps depending on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` at the centres `y ↦ M_{c(y)}(u₀(y))`.

The conditions of `GWMemoir.P1BunU7` and `GWMemoir.P1BunU8` with the changes of target `g_A`, `g_B`
at the first and `g_E`, `g_C` at the second node, as functions of the point.

* `P1hnGcp`: the compatibility of the four families; `p1hnGT`: the family on the sphere over
  `a₁ ≠ 0`;
* `P1hnCond`: the conditions on the components of a form over the target; **`P1hnCond.mainA`**,
  **`P1hnCond.mainC`**, **`P1hnCond.main0`**, **`P1hnCond.main1`**: they give
  `⊕_{a'} Φ' = dg (⊕_a Φ) dE` for all four types of `(a₁, a₂)`;
* `P1hnPcs`, **`P1hnPcs.cond`**: the pieces of the pulled-back form fulfil the conditions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The families -/

/-- **The compatibility of the changes of target** `g_A`, `g_B` at the first node and `g_E`,
`g_C` at
the second one, for the target parameters `a'`: they agree at partner points, and on `B` away from
the nodes. -/
structure P1hnGcp (gA gB gE gC : S2 → HolAutS2) (a' : ℂ × ℂ) : Prop where
  c₁ : a'.1 ≠ 0 → ∀ w, gB w = gA (t4kI a'.1 w)
  c₂ : a'.2 ≠ 0 → ∀ w, gC w = gE (t4kI a'.2 w)
  mid : ∀ z, p1nsHt z ≤ 1 / 2 → (a'.1 = 0 ∨ -1 / 2 ≤ p1nsHt z) → gE z = gB (gwIso_R z)

open Classical in
/-- The change of target on the sphere over `a₁ ≠ 0`. -/
def p1hnGT (gA gE : S2 → HolAutS2) (a₁ : ℂ) (z : S2) : HolAutS2 :=
  if 1 / 8 ≤ p1nsHt z then gE z else gA (p1byS2 a₁ z)

/-! ## 2. The conditions -/

lemma p1hn7_Rp {b : ℂ} {W : twoSpheres.S → S2} {Φ : Form E2 twoSpheres} {G : S2 → HolAutS2}
    {D : S2D} (z : S2) : p1hnRp b W Φ G D z =
      ((G z).d (p1bucPm b W (D z))).comp (zwPull D (p1bucPf b W Φ) z) := rfl

lemma p1hn7_Rm {b : ℂ} {W : twoSpheres.S → S2} {Φ : Form E2 twoSpheres} {G : S2 → HolAutS2}
    {D : S2D} (w : S2) : p1hnRm b W Φ G D w =
      ((G w).d (p1bucMm b W (D w))).comp (zwPull D (p1bucMf b W Φ) w) := rfl

/-- **The conditions on the components** of a form `Φ'` along `U'` over `a'`, for a form `Φ` along
`U` over `a`. -/
structure P1hnCond (gA gB gE gC : S2 → HolAutS2) (DA DB DC E : S2D) (a a' : ℂ × ℂ)
    (U U' : chain3.X.S → S2)
    (Φ Φ' : Form E2 chain3.X) : Prop where
  A : ∀ z ∈ p1bxWp a'.1, (p1byCmp 0 Φ' z = p1hnRp a.1 (p1cgW1 U) (p1byPull0 Φ) gA DA z ∧
      (a'.1 = 0 ∨ zyB a'.1 z = 1)) ∨ (U' (NTSph.comp chain3.k 0 z) ∈ (φp).source ∧
    (p1bxTo (U' (NTSph.comp chain3.k 0 z))).comp (p1byCmp 0 Φ' z) =
      (p1bxTo (p1bucPm a'.1 (p1cgW1 U') z)).comp
        (p1hnRp a.1 (p1cgW1 U) (p1byPull0 Φ) gA DA z))
  B₁ : ∀ w ∈ p1bxWm a'.1, -1 / 4 ≤ p1nsHt w →
    (p1bxTo (U' (NTSph.comp chain3.k 1 w))).comp (p1byCmp 1 Φ' w) =
      (p1bxTo (p1bucMm a'.1 (p1cgW1 U') w)).comp
        (p1hnRm a.1 (p1cgW1 U) (p1byPull0 Φ) gB DB w)
  B₂ : ∀ z ∈ p1bxWp a'.2, -1 / 4 ≤ p1nsHt z →
    (p1bxTo (U' (NTSph.comp chain3.k 1 (gwIso_R z)))).comp (p1byRot (p1byCmp 1 Φ') z) =
      (p1bxTo (p1bucPm a'.2 (p1cgW2 U') z)).comp
        (p1hnRp a.2 (p1cgW2 U) (p1byPull1 Φ) gE E z)
  C : ∀ w ∈ p1bxWm a'.2,
    (p1bxTo (U' (NTSph.comp chain3.k 2 w))).comp (p1byCmp 2 Φ' w) =
      (p1bxTo (p1bucMm a'.2 (p1cgW2 U') w)).comp
        (p1hnRm a.2 (p1cgW2 U) (p1byPull1 Φ) gC DC w)

section Out

variable {gA gB gE gC : S2 → HolAutS2} {DA DB DC E : S2D} {a a' : ℂ × ℂ} {U U' : chain3.X.S → S2}
  {Φ Φ' : Form E2 chain3.X} (Q : P1bucGeo DA DB DC E a a')
  (Gc : P1hnGcp gA gB gE gC a')
  (H : P1hnCond gA gB gE gC DA DB DC E a a' U U' Φ Φ')
  (hB : ∀ w, U (NTSph.comp chain3.k 1 w) ∈ (φp).source)
  (hB' : ∀ w, U' (NTSph.comp chain3.k 1 w) ∈ (φp).source)
  (hC' : ∀ w, U' (NTSph.comp chain3.k 2 w) ∈ (φp).source)

include H in
/-- **The component `A` for `a₁ = 0`.** -/
theorem P1hnCond.mainA (Q : P1bucGeo DA DB DC E a a') (h : a.1 = 0) (z : S2) :
    p1byCmp 0 Φ' z = ((gA z).d (U (NTSph.comp chain3.k 0 (DA z)))).comp
      (zwPull DA (p1byCmp 0 Φ) z) := by
  have h' := Q.z₁.2 h
  have e : p1hnRp a.1 (p1cgW1 U) (p1byPull0 Φ) gA DA z =
      ((gA z).d (U (NTSph.comp chain3.k 0 (DA z)))).comp (zwPull DA (p1byCmp 0 Φ) z) := by
    have e1 : p1bucPf a.1 (p1cgW1 U) (p1byPull0 Φ) = p1byCmp 0 Φ :=
      funext fun z => p1buc6_far (Or.inl h)
    rw [p1hn7_Rp, p1buc6_Pm0 h, e1]; rfl
  rw [← e]
  rcases H.A z (Or.inl h') with h1 | ⟨h1, h2⟩
  · exact h1.1
  · rw [p1buc6_Pm0 h'] at h2
    exact p1buc6_eq_of_To h1 h2

include H hC' in
/-- **The component `C` for `a₂ = 0`.** -/
theorem P1hnCond.mainC (Q : P1bucGeo DA DB DC E a a') (h : a.2 = 0) (w : S2) :
    p1byCmp 2 Φ' w = ((gC w).d (U (NTSph.comp chain3.k 2 (DC w)))).comp
      (zwPull DC (p1byCmp 2 Φ) w) := by
  have h' := Q.z₂.2 h
  have e : p1hnRm a.2 (p1cgW2 U) (p1byPull1 Φ) gC DC w =
      ((gC w).d (U (NTSph.comp chain3.k 2 (DC w)))).comp (zwPull DC (p1byCmp 2 Φ) w) := by
    rw [p1hn7_Rm, p1buc6_Mm0 h, p1buc6_Mf0 h]; rfl
  rw [← e]
  have h2 := H.C w (Or.inl h')
  rw [p1buc6_Mm0 h'] at h2
  exact p1buc6_eq_of_To (hC' w) h2

include H Gc in
/-- The glued form at the second node, at height `≥ -1/4`. -/
lemma P1hnCond.high (Q : P1bucGeo DA DB DC E a a')
    (hB' : ∀ w, U' (NTSph.comp chain3.k 1 w) ∈ (φp).source) {z : S2} (hz : -1 / 4 ≤ p1nsHt z) :
    p1bucPf a'.2 (p1cgW2 U') (p1byPull1 Φ') z =
      p1hnRp a.2 (p1cgW2 U) (p1byPull1 Φ) gE E z := by
  have hR : ∀ y, p1cgW2 U' (Sum.inl y) = U' (NTSph.comp chain3.k 1 (gwIso_R y)) := fun y => by
    rw [p1cg_R_eq_flip]; rfl
  refine p1buc6_crit Q.lt₂' (fun hW => Or.inr ⟨?_, ?_⟩) fun h0 h => ?_
  · rw [hR]; exact hB' _
  · rw [hR]; exact H.B₂ z hW hz
  · have h0' : a.2 ≠ 0 := fun e => h0 (Q.z₂.2 e)
    rw [p1hn6_conj ⟨h0', Q.lt₂⟩ (Q.c₂ h0') (Gc.c₂ h0)]
    exact H.C _ (Or.inr (by rw [t4kI_invol ⟨h0, Q.lt₂'⟩]; exact h))

include H hB hB' Gc in
/-- **The second node for `a₁ = 0`.** -/
theorem P1hnCond.main0 (Q : P1bucGeo DA DB DC E a a') (h : a.1 = 0) (z : S2) :
    p1bucPf a'.2 (p1cgW2 U') (p1byPull1 Φ') z =
      p1hnRp a.2 (p1cgW2 U) (p1byPull1 Φ) gE E z := by
  by_cases hz : -1 / 4 ≤ p1nsHt z
  · exact H.high Gc Q hB' hz
  have h' := Q.z₁.2 h
  have hE := abs_lt.1 (Q.ht z)
  have hz' : p1nsHt z < -1 / 4 := not_le.1 hz
  have b1 : ∀ {b : ℂ} (_ : ‖b‖ < 1 / 2) {y : S2}, p1nsHt y ≤ 43 / 50 → b = 0 ∨ zyB b y = 1 :=
    fun {b} hb {y} hy => by
      by_cases h0 : b = 0
      · exact Or.inl h0
      · exact Or.inr (p1bz11_far_ht ⟨h0, hb⟩ hy).1
  rw [p1buc6_far (b1 Q.lt₂' (by linarith))]
  have h2 := H.B₁ (gwIso_R z) (Or.inl h') (by rw [p1bv_ht_R]; linarith)
  rw [p1buc6_Mm0 h'] at h2
  have h3 := p1buc6_eq_of_To (hB' _) h2
  have e2 := Q.compat (gwIso_R z)
  rw [gwIso_R_R] at e2
  have e3 : gwIso_R.trans DB = E.trans gwIso_R := Diffeomorph.ext fun y => by
    change DB (gwIso_R y) = gwIso_R (E y)
    have e2 := Q.compat (gwIso_R y)
    rw [gwIso_R_R] at e2
    rw [e2, gwIso_R_R]
  have e4 : p1byRot (zwPull DB (p1byCmp 1 Φ)) = zwPull E (p1byRot (p1byCmp 1 Φ)) := by
    have h1 := zwPull_trans gwIso_R DB (p1byCmp 1 Φ)
    have h2 := zwPull_trans E gwIso_R (p1byCmp 1 Φ)
    rw [e3] at h1
    exact h1.symm.trans h2
  have e5 : p1hnRp a.2 (p1cgW2 U) (p1byPull1 Φ) gE E z =
      ((gE z).d (U (NTSph.comp chain3.k 1 (gwIso_R (E z))))).comp
        (zwPull E (p1byRot (p1byCmp 1 Φ)) z) := by
    have h1 := b1 Q.lt₂ (y := E z) (by linarith)
    refine ContinuousLinearMap.ext fun v => ?_
    change (gE z).d (p1bucPm a.2 (p1cgW2 U) (E z)) (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ) (E z) _) =
        _
    rw [p1buc6_mfar h1, p1buc6_far h1, p1cg_R_eq_flip]
    rfl
  rw [e5, ← e4, e2, gwIso_R_R]
  refine ContinuousLinearMap.ext fun v => ?_
  change p1byCmp 1 Φ' (gwIso_R z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z v) = _
  have h4 : p1byCmp 1 Φ' (gwIso_R z) = _ := h3
  rw [h4, p1hn7_Rm, p1buc6_Mm0 h, p1buc6_Mf0 h, Gc.mid z (by linarith) (Or.inl h')]
  rfl

include H hB hB' Gc in
/-- **The sphere over `a₁ ≠ 0`.** -/
theorem P1hnCond.main1 (Q : P1bucGeo DA DB DC E a a') (h : a.1 ≠ 0) (z : S2) :
    p1bucGl a'.1 a'.2 U' Φ' z = p1hnRp a.2 (p1bucG a.1 U) (p1bucGf a.1 U Φ)
        (p1hnGT gA gE a'.1) E z := by
  have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
  have ha : a.1 ∈ t4kΛ := ⟨h, Q.lt₁⟩
  have ha' : a'.1 ∈ t4kΛ := ⟨h', Q.lt₁'⟩
  have hE := abs_lt.1 (Q.ht z)
  by_cases hz : 1 / 8 ≤ p1nsHt z
  · have n1 := p1buc7_near (a₂ := a'.2) (Φ := Φ') ha' hB' Q.lt₂' (z := z)
      (p1by_nr_ht (by linarith))
    have n2 := p1buc7_near (a₂ := a.2) (Φ := Φ) ha hB Q.lt₂ (z := E z)
      (p1by_nr_ht (by linarith))
    rw [n1.2, H.high Gc Q hB' (by linarith)]
    change _ = p1bucRp a.2 (p1bucG a.1 U) (p1bucGf a.1 U Φ) (p1hnGT gA gE a'.1 z) E z
    rw [p1hnGT, if_pos hz]
    exact (p1buc7_Rp_congr n2.1 n2.2).symm
  have hz' : p1nsHt z < 1 / 8 := not_le.1 hz
  have b1 : ∀ {b : ℂ} (_ : ‖b‖ < 1 / 2) {y : S2}, p1nsHt y ≤ 43 / 50 → b = 0 ∨ zyB b y = 1 :=
    fun {b} hb {y} hy => by
      by_cases h0 : b = 0
      · exact Or.inl h0
      · exact Or.inr (p1bz11_far_ht ⟨h0, hb⟩ hy).1
  rw [p1bucGl, p1buc6_far (b1 Q.lt₂' (by linarith))]
  have key : p1bucPf a'.1 (p1cgW1 U') (p1byPull0 Φ') (p1byS2 a'.1 z) =
      p1hnRp a.1 (p1cgW1 U) (p1byPull0 Φ) gA DA (p1byS2 a'.1 z) := by
    refine p1buc6_crit Q.lt₁' (fun hW => H.A _ hW) fun h0 hb => ?_
    rw [p1hn6_conj ha (Q.c₁ h) (Gc.c₁ h')]
    refine H.B₁ _ (Or.inr (by rw [t4kI_invol ha']; exact hb)) ?_
    rw [p1by_I_S ha', p1bv_ht_R]; linarith
  have e3 : (p1byS2 a'.1).trans DA = E.trans (p1byS2 a.1) := Diffeomorph.ext fun y => Q.scale h y
  have e4 : zwPull (p1byS2 a'.1) (zwPull DA (p1bucPf a.1 (p1cgW1 U) (p1byPull0 Φ))) =
      zwPull E (zwPull (p1byS2 a.1) (p1bucPf a.1 (p1cgW1 U) (p1byPull0 Φ))) := by
    rw [← zwPull_trans, ← zwPull_trans, e3]
  have e5 : p1hnRp a.2 (p1bucG a.1 U) (p1bucGf a.1 U Φ) (p1hnGT gA gE a'.1) E z =
      ((gA (p1byS2 a'.1 z)).d (p1NGl stdCutoff a.1 (p1cgW1 U) (p1byS2 a.1 (E z)))).comp
        (zwPull E (zwPull (p1byS2 a.1) (p1bucPf a.1 (p1cgW1 U) (p1byPull0 Φ))) z) := by
    have h1 := b1 Q.lt₂ (y := E z) (by linarith)
    refine ContinuousLinearMap.ext fun v => ?_
    change (p1hnGT gA gE a'.1 z).d (p1bucPm a.2 (p1bucG a.1 U) (E z)) (p1bucPf a.2 (p1bucG a.1 U)
      (p1bucGf a.1 U Φ) (E z) _) = _
    rw [p1buc6_mfar h1, p1buc6_far h1, p1hnGT, if_neg hz]
    rfl
  rw [e5, ← e4, ← Q.scale h, ← p1buc6_Pm1 h]
  refine ContinuousLinearMap.ext fun v => ?_
  change p1bucPf a'.1 (p1cgW1 U') (p1byPull0 Φ') (p1byS2 a'.1 z)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1byS2 a'.1) z v) = _
  rw [key]
  rfl

end Out

/-! ## 3. The pieces -/

/-- **The two readings on `B` away from the nodes**, at a point where the changes of target
agree. -/
lemma p1hn7_mid {gB gE : S2 → HolAutS2} {DB E : S2D} {a : ℂ × ℂ} {U : chain3.X.S → S2}
    {Φ : Form E2 chain3.X} (hc : ∀ y, E (gwIso_R y) = gwIso_R (DB y)) (h1 : ‖a.1‖ < 1 / 2)
    (hB : ∀ w, U (NTSph.comp chain3.k 1 w) ∈ (φp).source) {w : S2} (hg : gE (gwIso_R w) = gB w)
    (m₁ : a.1 = 0 ∨ zyB a.1 (t4kI a.1 (DB w)) = 0)
    (m₂ : a.2 = 0 ∨ zyB a.2 (E (gwIso_R w)) = 1) :
    p1byRot (p1hnRp a.2 (p1cgW2 U) (p1byPull1 Φ) gE E) w =
      p1hnRm a.1 (p1cgW1 U) (p1byPull0 Φ) gB DB w := by
  have h := p1buc8_mid (g := gB w) (Φ := Φ) hc h1 hB m₁ m₂
  refine Eq.trans ?_ h
  rw [p1byRot_apply, p1byRot_apply]
  change (p1bucRp a.2 (p1cgW2 U) (p1byPull1 Φ) (gE (gwIso_R w)) E (gwIso_R w)).comp _ = _
  rw [hg]

/-- **The pieces of the pulled-back form** for the domain maps `D_A`, …, `E`,
a cut-off `Θ` near `e₂`
and a cut-off `ϖ` between the two halves of `B`. -/
structure P1hnPcs (gA gB gE gC : S2 → HolAutS2) (DA DB DC E : S2D) (a a' : ℂ × ℂ)
    (η η' : Section E2 chain3.X)
    (Φ : Form E2 chain3.X) (Θ ϖ : S2 → ℝ) (αA αB αB' αC νA νB νB' νC : Form E2 sphere3) :
    Prop where
  supp : ∀ z, Θ z ≠ 0 → 9 / 10 < p1nsHt z
  one : ∀ z, 1 / 4 ≤ p1nsHt z → ϖ z = 1
  zero : ∀ z, p1nsHt z ≤ -1 / 4 → ϖ z = 0
  far₁ : ∀ z, Θ z ≠ 1 →
    (a'.1 = 0 ∨ zyB a'.1 z = 1) ∧ (a'.1 = 0 ∨ zyB a'.1 (t4kI a'.1 z) = 0)
  far₂ : ∀ z, Θ z ≠ 1 →
    (a'.2 = 0 ∨ zyB a'.2 z = 1) ∧ (a'.2 = 0 ∨ zyB a'.2 (t4kI a'.2 z) = 0)
  mid₁ : ∀ w, p1nsHt w ≤ 1 / 2 → a.1 = 0 ∨ zyB a.1 (t4kI a.1 (DB w)) = 0
  mid₂ : ∀ z, p1nsHt z ≤ 1 / 2 → a.2 = 0 ∨ zyB a.2 (E z) = 1
  hA : ∀ z, (p1byLg η' (NTSph.comp chain3.k 0 z)).comp (αA z) =
    (1 - Θ z) • p1hnRp a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) gA DA z
  hB : ∀ w, αB w = ((1 - Θ w) * ϖ w) •
    (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 w))).comp
      (p1hnRm a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) gB DB w)
  hB' : ∀ z, αB' z = ((1 - Θ z) * (1 - ϖ (gwIso_R z))) •
    (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 (gwIso_R z)))).comp
      (p1hnRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) gE E z)
  hC : ∀ w, αC w = (1 - Θ w) • (p1bxTo (p1byU η' (NTSph.comp chain3.k 2 w))).comp
    (p1hnRm a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) gC DC w)
  nA : ∀ z ∈ p1bxWp a'.1, νA z = Θ z • (p1bxTo (p1bucPm a'.1 (p1cgW1 (p1byU η')) z)).comp
    (p1hnRp a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) gA DA z)
  nB : ∀ w ∈ p1bxWm a'.1, νB w = Θ w • (p1bxTo (p1bucMm a'.1 (p1cgW1 (p1byU η')) w)).comp
    (p1hnRm a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) gB DB w)
  nB' : ∀ z ∈ p1bxWp a'.2, νB' z = Θ z • (p1bxTo (p1bucPm a'.2 (p1cgW2 (p1byU η')) z)).comp
    (p1hnRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) gE E z)
  nC : ∀ w ∈ p1bxWm a'.2, νC w = Θ w • (p1bxTo (p1bucMm a'.2 (p1cgW2 (p1byU η')) w)).comp
    (p1hnRm a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) gC DC w)

section Sum

variable {gA gB gE gC : S2 → HolAutS2} {DA DB DC E : S2D} {a a' : ℂ × ℂ}
    {η η' : Section E2 chain3.X}
  {Φ : Form E2 chain3.X} {Θ ϖ : S2 → ℝ} {αA αB αB' αC νA νB νB' νC : Form E2 sphere3}

/-- **The sum of the pieces fulfils the conditions.** -/
theorem P1hnPcs.cond (Q : P1bucGeo DA DB DC E a a')
    (Gc : P1hnGcp gA gB gE gC a')
    (P : P1hnPcs gA gB gE gC DA DB DC E a a' η η' Φ Θ ϖ αA αB αB' αC νA νB νB' νC) :
    P1hnCond gA gB gE gC DA DB DC E a a' (p1byU η) (p1byU η') Φ
      (p1bucL η' (p1bucSum αA αB αB' αC νA νB νB' νC)) := by
  have hs : ∀ (ζ : Section E2 chain3.X) (w : S2), p1byU ζ (NTSph.comp chain3.k 1 w) ∈ (φp).source :=
    fun ζ w => p1by_src_ghost ζ (by decide) w
  have hsC : ∀ w : S2, p1byU η' (NTSph.comp chain3.k 2 w) ∈ (φp).source :=
    fun w => p1by_src_ghost η' (by decide) w
  have low : ∀ z, p1nsHt z ≤ 9 / 10 → Θ z = 0 := fun z hz => by
    by_contra h; exact absurd (P.supp z h) (not_lt.2 hz)
  have hF1 : ∀ w, p1byCmp 1 (p1bucSum αA αB αB' αC νA νB νB' νC) w =
      p1csTh1 w • (αB w + νB w) +
        p1byRot (fun z => p1csTh1 z • (p1bu1Chi z • νB' z + αB' z)) w := fun w => rfl
  have wm : ∀ w, Θ w ≠ 1 → w ∈ p1bxWm a'.1 := fun w h =>
    (P.far₁ w h).2.imp_right fun h => by rw [h]; exact zero_ne_one
  have wp : ∀ w, Θ w ≠ 1 → w ∈ p1bxWp a'.2 := fun w h =>
    (P.far₂ w h).1.imp_right fun h => by rw [h]; exact one_ne_zero
  -- the values on `B`
  have hBB : ∀ w ∈ p1bxWm a'.1, -1 / 4 ≤ p1nsHt w →
      p1byCmp 1 (p1bucSum αA αB αB' αC νA νB νB' νC) w =
        (p1bxTo (p1bucMm a'.1 (p1cgW1 (p1byU η')) w)).comp
          (p1hnRm a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) gB DB w) := fun w hW hw => by
    have hr := p1bv_ht_R w
    have t0 : Θ (gwIso_R w) = 0 := low _ (by rw [hr]; linarith)
    have hW2 : gwIso_R w ∈ p1bxWp a'.2 := wp _ (by rw [t0]; exact zero_ne_one)
    have e1 : νB' (gwIso_R w) = 0 := by rw [P.nB' _ hW2, t0, zero_smul]
    have hm : Θ w ≠ 1 → p1bucMm a'.1 (p1cgW1 (p1byU η')) w =
        p1byU η' (NTSph.comp chain3.k 1 w) := fun h =>
      p1buc6_mfar' (W := p1cgW1 (p1byU η')) Q.lt₁' (hs η' w) (P.far₁ w h).2
    refine (hF1 w).trans ?_
    rw [p1csTh1_one (y := w) (by linarith), one_smul, P.hB w, P.nB w hW, p1byRot_apply, e1,
      smul_zero, zero_add, P.hB' (gwIso_R w), t0, gwIso_R_R, sub_zero, one_mul]
    by_cases ho : ϖ w = 1
    · rw [ho, sub_self, zero_smul, smul_zero, mul_one]
      refine (congrArg (fun X : E2 →L[ℝ] E2 => _ + X)
        (p1buc8_zc (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R w))).trans ?_
      rw [add_zero]
      exact p1buc8_comb hm
    · have h4 : p1nsHt w < 1 / 4 := by
        by_contra hc; exact ho (P.one w (not_lt.1 hc))
      have t1 : Θ w = 0 := low w (by linarith)
      have hmid := p1hn7_mid (gB := gB) (gE := gE) (Φ := Φ) (a := a) (U := p1byU η) Q.compat Q.lt₁
        (hs η) (w := w) (by
          rw [Gc.mid (gwIso_R w) (by rw [hr]; linarith) (Or.inr (by rw [hr]; linarith)),
              gwIso_R_R]) (P.mid₁ w (by linarith)) (P.mid₂ _ (by rw [hr]; linarith))
      have e2 : ((1 - ϖ w) • (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 w))).comp
          (p1hnRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) gE E (gwIso_R w))).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R w : E2 →L[ℝ] E2) =
          (1 - ϖ w) • (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 w))).comp
            (p1hnRm a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) gB DB w) := by
        rw [← hmid]; rfl
      rw [p1csTh1_one (y := gwIso_R w) (by rw [hr]; linarith), one_smul]
      refine (congrArg (fun X : E2 →L[ℝ] E2 => _ + X) e2).trans ?_
      rw [t1, hm (by rw [t1]; exact zero_ne_one), zero_smul, add_zero, sub_zero, one_mul]
      exact p1buc8_two (add_sub_cancel _ _)
  have hBB' : ∀ z ∈ p1bxWp a'.2, -1 / 4 ≤ p1nsHt z →
      p1byRot (p1byCmp 1 (p1bucSum αA αB αB' αC νA νB νB' νC)) z =
        (p1bxTo (p1bucPm a'.2 (p1cgW2 (p1byU η')) z)).comp
          (p1hnRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) gE E z) := fun z hW hz => by
    have hr := p1bv_ht_R z
    have t0 : Θ (gwIso_R z) = 0 := low _ (by rw [hr]; linarith)
    have hW2 : gwIso_R z ∈ p1bxWm a'.1 := wm _ (by rw [t0]; exact zero_ne_one)
    have e1 : νB (gwIso_R z) = 0 := by rw [P.nB _ hW2, t0, zero_smul]
    have hm : Θ z ≠ 1 → p1bucPm a'.2 (p1cgW2 (p1byU η')) z =
        p1byU η' (NTSph.comp chain3.k 1 (gwIso_R z)) := fun h => by
      rw [p1buc6_mfar (P.far₂ z h).1, p1cg_R_eq_flip]; rfl
    have hs1 : p1byRot (p1byCmp 1 (p1bucSum αA αB αB' αC νA νB νB' νC)) z =
        ((p1csTh1 (gwIso_R z) • (αB (gwIso_R z) + νB (gwIso_R z))).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2) : E2 →L[ℝ] E2) +
        p1csTh1 z • (p1bu1Chi z • νB' z + αB' z) := by
      have e2 := congrFun (p1byRot_rot (fun z => p1csTh1 z • (p1bu1Chi z • νB' z + αB' z))) z
      refine Eq.trans ?_ (congrArg (fun X : E2 →L[ℝ] E2 =>
        ((p1csTh1 (gwIso_R z) • (αB (gwIso_R z) + νB (gwIso_R z))).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2) : E2 →L[ℝ] E2) + X) e2)
      exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2)) (hF1 (gwIso_R z))
    rw [hs1, e1, add_zero, P.hB (gwIso_R z), t0, sub_zero, one_mul, p1csTh1_one (y := z)
        (by linarith),
      one_smul, P.nB' z hW, P.hB' z]
    have hchi : p1bu1Chi z • Θ z • (p1bxTo (p1bucPm a'.2 (p1cgW2 (p1byU η')) z)).comp
        (p1hnRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) gE E z) =
        Θ z • (p1bxTo (p1bucPm a'.2 (p1cgW2 (p1byU η')) z)).comp
          (p1hnRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) gE E z) := by
      by_cases ht : Θ z = 0
      · rw [ht, zero_smul, smul_zero]
      · have h9 := P.supp z ht
        have : p1bu1Chi z = 1 := by
          by_contra hc; linarith [p1bu1Chi_ht' hc]
        rw [this, one_smul]
    rw [hchi]
    by_cases ho : ϖ (gwIso_R z) = 0
    · rw [ho, zero_smul, smul_zero, sub_zero, mul_one]
      refine (congrArg (fun X : E2 →L[ℝ] E2 => X + _)
        (p1buc8_zc (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z))).trans ?_
      rw [zero_add, add_comm]
      exact p1buc8_comb hm
    · have h4 : -1 / 4 < p1nsHt (gwIso_R z) := by
        by_contra hc; exact ho (P.zero _ (not_lt.1 hc))
      have t1 : Θ z = 0 := low z (by linarith)
      have hmid := p1hn7_mid (gB := gB) (gE := gE) (Φ := Φ) (a := a) (U := p1byU η) Q.compat Q.lt₁
        (hs η) (w := gwIso_R z) (by
          rw [gwIso_R_R]; exact Gc.mid z (by linarith) (Or.inr (by linarith))) (P.mid₁ _
              (by linarith)) (P.mid₂ _ (by rw [gwIso_R_R]; linarith))
      have hmid' : (p1hnRm a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) gB DB (gwIso_R z)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2) =
            p1hnRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) gE E z := by
        rw [← hmid]
        exact congrFun (p1byRot_rot (p1hnRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) gE E)) z
      have e2 : (ϖ (gwIso_R z) • (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 (gwIso_R z)))).comp
          (p1hnRm a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) gB DB (gwIso_R z))).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2) =
          ϖ (gwIso_R z) • (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 (gwIso_R z)))).comp
            (p1hnRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) gE E z) := by
        rw [← hmid']; rfl
      rw [p1csTh1_one (y := gwIso_R z) (by linarith), one_smul]
      refine (congrArg (fun X : E2 →L[ℝ] E2 => X + _) e2).trans ?_
      rw [t1, hm (by rw [t1]; exact zero_ne_one), zero_smul, zero_add, sub_zero, one_mul]
      exact p1buc8_two (add_sub_cancel _ _)
  refine ⟨fun z hW => ?_, fun w hW hw => ?_, fun z hW hz => ?_, fun w hW => ?_⟩
  · have hF : p1byCmp 0 (p1bucSum αA αB αB' αC νA νB νB' νC) z =
        αA z + p1bu1Chi3 z • (p1bxFr z).comp (νA z) := rfl
    by_cases ht : Θ z = 0
    · left
      refine ⟨?_, (P.far₁ z (by rw [ht]; exact zero_ne_one)).1⟩
      rw [p1buc8_L, hF, P.nA z hW, ht, zero_smul, ContinuousLinearMap.comp_zero, smul_zero,
        add_zero, P.hA z, ht, sub_zero, one_smul]
    · right
      have h9 := P.supp z ht
      have hh : (1 / 2 : ℝ) ≤ p1nsHt z := by linarith
      have hzs : z ∈ (φp).source := p1bu1_source hh
      refine ⟨p1by_src_main η' hh, ?_⟩
      have h3 : p1bu1Chi3 z = 1 := p1bu1Chi3_eq fun h0 => by
        have := p1bu1Chi_ht' (y := z) (by rw [h0]; exact zero_ne_one)
        linarith
      have e1 : (p1bxTo (p1byU η' (NTSph.comp chain3.k 0 z))).comp
          ((p1byLg η' (NTSph.comp chain3.k 0 z)).comp ((p1bxFr z).comp (νA z))) = νA z := by
        rw [← ContinuousLinearMap.comp_assoc]
        refine (congrArg (fun T : E2 →L[ℝ] E2 => T.comp ((p1bxFr z).comp (νA z)))
          (p1by_Lg_main η' hh)).trans ?_
        rw [← ContinuousLinearMap.comp_assoc]
        exact (congrArg (fun T : E2 →L[ℝ] E2 => T.comp (νA z)) (p1bxTo_Fr hzs)).trans
          (ContinuousLinearMap.id_comp _)
      rw [p1buc8_L, hF, h3, one_smul, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
        P.hA z, e1, ContinuousLinearMap.comp_smul, P.nA z hW]
      exact p1buc8_comb fun h => p1buc6_mfar (P.far₁ z h).1
  · exact (p1buc8_To_ghost η' _ (by decide) w).trans (hBB w hW hw)
  · have e : (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 (gwIso_R z)))).comp
        (p1byRot (p1byCmp 1 (p1bucL η' (p1bucSum αA αB αB' αC νA νB νB' νC))) z) =
        p1byRot (p1byCmp 1 (p1bucSum αA αB αB' αC νA νB νB' νC)) z :=
      congrArg (fun T : E2 →L[ℝ] E2 => T.comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2))
        (p1buc8_To_ghost η' (p1bucSum αA αB αB' αC νA νB νB' νC) (v := 1) (by decide) (gwIso_R z))
    rw [e, hBB' z hW hz]
  · refine (p1buc8_To_ghost η' _ (by decide) w).trans ?_
    change αC w + νC w = _
    rw [P.hC w, P.nC w hW]
    exact p1buc8_comb fun h =>
      p1buc6_mfar' (W := p1cgW2 (p1byU η')) Q.lt₂' (hsC w) (P.far₂ w h).2

end Sum

end GWMemoir
