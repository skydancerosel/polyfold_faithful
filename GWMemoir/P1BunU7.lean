import GWMemoir.P1BunU6

/-!
# The glued forms of the corner charts from conditions on the components

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

For a map `U` and a form `Φ` along `U` on the chain, the glued forms over `(a₁, a₂)` are made of

* `⊕_{a₁}(Φ_A, Φ_B)` at the first and `⊕_{a₂}(r^*Φ_B, Φ_C)` at the second node, and
* `p1bucGl a₁ a₂ U Φ`: the form on the sphere over `a₁ ≠ 0`.

`P1bucGeo`: the domain maps `D_A`, `D_B`, `D_C`, `E` of a transition; `P1bucCond`: the conditions
on the components of a form over the target; **`P1bucCond.main`**: they give
`⊕_{a'} Φ' = dg (⊕_a Φ) dE` for all four types of `(a₁, a₂)`.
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

/-! ## 1. The form pulled back by the domain maps -/

section R

variable (b : ℂ) (W : twoSpheres.S → S2) (Φ : Form E2 twoSpheres) (g : HolAutS2) (D : S2D)

/-- `dg (⊕_b Φ) dD` on the first sphere. -/
def p1bucRp : Form E2 sphere3 := fun z =>
  (g.d (p1bucPm b W (D z))).comp (zwPull D (p1bucPf b W Φ) z)

/-- `dg (⊕_b Φ) dD` on the second sphere. -/
def p1bucRm : Form E2 sphere3 := fun w =>
  (g.d (p1bucMm b W (D w))).comp (zwPull D (p1bucMf b W Φ) w)

variable {b W Φ g D}

lemma p1buc7_Rp (z : S2) : p1bucRp b W Φ g D z =
    (g.d (p1bucPm b W (D z))).comp (zwPull D (p1bucPf b W Φ) z) := rfl

lemma p1buc7_Rm (w : S2) : p1bucRm b W Φ g D w =
    (g.d (p1bucMm b W (D w))).comp (zwPull D (p1bucMf b W Φ) w) := rfl

/-- `R⁻ = I_{b'}^* R⁺`. -/
lemma p1buc7_conj {b' : ℂ} (hb : b ∈ t4kΛ) {C : S2D}
    (h : ∀ w, C w = t4kI b (D (t4kI b' w))) (w : S2) :
    zwPull (t4kI b') (p1bucRp b W Φ g D) w = p1bucRm b W Φ g C w := by
  have e : t4kI b (C w) = D (t4kI b' w) := by rw [h w, t4kI_invol hb]
  have e2 : C.trans (t4kI b) = (t4kI b').trans D := Diffeomorph.ext fun y => by
    change t4kI b (C y) = D (t4kI b' y)
    rw [h y, t4kI_invol hb]
  have e3 : zwPull C (zwPull (t4kI b) (p1bucPf b W Φ)) =
      zwPull (t4kI b') (zwPull D (p1bucPf b W Φ)) := by
    rw [← zwPull_trans, ← zwPull_trans, e2]
  have e4 : p1bucRm b W Φ g C w = (g.d (p1NGl stdCutoff b W (t4kI b (C w)))).comp
      (zwPull C (zwPull (t4kI b) (p1bucPf b W Φ)) w) := by
    change (g.d (p1bucMm b W (C w))).comp (zwPull C (p1bucMf b W Φ) w) = _
    rw [p1buc6_Mm1 hb.1, p1buc6_Mf1 hb.1]
  have e5 : zwPull (t4kI b') (p1bucRp b W Φ g D) w =
      (g.d (p1bucPm b W (D (t4kI b' w)))).comp
        (zwPull (t4kI b') (zwPull D (p1bucPf b W Φ)) w) := rfl
  rw [e4, e5, e, e3, p1buc6_Pm1 hb.1]

/-- Two forms with the same values at `D z`. -/
lemma p1buc7_Rp_congr {b₁ : ℂ} {W₁ : twoSpheres.S → S2} {Φ₁ : Form E2 twoSpheres} {z : S2}
    (h1 : p1bucPm b W (D z) = p1bucPm b₁ W₁ (D z))
    (h2 : p1bucPf b W Φ (D z) = p1bucPf b₁ W₁ Φ₁ (D z)) :
    p1bucRp b W Φ g D z = p1bucRp b₁ W₁ Φ₁ g D z := by
  refine ContinuousLinearMap.ext fun v => ?_
  change g.d (p1bucPm b W (D z)) (p1bucPf b W Φ (D z) _) =
    g.d (p1bucPm b₁ W₁ (D z)) (p1bucPf b₁ W₁ Φ₁ (D z) _)
  rw [h1, h2]

end R

/-! ## 2. The gluing on the chain -/

section Chain

variable (a₁ a₂ : ℂ) (U : chain3.X.S → S2) (Φ : Form E2 chain3.X)

/-- The glued map `(⊕_{a₁}(u_A, u_B) ∘ M_{c₁}, u_C)` and the forms along it. -/
abbrev p1bucG : twoSpheres.S → S2 := p1cgGl10 U stdCutoff a₁

def p1bucGf : Form E2 twoSpheres :=
  p1byTwo (zwPull (p1byS2 a₁) (p1bucPf a₁ (p1cgW1 U) (p1byPull0 Φ))) (p1byCmp 2 Φ)

/-- **The glued form on the sphere over `a₁ ≠ 0`.** -/
def p1bucGl : Form E2 sphere3 := p1bucPf a₂ (p1bucG a₁ U) (p1bucGf a₁ U Φ)

variable {a₁ a₂ U Φ} (h1 : a₁ ∈ t4kΛ) (hB : ∀ w, U (NTSph.comp chain3.k 1 w) ∈ (φp).source)

include h1 in
/-- `M_{c₁}^* = r^* I_{a₁}^*`. -/
lemma p1buc7_S (ξ : Form E2 sphere3) :
    zwPull (p1byS2 a₁) ξ = p1byRot (zwPull (t4kI a₁) ξ) := by
  rw [← p1by_pull_S_I h1, zwPull_I_I h1]

include h1 in
/-- `M_{c₁} z = I_{a₁}(r z)`. -/
lemma p1buc7_S_pt (z : S2) : p1byS2 a₁ z = t4kI a₁ (gwIso_R z) := by
  have h := p1by_I_S h1 z
  rw [← h, t4kI_invol h1]

include h1 hB in
/-- **Near the second node the glued form over `a₁ ≠ 0`** is the one of the second node. -/
lemma p1buc7_near (h2 : ‖a₂‖ < 1 / 2) {z : S2} (hz : P1byNr z) :
    p1bucPm a₂ (p1bucG a₁ U) z = p1bucPm a₂ (p1cgW2 U) z ∧
      p1bucGl a₁ a₂ U Φ z = p1bucPf a₂ (p1cgW2 U) (p1byPull1 Φ) z := by
  have hb : zyB a₁ (t4kI a₁ (gwIso_R z)) = 0 := by
    rw [← p1buc7_S_pt h1]; exact p1by_b_S h1 hz
  have e1 : p1bucG a₁ U (Sum.inl z) = p1cgW2 U (Sum.inl z) := by
    have h := p1buc6_mfar' (W := p1cgW1 U) h1.2 (w := gwIso_R z) (hB _) (Or.inr hb)
    rw [p1buc6_Mm1 h1.1, ← p1buc7_S_pt h1] at h
    change p1NGl stdCutoff a₁ (p1cgW1 U) (p1byS2 a₁ z) = p1cgCmp U 1 (rotS ntFlip z)
    rw [h, p1cg_R_eq_flip]; rfl
  have e2 : p1bucGf a₁ U Φ (Sum.inl z) = p1byPull1 Φ (Sum.inl z) := by
    change zwPull (p1byS2 a₁) (p1bucPf a₁ (p1cgW1 U) (p1byPull0 Φ)) z = p1byRot (p1byCmp 1 Φ) z
    have h := p1buc6_far' (W := p1cgW1 U) (Φ := p1byPull0 Φ) h1.2 (w := gwIso_R z) (hB _)
      (Or.inr hb)
    rw [p1buc7_S h1, ← p1buc6_Mf1 h1.1]
    exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2)) h
  exact ⟨p1buc6_mcongr h2 e1 fun _ _ => rfl, p1buc6_congr h2 e1 e2 fun _ _ => ⟨rfl, rfl⟩⟩

end Chain

/-! ## 3. The domain maps and the conditions -/

/-- **The domain maps of a transition** between the parameters `a` and `a'`. -/
structure P1bucGeo (DA DB DC E : S2D) (a a' : ℂ × ℂ) : Prop where
  lt₁ : ‖a.1‖ < 1 / 2
  lt₂ : ‖a.2‖ < 1 / 2
  lt₁' : ‖a'.1‖ < 1 / 2
  lt₂' : ‖a'.2‖ < 1 / 2
  z₁ : a'.1 = 0 ↔ a.1 = 0
  z₂ : a'.2 = 0 ↔ a.2 = 0
  compat : ∀ y, E (gwIso_R y) = gwIso_R (DB y)
  c₁ : a.1 ≠ 0 → ∀ w, DB w = t4kI a.1 (DA (t4kI a'.1 w))
  c₂ : a.2 ≠ 0 → ∀ w, DC w = t4kI a.2 (E (t4kI a'.2 w))
  ht : ∀ y, |p1nsHt (E y) - p1nsHt y| < 1 / 1600

/-- **The conditions on the components** of a form `Φ'` along `U'` over `a'`, for a form `Φ` along
`U` over `a`. -/
structure P1bucCond (g : HolAutS2) (DA DB DC E : S2D) (a a' : ℂ × ℂ) (U U' : chain3.X.S → S2)
    (Φ Φ' : Form E2 chain3.X) : Prop where
  A : ∀ z ∈ p1bxWp a'.1, (p1byCmp 0 Φ' z = p1bucRp a.1 (p1cgW1 U) (p1byPull0 Φ) g DA z ∧
      (a'.1 = 0 ∨ zyB a'.1 z = 1)) ∨ (U' (NTSph.comp chain3.k 0 z) ∈ (φp).source ∧
    (p1bxTo (U' (NTSph.comp chain3.k 0 z))).comp (p1byCmp 0 Φ' z) =
      (p1bxTo (p1bucPm a'.1 (p1cgW1 U') z)).comp
        (p1bucRp a.1 (p1cgW1 U) (p1byPull0 Φ) g DA z))
  B₁ : ∀ w ∈ p1bxWm a'.1, -1 / 4 ≤ p1nsHt w →
    (p1bxTo (U' (NTSph.comp chain3.k 1 w))).comp (p1byCmp 1 Φ' w) =
      (p1bxTo (p1bucMm a'.1 (p1cgW1 U') w)).comp
        (p1bucRm a.1 (p1cgW1 U) (p1byPull0 Φ) g DB w)
  B₂ : ∀ z ∈ p1bxWp a'.2, -1 / 4 ≤ p1nsHt z →
    (p1bxTo (U' (NTSph.comp chain3.k 1 (gwIso_R z)))).comp (p1byRot (p1byCmp 1 Φ') z) =
      (p1bxTo (p1bucPm a'.2 (p1cgW2 U') z)).comp
        (p1bucRp a.2 (p1cgW2 U) (p1byPull1 Φ) g E z)
  C : ∀ w ∈ p1bxWm a'.2,
    (p1bxTo (U' (NTSph.comp chain3.k 2 w))).comp (p1byCmp 2 Φ' w) =
      (p1bxTo (p1bucMm a'.2 (p1cgW2 U') w)).comp
        (p1bucRm a.2 (p1cgW2 U) (p1byPull1 Φ) g DC w)

section Out

variable {g : HolAutS2} {DA DB DC E : S2D} {a a' : ℂ × ℂ} {U U' : chain3.X.S → S2}
  {Φ Φ' : Form E2 chain3.X} (Q : P1bucGeo DA DB DC E a a')
  (H : P1bucCond g DA DB DC E a a' U U' Φ Φ')
  (hB : ∀ w, U (NTSph.comp chain3.k 1 w) ∈ (φp).source)
  (hB' : ∀ w, U' (NTSph.comp chain3.k 1 w) ∈ (φp).source)
  (hC' : ∀ w, U' (NTSph.comp chain3.k 2 w) ∈ (φp).source)

include Q in
/-- `D_A ∘ M_{c₁'} = M_{c₁} ∘ E`. -/
lemma P1bucGeo.scale (h : a.1 ≠ 0) (z : S2) : DA (p1byS2 a'.1 z) = p1byS2 a.1 (E z) := by
  have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
  have e1 := Q.c₁ h (gwIso_R z)
  have e2 := Q.compat (gwIso_R z)
  rw [gwIso_R_R] at e2
  rw [p1buc7_S_pt ⟨h', Q.lt₁'⟩, p1buc7_S_pt ⟨h, Q.lt₁⟩, e2, gwIso_R_R, e1, t4kI_invol ⟨h, Q.lt₁⟩]

include H in
/-- **The component `A` for `a₁ = 0`.** -/
theorem P1bucCond.mainA (Q : P1bucGeo DA DB DC E a a') (h : a.1 = 0) (z : S2) :
    p1byCmp 0 Φ' z = (g.d (U (NTSph.comp chain3.k 0 (DA z)))).comp
      (zwPull DA (p1byCmp 0 Φ) z) := by
  have h' := Q.z₁.2 h
  have e : p1bucRp a.1 (p1cgW1 U) (p1byPull0 Φ) g DA z =
      (g.d (U (NTSph.comp chain3.k 0 (DA z)))).comp (zwPull DA (p1byCmp 0 Φ) z) := by
    have e1 : p1bucPf a.1 (p1cgW1 U) (p1byPull0 Φ) = p1byCmp 0 Φ :=
      funext fun z => p1buc6_far (Or.inl h)
    rw [p1buc7_Rp, p1buc6_Pm0 h, e1]; rfl
  rw [← e]
  rcases H.A z (Or.inl h') with h1 | ⟨h1, h2⟩
  · exact h1.1
  · rw [p1buc6_Pm0 h'] at h2
    exact p1buc6_eq_of_To h1 h2

include H hC' in
/-- **The component `C` for `a₂ = 0`.** -/
theorem P1bucCond.mainC (Q : P1bucGeo DA DB DC E a a') (h : a.2 = 0) (w : S2) :
    p1byCmp 2 Φ' w = (g.d (U (NTSph.comp chain3.k 2 (DC w)))).comp
      (zwPull DC (p1byCmp 2 Φ) w) := by
  have h' := Q.z₂.2 h
  have e : p1bucRm a.2 (p1cgW2 U) (p1byPull1 Φ) g DC w =
      (g.d (U (NTSph.comp chain3.k 2 (DC w)))).comp (zwPull DC (p1byCmp 2 Φ) w) := by
    rw [p1buc7_Rm, p1buc6_Mm0 h, p1buc6_Mf0 h]; rfl
  rw [← e]
  have h2 := H.C w (Or.inl h')
  rw [p1buc6_Mm0 h'] at h2
  exact p1buc6_eq_of_To (hC' w) h2

include H in
/-- The glued form at the second node, at height `≥ -1/4`. -/
lemma P1bucCond.high (Q : P1bucGeo DA DB DC E a a')
    (hB' : ∀ w, U' (NTSph.comp chain3.k 1 w) ∈ (φp).source) {z : S2} (hz : -1 / 4 ≤ p1nsHt z) :
    p1bucPf a'.2 (p1cgW2 U') (p1byPull1 Φ') z =
      p1bucRp a.2 (p1cgW2 U) (p1byPull1 Φ) g E z := by
  have hR : ∀ y, p1cgW2 U' (Sum.inl y) = U' (NTSph.comp chain3.k 1 (gwIso_R y)) := fun y => by
    rw [p1cg_R_eq_flip]; rfl
  refine p1buc6_crit Q.lt₂' (fun hW => Or.inr ⟨?_, ?_⟩) fun h0 h => ?_
  · rw [hR]; exact hB' _
  · rw [hR]; exact H.B₂ z hW hz
  · have h0' : a.2 ≠ 0 := fun e => h0 (Q.z₂.2 e)
    rw [p1buc7_conj ⟨h0', Q.lt₂⟩ (Q.c₂ h0')]
    exact H.C _ (Or.inr (by rw [t4kI_invol ⟨h0, Q.lt₂'⟩]; exact h))

include H hB hB' in
/-- **The second node for `a₁ = 0`.** -/
theorem P1bucCond.main0 (Q : P1bucGeo DA DB DC E a a') (h : a.1 = 0) (z : S2) :
    p1bucPf a'.2 (p1cgW2 U') (p1byPull1 Φ') z =
      p1bucRp a.2 (p1cgW2 U) (p1byPull1 Φ) g E z := by
  by_cases hz : -1 / 4 ≤ p1nsHt z
  · exact H.high Q hB' hz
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
  have e5 : p1bucRp a.2 (p1cgW2 U) (p1byPull1 Φ) g E z =
      (g.d (U (NTSph.comp chain3.k 1 (gwIso_R (E z))))).comp
        (zwPull E (p1byRot (p1byCmp 1 Φ)) z) := by
    have h1 := b1 Q.lt₂ (y := E z) (by linarith)
    refine ContinuousLinearMap.ext fun v => ?_
    change g.d (p1bucPm a.2 (p1cgW2 U) (E z)) (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ) (E z) _) = _
    rw [p1buc6_mfar h1, p1buc6_far h1, p1cg_R_eq_flip]
    rfl
  rw [e5, ← e4, e2, gwIso_R_R]
  refine ContinuousLinearMap.ext fun v => ?_
  change p1byCmp 1 Φ' (gwIso_R z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z v) = _
  have h4 : p1byCmp 1 Φ' (gwIso_R z) = _ := h3
  rw [h4, p1buc7_Rm, p1buc6_Mm0 h, p1buc6_Mf0 h]
  rfl

include H hB hB' in
/-- **The sphere over `a₁ ≠ 0`.** -/
theorem P1bucCond.main1 (Q : P1bucGeo DA DB DC E a a') (h : a.1 ≠ 0) (z : S2) :
    p1bucGl a'.1 a'.2 U' Φ' z = p1bucRp a.2 (p1bucG a.1 U) (p1bucGf a.1 U Φ) g E z := by
  have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
  have ha : a.1 ∈ t4kΛ := ⟨h, Q.lt₁⟩
  have ha' : a'.1 ∈ t4kΛ := ⟨h', Q.lt₁'⟩
  have hE := abs_lt.1 (Q.ht z)
  by_cases hz : 1 / 8 ≤ p1nsHt z
  · have n1 := p1buc7_near (a₂ := a'.2) (Φ := Φ') ha' hB' Q.lt₂' (z := z)
      (p1by_nr_ht (by linarith))
    have n2 := p1buc7_near (a₂ := a.2) (Φ := Φ) ha hB Q.lt₂ (z := E z)
      (p1by_nr_ht (by linarith))
    rw [n1.2, H.high Q hB' (by linarith)]
    exact (p1buc7_Rp_congr n2.1 n2.2).symm
  have hz' : p1nsHt z < 1 / 8 := not_le.1 hz
  have b1 : ∀ {b : ℂ} (_ : ‖b‖ < 1 / 2) {y : S2}, p1nsHt y ≤ 43 / 50 → b = 0 ∨ zyB b y = 1 :=
    fun {b} hb {y} hy => by
      by_cases h0 : b = 0
      · exact Or.inl h0
      · exact Or.inr (p1bz11_far_ht ⟨h0, hb⟩ hy).1
  rw [p1bucGl, p1buc6_far (b1 Q.lt₂' (by linarith))]
  have key : p1bucPf a'.1 (p1cgW1 U') (p1byPull0 Φ') (p1byS2 a'.1 z) =
      p1bucRp a.1 (p1cgW1 U) (p1byPull0 Φ) g DA (p1byS2 a'.1 z) := by
    refine p1buc6_crit Q.lt₁' (fun hW => H.A _ hW) fun h0 hb => ?_
    rw [p1buc7_conj ha (Q.c₁ h)]
    refine H.B₁ _ (Or.inr (by rw [t4kI_invol ha']; exact hb)) ?_
    rw [p1by_I_S ha', p1bv_ht_R]; linarith
  have e3 : (p1byS2 a'.1).trans DA = E.trans (p1byS2 a.1) := Diffeomorph.ext fun y => Q.scale h y
  have e4 : zwPull (p1byS2 a'.1) (zwPull DA (p1bucPf a.1 (p1cgW1 U) (p1byPull0 Φ))) =
      zwPull E (zwPull (p1byS2 a.1) (p1bucPf a.1 (p1cgW1 U) (p1byPull0 Φ))) := by
    rw [← zwPull_trans, ← zwPull_trans, e3]
  have e5 : p1bucRp a.2 (p1bucG a.1 U) (p1bucGf a.1 U Φ) g E z =
      (g.d (p1NGl stdCutoff a.1 (p1cgW1 U) (p1byS2 a.1 (E z)))).comp
        (zwPull E (zwPull (p1byS2 a.1) (p1bucPf a.1 (p1cgW1 U) (p1byPull0 Φ))) z) := by
    have h1 := b1 Q.lt₂ (y := E z) (by linarith)
    refine ContinuousLinearMap.ext fun v => ?_
    change g.d (p1bucPm a.2 (p1bucG a.1 U) (E z)) (p1bucPf a.2 (p1bucG a.1 U)
      (p1bucGf a.1 U Φ) (E z) _) = _
    rw [p1buc6_mfar h1, p1buc6_far h1]
    rfl
  rw [e5, ← e4, ← Q.scale h, ← p1buc6_Pm1 h]
  refine ContinuousLinearMap.ext fun v => ?_
  change p1bucPf a'.1 (p1cgW1 U') (p1byPull0 Φ') (p1byS2 a'.1 z)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1byS2 a'.1) z v) = _
  rw [key]
  rfl

end Out

end GWMemoir
