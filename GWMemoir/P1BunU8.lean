import GWMemoir.P1BunU7

/-!
# The components of the pulled-back form on the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `p1bucL`: the form `Γ F` along `u` of a form `F` of the chart; **`p1buc8_H0`, `p1buc8_H1`,
  `p1buc8_H11`**: the gluings of the corner charts are the glued forms `p1bucPf`, `p1bucGl` of
  `p1bucL`;
* `P1bucPcs`: the pieces of a form over the target: a part away from the nodes on `A`, on the two
  halves of `B` and on `C`, and a part at each of the two nodes;
* **`P1bucPcs.cond`**: their sum fulfils `P1bucCond`.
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

/-! ## 1. The gluings of the corner charts -/

section Glue

/-- **The form `Γ F` along `exp_{c}(η)`.** -/
def p1bucL (η : Section E2 chain3.X) (F : Form E2 chain3.X) : Form E2 chain3.X :=
  fun y => (p1byLg η y).comp (F y)

lemma p1buc8_L (η : Section E2 chain3.X) (F : Form E2 chain3.X) (v : Fin (chain3.k + 1)) (z : S2) :
    p1byCmp v (p1bucL η F) z = (p1byLg η (NTSph.comp chain3.k v z)).comp (p1byCmp v F z) := rfl

lemma p1buc8_Lgc (η : Section E2 chain3.X) (F : Form E2 chain3.X) (v : Fin (chain3.k + 1)) :
    p1byLgc η v (p1byCmp v F) = p1byCmp v (p1bucL η F) := rfl

/-- On the ghosts `Γ⁻¹ ∘ Γ F = F`, `Γ⁻¹` the change of charts to `e₂`. -/
lemma p1buc8_To_ghost (η : Section E2 chain3.X) (F : Form E2 chain3.X) {v : Fin (chain3.k + 1)}
    (hv : v ≠ 0) (z : S2) :
    (p1bxTo (p1byU η (NTSph.comp chain3.k v z))).comp (p1byCmp v (p1bucL η F) z) =
      p1byCmp v F z := by
  rw [p1buc8_L, p1by_Lg_ghost η hv, ← ContinuousLinearMap.comp_assoc]
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T.comp (p1byCmp v F z))
    (p1bxTo_Fr (p1by_src_ghost η hv z))).trans (ContinuousLinearMap.id_comp _)

/-- At height `≥ 1/2` on `A`. -/
lemma p1buc8_To_main (η : Section E2 chain3.X) (F : Form E2 chain3.X) {z : S2}
    (hz : 1 / 2 ≤ p1nsHt z) :
    (p1bxTo (p1byU η (NTSph.comp chain3.k 0 z))).comp (p1byCmp 0 (p1bucL η F) z) =
      (p1bxTo z).comp (p1byCmp 0 F z) := by
  rw [p1buc8_L, ← ContinuousLinearMap.comp_assoc]
  exact congrArg (fun T : E2 →L[ℝ] E2 => T.comp (p1byCmp 0 F z)) (p1by_Lg_main η hz)

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y))
  {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)

/-- **The gluing at the node `A ∼ B`.** -/
theorem p1buc8_H0 (F : Form E2 chain3.X) : (p1byT0 hη ha₁).H (p1byPull0 F) =
    p1bucPf a₁ (p1cgW1 (p1byU η)) (p1byPull0 (p1bucL η F)) :=
  p1buc6_H ha₁ _ (fun _ => rfl) rfl (fun _ _ => rfl) (fun _ hz => p1by_src_main η hz)
    (fun _ => rfl) fun w => p1buc8_To_ghost η F (v := 1) (by decide) w

/-- **The gluing at the node `B ∼ C`.** -/
theorem p1buc8_H1 (F : Form E2 chain3.X) : (p1byT1 hη ha₂).H (p1byPull1 F) =
    p1bucPf a₂ (p1cgW2 (p1byU η)) (p1byPull1 (p1bucL η F)) :=
  p1buc6_H ha₂ _ (fun _ => rfl) rfl (fun _ _ => rfl)
    (fun _ _ => p1by_src_ghost η (by decide) _)
    (fun z => by
      change _ = (p1byLg η (NTSph.comp chain3.k 1 (rotS ntFlip z))).comp _
      rw [← p1cg_R_eq_flip]; rfl)
    fun w => p1buc8_To_ghost η F (v := 2) (by decide) w

/-- **Type `10`.** -/
theorem p1buc8_H10 (F : Form E2 chain3.X) :
    p1byH10 hη ha₁ F = p1bucGf a₁ (p1byU η) (p1bucL η F) := by
  rw [p1byH10, p1buc8_H0]; rfl

/-- **Type `01`.** -/
theorem p1buc8_H01 (F : Form E2 chain3.X) : p1byH01 hη ha₂ F =
    p1byTwo (p1byCmp 0 (p1bucL η F)) (p1byRot (p1bucPf a₂ (p1cgW2 (p1byU η))
      (p1byPull1 (p1bucL η F)))) := by
  rw [p1byH01, p1buc8_H1]; rfl

/-- **Type `11`.** -/
theorem p1buc8_H11 (F : Form E2 chain3.X) :
    p1byH11 hη ha₁ ha₂ F = p1bucGl a₁ a₂ (p1byU η) (p1bucL η F) := by
  refine p1buc6_H ha₂ _ (fun _ => rfl) rfl (fun _ _ => rfl)
    (fun z hz => (p1byFr2 (η := η) ha₁).src z hz) (fun z => ?_)
    fun w => p1buc8_To_ghost η F (v := 2) (by decide) w
  change zwPull (p1byS2 a₁) (p1bucPf a₁ (p1cgW1 (p1byU η)) (p1byPull0 (p1bucL η F))) z =
    (ContinuousLinearMap.id ℝ E2).comp
      (zwPull (p1byS2 a₁) ((p1byT0 hη ha₁).H (p1byPull0 F)) z)
  rw [ContinuousLinearMap.id_comp, p1buc8_H0]

end Glue

/-! ## 2. The pieces -/

/-- The form with components `α_A + χ₃ Γ⁻¹ ν_A`, `θ (α_B + ν_B) + r^*(θ (χ ν_{B'} + α_{B'}))`,
`α_C + ν_C`. -/
def p1bucSum (αA αB αB' αC νA νB νB' νC : Form E2 sphere3) : Form E2 chain3.X :=
  p1byMk (fun z => αA z + p1bu1Chi3 z • (p1bxFr z).comp (νA z))
    (fun w => p1csTh1 w • (αB w + νB w) +
      p1byRot (fun z => p1csTh1 z • (p1bu1Chi z • νB' z + αB' z)) w)
    (fun w => αC w + νC w)

/-- **The pieces of the pulled-back form** for the domain maps `D_A`, …, `E`, a cut-off `Θ` near `e₂`
and a cut-off `ϖ` between the two halves of `B`. -/
structure P1bucPcs (g : HolAutS2) (DA DB DC E : S2D) (a a' : ℂ × ℂ) (η η' : Section E2 chain3.X)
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
    (1 - Θ z) • p1bucRp a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) g DA z
  hB : ∀ w, αB w = ((1 - Θ w) * ϖ w) •
    (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 w))).comp
      (p1bucRm a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) g DB w)
  hB' : ∀ z, αB' z = ((1 - Θ z) * (1 - ϖ (gwIso_R z))) •
    (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 (gwIso_R z)))).comp
      (p1bucRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) g E z)
  hC : ∀ w, αC w = (1 - Θ w) • (p1bxTo (p1byU η' (NTSph.comp chain3.k 2 w))).comp
    (p1bucRm a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) g DC w)
  nA : ∀ z ∈ p1bxWp a'.1, νA z = Θ z • (p1bxTo (p1bucPm a'.1 (p1cgW1 (p1byU η')) z)).comp
    (p1bucRp a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) g DA z)
  nB : ∀ w ∈ p1bxWm a'.1, νB w = Θ w • (p1bxTo (p1bucMm a'.1 (p1cgW1 (p1byU η')) w)).comp
    (p1bucRm a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) g DB w)
  nB' : ∀ z ∈ p1bxWp a'.2, νB' z = Θ z • (p1bxTo (p1bucPm a'.2 (p1cgW2 (p1byU η')) z)).comp
    (p1bucRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) g E z)
  nC : ∀ w ∈ p1bxWm a'.2, νC w = Θ w • (p1bxTo (p1bucMm a'.2 (p1cgW2 (p1byU η')) w)).comp
    (p1bucRm a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) g DC w)

section Mid

variable {g : HolAutS2} {DB E : S2D} {a : ℂ × ℂ} {U : chain3.X.S → S2} {Φ : Form E2 chain3.X}

/-- **The two readings on `B` away from the nodes.** -/
lemma p1buc8_mid (hc : ∀ y, E (gwIso_R y) = gwIso_R (DB y)) (h1 : ‖a.1‖ < 1 / 2)
    (hB : ∀ w, U (NTSph.comp chain3.k 1 w) ∈ (φp).source) {w : S2}
    (m₁ : a.1 = 0 ∨ zyB a.1 (t4kI a.1 (DB w)) = 0)
    (m₂ : a.2 = 0 ∨ zyB a.2 (E (gwIso_R w)) = 1) :
    p1byRot (p1bucRp a.2 (p1cgW2 U) (p1byPull1 Φ) g E) w =
      p1bucRm a.1 (p1cgW1 U) (p1byPull0 Φ) g DB w := by
  have e3 : gwIso_R.trans E = DB.trans gwIso_R := Diffeomorph.ext fun y => hc y
  have e4 : p1byRot (zwPull E (p1byRot (p1byCmp 1 Φ))) = zwPull DB (p1byCmp 1 Φ) := by
    have h1 := zwPull_trans gwIso_R E (p1byRot (p1byCmp 1 Φ))
    have h2 := zwPull_trans DB gwIso_R (p1byRot (p1byCmp 1 Φ))
    rw [e3] at h1
    refine (h1.symm.trans h2).trans (congrArg (zwPull DB) (p1byRot_rot _))
  have e5 : p1bucRp a.2 (p1cgW2 U) (p1byPull1 Φ) g E (gwIso_R w) =
      (g.d (U (NTSph.comp chain3.k 1 (DB w)))).comp
        (zwPull E (p1byRot (p1byCmp 1 Φ)) (gwIso_R w)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    change g.d (p1bucPm a.2 (p1cgW2 U) (E (gwIso_R w)))
      (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ) (E (gwIso_R w)) _) = _
    have e : p1bucPm a.2 (p1cgW2 U) (E (gwIso_R w)) = U (NTSph.comp chain3.k 1 (DB w)) := by
      rw [p1buc6_mfar m₂]
      change U (NTSph.comp chain3.k 1 (rotS ntFlip (E (gwIso_R w)))) = _
      rw [← p1cg_R_eq_flip, hc, gwIso_R_R]
    rw [e, p1buc6_far m₂]
    rfl
  have e6 : p1bucRm a.1 (p1cgW1 U) (p1byPull0 Φ) g DB w =
      (g.d (U (NTSph.comp chain3.k 1 (DB w)))).comp (zwPull DB (p1byCmp 1 Φ) w) := by
    refine ContinuousLinearMap.ext fun v => ?_
    change g.d (p1bucMm a.1 (p1cgW1 U) (DB w))
      (p1bucMf a.1 (p1cgW1 U) (p1byPull0 Φ) (DB w) _) = _
    have h2 : p1cgW1 U (Sum.inr (DB w)) ∈ (φp).source := hB _
    rw [p1buc6_mfar' h1 h2 m₁, p1buc6_far' h1 h2 m₁]
    rfl
  rw [e6, ← e4, p1byRot_apply, e5]
  rfl

end Mid

section Sum

variable {g : HolAutS2} {DA DB DC E : S2D} {a a' : ℂ × ℂ} {η η' : Section E2 chain3.X}
  {Φ : Form E2 chain3.X} {Θ ϖ : S2 → ℝ} {αA αB αB' αC νA νB νB' νC : Form E2 sphere3}

lemma p1buc8_comb {p q : S2} {L : E2 →L[ℝ] E2} {t : ℝ} (h : t ≠ 1 → q = p) :
    (1 - t) • (p1bxTo p).comp L + t • (p1bxTo q).comp L = (p1bxTo q).comp L := by
  by_cases ht : t = 1
  · rw [ht, sub_self, zero_smul, zero_add, one_smul]
  · rw [h ht, ← add_smul, sub_add_cancel, one_smul]

lemma p1buc8_zc (T : E2 →L[ℝ] E2) : (0 : E2 →L[ℝ] E2).comp T = 0 :=
  ContinuousLinearMap.zero_comp T

lemma p1buc8_two {s t : ℝ} {L : E2 →L[ℝ] E2} (h : s + t = 1) : s • L + t • L = L := by
  rw [← add_smul, h, one_smul]

/-- **The sum of the pieces fulfils the conditions.** -/
theorem P1bucPcs.cond (Q : P1bucGeo DA DB DC E a a')
    (P : P1bucPcs g DA DB DC E a a' η η' Φ Θ ϖ αA αB αB' αC νA νB νB' νC) :
    P1bucCond g DA DB DC E a a' (p1byU η) (p1byU η') Φ
      (p1bucL η' (p1bucSum αA αB αB' αC νA νB νB' νC)) := by
  have gB : ∀ (ζ : Section E2 chain3.X) (w : S2), p1byU ζ (NTSph.comp chain3.k 1 w) ∈ (φp).source :=
    fun ζ w => p1by_src_ghost ζ (by decide) w
  have gC : ∀ w : S2, p1byU η' (NTSph.comp chain3.k 2 w) ∈ (φp).source :=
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
          (p1bucRm a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) g DB w) := fun w hW hw => by
    have hr := p1bv_ht_R w
    have t0 : Θ (gwIso_R w) = 0 := low _ (by rw [hr]; linarith)
    have hW2 : gwIso_R w ∈ p1bxWp a'.2 := wp _ (by rw [t0]; exact zero_ne_one)
    have e1 : νB' (gwIso_R w) = 0 := by rw [P.nB' _ hW2, t0, zero_smul]
    have hm : Θ w ≠ 1 → p1bucMm a'.1 (p1cgW1 (p1byU η')) w =
        p1byU η' (NTSph.comp chain3.k 1 w) := fun h =>
      p1buc6_mfar' (W := p1cgW1 (p1byU η')) Q.lt₁' (gB η' w) (P.far₁ w h).2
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
      have hmid := p1buc8_mid (g := g) (Φ := Φ) (a := a) (U := p1byU η) Q.compat Q.lt₁ (gB η)
        (w := w) (P.mid₁ w (by linarith)) (P.mid₂ _ (by rw [hr]; linarith))
      have e2 : ((1 - ϖ w) • (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 w))).comp
          (p1bucRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) g E (gwIso_R w))).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R w : E2 →L[ℝ] E2) =
          (1 - ϖ w) • (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 w))).comp
            (p1bucRm a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) g DB w) := by
        rw [← hmid]; rfl
      rw [p1csTh1_one (y := gwIso_R w) (by rw [hr]; linarith), one_smul]
      refine (congrArg (fun X : E2 →L[ℝ] E2 => _ + X) e2).trans ?_
      rw [t1, hm (by rw [t1]; exact zero_ne_one), zero_smul, add_zero, sub_zero, one_mul]
      exact p1buc8_two (add_sub_cancel _ _)
  have hBB' : ∀ z ∈ p1bxWp a'.2, -1 / 4 ≤ p1nsHt z →
      p1byRot (p1byCmp 1 (p1bucSum αA αB αB' αC νA νB νB' νC)) z =
        (p1bxTo (p1bucPm a'.2 (p1cgW2 (p1byU η')) z)).comp
          (p1bucRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) g E z) := fun z hW hz => by
    have hr := p1bv_ht_R z
    have t0 : Θ (gwIso_R z) = 0 := low _ (by rw [hr]; linarith)
    have hW2 : gwIso_R z ∈ p1bxWm a'.1 := wm _ (by rw [t0]; exact zero_ne_one)
    have e1 : νB (gwIso_R z) = 0 := by rw [P.nB _ hW2, t0, zero_smul]
    have hm : Θ z ≠ 1 → p1bucPm a'.2 (p1cgW2 (p1byU η')) z =
        p1byU η' (NTSph.comp chain3.k 1 (gwIso_R z)) := fun h => by
      rw [p1buc6_mfar (P.far₂ z h).1, p1cg_R_eq_flip]; rfl
    have hs : p1byRot (p1byCmp 1 (p1bucSum αA αB αB' αC νA νB νB' νC)) z =
        ((p1csTh1 (gwIso_R z) • (αB (gwIso_R z) + νB (gwIso_R z))).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2) : E2 →L[ℝ] E2) +
        p1csTh1 z • (p1bu1Chi z • νB' z + αB' z) := by
      have e2 := congrFun (p1byRot_rot (fun z => p1csTh1 z • (p1bu1Chi z • νB' z + αB' z))) z
      refine Eq.trans ?_ (congrArg (fun X : E2 →L[ℝ] E2 =>
        ((p1csTh1 (gwIso_R z) • (αB (gwIso_R z) + νB (gwIso_R z))).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2) : E2 →L[ℝ] E2) + X) e2)
      exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2)) (hF1 (gwIso_R z))
    rw [hs, e1, add_zero, P.hB (gwIso_R z), t0, sub_zero, one_mul, p1csTh1_one (y := z) (by linarith),
      one_smul, P.nB' z hW, P.hB' z]
    have hchi : p1bu1Chi z • Θ z • (p1bxTo (p1bucPm a'.2 (p1cgW2 (p1byU η')) z)).comp
        (p1bucRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) g E z) =
        Θ z • (p1bxTo (p1bucPm a'.2 (p1cgW2 (p1byU η')) z)).comp
          (p1bucRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) g E z) := by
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
      have hmid := p1buc8_mid (g := g) (Φ := Φ) (a := a) (U := p1byU η) Q.compat Q.lt₁ (gB η)
        (w := gwIso_R z) (P.mid₁ _ (by linarith)) (P.mid₂ _ (by rw [gwIso_R_R]; linarith))
      have hmid' : (p1bucRm a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) g DB (gwIso_R z)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2) =
            p1bucRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) g E z := by
        rw [← hmid]
        exact congrFun (p1byRot_rot (p1bucRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) g E)) z
      have e2 : (ϖ (gwIso_R z) • (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 (gwIso_R z)))).comp
          (p1bucRm a.1 (p1cgW1 (p1byU η)) (p1byPull0 Φ) g DB (gwIso_R z))).comp
            (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2) =
          ϖ (gwIso_R z) • (p1bxTo (p1byU η' (NTSph.comp chain3.k 1 (gwIso_R z)))).comp
            (p1bucRp a.2 (p1cgW2 (p1byU η)) (p1byPull1 Φ) g E z) := by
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
      p1buc6_mfar' (W := p1cgW2 (p1byU η')) Q.lt₂' (gC w) (P.far₂ w h).2

end Sum

end GWMemoir
