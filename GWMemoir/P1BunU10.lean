import GWMemoir.P1BunU9
import GWMemoir.P1CCa16

/-!
# The pieces of the pulled-back form from the three charts of a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `P1bucRl`: the relations of the glued maps at the two nodes; **`P1ccRel.toRl`**: they follow from
  the relation of the maps of a transition, for all four types of `(a₁, a₂)`;
* `p1buc10_sum`: the form on the chain of the pieces of the three charts;
* **`p1buc10_pcs`**: the parts away from the nodes and the parts at the two nodes in the three charts
  are the pieces `P1bucPcs` of the pulled-back form.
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

/-! ## 1. The relations of the glued maps -/

section Rel

/-- **The relations of the glued maps at the two nodes.** -/
structure P1bucRl (g : S2 → S2) (DA DB DC E : S2D) (a a' : ℂ × ℂ) (U U' : chain3.X.S → S2) :
    Prop where
  A : ∀ z, (a.1 ≠ 0 → a.2 ≠ 0 → -1 / 2 ≤ p1nsHt (t4kI a'.1 z)) →
    g (p1bucPm a.1 (p1cgW1 U) (DA z)) = p1bucPm a'.1 (p1cgW1 U') z
  B : ∀ w, -1 / 2 ≤ p1nsHt w →
    g (p1bucMm a.1 (p1cgW1 U) (DB w)) = p1bucMm a'.1 (p1cgW1 U') w
  B' : ∀ z, 1 / 4 ≤ p1nsHt z →
    g (p1bucPm a.2 (p1cgW2 U) (E z)) = p1bucPm a'.2 (p1cgW2 U') z
  C : ∀ w, (a.2 ≠ 0 → 1 / 4 ≤ p1nsHt (t4kI a'.2 w)) →
    g (p1bucMm a.2 (p1cgW2 U) (DC w)) = p1bucMm a'.2 (p1cgW2 U') w

variable {g : S2 → S2} {DA DB DC E : S2D} {a a' : ℂ × ℂ} {U U' : chain3.X.S → S2}

lemma p1buc10_far {b : ℂ} (hb : ‖b‖ < 1 / 2) {y : S2} (hy : p1nsHt y ≤ 43 / 50) :
    b = 0 ∨ zyB b y = 1 := by
  by_cases h0 : b = 0
  · exact Or.inl h0
  · exact Or.inr (p1bz11_far_ht ⟨h0, hb⟩ hy).1

/-- **The relations of the glued maps from the relation of a transition.** -/
theorem P1ccRel.toRl (R : P1ccRel stdCutoff g DA DB DC E a a' U U') (Q : P1bucGeo DA DB DC E a a')
    (hB : ∀ w, U (NTSph.comp chain3.k 1 w) ∈ (φp).source)
    (hB' : ∀ w, U' (NTSph.comp chain3.k 1 w) ∈ (φp).source) :
    P1bucRl g DA DB DC E a a' U U' := by
  have hh : ∀ y, p1nsHt (E y) ≤ p1nsHt y + 1 / 1600 ∧ p1nsHt y - 1 / 1600 ≤ p1nsHt (E y) := fun y => by
    have := abs_lt.1 (Q.ht y); constructor <;> linarith
  have hA : ∀ z, (a.1 ≠ 0 → a.2 ≠ 0 → -1 / 2 ≤ p1nsHt (t4kI a'.1 z)) →
      g (p1bucPm a.1 (p1cgW1 U) (DA z)) = p1bucPm a'.1 (p1cgW1 U') z := fun z hz => by
    by_cases h : a.1 = 0
    · rw [p1buc6_Pm0 h, p1buc6_Pm0 (Q.z₁.2 h)]
      exact (R.A h z).symm
    · have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
      obtain ⟨w, hw0⟩ : ∃ w, p1byS2 a'.1 w = z := ⟨(p1byS2 a'.1).symm z, (p1byS2 a'.1).apply_symm_apply z⟩
      subst hw0
      rw [p1buc6_Pm1 h, p1buc6_Pm1 h', Q.scale h]
      by_cases h2 : a.2 = 0
      · exact (R.AB h h2 w).symm
      · have hw := hz h h2
        rw [p1by_I_S ⟨h', Q.lt₁'⟩, p1bv_ht_R] at hw
        have e := R.ABC h h2 w
        have e1 := p1buc6_mfar (W := p1cgGl10 U' stdCutoff a'.1)
          (p1buc10_far Q.lt₂' (y := w) (by linarith))
        have e2 := p1buc6_mfar (W := p1cgGl10 U stdCutoff a.1)
          (p1buc10_far Q.lt₂ (y := E w) (by linarith [(hh w).1]))
        rw [p1buc6_Pm1 fun e => h2 (Q.z₂.1 e)] at e1
        rw [p1buc6_Pm1 h2] at e2
        exact (congrArg g e2).symm.trans (e.symm.trans e1)
  have hB1 : ∀ w, -1 / 2 ≤ p1nsHt w →
      g (p1bucMm a.1 (p1cgW1 U) (DB w)) = p1bucMm a'.1 (p1cgW1 U') w := fun w hw => by
    by_cases h : a.1 = 0
    · rw [p1buc6_Mm0 h, p1buc6_Mm0 (Q.z₁.2 h)]
      by_cases h2 : a.2 = 0
      · exact (R.B h h2 w).symm
      · have hr := p1bv_ht_R w
        have e := R.BC h h2 (gwIso_R w)
        have e1 := p1buc6_mfar (W := p1cgW2 U')
          (p1buc10_far Q.lt₂' (y := gwIso_R w) (by linarith))
        have e2 := p1buc6_mfar (W := p1cgW2 U)
          (p1buc10_far Q.lt₂ (y := E (gwIso_R w)) (by linarith [(hh (gwIso_R w)).1]))
        rw [p1buc6_Pm1 fun e => h2 (Q.z₂.1 e)] at e1
        rw [p1buc6_Pm1 h2] at e2
        have k1 : p1cgW2 U' (Sum.inl (gwIso_R w)) = p1cgW1 U' (Sum.inr w) := by
          change p1cgCmp U' 1 (rotS ntFlip (gwIso_R w)) = p1cgCmp U' 1 w
          rw [← p1cg_R_eq_flip, gwIso_R_R]
        have k2 : p1cgW2 U (Sum.inl (E (gwIso_R w))) = p1cgW1 U (Sum.inr (DB w)) := by
          change p1cgCmp U 1 (rotS ntFlip (E (gwIso_R w))) = p1cgCmp U 1 (DB w)
          rw [← p1cg_R_eq_flip, Q.compat, gwIso_R_R]
        exact (congrArg g (e2.trans k2)).symm.trans (e.symm.trans (e1.trans k1))
    · have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
      have e := hA (t4kI a'.1 w) fun _ _ => by rw [t4kI_invol ⟨h', Q.lt₁'⟩]; exact hw
      rw [p1buc6_Pm1 h, p1buc6_Pm1 h'] at e
      rw [p1buc6_Mm1 h, p1buc6_Mm1 h', Q.c₁ h, t4kI_invol ⟨h, Q.lt₁⟩]
      exact e
  have hB2 : ∀ z, 1 / 4 ≤ p1nsHt z →
      g (p1bucPm a.2 (p1cgW2 U) (E z)) = p1bucPm a'.2 (p1cgW2 U') z := fun z hz => by
    by_cases h : a.1 = 0
    · by_cases h2 : a.2 = 0
      · rw [p1buc6_Pm0 h2, p1buc6_Pm0 (Q.z₂.2 h2)]
        change g (p1cgCmp U 1 (rotS ntFlip (E z))) = p1cgCmp U' 1 (rotS ntFlip z)
        have e := Q.compat (gwIso_R z)
        rw [gwIso_R_R] at e
        rw [← p1cg_R_eq_flip, ← p1cg_R_eq_flip, e, gwIso_R_R]
        exact (R.B h h2 _).symm
      · rw [p1buc6_Pm1 h2, p1buc6_Pm1 fun e => h2 (Q.z₂.1 e)]
        exact (R.BC h h2 z).symm
    · have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
      have n1 := (p1buc7_near (a₂ := a'.2) (Φ := 0) ⟨h', Q.lt₁'⟩ hB' Q.lt₂' (z := z)
        (p1by_nr_ht (by linarith))).1
      have n2 := (p1buc7_near (a₂ := a.2) (Φ := 0) ⟨h, Q.lt₁⟩ hB Q.lt₂ (z := E z)
        (p1by_nr_ht (by linarith [(hh z).2]))).1
      rw [← n1, ← n2]
      by_cases h2 : a.2 = 0
      · rw [p1buc6_Pm0 h2, p1buc6_Pm0 (Q.z₂.2 h2)]
        exact (R.AB h h2 z).symm
      · rw [p1buc6_Pm1 h2, p1buc6_Pm1 fun e => h2 (Q.z₂.1 e)]
        exact (R.ABC h h2 z).symm
  refine ⟨hA, hB1, hB2, fun w hw => ?_⟩
  by_cases h2 : a.2 = 0
  · rw [p1buc6_Mm0 h2, p1buc6_Mm0 (Q.z₂.2 h2)]
    exact (R.C h2 w).symm
  · have h2' : a'.2 ≠ 0 := fun e => h2 (Q.z₂.1 e)
    have e := hB2 (t4kI a'.2 w) (hw h2)
    rw [p1buc6_Pm1 h2, p1buc6_Pm1 h2'] at e
    rw [p1buc6_Mm1 h2, p1buc6_Mm1 h2', Q.c₂ h2, t4kI_invol ⟨h2, Q.lt₂⟩]
    exact e

end Rel

/-! ## 2. The sum on the chain -/

section Sum

/-- **The form on the chain of the parts in the three charts.** -/
theorem p1buc10_sum {μA μB μC μD ν₁ ν₂ : Form E2 twoSpheres}
    (hA : ∀ w, μA (Sum.inr w) = 0) (hB : ∀ z, μB (Sum.inl z) = 0) (hC : ∀ z, μC (Sum.inl z) = 0)
    (hD : ∀ z, μD (Sum.inl z) = 0) :
    p1bucO1 (μA + μB + p1bvUf ν₁) + p1bucO2 (μC + p1bvUf ν₂) + p1bucO3 μD =
      p1bucSum (p1byL μA) (p1byR μB) (p1byR μD) (p1byR μC) (p1byL ν₁) (p1byR ν₁) (p1byL ν₂)
        (p1byR ν₂) := by
  have z0 : ∀ L : E2 →L[ℝ] E2, (0 : E2 →L[ℝ] E2).comp L = 0 := fun L =>
    ContinuousLinearMap.zero_comp L
  have cmp : ∀ (F G : Form E2 chain3.X), (∀ v, p1byCmp v F = p1byCmp v G) → F = G := fun F G h => by
    funext y
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
    exact congrFun (h v) z
  refine cmp _ _ fun v => ?_
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · refine funext fun z : S2 => ?_
    change μA (Sum.inl z) + μB (Sum.inl z) + p1bvUf ν₁ (Sum.inl z) + 0 + 0 = _
    rw [hB, add_zero, add_zero, add_zero]; rfl
  · refine funext fun w : S2 => ?_
    change p1csTh1 w • (μA (Sum.inr w) + μB (Sum.inr w) + p1bvUf ν₁ (Sum.inr w)) +
      p1byRot (fun z => p1csTh1 z • (p1bvQf (μC + p1bvUf ν₂) (Sum.inl z))) w +
      p1byRot (fun z => p1csTh1 z • (μD (Sum.inr z))) w =
      p1csTh1 w • (μB (Sum.inr w) + ν₁ (Sum.inr w)) + p1byRot (fun z => p1csTh1 z •
        (p1bu1Chi z • ν₂ (Sum.inl z) + μD (Sum.inr z))) w
    rw [hA, zero_add, add_assoc]
    have e : ∀ z : S2, p1bvQf (μC + p1bvUf ν₂) (Sum.inl z) = p1bu1Chi z • ν₂ (Sum.inl z) := fun z => by
      change p1bu1Chi z • (p1bxTo z).comp (μC (Sum.inl z) + p1bu1Chi3 z •
        (p1bxFr z).comp (ν₂ (Sum.inl z))) = _
      by_cases h : p1bu1Chi z = 0
      · rw [h, zero_smul, zero_smul]
      · rw [hC, zero_add, p1bu1Chi3_eq h, one_smul, ← ContinuousLinearMap.comp_assoc]
        exact congrArg _ ((congrArg (fun T : E2 →L[ℝ] E2 => T.comp (ν₂ (Sum.inl z)))
          (p1bxTo_Fr (p1bu1_source (by linarith [p1bu1Chi_ht h])))).trans
            (ContinuousLinearMap.id_comp _))
    refine congrArg₂ (· + ·) rfl ?_
    have e2 : p1csTh1 (gwIso_R w) • p1bvQf (μC + p1bvUf ν₂) (Sum.inl (gwIso_R w)) +
        p1csTh1 (gwIso_R w) • μD (Sum.inr (gwIso_R w)) = p1csTh1 (gwIso_R w) •
          (p1bu1Chi (gwIso_R w) • ν₂ (Sum.inl (gwIso_R w)) + μD (Sum.inr (gwIso_R w))) := by
      rw [smul_add, e]
    refine Eq.trans ?_ (congrArg (fun T : E2 →L[ℝ] E2 => T.comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R w : E2 →L[ℝ] E2)) e2)
    exact (ContinuousLinearMap.add_comp _ _ _).symm
  · refine funext fun w : S2 => ?_
    change (0 : E2 →L[ℝ] E2) + (μC (Sum.inr w) + ν₂ (Sum.inr w)) +
      p1bu1Chi w • (p1bxTo w).comp (μD (Sum.inl w)) = μC (Sum.inr w) + ν₂ (Sum.inr w)
    rw [hD, ContinuousLinearMap.comp_zero, smul_zero, add_zero, zero_add]

end Sum

/-! ## 3. The pieces -/

section Pcs

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (x x' : (ntEuSc C) 0) (F : Form E2 chain3.X)

/-- **The cut-offs and the parameters**: `Θ` lives near `e₂`, the necks of the source and of the target
lie where `Θ = 1`, and `ϖ` separates the two halves of `B`. -/
structure P1bucCut (Θ ϖ : S2 → ℝ) (DA DB DC E : S2D) (a a' : ℂ × ℂ) : Prop where
  supp : ∀ z, Θ z ≠ 0 → 399 / 400 + 1 / 1600 ≤ p1nsHt z
  one : ∀ z, 1 / 4 ≤ p1nsHt z → ϖ z = 1
  zero : ∀ z, p1nsHt z ≤ -1 / 4 → ϖ z = 0
  far₁ : ∀ z, Θ z ≠ 1 →
    (a'.1 = 0 ∨ zyB a'.1 z = 1) ∧ (a'.1 = 0 ∨ zyB a'.1 (t4kI a'.1 z) = 0)
  far₂ : ∀ z, Θ z ≠ 1 →
    (a'.2 = 0 ∨ zyB a'.2 z = 1) ∧ (a'.2 = 0 ∨ zyB a'.2 (t4kI a'.2 z) = 0)
  sA : ∀ z, Θ z ≠ 1 → a.1 = 0 ∨ zyB a.1 (DA z) = 1
  sB : ∀ w, Θ w ≠ 1 → a.1 = 0 ∨ zyB a.1 (t4kI a.1 (DB w)) = 0
  sB' : ∀ z, Θ z ≠ 1 → a.2 = 0 ∨ zyB a.2 (E z) = 1
  sC : ∀ w, Θ w ≠ 1 → a.2 = 0 ∨ zyB a.2 (t4kI a.2 (DC w)) = 0

variable {g : HolAutS2} {DA DB DC E : S2D} {a a' : ℂ × ℂ} {Θ ϖ : S2 → ℝ}

set_option hygiene false in
local notation "η₁" => p1ccEt1 C (p1ccOA hσ 0 x)
set_option hygiene false in
local notation "η₁'" => p1ccEt1 C (p1ccOA hσ 0 x')
set_option hygiene false in
local notation "ηo" => p1ccEt2 C (p1ccOB h1 0 x)
set_option hygiene false in
local notation "ηo'" => p1ccEt2 C (p1ccOB h1 0 x')
set_option hygiene false in
local notation "η₂" => p1ccEt2 C (p1ccPB h1 x)
set_option hygiene false in
local notation "η₃" => p1bucEt3 C (p1bucOC h1 0 x)
set_option hygiene false in
local notation "η₃'" => p1bucEt3 C (p1bucOC h1 0 x')

/-- A form given by its image under `KM` is given by its reading at `e₂`. -/
lemma p1buc10_of_KM {η : Section E2 twoSpheres} {w : S2} {L R : E2 →L[ℝ] E2} {t : ℝ} {p : S2}
    (h : (p1bxKM η w).comp L = t • R) (hp : t ≠ 0 → p1bxPre η (Sum.inr w) = p) :
    L = t • (p1bxTo p).comp R := by
  rw [← p1buc6_To_KM η w L, h, ContinuousLinearMap.comp_smul]
  by_cases ht : t = 0
  · rw [ht, zero_smul, zero_smul]
  · rw [hp ht]

/-- **The parts in the three charts are the pieces of the pulled-back form.** -/
theorem p1buc10_pcs (Q : P1bucGeo DA DB DC E a a') (K : P1bucCut Θ ϖ DA DB DC E a a')
    (R : P1bucRl g.φ DA DB DC E a a' (p1byU (ntKEta C x)) (p1byU (ntKEta C x')))
    {μA μB μC μD ν₁ ν₂ : Form E2 twoSpheres}
    (hA : ∀ z, (p1bu1M η₁' z).comp (μA (Sum.inl z)) =
      (1 - Θ z) • p1bxOmP g DA 0 η₁ (p1bucI1 F) z)
    (hB : ∀ w, (p1bxKM η₁' w).comp (μB (Sum.inr w)) =
      ((1 - Θ w) * ϖ w) • p1bxOmM g DB 0 η₁ (p1bucI1 F) w)
    (hC : ∀ w, (p1bxKM ηo' w).comp (μC (Sum.inr w)) =
      (1 - Θ w) • p1bxOmM g DC 0 ηo (p1bucI2 F) w)
    (hD : ∀ z, (p1bxKM η₃' z).comp (μD (Sum.inr z)) =
      ((1 - Θ z) * (1 - ϖ (gwIso_R z))) • p1bxOmM g E 0 η₃ (p1bucI3 F) z)
    (n₁ : ∀ z ∈ p1bxWp a'.1, ν₁ (Sum.inl z) = Θ z • p1bxGaP g DA a.1 η₁ (p1bucI1 F) z)
    (n₂ : ∀ z ∈ p1bxWm a'.1, ν₁ (Sum.inr z) = Θ z • p1bxGaM g DB a.1 η₁ (p1bucI1 F) z)
    (n₃ : ∀ z ∈ p1bxWp a'.2, ν₂ (Sum.inl z) = Θ z • p1bxGaP g E a.2 η₂ (p1bucI2 F) z)
    (n₄ : ∀ z ∈ p1bxWm a'.2, ν₂ (Sum.inr z) = Θ z • p1bxGaM g DC a.2 η₂ (p1bucI2 F) z) :
    P1bucPcs g DA DB DC E a a' (ntKEta C x) (ntKEta C x') (p1bucL (ntKEta C x) F) Θ ϖ
      (p1byL μA) (p1byR μB) (p1byR μD) (p1byR μC) (p1byL ν₁) (p1byR ν₁) (p1byL ν₂)
        (p1byR ν₂) := by
  have z0 : ‖(0 : ℂ)‖ < 1 / 2 := by rw [norm_zero]; norm_num
  have srcB : ∀ (y : (ntEuSc C) 0) (w : S2),
      p1byU (ntKEta C y) (NTSph.comp chain3.k 1 w) ∈ (φp).source :=
    fun y w => p1by_src_ghost _ (by decide) w
  have srcC : ∀ (y : (ntEuSc C) 0) (w : S2),
      p1byU (ntKEta C y) (NTSph.comp chain3.k 2 w) ∈ (φp).source :=
    fun y w => p1by_src_ghost _ (by decide) w
  have hE : ∀ y, |p1nsHt (E y) - p1nsHt y| < 1 / 1600 := Q.ht
  have hDB : ∀ y, |p1nsHt (DB y) - p1nsHt y| < 1 / 1600 := fun y => by
    have h := hE (gwIso_R y)
    rw [Q.compat, p1bv_ht_R, p1bv_ht_R] at h
    have h2 := abs_lt.1 h
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have low : ∀ z, p1nsHt z ≤ 1 / 2 → Θ z ≠ 1 := fun z hz h => by
    have := K.supp z (by rw [h]; exact one_ne_zero); linarith
  -- the parts away from the nodes
  have fA : ∀ z, Θ z ≠ 1 → p1bxOmP g DA 0 η₁ (p1bucI1 F) z =
      p1bucRp a.1 (p1cgW1 (p1byU (ntKEta C x))) (p1byPull0 (p1bucL (ntKEta C x) F)) g DA z :=
    fun z hz => by
      rw [p1buc9_farP (K.sA z hz)]
      change (g.d (p1bxMP 0 η₁ (DA z))).comp (zwPull DA (p1bxWP 0 η₁ (p1bucI1 F)) z) = _
      rw [p1buc6_WP z0]
      exact p1buc9_congrP z0 (p1buc9_v1A hσ x F _).1 (p1buc9_v1A hσ x F _).2
        fun h _ => absurd rfl h
  have fB : ∀ w, Θ w ≠ 1 → -1 / 4 ≤ p1nsHt w → p1bxOmM g DB 0 η₁ (p1bucI1 F) w =
      p1bucRm a.1 (p1cgW1 (p1byU (ntKEta C x))) (p1byPull0 (p1bucL (ntKEta C x) F)) g DB w :=
    fun w hw hh => by
      have hh' : -1 / 2 ≤ p1nsHt (DB w) := by linarith [(abs_lt.1 (hDB w)).1]
      rw [p1buc9_farM Q.lt₁ (srcB x _) (K.sB w hw)]
      change (g.d (p1bxMM 0 η₁ (DB w))).comp (zwPull DB (p1bxWM 0 η₁ (p1bucI1 F)) w) = _
      rw [p1buc6_WM z0]
      exact p1buc9_congrM z0 (p1buc9_v1B hσ x F hh').1 (p1buc9_v1B hσ x F hh').2
        fun h => absurd rfl h
  have fC : ∀ w, Θ w ≠ 1 → p1bxOmM g DC 0 ηo (p1bucI2 F) w =
      p1bucRm a.2 (p1cgW2 (p1byU (ntKEta C x))) (p1byPull1 (p1bucL (ntKEta C x) F)) g DC w :=
    fun w hw => by
      have hv := p1buc9_v2C x F ηo (p1buc9_OB_inr h1 x) (DC w)
      rw [p1buc9_farM Q.lt₂ (srcC x _) (K.sC w hw)]
      change (g.d (p1bxMM 0 ηo (DC w))).comp (zwPull DC (p1bxWM 0 ηo (p1bucI2 F)) w) = _
      rw [p1buc6_WM z0]
      exact p1buc9_congrM z0 hv.1 hv.2 fun h => absurd rfl h
  have fD : ∀ z, Θ z ≠ 1 → -1 / 4 ≤ p1nsHt z → p1bxOmM g E 0 η₃ (p1bucI3 F) z =
      p1bucRp a.2 (p1cgW2 (p1byU (ntKEta C x))) (p1byPull1 (p1bucL (ntKEta C x) F)) g E z :=
    fun z hz hh => by
      have hh' : -1 / 2 ≤ p1nsHt (E z) := by linarith [(abs_lt.1 (hE z)).1]
      have hv := p1buc9_v3 h1 x F hh'
      rw [p1buc9_farP (K.sB' z hz)]
      change (g.d (p1bxMM 0 η₃ (E z))).comp (zwPull E (p1bxWM 0 η₃ (p1bucI3 F)) z) = _
      rw [p1buc6_WM z0, p1buc6_MM]
      refine ContinuousLinearMap.ext fun v => ?_
      change g.d (p1bucMm 0 (p1bxPre η₃) (E z)) (p1bucMf 0 (p1bxPre η₃) _ (E z) _) =
        g.d (p1bucPm 0 _ (E z)) (p1bucPf 0 _ _ (E z) _)
      rw [p1buc6_Mm0 rfl, p1buc6_Mf0 rfl, p1buc6_Pm0 rfl, p1buc6_far (Or.inl rfl)]
      change g.d (p1bxPre η₃ (Sum.inr (E z))) (p1bucOm η₃ (p1bucI3 F) (Sum.inr (E z)) _) = _
      rw [hv.1, hv.2]
  have sm : ∀ {t s : ℝ} {L L' : E2 →L[ℝ] E2}, ((1 - t) * s ≠ 0 → L = L') →
      ((1 - t) * s) • L = ((1 - t) * s) • L' := fun {t s L L'} h => by
    by_cases h0 : (1 - t) * s = 0
    · rw [h0, zero_smul, zero_smul]
    · rw [h h0]
  have ne1 : ∀ {t s : ℝ}, (1 - t) * s ≠ 0 → t ≠ 1 ∧ s ≠ 0 := fun {t s} h =>
    ⟨fun e => h (by rw [e, sub_self, zero_mul]), fun e => h (by rw [e, mul_zero])⟩
  -- the parts at the nodes
  have hWp : ∀ {b : ℂ}, ‖b‖ < 1 / 2 → ∀ z ∈ p1bxWp b, b ≠ 0 → 43 / 50 < p1nsHt (t4kI b z) :=
    fun {b} hb z hz h0 => p1buc6_ht_I ⟨h0, hb⟩ (hz.resolve_left h0)
  have hE2 : ∀ w ∈ p1bxWm a'.2, a.2 ≠ 0 → t4kI a.2 (DC w) = E (t4kI a'.2 w) ∧
      399 / 400 + 1 / 1600 ≤ p1nsHt (t4kI a'.2 w) := fun w hw h => by
    have h' : a'.2 ≠ 0 := fun e => h (Q.z₂.1 e)
    refine ⟨by rw [Q.c₂ h, t4kI_invol ⟨h, Q.lt₂⟩], K.supp _ fun h0 => ?_⟩
    exact (hw.resolve_left h') (((K.far₂ _ (by rw [h0]; exact zero_ne_one)).1).resolve_left h')
  refine ⟨fun z h => by linarith [K.supp z h], K.one, K.zero, K.far₁, K.far₂,
    fun w h => K.sB w (low w h), fun z h => K.sB' z (low z h), fun z => ?_, fun w => ?_, fun z => ?_,
    fun w => ?_, fun z hz => ?_, fun w hw => ?_, fun z hz => ?_, fun w hw => ?_⟩
  · have e : p1bu1M η₁' z = p1byLg (ntKEta C x') (NTSph.comp chain3.k 0 z) := by
      rw [p1buc9_eta, p1byLg, p1cs_fold_A, p1bu1M, p1ccOA_eta]; rfl
    rw [← e]
    refine (hA z).trans ?_
    have h := sm (t := Θ z) (s := 1) (fun h => fA z (ne1 h).1)
    rwa [mul_one] at h
  · refine (p1buc10_of_KM (p := p1byU (ntKEta C x') (NTSph.comp chain3.k 1 w)) (hB w) fun ht => ?_).trans (sm fun h => ?_)
    · have : -1 / 4 < p1nsHt w := by
        by_contra hc; exact (ne1 ht).2 (K.zero w (not_lt.1 hc))
      exact (p1buc9_v1B hσ x' F (by linarith)).1
    · have : -1 / 4 < p1nsHt w := by
        by_contra hc; exact (ne1 h).2 (K.zero w (not_lt.1 hc))
      rw [fB w (ne1 h).1 this.le]
  · have hh : (1 - Θ z) * (1 - ϖ (gwIso_R z)) ≠ 0 → -1 / 4 < p1nsHt z := fun h => by
      by_contra hc
      exact (ne1 h).2 (by rw [K.one _ (by
        have hr : p1nsHt (gwIso_R z) = -p1nsHt z := p1bv_ht_R z
        linarith), sub_self])
    refine (p1buc10_of_KM (p := p1byU (ntKEta C x') (NTSph.comp chain3.k 1 (rotS ntFlip z))) (hD z)
      fun ht => ?_).trans (sm fun h => ?_)
    · have e := (p1buc9_v3 h1 x' F (z := z) (by linarith [hh ht])).1
      exact e
    · have e : gwIso_R z = rotS ntFlip z := p1cg_R_eq_flip z
      rw [fD z (ne1 h).1 (hh h).le]
      exact congrArg (fun y : S2 => (p1bxTo (p1byU (ntKEta C x') (NTSph.comp chain3.k 1 y))).comp
        (p1bucRp a.2 (p1cgW2 (p1byU (ntKEta C x))) (p1byPull1 (p1bucL (ntKEta C x) F)) g E z)) e.symm
  · have h := sm (t := Θ w) (s := 1) (L := (p1bxTo (p1byU (ntKEta C x') (NTSph.comp chain3.k 2 w))).comp
      (p1bxOmM g DC 0 ηo (p1bucI2 F) w)) (fun h => by rw [fC w (ne1 h).1])
    rw [mul_one] at h
    refine (p1buc10_of_KM (p := p1byU (ntKEta C x') (NTSph.comp chain3.k 2 w)) (hC w) fun _ => ?_).trans h
    exact (p1buc9_v2C x' F ηo' (p1buc9_OB_inr h1 x') w).1
  · refine (n₁ z hz).trans (congrArg (fun L : E2 →L[ℝ] E2 => Θ z • L) ?_)
    have hz2 : a.1 ≠ 0 → -1 / 2 ≤ p1nsHt (t4kI a.1 (DA z)) := fun h => by
      have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
      have e := Q.c₁ h (t4kI a'.1 z)
      rw [t4kI_invol ⟨h', Q.lt₁'⟩] at e
      rw [← e]
      linarith [(abs_lt.1 (hDB (t4kI a'.1 z))).1, hWp Q.lt₁' z hz h']
    have k1 : p1bucPm a.1 (p1bxPre η₁) (DA z) = p1bucPm a.1 (p1cgW1 (p1byU (ntKEta C x))) (DA z) :=
      p1buc6_mcongr Q.lt₁ (p1buc9_v1A hσ x F _).1 fun h _ => (p1buc9_v1B hσ x F (hz2 h)).1
    have k2 : p1bxOmP g DA a.1 η₁ (p1bucI1 F) z = p1bucRp a.1 (p1cgW1 (p1byU (ntKEta C x)))
        (p1byPull0 (p1bucL (ntKEta C x) F)) g DA z := by
      change (g.d (p1bxMP a.1 η₁ (DA z))).comp (zwPull DA (p1bxWP a.1 η₁ (p1bucI1 F)) z) = _
      rw [p1buc6_WP Q.lt₁]
      exact p1buc9_congrP Q.lt₁ (p1buc9_v1A hσ x F _).1 (p1buc9_v1A hσ x F _).2
        fun h _ => p1buc9_v1B hσ x F (hz2 h)
    have k3 := R.A z fun h _ => by
      linarith [hWp Q.lt₁' z hz fun e => h (Q.z₁.1 e)]
    change (p1bxTo (g.φ (p1bucPm a.1 (p1bxPre η₁) (DA z)))).comp
      (p1bxOmP g DA a.1 η₁ (p1bucI1 F) z) = _
    rw [k1, k2, k3]
  · by_cases ht : Θ w = 0
    · refine (n₂ w hw).trans ?_
      rw [ht, zero_smul, zero_smul]
    refine (n₂ w hw).trans (congrArg (fun L : E2 →L[ℝ] E2 => Θ w • L) ?_)
    have h9 := K.supp w ht
    have hh' : -1 / 2 ≤ p1nsHt (DB w) := by linarith [(abs_lt.1 (hDB w)).1]
    have k1 : p1bucMm a.1 (p1bxPre η₁) (DB w) = p1bucMm a.1 (p1cgW1 (p1byU (ntKEta C x))) (DB w) := by
      by_cases h : a.1 = 0
      · rw [p1buc6_Mm0 h, p1buc6_Mm0 h]; exact (p1buc9_v1B hσ x F hh').1
      · rw [p1buc6_Mm1 h, p1buc6_Mm1 h, ← p1buc6_Pm1 h, ← p1buc6_Pm1 h]
        refine p1buc6_mcongr Q.lt₁ (p1buc9_v1A hσ x F _).1 fun _ _ => ?_
        exact (p1buc9_v1B hσ x F (by rw [t4kI_invol ⟨h, Q.lt₁⟩]; exact hh')).1
    have k2 : p1bxOmM g DB a.1 η₁ (p1bucI1 F) w = p1bucRm a.1 (p1cgW1 (p1byU (ntKEta C x)))
        (p1byPull0 (p1bucL (ntKEta C x) F)) g DB w := by
      change (g.d (p1bxMM a.1 η₁ (DB w))).comp (zwPull DB (p1bxWM a.1 η₁ (p1bucI1 F)) w) = _
      rw [p1buc6_WM Q.lt₁]
      exact p1buc9_congrM Q.lt₁ (p1buc9_v1B hσ x F hh').1 (p1buc9_v1B hσ x F hh').2
        fun _ => p1buc9_v1A hσ x F _
    change (p1bxTo (g.φ (p1bucMm a.1 (p1bxPre η₁) (DB w)))).comp
      (p1bxOmM g DB a.1 η₁ (p1bucI1 F) w) = _
    rw [k1, k2, R.B w (by linarith)]
  · by_cases ht : Θ z = 0
    · refine (n₃ z hz).trans ?_
      rw [ht, zero_smul, zero_smul]
    refine (n₃ z hz).trans (congrArg (fun L : E2 →L[ℝ] E2 => Θ z • L) ?_)
    have h9 := K.supp z ht
    have hh' : 399 / 400 ≤ p1nsHt (E z) := by linarith [(abs_lt.1 (hE z)).1]
    have hv := p1buc9_v2B h1 x F hh'
    have k1 : p1bucPm a.2 (p1bxPre η₂) (E z) = p1bucPm a.2 (p1cgW2 (p1byU (ntKEta C x))) (E z) :=
      p1buc6_mcongr Q.lt₂ hv.1 fun _ _ => (p1buc9_v2C x F η₂ (p1ccUx_PB_inr h1 x) _).1
    have k2 : p1bxOmP g E a.2 η₂ (p1bucI2 F) z = p1bucRp a.2 (p1cgW2 (p1byU (ntKEta C x)))
        (p1byPull1 (p1bucL (ntKEta C x) F)) g E z := by
      change (g.d (p1bxMP a.2 η₂ (E z))).comp (zwPull E (p1bxWP a.2 η₂ (p1bucI2 F)) z) = _
      rw [p1buc6_WP Q.lt₂]
      exact p1buc9_congrP Q.lt₂ hv.1 hv.2 fun _ _ => p1buc9_v2C x F η₂ (p1ccUx_PB_inr h1 x) _
    change (p1bxTo (g.φ (p1bucPm a.2 (p1bxPre η₂) (E z)))).comp
      (p1bxOmP g E a.2 η₂ (p1bucI2 F) z) = _
    rw [k1, k2, R.B' z (by linarith)]
  · refine (n₄ w hw).trans (congrArg (fun L : E2 →L[ℝ] E2 => Θ w • L) ?_)
    have hv : a.2 ≠ 0 → 399 / 400 ≤ p1nsHt (t4kI a.2 (DC w)) := fun h => by
      have h2 := hE2 w hw h
      rw [h2.1]; linarith [(abs_lt.1 (hE (t4kI a'.2 w))).1, h2.2]
    have hc := p1buc9_v2C x F η₂ (p1ccUx_PB_inr h1 x) (DC w)
    have k1 : p1bucMm a.2 (p1bxPre η₂) (DC w) = p1bucMm a.2 (p1cgW2 (p1byU (ntKEta C x))) (DC w) := by
      by_cases h : a.2 = 0
      · rw [p1buc6_Mm0 h, p1buc6_Mm0 h]; exact hc.1
      · rw [p1buc6_Mm1 h, p1buc6_Mm1 h, ← p1buc6_Pm1 h, ← p1buc6_Pm1 h]
        exact p1buc6_mcongr Q.lt₂ (p1buc9_v2B h1 x F (hv h)).1 fun _ _ =>
          (p1buc9_v2C x F η₂ (p1ccUx_PB_inr h1 x) _).1
    have k2 : p1bxOmM g DC a.2 η₂ (p1bucI2 F) w = p1bucRm a.2 (p1cgW2 (p1byU (ntKEta C x)))
        (p1byPull1 (p1bucL (ntKEta C x) F)) g DC w := by
      change (g.d (p1bxMM a.2 η₂ (DC w))).comp (zwPull DC (p1bxWM a.2 η₂ (p1bucI2 F)) w) = _
      rw [p1buc6_WM Q.lt₂]
      exact p1buc9_congrM Q.lt₂ hc.1 hc.2 fun h => p1buc9_v2B h1 x F (hv h)
    have k3 := R.C w fun h => by linarith [(hE2 w hw h).2]
    change (p1bxTo (g.φ (p1bucMm a.2 (p1bxPre η₂) (DC w)))).comp
      (p1bxOmM g DC a.2 η₂ (p1bucI2 F) w) = _
    rw [k1, k2, k3]

end Pcs

end GWMemoir
