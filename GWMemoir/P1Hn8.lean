import GWMemoir.P1Hn7

/-!
# The pieces of the pulled-back form near two nodes, for target maps depending on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` at the centres `y ↦ M_{c(y)}(u₀(y))`.

The changes of target are families `G_A`, `G_B`, `G_C` on the three spheres of the chain.  At the
first node they give `p1hnGP a'₁ G_A G_B`, `p1hnGM a'₁ G_A G_B`, at the second node
`p1hnGP a'₂ (G_B ∘ R) G_C`, `p1hnGM a'₂ (G_B ∘ R) G_C`.

* `P1hnRl`: the relations of the glued maps at the two nodes, for four families;
* `p1hn8_gcp`: the four families above are compatible;
* **`p1hn8_toRl`**: their relations follow from `GWMemoir.P1heCcRel`;
* **`p1hn8_pcs`**: the parts in the three charts are the pieces of the pulled-back form;
* **`p1hn8_relA`**, …, **`p1hn8_relD`**: the relations away from the nodes, in the three charts.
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

/-- **The relations of the glued maps at the two nodes**, with the changes of target `g_A`, `g_B`
at the first and `g_E`, `g_C` at the second node. -/
structure P1hnRl (gA gB gE gC : S2 → HolAutS2) (DA DB DC E : S2D) (a a' : ℂ × ℂ)
    (U U' : chain3.X.S → S2) : Prop where
  A : ∀ z, (a.1 ≠ 0 → a.2 ≠ 0 → -1 / 2 ≤ p1nsHt (t4kI a'.1 z)) →
    (gA z).φ (p1bucPm a.1 (p1cgW1 U) (DA z)) = p1bucPm a'.1 (p1cgW1 U') z
  B : ∀ w, -1 / 2 ≤ p1nsHt w →
    (gB w).φ (p1bucMm a.1 (p1cgW1 U) (DB w)) = p1bucMm a'.1 (p1cgW1 U') w
  B' : ∀ z, 1 / 4 ≤ p1nsHt z →
    (gE z).φ (p1bucPm a.2 (p1cgW2 U) (E z)) = p1bucPm a'.2 (p1cgW2 U') z
  C : ∀ w, (a.2 ≠ 0 → 1 / 4 ≤ p1nsHt (t4kI a'.2 w)) →
    (gC w).φ (p1bucMm a.2 (p1cgW2 U) (DC w)) = p1bucMm a'.2 (p1cgW2 U') w

/-- The points of the first sphere are those with weight `1`. -/
lemma p1hn8_side {b : ℂ} {z : S2} : p1heSide stdCutoff b z ↔ zyB b z = 1 := by
  unfold p1heSide zyB t4kG
  by_cases h : z = -pt 2
  · simp [h]
  · rw [if_neg h]
    exact ⟨fun k => k.resolve_left h, Or.inr⟩

variable {GA GB GC : S2 → HolAutS2} {a' : ℂ × ℂ}

/-- **The four families of the corner are compatible.** -/
theorem p1hn8_gcp (l₁ : ‖a'.1‖ < 1 / 2) (l₂ : ‖a'.2‖ < 1 / 2) :
    P1hnGcp (p1hnGP a'.1 GA GB) (p1hnGM a'.1 GA GB)
      (p1hnGP a'.2 (fun z => GB (gwIso_R z)) GC) (p1hnGM a'.2 (fun z => GB (gwIso_R z)) GC) a' where
  c₁ h w := p1hnGM_ne h w
  c₂ h w := p1hnGM_ne h w
  mid z hz hz' := by
    have hr : p1nsHt (gwIso_R z) = -p1nsHt z := p1bv_ht_R z
    rw [p1hnGP_far (p1buc10_far l₂ (by linarith))]
    refine (p1hnGM_far l₁ ?_).symm
    rcases hz' with h | h
    · exact Or.inl h
    · by_cases h0 : a'.1 = 0
      · exact Or.inl h0
      · right
        rw [(p1bz11_far_ht ⟨h0, l₁⟩ (z := gwIso_R z) (by linarith)).2]
        exact zero_ne_one

variable {DA DB DC E : S2D} {a : ℂ × ℂ} {U U' : chain3.X.S → S2}

/-- **The relations of the glued maps from the relation of the base maps.** -/
theorem p1hn8_toRl (R : P1heCcRel stdCutoff (fun y => (GA y).φ) (fun y => (GB y).φ)
      (fun y => (GC y).φ) DA DB DC E a a' U U') (Q : P1bucGeo DA DB DC E a a')
    (hB : ∀ w, U (NTSph.comp chain3.k 1 w) ∈ (φp).source)
    (hB' : ∀ w, U' (NTSph.comp chain3.k 1 w) ∈ (φp).source) :
    P1hnRl (p1hnGP a'.1 GA GB) (p1hnGM a'.1 GA GB)
      (p1hnGP a'.2 (fun z => GB (gwIso_R z)) GC) (p1hnGM a'.2 (fun z => GB (gwIso_R z)) GC)
      DA DB DC E a a' U U' := by
  classical
  have hh : ∀ y, p1nsHt (E y) ≤ p1nsHt y + 1 / 1600 ∧ p1nsHt y - 1 / 1600 ≤ p1nsHt (E y) :=
      fun y => by
    have := abs_lt.1 (Q.ht y); constructor <;> linarith
  have Gc := p1hn8_gcp (GA := GA) (GB := GB) (GC := GC) Q.lt₁' Q.lt₂'
  -- the values of the families at the points of the glued spheres
  have fA : ∀ w, a'.1 ≠ 0 → p1hnGP a'.1 GA GB (p1byS2 a'.1 w) =
      if p1heSide stdCutoff a'.1 (p1cgSc a'.1 w) then GA (p1cgSc a'.1 w) else GB (gwIso_R w) :=
    fun w h => by
      by_cases hs : p1heSide stdCutoff a'.1 (p1cgSc a'.1 w)
      · rw [if_pos hs]
        exact p1hnGP_far (Or.inr (p1hn8_side.1 hs))
      · have k : ¬ (a'.1 = 0 ∨ zyB a'.1 (p1byS2 a'.1 w) = 1) :=
          not_or.2 ⟨h, fun e => hs (p1hn8_side.2 e)⟩
        rw [if_neg hs, p1hnGP, if_neg k, p1by_I_S ⟨h, Q.lt₁'⟩]
  have fE : ∀ w, a'.2 ≠ 0 → p1hnGP a'.2 (fun z => GB (gwIso_R z)) GC w =
      if p1heSide stdCutoff a'.2 w then GB (gwIso_R w) else GC (p1ng1Inv (nodeSa_c a'.2) w) :=
    fun w h => by
      by_cases hs : p1heSide stdCutoff a'.2 w
      · rw [if_pos hs]
        exact p1hnGP_far (Or.inr (p1hn8_side.1 hs))
      · rw [if_neg hs, p1hnGP, if_neg (not_or.2 ⟨h, fun e => hs (p1hn8_side.2 e)⟩)]
        have e : t4kI a'.2 w = p1ng1Inv (nodeSa_c a'.2) w := by
          rw [p1bx19_I ⟨h, Q.lt₂'⟩ w, sdnl_cZ_eq h]
        rw [e]
  have rAB : a.1 ≠ 0 → a.2 = 0 → ∀ w, p1NGl stdCutoff a'.1 (p1cgW1 U') (p1cgSc a'.1 w) =
      (p1hnGP a'.1 GA GB (p1byS2 a'.1 w)).φ (p1NGl stdCutoff a.1 (p1cgW1 U) (p1cgSc a.1 (E w))) :=
    fun h h2 w => by
      rw [fA w fun e => h (Q.z₁.1 e)]
      by_cases hs : p1heSide stdCutoff a'.1 (p1cgSc a'.1 w)
      · rw [if_pos hs]; exact R.AB_main h h2 w hs
      · rw [if_neg hs]; exact R.AB_ghost h h2 w hs
  have rBC : a.1 = 0 → a.2 ≠ 0 → ∀ w, p1NGl stdCutoff a'.2 (p1cgW2 U') w =
      (p1hnGP a'.2 (fun z => GB (gwIso_R z)) GC w).φ (p1NGl stdCutoff a.2 (p1cgW2 U) (E w)) :=
    fun h h2 w => by
      rw [fE w fun e => h2 (Q.z₂.1 e)]
      by_cases hs : p1heSide stdCutoff a'.2 w
      · rw [if_pos hs]; exact R.BC_main h h2 w hs
      · rw [if_neg hs]; exact R.BC_ghost h h2 w hs
  have rABC1 : a.1 ≠ 0 → a.2 ≠ 0 → ∀ w, p1nsHt w ≤ 1 / 2 →
      p1cgGl11 U' stdCutoff a'.1 a'.2 w =
        (p1hnGP a'.1 GA GB (p1byS2 a'.1 w)).φ (p1cgGl11 U stdCutoff a.1 a.2 (E w)) :=
    fun h h2 w hw => by
      have h2' : a'.2 ≠ 0 := fun e => h2 (Q.z₂.1 e)
      rw [fA w fun e => h (Q.z₁.1 e)]
      by_cases hs : p1heSide stdCutoff a'.1 (p1cgSc a'.1 w)
      · rw [if_pos hs]; exact R.ABC_A h h2 w hs
      · rw [if_neg hs]
        exact R.ABC_B h h2 w hs (p1hn8_side.2
          ((p1buc10_far Q.lt₂' (by linarith)).resolve_left h2'))
  have rABC2 : a.1 ≠ 0 → a.2 ≠ 0 → ∀ w, 0 < p1nsHt w → p1cgGl11 U' stdCutoff a'.1 a'.2 w =
      (p1hnGP a'.2 (fun z => GB (gwIso_R z)) GC w).φ (p1cgGl11 U stdCutoff a.1 a.2 (E w)) :=
    fun h h2 w hw => by
      have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
      have n : ¬ p1heSide stdCutoff a'.1 (p1cgSc a'.1 w) := fun hs => by
        have e1 : zyB a'.1 (p1byS2 a'.1 w) = 1 := p1hn8_side.1 hs
        rw [p1by_b_S ⟨h', Q.lt₁'⟩ (p1by_nr_ht hw)] at e1
        exact zero_ne_one e1
      rw [fE w fun e => h2 (Q.z₂.1 e)]
      by_cases hs : p1heSide stdCutoff a'.2 w
      · rw [if_pos hs]; exact R.ABC_B h h2 w n hs
      · rw [if_neg hs]; exact R.ABC_C h h2 w hs
  have hA : ∀ z, (a.1 ≠ 0 → a.2 ≠ 0 → -1 / 2 ≤ p1nsHt (t4kI a'.1 z)) →
      (p1hnGP a'.1 GA GB z).φ (p1bucPm a.1 (p1cgW1 U) (DA z)) =
        p1bucPm a'.1 (p1cgW1 U') z := fun z hz => by
    by_cases h : a.1 = 0
    · rw [p1buc6_Pm0 h, p1buc6_Pm0 (Q.z₁.2 h), p1hnGP_far (Or.inl (Q.z₁.2 h))]
      exact (R.A h z).symm
    · have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
      obtain ⟨w, hw0⟩ : ∃ w, p1byS2 a'.1 w = z :=
        ⟨(p1byS2 a'.1).symm z, (p1byS2 a'.1).apply_symm_apply z⟩
      subst hw0
      rw [p1buc6_Pm1 h, p1buc6_Pm1 h', Q.scale h]
      by_cases h2 : a.2 = 0
      · exact (rAB h h2 w).symm
      · have hw := hz h h2
        rw [p1by_I_S ⟨h', Q.lt₁'⟩, p1bv_ht_R] at hw
        have e := rABC1 h h2 w (by linarith)
        have e1 := p1buc6_mfar (W := p1cgGl10 U' stdCutoff a'.1)
          (p1buc10_far Q.lt₂' (y := w) (by linarith))
        have e2 := p1buc6_mfar (W := p1cgGl10 U stdCutoff a.1)
          (p1buc10_far Q.lt₂ (y := E w) (by linarith [(hh w).1]))
        rw [p1buc6_Pm1 fun e => h2 (Q.z₂.1 e)] at e1
        rw [p1buc6_Pm1 h2] at e2
        exact (congrArg (p1hnGP a'.1 GA GB (p1byS2 a'.1 w)).φ e2).symm.trans (e.symm.trans e1)
  have hB1 : ∀ w, -1 / 2 ≤ p1nsHt w →
      (p1hnGM a'.1 GA GB w).φ (p1bucMm a.1 (p1cgW1 U) (DB w)) =
        p1bucMm a'.1 (p1cgW1 U') w := fun w hw => by
    by_cases h : a.1 = 0
    · rw [p1buc6_Mm0 h, p1buc6_Mm0 (Q.z₁.2 h), p1hnGM_far Q.lt₁' (Or.inl (Q.z₁.2 h))]
      by_cases h2 : a.2 = 0
      · exact (R.B h h2 w).symm
      · have hr := p1bv_ht_R w
        have hr' : p1nsHt (gwIso_R w) = -p1nsHt w := hr
        have e := rBC h h2 (gwIso_R w)
        rw [Gc.mid (gwIso_R w) (by linarith) (Or.inl (Q.z₁.2 h)), gwIso_R_R,
          p1hnGM_far Q.lt₁' (Or.inl (Q.z₁.2 h))] at e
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
        exact (congrArg (GB w).φ (e2.trans k2)).symm.trans (e.symm.trans (e1.trans k1))
    · have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
      have e := hA (t4kI a'.1 w) fun _ _ => by rw [t4kI_invol ⟨h', Q.lt₁'⟩]; exact hw
      rw [p1buc6_Pm1 h, p1buc6_Pm1 h'] at e
      rw [p1buc6_Mm1 h, p1buc6_Mm1 h', Q.c₁ h, t4kI_invol ⟨h, Q.lt₁⟩, p1hnGM_ne h']
      exact e
  have hB2 : ∀ z, 1 / 4 ≤ p1nsHt z →
      (p1hnGP a'.2 (fun z => GB (gwIso_R z)) GC z).φ (p1bucPm a.2 (p1cgW2 U) (E z)) =
        p1bucPm a'.2 (p1cgW2 U') z := fun z hz => by
    by_cases h : a.1 = 0
    · by_cases h2 : a.2 = 0
      · rw [p1buc6_Pm0 h2, p1buc6_Pm0 (Q.z₂.2 h2), p1hnGP_far (Or.inl (Q.z₂.2 h2))]
        change (GB (gwIso_R z)).φ (p1cgCmp U 1 (rotS ntFlip (E z))) = p1cgCmp U' 1 (rotS ntFlip z)
        have e := Q.compat (gwIso_R z)
        rw [gwIso_R_R] at e
        rw [← p1cg_R_eq_flip, ← p1cg_R_eq_flip, e, gwIso_R_R]
        exact (R.B h h2 _).symm
      · rw [p1buc6_Pm1 h2, p1buc6_Pm1 fun e => h2 (Q.z₂.1 e)]
        exact (rBC h h2 z).symm
    · have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
      have n1 := (p1buc7_near (a₂ := a'.2) (Φ := 0) ⟨h', Q.lt₁'⟩ hB' Q.lt₂' (z := z)
        (p1by_nr_ht (by linarith))).1
      have n2 := (p1buc7_near (a₂ := a.2) (Φ := 0) ⟨h, Q.lt₁⟩ hB Q.lt₂ (z := E z)
        (p1by_nr_ht (by linarith [(hh z).2]))).1
      rw [← n1, ← n2]
      by_cases h2 : a.2 = 0
      · have hf : p1hnGP a'.2 (fun z => GB (gwIso_R z)) GC z = p1hnGP a'.1 GA GB (p1byS2 a'.1 z) :=
          by
          rw [p1hnGP_far (Or.inl (Q.z₂.2 h2)), fA z h', if_neg fun hs => ?_]
          have e1 : zyB a'.1 (p1byS2 a'.1 z) = 1 := p1hn8_side.1 hs
          rw [p1by_b_S ⟨h', Q.lt₁'⟩ (p1by_nr_ht (by linarith))] at e1
          exact zero_ne_one e1
        rw [p1buc6_Pm0 h2, p1buc6_Pm0 (Q.z₂.2 h2), hf]
        exact (rAB h h2 z).symm
      · rw [p1buc6_Pm1 h2, p1buc6_Pm1 fun e => h2 (Q.z₂.1 e)]
        exact (rABC2 h h2 z (by linarith)).symm
  refine ⟨hA, hB1, hB2, fun w hw => ?_⟩
  by_cases h2 : a.2 = 0
  · rw [p1buc6_Mm0 h2, p1buc6_Mm0 (Q.z₂.2 h2), p1hnGM_far Q.lt₂' (Or.inl (Q.z₂.2 h2))]
    exact (R.C h2 w).symm
  · have h2' : a'.2 ≠ 0 := fun e => h2 (Q.z₂.1 e)
    have e := hB2 (t4kI a'.2 w) (hw h2)
    rw [p1buc6_Pm1 h2, p1buc6_Pm1 h2'] at e
    rw [p1buc6_Mm1 h2, p1buc6_Mm1 h2', Q.c₂ h2, t4kI_invol ⟨h2, Q.lt₂⟩, p1hnGM_ne h2']
    exact e

end Rel

/-! ## 2. The pieces -/

/-- Away from the node the reading `g_z (⊕_b Φ) D^*` is the one of the first part. -/
lemma p1hn8_farP {b : ℂ} {W : twoSpheres.S → S2} {Φ : Form E2 twoSpheres} {G : S2 → HolAutS2}
    {D : S2D} {z : S2} (h : b = 0 ∨ zyB b (D z) = 1) :
    p1hnRp b W Φ G D z = p1hnRp 0 W Φ G D z := p1buc9_farP (g := G z) h

/-- The same on the second sphere. -/
lemma p1hn8_farM {b : ℂ} {W : twoSpheres.S → S2} {Φ : Form E2 twoSpheres} {G : S2 → HolAutS2}
    {D : S2D} {w : S2} (hb : ‖b‖ < 1 / 2) (hs : W (Sum.inr (D w)) ∈ (φp).source)
    (h : b = 0 ∨ zyB b (t4kI b (D w)) = 0) :
    p1hnRm b W Φ G D w = p1hnRm 0 W Φ G D w := p1buc9_farM (g := G w) hb hs h

section Pcs

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (x x' : (ntEuSc C) 0) (F : Form E2 chain3.X)

variable {gA gB gE gC : S2 → HolAutS2} {DA DB DC E : S2D} {a a' : ℂ × ℂ} {Θ ϖ : S2 → ℝ}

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

/-- **The parts in the three charts are the pieces of the pulled-back form.** -/
theorem p1hn8_pcs (Q : P1bucGeo DA DB DC E a a') (K : P1bucCut Θ ϖ DA DB DC E a a')
    (R : P1hnRl gA gB gE gC DA DB DC E a a' (p1byU (ntKEta C x)) (p1byU (ntKEta C x')))
    {μA μB μC μD ν₁ ν₂ : Form E2 twoSpheres}
    (hA : ∀ z, (p1bu1M η₁' z).comp (μA (Sum.inl z)) =
      (1 - Θ z) • p1bxOmP (gA z) DA 0 η₁ (p1bucI1 F) z)
    (hB : ∀ w, (p1bxKM η₁' w).comp (μB (Sum.inr w)) =
      ((1 - Θ w) * ϖ w) • p1bxOmM (gB w) DB 0 η₁ (p1bucI1 F) w)
    (hC : ∀ w, (p1bxKM ηo' w).comp (μC (Sum.inr w)) =
      (1 - Θ w) • p1bxOmM (gC w) DC 0 ηo (p1bucI2 F) w)
    (hD : ∀ z, (p1bxKM η₃' z).comp (μD (Sum.inr z)) =
      ((1 - Θ z) * (1 - ϖ (gwIso_R z))) • p1bxOmM (gE z) E 0 η₃ (p1bucI3 F) z)
    (n₁ : ∀ z ∈ p1bxWp a'.1, ν₁ (Sum.inl z) = Θ z • p1bxGaP (gA z) DA a.1 η₁ (p1bucI1 F) z)
    (n₂ : ∀ z ∈ p1bxWm a'.1, ν₁ (Sum.inr z) = Θ z • p1bxGaM (gB z) DB a.1 η₁ (p1bucI1 F) z)
    (n₃ : ∀ z ∈ p1bxWp a'.2, ν₂ (Sum.inl z) = Θ z • p1bxGaP (gE z) E a.2 η₂ (p1bucI2 F) z)
    (n₄ : ∀ z ∈ p1bxWm a'.2, ν₂ (Sum.inr z) = Θ z • p1bxGaM (gC z) DC a.2 η₂ (p1bucI2 F) z) :
    P1hnPcs gA gB gE gC DA DB DC E a a' (ntKEta C x) (ntKEta C x') (p1bucL (ntKEta C x) F) Θ ϖ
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
  have fA : ∀ z, Θ z ≠ 1 → p1bxOmP (gA z) DA 0 η₁ (p1bucI1 F) z =
      p1hnRp a.1 (p1cgW1 (p1byU (ntKEta C x))) (p1byPull0 (p1bucL (ntKEta C x) F)) gA DA z :=
    fun z hz => by
      rw [p1hn8_farP (K.sA z hz)]
      change ((gA z).d (p1bxMP 0 η₁ (DA z))).comp (zwPull DA (p1bxWP 0 η₁ (p1bucI1 F)) z) = _
      rw [p1buc6_WP z0]
      exact p1buc9_congrP z0 (p1buc9_v1A hσ x F _).1 (p1buc9_v1A hσ x F _).2
        fun h _ => absurd rfl h
  have fB : ∀ w, Θ w ≠ 1 → -1 / 4 ≤ p1nsHt w → p1bxOmM (gB w) DB 0 η₁ (p1bucI1 F) w =
      p1hnRm a.1 (p1cgW1 (p1byU (ntKEta C x))) (p1byPull0 (p1bucL (ntKEta C x) F)) gB DB w :=
    fun w hw hh => by
      have hh' : -1 / 2 ≤ p1nsHt (DB w) := by linarith [(abs_lt.1 (hDB w)).1]
      rw [p1hn8_farM Q.lt₁ (srcB x _) (K.sB w hw)]
      change ((gB w).d (p1bxMM 0 η₁ (DB w))).comp (zwPull DB (p1bxWM 0 η₁ (p1bucI1 F)) w) = _
      rw [p1buc6_WM z0]
      exact p1buc9_congrM z0 (p1buc9_v1B hσ x F hh').1 (p1buc9_v1B hσ x F hh').2
        fun h => absurd rfl h
  have fC : ∀ w, Θ w ≠ 1 → p1bxOmM (gC w) DC 0 ηo (p1bucI2 F) w =
      p1hnRm a.2 (p1cgW2 (p1byU (ntKEta C x))) (p1byPull1 (p1bucL (ntKEta C x) F)) gC DC w :=
    fun w hw => by
      have hv := p1buc9_v2C x F ηo (p1buc9_OB_inr h1 x) (DC w)
      rw [p1hn8_farM Q.lt₂ (srcC x _) (K.sC w hw)]
      change ((gC w).d (p1bxMM 0 ηo (DC w))).comp (zwPull DC (p1bxWM 0 ηo (p1bucI2 F)) w) = _
      rw [p1buc6_WM z0]
      exact p1buc9_congrM z0 hv.1 hv.2 fun h => absurd rfl h
  have fD : ∀ z, Θ z ≠ 1 → -1 / 4 ≤ p1nsHt z → p1bxOmM (gE z) E 0 η₃ (p1bucI3 F) z =
      p1hnRp a.2 (p1cgW2 (p1byU (ntKEta C x))) (p1byPull1 (p1bucL (ntKEta C x) F)) gE E z :=
    fun z hz hh => by
      have hh' : -1 / 2 ≤ p1nsHt (E z) := by linarith [(abs_lt.1 (hE z)).1]
      have hv := p1buc9_v3 h1 x F hh'
      rw [p1hn8_farP (K.sB' z hz)]
      change ((gE z).d (p1bxMM 0 η₃ (E z))).comp (zwPull E (p1bxWM 0 η₃ (p1bucI3 F)) z) = _
      rw [p1buc6_WM z0, p1buc6_MM]
      refine ContinuousLinearMap.ext fun v => ?_
      change (gE z).d (p1bucMm 0 (p1bxPre η₃) (E z)) (p1bucMf 0 (p1bxPre η₃) _ (E z) _) =
        (gE z).d (p1bucPm 0 _ (E z)) (p1bucPf 0 _ _ (E z) _)
      rw [p1buc6_Mm0 rfl, p1buc6_Mf0 rfl, p1buc6_Pm0 rfl, p1buc6_far (Or.inl rfl)]
      change (gE z).d (p1bxPre η₃ (Sum.inr (E z))) (p1bucOm η₃ (p1bucI3 F) (Sum.inr (E z)) _) = _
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
    fun w h => K.sB w (low w h), fun z h => K.sB' z (low z h), fun z => ?_, fun w => ?_,
        fun z => ?_,
    fun w => ?_, fun z hz => ?_, fun w hw => ?_, fun z hz => ?_, fun w hw => ?_⟩
  · have e : p1bu1M η₁' z = p1byLg (ntKEta C x') (NTSph.comp chain3.k 0 z) := by
      rw [p1buc9_eta, p1byLg, p1cs_fold_A, p1bu1M, p1ccOA_eta]; rfl
    rw [← e]
    refine (hA z).trans ?_
    have h := sm (t := Θ z) (s := 1) (fun h => fA z (ne1 h).1)
    rwa [mul_one] at h
  · refine (p1buc10_of_KM (p := p1byU (ntKEta C x') (NTSph.comp chain3.k 1 w))
      (hB w) fun ht => ?_).trans (sm fun h => ?_)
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
        (p1hnRp a.2 (p1cgW2 (p1byU (ntKEta C x))) (p1byPull1 (p1bucL
            (ntKEta C x) F)) gE E z)) e.symm
  · have h := sm (t := Θ w) (s := 1) (L := (p1bxTo (p1byU (ntKEta C x')
      (NTSph.comp chain3.k 2 w))).comp
      (p1bxOmM (gC w) DC 0 ηo (p1bucI2 F) w)) (fun h => by rw [fC w (ne1 h).1])
    rw [mul_one] at h
    refine (p1buc10_of_KM (p := p1byU (ntKEta C x') (NTSph.comp chain3.k 2 w))
        (hC w) fun _ => ?_).trans h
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
    have k2 : p1bxOmP (gA z) DA a.1 η₁ (p1bucI1 F) z = p1hnRp a.1 (p1cgW1 (p1byU (ntKEta C x)))
        (p1byPull0 (p1bucL (ntKEta C x) F)) gA DA z := by
      change ((gA z).d (p1bxMP a.1 η₁ (DA z))).comp (zwPull DA (p1bxWP a.1 η₁ (p1bucI1 F)) z) = _
      rw [p1buc6_WP Q.lt₁]
      exact p1buc9_congrP Q.lt₁ (p1buc9_v1A hσ x F _).1 (p1buc9_v1A hσ x F _).2
        fun h _ => p1buc9_v1B hσ x F (hz2 h)
    have k3 := R.A z fun h _ => by
      linarith [hWp Q.lt₁' z hz fun e => h (Q.z₁.1 e)]
    change (p1bxTo ((gA z).φ (p1bucPm a.1 (p1bxPre η₁) (DA z)))).comp
      (p1bxOmP (gA z) DA a.1 η₁ (p1bucI1 F) z) = _
    rw [k1, k2, k3]
  · by_cases ht : Θ w = 0
    · refine (n₂ w hw).trans ?_
      rw [ht, zero_smul, zero_smul]
    refine (n₂ w hw).trans (congrArg (fun L : E2 →L[ℝ] E2 => Θ w • L) ?_)
    have h9 := K.supp w ht
    have hh' : -1 / 2 ≤ p1nsHt (DB w) := by linarith [(abs_lt.1 (hDB w)).1]
    have k1 : p1bucMm a.1 (p1bxPre η₁) (DB w) = p1bucMm a.1 (p1cgW1 (p1byU (ntKEta C x))) (DB w) :=
        by
      by_cases h : a.1 = 0
      · rw [p1buc6_Mm0 h, p1buc6_Mm0 h]; exact (p1buc9_v1B hσ x F hh').1
      · rw [p1buc6_Mm1 h, p1buc6_Mm1 h, ← p1buc6_Pm1 h, ← p1buc6_Pm1 h]
        refine p1buc6_mcongr Q.lt₁ (p1buc9_v1A hσ x F _).1 fun _ _ => ?_
        exact (p1buc9_v1B hσ x F (by rw [t4kI_invol ⟨h, Q.lt₁⟩]; exact hh')).1
    have k2 : p1bxOmM (gB w) DB a.1 η₁ (p1bucI1 F) w = p1hnRm a.1 (p1cgW1 (p1byU (ntKEta C x)))
        (p1byPull0 (p1bucL (ntKEta C x) F)) gB DB w := by
      change ((gB w).d (p1bxMM a.1 η₁ (DB w))).comp (zwPull DB (p1bxWM a.1 η₁ (p1bucI1 F)) w) = _
      rw [p1buc6_WM Q.lt₁]
      exact p1buc9_congrM Q.lt₁ (p1buc9_v1B hσ x F hh').1 (p1buc9_v1B hσ x F hh').2
        fun _ => p1buc9_v1A hσ x F _
    change (p1bxTo ((gB w).φ (p1bucMm a.1 (p1bxPre η₁) (DB w)))).comp
      (p1bxOmM (gB w) DB a.1 η₁ (p1bucI1 F) w) = _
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
    have k2 : p1bxOmP (gE z) E a.2 η₂ (p1bucI2 F) z = p1hnRp a.2 (p1cgW2 (p1byU (ntKEta C x)))
        (p1byPull1 (p1bucL (ntKEta C x) F)) gE E z := by
      change ((gE z).d (p1bxMP a.2 η₂ (E z))).comp (zwPull E (p1bxWP a.2 η₂ (p1bucI2 F)) z) = _
      rw [p1buc6_WP Q.lt₂]
      exact p1buc9_congrP Q.lt₂ hv.1 hv.2 fun _ _ => p1buc9_v2C x F η₂ (p1ccUx_PB_inr h1 x) _
    change (p1bxTo ((gE z).φ (p1bucPm a.2 (p1bxPre η₂) (E z)))).comp
      (p1bxOmP (gE z) E a.2 η₂ (p1bucI2 F) z) = _
    rw [k1, k2, R.B' z (by linarith)]
  · refine (n₄ w hw).trans (congrArg (fun L : E2 →L[ℝ] E2 => Θ w • L) ?_)
    have hv : a.2 ≠ 0 → 399 / 400 ≤ p1nsHt (t4kI a.2 (DC w)) := fun h => by
      have h2 := hE2 w hw h
      rw [h2.1]; linarith [(abs_lt.1 (hE (t4kI a'.2 w))).1, h2.2]
    have hc := p1buc9_v2C x F η₂ (p1ccUx_PB_inr h1 x) (DC w)
    have k1 : p1bucMm a.2 (p1bxPre η₂) (DC w) = p1bucMm a.2 (p1cgW2 (p1byU (ntKEta C x))) (DC w) :=
        by
      by_cases h : a.2 = 0
      · rw [p1buc6_Mm0 h, p1buc6_Mm0 h]; exact hc.1
      · rw [p1buc6_Mm1 h, p1buc6_Mm1 h, ← p1buc6_Pm1 h, ← p1buc6_Pm1 h]
        exact p1buc6_mcongr Q.lt₂ (p1buc9_v2B h1 x F (hv h)).1 fun _ _ =>
          (p1buc9_v2C x F η₂ (p1ccUx_PB_inr h1 x) _).1
    have k2 : p1bxOmM (gC w) DC a.2 η₂ (p1bucI2 F) w = p1hnRm a.2 (p1cgW2 (p1byU (ntKEta C x)))
        (p1byPull1 (p1bucL (ntKEta C x) F)) gC DC w := by
      change ((gC w).d (p1bxMM a.2 η₂ (DC w))).comp (zwPull DC (p1bxWM a.2 η₂ (p1bucI2 F)) w) = _
      rw [p1buc6_WM Q.lt₂]
      exact p1buc9_congrM Q.lt₂ hc.1 hc.2 fun h => p1buc9_v2B h1 x F (hv h)
    have k3 := R.C w fun h => by linarith [(hE2 w hw h).2]
    change (p1bxTo ((gC w).φ (p1bucMm a.2 (p1bxPre η₂) (DC w)))).comp
      (p1bxOmM (gC w) DC a.2 η₂ (p1bucI2 F) w) = _
    rw [k1, k2, k3]

end Pcs

/-! ## 3. The relations away from the nodes -/

section Rel

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) {x x' : (ntEuSc C) 0}
  {gA gB gE gC : S2 → HolAutS2} {DA DB DC E : S2D} {a a' : ℂ × ℂ} {Θ ϖ : S2 → ℝ}
  (Q : P1bucGeo DA DB DC E a a') (K : P1bucCut Θ ϖ DA DB DC E a a')
  (R : P1hnRl gA gB gE gC DA DB DC E a a' (p1byU (ntKEta C x)) (p1byU (ntKEta C x')))

include Q K R

/-- **The relation on `A`** away from the node. -/
theorem p1hn8_relA (y : S2) (hy : Θ y ≠ 1) :
    (gA y).φ (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x)) (Sum.inl (DA y))) =
      p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x')) (Sum.inl y) := by
  have e := R.A y fun h _ => by
    have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
    have := p1buc6_ht_I ⟨h', Q.lt₁'⟩ (z := y) (by
      rw [((K.far₁ y hy).1).resolve_left h']; exact one_ne_zero)
    linarith
  rw [p1buc6_mfar (K.sA y hy), p1buc6_mfar (K.far₁ y hy).1] at e
  rw [(p1buc9_v1A hσ x 0 (DA y)).1, (p1buc9_v1A hσ x' 0 y).1]
  exact e

/-- The relation on `B` away from the nodes. -/
theorem p1hn8_relB' (w : S2) (hy : Θ w ≠ 1) (hw : -1 / 2 ≤ p1nsHt w) :
    (gB w).φ (p1byU (ntKEta C x) (NTSph.comp chain3.k 1 (DB w))) =
      p1byU (ntKEta C x') (NTSph.comp chain3.k 1 w) := by
  have e := R.B w hw
  rw [p1buc6_mfar' (W := p1cgW1 (p1byU (ntKEta C x))) Q.lt₁ (p1by_src_ghost _ (by decide) _)
      (K.sB w hy),
    p1buc6_mfar' (W := p1cgW1 (p1byU (ntKEta C x'))) Q.lt₁' (p1by_src_ghost _ (by decide) _)
      (K.far₁ w hy).2] at e
  exact e

/-- **The relation on `B`** in the first chart. -/
theorem p1hn8_relB (w : S2) (hy : Θ w ≠ 1) (hw : -1 / 4 ≤ p1nsHt w) :
    (gB w).φ (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x)) (Sum.inr (DB w))) =
      p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x')) (Sum.inr w) := by
  have h2 : -1 / 2 ≤ p1nsHt (DB w) := by
    have h := Q.ht (gwIso_R w)
    rw [Q.compat, p1bv_ht_R, p1bv_ht_R] at h
    linarith [(abs_lt.1 h).2]
  rw [(p1buc9_v1B hσ x 0 h2).1, (p1buc9_v1B hσ x' 0 (w := w) (by linarith)).1]
  exact p1hn8_relB' Q K R w hy (by linarith)

/-- **The relation on `C`** away from the node. -/
theorem p1hn8_relC (w : S2) (hy : Θ w ≠ 1) :
    (gC w).φ (p1bxPre (p1ccEt2 C (p1ccOB h1 0 x)) (Sum.inr (DC w))) =
      p1bxPre (p1ccEt2 C (p1ccOB h1 0 x')) (Sum.inr w) := by
  have e := R.C w fun h => by
    have h' : a'.2 ≠ 0 := fun e => h (Q.z₂.1 e)
    by_contra hc
    have h3 := (p1bz11_far_ht ⟨h', Q.lt₂'⟩ (z := t4kI a'.2 w) (by linarith)).1
    rw [((K.far₂ w hy).2).resolve_left h'] at h3
    exact zero_ne_one h3
  rw [p1buc6_mfar' (W := p1cgW2 (p1byU (ntKEta C x))) Q.lt₂ (p1by_src_ghost _ (by decide) _)
      (K.sC w hy),
    p1buc6_mfar' (W := p1cgW2 (p1byU (ntKEta C x'))) Q.lt₂' (p1by_src_ghost _ (by decide) _)
      (K.far₂ w hy).2] at e
  rw [(p1buc9_v2C x 0 _ (p1buc9_OB_inr h1 x) (DC w)).1,
    (p1buc9_v2C x' 0 _ (p1buc9_OB_inr h1 x') w).1]
  exact e

/-- **The relation on `B`** in the third chart. -/
theorem p1hn8_relD (Gc : P1hnGcp gA gB gE gC a') (z : S2) (hy : Θ z ≠ 1) (hz : -1 / 4 ≤ p1nsHt z) :
    (gE z).φ (p1bxPre (p1bucEt3 C (p1bucOC h1 0 x)) (Sum.inr (E z))) =
      p1bxPre (p1bucEt3 C (p1bucOC h1 0 x')) (Sum.inr z) := by
  have h2 : -1 / 2 ≤ p1nsHt (E z) := by linarith [(abs_lt.1 (Q.ht z)).1]
  rw [(p1buc9_v3 h1 x 0 h2).1, (p1buc9_v3 h1 x' 0 (z := z) (by linarith)).1]
  by_cases hh : 1 / 4 ≤ p1nsHt z
  · have e := R.B' z hh
    rw [p1buc6_mfar (K.sB' z hy), p1buc6_mfar (K.far₂ z hy).1] at e
    exact e
  · have hr := p1bv_ht_R z
    have e := p1hn8_relB' Q K R (gwIso_R z) (fun h => by
      have := K.supp (gwIso_R z) (by rw [h]; exact one_ne_zero)
      linarith) (by linarith)
    have e2 := Q.compat (gwIso_R z)
    rw [gwIso_R_R] at e2
    change (gE z).φ (p1byU (ntKEta C x) (NTSph.comp chain3.k 1 (rotS ntFlip (E z)))) =
      p1byU (ntKEta C x') (NTSph.comp chain3.k 1 (rotS ntFlip z))
    rw [← p1cg_R_eq_flip, ← p1cg_R_eq_flip, e2, gwIso_R_R, Gc.mid z (by linarith) (Or.inr
        (by linarith))]
    exact e

end Rel

end GWMemoir
