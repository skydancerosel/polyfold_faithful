import GWMemoir.NTBundleG5

/-!
# The zeros of the filled section `f′` on the retract `O` with some gluing parameters `0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Propositions 4.7, 4.23 (pp. 102–118), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, on a chart
`C : NTChart T c` on a tree of round spheres, for the filled section `f′ = ntFillG C hcap e`
(`GWMemoir.NTFillG`), at points `(a, x)` of the retract `O` where some of the gluing parameters
`aⱼ` vanish.  `GWMemoir.nt_fillG_zero_iff_core` treats the points with every `aⱼ ≠ 0`.

At a node `j` with `aⱼ = 0` the two terms of `j` in `f′` vanish, and the terms of the other nodes
`j'` are `Θ⁺_{j'} = χ₃_{j'} Γ` of forms, which have neck rows only at the necks of `j'`: the neck
blocks of `f′` at the two necks of `j` are those of `ntN x` (`p1bw4_fillG_neck_of_zero`).  At a
node with `aⱼ ≠ 0` the argument of `nt_fillG_zero_iff_core` is local in `j`.

## Main results

* `p1bw4GlHolMidJ C e p s₁ j`: the condition `NTGlHolMid` at the node `j`;
  `p1bw4_glHolMid_iff`: `NTGlHolMid` is this condition at every node;
* `p1bw4_up_neck`: `Θ⁺ⱼ` has neck rows only at the necks of `j`;
  **`p1bw4_fillG_neck_of_zero`**: at a node with `aⱼ = 0`, the neck blocks of `f′(a, x)` at the
  two necks of `j` are those of `ntN x`;
* `P1bw4Near C σ a y`: `y` is carried by `s > σ` on the necks (no disc blocks), and vanishes at
  the necks of the nodes with `aⱼ = 0`;
* **`p1bw4_fillG_zero_iff`**: on the domain of the patching, under `NTCapBall`, for `(a, x)` on
  `O` and `s₁`, `σ` with the bounds of `nt_fillG_zero_iff_core` at the nodes with `aⱼ ≠ 0`:
  `f′(a, x) = 0 ↔ P1bw4Near C σ a (ntN x) ∧ ∀ j, aⱼ ≠ 0 → p1bw4GlHolMidJ C e p s₁ j`;
* `p1bw4_eq_zero_on_neck`, `p1bw4_ntN_neck_zero_of_dbar`: the near part of one neck read on the
  nodal surface;
* **`p1bw4_fillG_zero_dbarO`**, **`p1bw4_fillG_eq_zero_of_dbarO`**: the two directions under
  `NTZeroHypO`, with `∂̄(exp_c η_x) = 0` on the whole necks of the nodes with `aⱼ = 0`;
* `p1bw4_core_point`, **`p1bw4_fillG_zero_iff_sat`**, **`p1bw4_fillG_zero_iff_chain3`**: the
  hypotheses hold together at a point `(a, 0)` of `O` with one `a_{j₀} = 0` and the other
  `aⱼ ≠ 0` (on `chain3`, `NTCapBall` and `NTZeroHypO` included).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff Van van_add van_neg van_mulHL βa mulHL
  shH reflH)

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T

local notation "vl" => valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)

/-! ## 1. `NTGlHolMid` node by node -/

/-- **`NTGlHolMid` at the node `j`**: `∂̄₀ ⊕_{aⱼ}(eⱼ + R₂ⱼ x) = 0` almost everywhere on
`(s₁, R(aⱼ) − s₁) × S¹`. -/
def p1bw4GlHolMidJ (e : Fin T.k → SC 0) (p : (parDom VV (ntEuSc C)) 0) (s₁ : ℝ) (j : Fin T.k) :
    Prop :=
  ∀ k, Van (Ioo s₁ (glLength (p.1 j) - s₁))
    (vl (ntSmGlDbar C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2))
      (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
        (ntNodeX C.A j) (ntNodeY C.A j) 0) k (e j + ntFiDn C j 0 p.2).1))

/-- `NTGlHolMid` is `p1bw4GlHolMidJ` at every node. -/
theorem p1bw4_glHolMid_iff (e : Fin T.k → SC 0) (p : (parDom VV (ntEuSc C)) 0) (s₁ : ℝ) :
    NTGlHolMid C e p s₁ ↔ ∀ j, p1bw4GlHolMidJ C e p s₁ j := Iff.rfl

/-! ## 2. The neck blocks of `f′` at a node with `aⱼ = 0` -/

/-- **`Θ⁺ⱼ` has neck rows only at the necks of `j`.** -/
lemma p1bw4_up_neck (j : Fin T.k) (y : (fibreBlocks C.A C.δ C.h0 C.hmono) 0)
    (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) (ho : ¬ ntNeckOf C j o.1) :
    (ntUB C j 0 y).2 o = 0 := by
  rw [ntUB, ntUpFB_zero]
  change (ntNeckSelF (ntNeckOf C j) C.δ C.h0 C.hmono 0
    (p1ncgMul C.δ C.h0 C.hmono (contDiff_ntCoefUp (ntNChi3_for C j))
      (tsupport_ntCoefUp (C := C) (χ := ntNChi3 T j)) 0 y)).2 o = 0
  rw [ntNeckSelF_snd, if_neg ho]

/-- The term `Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + Θ⁻ⱼ x)` has no neck rows at the necks which are not
necks of `j`, and none at all for `aⱼ = 0`. -/
lemma p1bw4_glJ_neck (e : Fin T.k → SC 0) (j : Fin T.k) (p : (parDom VV (ntEuSc C)) 0)
    (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) (ho : ¬ ntNeckOf C j o.1 ∨ p.1 j = 0) :
    ((ntGlJ C e j p).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 o = 0 := by
  rcases ho with ho | ha
  · unfold ntGlJ
    rw [ntFiUp_coe]
    exact p1bw4_up_neck C j _ o ho
  · have e0 : ntGlJ C e j p = 0 := by
      unfold ntGlJ
      rw [ha, sub_self, map_zero]
    rw [e0]
    rfl

/-- The term `Θ⁺ⱼ (1 − π̂_{aⱼ}) T⁽ʲ⁾_{aⱼ} eⱼ` has no neck rows at the necks which are not necks
of `j`, and none at all for `aⱼ = 0`. -/
lemma p1bw4_eAntiJ_neck (e : Fin T.k → SC 0) (j : Fin T.k) (a : VV)
    (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) (ho : ¬ ntNeckOf C j o.1 ∨ a j = 0) :
    ((ntEAntiJ C e j a).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 o = 0 := by
  rcases ho with ho | ha
  · unfold ntEAntiJ
    rw [ntFiUp_coe]
    exact p1bw4_up_neck C j _ o ho
  · rw [ntEAntiJ_of_eq_zero C e j ha]
    rfl

lemma p1bw4_val_snd_sum (s : Finset (Fin T.k)) (f : Fin T.k → (ntFib C) 0)
    (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) :
    ((∑ i ∈ s, f i : (ntFib C) 0).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 o =
      ∑ i ∈ s, ((f i).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 o := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

variable (hcap : NTNodeDiscs c)

/-- **At a node with `aⱼ = 0` the neck blocks of `f′` at a neck of `j` are those of `ntN x`.** -/
theorem p1bw4_fillG_neck_of_zero (e : Fin T.k → SC 0) {p : (parDom VV (ntEuSc C)) 0}
    {j : Fin T.k} (ha : p.1 j = 0) (o : Fin C.A.nn × Fin (Module.finrank ℝ E2))
    (ho : ntNeckOf C j o.1) :
    ((ntFillG C hcap e p).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 o =
      ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 o := by
  have hj : ∀ j', ¬ ntNeckOf C j' o.1 ∨ p.1 j' = 0 := fun j' => by
    by_cases h : j' = j
    · subst h; exact Or.inr ha
    · exact Or.inl fun h' => h (ntPtd_neckOf_unique C h' ho)
  have hG : ((ntGl C e p).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 o = 0 := by
    unfold ntGl
    rw [p1bw4_val_snd_sum]
    exact Finset.sum_eq_zero fun j' _ => p1bw4_glJ_neck C e j' p o (hj j')
  have hE : ((ntEAnti C e p.1).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 o = 0 := by
    unfold ntEAnti
    rw [p1bw4_val_snd_sum]
    exact Finset.sum_eq_zero fun j' _ => p1bw4_eAntiJ_neck C e j' p.1 o (hj j')
  change ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 o +
      ((ntGl C e p).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 o -
      ((ntEAnti C e p.1).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 o = _
  rw [hG, hE, add_zero, sub_zero]

/-! ## 3. The zeros of `f′` on `O` -/

/-- **The near part with some gluing parameters `0`**: no disc blocks, neck blocks vanishing on
`s ≤ σ`, and the neck blocks at the two necks of every node `j` with `aⱼ = 0` vanishing. -/
def P1bw4Near (σ : ℝ) (a : VV) (y : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) : Prop :=
  ntIsFar σ y ∧ ∀ j, a j = 0 → ∀ k, y.2 (ntNodeX C.A j, k) = 0 ∧ y.2 (ntNodeY C.A j, k) = 0

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

/-- **The zeros of `f′` on `O` with some gluing parameters `0`, read on the blocks.**  On the
domain of the patching, under `NTCapBall`, let `(a, x)` lie on `O` (`‖a‖ < a₁`, `π_a x = x`),
`1 ≤ s₁`, `s₀ + s₁ ≤ σ` at every neck, and at every node `j` with `aⱼ ≠ 0`: `s₁ + 1 < R(aⱼ)/2`,
`σ + 2 < R(aⱼ)/2 + s₀`.  Under `NTDeNear C e s₁`,

  `f′(a, x) = 0  ↔  P1bw4Near C σ a (ntN x)  ∧  p1bw4GlHolMidJ at every node with aⱼ ≠ 0`. -/
theorem p1bw4_fillG_zero_iff (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    {s₁ σ : ℝ} (hs₁ : 1 ≤ s₁) (hR : ∀ j, p.1 j ≠ 0 → s₁ + 1 < glLength (p.1 j) / 2)
    (hσ1 : ∀ o, C.A.s0 o + s₁ ≤ σ)
    (hσ2 : ∀ j, p.1 j ≠ 0 → ∀ j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j')
    (hDe : NTDeNear C e s₁) :
    ntFillG C hcap e p = 0 ↔
      P1bw4Near C σ p.1 ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) ∧
        ∀ j, p.1 j ≠ 0 → p1bw4GlHolMidJ C e p s₁ j := by
  -- the hat gluing and anti-gluing of `K₂ⱼ x + D eⱼ` at the glued nodes
  have hK : ∀ j, p.1 j ≠ 0 → ∀ k,
      Van (Ioo s₁ (glLength (p.1 j) - s₁)) (vl (ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff
        (glLength (p.1 j)) (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1)) ∧
      Van univ (vl (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff
        (glLength (p.1 j)) (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1)) := fun j hj k => by
    refine ntg1_hat_anti_of_near C.δ C.h0 C.hmono _ _ _ _ (hR j hj).le _ k ?_ ?_
    · rw [ntg1_K_neck]; exact (hDe j k).1
    · rw [ntg1_K_neck]; exact (hDe j k).2
  constructor
  · intro h0
    refine ⟨⟨ntbg_ntN_isFar C hcap e hp.1 hσ2 h0, fun j hj k => ?_⟩, fun j hj k => ?_⟩
    · have h1 := p1bw4_fillG_neck_of_zero C hcap e hj (ntNodeX C.A j, k) (ntPtd_neckOf_X C j)
      have h2 := p1bw4_fillG_neck_of_zero C hcap e hj (ntNodeY C.A j, k) (ntPtd_neckOf_Y C j)
      rw [h0] at h1 h2
      exact ⟨h1.symm, h2.symm⟩
    · have hh := nt_fillG_hat C hcap hb e j hp hj k
      rw [h0, map_zero] at hh
      set Gl := ntSmGlDbar C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2))
        (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0) k (e j + ntFiDn C j 0 p.2).1
      set Hz := ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
        (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        ((0 : (fibreSc jStd C.A C.δ C.h0 C.hmono (ntRegFD C)) 0)).1
      set Hk := ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
        (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1
      have hz : Hz = 0 := map_zero _
      have e1 : Gl = (2 : ℝ) • ((Hz + Hk) - (Hz + Hk - (1 / 2 : ℝ) • Gl)) := by
        rw [sub_sub_cancel, smul_smul]; norm_num
      rw [e1, map_smul, map_sub]
      refine Neck.van_smul _ (ntg1_van_sub ?_
        (Neck.van_mono hh fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))
      rw [hz, zero_add]
      exact (hK j hj k).1
  · rintro ⟨⟨hN, hN0⟩, hM⟩
    have hF := ntg1_fillG_isFar C hcap e hp.1 hσ2 hN
    refine Subtype.ext (Prod.ext hF.1 (funext fun ok => ?_))
    obtain ⟨o, k⟩ := ok
    obtain ⟨j, ho⟩ := ntg1_neck_node C o
    by_cases hj : p.1 j = 0
    · have hno : ntNeckOf C j o := by
        rcases ho with rfl | rfl
        exacts [ntPtd_neckOf_X C j, ntPtd_neckOf_Y C j]
      refine (p1bw4_fillG_neck_of_zero C hcap e hj (o, k) hno).trans ?_
      rcases ho with rfl | rfl
      exacts [(hN0 j hj k).1, (hN0 j hj k).2]
    rcases ho with rfl | rfl
    all_goals
      set F := ntFillG C hcap e p with hFdef
      set R := glLength (p.1 j)
      have hRj := hR j hj
      have hR4 : 4 ≤ R := by linarith
      have hQ := ntg1_Q₂_neck C j hF.1 k
      set ξ := (ntRegQ₂ C j 0 F).1 with hξ
      -- `⊕̂ ξ = 0` in the middle
      have hhat : Van (Ioo s₁ (R - s₁)) (vl (ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff R
          (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k ξ)) := by
        have hh := Neck.van_mono (nt_fillG_hat C hcap hb e j hp hj k)
          (J := Ioo s₁ (R - s₁)) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
        set Hq := ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff R
          (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k ξ
        set Hk := ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff R (glTwist (p.1 j)) (ntNodeX C.A j)
          (ntNodeY C.A j) 0 k ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1
        set Gl := ntSmGlDbar C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2))
          (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff R (glTwist (p.1 j))
            (ntNodeX C.A j) (ntNodeY C.A j) 0) k (e j + ntFiDn C j 0 p.2).1
        have e2 : Hq = (Hq + Hk - (1 / 2 : ℝ) • Gl) - Hk + (1 / 2 : ℝ) • Gl := by abel
        rw [e2, map_add, map_sub, map_smul]
        exact Neck.van_add (ntg1_van_sub hh (hK j hj k).1) (Neck.van_smul (1 / 2 : ℝ) (hM j hj k))
      -- `⊖̂ ξ = 0` on the whole line
      have hanti : Van univ (vl (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff R
          (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k ξ)) := by
        have h2 := ntg1_van_sub (nt_fillG_anti_core_univ C hcap hb e j hp hpa hO hj hR4 k)
          (hK j hj k).2
        rw [← map_sub, add_sub_cancel_right] at h2
        exact h2
      have hpair := ntg1_van_pair (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (R := R)
        isCutoff_stdCutoff (u := ntGP C.δ C.h0 C.hmono (ntNodeX C.A j) 0 k ξ)
        (w := ntGN C.δ C.h0 C.hmono R (glTwist (p.1 j)) (ntNodeY C.A j) 0 k ξ) hhat
        (Neck.van_mono hanti (subset_univ _))
      have hfx : Van (Iic σ) (vl (F.1.2 (ntNodeX C.A j, k))) := hF.2 _
      have hfy : Van (Iic σ) (vl (F.1.2 (ntNodeY C.A j, k))) := hF.2 _
    · -- the first neck
      have hP : ntGP C.δ C.h0 C.hmono (ntNodeX C.A j) 0 k ξ = 0 := by
        refine Neck.eq_zero_of_van_univ (ntg1_van_cover (I := Iic s₁) (J := Ioo s₁ (R - s₁))
          (K := Ici (R / 2 + 1)) ?_ hpair.1
          (ntg1_van_anti_far (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (R := R)
            isCutoff_stdCutoff (u := ntGP C.δ C.h0 C.hmono (ntNodeX C.A j) 0 k ξ)
            (w := ntGN C.δ C.h0 C.hmono R (glTwist (p.1 j)) (ntNodeY C.A j) 0 k ξ)
            (fun s hs => hs) (Neck.van_mono hanti (subset_univ _))) fun s => ?_)
        · change Van _ (vl (shH (-C.A.s0 (ntNodeX C.A j)) 0 (ξ.2 (ntNodeX C.A j, k))))
          rw [hQ.1]
          exact Neck.van_shH hfx _ 0 fun s hs => by
            simp only [mem_Iic] at hs ⊢; linarith [hσ1 (ntNodeX C.A j)]
        · by_cases h1 : s ≤ s₁
          · exact Or.inl h1
          · by_cases h2 : s < R - s₁
            · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
            · exact Or.inr (Or.inr (by simp only [mem_Ici]; linarith))
      have hP' : shH (-C.A.s0 (ntNodeX C.A j)) 0 (ξ.2 (ntNodeX C.A j, k)) = 0 := hP
      rw [hQ.1] at hP'
      exact ntg1_shH_inj hP'
    · -- the second neck
      have hN' : ntGN C.δ C.h0 C.hmono R (glTwist (p.1 j)) (ntNodeY C.A j) 0 k ξ = 0 := by
        refine Neck.eq_zero_of_van_univ (ntg1_van_cover (I := Iic (R / 2 - 1))
          (J := Ioo s₁ (R - s₁)) (K := Ici (R - s₁))
          (ntg1_van_anti_near (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (R := R)
            isCutoff_stdCutoff (u := ntGP C.δ C.h0 C.hmono (ntNodeX C.A j) 0 k ξ)
            (w := ntGN C.δ C.h0 C.hmono R (glTwist (p.1 j)) (ntNodeY C.A j) 0 k ξ)
            (fun s hs => hs) (Neck.van_mono hanti (subset_univ _))) hpair.2 ?_ fun s => ?_)
        · change Van _ (vl (-(reflH (R + C.A.s0 (ntNodeY C.A j)) (glTwist (p.1 j))
            (ξ.2 (ntNodeY C.A j, k)))))
          rw [hQ.2, map_neg]
          exact van_neg (Neck.van_reflH hfy _ _ fun s hs => by
            simp only [mem_Ici] at hs; simp only [mem_Iic]; linarith [hσ1 (ntNodeY C.A j)])
        · by_cases h1 : s ≤ R / 2 - 1
          · exact Or.inl h1
          · by_cases h2 : s < R - s₁
            · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
            · exact Or.inr (Or.inr (by simp only [mem_Ici]; linarith))
      have hN'' : -(reflH (R + C.A.s0 (ntNodeY C.A j)) (glTwist (p.1 j))
          (ξ.2 (ntNodeY C.A j, k))) = 0 := hN'
      rw [neg_eq_zero, hQ.2] at hN''
      exact ntg1_reflH_inj hN''

/-! ## 4. The near part read on the nodal surface -/

section Dbar

variable {C} {η : Section E2 T.X}

/-- **One neck of a representative of `f_c(η)` vanishing on `s ≤ σ`**: `∂̄(exp_c η)` vanishes at
`σ(s, t)` for `s₀ + 1 ≤ s < σ` on that neck (the neck part of `GWMemoir.g5_eq_zero_of_far`, for
one neck). -/
theorem p1bw4_eq_zero_on_neck (hU : ∀ y, IsUnit (C.L.transport jStd (c.fold y) (η y)))
    (hw : ∀ z ∉ T.X.nodalPts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (ntExp c C.L η) z)
    {v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (h : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ntSecF c C.L η) v)
    (j : Fin C.A.nn) {σ : ℝ} (hv : ∀ k, Van (Iic σ) (H.val (v.2 (j, k)))) (p : ℝ × ℝ)
    (hp1 : C.A.s0 j + 1 ≤ p.1) (hp2 : p.1 < σ) :
    T.X.dbar jStd (ntExp c C.L η) (T.X.polar (C.A.hol j) p) = 0 := by
  have hU' : T.X.polar (C.A.hol j) '' (Ioo (C.A.s0 j + 1) σ ×ˢ Ioo (0 : ℝ) 1) ⊆
      {y | T.X.dbar jStd (ntExp c C.L η) y = 0} := by
    rintro _ ⟨q, ⟨⟨hs, hsσ⟩, ht0, ht1⟩, rfl⟩
    exact g5_eq_zero_on_neck C hU hw h j isOpen_Iio (fun k => (hv k).mono
      fun x hx hxI => hx (le_of_lt (mem_Iio.1 hxI))) hs hsσ ht0 ht1
  have he : T.X.polar (C.A.hol j) p = T.X.polar (C.A.hol j) (p.1, Int.fract p.2) := by
    rw [← polar_add_int (C.A.hol j) p.1 (Int.fract p.2) ⌊p.2⌋, Int.fract_add_floor]
  rw [he]
  refine g5_eq_zero_of_mem_closure
    (g5_continuousAt_formAt_dbar jStd (hw _ (g5_polar_not_nodal C j _))) (closure_mono hU' ?_)
  refine image_closure_subset_closure_image (ntbg_continuous_polar C j) ⟨_, ?_, rfl⟩
  rw [closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by norm_num)]
  exact ⟨⟨hp1, hp2.le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

end Dbar

lemma p1bw4_van_zero (I : Set ℝ) :
    Van I (H.val (0 : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0))) := by
  filter_upwards [val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg C.δ C.h0 C.hmono 0)]
    with y hy _
  exact hy

variable {C hcap}

/-- **A neck of `ntN x` vanishes when `exp_c(η_x)` is holomorphic on the whole neck**: under
`NTZeroHypO`, if `∂̄(exp_c η_x) = 0` at `σ(s, t)` for every `s > s₀`, the neck blocks of `ntN x`
at this neck vanish. -/
theorem p1bw4_ntN_neck_zero_of_dbar {x : (ntEuSc C) 0} (H : NTZeroHypO C hcap x)
    (o : Fin C.A.nn)
    (hu : ∀ q : ℝ × ℝ, C.A.s0 o < q.1 →
      T.X.dbar jStd (ntExp c C.L (ntKEta C x)) (T.X.polar (C.A.hol o) q) = 0)
    (k : Fin (Module.finrank ℝ E2)) :
    ((ntN C hcap x).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 (o, k) = 0 := by
  set ξ := ntSecF c C.L (ntKEta C x)
  have hz : ∀ y, T.X.dbar jStd (ntExp c C.L (ntKEta C x)) y = 0 → ξ y = 0 := fun y h =>
    (ntbg_secF_eq_zero_iff C.L _ y (H.unit y)).2 h
  have hf : formNeckRep C.ntAtlas o k ξ = 0 := funext fun q => by
    by_cases hp : 0 < q.1 - C.A.s0 o
    · change Real.smoothTransition (q.1 - C.A.s0 o) *
        crd k (T.X.formInPolar c.fold ξ (C.A.hol o) (C.A.node o) q) = 0
      unfold NodalSurface.formInPolar
      have h0 : ξ (T.X.polar (C.A.hol o) q)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol o)) q (1, 0)) = 0 := by
        rw [hz _ (hu q (by linarith))]; rfl
      rw [h0, map_zero, map_zero, mul_zero]
    · change Real.smoothTransition (q.1 - C.A.s0 o) * _ = 0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  refine H_ext_ae ((H.rep.2 o k).trans ?_)
  rw [hf]
  exact val_zero_ae.symm

/-- **At a zero of `f′` on `O` with some gluing parameters `0`**, under `NTZeroHypO`:
`exp_c(η_x)` is holomorphic on the disc cores, on the necks for `s₀ + 1 ≤ s < σ`, on the whole
necks (`s ≥ s₀ + 1`) of the nodes with `aⱼ = 0`, and `p1bw4GlHolMidJ` holds at the nodes with
`aⱼ ≠ 0`. -/
theorem p1bw4_fillG_zero_dbarO (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (H : NTZeroHypO C hcap p.2) {s₁ σ : ℝ} (hs₁ : 1 ≤ s₁)
    (hR : ∀ j, p.1 j ≠ 0 → s₁ + 1 < glLength (p.1 j) / 2) (hσ1 : ∀ o, C.A.s0 o + s₁ ≤ σ)
    (hσ2 : ∀ j, p.1 j ≠ 0 → ∀ j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j')
    (hDe : NTDeNear C e s₁) (h0 : ntFillG C hcap e p = 0) :
    (∀ i (q : ℝ × ℝ), q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.discPt (C.A.center i) (C.A.ε i) q) = 0) ∧
    (∀ j (q : ℝ × ℝ), C.A.s0 j + 1 ≤ q.1 → q.1 < σ →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.polar (C.A.hol j) q) = 0) ∧
    (∀ j, p.1 j = 0 → ∀ o, (o = ntNodeX C.A j ∨ o = ntNodeY C.A j) → ∀ q : ℝ × ℝ,
      C.A.s0 o + 1 ≤ q.1 →
        T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.polar (C.A.hol o) q) = 0) ∧
    ∀ j, p.1 j ≠ 0 → p1bw4GlHolMidJ C e p s₁ j := by
  obtain ⟨⟨-, hN0⟩, hM⟩ :=
    (p1bw4_fillG_zero_iff C hcap hb e hp hpa hO hs₁ hR hσ1 hσ2 hDe).1 h0
  have hd := nt_fillG_zero_dbar_nearO C hcap e hp.1 H hσ2 h0
  refine ⟨hd.1, hd.2, fun j hj o ho q hq => ?_, hM⟩
  refine p1bw4_eq_zero_on_neck H.unit H.c1 H.rep o (σ := q.1 + 1) (fun k => ?_) q hq
    (by linarith)
  have hz : ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).2 (o, k) = 0 := by
    rcases ho with rfl | rfl
    exacts [(hN0 j hj k).1, (hN0 j hj k).2]
  convert p1bw4_van_zero C (Iic (q.1 + 1)) using 2
  exact congrArg _ hz

/-- **The converse on `O` with some gluing parameters `0`**, under `NTZeroHypO`: if
`exp_c(η_x)` is holomorphic on the discs (`discCut ≠ 0`), on the necks for `s₀ < s ≤ σ`, on the
whole necks (`s > s₀`) of the nodes with `aⱼ = 0`, and `p1bw4GlHolMidJ` holds at the nodes with
`aⱼ ≠ 0`, then `f′(a, x) = 0`. -/
theorem p1bw4_fillG_eq_zero_of_dbarO (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (H : NTZeroHypO C hcap p.2) {s₁ σ : ℝ} (hs₁ : 1 ≤ s₁)
    (hR : ∀ j, p.1 j ≠ 0 → s₁ + 1 < glLength (p.1 j) / 2) (hσ1 : ∀ o, C.A.s0 o + s₁ ≤ σ)
    (hσ2 : ∀ j, p.1 j ≠ 0 → ∀ j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j')
    (hDe : NTDeNear C e s₁)
    (hd : ∀ i (q : ℝ × ℝ), q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 < 1 / 8 →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.discPt (C.A.center i) (C.A.ε i) q) = 0)
    (hn : ∀ j (q : ℝ × ℝ), C.A.s0 j < q.1 → q.1 ≤ σ →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.polar (C.A.hol j) q) = 0)
    (hu : ∀ j, p.1 j = 0 → ∀ o, (o = ntNodeX C.A j ∨ o = ntNodeY C.A j) → ∀ q : ℝ × ℝ,
      C.A.s0 o < q.1 →
        T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.polar (C.A.hol o) q) = 0)
    (hM : ∀ j, p.1 j ≠ 0 → p1bw4GlHolMidJ C e p s₁ j) : ntFillG C hcap e p = 0 :=
  (p1bw4_fillG_zero_iff C hcap hb e hp hpa hO hs₁ hR hσ1 hσ2 hDe).2
    ⟨⟨nt_ntN_isFar_of_dbarO C hcap H hd hn, fun j hj k =>
      ⟨p1bw4_ntN_neck_zero_of_dbar H _ (hu j hj _ (Or.inl rfl)) k,
        p1bw4_ntN_neck_zero_of_dbar H _ (hu j hj _ (Or.inr rfl)) k⟩⟩, hM⟩

/-! ## 5. The hypotheses are satisfiable -/

variable (C hcap)

/-- **Points of `O` with one gluing parameter `0`**: for every node `j₀` and every `M` there is
`(a, 0)` in the domain of the patching, on the retract `O`, with `a_{j₀} = 0`, and `aⱼ ≠ 0`,
`R(aⱼ) > M` at every other node. -/
theorem p1bw4_core_point (j₀ : Fin T.k) (M : ℝ) :
    ∃ p : (parDom VV (ntEuSc C)) 0, p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW ∧
      ‖p.1‖ < ntSpA1 C ∧ ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 ∧ p.1 j₀ = 0 ∧
      (∀ j, j ≠ j₀ → p.1 j ≠ 0 ∧ M < glLength (p.1 j)) ∧ p.2 = 0 := by
  set r : ℝ := min (min (ntA0 C) (ntSpA1 C) / 2) (1 / (|M| + 3))
  have hm : 0 < min (ntA0 C) (ntSpA1 C) := lt_min (ntA0_pos C) (ntSpA1_pos C)
  have hr : 0 < r := lt_min (half_pos hm) (by positivity)
  set a : VV := fun j => if j = j₀ then 0 else (r : ℂ)
  have hn : ‖a‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg hr.le).2 fun j => ?_
    by_cases h : j = j₀
    · simp only [a, if_pos h, norm_zero]; exact hr.le
    · simp only [a, if_neg h, Complex.norm_real, Real.norm_of_nonneg hr.le, le_refl]
  have hlt : r < min (ntA0 C) (ntSpA1 C) :=
    (min_le_left _ _).trans_lt (half_lt_self hm)
  refine ⟨(a, 0), ⟨?_, ?_⟩, ?_, map_zero _, if_pos rfl, fun j hj => ⟨?_, ?_⟩, rfl⟩
  · change ‖a‖ < ntA0 C
    exact hn.trans_lt (hlt.trans_le (min_le_left _ _))
  · change ‖(0 : (ntEuSc C) 0)‖ < ntPtdRad C hcap
    rw [norm_zero]; exact ntPtdRad_pos C hcap
  · change ‖a‖ < ntSpA1 C
    exact hn.trans_lt (hlt.trans_le (min_le_right _ _))
  · change (if j = j₀ then 0 else (r : ℂ)) ≠ 0
    rw [if_neg hj]
    exact_mod_cast hr.ne'
  · change M < glLength (if j = j₀ then 0 else (r : ℂ))
    rw [if_neg hj]
    exact ntg1_glLength_gt M hr (min_le_right _ _)

/-- **The hypotheses of `p1bw4_fillG_zero_iff` other than `NTCapBall` hold together** at a point
`(a, 0)` of `O` with `a_{j₀} = 0` and `aⱼ ≠ 0` at the other nodes, with `s₁ = 1`,
`σ = Σ |s₀| + 1` and `e = 0`. -/
theorem p1bw4_fillG_zero_iff_sat (j₀ : Fin T.k) :
    ∃ (p : (parDom VV (ntEuSc C)) 0) (s₁ σ : ℝ), p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW ∧
      ‖p.1‖ < ntSpA1 C ∧ ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 ∧ p.1 j₀ = 0 ∧
      (∀ j, j ≠ j₀ → p.1 j ≠ 0) ∧ 1 ≤ s₁ ∧
      (∀ j, p.1 j ≠ 0 → s₁ + 1 < glLength (p.1 j) / 2) ∧ (∀ o, C.A.s0 o + s₁ ≤ σ) ∧
      (∀ j, p.1 j ≠ 0 → ∀ j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j') ∧
      NTDeNear C (fun _ => 0) s₁ ∧ p.2 = 0 := by
  set σ : ℝ := ∑ o, |C.A.s0 o| + 1
  have hσ0 : 1 ≤ σ := by
    have : 0 ≤ ∑ o, |C.A.s0 o| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  obtain ⟨p, hp, hpa, hO, h0, hR, hx⟩ := p1bw4_core_point C hcap j₀ (2 * σ + 6)
  have hR' : ∀ j, p.1 j ≠ 0 → 2 * σ + 6 < glLength (p.1 j) := fun j hj => by
    have hjj : j ≠ j₀ := fun h => hj (h ▸ h0)
    exact (hR j hjj).2
  refine ⟨p, 1, σ, hp, hpa, hO, h0, fun j hj => (hR j hj).1, le_rfl,
    fun j hj => by linarith [hR' j hj], fun o => ?_,
    fun j hj j' => by linarith [hR' j hj, C.hs0 j'], ntDeNear_zero C 1, hx⟩
  have hj : |C.A.s0 o| ≤ ∑ o, |C.A.s0 o| :=
    Finset.single_le_sum (f := fun o => |C.A.s0 o|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ o)
  linarith [le_abs_self (C.A.s0 o)]

end GWMemoir

/-- **The hypotheses of `p1bw4_fillG_zero_iff`, `p1bw4_fillG_zero_dbarO` and
`p1bw4_fillG_eq_zero_of_dbarO` are satisfiable on `chain3`**, for either node `j₀` left nodal:
on the chart of `nt_exists_chart_chain3` (local addition `p1NLoc`), `NTCapBall` holds and there
is a point `(a, 0)` of `O` with `a_{j₀} = 0`, the other parameter `≠ 0`, and the remaining
hypotheses (`NTZeroHypO` included), for `e = 0`. -/
theorem GWMemoir.p1bw4_fillG_zero_iff_chain3 (j₀ : Fin GWMemoir.chain3.k) :
    ∃ (C : GWMemoir.NTChart GWMemoir.chain3 GWMemoir.ntCentre3)
      (hcap : GWMemoir.NTNodeDiscs GWMemoir.ntCentre3), C.L = GWMemoir.p1NLoc ∧
      GWMemoir.NTCapBall C (GWMemoir.ntPtdRad C hcap) ∧
      ∃ (p : (GWMemoir.parDom (Fin GWMemoir.chain3.k → ℂ) (GWMemoir.ntEuSc C)) 0) (s₁ σ : ℝ),
        p ∈ GWMemoir.ppDom (Fin GWMemoir.chain3.k → ℂ) (GWMemoir.ntEuSc C) (GWMemoir.ntA0 C)
          {x | ‖x‖ < GWMemoir.ntPtdRad C hcap} ∧
        ‖p.1‖ < GWMemoir.ntSpA1 C ∧
        GWMemoir.ntProj C GWMemoir.Neck.isCutoff_stdCutoff p.1 p.2 = p.2 ∧ p.1 j₀ = 0 ∧
        (∀ j, j ≠ j₀ → p.1 j ≠ 0) ∧ 1 ≤ s₁ ∧
        (∀ j, p.1 j ≠ 0 → s₁ + 1 < GWMemoir.Neck.glLength (p.1 j) / 2) ∧
        (∀ o, C.A.s0 o + s₁ ≤ σ) ∧
        (∀ j, p.1 j ≠ 0 → ∀ j', σ + 2 < GWMemoir.Neck.glLength (p.1 j) / 2 + C.A.s0 j') ∧
        GWMemoir.NTDeNear C (fun _ => 0) s₁ ∧ GWMemoir.NTZeroHypO C hcap p.2 := by
  obtain ⟨C, -, hL, -, -, -⟩ := GWMemoir.nt_exists_chart_chain3
  have hcap : GWMemoir.NTNodeDiscs GWMemoir.ntCentre3 :=
    GWMemoir.ntNodeDiscs_std (T := GWMemoir.chain3) {0} _
  obtain ⟨p, s₁, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hx⟩ :=
    GWMemoir.p1bw4_fillG_zero_iff_sat C hcap j₀
  have hb := GWMemoir.ntCapBall_p1NLoc C hL (GWMemoir.ntPtdRad C hcap)
  refine ⟨C, hcap, hL, hb, p, s₁, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
  rw [hx]
  exact GWMemoir.ntZeroHypO_zero C hcap hb (GWMemoir.ntPtdRad_pos C hcap)
