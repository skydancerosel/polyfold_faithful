import GWMemoir.GlueKGluedBlk
import GWMemoir.GlueKGluedEq

/-!
# The glued part of the centre bound, without hypotheses

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.13–4.16
(pp. 107–110), (4.18) (p. 116), and the proof of Proposition 5.5 (pp. 152–160).

* `glueKGlued`: `GlueKGlued` holds, with `κ = (δ_{m+1} - δ_m)/2` and `ρ = 12`.
* `glueKEstimate_uncond`: `GlueKEstimate` holds.
* `glueCompactZero_uncond`: `GlueCompactZero` holds.

The route on level `m`, for `x` with blocks `v₀`, `R = φ(|a|)`, `d = δ_{m+1}`:

1. `glKG_glue_eq`: `χ ∂̄₀ ⊕_a(x) = 2 χ ⊕̂_a((D + K_a) x)`, `χ = glCutZ R`.
2. `glKG_Lop_bound`: for `v = ψ_d ι((χ ⊕_a(x))(· + R/2))`,
   `‖L v‖ ≤ K (e^{-δ_m R/2} ‖(D + K_a) x‖ + e^{-d(R/2 - 4)} ‖x‖)`.
3. Proposition 4.16 (`memoir_proposition_4_16_full`) at the weight `d`:
   `‖v - ψ_d [v]_0‖ ≤ C ‖L v‖`, and `[v]_0 = c'` (`glKG_trT`).
4. `glKG_blkP`, `glKG_blkN`: each neck block of `K_a x`, centred at `R/2`, is bounded by
   `C (‖v - ψ_d [v]_0‖ + ‖(c', ⊖_a(x)(· + R/2) - (1 - 2β)c')‖)`; moving the centre back costs
   `e^{δ_m R/2}`, and `e^{δ_m R/2} e^{-d(R/2 - 4)} = e^{4d} e^{-κR}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.NeckNeg

noncomputable section

namespace GWMemoir

open Neck (βa IsCutoff shH reflH mulHL glLength glTwist isCutoff_stdCutoff)

/-- `e^{D|s + R/2|} ≤ e^{D|s|} e^{DR/2}`. -/
lemma glKG_exp_shift {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (s : ℝ) :
    Real.exp (D * |s + R / 2|) ≤ Real.exp (D * |s|) * Real.exp (D * R / 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : |s + R / 2| ≤ |s| + R / 2 :=
    (abs_add_le s (R / 2)).trans (by rw [abs_of_nonneg (show (0 : ℝ) ≤ R / 2 by linarith)])
  nlinarith [mul_le_mul_of_nonneg_left h1 hD]

/-- The arithmetic of the last step. -/
lemma glKG_arith {b c CB eh e1 e2 E4 eκ C16 K W X Y v Cb : ℝ}
    (hb : b ≤ c * eh * (CB * (W + X))) (hW : W ≤ C16 * (K * (e1 * Y + e2 * v)))
    (h1 : eh * e1 = 1) (h2 : eh * e2 = E4 * eκ) (hcb : c * CB ≤ Cb) (hc : 0 ≤ c)
    (heh : 0 ≤ eh) (hCB : 0 ≤ CB) (hC16 : 0 ≤ C16) (hK : 0 ≤ K) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hv : 0 ≤ v) (hE4 : 0 ≤ E4) (heκ : 0 ≤ eκ) :
    b ≤ Cb * (C16 * K + 1) * (Y + eh * X) + Cb * C16 * K * E4 * eκ * v := by
  have hcC : 0 ≤ Cb := (mul_nonneg hc hCB).trans hcb
  have hS : 0 ≤ C16 * K * Y + C16 * K * E4 * eκ * v + eh * X := by positivity
  calc b ≤ c * eh * (CB * (W + X)) := hb
    _ ≤ c * eh * (CB * (C16 * (K * (e1 * Y + e2 * v)) + X)) := by gcongr
    _ = (c * CB) * (C16 * K * (eh * e1) * Y + C16 * K * (eh * e2) * v + eh * X) := by ring
    _ = (c * CB) * (C16 * K * Y + C16 * K * E4 * eκ * v + eh * X) := by rw [h1, h2]; ring
    _ ≤ Cb * (C16 * K * Y + C16 * K * E4 * eκ * v + eh * X) :=
        mul_le_mul_of_nonneg_right hcb hS
    _ ≤ _ := by
        have : 0 ≤ Cb * (Y + C16 * K * eh * X) := by positivity
        nlinarith [this]

section Incl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- A level-`(n+1)` fibre element without disc part, with all neck blocks bounded on level
`n`, is bounded on level `n`. -/
lemma glKG_norm_incl_le {n : ℕ} (y : (fibreBlocks A δ h0 hmono) (n + 1)) (hy : y.1 = 0) {T : ℝ}
    (hT : 0 ≤ T)
    (h : ∀ jk, ‖inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono (n + 1))
      (by omega : 2 + n ≤ 2 + (n + 1)) (hmono (Nat.lt_succ_self n)).le (y.2 jk)‖ ≤ T) :
    ‖(fibreBlocks A δ h0 hmono).incl n y‖ ≤ T := by
  obtain ⟨y1, y2⟩ := y
  simp only at hy
  subst hy
  refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg hT).2 fun jk => h jk⟩
  have : ((fibreBlocks A δ h0 hmono).incl n (0, y2)).1 = 0 :=
    map_zero ((finPiSc fun _ : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E) =>
      Neck.scCylOff 2 δ h0 hmono).incl n)
  rw [this, norm_zero]
  exact hT

end Incl

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **The glued part of the centre bound** (proof of Memoir Proposition 5.5, pp. 152–160):
`GlueKGlued` holds, with `κ = (δ_{m+1} - δ_m)/2` and `ρ = 12`. -/
theorem glueKGlued : GlueKGlued J hsm G δ h0 hmono hA hδ hδ0 hG := by
  intro m
  have hJ : IsCxMat (Jm (J.J q)) := by
    have := isCxMat_Jc (J.sq q) (b := 1) (by norm_num)
    simp only [one_mul] at this
    exact this
  have hm : 0 ≤ δ m := Neck.δ_nonneg δ h0 hmono m
  have hd := glKG_hd δ h0 hmono m
  have hmd : δ m < δ (m + 1) := hmono (Nat.lt_succ_self m)
  obtain ⟨-, -, C16, hC16, h16⟩ := memoir_proposition_4_16_full (n := Module.finrank ℝ E) hJ
    isCutoff_stdCutoff hd (hδ (m + 1)) (2 + m)
  obtain ⟨K, hK, hL⟩ := glKG_Lop_bound δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) m
    (J.J q)
  obtain ⟨CP, hCP, hP⟩ := glKG_blkP δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) m
  obtain ⟨CN, hCN, hN⟩ := glKG_blkN δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) m
  set N0 : ℝ := ((Fintype.card (CylinderSobolev.idx (2 + m)) : ℕ) : ℝ)
  set ρ0 : ℝ := ‖(reflH 0 0 : H (2 + m) hm →L[ℝ] H (2 + m) hm)‖
  set cx := N0 * Real.exp (δ m * |A.s0 (glNodeX A)|)
  set cy := N0 * Real.exp (δ m * |A.s0 (glNodeY A)|)
  set Cb := cx * CP + cy * ρ0 * CN
  set κ := (δ (m + 1) - δ m) / 2
  have hcx : 0 ≤ cx := by positivity
  have hcy : 0 ≤ cy := by positivity
  have hρ0 : 0 ≤ ρ0 := norm_nonneg _
  refine ⟨Cb * (C16 * K + 1), Cb * C16 * K * Real.exp (4 * δ (m + 1)), κ, 12, by positivity,
    by positivity, by simp only [κ]; linarith, fun a ha ha0 hR x => ?_⟩
  set R := glLength a
  set ϑ := glTwist a
  set P := DD + (glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator
  set X := glKEAntiX δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m x.1
  set V := glKG_V δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) m R ϑ x.1
  set W := V - psiL (2 + m) isCutoff_stdCutoff hd (trT (2 + m) V)
  set eh := Real.exp (δ m * R / 2)
  set e1 := Real.exp (-(δ m * R / 2))
  set e2 := Real.exp (-(δ (m + 1) * (R / 2 - 4)))
  have hR0 : 0 ≤ R := by linarith
  have h1 : eh * e1 = 1 := by rw [← Real.exp_add]; simp
  have h2 : eh * e2 = Real.exp (4 * δ (m + 1)) * Real.exp (-(κ * R)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [κ]; ring
  -- step 1–3: the bound on `v - ψ_d [v]_0`
  have heq := fun k => glKG_glue_eq J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 m x k
  have hLv := hL R (by linarith) ϑ x.1 (P m x).1 heq
  have hW : ‖W‖ ≤ C16 * (K * (e1 * ‖(P m x).1‖ + e2 * ‖x.1‖)) := by
    obtain ⟨-, hlow, -⟩ := h16 V
    have hLW : Lop (2 + m) (Jm (J.J q)) isCutoff_stdCutoff hd.le W =
        Lop (2 + m) (Jm (J.J q)) isCutoff_stdCutoff hd.le V := by
      simp only [W, map_sub, Lop_psiL, sub_zero]
    rw [hLW] at hlow
    have h3 := hlow.trans hLv
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC16] at h3
    linarith
  -- step 4: the blocks
  have hX := norm_nonneg X
  have hY := norm_nonneg (P m x).1
  have hv := norm_nonneg x.1
  have hE4 := (Real.exp_pos (4 * δ (m + 1))).le
  have heκ := (Real.exp_pos (-(κ * R))).le
  have heh := (Real.exp_pos (δ m * R / 2)).le
  have hC16' := hC16.le
  have hCb : 0 ≤ Cb := by positivity
  have hCK : 0 ≤ C16 * K + 1 := by positivity
  have hT : 0 ≤ Cb * (C16 * K + 1) * (‖(P m x).1‖ + eh * ‖X‖) +
      Cb * C16 * K * Real.exp (4 * δ (m + 1)) * Real.exp (-(κ * R)) * ‖x.1‖ :=
    add_nonneg (mul_nonneg (mul_nonneg hCb hCK) (add_nonneg hY (mul_nonneg heh hX)))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCb hC16') hK) hE4) heκ) hv)
  have hbound : ∀ jk, ‖inclH (Neck.δ_nonneg δ h0 hmono m) (Neck.δ_nonneg δ h0 hmono (m + 1))
      (by omega : 2 + m ≤ 2 + (m + 1)) (hmono (Nat.lt_succ_self m)).le
      ((glKL δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m x.1).2 jk)‖ ≤
        Cb * (C16 * K + 1) * (‖(P m x).1‖ + eh * ‖X‖) +
          Cb * C16 * K * Real.exp (4 * δ (m + 1)) * Real.exp (-(κ * R)) * ‖x.1‖ := by
    rintro ⟨j, k⟩
    by_cases hx : j = glNodeX A
    · rw [hx, glKL_x]
      set Zp := shH (-(R / 2)) 0 (glKG_iota δ h0 hmono m
        (glKP δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m k x.1))
      have e : inclH (Neck.δ_nonneg δ h0 hmono m) (Neck.δ_nonneg δ h0 hmono (m + 1))
          (by omega : 2 + m ≤ 2 + (m + 1)) (hmono (Nat.lt_succ_self m)).le
          (shH (A.s0 (glNodeX A)) 0 (glCast δ h0 hmono m
            (glKP δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m k x.1))) =
          shH (A.s0 (glNodeX A) + R / 2) 0 Zp := by
        rw [Neck.shH_comp_shH, show A.s0 (glNodeX A) + R / 2 + -(R / 2) = A.s0 (glNodeX A) by ring,
          add_zero]
        exact valCLM_injective rfl
      rw [e]
      have b0 := Neck.norm_shH_le (A.s0 (glNodeX A) + R / 2) 0 Zp
      have bx := glKG_exp_shift hm hR0 (A.s0 (glNodeX A))
      have bZ := hP R hR ϑ x.1 k
      refine glKG_arith (c := cx) (CB := CP) (b := ‖shH (A.s0 (glNodeX A) + R / 2) 0 Zp‖)
        ?_ hW h1 h2 (le_add_of_nonneg_right (by positivity)) hcx heh hCP hC16' hK hX hY hv
        hE4 heκ
      calc _ ≤ N0 * Real.exp (δ m * |A.s0 (glNodeX A) + R / 2|) * ‖Zp‖ := b0
        _ ≤ N0 * (Real.exp (δ m * |A.s0 (glNodeX A)|) * eh) * ‖Zp‖ := by gcongr
        _ = cx * eh * ‖Zp‖ := by simp only [cx]; ring
        _ ≤ cx * eh * (CP * (‖W‖ + ‖X‖)) := by gcongr
    by_cases hy : j = glNodeY A
    · rw [hy, glKL_y (glNodeX_ne_glNodeY A), map_neg, norm_neg]
      set Zn := shH (-(R / 2)) 0 (glKG_iota δ h0 hmono m
        (glKN δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m k x.1))
      have e : inclH (Neck.δ_nonneg δ h0 hmono m) (Neck.δ_nonneg δ h0 hmono (m + 1))
          (by omega : 2 + m ≤ 2 + (m + 1)) (hmono (Nat.lt_succ_self m)).le
          (reflH (R + A.s0 (glNodeY A)) ϑ (glCast δ h0 hmono m
            (glKN δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m k x.1))) =
          shH (A.s0 (glNodeY A) + R / 2) ϑ (reflH 0 0 Zn) := by
        rw [Neck.shH_comp_reflH, Neck.reflH_comp_shH,
          show 0 + (A.s0 (glNodeY A) + R / 2) - -(R / 2) = R + A.s0 (glNodeY A) by ring,
          show (0 : ℝ) + ϑ - 0 = ϑ by ring]
        exact valCLM_injective rfl
      rw [e]
      have b0 := Neck.norm_shH_le (A.s0 (glNodeY A) + R / 2) ϑ (reflH 0 0 Zn)
      have bx := glKG_exp_shift hm hR0 (A.s0 (glNodeY A))
      have bZ := hN R hR ϑ x.1 k
      have br : ‖reflH 0 0 Zn‖ ≤ ρ0 * ‖Zn‖ :=
        (reflH 0 0 : H (2 + m) hm →L[ℝ] H (2 + m) hm).le_opNorm Zn
      refine glKG_arith (c := cy * ρ0) (CB := CN)
        (b := ‖shH (A.s0 (glNodeY A) + R / 2) ϑ (reflH 0 0 Zn)‖)
        ?_ hW h1 h2 (le_add_of_nonneg_left (by positivity)) (by positivity) heh hCN hC16' hK
        hX hY hv hE4 heκ
      calc _ ≤ N0 * Real.exp (δ m * |A.s0 (glNodeY A) + R / 2|) * ‖reflH 0 0 Zn‖ := b0
        _ ≤ N0 * (Real.exp (δ m * |A.s0 (glNodeY A)|) * eh) * (ρ0 * ‖Zn‖) := by gcongr
        _ = cy * ρ0 * eh * ‖Zn‖ := by simp only [cy]; ring
        _ ≤ cy * ρ0 * eh * (CN * (‖W‖ + ‖X‖)) := by gcongr
    · rw [glKL_other hx hy]
      refine (norm_le_zero_iff.2 (map_zero (inclH (Neck.δ_nonneg δ h0 hmono m)
        (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega : 2 + m ≤ 2 + (m + 1))
        (hmono (Nat.lt_succ_self m)).le))).trans hT
  have hK1 : ‖(glueK J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0).toScOperator m x‖ =
      ‖(fibreBlocks A δ h0 hmono).incl m
        (glKL δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m x.1)‖ := rfl
  rw [hK1]
  exact glKG_norm_incl_le (glKL δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m x.1)
    (glKL_fst x.1) hT hbound

/-- **`GlueKEstimate` holds** (Memoir Proposition 5.5, pp. 152–160). -/
theorem glueKEstimate_uncond : GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG :=
  glueKEstimate_of_glued J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKGlued J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- **`GlueCompactZero` holds** (Memoir Proposition 5.5, pp. 152–160). -/
theorem glueCompactZero_uncond : GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG :=
  glueCompactZero_of_glued J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKGlued J hsm G δ h0 hmono hA hδ hδ0 hG)

end Glue

end GWMemoir
