import GWMemoir.GlueCompactZero

/-!
# `GlueKEstimate` is equivalent to bullet (3) of Proposition 4.23 at `a₀ = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
bullet (3), and Proposition 5.5 (pp. 152–160).

`GWMemoir.GlueCompactZero` derives `GlueCompactZero` from `GlueThetaScSmooth` and the estimate on
the centre of the neck `GlueKEstimate`.  Here the converse: given `GlueKScSmooth` and
`GlueThetaScSmooth`, `GlueCompactZero` gives `GlueKEstimate`.  So the estimate asks for nothing
beyond what the memoir states, and it is the precise input still to be supplied at `a₀ = 0`.

* `glueKPlus_bound`: `‖K_a : E_m → F_m‖` is bounded near `a = 0`, and
  `tendsto_glueKPlus_apply`: `K_a h → 0` as `a → 0` for each `h` (`GlueKScSmooth`: the map
  `(a, h) ↦ K_a h` is continuous on every level, and `K_0 = 0`).
* `norm_glueFam_le`: `‖T_a h‖ ≤ (1 + C) ‖D h + K_a h‖` when `‖1 - π̂_a‖ ≤ C`.
* **`glueKEstimate_of_compactZero`**: by contradiction, a sequence `a_j → 0` and `u_j` with
  `‖K_{a_j} u_j‖ = 1`, `‖(D + K_{a_j}) u_j‖ < 1/(j + 1)`, `c(u_j) = 0` is bounded
  (`glueD_estimate`), so it has a convergent subsequence; along it `K_{a_j} u_j → 0`.
* **`glueKEstimate_iff_compactZero`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 1. `K_a` near `a = 0` -/

lemma levelMap_glueKBase (m : ℕ) (p : (linFamDom SE) m) :
    levelMap (glueKBase J hsm G δ h0 hmono hA hδ hδ0 hG) m p =
      (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG p.1).toScOperator m p.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [linFamDom_toBase, ScOperator.toBase_comm]
  unfold glueKBase glueKMap
  by_cases h : GlueSmall hG p.1
  · rw [dif_pos h, glueKPlus_of J hsm G δ h0 hmono hA hδ hδ0 hG h]
    rfl
  · rw [dif_neg h, map_zero, glueKPlus_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h]

lemma continuousAt_levelMap_glueKBase (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (m : ℕ) (u : SE m) :
    ContinuousAt (fun p : ℂ × SE m => (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG p.1).toScOperator m p.2)
      (0, u) := by
  have hc := (hK.1.isSck 0).continuousOn m
  have h00 : ‖(0 : ℂ)‖ < glA0 hG := by rw [norm_zero]; exact glA0_pos hG
  have hmem : ((0, u) : (linFamDom SE) m) ∈
      (linFamDom SE).lvlSet (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) m :=
    mem_lvlSet_linFamU.2 h00
  have hca := hc.continuousAt ((ScBanach.isOpen_lvlSet _ isOpen_linFamU m).mem_nhds hmem)
  have e : (fun p : ℂ × SE m => (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG p.1).toScOperator m p.2) =
      levelMap (glueKBase J hsm G δ h0 hmono hA hδ hδ0 hG) m :=
    funext fun p => (levelMap_glueKBase J hsm G δ h0 hmono hA hδ hδ0 hG m p).symm
  rw [e]; exact hca

/-- **`K_a : E_m → F_m` is bounded near `a = 0`** (`GlueKScSmooth`). -/
theorem glueKPlus_bound (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ a in 𝓝 (0 : ℂ),
      ‖(glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).toScOperator m‖ ≤ C :=
  eventually_opNorm_le_of_continuousAt (fun a => (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).toScOperator m)
    (continuousAt_levelMap_glueKBase J hsm G δ h0 hmono hA hδ hδ0 hG hK m 0)

/-- **`K_a h → 0` as `a → 0`**, for each `h ∈ E_m` (`GlueKScSmooth`, `K_0 = 0`). -/
theorem tendsto_glueKPlus_apply (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) (m : ℕ)
    (u : SE m) :
    Tendsto (fun a => (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).toScOperator m u) (𝓝 0) (𝓝 0) := by
  have h := (continuousAt_levelMap_glueKBase J hsm G δ h0 hmono hA hδ hδ0 hG hK m u).tendsto.comp
    ((continuous_id.prodMk continuous_const : Continuous fun a : ℂ => (a, u)).tendsto 0)
  have h0' : (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG 0).toScOperator m u = 0 :=
    glueKPlus_of_not J hsm G δ h0 hmono hA hδ hδ0 hG (fun h => h.1 rfl) m u
  rw [h0'] at h
  exact h

/-- `‖T_a h‖ ≤ (1 + C) ‖D h + K_a h‖` when `‖1 - π̂_a‖ ≤ C` on level `m`. -/
lemma norm_glueFam_le (m : ℕ) (a : ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ‖glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a‖ ≤ C) (x : SE m) :
    ‖glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a m x‖ ≤
      (1 + C) * ‖gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a m x‖ := by
  by_cases h : GlueSmall hG a
  · rw [glueFam_eq_hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h]
    set w := gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a m x
    have hS : (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2) m w =
        w + glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a w := by
      rw [glueThetaLvl, dif_pos h]; simp
    rw [hS]
    calc ‖w + glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a w‖
        ≤ ‖w‖ + ‖glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a w‖ := norm_add_le _ _
      _ ≤ ‖w‖ + C * ‖w‖ := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
      _ = (1 + C) * ‖w‖ := by ring
  · rw [glueFam_eq_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

/-! ## 2. The converse -/

/-- **`GlueCompactZero` gives `GlueKEstimate`** (with `GlueKScSmooth`, `GlueThetaScSmooth`). -/
theorem glueKEstimate_of_compactZero (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hZ : GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG) :
    GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG := by
  intro m
  by_contra hcon
  push Not at hcon
  have hj : ∀ j : ℕ, ∃ a : ℂ, GlueSmall hG a ∧ ‖a‖ < 1 / ((j : ℝ) + 1) ∧ ∃ x : SE m,
      ((j : ℝ) + 1) * ‖gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a m x‖ <
        ‖(glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).toScOperator m x‖ := by
    intro j
    obtain ⟨a, ha, ha0, har, x, hx⟩ := hcon ((j : ℝ) + 1) (1 / ((j : ℝ) + 1)) (by positivity)
    refine ⟨a, ⟨ha, ha0⟩, har, x, ?_⟩
    rw [gluePOp, glueKPlus_of J hsm G δ h0 hmono hA hδ hδ0 hG ⟨ha, ha0⟩]
    exact hx
  choose a ha har x hx using hj
  -- notation
  set P : ℕ → SE m →L[ℝ] SF m := fun j => gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG (a j) m
  set K : ℕ → SE m →L[ℝ] SF m := fun j => (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG (a j)).toScOperator m
  set c := glueCstL J hsm G δ h0 hmono hA hδ hδ0 hG m
  set ℓ := glueEllL J hsm G δ h0 hmono hA hδ hδ0 hG m
  -- subtract the constant and normalize
  set g : ℕ → SE m := fun j => x j - c (ℓ (x j))
  have hPg : ∀ j, P j (g j) = P j (x j) := fun j => by
    simp only [g, P, map_sub, gluePOp_glueCst, sub_zero, c]
  have hKg : ∀ j, K j (g j) = K j (x j) := fun j => by
    simp only [g, K, map_sub, glueKPlus_glueCst, sub_zero, c]
  have hℓg : ∀ j, ℓ (g j) = 0 := fun j => by
    simp only [g, map_sub, ℓ, c, glueEllL_cst, sub_self]
  have hκ : ∀ j, 0 < ‖K j (x j)‖ := fun j =>
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hx j)
  set u : ℕ → SE m := fun j => ‖K j (x j)‖⁻¹ • g j
  have hKu : ∀ j, ‖K j (u j)‖ = 1 := fun j => by
    simp only [u, map_smul, hKg, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hκ j).ne'
  have hPu : ∀ j, ‖P j (u j)‖ ≤ 1 / ((j : ℝ) + 1) := fun j => by
    simp only [u, map_smul, hPg, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_le_iff₀ (hκ j), mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith [hx j]
  have hℓu : ∀ j, ℓ (u j) = 0 := fun j => by simp only [u, map_smul, hℓg, smul_zero]
  -- the bound on `u_j`
  obtain ⟨CD, hCD, hD⟩ := glueD_estimate J hsm G δ h0 hmono hA hδ hδ0 hG m
  have hub : ∀ j, ‖u j‖ ≤ CD * 2 := fun j => by
    have h1 := hD (u j)
    rw [hℓu, norm_zero, add_zero] at h1
    have hDu : DD m (u j) = P j (u j) - K j (u j) := by
      simp only [P, K, gluePOp, ScOperator.add_apply, add_sub_cancel_right]
    have h2 : ‖DD m (u j)‖ ≤ 2 := by
      rw [hDu]
      have h3 : 1 / ((j : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      calc ‖P j (u j) - K j (u j)‖ ≤ ‖P j (u j)‖ + ‖K j (u j)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [hKu]; linarith [hPu j]
        _ = 2 := by norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCD)
  -- `a_j → 0`
  have hat : Tendsto a atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => (har j).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- `T_{a_j} u_j → 0`
  have h00 : ‖(0 : ℂ)‖ < glA0 hG := by rw [norm_zero]; exact glA0_pos hG
  obtain ⟨Cθ, hCθ, hevθ⟩ := glueThetaLvl_bound J hsm G δ h0 hmono hA hδ hδ0 hG hΘ m h00
  set y : ℕ → SF m := fun j => glueFam J hsm G δ h0 hmono hA hδ hδ0 hG (a j) m (u j)
  have hb : ∀ᶠ j in atTop, ‖y j‖ ≤ (1 + Cθ) * (1 / ((j : ℝ) + 1)) := by
    filter_upwards [hat.eventually hevθ] with j hj
    exact (norm_glueFam_le J hsm G δ h0 hmono hA hδ hδ0 hG m (a j) hCθ hj (u j)).trans
      (mul_le_mul_of_nonneg_left (hPu j) (by linarith))
  have hy : Tendsto y atTop (𝓝 0) :=
    squeeze_zero_norm' hb (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 + Cθ)))
  -- the convergent subsequence
  obtain ⟨u₀, φ, hφ, hlim⟩ := hZ m a u y (fun _ => 0) (fun j => (ha j).2) hat
    ⟨CD * 2, hub⟩ (fun j => by rw [map_zero, add_zero]) hy ⟨0, fun j => by rw [norm_zero]⟩
  -- along it `K_{a_j} u_j → 0`
  obtain ⟨CK, hCK, hevK⟩ := glueKPlus_bound J hsm G δ h0 hmono hA hδ hδ0 hG hK m
  have hat' : Tendsto (a ∘ φ) atTop (𝓝 0) := hat.comp hφ.tendsto_atTop
  have h1 : Tendsto (fun j => ‖K (φ j) (u (φ j))‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _)
      (g := fun j => CK * ‖u (φ j) - u₀‖ + ‖K (φ j) u₀‖) ?_ ?_
    · filter_upwards [hat'.eventually hevK] with j hj
      have e : K (φ j) (u (φ j)) = K (φ j) (u (φ j) - u₀) + K (φ j) u₀ := by
        rw [map_sub, sub_add_cancel]
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
    · have h2 : Tendsto (fun j => ‖u (φ j) - u₀‖) atTop (𝓝 0) := by
        have := (hlim.sub_const u₀).norm
        simpa using this
      have h3 : Tendsto (fun j => ‖K (φ j) u₀‖) atTop (𝓝 0) := by
        have := ((tendsto_glueKPlus_apply J hsm G δ h0 hmono hA hδ hδ0 hG hK m u₀).comp hat').norm
        rw [norm_zero] at this
        exact this
      simpa using (h2.const_mul CK).add h3
  have h4 : Tendsto (fun j => ‖K (φ j) (u (φ j))‖) atTop (𝓝 1) := by
    simp only [hKu]; exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique h4 h1)

/-- **Bullet (3) at `a₀ = 0` is equivalent to the estimate on the centre of the neck**, given
`GlueKScSmooth` and `GlueThetaScSmooth`. -/
theorem glueKEstimate_iff_compactZero (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) :
    GlueKEstimate J hsm G δ h0 hmono hA hδ hδ0 hG ↔ GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG :=
  ⟨glueCompactZero_of_kEstimate J hsm G δ h0 hmono hA hδ hδ0 hG hΘ,
    glueKEstimate_of_compactZero J hsm G δ h0 hmono hA hδ hδ0 hG hK hΘ⟩

end Glue

end GWMemoir
