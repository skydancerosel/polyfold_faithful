import GWMemoir.GlueKGluedV

/-!
# The bound on `L v` and on the two neck blocks of `K_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.13–4.16
(pp. 107–110), (4.18) (p. 116), and the proof of Proposition 5.5 (pp. 152–160).

Take a level `n`, `d = δ_{n+1}`, and a section `v₀` on level `n` together with a form `Y` on
level `n` such that `χ ∂̄₀ ⊕_a(v₀) = 2 χ ⊕̂_a(Y)` (`χ = glCutZ R`; for `Y = (D + K_a) v₀` this is
`glKG_glue_eq`). Let `v_k = ψ_d ι((χ ⊕_a(v₀)_k)(· + R/2))` (`glKG_v`).

* `glKG_Lop_split`: `L v_k` is the sum of four terms `ψ_d ι τ_{R/2}(χ₁ χ₂ u)` (`glKG_T`), with
  `χ₁ ∈ {χ', χ}`, `χ₂ ∈ {β_a, 1 - β_a}` and `u ∈ {r⁺, τr⁻, ξ⁺, τξ⁻}`.
* `glKG_Lop_bound`: `‖L v‖ ≤ K (e^{-δ_n R/2} ‖Y‖ + e^{-d(R/2 - 4)} ‖v₀‖)`.
* `glKG_trT`: `[v]_0 = c'`.
* `glKG_blkP`, `glKG_blkN`: the two neck blocks `½ ξ⁺`, `½ τξ⁻` of `K_a v₀`, centred at `R/2`,
  are bounded by `C (‖v - ψ_d [v]_0‖ + ‖(c', ⊖_a(v₀)(· + R/2) - (1 - 2β)c')‖)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.NeckNeg

noncomputable section

namespace GWMemoir

open Neck (βa IsCutoff shH reflH mulHL trH kq dβa glCutZ mult_glCutZ glCutZ_one
  mult_deriv_glCutZ glKG_T)

lemma glKG_hd (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (n : ℕ) : 0 < δ (n + 1) :=
  lt_of_le_of_lt h0 (hmono (Nat.succ_pos n))

section Blk

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (jx jy : Fin A.nn) (n : ℕ) (J₀ : E →L[ℝ] E)

/-- `v_k = ψ_d ι((χ ⊕_a(v₀)_k)(· + R/2))`, `d = δ_{n+1}`. -/
abbrev glKG_V (R ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n) :
    Fin (Module.finrank ℝ E) → H (2 + n + 1) zle :=
  fun l => glKG_v δ h0 hmono hβ R n (glKG_hd δ h0 hmono n)
    (glGlueW δ h0 hmono hβ R ϑ jx jy n l v0)

lemma glKG_incl32_reflH (R ϑ : ℝ) (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    incl32L δ h0 hmono n (reflH R ϑ u) = shH R ϑ (reflH 0 0 (incl32L δ h0 hmono n u)) := by
  rw [Neck.shH_comp_reflH, zero_add, zero_add]
  exact valCLM_injective rfl

/-- **`L v` in four pieces.** -/
theorem glKG_Lop_split (R ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n)
    (Y : (fibreBlocks A δ h0 hmono) n)
    (heq : ∀ k, mulHL (glCutZ R) (mult_glCutZ R (2 + n))
        (glDbar δ h0 hmono n J₀ (glGlueW δ h0 hmono hβ R ϑ jx jy n) k v0) =
      (2 : ℝ) • mulHL (glCutZ R) (mult_glCutZ R (2 + n)) (glHat δ h0 hmono hβ R ϑ jx jy n k Y))
    (k : Fin (Module.finrank ℝ E)) :
    Lop (2 + n) (Jm J₀) hβ (glKG_hd δ h0 hmono n).le (glKG_V δ h0 hmono hβ jx jy n R ϑ v0) k =
      glKG_T hβ (glKG_hd δ h0 hmono n).le R (mult_deriv_glCutZ R (2 + n)) (Neck.m1 hβ R (2 + n))
          (incl32L δ h0 hmono n (glWP δ h0 hmono jx n k v0)) +
        glKG_T hβ (glKG_hd δ h0 hmono n).le R (mult_deriv_glCutZ R (2 + n)) (Neck.m2 hβ R (2 + n))
          (incl32L δ h0 hmono n (glWN δ h0 hmono R ϑ jy n k v0)) +
        (2 : ℝ) • glKG_T hβ (glKG_hd δ h0 hmono n).le R (mult_glCutZ R (2 + n))
          (Neck.m1 hβ R (2 + n)) (glP δ h0 hmono jx n k Y) +
        (2 : ℝ) • glKG_T hβ (glKG_hd δ h0 hmono n).le R (mult_glCutZ R (2 + n))
          (Neck.m2 hβ R (2 + n)) (glN δ h0 hmono R ϑ jy n k Y) := by
  rw [glKG_Lop_v]
  have hdb : glKG_dbar δ h0 hmono n (Jm J₀) (fun l => glGlueW δ h0 hmono hβ R ϑ jx jy n l v0) k =
      glDbar δ h0 hmono n J₀ (glGlueW δ h0 hmono hβ R ϑ jx jy n) k v0 := by
    rw [glDbar_apply]; rfl
  rw [hdb, heq k]
  have hi : incl32L δ h0 hmono n (glGlueW δ h0 hmono hβ R ϑ jx jy n k v0) =
      mulHL _ (Neck.m1 hβ R (2 + n)) (incl32L δ h0 hmono n (glWP δ h0 hmono jx n k v0)) +
        mulHL _ (Neck.m2 hβ R (2 + n)) (incl32L δ h0 hmono n (glWN δ h0 hmono R ϑ jy n k v0)) := by
    simp only [glGlueW, add_apply, ContinuousLinearMap.comp_apply, map_add]
    rw [Neck.inclH_mulHL (by omega) le_rfl (Neck.m1 hβ R (3 + n)) (Neck.m1 hβ R (2 + n)),
      Neck.inclH_mulHL (by omega) le_rfl (Neck.m2 hβ R (3 + n)) (Neck.m2 hβ R (2 + n))]
  rw [hi]
  simp only [glHat, add_apply, ContinuousLinearMap.comp_apply, glKG_T,
    map_add, map_smul, smul_add, add_assoc]

/-- **The bound on `L v`** (`R ≥ 8`): `‖L v‖ ≤ K (e^{-δ_n R/2} ‖Y‖ + e^{-d(R/2 - 4)} ‖v₀‖)`. -/
theorem glKG_Lop_bound : ∃ K, 0 ≤ K ∧ ∀ R, 8 ≤ R → ∀ (ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n)
    (Y : (fibreBlocks A δ h0 hmono) n),
    (∀ k, mulHL (glCutZ R) (mult_glCutZ R (2 + n))
        (glDbar δ h0 hmono n J₀ (glGlueW δ h0 hmono hβ R ϑ jx jy n) k v0) =
      (2 : ℝ) • mulHL (glCutZ R) (mult_glCutZ R (2 + n)) (glHat δ h0 hmono hβ R ϑ jx jy n k Y)) →
    ‖Lop (2 + n) (Jm J₀) hβ (glKG_hd δ h0 hmono n).le (glKG_V δ h0 hmono hβ jx jy n R ϑ v0)‖ ≤
      K * (Real.exp (-(δ n * R / 2)) * ‖Y‖ +
        Real.exp (-(δ (n + 1) * (R / 2 - 4))) * ‖v0‖) := by
  have hn : 0 ≤ δ n := Neck.δ_nonneg δ h0 hmono n
  have hdl := (glKG_hd δ h0 hmono n).le
  have hnd : δ n ≤ δ (n + 1) := hmono.monotone (Nat.le_succ n)
  obtain ⟨K1, hK1, b1⟩ := Neck.glKG_rem hβ hdl hn (F := id) contDiff_id (2 + n)
  obtain ⟨K2, hK2, b2⟩ := Neck.glKG_rem hβ hdl hn (F := fun b => 1 - b)
    (contDiff_const.sub contDiff_id) (2 + n)
  obtain ⟨K3, hK3, b3⟩ := Neck.glKG_main hβ hdl hn hnd (F := id) contDiff_id (2 + n)
  obtain ⟨K4, hK4, b4⟩ := Neck.glKG_main hβ hdl hn hnd (F := fun b => 1 - b)
    (contDiff_const.sub contDiff_id) (2 + n)
  set NP := fun k : Fin (Module.finrank ℝ E) =>
    (incl32L δ h0 hmono n).comp (neckWL δ h0 hmono n (jx, k))
  set NN := fun k : Fin (Module.finrank ℝ E) =>
    (reflH 0 0).comp ((incl32L δ h0 hmono n).comp (neckWL δ h0 hmono n (jy, k)))
  set FP := fun k : Fin (Module.finrank ℝ E) => glP δ h0 hmono jx n k
  set FN := fun k : Fin (Module.finrank ℝ E) =>
    -((reflH (A.s0 jy) 0).comp (glFibNeck δ h0 hmono n (jy, k)))
  set M := ∑ k, (‖NP k‖ + ‖NN k‖ + ‖FP k‖ + ‖FN k‖)
  have hM : ∀ k, ‖NP k‖ + ‖NN k‖ + ‖FP k‖ + ‖FN k‖ ≤ M := fun k =>
    Finset.single_le_sum (f := fun k => ‖NP k‖ + ‖NN k‖ + ‖FP k‖ + ‖FN k‖)
      (fun _ _ => by positivity) (Finset.mem_univ k)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨(K1 + K2 + 2 * (K3 + K4)) * M, by positivity, fun R hR ϑ v0 Y heq => ?_⟩
  have e1 := (Real.exp_pos (-(δ n * R / 2))).le
  have e2 := (Real.exp_pos (-(δ (n + 1) * (R / 2 - 4)))).le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [glKG_Lop_split δ h0 hmono hβ jx jy n J₀ R ϑ v0 Y heq k]
  have hk := hM k
  -- the four pieces
  have t1 := (b1 R hR (mult_deriv_glCutZ R (2 + n)) (Neck.m1 hβ R (2 + n))).1 (NP k v0)
  have t2 := (b2 R hR (mult_deriv_glCutZ R (2 + n)) (Neck.m2 hβ R (2 + n))).2 ϑ (NN k v0)
  have t3 := (b3 R hR (mult_glCutZ R (2 + n)) (Neck.m1 hβ R (2 + n))).1 (FP k Y)
  have t4 := (b4 R hR (mult_glCutZ R (2 + n)) (Neck.m2 hβ R (2 + n))).2 ϑ (FN k Y)
  have q1 : incl32L δ h0 hmono n (glWP δ h0 hmono jx n k v0) = NP k v0 := rfl
  have q2 : incl32L δ h0 hmono n (glWN δ h0 hmono R ϑ jy n k v0) = shH R ϑ (NN k v0) :=
    glKG_incl32_reflH δ h0 hmono n R ϑ _
  have q3 : glP δ h0 hmono jx n k Y = FP k Y := rfl
  have q4 : glN δ h0 hmono R ϑ jy n k Y = shH R ϑ (FN k Y) := glN_eq_shH δ h0 hmono jy n R ϑ k Y
  rw [q1, q2, q3, q4]
  have n1 := (NP k).le_opNorm v0
  have n2 := (NN k).le_opNorm v0
  have n3 := (FP k).le_opNorm Y
  have n4 := (FN k).le_opNorm Y
  have hv := norm_nonneg v0
  have hY := norm_nonneg Y
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (norm_add_le _ _) le_rfl)) le_rfl) |>.trans ?_
  rw [norm_smul, norm_smul, Real.norm_two]
  have p1 := norm_nonneg (NP k)
  have p2 := norm_nonneg (NN k)
  have p3 := norm_nonneg (FP k)
  have p4 := norm_nonneg (FN k)
  have a1 : ‖NP k v0‖ ≤ M * ‖v0‖ := n1.trans (mul_le_mul_of_nonneg_right (by linarith) hv)
  have a2 : ‖NN k v0‖ ≤ M * ‖v0‖ := n2.trans (mul_le_mul_of_nonneg_right (by linarith) hv)
  have a3 : ‖FP k Y‖ ≤ M * ‖Y‖ := n3.trans (mul_le_mul_of_nonneg_right (by linarith) hY)
  have a4 : ‖FN k Y‖ ≤ M * ‖Y‖ := n4.trans (mul_le_mul_of_nonneg_right (by linarith) hY)
  have s1 := t1.trans (mul_le_mul_of_nonneg_left a1 (by positivity))
  have s2 := t2.trans (mul_le_mul_of_nonneg_left a2 (by positivity))
  have s3 := t3.trans (mul_le_mul_of_nonneg_left a3 (by positivity))
  have s4 := t4.trans (mul_le_mul_of_nonneg_left a4 (by positivity))
  have hEY : 0 ≤ Real.exp (-(δ n * R / 2)) * ‖Y‖ := by positivity
  have hEv : 0 ≤ Real.exp (-(δ (n + 1) * (R / 2 - 4))) * ‖v0‖ := by positivity
  nlinarith [mul_nonneg hM0 hEY, mul_nonneg hM0 hEv, mul_nonneg hK1 (mul_nonneg hM0 hEY),
    mul_nonneg hK2 (mul_nonneg hM0 hEY), mul_nonneg hK3 (mul_nonneg hM0 hEv),
    mul_nonneg hK4 (mul_nonneg hM0 hEv)]

/-- **`[v]_0 = c'`** (`R ≥ 8`). -/
theorem glKG_trT {R : ℝ} (hR : 8 ≤ R) (ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n) :
    trT (2 + n) (glKG_V δ h0 hmono hβ jx jy n R ϑ v0) =
      fun k => glC δ h0 hmono R ϑ jx jy n k v0 := by
  funext k
  rw [trT_apply, glKG_trH_v δ h0 hmono hβ R n _ hR]
  exact (glKG_trH_glue δ h0 hmono hβ R n _ _).trans (by
    simp only [glC, smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]; rfl)

/-- **A neck block of `K_a` centred at `R/2`** (`R ≥ 12`): for
`X = A(β_a) β_a' r⁺ + B(β_a) β_a' τr⁻ + c' C(β_a) β_a'` with `A + B + C = 0`,
`‖X(· + R/2)‖ ≤ C (‖v - ψ_d [v]_0‖ + ‖(c', ⊖_a(v₀)(· + R/2) - (1 - 2β)c')‖)`. -/
theorem glKG_blk {FA FB FC : ℝ → ℝ} (hFA : ContDiff ℝ ∞ FA) (hFB : ContDiff ℝ ∞ FB)
    (hFC : ContDiff ℝ ∞ FC) (hABC : ∀ b, FA b + FB b + FC b = 0) :
    ∃ C, 0 ≤ C ∧ ∀ R, 12 ≤ R → ∀ (ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n) k,
      ‖shH (-(R / 2)) 0 (glKG_iota δ h0 hmono n
          (glMulW δ h0 hmono hβ R n FA hFA (glWP δ h0 hmono jx n k v0) +
            glMulW δ h0 hmono hβ R n FB hFB (glWN δ h0 hmono R ϑ jy n k v0) +
            glC δ h0 hmono R ϑ jx jy n k v0 • glTestW δ h0 hmono hβ R n FC hFC))‖ ≤
        C * (‖glKG_V δ h0 hmono hβ jx jy n R ϑ v0 - psiL (2 + n) hβ (glKG_hd δ h0 hmono n)
            (trT (2 + n) (glKG_V δ h0 hmono hβ jx jy n R ϑ v0))‖ +
          ‖glKEAntiX δ h0 hmono hβ R ϑ jx jy n v0‖) := by
  have hn : 0 ≤ δ n := Neck.δ_nonneg δ h0 hmono n
  have hd := glKG_hd δ h0 hmono n
  set Mμ : H (2 + n) zle →L[ℝ] H (2 + n) hn := mulHW (hδ := zle) (hδ' := hn)
    (glKG_mu β (δ (n + 1)) FA FB) (mult_glKG_mu hβ hFA hFB (δ (n + 1)) (2 + n))
    (hasCompactSupport_glKG_mu hβ hFA hFB (δ (n + 1)))
  set L0 : H (2 + n + 1) zle →L[ℝ] H (2 + n) zle := lowH (2 + n) zle
  set M2 : H (2 + n) hn →L[ℝ] H (2 + n) hn :=
    mulHL (glKG_c2 β FA FB) (mult_glKG_c2 hβ hFA hFB (2 + n))
  set L1 : H (2 + n + 1) hn →L[ℝ] H (2 + n) hn := lowH (2 + n) hn
  set t3 : H (2 + n) hn := toH (2 + n) hn (isTest_glKG_c3 hβ hFA hFB)
  refine ⟨‖Mμ‖ * ‖L0‖ + ‖M2‖ * ‖L1‖ + ‖t3‖, by positivity, fun R hR ϑ v0 k => ?_⟩
  rw [glKG_decomp δ h0 hmono hβ R n hd hFA hFB hFC hABC hR]
  set V := glKG_V δ h0 hmono hβ jx jy n R ϑ v0
  set W := V - psiL (2 + n) hβ hd (trT (2 + n) V)
  set X := glKEAntiX δ h0 hmono hβ R ϑ jx jy n v0
  have hZ : glKG_v δ h0 hmono hβ R n hd
        (mulHL _ (Neck.m1 hβ R (3 + n)) (glWP δ h0 hmono jx n k v0) +
          mulHL _ (Neck.m2 hβ R (3 + n)) (glWN δ h0 hmono R ϑ jy n k v0)) -
      glC δ h0 hmono R ϑ jx jy n k v0 • negPsiH (2 + n + 1) hβ hd = W k := by
    simp only [W, Pi.sub_apply, psiL_apply]
    rw [glKG_trT δ h0 hmono hβ jx jy n (by linarith) ϑ v0]
    rfl
  have hW : glKECast δ h0 hmono n (shH (-(R / 2)) 0
      (mulHL _ (Neck.m5 hβ R (3 + n)) (glWP δ h0 hmono jx n k v0) +
        mulHL _ (Neck.m1 hβ R (3 + n)) (glWN δ h0 hmono R ϑ jy n k v0))) = X.2 k := rfl
  have hc : glC δ h0 hmono R ϑ jx jy n k v0 = X.1 k := rfl
  rw [hZ, hW, hc]
  have w1 : ‖W k‖ ≤ ‖W‖ := norm_le_pi_norm W k
  have w2 : ‖X.2 k‖ ≤ ‖X‖ := (norm_le_pi_norm X.2 k).trans (norm_snd_le X)
  have w3 : ‖X.1 k‖ ≤ ‖X‖ := (norm_le_pi_norm X.1 k).trans (norm_fst_le X)
  have o1 : ‖Mμ (L0 (W k))‖ ≤ ‖Mμ‖ * ‖L0‖ * ‖W‖ :=
    (Mμ.le_opNorm _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((L0.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left w1 (norm_nonneg _))) (norm_nonneg _))
  have o2 : ‖M2 (L1 (X.2 k))‖ ≤ ‖M2‖ * ‖L1‖ * ‖X‖ :=
    (M2.le_opNorm _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((L1.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left w2 (norm_nonneg _))) (norm_nonneg _))
  have o3 : ‖X.1 k • t3‖ ≤ ‖t3‖ * ‖X‖ := by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left w3 (norm_nonneg _)
  have h1 : ‖Mμ (L0 (W k)) + (M2 (L1 (X.2 k)) + X.1 k • t3)‖ ≤
      ‖Mμ‖ * ‖L0‖ * ‖W‖ + (‖M2‖ * ‖L1‖ * ‖X‖ + ‖t3‖ * ‖X‖) :=
    (norm_add_le _ _).trans (add_le_add o1 ((norm_add_le _ _).trans (add_le_add o2 o3)))
  refine h1.trans ?_
  have := norm_nonneg W
  have := norm_nonneg X
  have : 0 ≤ ‖Mμ‖ * ‖L0‖ := by positivity
  have : 0 ≤ ‖M2‖ * ‖L1‖ := by positivity
  nlinarith [norm_nonneg t3]

/-- **The `+` block `½ ξ⁺` of `K_a`, centred at `R/2`.** -/
theorem glKG_blkP : ∃ C, 0 ≤ C ∧ ∀ R, 12 ≤ R → ∀ (ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n) k,
      ‖shH (-(R / 2)) 0 (glKG_iota δ h0 hmono n (glKP δ h0 hmono hβ R ϑ jx jy n k v0))‖ ≤
        C * (‖glKG_V δ h0 hmono hβ jx jy n R ϑ v0 - psiL (2 + n) hβ (glKG_hd δ h0 hmono n)
            (trT (2 + n) (glKG_V δ h0 hmono hβ jx jy n R ϑ v0))‖ +
          ‖glKEAntiX δ h0 hmono hβ R ϑ jx jy n v0‖) := by
  obtain ⟨C, hC, hb⟩ := glKG_blk δ h0 hmono hβ jx jy n Neck.contDiff_kG1 Neck.contDiff_kG2
    Neck.contDiff_F4 (fun b => by simp only [Neck.kG1, Neck.kG2]; ring)
  exact ⟨C, hC, fun R hR ϑ v0 k => hb R hR ϑ v0 k⟩

/-- **The `τ(·)⁻` block `½ τξ⁻` of `K_a`, centred at `R/2`.** -/
theorem glKG_blkN : ∃ C, 0 ≤ C ∧ ∀ R, 12 ≤ R → ∀ (ϑ : ℝ) (v0 : (blocks A δ h0 hmono) n) k,
      ‖shH (-(R / 2)) 0 (glKG_iota δ h0 hmono n (glKN δ h0 hmono hβ R ϑ jx jy n k v0))‖ ≤
        C * (‖glKG_V δ h0 hmono hβ jx jy n R ϑ v0 - psiL (2 + n) hβ (glKG_hd δ h0 hmono n)
            (trT (2 + n) (glKG_V δ h0 hmono hβ jx jy n R ϑ v0))‖ +
          ‖glKEAntiX δ h0 hmono hβ R ϑ jx jy n v0‖) := by
  obtain ⟨C, hC, hb⟩ := glKG_blk δ h0 hmono hβ jx jy n Neck.contDiff_kG4 Neck.contDiff_kG1
    Neck.contDiff_kG6 (fun b => by simp only [Neck.kG4, Neck.kG1, Neck.kG6]; ring)
  exact ⟨C, hC, fun R hR ϑ v0 k => hb R hR ϑ v0 k⟩

end Blk

end GWMemoir
