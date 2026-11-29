import GWMemoir.GlueKGluedAlg

/-!
# The function `v` of Proposition 4.16 attached to the gluing

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.16 (p. 110)
and the proof of Proposition 5.5 (pp. 152–160).

For a tuple `w` in `H^{3+n,δ_n}` let `v_k = ψ_d · ι((glCutZ · w_k)(· + R/2))` (`glKG_v`).

* `glKG_Lop_v`: `L v = ψ_d (∂_s + J ∂_t)` of the translate, and by the Leibniz rule
  `(∂_s + J∂_t)(glCutZ · w) = glCutZ' w + glCutZ (∂_s + J ∂_t) w`.
* `glKG_trT_v`: `[v_k]_0 = [w_k]_{R/2}`, since `ψ_d(0) = 1` and `glCutZ = 1` near `R/2`.
* `glKG_trH_glue`: for the gluing `w = β_a r⁺ + (1 - β_a) τr⁻`,
  `[w]_{R/2} = ½([r⁺]_{R/2} + [τr⁻]_{R/2}) = c'`, because `β(0) = ½`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.NeckNeg

noncomputable section

namespace GWMemoir

open Neck (βa IsCutoff shH reflH mulHL trH kq dβa glCutZ mult_glCutZ glCutZ_one
  mult_deriv_glCutZ)

section V

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R : ℝ) (n : ℕ) {d : ℝ} (hd : 0 < d) {N : ℕ}
  (J : Fin N → Fin N → ℝ)

/-- `(∂_s + J ∂_t) w`, coordinate `k`, on a tuple in `H^{3+n,δ_n}`. -/
def glKG_dbar (w : Fin N → H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) (k : Fin N) :
    H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  dHL δ h0 hmono n 0 (w k) + ∑ l, J k l • dHL δ h0 hmono n 1 (w l)

/-- **`L v` through the Leibniz rule**: `L v_k = ψ_d ι((glCutZ' w_k + glCutZ (∂_s + J∂_t) w_k)
(· + R/2))`. -/
theorem glKG_Lop_v (w : Fin N → H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) (k : Fin N) :
    Lop (2 + n) J hβ hd.le (fun l => glKG_v δ h0 hmono hβ R n hd (w l)) k =
      mulHL (negPsi d β) (mult_negPsi hβ hd.le (2 + n))
        (inclH zle (Neck.δ_nonneg δ h0 hmono n) le_rfl (Neck.δ_nonneg δ h0 hmono n)
          (shH (-(R / 2)) 0
            (mulHL (deriv (glCutZ R)) (mult_deriv_glCutZ R (2 + n)) (incl32L δ h0 hmono n (w k)) +
              mulHL (glCutZ R) (mult_glCutZ R (2 + n)) (glKG_dbar δ h0 hmono n J w k)))) := by
  have hn : 0 ≤ δ n := Neck.δ_nonneg δ h0 hmono n
  simp only [glKG_v]
  rw [Lop_conj hβ hd]
  congr 1
  set u : Fin N → H (2 + n + 1) zle := fun l => inclH zle hn (by omega) hn
    (shH (-(R / 2)) 0 (mulHL (glCutZ R) (mult_glCutZ R (3 + n)) (w l)))
  have hZ : mulHL (deriv (glCutZ R)) (mult_deriv_glCutZ R (2 + n)) (incl32L δ h0 hmono n (w k)) +
      mulHL (glCutZ R) (mult_glCutZ R (2 + n)) (glKG_dbar δ h0 hmono n J w k) =
      dHL δ h0 hmono n 0 (mulHL (glCutZ R) (mult_glCutZ R (3 + n)) (w k)) +
        ∑ l, J k l • dHL δ h0 hmono n 1 (mulHL (glCutZ R) (mult_glCutZ R (3 + n)) (w l)) := by
    rw [dHL_s_mulHL δ h0 hmono n rfl (mult_glCutZ R (3 + n)) (mult_glCutZ R (2 + n))
      (mult_deriv_glCutZ R (2 + n))]
    simp only [dHL_t_mulHL δ h0 hmono n (mult_glCutZ R (3 + n)) (mult_glCutZ R (2 + n)),
      glKG_dbar, map_add, map_sum, map_smul]
    abel
  rw [hZ]
  apply valCLM_injective
  rw [valCLM_inclH]
  have e0 : ∀ l, valCLM (2 + n) zle (dsH (2 + n) zle (u l)) =
      valCLM (2 + n) hn (shH (-(R / 2)) 0
        (dHL δ h0 hmono n 0 (mulHL (glCutZ R) (mult_glCutZ R (3 + n)) (w l)))) := fun l => by
    rw [shH_dHL]
    exact val_dsH_eq _ _ rfl
  have e1 : ∀ l, valCLM (2 + n) zle (dtH (2 + n) zle (u l)) =
      valCLM (2 + n) hn (shH (-(R / 2)) 0
        (dHL δ h0 hmono n 1 (mulHL (glCutZ R) (mult_glCutZ R (3 + n)) (w l)))) := fun l => by
    rw [shH_dHL]
    exact val_dtH_eq _ _ rfl
  simp only [crOpW, map_add, map_sum, map_smul, e0, e1]

/-- **The circle average of `v` at `0`**: `[v]_0 = [w]_{R/2}` for `R ≥ 8`. -/
theorem glKG_trH_v (hR : 8 ≤ R) (w : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    trH (Nat.le_add_left 1 (2 + n)) 0 (glKG_v δ h0 hmono hβ R n hd w) =
      trH (Neck.hm3 n) (R / 2) w := by
  have hn : 0 ≤ δ n := Neck.δ_nonneg δ h0 hmono n
  rw [glKG_v, Neck.trH_mulHL, negPsi_zero, one_mul]
  rw [Neck.trH_eq_of_val (u' := shH (-(R / 2)) 0 (mulHL (glCutZ R) (mult_glCutZ R (3 + n)) w))
    (Nat.le_add_left 1 (2 + n)) (Neck.hm3 n) 0 rfl]
  rw [Neck.trH_shH, Neck.trH_mulHL, zero_sub, neg_neg, glCutZ_one (by linarith) (by linarith),
    one_mul]

/-- **The circle average of the gluing at `R/2`**: `[β_a r⁺ + (1 - β_a) τr⁻]_{R/2} =
½([r⁺]_{R/2} + [τr⁻]_{R/2})`, since `β(0) = ½`. -/
theorem glKG_trH_glue (rP rN : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    trH (Neck.hm3 n) (R / 2)
        (mulHL _ (Neck.m1 hβ R (3 + n)) rP + mulHL _ (Neck.m2 hβ R (3 + n)) rN) =
      (1 / 2 : ℝ) * (trH (Neck.hm3 n) (R / 2) rP + trH (Neck.hm3 n) (R / 2) rN) := by
  have hb : βa β R (R / 2) = 1 / 2 := by
    have := hβ.symm 0
    simp only [neg_zero] at this
    simp only [βa, sub_self]
    linarith
  rw [map_add, Neck.trH_mulHL, Neck.trH_mulHL, hb]
  ring

end V

end GWMemoir
