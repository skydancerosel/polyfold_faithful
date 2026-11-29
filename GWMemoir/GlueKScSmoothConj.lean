import GWMemoir.GlueKScSmoothLoc
import GWMemoir.GlueEquationsLeibniz
import GWMemoir.ScSmoothHatTwoShift

/-!
# The pieces of `K_a` as conjugates by the shifts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116).

The term `K_a` of `GWMemoir.GlueFilledK` depends on `a` through `R = R(a)` and `ϑ = ϑ(a)`.  Every
piece is a fixed operator conjugated by shifts:
* `mulHW_kq_conj`: multiplication by `F(β_a)β_a'` is `τ_{R/2} ∘ (F(β_0)β_0' ·) ∘ τ_{-R/2}`;
* `reflH_eq_shH`: `u(R - s, ϑ - t) = τ_{R,ϑ}(u(-s, -t))`;
* `toH_kq_shift`: `F(β_a)β_a' = τ_{R/2}(F(β_0)β_0')`;
* `trH_shift`: `[u]_σ = [τ_{-σ} u]_0`.
Hence `glKP_conj`, `glKN_conj`: on the node pair, `K_a` is a sum of terms
`τ_{α(R,ϑ)} ∘ P ∘ τ_{γ(R,ϑ)}` with `P` independent of `a`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff ENNReal Manifold InnerProductSpace

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The cut-off functions under the shift -/

section Shift

variable {β : ℝ → ℝ}

lemma βa_shift (β : ℝ → ℝ) (R s : ℝ) : βa β R s = βa β 0 (s - R / 2) := by
  simp only [βa, zero_div, sub_zero]

lemma dβa_shift (R s : ℝ) : dβa β R s = dβa β 0 (s - R / 2) := by
  have e : βa β R = fun s => βa β 0 (s - R / 2) := funext (βa_shift β R)
  simp only [dβa, e]
  exact deriv_comp_sub_const (f := βa β 0) (a := R / 2) (x := s)

lemma kq_shift (R : ℝ) (F : ℝ → ℝ) (s : ℝ) : kq β R F s = kq β 0 F (s - R / 2) := by
  simp only [kq, ← βa_shift β R s, ← dβa_shift R s]

end Shift

/-! ## 2. Conjugation identities -/

section Conj

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {m : ℕ} {d d' : ℝ}
  {hd : 0 ≤ d} {hd' : 0 ≤ d'}

include hβ hF in
/-- **Multiplication by `F(β_a)β_a'` is a conjugate by `τ_{R/2}`** (with a change of weight). -/
theorem mulHW_kq_conj (R : ℝ) (u : H m hd) :
    mulHW (hδ := hd) (hδ' := hd') (kq β R F) (mult_kq hβ hF m) (hasCompactSupport_kq hβ) u =
      shH (R / 2) 0 (mulHW (hδ := hd) (hδ' := hd') (kq β 0 F) (mult_kq hβ hF m)
        (hasCompactSupport_kq hβ) (shH (-(R / 2)) (-0) u)) := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_shT (R / 2) 0).quasiMeasurePreserving
  filter_upwards [coeFn_mulχ (kq β R F) (mult_kq hβ hF m) (valCLM m hd u),
    val_shH (R / 2) 0 (mulHW (hδ := hd) (hδ' := hd') (kq β 0 F) (mult_kq hβ hF m)
      (hasCompactSupport_kq hβ) (shH (-(R / 2)) (-0) u)),
    hq.ae_eq_comp (coeFn_mulχ (kq β 0 F) (mult_kq hβ hF m)
      (valCLM m hd (shH (-(R / 2)) (-0) u))),
    hq.ae_eq_comp (val_shH (-(R / 2)) (-0) u), ae_snd_mem] with x h1 h2 h3 h4 h5
  simp only [Function.comp] at h3 h4
  rw [val_mulHW] at h2 ⊢
  rw [h1, h2]
  change _ = (mulχ (kq β 0 F) (mult_kq hβ hF m) (valCLM m hd (shH (-(R / 2)) (-0) u)) :
    ℝ × ℝ → ℝ) (shT (R / 2) 0 x)
  rw [h3, h4, shT_shT h5, kq_shift R F x.1]
  rfl

/-- `u(R - s, ϑ - t) = τ_{R,ϑ}(u(-s, -t))`. -/
lemma reflH_eq_shH (R ϑ : ℝ) (u : H m hd) : reflH R ϑ u = shH R ϑ (reflH 0 0 u) := by
  rw [shH_comp_reflH, zero_add, zero_add]

/-- `reflH` depends on the twist only modulo `1`. -/
lemma reflH_int (R ϑ : ℝ) (j : ℤ) (u : H m hd) : reflH R (ϑ + j) u = reflH R ϑ u := by
  rw [reflH_eq_shH R (ϑ + j), reflH_eq_shH R ϑ, shH_int]

lemma reflH_int_clm (R ϑ : ℝ) (j : ℤ) :
    (reflH R (ϑ + j) : H m hd →L[ℝ] H m hd) = reflH R ϑ :=
  ContinuousLinearMap.ext fun u => reflH_int R ϑ j u

include hβ hF in
/-- **`F(β_a)β_a' = τ_{R/2}(F(β_0)β_0')`.** -/
theorem toH_kq_shift (R : ℝ) :
    toH m hd (isTest_kq (R := R) hβ hF) = shH (R / 2) 0 (toH m hd (isTest_kq (R := 0) hβ hF)) := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_shT (R / 2) 0).quasiMeasurePreserving
  filter_upwards [val_toH (m := m) (hδ := hd) (isTest_kq (R := R) hβ hF),
    val_shH (R / 2) 0 (toH m hd (isTest_kq (R := 0) hβ hF)),
    hq.ae_eq_comp (val_toH (m := m) (hδ := hd) (isTest_kq (R := 0) hβ hF))] with x h1 h2 h3
  simp only [Function.comp] at h3
  rw [h1, h2, h3, kq_shift R F x.1]
  rfl

/-- The `L²` pairing under a shift. -/
lemma pairing_shLp {φ ψ : ℝ × ℝ → ℝ} (hφ : MemLp φ 2 cyl) (hψ : MemLp ψ 2 cyl) (c θ : ℝ)
    (h : ∀ x, ψ x = φ (shT (-c) (-θ) x)) (g : Lp ℝ 2 cyl) :
    pairing φ hφ (shLp c θ g) = pairing ψ hψ g := by
  have hq := (measurePreserving_shT (-c) (-θ)).quasiMeasurePreserving
  have e : shLp (-c) (-θ) (hφ.toLp φ) = hψ.toLp ψ := by
    apply Lp.ext
    filter_upwards [coeFn_shLp (-c) (-θ) (hφ.toLp φ), hψ.coeFn_toLp,
      hq.ae_eq_comp hφ.coeFn_toLp] with x h1 h2 h3
    simp only [Function.comp] at h3
    rw [h1, h2, h3, h]
  simp only [pairing, innerSL_apply_apply]
  rw [← e]
  conv_rhs => rw [← shLp_shLp c θ g]
  let L : Lp ℝ 2 cyl →ₗᵢ[ℝ] Lp ℝ 2 cyl :=
    Lp.compMeasurePreservingₗᵢ ℝ (shT (-c) (-θ)) (measurePreserving_shT (-c) (-θ))
  exact (L.inner_map_map _ _).symm

/-- The derivatives commute with the shifts. -/
lemma dvCLM_shH (p : CylinderSobolev.idx m) (c θ : ℝ) (u : H m hd) :
    dvCLM m hd p (shH c θ u) = shLp c θ (dvCLM m hd p u) := by
  apply Lp.ext
  have hq := (measurePreserving_shT c θ).quasiMeasurePreserving
  filter_upwards [coeFn_dvCLM p (shH c θ u), dv_shH c θ u p, coeFn_shLp c θ (dvCLM m hd p u),
    hq.ae_eq_comp (coeFn_dvCLM p u)] with x h1 h2 h3 h4
  simp only [Function.comp] at h4
  rw [h1, h2, h3, h4]

lemma trK_shift (σ : ℝ) (f : ℝ → ℝ) (x : ℝ × ℝ) :
    trK σ (fun s => f (s - σ)) x = trK 0 (fun s => f (s - 0)) (shT (-(-σ)) (-(-0)) x) := by
  simp only [trK, shT, neg_neg, Set.indicator_apply, Set.mem_Icc, sub_zero, zero_sub]
  by_cases h : σ - 1 ≤ x.1 ∧ x.1 ≤ σ
  · rw [if_pos h, if_pos ⟨by linarith [h.1], by linarith [h.2]⟩]
  · rw [if_neg h, if_neg fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩]

/-- **`[u]_σ = [τ_{-σ} u]_0`.** -/
theorem trH_shift (hm : 1 ≤ m) (σ : ℝ) (u : H m hd) :
    trH hm σ u = trH hm 0 (shH (-σ) (-0) u) := by
  simp only [trH, add_apply, ContinuousLinearMap.comp_apply, dvCLM_shH]
  rw [valCLM_shH]
  congr 1
  · exact (pairing_shLp _ _ _ _ (trK_shift σ trCut) _).symm
  · exact (pairing_shLp _ _ _ _ (trK_shift σ (deriv trCut)) _).symm

end Conj

end GWMemoir.Neck

/-! ## 3. `K_a` on the node pair -/

namespace GWMemoir

open Neck (βa F3 F4 IsCutoff shH reflH mulHL trH kq)

section Kernel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)
  (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n)

/-- Multiplication by `F(β_0)β_0'`, `H^{3+n,δ_n} → H^{3+n,δ_{n+1}}`. -/
abbrev glMulW0 (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  glMulW δ h0 hmono hβ 0 n F hF

/-- `F(β_0)β_0'` in `H^{3+n,δ_{n+1}}`. -/
abbrev glTestW0 (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  glTestW δ h0 hmono hβ 0 n F hF

/-- `τ_{-R/2} r⁺`. -/
abbrev glSP : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  shH (-(R / 2)) (-0) (neckWL δ h0 hmono n (jx, k) v)

/-- `τ_{-R/2} τr⁻ = τ_{R/2,ϑ}(r⁻(-s,-t))`. -/
abbrev glSN : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  shH (R / 2) ϑ (reflH 0 0 (neckWL δ h0 hmono n (jy, k) v))

lemma shH_glWN : shH (-(R / 2)) (-0) (glWN δ h0 hmono R ϑ jy n k v) = glSN δ h0 hmono R ϑ jy n k v := by
  simp only [glWN, ContinuousLinearMap.comp_apply, glSN]
  rw [Neck.shH_comp_reflH, Neck.shH_comp_reflH]
  congr 1 <;> ring

/-- `c' = ½([τ_{-R/2} r⁺]_0 + [τ_{-R/2} τr⁻]_0)`. -/
abbrev glC0 : ℝ :=
  (1 / 2 : ℝ) * (trH (Neck.hm3 n) 0 (glSP δ h0 hmono R jx n k v) +
    trH (Neck.hm3 n) 0 (glSN δ h0 hmono R ϑ jy n k v))

lemma glC_conj : glC δ h0 hmono R ϑ jx jy n k v = glC0 δ h0 hmono R ϑ jx jy n k v := by
  simp only [glC, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, glC0]
  rw [Neck.trH_shift (Neck.hm3 n) (R / 2), Neck.trH_shift (Neck.hm3 n) (R / 2), shH_glWN]
  rfl

/-- **The `+` component of `K_a` as a sum of conjugates.** -/
theorem glKP_conj : glKP δ h0 hmono hβ R ϑ jx jy n k v =
    shH (R / 2) 0 (glMulW0 δ h0 hmono hβ n Neck.kG1 Neck.contDiff_kG1 (glSP δ h0 hmono R jx n k v)) +
    shH (R / 2) 0 (glMulW0 δ h0 hmono hβ n Neck.kG2 Neck.contDiff_kG2
      (glSN δ h0 hmono R ϑ jy n k v)) +
    glC0 δ h0 hmono R ϑ jx jy n k v •
      shH (R / 2) 0 (glTestW0 δ h0 hmono hβ n F4 Neck.contDiff_F4) := by
  simp only [glKP, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, glC_conj]
  rw [glMulW, glMulW, Neck.mulHW_kq_conj hβ Neck.contDiff_kG1 R,
    Neck.mulHW_kq_conj hβ Neck.contDiff_kG2 R, shH_glWN, glTestW,
    Neck.toH_kq_shift hβ Neck.contDiff_F4 R]
  rfl

/-- **The `τ(·)⁻` component of `K_a` as a sum of conjugates.** -/
theorem glKN_conj : glKN δ h0 hmono hβ R ϑ jx jy n k v =
    shH (R / 2) 0 (glMulW0 δ h0 hmono hβ n Neck.kG4 Neck.contDiff_kG4 (glSP δ h0 hmono R jx n k v)) +
    shH (R / 2) 0 (glMulW0 δ h0 hmono hβ n Neck.kG1 Neck.contDiff_kG1
      (glSN δ h0 hmono R ϑ jy n k v)) +
    glC0 δ h0 hmono R ϑ jx jy n k v •
      shH (R / 2) 0 (glTestW0 δ h0 hmono hβ n Neck.kG6 Neck.contDiff_kG6) := by
  simp only [glKN, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, glC_conj]
  rw [glMulW, glMulW, Neck.mulHW_kq_conj hβ Neck.contDiff_kG4 R,
    Neck.mulHW_kq_conj hβ Neck.contDiff_kG1 R, shH_glWN, glTestW,
    Neck.toH_kq_shift hβ Neck.contDiff_kG6 R]
  rfl

/-- `K_a` depends on the twist only modulo `1`. -/
theorem glKL_int (j : ℤ) :
    glKL δ h0 hmono hβ R (ϑ + j) jx jy n = glKL δ h0 hmono hβ R ϑ jx jy n := by
  simp only [glKL, glKBlk, glKP, glKN, glC, glWN, Neck.reflH_int_clm]
  rfl

end Kernel

end GWMemoir
