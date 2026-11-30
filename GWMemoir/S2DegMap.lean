import GWMemoir.S2FrPsi

/-!
# The centre `u_d(z) = z^d` on `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Theorem 4.6 (p. 101), on `sphere3`, `Q = S²`, `J = jStd`.  In the holomorphic chart
`σ = holChart 1` (missing `e₂`) the map `u_d` is `z ↦ z^d`, and `u_d(e₂) = e₂`.

* `powS d`: the map; `powS_sig`, `powS_tau`: it reads `z ↦ z^d` in `σ` and in `τ = holChart (-1)`
  (for `d ≥ 1`);
* `chart_holo`: a map of `S²` reading a holomorphic `p : ℂ → ℂ` in two holomorphic charts near a
  point is smooth there and `jStd`-holomorphic there;
* **`contMDiff_powS`**, **`powS_holo`**: `u_d` is `C^∞` and `jStd`-holomorphic for `d ≥ 1`;
* **`dbar_powS`**, **`s2Fu_powS_zero`**: `∂̄ u_d = 0`, so the section `f_{u_d}` vanishes at `0`;
* **`projK_powS`**: `P_{2d}(y) = P₂(u_d(y))`, so `ker P_{2d} = u_d^* ker P₂ ≅ u_d^*TS²`;
* `degPsi`, `degPsiInv`: `Ψ_d(y) = Ψ(u_d y) : T_{u_d y}S² → ker P_{2d}(y)` and its inverse, with
  **`projK_degPsi`**, `degPsiInv_degPsi`, `degPsi_degPsiInv`, **`degPsi_j`** (`Ψ_d j = i Ψ_d`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

namespace S2Deg

/-! ## 1. The map -/

variable (d : ℕ)

/-- **`u_d`**: `z ↦ z^d` in the chart `σ`, and `e₂ ↦ e₂`. -/
def powS (y : S2) : S2 := if y = pt 2 then pt 2 else sig.symm (sig y ^ d)

lemma powS_pt2 : powS d (pt 2) = pt 2 := by rw [powS, if_pos rfl]

lemma powS_sig {y : S2} (hy : y ∈ sig.source) : powS d y = sig.symm (sig y ^ d) := by
  rw [powS, if_neg ((mem_sig_source_iff y).1 hy)]

lemma powS_ne_pt2 {y : S2} (hy : y ≠ pt 2) : powS d y ≠ pt 2 := by
  rw [powS, if_neg hy]
  exact (mem_sig_source_iff _).1 (sig_symm_mem _)

lemma sig_powS {y : S2} (hy : y ≠ pt 2) : sig (powS d y) = sig y ^ d := by
  rw [powS, if_neg hy, sig_sig_symm]

/-- `σ(y) ≠ 0` on the source of `τ`, off `e₂`. -/
lemma sig_ne_zero {y : S2} (hy : y ∈ tauC.source) (hy2 : y ≠ pt 2) : sig y ≠ 0 := by
  rw [sig_eq_tauC_inv hy hy2]; exact inv_ne_zero (tauC_ne_zero hy hy2)

variable {d}

lemma powS_tau (hd : d ≠ 0) {y : S2} (hy : y ∈ tauC.source) :
    powS d y = tauC.symm (tauC y ^ d) := by
  by_cases hy2 : y = pt 2
  · subst hy2
    rw [powS_pt2, tauC_pt2, zero_pow hd, holChart_neg_symm_zero]
  · have hs : y ∈ sig.source := (mem_sig_source_iff y).2 hy2
    have h0 : tauC y ≠ 0 := tauC_ne_zero hy hy2
    rw [powS_sig d hs, sig_eq_tauC_inv hy hy2, inv_pow, tau_neg_eq (pow_ne_zero _ h0)]

/-! ## 2. Maps read by holomorphic functions in holomorphic charts -/

/-- **A map reading a holomorphic function in two holomorphic charts** is smooth and
`jStd`-holomorphic at the point. -/
theorem chart_holo {f : S2 → S2} {p : ℂ → ℂ} (hp : Differentiable ℂ p) {s s' : ℝ}
    (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) {y : S2} (hy : y ∈ (holChart s hs).source)
    (hf : ∀ x ∈ (holChart s hs).source, f x = (holChart s' hs').symm (p (holChart s hs x))) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f y ∧
      ∀ v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y (jStdMap y v) =
        jStdMap (f y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y v) := by
  set g : S2 → S2 := (holChart s' hs').symm ∘ p ∘ holChart s hs
  have hev : f =ᶠ[𝓝 y] g := by
    filter_upwards [(holChart s hs).open_source.mem_nhds hy] with x hx
    exact hf x hx
  have hpc : ContDiff ℝ ∞ p := contDiff_of_differentiable hp
  have hσ := contMDiffAt_holChart s hs hy
  have hpm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p (holChart s hs y) := hpc.contMDiff _
  have hτ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (holChart s' hs').symm (p (holChart s hs y)) :=
    contMDiff_holChart_symm s' hs' _
  have hg : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g y := hτ.comp y (hpm.comp y hσ)
  refine ⟨hg.congr_of_eventuallyEq hev, fun v => ?_⟩
  have hfy : f y = g y := hf y hy
  rw [hev.mfderiv_eq, hfy]
  have hσd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (holChart s hs) y := hσ.mdifferentiableAt (by simp)
  have hpd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (holChart s hs y) :=
    hpm.mdifferentiableAt (by simp)
  have hτd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (holChart s' hs').symm (p (holChart s hs y)) :=
    hτ.mdifferentiableAt (by simp)
  have hD : ∀ w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y w =
      DtauS s' hs' (p (holChart s hs y)) (fderiv ℝ p (holChart s hs y) (DsigS s hs y w)) := by
    intro w
    have h1 := mfderiv_comp y hτd (hpd.comp y hσd)
    have h2 := mfderiv_comp y hpd hσd
    rw [mfderiv_eq_fderiv] at h2
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((holChart s' hs').symm ∘ (p ∘ holChart s hs)) y w = _
    rw [h1, h2]
    rfl
  have hC : ∀ c : ℂ, fderiv ℝ p (holChart s hs y) (Complex.I * c) =
      Complex.I * fderiv ℝ p (holChart s hs y) c := by
    intro c
    rw [((hp _).hasFDerivAt.restrictScalars ℝ).fderiv]
    change fderiv ℂ p _ (Complex.I • c) = Complex.I • fderiv ℂ p _ c
    exact map_smul _ _ _
  erw [hD, hD, DsigS_j s hs y hy, hC, DtauS_I]
  rfl

variable (d)

/-- **`u_d` is `C^∞` and `jStd`-holomorphic at every point** (`d ≥ 1`). -/
theorem powS_smooth_holo (hd : d ≠ 0) (y : S2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (powS d) y ∧
      ∀ v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (powS d) y (jStdMap y v) =
        jStdMap (powS d y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (powS d) y v) := by
  by_cases hy2 : y = pt 2
  · have hy : y ∈ tauC.source := hy2 ▸ pt2_mem_tauC
    exact chart_holo (differentiable_pow d) _ _ hy fun x hx => powS_tau hd hx
  · exact chart_holo (differentiable_pow d) (by norm_num : (1 : ℝ) ^ 2 = 1) _
      ((mem_sig_source_iff y).2 hy2) fun x hx => powS_sig d hx

/-- **`u_d` is `C^∞`.** -/
theorem contMDiff_powS (hd : d ≠ 0) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (powS d) :=
  fun y => (powS_smooth_holo d hd y).1

/-- **`u_d` is `jStd`-holomorphic**: `du_d ∘ j = j ∘ du_d`. -/
theorem powS_holo (hd : d ≠ 0) (y : S2) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (powS d) y (jStdMap y v) =
      jStdMap (powS d y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (powS d) y v) :=
  (powS_smooth_holo d hd y).2 v

/-- **`∂̄ u_d = 0`.** -/
theorem dbar_powS (hd : d ≠ 0) : sphere3.dbar jStd (powS d) = 0 := by
  funext y
  have hT : (sphere3.Tu (powS d) y).comp (jStdMap y) =
      (jStdMap (powS d y)).comp (sphere3.Tu (powS d) y) :=
    ContinuousLinearMap.ext fun v => powS_holo d hd y v
  simp only [NodalSurface.dbar, Pi.zero_apply]
  change (1 / 2 : ℝ) • (sphere3.Tu (powS d) y +
    (jStdMap (powS d y)).comp ((sphere3.Tu (powS d) y).comp (jStdMap y))) = 0
  rw [hT, ← ContinuousLinearMap.comp_assoc, jStdMap_sq, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.id_comp, add_neg_cancel, smul_zero]

/-- **The section at `u_d` vanishes at `0`**: `f_{u_d}(0) = ∂̄ u_d = 0`. -/
theorem s2Fu_powS_zero (hd : d ≠ 0) : s2Fu jStd (powS d) 0 = 0 :=
  (s2Fu_zero jStd (powS d)).trans (dbar_powS d hd)

/-! ## 3. `ker P_{2d} = u_d^* ker P₂` -/

/-- **`P_{2d}(y) = P₂(u_d(y))`**: the line `ℂ(1, z^{2d})` is `ℂ(1, (z^d)²)`. -/
theorem projK_powS (hd : d ≠ 0) (y : S2) : projK (2 * d) y = P2 (powS d y) := by
  by_cases hy2 : y = pt 2
  · subst hy2
    rw [powS_pt2, P2, projK, projK, if_pos rfl, if_pos rfl]
    simp only [eM, zero_pow (by omega : 2 * d ≠ 0), zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  · rw [P2_sig (powS_ne_pt2 d hy2), sig_powS d hy2]
    simp only [projK, if_neg hy2, eP, ← pow_mul, mul_comm d 2]

/-- **`Ψ_d(y) = Ψ(u_d y) : T_{u_d y}S² → ker P_{2d}(y)`.** -/
def degPsi (y : S2) : E2 →L[ℝ] C2 := s2Psi (powS d y)

/-- `Ψ_d(y)⁻¹`. -/
def degPsiInv (y : S2) : C2 →L[ℝ] E2 := s2PsiInv (powS d y)

theorem projK_degPsi (hd : d ≠ 0) (y : S2) (v : E2) : projK (2 * d) y (degPsi d y v) = 0 := by
  rw [projK_powS d hd]; exact P2_s2Psi _ v

theorem degPsiInv_degPsi (y : S2) (v : E2) : degPsiInv d y (degPsi d y v) = v :=
  s2PsiInv_s2Psi _ v

theorem degPsi_degPsiInv (hd : d ≠ 0) (y : S2) {x : C2} (hx : projK (2 * d) y x = 0) :
    degPsi d y (degPsiInv d y x) = x :=
  s2Psi_s2PsiInv _ (by rwa [projK_powS d hd] at hx)

/-- **`Ψ_d` is complex linear** for the structure `j` of `T_{u_d y}S²`. -/
theorem degPsi_j (y : S2) (v : E2) :
    degPsi d y (jStdMap (powS d y) v) = Complex.I • degPsi d y v :=
  s2Psi_j _ v

end S2Deg

end GWMemoir
