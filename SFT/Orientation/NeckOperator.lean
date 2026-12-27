import SFT.Orientation.NeckForms
import SFT.Orientation.CapFrames

/-!
# The operator on the necks of a glued surface

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

`X'` is a surface with necks, obtained from `X` (`NeckSurf`). On a neck with the coordinate `q = (s, t)` the operator `∂̄ + A'` is read in the frame `Λ` of the neck.

* `NeckSurf.d_pt`: `∂_s` and `∂_t` of a map read on the neck.
* `NeckSurf.zn`: the term of order zero on the neck; **`NeckSurf.cr_neck`**: if `h = Λ v`, then `2 Λ' (∂̄h + A' h)(∂_s) = ∂_s v + J ∂_t v + zn v`; `NeckSurf.smooth_zn`: `zn` is smooth.
* **`NeckSurf.exists_zero`**: the multiplication by `ψ(s) (Z - zn)` is a compact operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-- Smooth functions with period `1` in `t` and bounded support are coefficients. -/
theorem isCoef_of_isTest {φ : ℝ × ℝ → ℝ} (h : IsTest φ) : IsCoef φ := ⟨h.smPer, fun a b => (h.pD a b).bounded⟩

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {𝒩 : Type*} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) {i : 𝒩} {q : ℝ × ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. Maps read on a neck -/

lemma pos_true (r : ℝ) (q : ℝ × ℝ) : pos true r q = q + (r, 0) := Prod.ext rfl (add_zero _).symm

lemma pt_per (s t : ℝ) : N.pt i (s, t + 1) = N.pt i (s, t) := congrArg (N.θ i).τ.symm (X.polar_add_one (Φ true i).φ (s + R i) t)

variable {N}

lemma smooth_pt {f : X'.S → E} (hq : |q.1| < 6) (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ f (N.pt i q)) : ContDiffAt ℝ ∞ (fun p => f (N.pt i p)) q := by
  have hz := ed_mem_target (N := N) (i := i) hq
  have hp := N.mem true i _ (lt_pos (i := i) (R := R) hq true)
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun z => f ((N.θ i).τ.symm z)) (N.ed true i q) := ContMDiffAt.comp (g := f) _ hf ((N.θ i).symm.smoothAt hz)
  have h2 : ContDiffAt ℝ ∞ (fun w => f ((N.θ i).τ.symm ((Φ true i).φ.symm w))) (expPolar (pos true (R i) q)) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun z => f ((N.θ i).τ.symm z)) _ h1 ((Φ true i).hφ.smooth_symm _ hp))
  have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => expPolar (pos true (R i) p)) q := by
    simp only [pos_true]; exact GWMemoir.contDiff_expPolar.contDiffAt.comp q (contDiffAt_id.add contDiffAt_const)
  exact ContDiffAt.comp (g := fun w => f ((N.θ i).τ.symm ((Φ true i).φ.symm w))) (f := fun p : ℝ × ℝ => expPolar (pos true (R i) p)) q h2 h3

/-- **`∂_s` and `∂_t` on the neck.** -/
theorem d_pt {f : X'.S → E} [FiniteDimensional ℝ E] (hq : |q.1| < 6) (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) f (N.pt i q)) :
    fderiv ℝ (fun p => f (N.pt i p)) q (1, 0) = X'.d f (N.pt i q) (N.vs i (N.pt i q)) ∧ fderiv ℝ (fun p => f (N.pt i p)) q (0, 1) = X'.d f (N.pt i q) (X'.j.J (N.pt i q) (N.vs i (N.pt i q))) := by
  have hz := ed_mem_target (N := N) (i := i) hq
  have hp := N.mem true i _ (lt_pos (i := i) (R := R) hq true)
  have hs : (N.θ i).symm.τ (N.ed true i q) = N.pt i q := rfl
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => f ((N.θ i).τ.symm z)) (N.ed true i q) ((X'.d f (N.pt i q) : E2 →L[ℝ] E).comp ((N.θ i).symm.D (N.ed true i q)) : E2 →L[ℝ] E) :=
    HasMFDerivAt.comp (g := f) (N.ed true i q) hf.hasMFDerivAt (((N.θ i).symm.smoothAt hz).mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨e1, e2⟩ := (Φ true i).hφ.fderiv_st hp (h := fun z => f ((N.θ i).τ.symm z)) h1.mdifferentiableAt
  have e3 : fderiv ℝ (fun p => f (N.pt i p)) q = fderiv ℝ (fun p => f ((N.θ i).τ.symm (X.polar (Φ true i).φ p))) (pos true (R i) q) := by
    rw [pos_true, ← fderiv_comp_add_right]; congr 1; funext p; rw [← pos_true]; rfl
  have e4 : X.d (fun z => f ((N.θ i).τ.symm z)) (N.ed true i q) = (X'.d f (N.pt i q)) ∘L (N.θ i).symm.D (N.ed true i q) := h1.mfderiv
  have e5 : N.vs i (N.pt i q) = (N.θ i).symm.D (N.ed true i q) (X.ds (Φ true i).φ (N.ed true i q)) := by rw [vs, θ_pt hq]
  refine ⟨?_, ?_⟩
  · rw [e3, e1, e5]; exact congrArg (fun T : E2 →L[ℝ] E => T _) e4
  · rw [e3, e2, e5]
    refine (congrArg (fun T : E2 →L[ℝ] E => T _) e4).trans ?_
    exact congrArg (X'.d f (N.pt i q)) ((N.θ i).symm.D_J hz _)

/-! ## 2. The operator in the frame of the neck -/

variable (N) in
/-- The term of order zero of `∂̄ + A'` in the frame of the neck. -/
def zn (i : 𝒩) (q : ℝ × ℝ) : V i →L[ℝ] V i := N.Λ' i (N.pt i q) ∘L (fderiv ℝ (fun p => N.Λ i (N.pt i p)) q (1, 0) + B'.K (N.pt i q) ∘L fderiv ℝ (fun p => N.Λ i (N.pt i p)) q (0, 1) +
  (2 : ℝ) • ((ContinuousLinearMap.apply ℝ F (N.vs i (N.pt i q)) ∘L A' (N.pt i q)) ∘L N.Λ i (N.pt i q)))

lemma frame_P {y : X'.S} (hy : y ∈ (N.θ i).τ.source) (v : F) : N.Λ' i y (B'.P y v) = N.Λ' i y v := by rw [← N.proj i y hy, N.inv i y hy]

/-- **The operator on the neck**: if `h = Λ v`, then `2 Λ' (∂̄h + A' h)(∂_s) = ∂_s v + J ∂_t v + zn v`. -/
theorem cr_neck {h : X'.S → F} {v : ℝ × ℝ → V i} (hq : |q.1| < 6) (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h (N.pt i q)) (hv : DifferentiableAt ℝ v q) (e : ∀ p : ℝ × ℝ, |p.1| < 6 → h (N.pt i p) = N.Λ i (N.pt i p) (v p)) :
    (2 : ℝ) • N.Λ' i (N.pt i q) (B'.cr A' h (N.pt i q) (N.vs i (N.pt i q))) = fderiv ℝ v q (1, 0) + (J i).J (fderiv ℝ v q (0, 1)) + N.zn i q (v q) := by
  have hy := pt_mem (N := N) (i := i) hq
  have hW := N.free i _ hy
  have d1 : DifferentiableAt ℝ (fun p => N.Λ i (N.pt i p)) q := (smooth_pt hq (N.smooth i _ hy)).differentiableAt (by simp)
  obtain ⟨a1, a2⟩ := d_pt (N := N) (i := i) hq hh
  have e' : (fun p => h (N.pt i p)) =ᶠ[𝓝 q] fun p => N.Λ i (N.pt i p) (v p) := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds hq] with p hp using e p hp
  have key : ∀ w, fderiv ℝ (fun p => h (N.pt i p)) q w = N.Λ i (N.pt i q) (fderiv ℝ v q w) + fderiv ℝ (fun p => N.Λ i (N.pt i p)) q w (v q) := fun w => by
    rw [EventuallyEq.fderiv_eq e', fderiv_clm_apply d1 hv]; rfl
  have k1 := key (1, 0)
  have k2 := key (0, 1)
  rw [a1] at k1
  rw [a2] at k2
  rw [cr_off A' h hW, _root_.add_apply, dbar_apply B' h hW, k1, k2, e q hq, map_add, map_smul, smul_add, smul_smul]
  norm_num
  rw [frame_P hy, frame_P hy, N.cplx i _ hy, N.inv i _ hy, N.inv i _ hy]
  simp only [zn, ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply, map_add, map_smul, ContinuousLinearMap.apply_apply]
  abel

/-! ## 3. The coefficient is smooth -/

lemma smooth_term (hA' : B'.IsZeroOrder A') (hq : |q.1| < 6) : ContDiffAt ℝ ∞ (fun p => ContinuousLinearMap.apply ℝ F (N.vs i (N.pt i p)) ∘L A' (N.pt i p)) q := by
  have hy := pt_mem (N := N) (i := i) hq
  have hW := N.free i _ hy
  obtain ⟨φ, hφ, h1⟩ := hA'.smooth _ hW
  have hφs : ContDiffAt ℝ ∞ (fun p => φ (N.pt i p)) q := smooth_pt hq (hφ.smooth _ hφ.1)
  let c : ℝ × ℝ → ℂ := fun p => fderiv ℝ (fun p => φ (N.pt i p)) p (1, 0)
  have hc : ContDiffAt ℝ ∞ c q := (hφs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hK := smooth_pt hq (B'.K_coeff.smooth _ hW)
  have h2 : ContDiffAt ℝ ∞ (fun p => (c p).re • ContinuousLinearMap.id ℝ F - (c p).im • B'.K (N.pt i p)) q :=
    ((Complex.reCLM.contDiff.contDiffAt.comp q hc).smul contDiffAt_const).sub ((Complex.imCLM.contDiff.contDiffAt.comp q hc).smul hK)
  refine (h2.clm_comp (smooth_pt hq h1.self_of_nhds)).congr_of_eventuallyEq ?_
  have hct : ContinuousAt (fun p => N.pt i p) q := by
    have hz := ed_mem_target (N := N) (i := i) hq
    have hp := N.mem true i _ (lt_pos (i := i) (R := R) hq true)
    refine ((N.θ i).τ.continuousAt_symm hz).comp (f := fun p => X.polar (Φ true i).φ (pos true (R i) p)) ?_
    refine ((Φ true i).φ.continuousAt_symm hp).comp (f := fun p => expPolar (pos true (R i) p)) ?_
    simp only [pos_true]; exact GWMemoir.contDiff_expPolar.continuous.continuousAt.comp (continuousAt_id.add continuousAt_const)
  filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds hq, hct.eventually (φ.open_source.mem_nhds hφ.1)] with p hp hs
  have hWp := N.free i _ (pt_mem (N := N) (i := i) hp)
  ext1 u
  change A' (N.pt i p) u (N.vs i (N.pt i p)) = _
  have h3 : N.vs i (N.pt i p) = X'.vec φ (N.pt i p) (c p * 1) := by
    rw [mul_one, show c p = X'.dφ φ (N.pt i p) (N.vs i (N.pt i p)) from (d_pt hp ((hφ.smooth _ hs).mdifferentiableAt (by simp))).1, hφ.vec_dφ hs]
  rw [h3, anti_mul (fun v => hA'.anti _ hWp u v) hφ hs]; rfl

/-- **The coefficient `zn` is smooth.** -/
theorem smooth_zn (hA' : B'.IsZeroOrder A') (hq : |q.1| < 6) : ContDiffAt ℝ ∞ (N.zn i) q := by
  have hy := pt_mem (N := N) (i := i) hq
  have hΛ := smooth_pt hq (N.smooth i _ hy)
  have hd : ∀ w : ℝ × ℝ, ContDiffAt ℝ ∞ (fun p => fderiv ℝ (fun p => N.Λ i (N.pt i p)) p w) q := fun w => (hΛ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact (smooth_pt hq (N.smooth' i _ hy)).clm_comp (((hd (1, 0)).add ((smooth_pt hq (B'.K_coeff.smooth _ (N.free i _ hy))).clm_comp (hd (0, 1)))).add (ContDiffAt.smul (f := fun _ => (2 : ℝ)) (contDiffAt_const (c := (2 : ℝ))) ((smooth_term hA' hq).clm_comp hΛ)))

lemma zn_per (s t : ℝ) : N.zn i (s, t + 1) = N.zn i (s, t) := by
  have h : fderiv ℝ (fun p => N.Λ i (N.pt i p)) (s, t + 1) = fderiv ℝ (fun p => N.Λ i (N.pt i p)) (s, t) := by
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun p => N.Λ i (N.pt i p)) (x := (s, t)) ((0, 1) : ℝ × ℝ)
    rw [Prod.mk_add_mk, add_zero] at h1
    rw [← h1]; congr 1; funext p
    change N.Λ i (N.pt i (p.1 + 0, p.2 + 1)) = _
    rw [add_zero, N.pt_per]
  simp only [zn, h, N.pt_per]

/-! ## 4. The difference of two terms of order zero -/

/-- **The multiplication by `ψ(s) (Z - zn)` is compact.** -/
theorem exists_zero (hA' : B'.IsZeroOrder A') {Z : Fin (finrank ℝ (V i)) → Fin (finrank ℝ (V i)) → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) : ∃ Q : Mdl.Sp (V i) (k + 1) hd →L[ℝ] Mdl.Sp (V i) k hd, IsCompactOperator Q ∧
    ∀ (Y : ℝ × ℝ → V i →L[ℝ] V i), (∀ j l p, matG Y j l p = Z j l p) → ∀ u (q : ℝ × ℝ), |q.1| ≤ 3 → Mdl.val hk (Q u) q = (Y q - N.zn i q) (Mdl.val (show 2 ≤ k + 1 by omega) u q) := by
  have hz : ∀ s : ℝ, 5 ≤ |s| → Psi s = 0 := fun s hs => theta_eq_zero GWMemoir.Neck.isCutoff_stdCutoff 3 (by linarith)
  let G : ℝ × ℝ → V i →L[ℝ] V i := fun p => Psi p.1 • if |p.1| < 6 then N.zn i p else 0
  have hG : ∀ p : ℝ × ℝ, 5 < |p.1| → G p = 0 := fun p hp => by simp only [G]; rw [hz _ hp.le, zero_smul]
  have sG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : |p.1| < 6
    · refine ((test_Psi.smooth.contDiffAt.comp p contDiffAt_fst).smul (smooth_zn (N := N) (i := i) hA' hp)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds hp] with r hr
      change (Psi r.1 • if |r.1| < 6 then N.zn i r else 0) = _; rw [if_pos (show |r.1| < 6 from hr)]; rfl
    · refine (contDiffAt_const (c := (0 : V i →L[ℝ] V i))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds (show (5 : ℝ) < |p.1| by linarith [not_lt.1 hp])] with r hr using hG r hr
  have tG : ∀ j l, IsTest (matG G j l) := fun j l => ⟨contDiff_const.inner ℝ (sG.clm_apply contDiff_const), fun s t => by
    simp only [matG, G, zn_per], 5, fun s t h => by rw [matG, hG _ h, _root_.zero_apply, inner_zero_right]⟩
  let M : Fin (finrank ℝ (V i)) → Fin (finrank ℝ (V i)) → ℝ × ℝ → ℝ := fun j l p => Psi p.1 * Z j l p - matG G j l p
  have hM : IsCoefMat M := fun j l => isCoef_sub ((isCoef_of_s (mult_of_isTest1 test_Psi)).mul (hZ j l)) (isCoef_of_isTest (tG j l))
  have h0 : ∀ j l (p : ℝ × ℝ), 5 < |p.1| → M j l p = 0 := fun j l p hp => by
    simp only [M]; rw [hz _ hp.le, matG, hG _ hp, _root_.zero_apply, inner_zero_right, zero_mul, sub_zero]
  refine ⟨mulMat k hd _ hM ∘L lowN _ k hd, isCompactOperator_mulMat_lowH hd hM h0, fun Y hY u q hq => ?_⟩
  have e4 : Mdl.val hk (lowN _ k hd u) q = Mdl.val (show 2 ≤ k + 1 by omega) u q := Mdl.ext_inner fun j => by
    rw [Mdl.inner_val, Mdl.inner_val]; exact Mdl.evC_lowH hk (u j) q
  let H : ℝ × ℝ → V i →L[ℝ] V i := fun p => Psi p.1 • Y p - G p
  have hH : matG H = M := by
    funext j l p
    simp only [M, H]; rw [← hY]
    simp only [matG, _root_.sub_apply, _root_.smul_apply, inner_sub_right, inner_smul_right]
  have hMH : IsCoefMat (matG H) := hH ▸ hM
  have e5 : mulMat k hd _ hM = mulG k hd H hMH := by unfold mulG; congr 1; exact hH.symm
  change Mdl.val hk (mulMat k hd _ hM (lowN _ k hd u)) q = _
  rw [e5, val_mulG hk hMH, e4]
  simp only [H, G]
  rw [Psi_one hq, one_smul, one_smul, if_pos (by linarith)]

end NeckSurf

end SFT.Orientation
