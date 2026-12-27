import SFT.Orientation.NeckPairChange
import SFT.Orientation.CapFrames
import SFT.Orientation.NeckCutEnds

/-!
# The operator `N_v` in a frame along the loops of the neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, Theorem 11.3, §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §4.4.

A frame `G(t) : V → ℝ^ι` along the loop of a neck takes the kernel of `J₀ ∂_t + S` to the constants `X_j` of the splicing (`LoopReading`). In the frame the operator `N_v` of the neck is the operator `N` of the model, conjugate to the matrix
`(β, 1 - β; -(1 - β), β)`, for the mean value `λ` which belongs to the constants `X_j` and the dual loops `Y_j`.

* `LoopReading.lamF`, `LoopReading.isAverage`: the mean value `λ`, an average in the sense of `IsAverage`.
* **`LoopReading.neckN_frame`**: `2 N_v = G ∘ (B_{R/2}⁻¹ N B_{R/2}) ∘ G⁻¹`, on both half-cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm SFT.Orientation
open GWMemoir.Neck (IsCutoff glTwist glLength two_le_glLength)
open SFT.Orbit (vecE CRData)
open Polyfold.ZhouLine (IsTest1)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A frame along the loops of a neck**, at the parameter `v₀`, after the rotation `ϑ`: `e_j` span the kernel of `J₀ ∂_t + S`, and `X_j(t) = G(t + ϑ) e_j(t + ϑ)`. -/
structure LoopReading (N : NeckData P (Option ι) κ) (v₀ : P) (J₀ : ComplexStr V) (S : SmLoop V) (ϑ : ℝ) where
  F : Frame V (Option ι)
  e : κ → kerLoops J₀ S.1
  span : ∀ a : kerLoops J₀ S.1, ∃ c : κ → ℝ, a = ∑ j, c j • e j
  X_eq : ∀ t c, N.Xx.app v₀ t c = F.G (t + ϑ) (∑ j, c j • (e j : C(S¹, V)) ((t + ϑ : ℝ) : S¹))
  dual : ∀ i j, ∫ t in Ioc (0 : ℝ) 1, ∑ l, N.Yx.B i l (v₀, t) * N.Xx.B l j (v₀, t) = if i = j then 1 else 0

/-- The values of `χ(s) a(t)`. -/
theorem val_cutL' {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} {J₀ : ComplexStr V} {S : SmLoop V} {χ : ℝ → ℝ} (hχ : IsTest1 χ) (a : kerLoops J₀ S.1) (p : ℝ × ℝ) :
    Mdl.val hk (cutL (Mdl.bas V) J₀ k hd S.2.2 hχ a) p = χ p.1 • (a : C(S¹, V)) (p.2 : S¹) := Mdl.ext_inner fun i => by
  rw [Mdl.inner_val, real_inner_smul_right]
  have h := evC_eq hk (cutL (Mdl.bas V) J₀ k hd S.2.2 hχ a i) (g := cutK (Mdl.bas V) χ a i) (isTest_cutK' S.2.2 hχ a.2 i).smooth.continuous (fun s t => (isTest_cutK' S.2.2 hχ a.2 i).periodic s t) (val_cutL (m := k) (hδ := hd) S.2.2 hχ a i)
  rw [h]; rfl

theorem val_lowN {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (u : Mdl.Sp V (k + 1) hd) (p : ℝ × ℝ) : Mdl.val hk (lowN _ k hd u) p = Mdl.val (by omega) u p := Mdl.ext_inner fun i => by
  rw [Mdl.inner_val, Mdl.inner_val]; exact Mdl.evC_lowH hk (u i) p

namespace LoopReading

variable {N : NeckData P (Option ι) κ} {v₀ : P} {J₀ : ComplexStr V} {S : SmLoop V} {ϑ : ℝ} (𝔏 : LoopReading N v₀ J₀ S ϑ)

/-- The coefficient of `X_j` in the mean value of `u` over the loop `s = 0`. -/
def lamR₀ {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (u : Mdl.Sp V k hd) (j : κ) : ℝ := ∫ t in Ioc (0 : ℝ) 1, N.Yx.app v₀ t (𝔏.F.G (t + ϑ) (Mdl.val hk u (0, t + ϑ))) j

theorem continuous_integrand {w : ℝ → V} (hw : Continuous w) (j : κ) : Continuous fun t => N.Yx.app v₀ t (𝔏.F.G (t + ϑ) (w (t + ϑ))) j := by
  have h1 : Continuous fun t => 𝔏.F.G (t + ϑ) (w (t + ϑ)) := (𝔏.F.smooth_G.continuous.comp (continuous_id.add continuous_const)).clm_apply (hw.comp (continuous_id.add continuous_const))
  exact continuous_finsetSum _ fun i _ => ((N.Yx.smooth j i).continuous.comp (by fun_prop)).mul ((continuous_apply i).comp h1)

theorem continuous_val₀ {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (u : Mdl.Sp V k hd) : Continuous fun t : ℝ => Mdl.val hk u (0, t) := by
  simp only [Mdl.val_eq]
  exact continuous_finsetSum _ fun i _ => ((continuous_evC hk (u i)).comp (by fun_prop)).smul continuous_const

/-- The coefficient as a continuous functional. -/
theorem exists_lamR₀ {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) (j : κ) : ∃ l : Mdl.Sp V k hd →L[ℝ] ℝ, ∀ u, l u = 𝔏.lamR₀ hk u j := by
  have int : ∀ u : Mdl.Sp V k hd, IntegrableOn (fun t => N.Yx.app v₀ t (𝔏.F.G (t + ϑ) (Mdl.val hk u (0, t + ϑ))) j) (Ioc 0 1) := fun u =>
    ((𝔏.continuous_integrand (continuous_val₀ hk u) j).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  let g : ℝ → Mdl.Sp V k hd →L[ℝ] ℝ := fun t => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j) ∘L (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := N.Yx.app v₀ t, map_add' := app_add N.Yx v₀ t, map_smul' := fun c x => by funext i; simp only [LoopMat.app, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring }) ∘L
      𝔏.F.G (t + ϑ) ∘L Mdl.valL hk (0, t + ϑ)
  have hg : ∀ t u, g t u = N.Yx.app v₀ t (𝔏.F.G (t + ϑ) (Mdl.val hk u (0, t + ϑ))) j := fun t u => rfl
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun t : Icc (0 : ℝ) 1 => g t) fun u => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (𝔏.continuous_integrand (continuous_val₀ hk u) j).continuousOn
    exact ⟨C, fun t => hC t.1 t.2⟩
  refine ⟨LinearMap.mkContinuous { toFun := fun u => 𝔏.lamR₀ hk u j, map_add' := fun u w => ?_, map_smul' := fun c u => ?_ } C fun u => ?_, fun u => rfl⟩
  · change ∫ t in Ioc (0 : ℝ) 1, _ = _ + _
    simp only [← hg, map_add]
    exact integral_add (int u) (int w)
  · change ∫ t in Ioc (0 : ℝ) 1, _ = c • _
    simp only [← hg, map_smul]
    exact integral_smul c _
  · have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1) (f := fun t => N.Yx.app v₀ t (𝔏.F.G (t + ϑ) (Mdl.val hk u (0, t + ϑ))) j) (C := C * ‖u‖) (by simp) fun t ht =>
      (((g t).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hC ⟨t, Ioc_subset_Icc_self ht⟩) (norm_nonneg _)))
    refine (this : ‖𝔏.lamR₀ hk u j‖ ≤ _).trans (le_of_eq ?_)
    simp

variable (k : ℕ) (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d)

/-- **The mean value in the frame**, `λ(u) = ∑_j ∮⟨Y_j, G u(0, ·)⟩ e_j`. -/
def lamF : Mdl.Sp V k hd →L[ℝ] kerLoops J₀ S.1 := ∑ j, ((𝔏.exists_lamR₀ hk hd j).choose).smulRight (𝔏.e j)

theorem lamF_apply (u : Mdl.Sp V k hd) : 𝔏.lamF k hk hd u = ∑ j, 𝔏.lamR₀ hk u j • 𝔏.e j := by
  simp only [lamF, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, (𝔏.exists_lamR₀ hk hd _).choose_spec]

/-- The mean value in the chart. -/
theorem G_lamF (u : Mdl.Sp V k hd) (t : ℝ) : 𝔏.F.G (t + ϑ) ((𝔏.lamF k hk hd u : C(S¹, V)) ((t + ϑ : ℝ) : S¹)) = N.Xx.app v₀ t fun j => 𝔏.lamR₀ hk u j := by
  rw [𝔏.X_eq, lamF_apply]
  congr 1
  simp only [Submodule.coe_sum, Submodule.coe_smul, ContinuousMap.sum_apply, ContinuousMap.smul_apply]

/-- **`λ` is an average** for the model of a neck; the weight of `χ` is `χ(0)`. -/
theorem isAverage : IsAverage (b := Mdl.bas V) S.2.2 (𝔏.lamF k hk hd) fun χ => χ 0 where
  cut {χ} hχ a := by
    obtain ⟨c, rfl⟩ := 𝔏.span a
    rw [lamF_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    have h1 : ∀ t, N.Yx.app v₀ t (𝔏.F.G (t + ϑ) (Mdl.val hk (cutL (Mdl.bas V) J₀ k hd S.2.2 hχ (∑ j, c j • 𝔏.e j)) (0, t + ϑ))) i = ∑ j, (χ 0 * c j) * ∑ l, N.Yx.B i l (v₀, t) * N.Xx.B l j (v₀, t) := fun t => by
      rw [val_cutL' hk hχ, map_smul]
      have h2 := 𝔏.X_eq t c
      have h3 : ((∑ j, c j • 𝔏.e j : kerLoops J₀ S.1) : C(S¹, V)) ((t + ϑ : ℝ) : S¹) = ∑ j, c j • (𝔏.e j : C(S¹, V)) ((t + ϑ : ℝ) : S¹) := by
        simp only [Submodule.coe_sum, Submodule.coe_smul, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
      rw [h3, ← h2]
      simp only [LoopMat.app, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    rw [lamR₀]
    simp only [h1]
    have hi : ∀ j ∈ Finset.univ, IntegrableOn (fun t => (χ 0 * c j) * ∑ l, N.Yx.B i l (v₀, t) * N.Xx.B l j (v₀, t)) (Ioc 0 1) := fun j _ => by
      have h4 : Continuous fun t : ℝ => (χ 0 * c j) * ∑ l, N.Yx.B i l (v₀, t) * N.Xx.B l j (v₀, t) :=
        continuous_const.mul (continuous_finsetSum _ fun l _ => ((N.Yx.smooth i l).continuous.comp (by fun_prop)).mul ((N.Xx.smooth l j).continuous.comp (by fun_prop)))
      exact (h4.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    rw [integral_finsetSum _ hi]
    simp only [integral_const_mul, 𝔏.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  pos _ h := h 0 (by simp)
  one _ h := h 0 (by simp)
  loc {f} hf h u := by
    rw [lamF_apply, lamF_apply]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • 𝔏.e j) ?_
    simp only [lamR₀, val_cutN hk hf, h 0 (by simp), one_smul]

end LoopReading

/-! ## 2. The operator `N_v` in the frame -/

section Main

open LoopReading

/-- The derivatives of `ρ` and `θ` for the matrix of the gluing. -/
theorem deriv_cut {β : ℝ → ℝ} (hβ : IsCutoff β) (s : ℝ) :
    deriv (fun s => Real.log (β s * β s + (1 - β s) * (1 - β s)) / 2) s = deriv β s / (2 * (β s ^ 2 + (1 - β s) ^ 2)) * (2 * (2 * β s - 1)) ∧
      deriv (fun s => Real.pi / 4 + Real.arctan (1 - 2 * β s)) s = -(deriv β s / (2 * (β s ^ 2 + (1 - β s) ^ 2)) * 2) := by
  have hb : HasDerivAt β (deriv β s) s := (hβ.smooth.differentiable (by simp) s).hasDerivAt
  have h0 : β s * β s + (1 - β s) * (1 - β s) ≠ 0 := by nlinarith [sq_nonneg (β s), sq_nonneg (1 - β s), sq_nonneg (1 - 2 * β s)]
  have h0' : β s ^ 2 + (1 - β s) ^ 2 ≠ 0 := by rw [sq, sq]; exact h0
  have h1 : 1 + (1 - 2 * β s) ^ 2 ≠ 0 := by positivity
  constructor
  · have h2 := (((hb.mul hb).add (((hasDerivAt_const s (1 : ℝ)).sub hb).mul ((hasDerivAt_const s (1 : ℝ)).sub hb))).log h0).div_const 2
    refine h2.deriv.trans ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    field_simp; ring
  · have h2 := (((hasDerivAt_const s (1 : ℝ)).sub (hb.const_mul 2)).arctan).const_add (Real.pi / 4)
    refine h2.deriv.trans ?_
    simp only [Pi.sub_apply]
    have e : 1 + (1 - 2 * β s) ^ 2 = 2 * (β s ^ 2 + (1 - β s) ^ 2) := by ring
    rw [e]; field_simp; ring

variable {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} (hβ : IsCutoff β) {T : ℝ} (hC : IsCRNeck N Dx Dy T) (hc : IsNeckCoef N Dx) {v v₀ : P} (hv : v ∈ N.D ∩ N.C) (ha : N.a v ≠ 0)
  {J₀ : ComplexStr V} {S : SmLoop V} {ϑ₁ ϑ₂ : ℝ} (𝔏 : LoopReading N v₀ J₀ S ϑ₁) (hX : ∀ i j t, N.Xx.B i j (v, t) = N.Xx.B i j (v₀, t)) (hY : ∀ i j t, N.Yx.B i j (v, t) = N.Yx.B i j (v₀, t))
  (hϑ : ∃ n : ℤ, glTwist (N.a v) = -ϑ₁ - ϑ₂ + n)

/-- The functions of a pair of the model in the frame: `G(t + ϑ₁) u₁(s, t + ϑ₁)`, and `G(-(t + ϑ₂)) u₂(-s, -(t + ϑ₂))` on the second half-cylinder. -/
def frF (F : Frame V (Option ι)) (ϑ₁ ϑ₂ : ℝ) {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (u : SFT.Orientation.P (finrank ℝ V) k hd) (b : Bool) (y : ℝ × ℝ) : SFT.Orbit.Tgt ι :=
  if b then vecE ι (F.G (y.2 + ϑ₁) (Mdl.val hk u.1 (y.1, y.2 + ϑ₁))) else vecE ι (F.G (-(y.2 + ϑ₂)) (Mdl.val hk u.2 (-y.1, -(y.2 + ϑ₂))))

theorem Frame_G_int (F : Frame V (Option ι)) (t : ℝ) (n : ℤ) : F.G (t + n) = F.G t := by
  have h : Function.Periodic F.G 1 := F.per_G
  simpa only [mul_one] using h.int_mul n t

theorem val_int {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (u : Mdl.Sp V k hd) (s t : ℝ) (n : ℤ) : Mdl.val hk u (s, t + n) = Mdl.val hk u (s, t) := by
  simp only [Mdl.val_eq, evC_perInt]

include hϑ in
/-- The second half-cylinder at the point of the glued cylinder. -/
theorem frF_false (F : Frame V (Option ι)) {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (u : SFT.Orientation.P (finrank ℝ V) k hd) (y : ℝ × ℝ) :
    frF F ϑ₁ ϑ₂ hk u false ((glLength (N.a v), glTwist (N.a v)) - y) = vecE ι (F.G (y.2 + ϑ₁) (Mdl.val hk u.2 (y.1 - glLength (N.a v), y.2 + ϑ₁))) := by
  obtain ⟨n, hn⟩ := hϑ
  have e : -((glLength (N.a v), glTwist (N.a v)) - y).2 + -ϑ₂ = y.2 + ϑ₁ + ((-n : ℤ) : ℝ) := by push_cast; simp only [Prod.snd_sub, hn]; ring
  have e1 : -((glLength (N.a v), glTwist (N.a v)) - y).1 = y.1 - glLength (N.a v) := by simp only [Prod.fst_sub]; ring
  change vecE ι (F.G (-(_ + ϑ₂)) (Mdl.val hk u.2 (-_, -(_ + ϑ₂)))) = _
  rw [neg_add, e, e1, Frame_G_int, val_int]

include hβ hX hY hϑ in
/-- The mean value of a pair in the frame. -/
theorem meanR_frF {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (u : SFT.Orientation.P (finrank ℝ V) k hd) {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hf : ∀ b (y : ℝ × ℝ), y.1 = glLength (N.a v) / 2 → f b y = frF 𝔏.F ϑ₁ ϑ₂ hk u b y) (t : ℝ) :
    meanR N β v f t = vecE ι (𝔏.F.G (t + ϑ₁) ((avP (𝔏.lamF k hk hd) (SFT.Orientation.B _ k hd (glLength (N.a v) / 2) u) : C(S¹, V)) ((t + ϑ₁ : ℝ) : S¹))) := by
  set R := glLength (N.a v)
  have hb0 : β 0 = 1 / 2 := by have := hβ.symm 0; rw [neg_zero] at this; linarith
  set w := (1 / 2 : ℝ) • ((SFT.Orientation.B _ k hd (R / 2) u).1 + (SFT.Orientation.B _ k hd (R / 2) u).2) with hw
  have h1 : ∀ t, (vecE ι).symm (gluR β f R (glTwist (N.a v)) true (R / 2, t)) = 𝔏.F.G (t + ϑ₁) (Mdl.val hk w (0, t + ϑ₁)) := fun t => by
    have e1 : ((R, glTwist (N.a v)) - (R / 2, t) : ℝ × ℝ).1 = R / 2 := by simp only [Prod.fst_sub]; ring
    have e3 : Mdl.val hk w (0, t + ϑ₁) = (1 / 2 : ℝ) • (Mdl.val hk u.1 (R / 2, t + ϑ₁) + Mdl.val hk u.2 (R / 2 - R, t + ϑ₁)) := by
      have a1 := val_shN hk (-(R / 2)) u.1 (0, t + ϑ₁)
      have a2 := val_shN hk (R / 2) u.2 (0, t + ϑ₁)
      rw [hw, SFT.Orientation.B_apply]
      change Mdl.valL hk _ _ = _
      rw [map_smul, map_add]
      change (1 / 2 : ℝ) • (Mdl.val hk _ _ + Mdl.val hk _ _) = _
      rw [a1, a2, show ((0 : ℝ), t + ϑ₁).1 - -(R / 2) = R / 2 by change (0 : ℝ) - -(R / 2) = R / 2; ring, show ((0 : ℝ), t + ϑ₁).1 - R / 2 = R / 2 - R by change (0 : ℝ) - R / 2 = R / 2 - R; ring]
    have e2 : gluR β f R (glTwist (N.a v)) true (R / 2, t) = (1 / 2 : ℝ) • f true (R / 2, t) + (1 / 2 : ℝ) • f false ((R, glTwist (N.a v)) - (R / 2, t)) := by
      change β (R / 2 - R / 2) • f true (R / 2, t) + (1 - β (R / 2 - R / 2)) • f false _ = _
      rw [sub_self, hb0]; norm_num
    rw [e2, hf true _ rfl, hf false _ e1, frF_false (N := N) hϑ 𝔏.F hk u (R / 2, t), e3]
    change (vecE ι).symm ((1 / 2 : ℝ) • vecE ι _ + _) = _
    rw [map_add, map_smul, map_smul, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, map_smul, map_add, smul_add]
  have h2 : ∀ j, lamR N β v f j = 𝔏.lamR₀ hk w j := fun j => by
    change ∫ t in Ioc (0 : ℝ) 1, _ = ∫ t in Ioc (0 : ℝ) 1, _
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change N.Yx.app v t ((vecE ι).symm (gluR β f R (glTwist (N.a v)) true (R / 2, t))) j = _
    rw [h1]
    exact Finset.sum_congr rfl fun l _ => by rw [hY]
  have h3 : avP (𝔏.lamF k hk hd) (SFT.Orientation.B _ k hd (R / 2) u) = 𝔏.lamF k hk hd w := by rw [avP, hw, map_smul]
  rw [h3, 𝔏.G_lamF k hk hd w t, meanR]
  have h4 : (N.Xx.app v₀ t fun j => 𝔏.lamR₀ hk w j) = ∑ j, 𝔏.lamR₀ hk w j • fun i => N.Xx.B i j (v, t) := by
    funext i
    simp only [LoopMat.app, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hX]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h4, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h2, map_smul]; rfl

variable [FiniteDimensional ℝ (kerLoops J₀ S.1)]

include hC hc hv ha hX hY hϑ in
/-- **The operator `N_v` in the frame** is `½ B_{R/2}⁻¹ N B_{R/2}`, `N` the operator of the model for the matrix `(β, 1 - β; -(1 - β), β)` and the mean value `λ`. -/
theorem neckN_frame {m : ℕ} {d : ℝ} {hd : 0 ≤ d} (u : SFT.Orientation.P (finrank ℝ V) (ℓ + m + 1) hd) {x : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hf : IsRep (by omega : 2 ≤ ℓ + 1 + m) x f) (hu : ∀ b (y : ℝ × ℝ), |y.1 - glLength (N.a v) / 2| < 1 → f b y = frF 𝔏.F ϑ₁ ϑ₂ (by omega : 2 ≤ ℓ + m + 1) u b y)
    (hg : IsRep (by omega : 2 ≤ ℓ + m) (neckN N Dx Dy hℓ δ h0 hmono hβ v m x) g) (b : Bool) {y : ℝ × ℝ} (hy : 0 < y.1) :
    g b y = (1 / 2 : ℝ) • frF 𝔏.F ϑ₁ ϑ₂ (by omega : 2 ≤ ℓ + m) (loc (glLength (N.a v) / 2) (nN (k := ℓ + m) (hδ := hd) (neckMatrix_cut hβ) (Mdl.bas V) S.2.2 (𝔏.lamF (ℓ + m + 1) (by omega) hd)) u) b y := by
  have hk : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + m + 1 := by omega
  have hR := N.two_le_R hv ha
  set R := glLength (N.a v) with hRd
  set lam := 𝔏.lamF (ℓ + m + 1) hk1 hd
  set l := avP lam (SFT.Orientation.B _ (ℓ + m + 1) hd (R / 2) u) with hl
  have hmean := meanR_frF hβ 𝔏 hX hY hϑ hk1 u (f := f) fun b y hy => hu b y (by rw [hy, sub_self, abs_zero]; exact one_pos)
  set ρ : ℝ → ℝ := fun s => Real.log (β s * β s + (1 - β s) * (1 - β s)) / 2
  set θ : ℝ → ℝ := fun s => Real.pi / 4 + Real.arctan (1 - 2 * β s)
  set Z := loc (R / 2) (nN (k := ℓ + m) (hδ := hd) (neckMatrix_cut hβ) (Mdl.bas V) S.2.2 lam) u with hZ
  -- the values of the model
  have m1 : ∀ σ τ, Mdl.val hk Z.1 (σ + R / 2, τ) = deriv ρ σ • (Mdl.val hk1 u.1 (σ + R / 2, τ) - Psi σ • (l : C(S¹, V)) (τ : S¹)) + deriv θ σ • (Mdl.val hk1 u.2 (σ - R / 2, τ) - Psi σ • (l : C(S¹, V)) (τ : S¹)) ∧
      Mdl.val hk Z.2 (σ - R / 2, τ) = deriv ρ σ • (Mdl.val hk1 u.2 (σ - R / 2, τ) - Psi σ • (l : C(S¹, V)) (τ : S¹)) - deriv θ σ • (Mdl.val hk1 u.1 (σ + R / 2, τ) - Psi σ • (l : C(S¹, V)) (τ : S¹)) := fun σ τ => by
    set r := redL (Mdl.bas V) S.2.2 lam (SFT.Orientation.B _ (ℓ + m + 1) hd (R / 2) u) with hr
    have r1 : Mdl.val hk1 r.1 (σ, τ) = Mdl.val hk1 u.1 (σ + R / 2, τ) - Psi σ • (l : C(S¹, V)) (τ : S¹) := by
      have a := val_shN hk1 (-(R / 2)) u.1 (σ, τ)
      rw [hr, redL_apply]
      change Mdl.valL hk1 _ (_ - _) = _
      rw [map_sub]
      change Mdl.val hk1 (SFT.Orientation.shN _ _ _ (-(R / 2)) u.1) _ - Mdl.val hk1 _ _ = _
      rw [a, val_cutL' hk1 test_Psi, sub_neg_eq_add]
    have r2 : Mdl.val hk1 r.2 (σ, τ) = Mdl.val hk1 u.2 (σ - R / 2, τ) - Psi σ • (l : C(S¹, V)) (τ : S¹) := by
      have a := val_shN hk1 (R / 2) u.2 (σ, τ)
      rw [hr, redL_apply]
      change Mdl.valL hk1 _ (_ - _) = _
      rw [map_sub]
      change Mdl.val hk1 (SFT.Orientation.shN _ _ _ (R / 2) u.2) _ - Mdl.val hk1 _ _ = _
      rw [a, val_cutL' hk1 test_Psi]
    have z : Z = (SFT.Orientation.B _ (ℓ + m) hd (R / 2)).symm (rotL (neckMatrix_cut hβ) r) := rfl
    rw [z, B_symm_apply, rotL_apply]
    have cp : ∀ (h : IsTest1 (deriv ρ)) (h' : IsTest1 (deriv θ)) (a b : Mdl.Sp V (ℓ + m + 1) hd), Mdl.val hk (cutN _ _ hd _ (mult_of_isTest1 h) (lowN _ _ hd a) + cutN _ _ hd _ (mult_of_isTest1 h') (lowN _ _ hd b)) (σ, τ) =
        deriv ρ σ • Mdl.val hk1 a (σ, τ) + deriv θ σ • Mdl.val hk1 b (σ, τ) := fun h h' a b => by
      change Mdl.valL hk _ (_ + _) = _
      rw [map_add]
      change Mdl.val hk _ _ + Mdl.val hk _ _ = _
      rw [val_cutN, val_cutN, val_lowN, val_lowN]
    have cm : ∀ (h : IsTest1 (deriv ρ)) (h' : IsTest1 (deriv θ)) (a b : Mdl.Sp V (ℓ + m + 1) hd), Mdl.val hk (cutN _ _ hd _ (mult_of_isTest1 h) (lowN _ _ hd a) - cutN _ _ hd _ (mult_of_isTest1 h') (lowN _ _ hd b)) (σ, τ) =
        deriv ρ σ • Mdl.val hk1 a (σ, τ) - deriv θ σ • Mdl.val hk1 b (σ, τ) := fun h h' a b => by
      change Mdl.valL hk _ (_ - _) = _
      rw [map_sub]
      change Mdl.val hk _ _ - Mdl.val hk _ _ = _
      rw [val_cutN, val_cutN, val_lowN, val_lowN]
    constructor
    · refine (val_shN hk (R / 2) _ (σ + R / 2, τ)).trans ?_
      rw [show ((σ + R / 2, τ) : ℝ × ℝ).1 - R / 2 = σ by change σ + R / 2 - R / 2 = σ; ring]
      exact (cp (neckMatrix_cut hβ).test_ρ (neckMatrix_cut hβ).test_θ _ _).trans (by rw [r1, r2])
    · refine (val_shN hk (-(R / 2)) _ (σ - R / 2, τ)).trans ?_
      rw [show ((σ - R / 2, τ) : ℝ × ℝ).1 - -(R / 2) = σ by change σ - R / 2 - -(R / 2) = σ; ring]
      exact (cm (neckMatrix_cut hβ).test_ρ (neckMatrix_cut hβ).test_θ _ _).trans (by rw [r1, r2])
  -- the two ends together
  have key : ∀ y : ℝ × ℝ, |y.1 - R / 2| < 1 → g true y = (1 / 2 : ℝ) • frF 𝔏.F ϑ₁ ϑ₂ hk Z true y ∧ g false ((R, glTwist (N.a v)) - y) = (1 / 2 : ℝ) • frF 𝔏.F ϑ₁ ϑ₂ hk Z false ((R, glTwist (N.a v)) - y) := fun y hy => by
    have hy2 := abs_lt.1 hy
    have hyR : y.1 ∈ Ioo 0 (glLength (N.a v)) := ⟨by linarith, by linarith⟩
    obtain ⟨g1, g2⟩ := neckN_rep hℓ hβ hC hc hv ha hf hg hyR
    set σ := y.1 - R / 2 with hσ
    have es : y.1 = σ + R / 2 := by rw [hσ]; ring
    have es' : y.1 - R = σ - R / 2 := by rw [hσ]; ring
    obtain ⟨z1, z2⟩ := m1 σ (y.2 + ϑ₁)
    rw [Psi_one (by linarith : |σ| ≤ 3), one_smul, ← es, ← es'] at z1 z2
    obtain ⟨d1, d2⟩ := deriv_cut hβ σ
    have hy' : |((R, glTwist (N.a v)) - y : ℝ × ℝ).1 - R / 2| < 1 := by
      rw [show ((R, glTwist (N.a v)) - y : ℝ × ℝ).1 - R / 2 = -(y.1 - R / 2) by simp only [Prod.fst_sub]; ring, abs_neg]; exact hy
    have f1 : f true y = vecE ι (𝔏.F.G (y.2 + ϑ₁) (Mdl.val hk1 u.1 (y.1, y.2 + ϑ₁))) := hu true y hy
    have f2 : f false ((R, glTwist (N.a v)) - y) = vecE ι (𝔏.F.G (y.2 + ϑ₁) (Mdl.val hk1 u.2 (y.1 - R, y.2 + ϑ₁))) := (hu false _ hy').trans (frF_false (N := N) hϑ 𝔏.F hk1 u y)
    refine ⟨g1.trans ?_, g2.trans ?_⟩
    · change _ = (1 / 2 : ℝ) • vecE ι (𝔏.F.G (y.2 + ϑ₁) (Mdl.val hk Z.1 (y.1, y.2 + ϑ₁)))
      rw [z1, d1, d2, hmean, f1, f2]
      simp only [map_add, map_sub, map_smul]
      module
    · rw [frF_false (N := N) hϑ 𝔏.F hk Z y, z2, d1, d2, hmean, f1, f2]
      simp only [map_add, map_sub, map_smul]
      module
  -- all points
  rcases lt_or_ge |y.1 - R / 2| 1 with hs | hs
  · cases b
    · have hs' : |((R, glTwist (N.a v)) - y : ℝ × ℝ).1 - R / 2| < 1 := by
        rw [show ((R, glTwist (N.a v)) - y : ℝ × ℝ).1 - R / 2 = -(y.1 - R / 2) by simp only [Prod.fst_sub]; ring, abs_neg]; exact hs
      have := (key _ hs').2
      rwa [sub_sub_cancel] at this
    · exact (key y hs).1
  · rw [neckN_near hℓ hβ hC hc hv ha hg b hy hs]
    have dz : ∀ σ : ℝ, 1 ≤ |σ| → deriv ρ σ = 0 ∧ deriv θ σ = 0 := fun σ hσ => by
      obtain ⟨d1, d2⟩ := deriv_cut hβ σ
      rw [hβ.deriv_eq_zero_of hσ] at d1 d2
      exact ⟨by rw [d1]; ring, by rw [d2]; ring⟩
    cases b
    · obtain ⟨d1, d2⟩ := dz (R / 2 - y.1) (by rw [abs_sub_comm]; exact hs)
      have z := (m1 (R / 2 - y.1) (-(y.2 + ϑ₂))).2
      rw [d1, d2, show R / 2 - y.1 - R / 2 = -y.1 by ring, zero_smul, zero_smul, sub_zero] at z
      change (0 : SFT.Orbit.Tgt ι) = (1 / 2 : ℝ) • vecE ι (𝔏.F.G (-(y.2 + ϑ₂)) (Mdl.val hk Z.2 (-y.1, -(y.2 + ϑ₂))))
      rw [z, map_zero, map_zero, smul_zero]
    · obtain ⟨d1, d2⟩ := dz (y.1 - R / 2) hs
      have z := (m1 (y.1 - R / 2) (y.2 + ϑ₁)).1
      rw [d1, d2, show y.1 - R / 2 + R / 2 = y.1 by ring, zero_smul, zero_smul, add_zero] at z
      change (0 : SFT.Orbit.Tgt ι) = (1 / 2 : ℝ) • vecE ι (𝔏.F.G (y.2 + ϑ₁) (Mdl.val hk Z.1 (y.1, y.2 + ϑ₁)))
      rw [z, map_zero, map_zero, smul_zero]

end Main

end SFT.Filler
