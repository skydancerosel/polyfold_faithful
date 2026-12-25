import SFT.Building.FormNecks

/-!
# The transport of forms on the necks and at the punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the proof
of Proposition 3.39; the change of the coordinates on a neck is that of Theorem 5.1 there.

In the polar coordinates of a neck of `S'` with the parameter `a'` the glued form on the neck of `S` with the parameter `a` has the value
`(∂_s σ)₁ W(σ) - (∂_s σ)₂ J₀ W(σ)` on `∂_s`, where `W = ⊕̂_a(ξ)(∂_s)` and `σ` is the change of the coordinates. With the factor `β'(s - R'/2 - 2)` this is the representative of the form which
is fixed by the hat retraction. At a puncture `a = a' = 0`.

* `IsNeckMap`: the map `σ`; **`exists_neckMap`**: it exists for `z ↦ z exp(A(t) + U(t, z, c'/z))`, uniformly for `a' → 0`.
* `neckForm`: the formula for the transported form; **`IsNeckMap.isTransferOn`**: it is sc-smooth near `a' = 0`, for both filtrations.
* **`IsNeckMap.neckForm_eq`**, `IsNeckMap.neckForm_eq_zero`, `IsNeckMap.neckForm_far`: the values of the formula; `exists_isTransferOn_neck`: an example.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck GWMemoir.Reparam255 GWMemoir.Comp51

noncomputable section

namespace SFT

/-! ## 1. The change of the coordinates -/

section NeckMap

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The change of the coordinates on a neck**: the maps `σ_t = Ψ(t, ·)`, `t ∈ B`, satisfy the hypotheses of Theorem 5.1 and are given by `z ↦ z exp(A(t) + U(t, z, c'/z))` for `s ≥ T₁` and, if
`a' ≠ 0`, `s ≤ R'/2 + 3`. For these `s` the image has first coordinate `≥ T₀`, and `≤ R/2 + M` if `R' ≤ R + C`. -/
structure IsNeckMap (A : P → ℂ) (U : P × (ℂ × ℂ) → ℂ) (a' : P → ℂ) (B : Set P) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (M : ℕ) (T₀ T₁ C : ℝ) : Prop where
  hyp : c51_MapHyp B Ψ
  nonneg : 0 ≤ T₁
  small : ∀ t ∈ B, ‖a' t‖ < 1 / 4
  formula : ∀ t ∈ B, ∀ p : ℝ × ℝ, T₁ ≤ p.1 → (a' t ≠ 0 → p.1 ≤ glLength (a' t) / 2 + 3) → T₀ ≤ (Ψ (t, p)).1 ∧
    expPolar (Ψ (t, p)) = expPolar p * Complex.exp (A t + U (t, (expPolar p, gluingConst (a' t) / expPolar p)))
  le : ∀ t ∈ B, ∀ p : ℝ × ℝ, T₁ ≤ p.1 → a' t ≠ 0 → p.1 ≤ glLength (a' t) / 2 + 3 → ∀ R, glLength (a' t) ≤ R + C → (Ψ (t, p)).1 ≤ R / 2 + M

/-- **The maps exist** near a parameter `t₀` with `a'(t₀) = 0`. -/
theorem exists_neckMap {A : P → ℂ} {U : P × (ℂ × ℂ) → ℂ} {a' : P → ℂ} {t₀ : P} (hA : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ A t) (hU : ∀ᶠ z in 𝓝 (t₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z)
    (hU0 : ∀ᶠ t in 𝓝 t₀, U (t, 0) = 0) (ha' : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ a' t) (h0 : a' t₀ = 0) (T₀ C : ℝ) {N : Set P} (hN : N ∈ 𝓝 t₀) :
    ∃ (B : Set P) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (M : ℕ) (T₁ : ℝ), IsOpen B ∧ t₀ ∈ B ∧ B ⊆ N ∧ T₀ ≤ T₁ ∧ IsNeckMap A U a' B Ψ M T₀ T₁ C := by
  have n1 : ∀ᶠ t in 𝓝 t₀, ‖a' t‖ < 1 / 4 := (ha'.self_of_nhds.continuousAt.norm).eventually (gt_mem_nhds (by beta_reduce; rw [h0, norm_zero]; norm_num))
  obtain ⟨d, hd, hS⟩ := exists_normalForm ha' h0 hA hU hU0 (Δ := 3) (ρ := 1) (by norm_num) one_pos (N := N ∩ {t | ‖a' t‖ < 1 / 4}) (inter_mem hN n1)
  set D : ℝ := ‖d t₀‖ with hD
  obtain ⟨S, hS0, η, hη, r, hrN, hNF, hr⟩ := hS (|T₀| + D + 2)
  obtain ⟨M, hM⟩ := exists_nat_ge (|C| + 5 + D)
  have n2 : ∀ᶠ t in 𝓝 t₀, ‖d t‖ < D + 1 := hd.continuous.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨B, hBs, hB, htB⟩ := _root_.mem_nhds_iff.1 (inter_mem (ball_mem_nhds t₀ hη) n2)
  have hD0 : 0 ≤ D := norm_nonneg _
  have hpos : 0 ≤ S := by have := abs_nonneg T₀; linarith
  have hmap : c51_MapHyp B (c51_nf d r) := by
    have h := hNF.mapHyp
    have hs : B ⊆ ball t₀ η := fun t ht => (hBs ht).1
    exact ⟨hB, h.smooth, h.per, fun p hp => h.inj p (hs hp), fun n p hp => h.bdd n p (hs hp), fun p hp => h.det p (hs hp), fun p hp => h.disp p (hs hp)⟩
  have e2 : ∀ t ∈ B, ∀ p : ℝ × ℝ, |(c51_nf d r (t, p)).1 - p.1| ≤ D + 2 := fun t ht p => by
    have h1 := (norm_fst_le (d t)).trans (le_of_lt (hBs ht).2)
    have h2 := (norm_fst_le (r (t, p))).trans ((hr t (hBs ht).1).1 p)
    rw [Real.norm_eq_abs] at h1 h2
    have e : (c51_nf d r (t, p)).1 - p.1 = (d t).1 + (r (t, p)).1 := by simp only [c51_nf, Prod.fst_add]; ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith)
  refine ⟨B, c51_nf d r, M, S, hB, htB, fun t ht => (hrN (hBs ht).1).1, by linarith [le_abs_self T₀], hmap, hpos, fun t ht => (hrN (hBs ht).1).2, fun t ht p hp hp' => ⟨?_, ((hr t (hBs ht).1).2 p hp hp').2.2⟩,
    fun t ht p _ _ hp' R hR => ?_⟩
  · have := abs_le.1 (e2 t ht p); linarith [le_abs_self T₀]
  · have := abs_le.1 (e2 t ht p); linarith [le_abs_self C, abs_nonneg C]

end NeckMap

/-! ## 2. The formula -/

section Formula

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The value on `∂_s`** of the transported form: `F₁`, `F₂` are the values of the form at the two points of the neck of `S`, in the coordinates `(s, t)` and `(R - s, ϑ - t)`. -/
def neckDs (β β' : ℝ → ℝ) (M : ℕ) (J₀ : F →L[ℝ] F) (σ : ℝ × ℝ → ℝ × ℝ) (a a' : ℂ) (F₁ F₂ : ℝ × ℝ → F) (p : ℝ × ℝ) : F :=
  endWt β' a' p.1 • conjMul J₀ ⟨(fderiv ℝ σ p (1, 0)).1, (fderiv ℝ σ p (1, 0)).2⟩ (wideGlue β M a F₁ F₂ (σ p))

lemma wideGlue_add (β : ℝ → ℝ) (M : ℕ) (a : ℂ) (F₁ F₂ G₁ G₂ : ℝ × ℝ → F) (p : ℝ × ℝ) : wideGlue β M a (F₁ + G₁) (F₂ + G₂) p = wideGlue β M a F₁ F₂ p + wideGlue β M a G₁ G₂ p := by
  by_cases h : a = 0
  · simp only [wideGlue, if_pos h, Pi.add_apply]
  · simp only [wideGlue, if_neg h, Pi.add_apply, smul_add]; abel

lemma wideGlue_smul (β : ℝ → ℝ) (M : ℕ) (a : ℂ) (r : ℝ) (F₁ F₂ : ℝ × ℝ → F) (p : ℝ × ℝ) : wideGlue β M a (r • F₁) (r • F₂) p = r • wideGlue β M a F₁ F₂ p := by
  by_cases h : a = 0
  · simp only [wideGlue, if_pos h, Pi.smul_apply]
  · simp only [wideGlue, if_neg h, Pi.smul_apply, smul_add, smul_comm _ r]

lemma continuous_wideGlue' {β : ℝ → ℝ} (hβ : IsCutoff β) {M : ℕ} {a : ℂ} {F₁ F₂ : ℝ × ℝ → F} (h₁ : Continuous F₁) (h₂ : Continuous F₂) : Continuous (wideGlue β M a F₁ F₂) := by
  by_cases h : a = 0
  · have e : wideGlue β M a F₁ F₂ = F₁ := funext fun p => by rw [wideGlue, if_pos h]
    rw [e]; exact h₁
  · have e : wideGlue β M a F₁ F₂ = fun p => β (p.1 - glLength a / 2) • F₁ p + wideCut β M (p.1 - glLength a / 2) • F₂ (glLength a - p.1, glTwist a - p.2) := funext fun p => by rw [wideGlue, if_neg h]
    rw [e]
    have hb : Continuous β := hβ.smooth.continuous
    have hw : Continuous (wideCut β M) := (contDiff_wideCut hβ M).continuous
    fun_prop

variable {X X' : NodedSurface}

/-- **The transported form on a neck**, as a linear map of the form `η` on `S`: `φ₁`, `φ₂` are discs at the two points of the neck of `S`, `b₁`, `b₂` cut-off functions, and `ψ` is a disc on `S'`. At a
puncture `b₂ = 0`. -/
def neckForm (X X' : NodedSurface) (β β' : ℝ → ℝ) (M : ℕ) (J₀ : F →L[ℝ] F) (φ₁ φ₂ : OpenPartialHomeomorph X.S ℂ) (b₁ b₂ : ℝ → ℝ) (ψ : OpenPartialHomeomorph X'.S ℂ) (σ : ℝ × ℝ → ℝ × ℝ) (a a' : ℂ) :
    (X.S → E2 →L[ℝ] F) →ₗ[ℝ] X'.S → E2 →L[ℝ] F :=
  (endForm X' J₀ ψ).comp (show (X.S → E2 →L[ℝ] F) →ₗ[ℝ] ℝ × ℝ → F from
    { toFun := fun η => neckDs β β' M J₀ σ a a' (readVal φ₁ b₁ η) (-readVal φ₂ b₂ η)
      map_add' := fun η η' => funext fun p => by
        have e : ∀ (φ : OpenPartialHomeomorph X.S ℂ) (b : ℝ → ℝ), readVal φ b (η + η') = readVal φ b η + readVal φ b η' := fun φ b => funext fun q => by simp [readVal]
        rw [e, e, neg_add, Pi.add_apply]; simp only [neckDs, wideGlue_add, map_add, smul_add]
      map_smul' := fun r η => funext fun p => by
        have e : ∀ (φ : OpenPartialHomeomorph X.S ℂ) (b : ℝ → ℝ), readVal φ b (r • η) = r • readVal φ b η := fun φ b => funext fun q => by simp [readVal, smul_comm _ r]
        rw [e, e, ← smul_neg, Pi.smul_apply]; simp only [neckDs, wideGlue_smul, map_smul, RingHom.id_apply]; rw [smul_comm] })

lemma neckForm_apply (β β' : ℝ → ℝ) (M : ℕ) (J₀ : F →L[ℝ] F) (φ₁ φ₂ : OpenPartialHomeomorph X.S ℂ) (b₁ b₂ : ℝ → ℝ) (ψ : OpenPartialHomeomorph X'.S ℂ) (σ : ℝ × ℝ → ℝ × ℝ) (a a' : ℂ) (η : X.S → E2 →L[ℝ] F) :
    neckForm X X' β β' M J₀ φ₁ φ₂ b₁ b₂ ψ σ a a' η = endForm X' J₀ ψ (neckDs β β' M J₀ σ a a' (readVal φ₁ b₁ η) (-readVal φ₂ b₂ η)) := rfl

end Formula

/-! ## 3. The formula is sc-smooth -/

section Smooth

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') {A : P → ℂ} {U : P × (ℂ × ℂ) → ℂ} {a a' : P → ℂ} {B : Set P} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} {M : ℕ} {T₀ T₁ C : ℝ}

section Val

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Z : ScBanach} {k : ℕ} {O : Set (Z 0)} {θ : Z 0 → P} {F₁ F₂ : Z 0 → ℝ × ℝ → F}

include hβ hβ' in
/-- **The values on `∂_s` are an sc-smooth family of functions on the cylinder**, through `a = 0`. -/
theorem IsNeckMap.isScCyl (h : IsNeckMap A U a' B Ψ M T₀ T₁ C) (hO : IsScDomain Z O) (hθ : IsScSmooth (F := ScBanach.const P) O θ) (hθB : ∀ x ∈ O, θ x ∈ B) (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a')
    (ha1 : ∀ t ∈ B, ‖a t‖ < 1 / 2) (h₁ : IsScCyl δ h0 hmono k O F₁) (h₂ : IsScCyl δ h0 hmono k O F₂) (p₁ : ∀ x ∈ O, ∀ s t, F₁ x (s, t + 1) = F₁ x (s, t)) (p₂ : ∀ x ∈ O, ∀ s t, F₂ x (s, t + 1) = F₂ x (s, t)) :
    IsScCyl δ h0 hmono k O fun x => neckDs β β' M J₀ (fun p => Ψ (θ x, p)) (a (θ x)) (a' (θ x)) (F₁ x) (F₂ x) := by
  have sa := isScSmooth_contDiff_comp hO hθ ha
  have sa' := isScSmooth_contDiff_comp hO hθ ha'
  have hG := h₁.wideGlue hβ hO sa (fun x hx => ha1 _ (hθB x hx)) h₂ p₂ M
  have pG : ∀ x ∈ O, ∀ s t, wideGlue β M (a (θ x)) (F₁ x) (F₂ x) (s, t + 1) = wideGlue β M (a (θ x)) (F₁ x) (F₂ x) (s, t) := fun x hx s t => wideGlue_periodic (p₁ x hx) (p₂ x hx) s t
  have m1 := hG.compCylMul hO pG hθ hθB (c51_MapHyp.fderivHyp h.hyp (1, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have m2 := (hG.compCylMul hO pG hθ hθB (c51_MapHyp.fderivHyp h.hyp (1, 0) (ContinuousLinearMap.snd ℝ ℝ ℝ))).clm (-J₀)
  refine ((m1.add hO m2).lowAt hO sa' (fun x hx => (h.small _ (hθB x hx)).trans (by norm_num)) hβ' 2).congr fun x _ => funext fun p => ?_
  have e : conjMul J₀ ⟨(fderiv ℝ (fun p => Ψ (θ x, p)) p (1, 0)).1, (fderiv ℝ (fun p => Ψ (θ x, p)) p (1, 0)).2⟩ (wideGlue β M (a (θ x)) (F₁ x) (F₂ x) (Ψ (θ x, p))) =
      (fderiv ℝ (fun p => Ψ (θ x, p)) p (1, 0)).1 • wideGlue β M (a (θ x)) (F₁ x) (F₂ x) (Ψ (θ x, p)) +
        (-J₀) ((fderiv ℝ (fun p => Ψ (θ x, p)) p (1, 0)).2 • wideGlue β M (a (θ x)) (F₁ x) (F₂ x) (Ψ (θ x, p))) := by
    rw [conjMul_apply, map_smul, _root_.neg_apply, smul_neg, sub_eq_add_neg]
  by_cases h1 : a' (θ x) = 0
  · simp only [neckDs, endWt, if_pos h1, one_smul]; exact e.symm
  · simp only [neckDs, endWt, if_neg h1]; exact congrArg _ e.symm

end Val

include hβ hβ' in
lemma IsNeckMap.continuous (h : IsNeckMap A U a' B Ψ M T₀ T₁ C) (t : P) (b b' : ℂ) {F₁ F₂ : ℝ × ℝ → F} (c₁ : Continuous F₁) (c₂ : Continuous F₂) :
    Continuous (neckDs β β' M J₀ (fun p => Ψ (t, p)) b b' F₁ F₂) := by
  have hs : ContDiff ℝ ∞ fun p => Ψ (t, p) := h.hyp.smooth.comp (contDiff_const.prodMk contDiff_id)
  have h1 : Continuous fun p => fderiv ℝ (fun p => Ψ (t, p)) p (1, 0) := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : Continuous fun p => (⟨(fderiv ℝ (fun p => Ψ (t, p)) p (1, 0)).1, (fderiv ℝ (fun p => Ψ (t, p)) p (1, 0)).2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp h1
  exact ((continuous_endWt hβ' b').comp continuous_fst).smul (((conjMul J₀).continuous.comp h2).clm_apply ((continuous_wideGlue' hβ c₁ c₂).comp hs.continuous))

lemma IsNeckMap.periodic (h : IsNeckMap A U a' B Ψ M T₀ T₁ C) (t : P) (b b' : ℂ) {F₁ F₂ : ℝ × ℝ → F} (p₁ : ∀ s t, F₁ (s, t + 1) = F₁ (s, t)) (p₂ : ∀ s t, F₂ (s, t + 1) = F₂ (s, t)) (s u : ℝ) :
    neckDs β β' M J₀ (fun p => Ψ (t, p)) b b' F₁ F₂ (s, u + 1) = neckDs β β' M J₀ (fun p => Ψ (t, p)) b b' F₁ F₂ (s, u) := by
  have e1 := (c51_MapHyp.fderivHyp h.hyp (1, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ)).per_b t s u
  have e2 := (c51_MapHyp.fderivHyp h.hyp (1, 0) (ContinuousLinearMap.snd ℝ ℝ ℝ)).per_b t s u
  have e3 : wideGlue β M b F₁ F₂ (Ψ (t, (s, u + 1))) = wideGlue β M b F₁ F₂ (Ψ (t, (s, u))) := by
    rw [h.hyp.per]
    exact (congrArg (wideGlue β M b F₁ F₂) (Prod.ext (add_zero _) rfl : Ψ (t, (s, u)) + (0, 1) = ((Ψ (t, (s, u))).1, (Ψ (t, (s, u))).2 + 1))).trans (wideGlue_periodic p₁ p₂ (Ψ (t, (s, u))).1 (Ψ (t, (s, u))).2)
  simp only [neckDs, e3]
  congr 3
  exact Complex.ext e1 e2

variable {X X' : NodedSurface} (hJ : ∀ v, J₀ (J₀ v) = -v) {W : EndSystem X} {W' : EndSystem X'} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {φ₁ φ₂ : OpenPartialHomeomorph X.S ℂ} {z₁ z₂ : X.S} {b₁ b₂ : ℝ → ℝ} {s₁ s₂ : ℝ} {ψ : OpenPartialHomeomorph X'.S ℂ} {z' : X'.S} {t₀ : P}

lemma IsReadCut.raise {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S} {δ : ℕ → ℝ} {b : ℝ → ℝ} {s : ℝ} (h : IsReadCut W φ c δ b s) : IsReadCut W.raise φ c (fun m => δ (m + 1)) b s :=
  ⟨h.hol, h.smooth, h.zero, h.mem, h.end_.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, fun m => h2 (m + 1), h3⟩⟩

include hβ hβ' in
theorem IsNeckMap.isLocalFamilyOn (h : IsNeckMap A U a' B Ψ M T₀ T₁ C) (ht₀ : t₀ ∈ B) (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a') (ha1 : ∀ t ∈ B, ‖a t‖ < 1 / 2)
    (hψ : W'.IsDisk ψ z') (hz : z' ∈ W'.pts) (h₁ : IsReadCut W φ₁ z₁ (fun m => W'.w m z') b₁ s₁) (h₂ : IsReadCut W φ₂ z₂ (fun m => W'.w m z') b₂ s₂) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ3 : ℓ ≤ 3) :
    ∃ O, IsLocalFamilyOn W' J₀ ℓ δ h0 hmono (transferFam hJ W ℓ hℓ fun t => neckForm X X' β β' M J₀ φ₁ φ₂ b₁ b₂ ψ (fun p => Ψ (t, p)) (a t) (a' t)) ((t₀, 0) : P × (W.cform hJ ℓ hℓ) 0) O (endDisc ψ T₁) := by
  set Z := (ScBanach.const P).prod (W.cform hJ ℓ hℓ)
  have ho : IsOpen (B ×ˢ (univ : Set ((W.cform hJ ℓ hℓ) 0))) := h.hyp.isOpen.prod isOpen_univ
  have hd := isScDomain_open (X := Z) ho
  have hθ : IsScSmooth (E := Z) (F := ScBanach.const P) (B ×ˢ (univ : Set ((W.cform hJ ℓ hℓ) 0))) fun x => x.1 := ((ScBanach.const P).prodFstOp _).isScSmooth hd
  have hu : IsScSmooth (E := Z) (F := W.cform hJ ℓ hℓ) (B ×ˢ (univ : Set ((W.cform hJ ℓ hℓ) 0))) fun x => x.2 := ((ScBanach.const P).prodSndOp _).isScSmooth hd
  have k1 := h₁.isScCyl (EndSystem.EndBundle.const W J₀ hJ) hℓ (h0 := W'.w_nonneg 0 z') (hmono := W'.mono z') hd hu
  have k2 := (h₂.isScCyl (EndSystem.EndBundle.const W J₀ hJ) hℓ (h0 := W'.w_nonneg 0 z') (hmono := W'.mono z') hd hu).clm (-ContinuousLinearMap.id ℝ F)
  have c1 := fun v => h₁.continuous (EndSystem.EndBundle.const W J₀ hJ) hℓ (W'.w_nonneg 0 z') (W'.mono z') v
  have c2 := fun v => (h₂.continuous (EndSystem.EndBundle.const W J₀ hJ) hℓ (W'.w_nonneg 0 z') (W'.mono z') v).neg
  have e1 : ∀ (η : X.S → E2 →L[ℝ] F) s t, readVal φ₁ b₁ η (s, t + 1) = readVal φ₁ b₁ η (s, t) := fun η s t => readVal_add_one _ _ _ _ _
  have e2 : ∀ (η : X.S → E2 →L[ℝ] F) s t, (-readVal φ₂ b₂ η) (s, t + 1) = (-readVal φ₂ b₂ η) (s, t) := fun η s t => congrArg Neg.neg (readVal_add_one _ _ _ _ _)
  refine ⟨B ×ˢ univ, isLocalFamilyOn_endForm (Z := Z) hJ hℓ hℓ3 hψ hz (G := fun x : Z 0 => neckDs β β' M J₀ (fun p => Ψ (x.1, p)) (a x.1) (a' x.1) (readVal φ₁ b₁ fun y => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 y x.2)
    (-readVal φ₂ b₂ fun y => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 y x.2)) ho (mk_mem_prod ht₀ (mem_univ _)) ?_ (fun x _ => h.continuous hβ hβ' _ _ _ (c1 _) (c2 _)) (fun x _ => h.periodic _ _ _ (e1 _) (e2 _)) h.nonneg⟩
  exact h.isScCyl hβ hβ' hd hθ (fun x hx => hx.1) ha ha' ha1 k1 (k2.congr fun x _ => funext fun p => by simp) (fun x _ => e1 _) (fun x _ => e2 _)

include hβ hβ' in
/-- **The transported form on a neck is an sc-smooth formula** near a parameter with `a' = 0`, for both filtrations. -/
theorem IsNeckMap.isTransferOn (h : IsNeckMap A U a' B Ψ M T₀ T₁ C) (ht₀ : t₀ ∈ B) (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a') (ha1 : ∀ t ∈ B, ‖a t‖ < 1 / 2)
    (hψ : W'.IsDisk ψ z') (hz : z' ∈ W'.pts) (h₁ : IsReadCut W φ₁ z₁ (fun m => W'.w m z') b₁ s₁) (h₂ : IsReadCut W φ₂ z₂ (fun m => W'.w m z') b₂ s₂) :
    IsTransferOn hJ δ h0 hmono W W' (fun t => neckForm X X' β β' M J₀ φ₁ φ₂ b₁ b₂ ψ (fun p => Ψ (t, p)) (a t) (a' t)) t₀ (endDisc ψ T₁) :=
  ⟨isOpen_endDisc _, h.isLocalFamilyOn hβ hβ' hJ ht₀ ha ha' ha1 hψ hz h₁ h₂ le_rfl (Nat.le_succ 2),
    h.isLocalFamilyOn hβ hβ' hJ (W := W.raise) (W' := W'.raise) ht₀ ha ha' ha1 ⟨hψ.hol, hψ.target, hψ.sep⟩ hz h₁.raise h₂.raise (Nat.le_succ 2) le_rfl⟩

end Smooth

/-! ## 4. The values, and the cut-off functions -/

section Values

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {β β' : ℝ → ℝ}

/-- **The cut-off function for a disc at a point of `W`**: `0` for `s ≤ 0` and `1` for `s ≥ 1`. -/
theorem isReadCut_disk {φ : OpenPartialHomeomorph X.S ℂ} {z : X.S} (h : W.IsDisk φ z) (hz : z ∈ W.pts) {δ : ℕ → ℝ} (hw : ∀ m, δ m ≤ W.w m z) : IsReadCut W φ z δ Real.smoothTransition 0 :=
  ⟨h.hol, Real.smoothTransition.contDiff, fun _ hs => Real.smoothTransition.zero_of_nonpos hs, fun _ hp _ => ⟨h.expPolar_mem hp, h.polar_notMem hp⟩,
    Or.inr ⟨hz, hw, 1, fun _ hs => Real.smoothTransition.one_of_one_le hs⟩⟩

/-- The cut-off function `0`, for the punctures. -/
theorem isReadCut_zero {φ : OpenPartialHomeomorph X.S ℂ} {z : X.S} (h : X.IsHolChart φ z) (δ : ℕ → ℝ) : IsReadCut W φ z δ (fun _ => 0) 0 :=
  ⟨h, contDiff_const, fun _ _ => rfl, fun _ _ hp => absurd hp (by simp [tsupport]), Or.inl ⟨0, fun _ _ => rfl⟩⟩

lemma readVal_of_one_le {φ : OpenPartialHomeomorph X.S ℂ} (η : X.S → E2 →L[ℝ] F) {p : ℝ × ℝ} (hp : 1 ≤ p.1) : readVal φ Real.smoothTransition η p = η (X.polar φ p) (X.ds φ (X.polar φ p)) := by
  rw [readVal, Real.smoothTransition.one_of_one_le hp, one_smul]

variable {A : P → ℂ} {U : P × (ℂ × ℂ) → ℂ} {a' : P → ℂ} {B : Set P} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ} {M : ℕ} {T₀ T₁ C : ℝ} {φ₁ φ₂ : OpenPartialHomeomorph X.S ℂ}
  {ψ : OpenPartialHomeomorph X'.S ℂ} {z' y : X'.S} {t : P} {p : ℝ × ℝ} {η : X.S → E2 →L[ℝ] F} {η' : E2 →L[ℝ] F}

/-- **The formula at a neck**: if the anti-linear form `η'` at `y = (s, t)` has on `∂_s` the value `β'(s - R'/2 - 2) · (T σ)^*(⊕̂_a η)`, with `⊕̂_a η(∂_s)(q) = β(q₁ - R/2) η(∂_s)(q) - (1 - β(q₁ - R/2)) η(∂_s)(R - q₁, ϑ - q₂)`
and `q = σ(s, t)`, then `η'` is the value of `neckForm` at `y`. -/
theorem IsNeckMap.neckForm_eq (h : IsNeckMap A U a' B Ψ M T₀ T₁ C) (hβ : IsCutoff β) (ht : t ∈ B) (hT : 1 ≤ T₀) (hψ : X'.IsHolChart ψ z') (hy : y ∈ ψ.source) (hp : ψ y = expPolar p) (hp₁ : T₁ ≤ p.1)
    (hη' : ∀ v, η' (X'.j.J y v) = -J₀ (η' v)) {a : ℂ} (ha : a ≠ 0) (ha' : a' t ≠ 0) (hR : glLength (a' t) ≤ glLength a + C) (hM : 2 * M + 2 ≤ glLength a)
    (hs : p.1 ≤ glLength (a' t) / 2 + 3)
    (hv : η' (X'.ds ψ y) = β' (p.1 - glLength (a' t) / 2 - 2) • conjMul J₀ ⟨(fderiv ℝ (fun p => Ψ (t, p)) p (1, 0)).1, (fderiv ℝ (fun p => Ψ (t, p)) p (1, 0)).2⟩
      (β ((Ψ (t, p)).1 - glLength a / 2) • η (X.polar φ₁ (Ψ (t, p))) (X.ds φ₁ (X.polar φ₁ (Ψ (t, p)))) -
        (1 - β ((Ψ (t, p)).1 - glLength a / 2)) • η (X.polar φ₂ (glLength a - (Ψ (t, p)).1, glTwist a - (Ψ (t, p)).2)) (X.ds φ₂ (X.polar φ₂ (glLength a - (Ψ (t, p)).1, glTwist a - (Ψ (t, p)).2))))) :
    neckForm X X' β β' M J₀ φ₁ φ₂ Real.smoothTransition Real.smoothTransition ψ (fun p => Ψ (t, p)) a (a' t) η y = η' := by
  have e1 : ∀ s u, readVal φ₁ Real.smoothTransition η (s, u + 1) = readVal φ₁ Real.smoothTransition η (s, u) := fun s u => readVal_add_one _ _ _ _ _
  have e2 : ∀ s u, (-readVal φ₂ Real.smoothTransition η) (s, u + 1) = (-readVal φ₂ Real.smoothTransition η) (s, u) := fun s u => congrArg Neg.neg (readVal_add_one _ _ _ _ _)
  refine endForm_eq hψ hy (h.periodic t a (a' t) e1 e2) hp hη' ?_
  have h1 := (h.formula t ht p hp₁ fun _ => hs).1
  have h2 := h.le t ht p hp₁ ha' hs _ hR
  rw [hv, neckDs, endWt, if_neg ha', wideGlue_eq hβ ha h2, readVal_of_one_le η (hT.trans h1), Pi.neg_apply, readVal_of_one_le η (by dsimp only; linarith), smul_neg, ← sub_eq_add_neg]

/-- **The formula at a node with `a = a' = 0` and at a puncture**. -/
theorem IsNeckMap.neckForm_eq_zero (h : IsNeckMap A U a' B Ψ M T₀ T₁ C) (ht : t ∈ B) (hT : 1 ≤ T₀) (hψ : X'.IsHolChart ψ z') (hy : y ∈ ψ.source) (hp : ψ y = expPolar p) (hp₁ : T₁ ≤ p.1)
    (hη' : ∀ v, η' (X'.j.J y v) = -J₀ (η' v)) (ha' : a' t = 0) (b₂ : ℝ → ℝ)
    (hv : η' (X'.ds ψ y) = conjMul J₀ ⟨(fderiv ℝ (fun p => Ψ (t, p)) p (1, 0)).1, (fderiv ℝ (fun p => Ψ (t, p)) p (1, 0)).2⟩ (η (X.polar φ₁ (Ψ (t, p))) (X.ds φ₁ (X.polar φ₁ (Ψ (t, p)))))) :
    neckForm X X' β β' M J₀ φ₁ φ₂ Real.smoothTransition b₂ ψ (fun p => Ψ (t, p)) 0 (a' t) η y = η' := by
  have e1 : ∀ s u, readVal φ₁ Real.smoothTransition η (s, u + 1) = readVal φ₁ Real.smoothTransition η (s, u) := fun s u => readVal_add_one _ _ _ _ _
  have e2 : ∀ s u, (-readVal φ₂ b₂ η) (s, u + 1) = (-readVal φ₂ b₂ η) (s, u) := fun s u => congrArg Neg.neg (readVal_add_one _ _ _ _ _)
  refine endForm_eq hψ hy (h.periodic t 0 (a' t) e1 e2) hp hη' ?_
  have h1 := (h.formula t ht p hp₁ fun h' => absurd ha' h').1
  rw [hv, neckDs, endWt, if_pos ha', wideGlue, if_pos rfl, readVal_of_one_le η (hT.trans h1), one_smul]

/-- **At a neck of `S'` for `s ≥ R'/2 + 3`** the value is `0`. -/
theorem IsNeckMap.neckForm_far (h : IsNeckMap A U a' B Ψ M T₀ T₁ C) (hβ' : IsCutoff β') (hψ : X'.IsHolChart ψ z') (hy : y ∈ ψ.source) (hp : ψ y = expPolar p) {a : ℂ} (ha' : a' t ≠ 0)
    (hs : glLength (a' t) / 2 + 3 ≤ p.1) (b₁ b₂ : ℝ → ℝ) : neckForm X X' β β' M J₀ φ₁ φ₂ b₁ b₂ ψ (fun p => Ψ (t, p)) a (a' t) η y = 0 := by
  have e1 : ∀ s u, readVal φ₁ b₁ η (s, u + 1) = readVal φ₁ b₁ η (s, u) := fun s u => readVal_add_one _ _ _ _ _
  have e2 : ∀ s u, (-readVal φ₂ b₂ η) (s, u + 1) = (-readVal φ₂ b₂ η) (s, u) := fun s u => congrArg Neg.neg (readVal_add_one _ _ _ _ _)
  refine endForm_eq hψ hy (h.periodic t a (a' t) e1 e2) hp (fun v => by simp) ?_
  rw [neckDs, endWt_eq_zero hβ' ha' hs, zero_smul]; rfl

/-- **An example**: the parameter `a' ∈ ℂ` itself near `0`, with `A = 0` and `U = 0`. For every disc at a point of `W` and every complex structure `J₀` the formula with these data is sc-smooth. -/
theorem exists_isTransferOn_neck (hJ : ∀ v, J₀ (J₀ v) = -v) (hβ : IsCutoff β) (hβ' : IsCutoff β') {φ : OpenPartialHomeomorph X.S ℂ} {z : X.S} (h : W.IsDisk φ z) (hz : z ∈ W.pts) {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ (B : Set ℂ) (Ψ : ℂ × (ℝ × ℝ) → ℝ × ℝ) (M : ℕ) (T₁ : ℝ), IsOpen B ∧ (0 : ℂ) ∈ B ∧ IsNeckMap (fun _ => 0) (fun _ => 0) id B Ψ M 1 T₁ 0 ∧
      IsTransferOn hJ δ h0 hmono W W (fun t => neckForm X X β β' M J₀ φ φ Real.smoothTransition Real.smoothTransition φ (fun p => Ψ (t, p)) t t) 0 (endDisc φ T₁) := by
  obtain ⟨B, Ψ, M, T₁, h1, h2, h3, -, h5⟩ := exists_neckMap (P := ℂ) (A := fun _ => 0) (U := fun _ => 0) (a' := id) (t₀ := 0) (Eventually.of_forall fun _ => contDiffAt_const)
    (Eventually.of_forall fun _ => contDiffAt_const) (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => contDiffAt_id) rfl 1 0 univ_mem
  exact ⟨B, Ψ, M, T₁, h1, h2, h5, h5.isTransferOn (a := id) hβ hβ' hJ h2 contDiff_id contDiff_id (fun t ht => (h5.small t ht).trans (by norm_num)) h hz (isReadCut_disk h hz fun _ => le_rfl) (isReadCut_disk h hz fun _ => le_rfl)⟩

end Values

end SFT
