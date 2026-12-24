import SFT.Building.InterfaceTransitionCylinder
import SFT.Building.ExponentialTerms
import GWMemoir.General.TransitionNormalForm
import GWMemoir.General.TransitionLocal

/-!
# The transition at one interface: one end of the neck

Blueprint for the stable buildings, 12.2 and 12.3; J. W. Fish, H. Hofer, *Polyfold Constructions*, and HWZ, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, Theorem 5.1.  In polar coordinates `Z = e^{-2π(s + it)}` of a neck let a family of holomorphic maps be given by
`Z ↦ Z exp(A(w) + U(w, Z, c/Z))` with `U(w, 0, 0) = 0`, `c = c(a')`, where `a'` is the gluing parameter of the neck on which the maps are
defined and `w` is in a finite-dimensional space.  With `L z = -z/2π ∈ ℂ = ℝ²` this is the map

  `endMap A U w a' p = p + L A(w) + L U(w, Z, c/Z)`.

Let `σ(p) = (τ p₁ + c, γ(κ p₂ + m))` be a map to `ℝ × ℝᴺ` (a trivial cylinder; `τ = T`, `κ = k` at the upper end, `τ = -T`, `κ = -k` at the
lower end) and `F₁`, `F₂` families of functions which decay (the two components of `h`, both read in positive coordinates).

* `endMap`, `expPolar_endMap`, `endMap_periodic`.
* `endDiff`: `E(p) = σ(endMap p) - σ(p + L A(w)) + (⊕_a (F₁, F₂))(endMap p)`, the function `E` of 12.2.
* **`exists_endFamily`**: near a point where `a' = 0` the functions `β'(p₁ - R'/2 - 2) E(p)` (and `E(p)`, if `a' = 0`) agree for `p₁ ≥ T₁` with an
  sc-smooth family of functions on the cylinder.  `T₁` does not depend on the parameters; for `p₁ < T₁` the formula has no meaning, as `U` is
  defined only near `(Z, ζ) = (0, 0)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.General GWMemoir.Comp51

noncomputable section

namespace SFT

/-! ## 1. The maps in the coordinates of the neck -/

section Maps

/-- `L z = -z/2π`, as a vector of `ℝ × ℝ`. -/
def polL : ℂ →L[ℝ] ℝ × ℝ := (-(2 * Real.pi)⁻¹ : ℝ) • (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)

lemma polL_fst (z : ℂ) : (polL z).1 = -(2 * Real.pi)⁻¹ * z.re := rfl
lemma polL_snd (z : ℂ) : (polL z).2 = -(2 * Real.pi)⁻¹ * z.im := rfl

lemma expPolar_add_polL (p : ℝ × ℝ) (z : ℂ) : expPolar (p + polL z) = expPolar p * Complex.exp z := by
  rw [expPolar, expPolar, ← Complex.exp_add]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  conv_rhs => rw [hz]
  simp only [Prod.fst_add, Prod.snd_add, polL_fst, polL_snd]
  push_cast
  field_simp
  ring

/-- Points with the same `e^{-2π(s+it)}` agree up to a period. -/
lemma eq_add_int_of_expPolar_eq {p q : ℝ × ℝ} (h : expPolar p = expPolar q) : ∃ n : ℤ, p = (q.1, q.2 + n) := by
  rw [expPolar, expPolar, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hπ := Real.pi_pos
  have h1 := congrArg Complex.re hn
  have h2 := congrArg Complex.im hn
  simp at h1 h2
  refine ⟨-n, Prod.ext ?_ ?_⟩
  · exact h1
  · push_cast
    have : (2 * Real.pi) * (p.2 - (q.2 + -n)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 (by positivity)
    · change p.2 = q.2 + -n; linarith

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The map `Z ↦ Z exp(A(w) + U(w, Z, c(a')/Z))`** in the coordinates `(s, t)`, `Z = e^{-2π(s + it)}`. -/
def endMap (A : W → ℂ) (U : W × (ℂ × ℂ) → ℂ) (w : W) (a' : ℂ) (p : ℝ × ℝ) : ℝ × ℝ :=
  p + polL (A w) + polL (U (w, (expPolar p, gluingConst a' / expPolar p)))

lemma expPolar_endMap (A : W → ℂ) (U : W × (ℂ × ℂ) → ℂ) (w : W) (a' : ℂ) (p : ℝ × ℝ) :
    expPolar (endMap A U w a' p) =
      expPolar p * Complex.exp (A w + U (w, (expPolar p, gluingConst a' / expPolar p))) := by
  rw [endMap, expPolar_add_polL, expPolar_add_polL, Complex.exp_add, mul_assoc]

lemma endMap_periodic (A : W → ℂ) (U : W × (ℂ × ℂ) → ℂ) (w : W) (a' : ℂ) (s t : ℝ) :
    endMap A U w a' (s, t + 1) = endMap A U w a' (s, t) + (0, 1) := by
  simp only [endMap, expPolar_add_one]
  rw [show ((s, t + 1) : ℝ × ℝ) = (s, t) + (0, 1) by simp]
  abel

end Maps

/-! ## 2. The function `E` -/

section Diff

variable {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The map `(s, t) ↦ (τ s + c, γ(κ t + m))`. -/
def stdEnd (γ : ℝ → RN N) (τ : ℝ) (κ : ℤ) (c m : ℝ) (p : ℝ × ℝ) : Tgt N := (τ * p.1 + c, γ (κ * p.2 + m))

/-- **The function `E` of 12.2** at one end: `σ(endMap p) - σ(p + L A) + (⊕_a(F₁, F₂))(endMap p)`. -/
def endDiff (γ : ℝ → RN N) (τ : ℝ) (κ : ℤ) (β : ℝ → ℝ) (M : ℕ) (A : W → ℂ) (U : W × (ℂ × ℂ) → ℂ) (w : W) (a a' : ℂ)
    (c m : ℝ) (F₁ F₂ : ℝ × ℝ → Tgt N) (p : ℝ × ℝ) : Tgt N :=
  stdEnd γ τ κ c m (endMap A U w a' p) - stdEnd γ τ κ c m (p + polL (A w)) + wideGlue β M a F₁ F₂ (endMap A U w a' p)

end Diff

/-! ## 3. The exponential term -/

section ExpTerm

variable {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The symbol of the first term of `E`: `(τ v₁, γ(κ(t + v₂) + μ) - γ(κ t + μ))`, `v = L V(w, Z, ζ)`. -/
def endSym (γ : ℝ → RN N) (τ : ℝ) (κ : ℤ) (V : W × (ℂ × ℂ) → ℂ) (q : (W × ℝ) × ℝ × ℂ × ℂ) : Tgt N :=
  (τ * (polL (V (q.1.1, q.2.2))).1, γ (κ * (q.2.1 + (polL (V (q.1.1, q.2.2))).2) + q.1.2) - γ (κ * q.2.1 + q.1.2))

lemma periodic_int {γ : ℝ → RN N} (hper : ∀ t, γ (t + 1) = γ t) (n : ℤ) (t : ℝ) : γ (t + n) = γ t := by
  have h : Function.Periodic γ 1 := hper
  simpa using (h.int_mul n) t

lemma isExpSymbol_endSym {γ : ℝ → RN N} (hγ : ContDiff ℝ ∞ γ) (hper : ∀ t, γ (t + 1) = γ t) (τ : ℝ) (κ : ℤ)
    {V : W × (ℂ × ℂ) → ℂ} (hV : ContDiff ℝ ∞ V) (hV0 : ∀ w, V (w, (0, 0)) = 0) (j : Option (Fin N)) :
    IsExpSymbol (univ : Set (W × ℝ)) univ fun q => crdL' j (endSym γ τ κ V q) where
  smooth := by
    have h1 : ContDiff ℝ ∞ fun q : (W × ℝ) × ℝ × ℂ × ℂ => polL (V (q.1.1, q.2.2)) :=
      polL.contDiff.comp (hV.comp (by fun_prop))
    have h2 : ContDiff ℝ ∞ fun q : (W × ℝ) × ℝ × ℂ × ℂ => (polL (V (q.1.1, q.2.2))).1 := contDiff_fst.comp h1
    have h3 : ContDiff ℝ ∞ fun q : (W × ℝ) × ℝ × ℂ × ℂ => (polL (V (q.1.1, q.2.2))).2 := contDiff_snd.comp h1
    refine ((crdL' j).contDiff.comp ((contDiff_const.mul h2).prodMk ((hγ.comp ?_).sub (hγ.comp ?_)))).contDiffOn
    · exact (contDiff_const.mul ((by fun_prop : ContDiff ℝ ∞ fun q : (W × ℝ) × ℝ × ℂ × ℂ => q.2.1).add h3)).add
        (by fun_prop)
    · fun_prop
  periodic := fun θ _ t q _ => by
    refine congrArg (crdL' j) (Prod.ext rfl ?_)
    simp only [endSym]
    rw [show (κ : ℝ) * (t + 1 + (polL (V (θ.1, q))).2) + θ.2 = κ * (t + (polL (V (θ.1, q))).2) + θ.2 + κ by ring,
      show (κ : ℝ) * (t + 1) + θ.2 = κ * t + θ.2 + κ by ring, periodic_int hper, periodic_int hper]
  zero := fun θ _ t => by
    simp only [endSym, hV0, map_zero, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_self]
    exact map_zero (crdL' j)

end ExpTerm

/-! ## 4. The one-sided theorem -/

section End

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}

/-- A pair of sc-smooth maps to finite-dimensional spaces. -/
lemma isScSmooth_pairConst {O : Set (X 0)} (hO : IsScDomain X O) {P P' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'] {f : X 0 → P} {f' : X 0 → P'}
    (hf : IsScSmooth (F := ScBanach.const P) O f) (hf' : IsScSmooth (F := ScBanach.const P') O f') :
    IsScSmooth (F := ScBanach.const (P × P')) O fun x => (f x, f' x) := by
  let T : ScOperator ((ScBanach.const P).prod (ScBanach.const P')) (ScBanach.const (P × P')) :=
    { lvl := fun _ => ContinuousLinearMap.id ℝ (P × P'), incl_comm := fun _ _ => rfl }
  exact IsScSmooth.comp hO (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) (IsScSmooth.scPair hO hf hf') (mapsTo_univ _ _)

/-- A smooth map between finite-dimensional spaces after an sc-smooth map. -/
lemma isScSmooth_contDiff_comp {O : Set (X 0)} (hO : IsScDomain X O) {P P' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'] {f : X 0 → P}
    (hf : IsScSmooth (F := ScBanach.const P) O f) {g : P → P'} (hg : ContDiff ℝ ∞ g) :
    IsScSmooth (F := ScBanach.const P') O fun x => g (f x) := by
  have : FiniteDimensional ℝ ((ScBanach.const P') 0) := inferInstanceAs (FiniteDimensional ℝ P')
  exact IsScSmooth.comp hO (isScDomain_univ _) (isScSmooth_of_contDiffOn_const_finiteDim (F := ScBanach.const P')
    (isScDomain_univ _) hg.contDiffOn) hf (mapsTo_univ _ _)

variable (hδ : ∀ m, δ m < 2 * Real.pi) {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') {γ : ℝ → RN N}
  (hγ : ContDiff ℝ ∞ γ) (hper : ∀ t, γ (t + 1) = γ t) (τ : ℝ) (κ : ℤ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {O : Set (X 0)} (hO : IsOpen O) {x₀ : X 0} (hx₀ : x₀ ∈ O)

include hδ hβ' hγ hper hO in
/-- **The exponential term** `β'(p₁ - R'/2 - 2) (τ v₁, γ(κ(p₂ + v₂) + μ) - γ(κ p₂ + μ))`, `v = L V(w, Z, c'/Z)`, as an sc-smooth family. -/
theorem exists_expFamily {V : W × (ℂ × ℂ) → ℂ} (hV : ContDiff ℝ ∞ V) (hV0 : ∀ w, V (w, (0, 0)) = 0) {θ : X 0 → W} {μ : X 0 → ℝ} {a' : X 0 → ℂ}
    (hθ : IsScSmooth (F := ScBanach.const W) O θ) (hμ : IsScSmooth (F := ScBanach.const ℝ) O μ)
    (ha' : IsScSmooth (F := ScBanach.const ℂ) O a') (h4 : ∀ x ∈ O, ‖a' x‖ < 1 / 4) :
    ∃ q : X 0 → (orbitSc N δ h0 hmono) 0, IsScSmooth O q ∧ ∀ x ∈ O, ∀ p : ℝ × ℝ, 1 ≤ p.1 →
      cylX (q x) p = (if a' x = 0 then 1 else β' (p.1 - glLength (a' x) / 2 - 2)) •
        endSym γ τ κ V ((θ x, μ x), p.2, expPolar p, gluingConst (a' x) / expPolar p) := by
  have hdm := isScDomain_open (X := X) hO
  obtain ⟨T, hT, -, hTv⟩ := exists_expTerm_pos (κ := Option (Fin N)) (ℓ := 3) (by norm_num) (h0 := h0) (hmono := hmono) hδ hβ' (P := W × ℝ)
    isOpen_univ isOpen_univ (subset_univ _) (fun j => isExpSymbol_endSym (W := W) hγ hper τ κ hV hV0 j)
  have h1 := isScSmooth_pairConst hdm (isScSmooth_pairConst hdm hθ hμ) ha'
  have h2 : IsScSmooth O fun x => T ((θ x, μ x), a' x) := IsScSmooth.comp hdm
    (isScDomain_open (X := ScBanach.const ((W × ℝ) × ℂ)) (isOpen_univ.prod Metric.isOpen_ball)) hT h1
      fun x hx => ⟨mem_univ _, mem_ball_zero_iff.2 (h4 x hx)⟩
  have hz : IsScSmooth (F := scHalfNegOff 3 δ h0 hmono) O fun _ => (0 : (scHalfNegOff 3 δ h0 hmono) 0) :=
    (ScOperator.zeroOp X (scHalfNegOff 3 δ h0 hmono)).isScSmooth hdm
  refine ⟨fun x j => (T ((θ x, μ x), a' x) j, 0),
    saQJVB_isScSmooth_pi (F := fun _ : Option (Fin N) => scFHat 3 δ h0 hmono) hdm fun j =>
      IsScSmooth.scPair hdm (IsScSmooth.comp hdm (isScDomain_univ _)
        ((saQJVB_projSc (fun _ : Option (Fin N) => scHalfPosOff 3 δ h0 hmono) j).isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _)) hz,
    fun x hx p hp => ?_⟩
  have hp0 : 0 ≤ p.1 := by linarith
  change edge p.1 • valP _ (clampP p.1, (p.2 : S1)) = _
  rw [clampP_of_nonneg hp0, show edge p.1 = 1 from Real.smoothTransition.one_of_one_le hp, one_smul]
  refine crd_ext fun j => (crd_ofCrd _ j).trans ?_
  refine (hTv (θ x, μ x) (mem_univ _) (a' x) (mem_ball_zero_iff.2 (h4 x hx)) j ⟨p.1, hp0⟩ p.2).trans ?_
  rw [expTermPos, crd_smul']
  by_cases h : a' x = 0
  · rw [if_pos h, if_pos h, one_mul, h, gluingConst_zero, zero_div]; rfl
  · rw [if_neg h, if_neg h, neckConst, ← gluingConst_eq h]; rfl

lemma continuous_wideGlue {β : ℝ → ℝ} (hβ : IsCutoff β) {M : ℕ} {a : ℂ} {F₁ F₂ : ℝ × ℝ → Tgt N} (h₁ : Continuous F₁) (h₂ : Continuous F₂) :
    Continuous (wideGlue β M a F₁ F₂) := by
  by_cases h : a = 0
  · have e : wideGlue β M a F₁ F₂ = F₁ := funext fun p => by rw [wideGlue, if_pos h]
    rw [e]; exact h₁
  · have e : wideGlue β M a F₁ F₂ = fun p => β (p.1 - glLength a / 2) • F₁ p +
        wideCut β M (p.1 - glLength a / 2) • F₂ (glLength a - p.1, glTwist a - p.2) :=
      funext fun p => by rw [wideGlue, if_neg h]
    rw [e]
    have hb : Continuous β := hβ.smooth.continuous
    have hw : Continuous (wideCut β M) := (contDiff_wideCut hβ M).continuous
    fun_prop

/-- The weight in front of `E`: `1` for `a' = 0` and `β'(s - R'/2 - 2)` for `a' ≠ 0`. -/
def endWt (β' : ℝ → ℝ) (a' : ℂ) (s : ℝ) : ℝ := open Classical in if a' = 0 then 1 else β' (s - glLength a' / 2 - 2)

lemma continuous_endWt {β' : ℝ → ℝ} (hβ' : IsCutoff β') (a' : ℂ) : Continuous (endWt β' a') := by
  by_cases h : a' = 0
  · have e : endWt β' a' = fun _ => 1 := funext fun s => by rw [endWt, if_pos h]
    rw [e]; exact continuous_const
  · have e : endWt β' a' = fun s => β' (s - glLength a' / 2 - 2) := funext fun s => by rw [endWt, if_neg h]
    rw [e]; exact hβ'.smooth.continuous.comp (by fun_prop)

lemma endWt_eq_zero {β' : ℝ → ℝ} (hβ' : IsCutoff β') {a' : ℂ} (h : a' ≠ 0) {s : ℝ} (hs : glLength a' / 2 + 3 ≤ s) :
    endWt β' a' s = 0 := by
  rw [endWt, if_neg h]; exact cutoff_eq_zero hβ' (by linarith)

include hδ hβ hβ' hγ hper hO hx₀ in
/-- **The function `h̃` of 12.2 at one end is an sc-smooth family**, through `a' = 0`.  Let `θ`, `a`, `a'`, `m` be sc-smooth near `x₀`,
`a'(x₀) = 0`, and let `A`, `U` be smooth near `θ(x₀)` and `(θ(x₀), 0)`, `U(w, 0) = 0`; let `C` be a number.  Then there are a neighbourhood `O₁` of `x₀`,
numbers `M`, `T₁` and an sc-smooth family `H` of continuous functions on the cylinder with
`H(x)(p) = E(x)(p)` for `a'(x) = 0` and `H(x)(p) = β'(p₁ - R'/2 - 2) E(x)(p)` for `a'(x) ≠ 0`, for all `p` with `p₁ ≥ T₁`.  For these `p` with, if `a'(x) ≠ 0`,
`p₁ ≤ R'/2 + 3` the image under `endMap` has first coordinate `≥ T₀`, and `≤ R/2 + M` if `R' ≤ R + C`. -/
theorem exists_endFamily {A : W → ℂ} {U : W × (ℂ × ℂ) → ℂ} {θ : X 0 → W} {a a' : X 0 → ℂ} {c m : X 0 → ℝ}
    (hA : ∀ᶠ w in 𝓝 (θ x₀), ContDiffAt ℝ ∞ A w) (hU : ∀ᶠ z in 𝓝 (θ x₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z)
    (hU0 : ∀ᶠ w in 𝓝 (θ x₀), U (w, 0) = 0) (hθ : IsScSmooth (F := ScBanach.const W) O θ)
    (ha : IsScSmooth (F := ScBanach.const ℂ) O a) (ha' : IsScSmooth (F := ScBanach.const ℂ) O a')
    (hm : IsScSmooth (F := ScBanach.const ℝ) O m) (ha1 : ∀ x ∈ O, ‖a x‖ < 1 / 2) (h0' : a' x₀ = 0) (C : ℝ)
    {F₁ F₂ : X 0 → ℝ × ℝ → Tgt N}
    (h₁ : IsScCyl δ h0 hmono 3 O F₁) (h₂ : IsScCyl δ h0 hmono 3 O F₂) (c₁ : ∀ x ∈ O, Continuous (F₁ x))
    (c₂ : ∀ x ∈ O, Continuous (F₂ x)) (p₁ : ∀ x ∈ O, ∀ s t, F₁ x (s, t + 1) = F₁ x (s, t))
    (p₂ : ∀ x ∈ O, ∀ s t, F₂ x (s, t + 1) = F₂ x (s, t)) (T₀ : ℝ) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ (M : ℕ) (T₁ : ℝ), 1 ≤ T₁ ∧ ∃ H : X 0 → ℝ × ℝ → Tgt N,
      IsScCyl δ h0 hmono 3 O₁ H ∧ ∀ x ∈ O₁, Continuous (H x) ∧ (∀ s t, H x (s, t + 1) = H x (s, t)) ∧
        ‖a' x‖ < 1 / 4 ∧ ∀ p : ℝ × ℝ, T₁ ≤ p.1 →
          ((a' x ≠ 0 → p.1 ≤ glLength (a' x) / 2 + 3) → T₀ ≤ (endMap A U (θ x) (a' x) p).1 ∧
            (a' x ≠ 0 → glLength (a' x) ≤ glLength (a x) + C → (endMap A U (θ x) (a' x) p).1 ≤ glLength (a x) / 2 + M)) ∧
          H x p = endWt β' (a' x) p.1 • endDiff γ τ κ β M A U (θ x) (a x) (a' x) (c x) (m x) (F₁ x) (F₂ x) p := by
  have hdO := isScDomain_open (X := X) hO
  -- smooth extensions of the germs
  obtain ⟨gA, hgA, hgAe⟩ := exists_contDiff_eventuallyEq hA
  obtain ⟨gU, hgU, hgUe⟩ := exists_contDiff_eventuallyEq hU
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff_ball.1 hgUe
  -- the normal form
  have s1 : Tendsto (fun w : W × ℂ => w.1) (𝓝 (θ x₀, 0)) (𝓝 (θ x₀)) := continuous_fst.tendsto (θ x₀, (0 : ℂ))
  have s2 : Tendsto (fun z : (W × ℂ) × (ℂ × ℂ) => (z.1.1, z.2)) (𝓝 ((θ x₀, 0), 0)) (𝓝 (θ x₀, (0 : ℂ × ℂ))) :=
    (by fun_prop : Continuous fun z : (W × ℂ) × (ℂ × ℂ) => (z.1.1, z.2)).tendsto ((θ x₀, 0), 0)
  obtain ⟨d, hd, hS⟩ := exists_normalForm (P := W × ℂ) (w₀ := (θ x₀, 0)) (a := Prod.snd) (A := fun w => A w.1)
    (U := fun z => U (z.1.1, z.2)) (Eventually.of_forall fun w => contDiffAt_snd) rfl
    ((s1.eventually hA).mono fun w h => ContDiffAt.comp w h contDiffAt_fst)
    ((s2.eventually hU).mono fun z h => ContDiffAt.comp z h (by fun_prop)) (s1.eventually hU0)
    (Δ := 3) (ρ := ε / 2) (by norm_num) (by positivity) (N := univ) univ_mem
  set D : ℝ := ‖d (θ x₀, 0)‖ with hD
  obtain ⟨S, hS0, η, hη, r, -, hNF, hr⟩ := hS (T₀ + D + 2)
  obtain ⟨M, hM⟩ := exists_nat_ge (|C| + 5 + D)
  -- the neighbourhood
  have hw : IsScSmooth (F := ScBanach.const (W × ℂ)) O fun x => (θ x, a' x) := isScSmooth_pairConst hdO hθ ha'
  have hwc : ContinuousAt (fun x => (θ x, a' x)) x₀ := (continuousOn_of_isScSmooth hw).continuousAt (hO.mem_nhds hx₀)
  have hθc : ContinuousAt θ x₀ := continuous_fst.continuousAt.comp hwc
  have hac : ContinuousAt a' x₀ := continuous_snd.continuousAt.comp hwc
  have ew : (θ x₀, a' x₀) = (θ x₀, (0 : ℂ)) := by rw [h0']
  have n1 : ∀ᶠ x in 𝓝 x₀, (θ x, a' x) ∈ Metric.ball (θ x₀, (0 : ℂ)) η :=
    hwc.eventually (Metric.isOpen_ball.mem_nhds (by beta_reduce; rw [ew]; exact Metric.mem_ball_self hη))
  have n2 : ∀ᶠ x in 𝓝 x₀, ‖d (θ x, a' x)‖ < D + 1 :=
    (hd.continuous.norm.continuousAt.comp (f := fun x => (θ x, a' x)) hwc).eventually
      (gt_mem_nhds (by simp only [comp_apply, ew]; exact lt_add_one _))
  have n3 : ∀ᶠ x in 𝓝 x₀, θ x ∈ Metric.ball (θ x₀) (ε / 2) := hθc.eventually (Metric.ball_mem_nhds _ (by positivity))
  have n4 : ∀ᶠ x in 𝓝 x₀, ‖a' x‖ < 1 / 4 := hac.norm.eventually (gt_mem_nhds (by beta_reduce; rw [h0', norm_zero]; norm_num))
  obtain ⟨O₁, hO₁s, hO₁, hx₁⟩ := _root_.mem_nhds_iff.1 ((hO.eventually_mem hx₀).and (n1.and (n2.and (n3.and (n4.and
    ((hθc.eventually hgAe).and (hθc.eventually hU0)))))))
  have hsub : O₁ ⊆ O := fun x hx => (hO₁s hx).1
  have hdm := isScDomain_open (X := X) hO₁
  -- the exponential term
  let V : W × (ℂ × ℂ) → ℂ := fun z => gU z - gU (z.1, (0, 0))
  have hV : ContDiff ℝ ∞ V := hgU.sub (hgU.comp (contDiff_fst.prodMk contDiff_const))
  have hθ₁ := IsScSmooth.of_subset hdm hsub hθ
  have ha₁' := IsScSmooth.of_subset hdm hsub ha'
  have hμ : IsScSmooth (F := ScBanach.const ℝ) O₁ fun x => m x + κ * (polL (gA (θ x))).2 :=
    isScSmooth_contDiff_comp hdm (isScSmooth_pairConst hdm (IsScSmooth.of_subset hdm hsub hm) hθ₁)
      (g := fun q : ℝ × W => q.1 + κ * (polL (gA q.2)).2)
      (contDiff_fst.add (contDiff_const.mul (contDiff_snd.comp (polL.contDiff.comp (hgA.comp contDiff_snd)))))
  obtain ⟨q, hq, hqv⟩ := exists_expFamily (N := N) (h0 := h0) (hmono := hmono) hδ hβ' hγ hper τ κ hO₁ hV (fun w => sub_self _) hθ₁ hμ ha₁'
    fun x hx => (hO₁s hx).2.2.2.2.1
  -- the glued term
  have hG := (IsScCyl.wideGlue hβ hdO ha ha1 h₁ h₂ p₂ M).mono hdm hsub (IsScSmooth.of_subset hdm hsub)
  have pG : ∀ x ∈ O₁, ∀ s t, wideGlue β M (a x) (F₁ x) (F₂ x) (s, t + 1) = wideGlue β M (a x) (F₁ x) (F₂ x) (s, t) :=
    fun x hx s t => wideGlue_periodic (p₁ x (hsub hx)) (p₂ x (hsub hx)) s t
  have hw₁ := IsScSmooth.of_subset hdm hsub hw
  have hK := (hG.compCyl hdm pG hw₁ (fun x hx => (hO₁s hx).2.1) hNF.mapHyp).lowAt hdm ha₁'
    (fun x hx => (hO₁s hx).2.2.2.2.1.trans (by norm_num)) hβ' 2
  have hH := (isScCyl_cylX hdm hq).add hdm hK
  have hcG : ∀ x ∈ O₁, Continuous fun p => wideGlue β M (a x) (F₁ x) (F₂ x) (c51_nf d r ((θ x, a' x), p)) := fun x hx =>
    (continuous_wideGlue hβ (c₁ x (hsub hx)) (c₂ x (hsub hx))).comp
      (hNF.mapHyp.smooth.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨O₁, hO₁, hx₁, hsub, M, max 1 S, le_max_left _ _, fun x p => cylX (q x) p + endWt β' (a' x) p.1 •
    wideGlue β M (a x) (F₁ x) (F₂ x) (c51_nf d r ((θ x, a' x), p)), hH.congr fun x _ => funext fun p => ?_, fun x hx =>
    ⟨(continuous_cylX _).add (((continuous_endWt hβ' _).comp continuous_fst).smul (hcG x hx)), fun s t => ?_, (hO₁s hx).2.2.2.2.1,
      fun p hp => ?_⟩⟩
  · by_cases h : a' x = 0
    · simp only [endWt, if_pos h, one_smul]
    · simp only [endWt, if_neg h]
  · have e : c51_nf d r ((θ x, a' x), (s, t + 1)) = ((c51_nf d r ((θ x, a' x), (s, t))).1, (c51_nf d r ((θ x, a' x), (s, t))).2 + 1) := by
      rw [hNF.mapHyp.per]; exact Prod.ext (add_zero _) rfl
    simp only [cylX_per, e, pG x hx]
  · obtain ⟨hxO, k1, k2, k3, k4, k5, k6⟩ := hO₁s hx
    have hp1 : 1 ≤ p.1 := (le_max_left _ _).trans hp
    have hp2 : S ≤ p.1 := (le_max_right _ _).trans hp
    obtain ⟨hr1, hr2⟩ := hr _ k1
    have key : (a' x ≠ 0 → p.1 ≤ glLength (a' x) / 2 + 3) → ∃ n : ℤ, c51_nf d r ((θ x, a' x), p) =
        ((endMap A U (θ x) (a' x) p).1, (endMap A U (θ x) (a' x) p).2 + n) := fun h => by
      obtain ⟨-, -, b3⟩ := hr2 p hp2 h
      exact eq_add_int_of_expPolar_eq (b3.trans (expPolar_endMap A U (θ x) (a' x) p).symm)
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := key h
      have e1 : (endMap A U (θ x) (a' x) p).1 = p.1 + (d (θ x, a' x)).1 + (r ((θ x, a' x), p)).1 := (congrArg Prod.fst hn).symm
      have e2 := abs_le.1 ((norm_fst_le (d (θ x, a' x))).trans k2.le)
      have e3 := abs_le.1 ((norm_fst_le (r ((θ x, a' x), p))).trans (hr1 p))
      refine ⟨by rw [e1]; linarith, fun f1 f2 => ?_⟩
      have f3 := h f1
      have f4 := le_abs_self C
      have f5 := abs_nonneg C
      rw [e1]; linarith
    · change cylX (q x) p + _ = _
      by_cases h : a' x ≠ 0 → p.1 ≤ glLength (a' x) / 2 + 3
      · obtain ⟨n, hn⟩ := key h
        obtain ⟨b1, b2, -⟩ := hr2 p hp2 h
        have e4 : wideGlue β M (a x) (F₁ x) (F₂ x) (c51_nf d r ((θ x, a' x), p)) =
            wideGlue β M (a x) (F₁ x) (F₂ x) (endMap A U (θ x) (a' x) p) := by
          rw [hn]
          have : Function.Periodic (fun t => wideGlue β M (a x) (F₁ x) (F₂ x) ((endMap A U (θ x) (a' x) p).1, t)) 1 :=
            fun t => pG x hx _ t
          simpa using (this.int_mul n) (endMap A U (θ x) (a' x) p).2
        have e5 : V (θ x, (expPolar p, gluingConst (a' x) / expPolar p)) = U (θ x, (expPolar p, gluingConst (a' x) / expPolar p)) := by
          have g1 : ∀ v : ℂ × ℂ, ‖v‖ ≤ ε / 2 → gU (θ x, v) = U (θ x, v) := fun v hv => hεU _ (by
            rw [Metric.mem_ball, Prod.dist_eq]
            refine max_lt (lt_trans k3 (by linarith)) ?_
            change dist v 0 < ε
            rw [dist_zero_right]; linarith)
          change gU _ - gU _ = _
          rw [g1 _ (max_le b1 b2), g1 (0, 0) (by rw [Prod.mk_zero_zero, norm_zero]; positivity)]
          rw [show U (θ x, ((0 : ℂ), (0 : ℂ))) = 0 from k6, sub_zero]
        have e6 : endSym γ τ κ V ((θ x, m x + κ * (polL (gA (θ x))).2), p.2, expPolar p, gluingConst (a' x) / expPolar p) =
            stdEnd γ τ κ (c x) (m x) (endMap A U (θ x) (a' x) p) - stdEnd γ τ κ (c x) (m x) (p + polL (A (θ x))) := by
          rw [endSym, stdEnd, stdEnd]
          simp only [e5, k5]
          refine Prod.ext ?_ ?_
          · simp only [endMap, Prod.fst_add, Prod.fst_sub]; ring
          · simp only [endMap, Prod.snd_add, Prod.snd_sub]
            congr 2 <;> ring
        have e7 : cylX (q x) p = endWt β' (a' x) p.1 • endSym γ τ κ V ((θ x, m x + κ * (polL (gA (θ x))).2), p.2, expPolar p,
            gluingConst (a' x) / expPolar p) := by
          rw [hqv x hx p hp1]
          by_cases h : a' x = 0
          · simp only [endWt, if_pos h]
          · simp only [endWt, if_neg h]
        rw [e4, e7, e6, endDiff, ← smul_add]
      · push Not at h
        have e8 := endWt_eq_zero hβ' h.1 h.2.le
        have e9 : cylX (q x) p = 0 := by
          rw [hqv x hx p hp1, if_neg h.1, cutoff_eq_zero hβ' (by linarith [h.2]), zero_smul]
        rw [e8, e9, zero_smul, zero_smul, add_zero]

end End

end SFT
