import SFT.Orbit.CauchyRiemannGlued

/-!
# The linearization of the glued Cauchy–Riemann operator

Fish–Hofer, Notes II, 3.8; blueprint 15.4 (2), (3).  The linearization in the direction of `h` of the maps `𝒟₀(p, h)`
and `𝐋(a, p, h) = 𝒟₀(p, 𝒞(a, h))` of `SFT.Orbit.CauchyRiemannLocal` and `SFT.Orbit.CauchyRiemannGlued`.

* `linAt J w ŵ`: the pointwise linearization `½ (∂_s ŵ + J(w̄) ∂_t ŵ + (DJ(w̄) ŵ̄) ∂_t w)` of `½ (∂_s w + J(w̄) ∂_t w)`.
* `CRData.vfn_fderiv_crLvl_snd`: the derivative of `𝒟₀(p, ·)` at `k` is
  `½ [∂_s k̂ + J(p, q̄ + k̄) ∂_t k̂ + (DJ(p, q̄ + k̄) k̂̄) ((0, ∂_t q̄) + ∂_t k)]`.
* **`CRData.zeroOrd`**: the zeroth order term `S(p, t) v = (DJ(p, q̄(p, t)) v̄) (0, ∂_t q̄(p, t))`, smooth and `1`-periodic in `t`;
  **`CRData.vfn_fderiv_crLvl_zero`**: the derivative at `k = 0` is `½ [∂_s k̂ + J(p, q̄) ∂_t k̂ + S k̂]`.
* `fderiv_crGlue`: the derivative of `𝐋(a, p, ·)` at `h` is that of `𝒟₀` at `𝒞(a, h)`, applied to `𝒞(a, ĥ)`;
  `vfn_fderiv_crGlue_fst`, `vfn_fderiv_crGlue_snd`: its values; **`vfn_fderiv_crGlue_zero`**: at `a = 0`, `h = 0` it is
  `½ [∂_s + J(p, q̄) ∂_t + S]` on each half-cylinder.
* **`glueZ_fderiv_crGlue`**: for `a ≠ 0` and matching data `⊕̂_a` of the derivative is the linearization of the Cauchy–Riemann expression
  at `w = q + ⊕_a(h)` in the direction `⊕_a(ĥ)`, almost everywhere on `Z_a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck

noncomputable section

namespace SFT.Orbit

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type} [Fintype ι]

/-! ## 1. The operator on a half-cylinder -/

section Local

variable {I : Set ℝ} {E F : ScBanach} {M : SobModel I E} {N : SobModel I F}

lemma SobModel.vfn_zero (M : SobModel I E) (m : ℕ) : ∀ᵐ y ∂cyl, y.1 ∈ I → M.vfn (0 : Option ι → E m) y = 0 := by
  have h1 : ∀ᵐ y ∂cyl, ∀ o : Option ι, y.1 ∈ I → M.fn ((0 : Option ι → E m) o) y = 0 := ae_all_iff.2 fun o => by
    filter_upwards [M.fn_smul (0 : ℝ) (0 : E m)] with y e hy
    have := e hy
    rwa [zero_smul, zero_mul] at this
  filter_upwards [h1] with y e hy
  have h2 : (fun o => M.fn ((0 : Option ι → E m) o) y) = 0 := funext fun o => e o hy
  rw [SobModel.vfn, h2, map_zero]

lemma SobModel.vfn_add_smul (M : SobModel I E) {m : ℕ} (w w' : Option ι → E m) (ε : ℝ) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    M.vfn (w + ε • w') y = M.vfn w y + ε • M.vfn w' y := by
  have h1 : ∀ᵐ y ∂cyl, ∀ o, y.1 ∈ I → M.fn (w o + ε • w' o) y = M.fn (w o) y + ε * M.fn (w' o) y :=
    ae_all_iff.2 fun o => by
      filter_upwards [M.fn_add (w o) (ε • w' o), M.fn_smul ε (w' o)] with y e1 e2 hy
      rw [e1 hy, e2 hy]
  filter_upwards [h1] with y e hy
  rw [SobModel.vfn, SobModel.vfn, SobModel.vfn, ← map_smul, ← map_add]
  exact congrArg (vecE ι) (funext fun o => e o hy)

namespace CRData

variable (D : CRData P ι) (h : DerivPair M N)

/-- **The linearization of `𝒟₀(p, ·)`** at `k` in the direction `k̂`. -/
theorem vfn_fderiv_crLvl_snd {m : ℕ} (p : P) (k k' : Option ι → E m) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    N.vfn (fderiv ℝ (D.crLvl h m) (p, k) (0, k')) y =
      (1 / 2 : ℝ) • (N.vfn (fun o => h.ds m (k' o)) y +
        D.J (p, D.q (p, y.2) + (M.vfn k y).2) (N.vfn (fun o => h.dt m (k' o)) y) +
        fderiv ℝ D.J (p, D.q (p, y.2) + (M.vfn k y).2) (0, (M.vfn k' y).2)
          ((0, D.qt (p, y.2)) + N.vfn (fun o => h.dt m (k o)) y)) := by
  filter_upwards [D.vfn_fderiv_crLvl h p 0 k k'] with y e hy
  rw [e hy]
  have e0 : ((0 : P), (0 : ℝ)) = 0 := rfl
  have e1 : ((0 : ℝ), (0 : ι → ℝ)) = 0 := rfl
  have e2 : ((0 : P), (0 : ι → ℝ)) = 0 := rfl
  simp only [linExpr, e0, map_zero, zero_add, e1, e2, add_zero, sub_zero]
  rw [map_add]
  congr 1; abel

/-- **The zeroth order term** `S(p, t) v = (DJ(p, q̄(p, t)) (0, v̄)) (0, ∂_t q̄(p, t))`, `v = (b, v̄)`. -/
def zeroOrd (x : P × ℝ) : Tgt ι →L[ℝ] Tgt ι :=
  ((fderiv ℝ D.J (x.1, D.q x)).comp
    ((ContinuousLinearMap.inr ℝ P (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)))).flip (0, D.qt x)

lemma zeroOrd_apply (p : P) (t : ℝ) (v : Tgt ι) :
    D.zeroOrd (p, t) v = fderiv ℝ D.J (p, D.q (p, t)) (0, v.2) (0, D.qt (p, t)) := rfl

lemma zeroOrd_periodic (p : P) (t : ℝ) : D.zeroOrd (p, t + 1) = D.zeroOrd (p, t) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [zeroOrd_apply, zeroOrd_apply, D.periodic, D.periodic_qt]

lemma contDiff_zeroOrd : ContDiff ℝ ∞ D.zeroOrd := by
  have h1 : ContDiff ℝ ∞ fun x : P × ℝ => fderiv ℝ D.J (x.1, D.q x) :=
    (D.smooth_J.fderiv_right (m := ∞) le_rfl).comp (contDiff_fst.prodMk D.smooth_q)
  have h2 : ContDiff ℝ ∞ fun x : P × ℝ => ((0 : ℝ), D.qt x) := contDiff_const.prodMk D.smooth_qt
  exact ((ContinuousLinearMap.flipₗᵢ ℝ (Tgt ι) (Tgt ι) (Tgt ι)).contDiff.comp (h1.clm_comp contDiff_const)).clm_apply h2

/-- **The linearization of `𝒟₀(p, ·)` at `k = 0`**, i.e. at the cylinder `q`: `½ [∂_s k̂ + J(p, q̄) ∂_t k̂ + S k̂]`. -/
theorem vfn_fderiv_crLvl_zero {m : ℕ} (p : P) (k' : Option ι → E m) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    N.vfn (fderiv ℝ (D.crLvl h m) (p, 0) (0, k')) y =
      (1 / 2 : ℝ) • (N.vfn (fun o => h.ds m (k' o)) y +
        D.J (p, D.q (p, y.2)) (N.vfn (fun o => h.dt m (k' o)) y) + D.zeroOrd (p, y.2) (M.vfn k' y)) := by
  have h0 : (fun o => h.dt m ((0 : Option ι → E m) o)) = 0 := funext fun o => map_zero _
  filter_upwards [D.vfn_fderiv_crLvl_snd h p 0 k', M.vfn_zero (ι := ι) m, N.vfn_zero (ι := ι) m] with y e e1 e2 hy
  rw [e hy, e1 hy, h0, e2 hy, zeroOrd_apply]
  simp only [Prod.snd_zero, add_zero]

end CRData

end Local

/-! ## 2. The linearization of `𝐋` -/

/-- The value `½ (∂_s ŵ + J(w̄) ∂_t ŵ + (DJ(w̄) ŵ̄) ∂_t w)` of the linearized Cauchy–Riemann operator at `w`. -/
def linAt (J : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι) (w w' : ℝ × ℝ → Tgt ι) (y : ℝ × ℝ) : Tgt ι :=
  (1 / 2 : ℝ) • (fderiv ℝ w' y (1, 0) + J (w y).2 (fderiv ℝ w' y (0, 1)) +
    fderiv ℝ J (w y).2 (w' y).2 (fderiv ℝ w y (0, 1)))

/-- `linAt` is the derivative of `dbarAt`. -/
lemma hasDerivAt_dbarAt {J : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι} (hJ : ContDiff ℝ ∞ J) {w w' : ℝ × ℝ → Tgt ι} {y : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w y) (hw' : DifferentiableAt ℝ w' y) :
    HasDerivAt (fun ε : ℝ => dbarAt J (w + ε • w') y) (linAt J w w' y) 0 := by
  have e1 : ∀ ε : ℝ, fderiv ℝ (w + ε • w') y = fderiv ℝ w y + ε • fderiv ℝ w' y := fun ε =>
    (hw.hasFDerivAt.add (hw'.hasFDerivAt.const_smul ε)).fderiv
  have e2 : (fun ε : ℝ => dbarAt J (w + ε • w') y) = fun ε : ℝ => (1 / 2 : ℝ) •
      ((fderiv ℝ w y (1, 0) + ε • fderiv ℝ w' y (1, 0)) +
        J ((w y).2 + ε • (w' y).2) (fderiv ℝ w y (0, 1) + ε • fderiv ℝ w' y (0, 1))) := by
    funext ε
    simp only [dbarAt, e1]
    rfl
  rw [e2]
  have h1 := CRData.hasDerivAt_along hJ (CRData.hasDerivAt_line (w y).2 (w' y).2) (x := (w y).2) (by simp)
  have h2 := ((CRData.hasDerivAt_line (fderiv ℝ w y (1, 0)) (fderiv ℝ w' y (1, 0))).add
    (h1.clm_apply (CRData.hasDerivAt_line (fderiv ℝ w y (0, 1)) (fderiv ℝ w' y (0, 1))))).const_smul (1 / 2 : ℝ)
  refine h2.congr_deriv ?_
  simp only [linAt, zero_smul, add_zero]
  congr 1; abel

section Lin

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  (Dx Dy : CRData P ι)

/-- **The derivative of `𝐋(a, p, ·)`** at `h` in the direction `ĥ`: the derivatives of `𝒟₀` at `𝒞(a, h)`, applied to `𝒞(a, ĥ)`. -/
theorem fderiv_crGlue (a : ℂ) (m : ℕ) (p : P) (h h' : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) :
    fderiv ℝ (crGlue hℓ δ h0 hmono hβ Dx Dy a m) (p, h) (0, h') =
      (fderiv ℝ (Dx.crLvl (dpP hℓ δ h0 hmono) m) (p, (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m h).1)
          (0, (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m h').1),
        fderiv ℝ (Dy.crLvl (dpN hℓ δ h0 hmono) m) (p, (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m h).2)
          (0, (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m h').2)) := by
  let C := gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m
  have hC : HasFDerivAt (fun x : P × (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m => C x.2)
      (C.comp (ContinuousLinearMap.snd ℝ P ((pairSc (ℓ + 1) δ h0 hmono (Option ι)) m))) (p, h) :=
    C.hasFDerivAt.comp (p, h) hasFDerivAt_snd
  have h1 := ((Dx.contDiff_crLvl (dpP hℓ δ h0 hmono) m).differentiable (by simp) (p, (C h).1)).hasFDerivAt.comp (p, h)
    ((ContinuousLinearMap.fst ℝ P ((pairSc (ℓ + 1) δ h0 hmono (Option ι)) m)).hasFDerivAt.prodMk hC.fst)
  have h2 := ((Dy.contDiff_crLvl (dpN hℓ δ h0 hmono) m).differentiable (by simp) (p, (C h).2)).hasFDerivAt.comp (p, h)
    ((ContinuousLinearMap.fst ℝ P ((pairSc (ℓ + 1) δ h0 hmono (Option ι)) m)).hasFDerivAt.prodMk hC.snd)
  have h3 := (h1.prodMk h2).fderiv
  exact congrArg (fun A => A (0, h')) h3

/-- The values of the derivative of `𝐋(a, p, ·)` on `ℝ⁺ × S¹`: with `k = 𝒞(a, h)^x`, `k̂ = 𝒞(a, ĥ)^x` they are
`½ [∂_s k̂ + J(p, q̄ + k̄) ∂_t k̂ + (DJ(p, q̄ + k̄) k̂̄) ((0, ∂_t q̄) + ∂_t k)]`. -/
theorem vfn_fderiv_crGlue_fst (a : ℂ) (m : ℕ) (p : P) (h h' : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) :
    let k := (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m h).1
    let k' := (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m h').1
    ∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) →
      (modP ℓ δ h0 hmono).vfn (m := m) (fderiv ℝ (crGlue hℓ δ h0 hmono hβ Dx Dy a m) (p, h) (0, h')).1 y =
        (1 / 2 : ℝ) • ((modP ℓ δ h0 hmono).vfn (fun o => (dpP hℓ δ h0 hmono).ds m (k' o)) y +
          Dx.J (p, Dx.q (p, y.2) + ((modP (ℓ + 1) δ h0 hmono).vfn k y).2)
            ((modP ℓ δ h0 hmono).vfn (fun o => (dpP hℓ δ h0 hmono).dt m (k' o)) y) +
          fderiv ℝ Dx.J (p, Dx.q (p, y.2) + ((modP (ℓ + 1) δ h0 hmono).vfn k y).2)
            (0, ((modP (ℓ + 1) δ h0 hmono).vfn k' y).2)
            ((0, Dx.qt (p, y.2)) + (modP ℓ δ h0 hmono).vfn (fun o => (dpP hℓ δ h0 hmono).dt m (k o)) y)) := by
  rw [fderiv_crGlue]
  exact Dx.vfn_fderiv_crLvl_snd (dpP hℓ δ h0 hmono) p _ _

/-- The values of the derivative of `𝐋(a, p, ·)` on `ℝ⁻ × S¹`. -/
theorem vfn_fderiv_crGlue_snd (a : ℂ) (m : ℕ) (p : P) (h h' : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) :
    let k := (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m h).2
    let k' := (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m h').2
    ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) →
      (modN ℓ δ h0 hmono).vfn (m := m) (fderiv ℝ (crGlue hℓ δ h0 hmono hβ Dx Dy a m) (p, h) (0, h')).2 y =
        (1 / 2 : ℝ) • ((modN ℓ δ h0 hmono).vfn (fun o => (dpN hℓ δ h0 hmono).ds m (k' o)) y +
          Dy.J (p, Dy.q (p, y.2) + ((modN (ℓ + 1) δ h0 hmono).vfn k y).2)
            ((modN ℓ δ h0 hmono).vfn (fun o => (dpN hℓ δ h0 hmono).dt m (k' o)) y) +
          fderiv ℝ Dy.J (p, Dy.q (p, y.2) + ((modN (ℓ + 1) δ h0 hmono).vfn k y).2)
            (0, ((modN (ℓ + 1) δ h0 hmono).vfn k' y).2)
            ((0, Dy.qt (p, y.2)) + (modN ℓ δ h0 hmono).vfn (fun o => (dpN hℓ δ h0 hmono).dt m (k o)) y)) := by
  rw [fderiv_crGlue]
  exact Dy.vfn_fderiv_crLvl_snd (dpN hℓ δ h0 hmono) p _ _

/-- **At `a = 0`, `h = 0`** the derivative of `𝐋(0, p, ·)` is `½ [∂_s + J(p, q̄) ∂_t + S]` on each half-cylinder. -/
theorem vfn_fderiv_crGlue_zero (m : ℕ) (p : P) (h' : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) :
    (∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) →
      (modP ℓ δ h0 hmono).vfn (m := m) (fderiv ℝ (crGlue hℓ δ h0 hmono hβ Dx Dy 0 m) (p, 0) (0, h')).1 y =
        (1 / 2 : ℝ) • ((modP ℓ δ h0 hmono).vfn (fun o => (dpP hℓ δ h0 hmono).ds m (h'.1 o)) y +
          Dx.J (p, Dx.q (p, y.2)) ((modP ℓ δ h0 hmono).vfn (fun o => (dpP hℓ δ h0 hmono).dt m (h'.1 o)) y) +
          Dx.zeroOrd (p, y.2) ((modP (ℓ + 1) δ h0 hmono).vfn (m := m) h'.1 y))) ∧
    ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) →
      (modN ℓ δ h0 hmono).vfn (m := m) (fderiv ℝ (crGlue hℓ δ h0 hmono hβ Dx Dy 0 m) (p, 0) (0, h')).2 y =
        (1 / 2 : ℝ) • ((modN ℓ δ h0 hmono).vfn (fun o => (dpN hℓ δ h0 hmono).ds m (h'.2 o)) y +
          Dy.J (p, Dy.q (p, y.2)) ((modN ℓ δ h0 hmono).vfn (fun o => (dpN hℓ δ h0 hmono).dt m (h'.2 o)) y) +
          Dy.zeroOrd (p, y.2) ((modN (ℓ + 1) δ h0 hmono).vfn (m := m) h'.2 y)) := by
  have e : ∀ h : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m, gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) 0 m h = h :=
    gluCut_zero hβ m
  have h1 := fderiv_crGlue hℓ hβ Dx Dy 0 m p 0 h'
  rw [e, e] at h1
  rw [h1]
  exact ⟨Dx.vfn_fderiv_crLvl_zero (dpP hℓ δ h0 hmono) p h'.1, Dy.vfn_fderiv_crLvl_zero (dpN hℓ δ h0 hmono) p h'.2⟩

variable {Dx Dy}

/-- **The linearization on `Z_a`**, `0 < |a| < 1/4`: let the data match, let `q^x` be a solution, and let `G`, `Ĝ` be continuous on
`(0,R) × (0,1)` and represent `⊕_a(h)`, `⊕_a(ĥ)`.  Then `⊕̂_a` of the derivative of `𝐋(a, p, ·)` at `h` in the direction `ĥ` is
`½ (∂_s Ĝ + J(p, w̄) ∂_t Ĝ + (DJ(p, w̄) Ĝ̄) ∂_t w)`, `w = q^x + G`, almost everywhere on `Z_a`. -/
theorem glueZ_fderiv_crGlue {p : P} {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) (hm : Matching Dx Dy p (glTwist a)) {T : ℝ}
    (hq : Dx.IsHol T p) (c : ℝ) {m : ℕ} (h h' : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) {G G' : ℝ × ℝ → Tgt ι}
    (hG : ContinuousOn G (Ioo 0 (glLength a) ×ˢ Ioo 0 1)) (hG' : ContinuousOn G' (Ioo 0 (glLength a) ×ˢ Ioo 0 1))
    (hh : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      (modZ (ℓ + 1) δ h0 hmono (glLength a)).vfn (glueZ (ℓ + 1) δ h0 hmono hβ (glLength a) (glTwist a) m h) y = G y)
    (hh' : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      (modZ (ℓ + 1) δ h0 hmono (glLength a)).vfn (glueZ (ℓ + 1) δ h0 hmono hβ (glLength a) (glTwist a) m h') y = G' y) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      (modZ ℓ δ h0 hmono (glLength a)).vfn (glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m
        (fderiv ℝ (crGlue hℓ δ h0 hmono hβ Dx Dy a m) (p, h) (0, h'))) y =
          linAt (fun z => Dx.J (p, z)) (Dx.cylMap T c p + G) G' y := by
  set R := glLength a
  set ϑ := glTwist a
  let Z := modZ ℓ δ h0 hmono R
  let Λ := glueZ ℓ δ h0 hmono hβ R ϑ m (ι := ι)
  let f : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m → Option ι → (scFinOff ℓ δ h0 hmono R) m :=
    fun x => Λ (crGlue hℓ δ h0 hmono hβ Dx Dy a m (p, x))
  have hJ : ContDiff ℝ ∞ fun z => Dx.J (p, z) := Dx.smooth_J.comp (contDiff_const.prodMk contDiff_id)
  have hf : HasFDerivAt f ((Λ.comp (fderiv ℝ (crGlue hℓ δ h0 hmono hβ Dx Dy a m) (p, h))).comp
      (ContinuousLinearMap.inr ℝ P ((pairSc (ℓ + 1) δ h0 hmono (Option ι)) m))) h := by
    have h1 := ((contDiff_crGlue hℓ δ h0 hmono hβ Dx Dy a m).differentiable (by simp) (p, h)).hasFDerivAt
    have h2 : HasFDerivAt (fun x : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m => (p, x))
        (ContinuousLinearMap.inr ℝ P ((pairSc (ℓ + 1) δ h0 hmono (Option ι)) m)) h := hasFDerivAt_prodMk_right p h
    exact Λ.hasFDerivAt.comp h (h1.comp h h2)
  -- the values along the line
  have key : ∀ ε : ℝ, ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 R →
      Z.vfn (f (h + ε • h')) y = dbarAt (fun z => Dx.J (p, z)) ((Dx.cylMap T c p + G) + ε • G') y := fun ε => by
    have h1 : ContinuousOn (G + ε • G') (Ioo 0 R ×ˢ Ioo 0 1) := hG.add (hG'.const_smul ε)
    have h2 : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 R →
        (modZ (ℓ + 1) δ h0 hmono R).vfn (glueZ (ℓ + 1) δ h0 hmono hβ R ϑ m (h + ε • h')) y = (G + ε • G') y := by
      rw [map_add, map_smul]
      filter_upwards [(modZ (ℓ + 1) δ h0 hmono R).vfn_add_smul (m := m) (glueZ (ℓ + 1) δ h0 hmono hβ R ϑ m h)
        (glueZ (ℓ + 1) δ h0 hmono hβ R ϑ m h') ε, hh, hh'] with y e1 e2 e3 hy
      rw [e1 hy, e2 hy, e3 hy]; rfl
    filter_upwards [glueZ_crGlue hℓ hβ ha ha' hm hq c (h + ε • h') h1 h2] with y e hy
    rw [add_assoc]
    exact (e hy).2
  have hd1 := glueZ_crGlue hℓ hβ ha ha' hm hq c h hG hh
  have hd2 := glueZ_crGlue hℓ hβ ha ha' hm hq c h' hG' hh'
  have h2 : ∀ᵐ y ∂cyl, ∀ o, y.1 ∈ Ioo 0 R → Z.fn (fderiv ℝ f h h' o) y =
      (vecE ι).symm (linAt (fun z => Dx.J (p, z)) (Dx.cylMap T c p + G) G' y) o := by
    refine ae_all_iff.2 fun o => ?_
    have h3 : fderiv ℝ f h h' o = fderiv ℝ (fun x => f x o) h h' := by
      have := (hasFDerivAt_pi'.1 hf.differentiableAt.hasFDerivAt o).fderiv
      rw [this]; rfl
    rw [h3]
    refine Z.fn_fderiv_of_hasDerivAt (m := m) (show 2 ≤ ℓ + m by omega) (differentiableAt_pi.1 hf.differentiableAt o)
      (G := fun ε y => (vecE ι).symm (dbarAt (fun z => Dx.J (p, z)) ((Dx.cylMap T c p + G) + ε • G') y) o) (fun ε => ?_) ?_
    · filter_upwards [key ε] with y e hy
      rw [← e hy, SobModel.vfn, ContinuousLinearEquiv.symm_apply_apply]
    · filter_upwards [hd1, hd2] with y e1 e2 hy
      have h4 : DifferentiableAt ℝ G' y := by
        have h5 := (e2 hy).1.sub (Dx.hasFDerivAt_cylMap T c p y).differentiableAt
        rwa [add_sub_cancel_left] at h5
      exact hasDerivAt_pi.1 ((vecE ι).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_dbarAt hJ (e1 hy).1 h4)) o
  filter_upwards [h2] with y e hy
  have h3 : fderiv ℝ f h h' = Λ (fderiv ℝ (crGlue hℓ δ h0 hmono hβ Dx Dy a m) (p, h) (0, h')) := by
    rw [hf.fderiv]; rfl
  rw [h3] at e
  apply (vecE ι).symm.injective
  funext o
  rw [← e o hy, SobModel.vfn, ContinuousLinearEquiv.symm_apply_apply]

end Lin

end SFT.Orbit
