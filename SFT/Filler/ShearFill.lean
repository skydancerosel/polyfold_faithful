import SFT.Filler.ShearGluing
import SFT.Filler.ShearCauchyRiemann
import SFT.Filler.NeckContraction

/-!
# The filled section at a neck after the shear, for all values of the decoration

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.28, §11 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11 (basic germs).

Let `𝐟(v, h) = π̂_{a(v)} 𝐋(v, 𝒞_{a(v)} π_v h) + G_v h` be the filled Cauchy–Riemann operator at a neck, and let `e` be the direction of the decoration `ϑ`: `a(v + θe) = a(v) e^{-2πiθ}`, the coefficients on the first half
do not depend on `θ`, and the ones on the second half are turned by `θ`.  The twist of the gluing depends on `θ`, so `v ↦ 𝐟(v, ·)` is not continuous in the norm in the direction `e`.  After the shear `Sh_θ`, with `χ = 1` for `s ≤ -(R/2 - 3)`,

`𝐟(v + θe, Sh_θ h) = Sh_θ 𝐟'(v, (v, θ), h)`,

where `𝐟'` uses the gluing of `v` only, and `θ` occurs only in coefficients which are smooth in `θ` on every level.

* `IsShearDir`: the condition on `e`; `fillLvl`: `𝐟` on the level `m`; `toBase_fillLvl`: the relation with `SpliceFiller.fill`; `fillSh`: the section `𝐟'(b, (c, θ), h)`, with the gluing of `b` and the coefficients at `c`.
* **`shear_fillSh`**: the identity.

The estimate `Contracts` for `𝐟'` is in `SFT.Filler.ShearContracts`.

After the shear the projection is `h ↦ π̂_a h - ½ X^θ rk_a(Y h)`.  The operators `π̂_a`, `rk_a`, `Y` do not depend on `θ`, and `X^θ` is the multiplication by `X(t + θ(1 - χ(s)))`, which is different from the one by `X(t)` only for
`s ≥ -L`, where `χ ≠ 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Manifold
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev SFT.Fredholm GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

/-! ## 1. Turning the gluing parameter -/

lemma norm_turn (a : ℂ) (w : ℝ) : ‖a * Complex.exp (-2 * Real.pi * Complex.I * w)‖ = ‖a‖ := by
  have h2 : -2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) = ((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, h2, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The twist of `a e^{-2πiw}` is `ϑ(a) + w`, modulo `ℤ`. -/
theorem glTwist_turn {a : ℂ} (ha : a ≠ 0) (w : ℝ) : ∃ n : ℤ, glTwist (a * Complex.exp (-2 * Real.pi * Complex.I * w)) = glTwist a + w + n := by
  have h1 := glTwist_spec (a * Complex.exp (-2 * Real.pi * Complex.I * w))
  rw [norm_turn] at h1
  have h2 := glTwist_spec a
  have h0 : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  set b := glTwist (a * Complex.exp (-2 * Real.pi * Complex.I * w))
  have h3 : Complex.exp (-2 * Real.pi * Complex.I * ((glTwist a + w : ℝ) : ℂ)) = Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ)) := by
    refine mul_left_cancel₀ h0 (Eq.trans ?_ h1)
    conv_rhs => rw [h2]
    rw [mul_assoc (‖a‖ : ℂ), ← Complex.exp_add]
    congr 2
    push_cast; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  refine ⟨n, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 : (2 * Real.pi * Complex.I) * (b : ℂ) = (2 * Real.pi * Complex.I) * ((glTwist a + w : ℝ) + n) := by linear_combination hn
  have h5 := mul_left_cancel₀ (by simp [hpi]) h4
  exact_mod_cast h5

section Neck

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `B` does not depend on the coordinate in the direction `e`. -/
def IsConstAlong {κ' ι' : Type} (B : LoopMat P κ' ι') (e : P) : Prop := ∀ j i p (w t : ℝ), B.B j i (p + w • e, t) = B.B j i (p, t)

/-- **The direction `e` of the decoration.** -/
structure IsShearDir (e : P) : Prop where
  a : ∀ p (w : ℝ), N.a (p + w • e) = N.a p * Complex.exp (-2 * Real.pi * Complex.I * w)
  Dx_J : ∀ p (w : ℝ) u, Dx.J (p + w • e, u) = Dx.J (p, u)
  Dx_q : ∀ p (w t : ℝ), Dx.q (p + w • e, t) = Dx.q (p, t)
  Dy : Dy.IsTurning e
  Jx : IsConstAlong N.Jx e
  Sx : IsConstAlong N.Sx e
  Xx : IsConstAlong N.Xx e
  Yx : IsConstAlong N.Yx e
  Jy : IsTurning N.Jy e
  Sy : IsTurning N.Sy e
  Xy : IsTurning N.Xy e
  Yy : IsTurning N.Yy e

/-- **The filled operator on the level `m`.** -/
def fillLvl (m : ℕ) (v : P) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  rhoOp ℓ δ h0.le hmono hβ (N.a v) m (crPair Dx Dy hℓ δ h0 hmono m (v, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v m h))) +
    N.fillOp hℓ δ h0.le hmono hβ v m h

/-- It is the filled section of the strong bundle, on the level `m`. -/
theorem toBase_fillLvl (hF : ∀ p ∈ N.D ∩ N.C, N.a p ≠ 0 → N.IsoAt hℓ δ h0.le hmono hβ p) (h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0) (m : ℕ) (v : P) (h k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
    (hh : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m h = h₀) :
    (N.spliceFiller hℓ δ h0 hmono hβ hF).fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀ (v, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m k) =
      (pairSc ℓ δ h0.le hmono (Option ι)).toBase m (fillLvl N Dx Dy hℓ δ h0 hmono hβ m v (h + k)) := by
  have g1 : h₀ + (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m k = (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m (h + k) := by rw [map_add, hh]
  rw [fillLvl, map_add, (rhoOp ℓ δ h0.le hmono hβ (N.a v)).toBase_comm, toBase_crPair, (gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v)).toBase_comm,
    (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v).toBase_comm, (N.fillOp hℓ δ h0.le hmono hβ v).toBase_comm, ← g1]
  rfl

variable {χ : ℝ → ℝ} {m : ℕ} (F : ShearFns ℓ δ h0.le hmono χ m) (F' : ShearFns (ℓ + 1) δ h0.le hmono χ m) (e : P)

/-! ## 2. The section after the shear -/

/-- `X^θ` on the pairs. -/
def xSh {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (F : ShearFns ℓ δ h0.le hmono χ m) (c : P × ℝ) (w : (pairSc ℓ δ h0.le hmono κ) m) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  (N.Xx.lvl (SFT.Orbit.modP ℓ δ h0.le hmono) (NeckData.two_le_P δ h0.le hmono hℓ) c.1 m w.1, shMul hℓ F e N.Xy (c, w.2))

/-- The projection after the shear. -/
def projSh (b : P) (c : P × ℝ) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m :=
  rhoOp (ℓ + 1) δ h0.le hmono hβ (N.a b) m h +
    (-(1 / 2) : ℝ) • xSh N δ h0 hmono e (by omega) F' c (rkOp (ℓ + 1) δ h0.le hmono (isStep_F3 hβ) (ℓ + 1) (by omega) (N.a b) m (N.yOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono c.1 m h))

/-- `D_v + c_v` after the shear. -/
def dcSh (b : P) (c : P × ℝ) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  ((dbarOp (dpP hℓ δ h0.le hmono) N.Jx N.Sx c.1 m h.1, shDbar hℓ F F' e N.Jy N.Sy (c, h.2)) : (pairSc ℓ δ h0.le hmono (Option ι)) m) +
    NeckData.sgnOp δ h0.le hmono m (ctOp ℓ δ h0.le hmono (isStep_deriv hβ) (N.a b) m (NeckData.inPair hℓ δ h0.le hmono m h) +
      (-1 : ℝ) • xSh N δ h0 hmono e hℓ F c (rkOp (ℓ + 1) δ h0.le hmono (isStep_deriv hβ) ℓ (by omega) (N.a b) m (N.yOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono c.1 m h)))

/-- **The filled section after the shear**, with the gluing of `b` and the coefficients at `c = (c, θ)`. -/
def fillSh (b : P) (c : P × ℝ) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  rhoOp ℓ δ h0.le hmono hβ (N.a b) m
      ((Dx.crLvl (dpP hℓ δ h0.le hmono) m (c.1, (gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a b) m (projSh N hℓ δ h0 hmono hβ F' e b c h)).1),
        shCr hℓ F F' e Dy (c, (gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a b) m (projSh N hℓ δ h0 hmono hβ F' e b c h)).2)) : (pairSc ℓ δ h0.le hmono (Option ι)) m) +
    (dcSh N hℓ δ h0 hmono hβ F F' e b c h + (-1 : ℝ) • rhoOp ℓ δ h0.le hmono hβ (N.a b) m (dcSh N hℓ δ h0 hmono hβ F F' e b c h))

section Identity

variable {N Dx Dy δ h0 hmono e F F'} (he : IsShearDir N Dx Dy e) (hχ : IsShearProfile χ) {b c : P} (hc : N.a c = N.a b) (hb : ‖N.a b‖ < 1 / 4) (hb' : N.a b ≠ 0 → ∀ s ≤ -(glLength (N.a b) / 2 - 3), χ s = 1) (θ : ℝ)

include he hc in
lemma a_turn_ne (h : N.a b ≠ 0) : N.a (c + θ • e) ≠ 0 ∧ glLength (N.a (c + θ • e)) = glLength (N.a b) ∧ ∃ n : ℤ, glTwist (N.a (c + θ • e)) = glTwist (N.a b) + θ + n := by
  rw [he.a, hc]
  refine ⟨mul_ne_zero h (Complex.exp_ne_zero _), ?_, glTwist_turn h θ⟩
  rw [glLength, glLength, norm_turn]

include he hc in
lemma a_turn_zero (h : N.a b = 0) : N.a (c + θ • e) = 0 := by rw [he.a, hc, h, zero_mul]

include he hc in
lemma a_turn_norm : ‖N.a (c + θ • e)‖ = ‖N.a b‖ := by rw [he.a, hc, norm_turn]

include he hχ hc hb hb'

lemma gluCut_turn {ℓ : ℕ} (hk : 2 ≤ ℓ + m) (x : (pairSc ℓ δ h0.le hmono (Option ι)) m) :
    gluCut ℓ δ h0.le hmono hβ (Option ι) (N.a (c + θ • e)) m (pairShear ℓ δ h0.le hmono (Option ι) χ θ m x) = pairShear ℓ δ h0.le hmono (Option ι) χ θ m (gluCut ℓ δ h0.le hmono hβ (Option ι) (N.a b) m x) := by
  rcases eq_or_ne (N.a b) 0 with h | h
  · rw [a_turn_zero he hc θ h, h, gluCut_zero, gluCut_zero]
  obtain ⟨h1, h2, h3⟩ := a_turn_ne he hc θ h
  have h4 : (1 : ℝ) / 4 ≤ stepRad 3 := quarter_le_stepRad (by norm_num)
  exact gluCut_shear hβ hχ h2 h3 (fun s hs => hb' h s (by rwa [h2] at hs)) hk h1 h ((a_turn_norm he hc θ).trans_lt (hb.trans_le h4)) (hb.trans_le h4) x

lemma rhoOp_turn {ℓ : ℕ} (hk : 2 ≤ ℓ + m) (x : (pairSc ℓ δ h0.le hmono (Option ι)) m) :
    rhoOp ℓ δ h0.le hmono hβ (N.a (c + θ • e)) m (pairShear ℓ δ h0.le hmono (Option ι) χ θ m x) = pairShear ℓ δ h0.le hmono (Option ι) χ θ m (rhoOp ℓ δ h0.le hmono hβ (N.a b) m x) := by
  rcases eq_or_ne (N.a b) 0 with h | h
  · rw [a_turn_zero he hc θ h, h, rhoOp_zero, rhoOp_zero]
  obtain ⟨h1, h2, h3⟩ := a_turn_ne he hc θ h
  exact rhoOp_shear hβ hχ h2 h3 (fun s hs => hb' h s (by rwa [h2] at hs)) hk h1 h ((a_turn_norm he hc θ).trans_lt (hb.trans (by norm_num))) (hb.trans (by norm_num)) x

lemma ctOp_turn {ℓ : ℕ} (hk : 2 ≤ ℓ + m) (x : (pairSc ℓ δ h0.le hmono (Option ι)) m) :
    ctOp ℓ δ h0.le hmono (isStep_deriv hβ) (N.a (c + θ • e)) m (pairShear ℓ δ h0.le hmono (Option ι) χ θ m x) = pairShear ℓ δ h0.le hmono (Option ι) χ θ m (ctOp ℓ δ h0.le hmono (isStep_deriv hβ) (N.a b) m x) := by
  rcases eq_or_ne (N.a b) 0 with h | h
  · rw [a_turn_zero he hc θ h, h, ctOp_zero, ctOp_zero, map_zero]
  obtain ⟨h1, h2, h3⟩ := a_turn_ne he hc θ h
  have h4 : (1 : ℝ) / 4 ≤ stepRad 1 := quarter_le_stepRad (by norm_num)
  exact ctOp_shear hχ h2 h3 (fun s hs => hb' h s (by rwa [h2] at hs)) hk (isStep_deriv hβ) (by norm_num) h1 h ((a_turn_norm he hc θ).trans_lt (hb.trans_le h4)) (hb.trans_le h4) x

/-- **The coefficients of the terms of rank one do not depend on `θ`.** -/
lemma rkOp_turn {f : ℝ → ℝ} {c₀ M : ℝ} (hf : IsStep f c₀ M) (ℓ' : ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : (pairSc ℓ δ h0.le hmono (Option ι)) m) :
    rkOp ℓ δ h0.le hmono hf ℓ' hℓ (N.a (c + θ • e)) m (N.yOp hℓ δ h0.le hmono (c + θ • e) m (pairShear ℓ δ h0.le hmono (Option ι) χ θ m x)) = rkOp ℓ δ h0.le hmono hf ℓ' hℓ (N.a b) m (N.yOp hℓ δ h0.le hmono c m x) := by
  have hk : 2 ≤ ℓ + m := by omega
  rcases eq_or_ne (N.a b) 0 with h | h
  · rw [a_turn_zero he hc θ h, h, rkOp_zero, rkOp_zero]
  obtain ⟨h1, h2, h3⟩ := a_turn_ne he hc θ h
  have hn : ‖N.a (c + θ • e)‖ < 1 / 2 := (a_turn_norm he hc θ).trans_lt (hb.trans (by norm_num))
  obtain ⟨u, v, rfl⟩ := exists_pr m x
  rw [← rkOp_eq_of_norm hf ℓ' hℓ (iff_of_false h1 h) h2 hn (hb.trans (by norm_num)), pairShear_pr hχ]
  refine (congrArg _ (NeckData.yOp_pr (h0 := h0.le) (hmono := hmono) N hℓ (c + θ • e) m u fun i => shearCyl ℓ δ h0.le hmono χ θ m (v i))).trans (Eq.trans ?_ (congrArg _ (NeckData.yOp_pr (h0 := h0.le) (hmono := hmono) N hℓ c m u v)).symm)
  have e1 : mulT hk N.Yx (c + θ • e) u = mulT hk N.Yx c u := funext fun j => H_ext (by
    filter_upwards [val_mulT hk N.Yx (c + θ • e) u j, val_mulT hk N.Yx c u j] with y e1 e2
    rw [e1, e2]; exact Finset.sum_congr rfl fun i _ => by rw [he.Yx])
  rw [e1]
  refine rkOp_congr hf ℓ' hℓ h1 hn hk (θ := θ) fun j t => ?_
  have h5 : χ (-(glLength (N.a (c + θ • e)) / 2)) = 1 := hb' h _ (by rw [h2]; linarith)
  refine (evC_mulT hk N.Yy (c + θ • e) (fun i => shearCyl ℓ δ h0.le hmono χ θ m (v i)) j _).trans (Eq.trans ?_ (evC_mulT hk N.Yy c v j _).symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg₂ (· * ·) (he.Yy j i c θ t) ?_
  refine (congrFun (evC_shearCyl hχ hk θ (v i)) _).trans ?_
  rw [h5, mul_one]

omit he hχ hc hb hb' in
lemma lvl_const {κ' ι' : Type} [Fintype κ'] [Fintype ι'] {B : LoopMat P κ' ι'} (hB : IsConstAlong B e) {I : Set ℝ} {E : ScBanach} (M : SobModel I E) (hk : ∀ m, 2 ≤ M.k m) (w : ι' → E m) :
    B.lvl M hk (c + θ • e) m w = B.lvl M hk c m w := funext fun j => (M.ext_iff _ _).2 (by
  filter_upwards [B.fn_lvl M hk (c + θ • e) m w j, B.fn_lvl M hk c m w j] with y e1 e2 hy
  rw [e1 hy, e2 hy]; exact Finset.sum_congr rfl fun i _ => by rw [hB])

omit hc hb hb' in
/-- `X(c + θe) w = Sh_θ (X^θ(c) w)`, if the shear does not change `w`. -/
lemma xSh_turn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (F : ShearFns ℓ δ h0.le hmono χ m) {w : (pairSc ℓ δ h0.le hmono κ) m} (hw : pairShear ℓ δ h0.le hmono κ χ θ m w = w) :
    N.xOp hℓ δ h0.le hmono (c + θ • e) m w = pairShear ℓ δ h0.le hmono (Option ι) χ θ m (xSh N δ h0 hmono e hℓ F (c, θ) w) := by
  refine Prod.ext (lvl_const θ he.Xx (SFT.Orbit.modP ℓ δ h0.le hmono) (NeckData.two_le_P δ h0.le hmono hℓ) w.1) (funext fun j => ?_)
  have h1 := shear_shMul hℓ F e hχ he.Xy c θ w.2 (NeckData.two_le_N δ h0.le hmono hℓ) j
  refine Eq.trans ?_ h1
  exact congrArg (fun z => N.Xy.lvl (SFT.Orbit.modN ℓ δ h0.le hmono) (NeckData.two_le_N δ h0.le hmono hℓ) (c + θ • e) m z j) (congrArg Prod.snd hw).symm

omit hc hb hb' in
/-- The operators `D_v` after the shear. -/
lemma dOp_turn (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : N.dOp hℓ δ h0.le hmono (c + θ • e) m (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h) =
    pairShear ℓ δ h0.le hmono (Option ι) χ θ m ((dbarOp (dpP hℓ δ h0.le hmono) N.Jx N.Sx c m h.1, shDbar hℓ F F' e N.Jy N.Sy ((c, θ), h.2)) : (pairSc ℓ δ h0.le hmono (Option ι)) m) := by
  refine Prod.ext (funext fun i => ?_) (shear_shDbar hℓ F F' e hχ he.Jy he.Sy c θ h.2)
  have h1 := congrFun (lvl_const (c := c) θ he.Jx (SFT.Orbit.modP ℓ δ h0.le hmono) (dpP hℓ δ h0.le hmono).two_le fun i => (dpP hℓ δ h0.le hmono).dt m (h.1 i)) i
  have h2 := congrFun (lvl_const (c := c) θ he.Sx (SFT.Orbit.modP ℓ δ h0.le hmono) (dpP hℓ δ h0.le hmono).two_le fun i => (dpP hℓ δ h0.le hmono).incl m (h.1 i)) i
  exact congrArg ((dpP hℓ δ h0.le hmono).ds m (h.1 i) + ·) (congrArg₂ (· + ·) h1 h2)

omit hc hb hb' in
/-- The Cauchy–Riemann operators after the shear. -/
lemma crPair_turn (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : crPair Dx Dy hℓ δ h0 hmono m (c + θ • e, pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h) =
    pairShear ℓ δ h0.le hmono (Option ι) χ θ m ((Dx.crLvl (dpP hℓ δ h0.le hmono) m (c, h.1), shCr hℓ F F' e Dy ((c, θ), h.2)) : (pairSc ℓ δ h0.le hmono (Option ι)) m) := by
  refine Prod.ext ?_ (shear_shCr hℓ F F' e hχ he.Dy c θ h.2)
  refine (SFT.Orbit.modP ℓ δ h0.le hmono).vfn_ext ?_
  filter_upwards [Dx.vfn_crLvl (dpP hℓ δ h0.le hmono) (c + θ • e) h.1, Dx.vfn_crLvl (dpP hℓ δ h0.le hmono) c h.1] with y e1 e2 hy
  have q2 : Dx.qt (c + θ • e, y.2) = Dx.qt (c, y.2) := by
    have h1 := Dx.hasDerivAt_q (c + θ • e) y.2
    rw [show (fun t => Dx.q (c + θ • e, t)) = fun t => Dx.q (c, t) from funext fun t => he.Dx_q c θ t] at h1
    exact h1.unique (Dx.hasDerivAt_q c y.2)
  refine (e1 hy).trans (Eq.trans ?_ (e2 hy).symm)
  simp only [CRData.expr, he.Dx_J, he.Dx_q, q2]

omit hc hb hb' he in
lemma inPair_turn (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    NeckData.inPair hℓ δ h0.le hmono m (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h) = pairShear ℓ δ h0.le hmono (Option ι) χ θ m (NeckData.inPair hℓ δ h0.le hmono m h) :=
  Prod.ext rfl (funext fun i => incl_shear hℓ hχ θ (h.2 i))

omit hc hb hb' he hχ in
lemma sgnOp_turn (h : (pairSc ℓ δ h0.le hmono (Option ι)) m) :
    NeckData.sgnOp δ h0.le hmono m (pairShear ℓ δ h0.le hmono (Option ι) χ θ m h) = pairShear ℓ δ h0.le hmono (Option ι) χ θ m (NeckData.sgnOp δ h0.le hmono m h) := rfl

/-- **The projection after the shear.** -/
theorem projOp_turn (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ (c + θ • e) m (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h) =
    pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m (projSh N hℓ δ h0 hmono hβ F' e b (c, θ) h) := by
  have hn : ‖N.a b‖ < 1 / 2 := hb.trans (by norm_num)
  change rhoOp (ℓ + 1) δ h0.le hmono hβ (N.a (c + θ • e)) m _ + (-(1 / 2) : ℝ) • N.xOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono (c + θ • e) m (rkOp (ℓ + 1) δ h0.le hmono (isStep_F3 hβ) (ℓ + 1) (by omega) (N.a (c + θ • e)) m
    (N.yOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono (c + θ • e) m (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h))) = _
  rw [rhoOp_turn hβ he hχ hc hb hb' θ (by omega), rkOp_turn (h0 := h0) he hχ hc hb hb' θ (isStep_F3 hβ) (ℓ + 1) (by omega) h,
    xSh_turn (h0 := h0) he hχ θ (by omega) F' (shear_rkOp hχ θ (isStep_F3 hβ) (ℓ + 1) (by omega) (by omega) hn _), projSh, map_add, map_smul]
  all_goals exact h0

/-- **`D_v + c_v` after the shear.** -/
theorem dcOp_turn (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : N.dcOp hℓ δ h0.le hmono hβ (c + θ • e) m (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h) =
    pairShear ℓ δ h0.le hmono (Option ι) χ θ m (dcSh N hℓ δ h0 hmono hβ F F' e b (c, θ) h) := by
  have hn : ‖N.a b‖ < 1 / 2 := hb.trans (by norm_num)
  change N.dOp hℓ δ h0.le hmono (c + θ • e) m _ + NeckData.sgnOp δ h0.le hmono m (ctOp ℓ δ h0.le hmono (isStep_deriv hβ) (N.a (c + θ • e)) m (NeckData.inPair hℓ δ h0.le hmono m (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h)) +
    (-1 : ℝ) • N.xOp hℓ δ h0.le hmono (c + θ • e) m (rkOp (ℓ + 1) δ h0.le hmono (isStep_deriv hβ) ℓ (by omega) (N.a (c + θ • e)) m
    (N.yOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono (c + θ • e) m (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h)))) = _
  rw [dOp_turn (F := F) (F' := F') hℓ he hχ θ h, inPair_turn hℓ hχ θ h, ctOp_turn hβ he hχ hc hb hb' θ (by omega), rkOp_turn (h0 := h0) he hχ hc hb hb' θ (isStep_deriv hβ) ℓ (by omega) h,
    xSh_turn (h0 := h0) he hχ θ hℓ F (shear_rkOp hχ θ (isStep_deriv hβ) ℓ (by omega) hℓ hn _), dcSh, ← map_smul, ← map_add, sgnOp_turn, ← map_add]
  all_goals exact h0

/-- **The filled section after the shear**: `𝐟(c + θe, Sh_θ h) = Sh_θ 𝐟'(b, (c, θ), h)`. -/
theorem shear_fillSh (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : fillLvl N Dx Dy hℓ δ h0 hmono hβ m (c + θ • e) (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h) =
    pairShear ℓ δ h0.le hmono (Option ι) χ θ m (fillSh N Dx Dy hℓ δ h0 hmono hβ F F' e b (c, θ) h) := by
  change rhoOp ℓ δ h0.le hmono hβ (N.a (c + θ • e)) m (crPair Dx Dy hℓ δ h0 hmono m (c + θ • e, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a (c + θ • e)) m
    (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ (c + θ • e) m (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h)))) +
    (N.dcOp hℓ δ h0.le hmono hβ (c + θ • e) m (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h) + (-1 : ℝ) • rhoOp ℓ δ h0.le hmono hβ (N.a (c + θ • e)) m
      (N.dcOp hℓ δ h0.le hmono hβ (c + θ • e) m (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h))) = _
  rw [projOp_turn (F' := F') hℓ hβ he hχ hc hb hb' θ h, gluCut_turn hβ he hχ hc hb hb' θ (by omega), crPair_turn (F := F) (F' := F') hℓ he hχ θ, dcOp_turn (F := F) (F' := F') hℓ hβ he hχ hc hb hb' θ h,
    rhoOp_turn hβ he hχ hc hb hb' θ (by omega), rhoOp_turn hβ he hχ hc hb hb' θ (by omega), fillSh, map_add, map_add, map_smul]
  all_goals exact h0

end Identity

end Neck

end SFT.Filler
