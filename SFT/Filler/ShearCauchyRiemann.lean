import SFT.Filler.ShearReading
import SFT.Filler.LoopOperators
import SFT.Filler.NeckData

/-!
# The Cauchy–Riemann operator on one half of a neck after a shear

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.28 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Theorem 5.1 (the maps `(v, u) ↦ u ∘ ψ_v`).

Let `Sh_θ u(s, t) = u(s, t + θ χ(s))` on `ℝ⁻ × S¹`, where `χ = 1` for `s ≤ -L`.  Let `J(p, ·)` and the loops `q(p, ·)` have the property `J(p + w e, ·) = J(p, ·)`, `q(p + w e, t) = q(p, t + w)`, as at a periodic orbit
with the decoration in the direction `e`.  Then

`𝒟₀(p + θe, Sh_θ k) = Sh_θ 𝒟₀^θ(p, k)`,

where `𝒟₀^θ` has the coefficients of `𝒟₀` at `p + θ(1 - χ(s))e` and the term `½ θ χ'(s) ∂_t k`.  So where `χ = 1` the shear is a rotation and the equation does not change, and `1 - χ` and `χ'` are `0` for `s ≤ -L`.

* `sElem φ`: the functions `φ(s)` as elements of the spaces on all levels; `fnN_shear`, **`fnN_deriv_shear`**: the values of `Sh_θ w`, `∂_s(Sh_θ w)`, `∂_t(Sh_θ w)`.
* `shMul`: the multiplication by `B(p + θ(1 - χ(s))e, t)`; **`shear_shMul`**: `B(p + θe) Sh_θ h = Sh_θ (B^θ(p) h)`; `contDiff_shMul`: it is `C^∞` in `(p, θ, h)` on every level.
* `shCr`: the operator `𝒟₀^θ`; `contDiff_shCr`: it is `C^∞` in `(p, θ, k)` on every level; **`shear_shCr`**: the identity above.
* `shDbar`, `contDiff_shDbar`, **`shear_shDbar`**: the same for the linear operators `∂_s + J(p, t) ∂_t + S(p, t)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.Comp51 SFT SFT.Fredholm SFT.Orbit

noncomputable section

namespace SFT.Filler

/-! ## 1. Functions of `s` -/

section Elem

variable {φ : ℝ → ℝ}

lemma isTest_s (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : IsTest fun x : ℝ × ℝ => φ x.1 where
  smooth := h.comp contDiff_fst
  periodic _ _ := rfl
  bddSupp := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨R, fun s t hs => ?_⟩
    by_contra hn
    have := hR (subset_tsupport _ (show s ∈ Function.support φ from hn))
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The function `φ(s)`** as an element of `H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`. -/
def sElem (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (m : ℕ) : (scHalfNegOff ℓ δ h0 hmono) m :=
  (SFT.Orbit.modN ℓ δ h0 hmono).π m (toH (ℓ + m) (δ_nonneg δ h0 hmono m) (isTest_s h hc))

lemma fn_sElem (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (m : ℕ) : ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN ℓ δ h0 hmono).fn (sElem ℓ δ h0 hmono h hc m) y = φ y.1 := by
  filter_upwards [(SFT.Orbit.modN ℓ δ h0 hmono).fn_π (m := m) (toH (ℓ + m) (δ_nonneg δ h0 hmono m) (isTest_s h hc)), Neck.val_toH (m := ℓ + m) (hδ := δ_nonneg δ h0 hmono m) (isTest_s h hc)] with y e1 e2 hy
  exact (e1 hy).trans e2

end Elem

/-! ## 2. The values of a sheared function -/

section Values

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {χ : ℝ → ℝ} (h : IsShearProfile χ) (θ : ℝ) {m : ℕ}

/-- The shear of one function on the second half of the neck. -/
abbrev shN (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (χ : ℝ → ℝ) (θ : ℝ) : ScOperator (scHalfNegOff ℓ δ h0 hmono) (scHalfNegOff ℓ δ h0 hmono) := shear ℓ δ h0 hmono χ (Iio 0) measurableSet_Iio θ

/-- The point `(s, t + θ χ(s))` in the strip. -/
abbrev shPt (χ : ℝ → ℝ) (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := c51_bar (fun y => shearMap χ (θ, y)) x

lemma shPt_eq (χ : ℝ → ℝ) (θ : ℝ) (x : ℝ × ℝ) : ∃ k : ℤ, shPt χ θ x = (x.1, x.2 + θ * χ x.1 + k) := by
  obtain ⟨k, hk⟩ := rot0_eq (x.2 + θ * χ x.1)
  exact ⟨k, Prod.ext rfl hk⟩

include h

/-- The values of `Sh_θ w`. -/
lemma fnN_shear (w : (scHalfNegOff ℓ δ h0 hmono) m) : ∀ᵐ x ∂cyl, x.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN ℓ δ h0 hmono).fn (shN ℓ δ h0 hmono χ θ m w) x = (SFT.Orbit.modN ℓ δ h0 hmono).fn w (shPt χ θ x) := by
  set M := SFT.Orbit.modN ℓ δ h0 hmono
  have e : shN ℓ δ h0 hmono χ θ m w = M.π m (shearCyl ℓ δ h0 hmono χ θ m (M.lift w)) :=
    (congrArg _ (M.π_lift w).symm).trans (shear_mk (h0 := h0) (hmono := hmono) (hI := measurableSet_Iio) h θ m (M.lift w))
  rw [e]
  filter_upwards [M.fn_π (m := m) (shearCyl ℓ δ h0 hmono χ θ m (M.lift w)), coeFn_shearCyl (h0 := h0) (hmono := hmono) h θ m (M.lift w)] with x e1 e2 hx
  exact (e1 hx).trans e2

/-- **The values of the derivatives of `Sh_θ w`.** -/
theorem fnN_deriv_shear (hℓ : 2 ≤ ℓ) (w : (scHalfNegOff (ℓ + 1) δ h0 hmono) m) : ∀ᵐ x ∂cyl, x.1 ∈ Iio (0 : ℝ) →
    (SFT.Orbit.modN ℓ δ h0 hmono).fn ((dpN hℓ δ h0 hmono).ds m (shN (ℓ + 1) δ h0 hmono χ θ m w)) x =
        (SFT.Orbit.modN ℓ δ h0 hmono).fn ((dpN hℓ δ h0 hmono).ds m w) (shPt χ θ x) + θ * deriv χ x.1 * (SFT.Orbit.modN ℓ δ h0 hmono).fn ((dpN hℓ δ h0 hmono).dt m w) (shPt χ θ x) ∧
      (SFT.Orbit.modN ℓ δ h0 hmono).fn ((dpN hℓ δ h0 hmono).dt m (shN (ℓ + 1) δ h0 hmono χ θ m w)) x = (SFT.Orbit.modN ℓ δ h0 hmono).fn ((dpN hℓ δ h0 hmono).dt m w) (shPt χ θ x) := by
  set M := SFT.Orbit.modN (ℓ + 1) δ h0 hmono with hM
  set K := SFT.Orbit.modN ℓ δ h0 hmono
  have hk : 2 ≤ ℓ + 1 + m := by omega
  set u : H (ℓ + 1 + m) (δ_nonneg δ h0 hmono m) := M.lift w
  have hu : ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → M.fn w y = evC hk u y := (evC_ae hk u).mono fun y e _ => e
  have hs : Continuous fun x : ℝ × ℝ => evC hk u (x.1, x.2 + θ * χ x.1) :=
    (continuous_evC hk u).comp (continuous_fst.prodMk (continuous_snd.add (continuous_const.mul (h.smooth.continuous.comp continuous_fst))))
  have hv : ∀ᵐ x ∂cyl, x.1 ∈ Iio (0 : ℝ) → M.fn (shN (ℓ + 1) δ h0 hmono χ θ m w) x = evC hk u (x.1, x.2 + θ * χ x.1) := by
    filter_upwards [fnN_shear (h0 := h0) (hmono := hmono) h θ w, ae_shear h θ hu] with x e1 e2 hx
    obtain ⟨k, hk'⟩ := shPt_eq χ θ x
    have e3 := e2 (show (shPt χ θ x).1 ∈ Iio (0 : ℝ) from hx)
    exact (e1 hx).trans (e3.trans (by rw [show c51_bar (fun y => shearMap χ (θ, y)) x = shPt χ θ x from rfl, hk', evC_perInt]))
  filter_upwards [(dpN hℓ δ h0 hmono).hasFDerivAt_rep (shN (ℓ + 1) δ h0 hmono χ θ m w) hs.continuousOn hv, ae_shear h θ ((dpN hℓ δ h0 hmono).hasFDerivAt_rep w (continuous_evC hk u).continuousOn hu)] with x e1 e2 hx
  have g1 := e1 hx
  have g2 := e2 (show (shPt χ θ x).1 ∈ Iio (0 : ℝ) from hx)
  change HasFDerivAt (evC hk u) (K.fn ((dpN hℓ δ h0 hmono).ds m w) (shPt χ θ x) • _ + K.fn ((dpN hℓ δ h0 hmono).dt m w) (shPt χ θ x) • _) (shPt χ θ x) at g2
  set a := K.fn ((dpN hℓ δ h0 hmono).ds m w) (shPt χ θ x)
  set b := K.fn ((dpN hℓ δ h0 hmono).dt m w) (shPt χ θ x)
  obtain ⟨k, hk'⟩ := shPt_eq χ θ x
  rw [hk'] at g2
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => χ y.1) (deriv χ x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    ((h.smooth.differentiable (by simp)) x.1).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => (y.1, y.2 + θ * χ y.1 + (k : ℝ))) _ x := hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.add (h1.const_mul θ)).add_const (k : ℝ))
  have h3 := HasFDerivAt.comp (g := evC hk u) x g2 h2
  have h4 : (evC hk u ∘ fun y : ℝ × ℝ => (y.1, y.2 + θ * χ y.1 + (k : ℝ))) = fun x : ℝ × ℝ => evC hk u (x.1, x.2 + θ * χ x.1) := funext fun y => evC_perInt hk u _ _ k
  rw [h4] at h3
  have h5 := g1.unique h3
  have e3 := DFunLike.congr_fun h5 (1, 0)
  have e4 := DFunLike.congr_fun h5 (0, 1)
  simp at e3 e4
  exact ⟨e3.trans (by ring), e4⟩

end Values

/-! ## 3. Multiplications -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ ι : Type} [Fintype κ] [Fintype ι]

/-- The functions `1 - χ` and `χ'` on `ℝ⁻ × S¹`. -/
structure ShearFns (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (χ : ℝ → ℝ) (m : ℕ) where
  /-- `1 - χ` -/
  c : (scHalfNegOff ℓ δ h0 hmono) m
  /-- `χ'` -/
  d : (scHalfNegOff ℓ δ h0 hmono) m
  fn_c : ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN ℓ δ h0 hmono).fn c y = 1 - χ y.1
  fn_d : ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN ℓ δ h0 hmono).fn d y = deriv χ y.1

/-- They are in the spaces, if `χ = 1` for `s ≤ -L`. -/
theorem nonempty_shearFns (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {χ : ℝ → ℝ} (h : IsShearProfile χ) {L : ℝ} (hL : ∀ s ≤ -L, χ s = 1) (m : ℕ) : Nonempty (ShearFns ℓ δ h0 hmono χ m) := by
  obtain ⟨β, hβ⟩ : ∃ β, IsCutoff β := ⟨_, isCutoff_stdCutoff⟩
  have h1 : ContDiff ℝ ∞ fun s => (1 - χ s) * β (s - 1) := (contDiff_const.sub h.smooth).mul (hβ.smooth.comp (contDiff_id.sub contDiff_const))
  have h2 : HasCompactSupport fun s => (1 - χ s) * β (s - 1) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L) (b := 2)) fun s hs => ?_
    by_contra hn
    apply hs
    rw [mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn | hn
    · change (1 - χ s) * _ = 0
      rw [hL s hn.le, sub_self, zero_mul]
    · change _ * β (s - 1) = 0
      rw [hβ.zero_of_ge (by linarith), mul_zero]
  have h3 : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 h.smooth).2
  refine ⟨⟨sElem ℓ δ h0 hmono h1 h2 m, sElem ℓ δ h0 hmono h3 h.compact m, ?_, fn_sElem ℓ δ h0 hmono h3 h.compact m⟩⟩
  filter_upwards [fn_sElem ℓ δ h0 hmono h1 h2 m] with y e hy
  have hy' : y.1 < 0 := hy
  rw [e hy, hβ.one_of_le _ (by linarith), mul_one]

/-- `G(p + z₀ e, t, z)`, with one more variable `z₀`. -/
def extC (e : P) (G : P × ℝ × (ι → ℝ) → ℝ) (x : P × ℝ × (Option ι → ℝ)) : ℝ := G (x.1 + x.2.2 none • e, x.2.1, fun l => x.2.2 (some l))

lemma smT_extC (e : P) {G : P × ℝ × (ι → ℝ) → ℝ} (hG : SmT G) : SmT (extC e G) where
  smooth := hG.smooth.comp (by fun_prop)
  periodic p t z := hG.periodic _ _ _

lemma nem_extC (e : P) {G : P × ℝ × (ι → ℝ) → ℝ} (hG : Nem G) : Nem (extC e G) where
  toSmT := smT_extC e hG.toSmT
  zero _ _ := hG.zero _ _

/-- The variables `(θ(1 - χ), k)`. -/
def extV {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E) (θ : ℝ) (k : ι → E) : Option ι → E := fun o => o.elim (θ • c) k

lemma contDiff_extV {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) {f : X → ℝ} {g : X → ι → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => extV c (f x) (g x) := contDiff_pi.2 fun o => by
  cases o with
  | none => exact hf.smul contDiff_const
  | some l => exact (contDiff_apply ℝ E l).comp hg

section Ops

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {χ : ℝ → ℝ} {m : ℕ} (F : ShearFns ℓ δ h0 hmono χ m) (F' : ShearFns (ℓ + 1) δ h0 hmono χ m) (e : P)

lemma fn_extV (θ : ℝ) (k : ι → (scHalfNegOff ℓ δ h0 hmono) m) : ∀ᵐ y ∂cyl, ∀ o, y.1 ∈ Iio (0 : ℝ) →
    (SFT.Orbit.modN ℓ δ h0 hmono).fn (extV F.c θ k o) y = extV (1 - χ y.1) θ (fun l => (SFT.Orbit.modN ℓ δ h0 hmono).fn (k l) y) o := by
  refine ae_all_iff.2 fun o => ?_
  cases o with
  | none =>
    filter_upwards [(SFT.Orbit.modN ℓ δ h0 hmono).fn_smul θ F.c, F.fn_c] with y e1 e2 hy
    exact (e1 hy).trans (congrArg (θ * ·) (e2 hy))
  | some l => exact ae_of_all _ fun y _ => rfl

/-- **The multiplication by `B(p + θ(1 - χ(s))e, t)`.** -/
def shMul (B : LoopMat P κ ι) (x : (P × ℝ) × (ι → (scHalfNegOff ℓ δ h0 hmono) m)) : κ → (scHalfNegOff ℓ δ h0 hmono) m := fun j =>
  (SFT.Orbit.modN ℓ δ h0 hmono).comp (nem_extC e (B.nem j)) (show 2 ≤ ℓ + m by omega) (x.1.1, extV F.c x.1.2 x.2)

theorem contDiff_shMul (B : LoopMat P κ ι) : ContDiff ℝ ∞ (shMul hℓ F e B) := contDiff_pi.2 fun j =>
  ((SFT.Orbit.modN ℓ δ h0 hmono).contDiff_comp (nem_extC e (B.nem j)) (show 2 ≤ ℓ + m by omega)).comp
    ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_extV F.c (contDiff_snd.comp contDiff_fst) contDiff_snd))

lemma fn_shMul (B : LoopMat P κ ι) (p : P) (θ : ℝ) (k : ι → (scHalfNegOff ℓ δ h0 hmono) m) (j : κ) : ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) →
    (SFT.Orbit.modN ℓ δ h0 hmono).fn (shMul hℓ F e B ((p, θ), k) j) y = ∑ i, B.B j i (p + (θ * (1 - χ y.1)) • e, y.2) * (SFT.Orbit.modN ℓ δ h0 hmono).fn (k i) y := by
  filter_upwards [(SFT.Orbit.modN ℓ δ h0 hmono).fn_comp (nem_extC e (B.nem j)) (show 2 ≤ ℓ + m by omega) (p, extV F.c θ k), fn_extV F θ k] with y e1 e2 hy
  refine (e1 hy).trans ?_
  rw [show (fun o => (SFT.Orbit.modN ℓ δ h0 hmono).fn (extV F.c θ k o) y) = _ from funext fun o => e2 o hy]
  rfl

/-- `B(p + we, t) = B(p, t + w)`. -/
def IsTurning (B : LoopMat P κ ι) (e : P) : Prop := ∀ j i p (w t : ℝ), B.B j i (p + w • e, t) = B.B j i (p, t + w)

lemma turn_eq {χ : ℝ → ℝ} {B : LoopMat P κ ι} (hB : IsTurning B e) (p : P) (θ : ℝ) (x : ℝ × ℝ) (j : κ) (i : ι) :
    B.B j i (p + (θ * (1 - χ (shPt χ θ x).1)) • e, (shPt χ θ x).2) = B.B j i (p + θ • e, x.2) := by
  obtain ⟨k, hk⟩ := shPt_eq χ θ x
  rw [hB, hB, hk]
  change B.B j i (p, x.2 + θ * χ x.1 + k + θ * (1 - χ x.1)) = _
  rw [show x.2 + θ * χ x.1 + k + θ * (1 - χ x.1) = x.2 + θ + k by ring, B.add_int]

/-- **`B(p + θe) Sh_θ h = Sh_θ (B^θ(p) h)`.** -/
theorem shear_shMul (h : IsShearProfile χ) {B : LoopMat P κ ι} (hB : IsTurning B e) (p : P) (θ : ℝ) (k : ι → (scHalfNegOff ℓ δ h0 hmono) m) (hk : ∀ m, 2 ≤ (SFT.Orbit.modN ℓ δ h0 hmono).k m) (j : κ) :
    B.lvl (SFT.Orbit.modN ℓ δ h0 hmono) hk (p + θ • e) m (fun i => shN ℓ δ h0 hmono χ θ m (k i)) j = shN ℓ δ h0 hmono χ θ m (shMul hℓ F e B ((p, θ), k) j) := by
  refine ((SFT.Orbit.modN ℓ δ h0 hmono).ext_iff _ _).2 ?_
  have e3 : ∀ᵐ x ∂cyl, ∀ i, x.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN ℓ δ h0 hmono).fn (shN ℓ δ h0 hmono χ θ m (k i)) x = (SFT.Orbit.modN ℓ δ h0 hmono).fn (k i) (shPt χ θ x) := ae_all_iff.2 fun i => fnN_shear h θ (k i)
  filter_upwards [B.fn_lvl (SFT.Orbit.modN ℓ δ h0 hmono) hk (p + θ • e) m (fun i => shN ℓ δ h0 hmono χ θ m (k i)) j, fnN_shear h θ (shMul hℓ F e B ((p, θ), k) j), ae_shear h θ (fn_shMul hℓ F e B p θ k j), e3] with x e1 e2 e4 e5 hx
  rw [e1 hx, e2 hx]
  refine Eq.trans ?_ (e4 (show (shPt χ θ x).1 ∈ Iio (0 : ℝ) from hx)).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e5 i hx]
  exact congrArg (· * _) (turn_eq e hB p θ x j i).symm

end Ops

/-! ## 4. The nonlinear operator -/

section CR

open SFT.Orbit

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {χ : ℝ → ℝ} {m : ℕ} (F : ShearFns ℓ δ h0 hmono χ m) (F' : ShearFns (ℓ + 1) δ h0 hmono χ m) (e : P)

lemma smT_coord : SmT fun x : P × ℝ × (Unit → ℝ) => x.2.2 () where
  smooth := by fun_prop
  periodic _ _ _ := rfl

/-- The product `χ' w`. -/
def dMul (w : (scHalfNegOff ℓ δ h0 hmono) m) : (scHalfNegOff ℓ δ h0 hmono) m :=
  (SFT.Orbit.modN (ℓ + 1) δ h0 hmono).mulComp (SFT.Orbit.modN ℓ δ h0 hmono) (A := fun _ : Unit => fun x : ℝ × ℝ × (Unit → ℝ) => x.2.2 ()) (fun _ => smT_coord)
    (show 3 ≤ ℓ + 1 + m by omega) (show 2 ≤ ℓ + m by omega) (show ℓ + m ≤ ℓ + 1 + m by omega) (0, (fun _ => F'.d), fun _ => w)

lemma contDiff_dMul : ContDiff ℝ ∞ (dMul hℓ F') :=
  ((SFT.Orbit.modN (ℓ + 1) δ h0 hmono).contDiff_mulComp (SFT.Orbit.modN ℓ δ h0 hmono) (A := fun _ : Unit => fun x : ℝ × ℝ × (Unit → ℝ) => x.2.2 ()) (fun _ => smT_coord)
    (show 3 ≤ ℓ + 1 + m by omega) (show 2 ≤ ℓ + m by omega) (show ℓ + m ≤ ℓ + 1 + m by omega)).comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_pi.2 fun _ => contDiff_id)))

lemma fn_dMul (w : (scHalfNegOff ℓ δ h0 hmono) m) : ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN ℓ δ h0 hmono).fn (dMul hℓ F' w) y = deriv χ y.1 * (SFT.Orbit.modN ℓ δ h0 hmono).fn w y := by
  filter_upwards [(SFT.Orbit.modN (ℓ + 1) δ h0 hmono).fn_mulComp (SFT.Orbit.modN ℓ δ h0 hmono) (A := fun _ : Unit => fun x : ℝ × ℝ × (Unit → ℝ) => x.2.2 ()) (fun _ => smT_coord)
    (show 3 ≤ ℓ + 1 + m by omega) (show 2 ≤ ℓ + m by omega) (show ℓ + m ≤ ℓ + 1 + m by omega) (0, (fun _ => F'.d), fun _ => w), F'.fn_d] with y e1 e2 hy
  refine (e1 hy).trans ?_
  rw [Finset.univ_unique, Finset.sum_singleton, e2 hy]

open scoped Classical in
/-- **The operator `𝒟₀^θ`**: `𝒟₀` with the coefficients at `p + θ(1 - χ(s))e`, and `½ θ χ'(s) ∂_t k`. -/
def shCr (D : CRData P ι) (x : (P × ℝ) × (Option ι → (scHalfNegOff (ℓ + 1) δ h0 hmono) m)) : Option ι → (scHalfNegOff ℓ δ h0 hmono) m := fun i =>
  (1 / 2 : ℝ) • (dpN hℓ δ h0 hmono).ds m (x.2 i) +
    (SFT.Orbit.modN (ℓ + 1) δ h0 hmono).mulComp (SFT.Orbit.modN ℓ δ h0 hmono) (fun j => smT_extC e (D.smT_coef i j)) (show 3 ≤ ℓ + 1 + m by omega) (show 2 ≤ ℓ + m by omega) (show ℓ + m ≤ ℓ + 1 + m by omega)
      (x.1.1, extV F'.c x.1.2 (fun l => x.2 (some l)), fun j => (dpN hℓ δ h0 hmono).dt m (x.2 j)) +
    (SFT.Orbit.modN ℓ δ h0 hmono).comp (nem_extC e (D.nem_zeroth i)) (show 2 ≤ ℓ + m by omega) (x.1.1, extV F.c x.1.2 fun l => (dpN hℓ δ h0 hmono).incl m (x.2 (some l))) +
    (1 / 2 * x.1.2) • dMul hℓ F' ((dpN hℓ δ h0 hmono).dt m (x.2 i))

/-- **`𝒟₀^θ(p, k)` is `C^∞` in `(p, θ, k)`** on every level. -/
theorem contDiff_shCr (D : CRData P ι) : ContDiff ℝ ∞ (shCr hℓ F F' e D) := by
  classical
  refine contDiff_pi.2 fun i => ?_
  have hc : ∀ o, ContDiff ℝ ∞ fun x : (P × ℝ) × (Option ι → (scHalfNegOff (ℓ + 1) δ h0 hmono) m) => x.2 o := fun o => (contDiff_apply ℝ _ o).comp contDiff_snd
  have hp : ContDiff ℝ ∞ fun x : (P × ℝ) × (Option ι → (scHalfNegOff (ℓ + 1) δ h0 hmono) m) => x.1.1 := contDiff_fst.comp contDiff_fst
  have hθ : ContDiff ℝ ∞ fun x : (P × ℝ) × (Option ι → (scHalfNegOff (ℓ + 1) δ h0 hmono) m) => x.1.2 := contDiff_snd.comp contDiff_fst
  have h1 : ContDiff ℝ ∞ fun x : (P × ℝ) × (Option ι → (scHalfNegOff (ℓ + 1) δ h0 hmono) m) => (1 / 2 : ℝ) • (dpN hℓ δ h0 hmono).ds m (x.2 i) :=
    ((1 / 2 : ℝ) • (dpN hℓ δ h0 hmono).ds m).contDiff.comp (hc i)
  have h2 := ((SFT.Orbit.modN (ℓ + 1) δ h0 hmono).contDiff_mulComp (SFT.Orbit.modN ℓ δ h0 hmono) (fun j => smT_extC e (D.smT_coef i j)) (show 3 ≤ ℓ + 1 + m by omega) (show 2 ≤ ℓ + m by omega)
    (show ℓ + m ≤ ℓ + 1 + m by omega)).comp (hp.prodMk ((contDiff_extV F'.c hθ (contDiff_pi.2 fun l => hc (some l))).prodMk (contDiff_pi.2 fun j => ((dpN hℓ δ h0 hmono).dt m).contDiff.comp (hc j))))
  have h3 := ((SFT.Orbit.modN ℓ δ h0 hmono).contDiff_comp (nem_extC e (D.nem_zeroth i)) (show 2 ≤ ℓ + m by omega)).comp
    (hp.prodMk (contDiff_extV F.c hθ (contDiff_pi.2 fun l => ((dpN hℓ δ h0 hmono).incl m).contDiff.comp (hc (some l)))))
  exact ((h1.add h2).add h3).add ((contDiff_const.mul hθ).smul ((contDiff_dMul hℓ F').comp (((dpN hℓ δ h0 hmono).dt m).contDiff.comp (hc i))))

/-- **The values of `𝒟₀^θ(p, k)`.** -/
theorem vfn_shCr (D : CRData P ι) (p : P) (θ : ℝ) (k : Option ι → (scHalfNegOff (ℓ + 1) δ h0 hmono) m) : ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) →
    (SFT.Orbit.modN ℓ δ h0 hmono).vfn (shCr hℓ F F' e D ((p, θ), k)) y = D.expr (p + (θ * (1 - χ y.1)) • e) y.2 ((SFT.Orbit.modN (ℓ + 1) δ h0 hmono).vfn k y)
      ((SFT.Orbit.modN ℓ δ h0 hmono).vfn (fun o => (dpN hℓ δ h0 hmono).ds m (k o)) y) ((SFT.Orbit.modN ℓ δ h0 hmono).vfn (fun o => (dpN hℓ δ h0 hmono).dt m (k o)) y) +
        (1 / 2 * θ * deriv χ y.1) • (SFT.Orbit.modN ℓ δ h0 hmono).vfn (fun o => (dpN hℓ δ h0 hmono).dt m (k o)) y := by
  classical
  set M := SFT.Orbit.modN (ℓ + 1) δ h0 hmono
  set K := SFT.Orbit.modN ℓ δ h0 hmono
  set h := dpN hℓ δ h0 hmono
  have key : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ Iio (0 : ℝ) → K.fn (shCr hℓ F F' e D ((p, θ), k) i) y =
      1 / 2 * K.fn (h.ds m (k i)) y + (∑ j, D.coef i j (p + (θ * (1 - χ y.1)) • e, y.2, fun l => M.fn (k (some l)) y) * K.fn (h.dt m (k j)) y) +
        D.zeroth i (p + (θ * (1 - χ y.1)) • e, y.2, fun l => M.fn (k (some l)) y) + 1 / 2 * θ * (deriv χ y.1 * K.fn (h.dt m (k i)) y) :=
    ae_all_iff.2 fun i => by
      have g0 : ∀ᵐ y ∂cyl, ∀ l, y.1 ∈ Iio (0 : ℝ) → K.fn (h.incl m (k (some l))) y = M.fn (k (some l)) y := ae_all_iff.2 fun l => h.fn_incl _
      set A := (1 / 2 : ℝ) • h.ds m (k i) with hA
      set B := M.mulComp K (fun j => smT_extC e (D.smT_coef i j)) (show 3 ≤ ℓ + 1 + m by omega) (show 2 ≤ ℓ + m by omega) (show ℓ + m ≤ ℓ + 1 + m by omega) (p, extV F'.c θ (fun l => k (some l)), fun j => h.dt m (k j)) with hB
      set C := K.comp (nem_extC e (D.nem_zeroth i)) (show 2 ≤ ℓ + m by omega) (p, extV F.c θ fun l => h.incl m (k (some l))) with hC
      set G := (1 / 2 * θ) • dMul hℓ F' (h.dt m (k i)) with hG
      have g : shCr hℓ F F' e D ((p, θ), k) i = A + B + C + G := by
        rw [hB]
        unfold shCr
        congr!
      rw [g]
      filter_upwards [K.fn_add (A + B + C) G, K.fn_add (A + B) C, K.fn_add A B, K.fn_smul (1 / 2) (h.ds m (k i)), K.fn_smul (1 / 2 * θ) (dMul hℓ F' (h.dt m (k i))), fn_dMul hℓ F' (h.dt m (k i)),
        M.fn_mulComp K (fun j => smT_extC e (D.smT_coef i j)) (show 3 ≤ ℓ + 1 + m by omega) (show 2 ≤ ℓ + m by omega) (show ℓ + m ≤ ℓ + 1 + m by omega) (p, extV F'.c θ (fun l => k (some l)), fun j => h.dt m (k j)),
        K.fn_comp (nem_extC e (D.nem_zeroth i)) (show 2 ≤ ℓ + m by omega) (p, extV F.c θ fun l => h.incl m (k (some l))), g0, fn_extV F θ (fun l => h.incl m (k (some l))), fn_extV F' θ fun l => k (some l)]
        with y e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 hy
      have a1 : (fun o => K.fn (extV F.c θ (fun l => h.incl m (k (some l))) o) y) = extV (1 - χ y.1) θ fun l => M.fn (k (some l)) y := funext fun o => (e10 o hy).trans (by
        cases o with
        | none => rfl
        | some l => exact e9 l hy)
      have a2 : (fun o => M.fn (extV F'.c θ (fun l => k (some l)) o) y) = extV (1 - χ y.1) θ fun l => M.fn (k (some l)) y := funext fun o => e11 o hy
      rw [e1 hy, e2 hy, e3 hy, hA, hG, e4 hy, e5 hy, e6 hy, hB, e7 hy, hC, e8 hy]
      simp only [a1, a2]
      rfl
  filter_upwards [key] with y e hy
  apply (vecE ι).symm.injective
  funext i
  rw [SobModel.vfn, ContinuousLinearEquiv.symm_apply_apply, e i hy]
  simp only [CRData.expr, map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, CRData.coef, CRData.zeroth]
  rw [SobModel.vfn_snd, SobModel.vfn, SobModel.vfn, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, entry_sum, mul_add, mul_add, Finset.mul_sum]
  simp only [mul_assoc]
  rfl

/-- **`q(p + we, t) = q(p, t + w)` and `J(p + we, ·) = J(p, ·)`**, as at a periodic orbit. -/
structure _root_.SFT.Orbit.CRData.IsTurning (D : CRData P ι) (e : P) : Prop where
  J : ∀ p (w : ℝ) u, D.J (p + w • e, u) = D.J (p, u)
  q : ∀ p (w t : ℝ), D.q (p + w • e, t) = D.q (p, t + w)

lemma _root_.SFT.Orbit.CRData.IsTurning.qt {D : CRData P ι} (hD : D.IsTurning e) (p : P) (w t : ℝ) : D.qt (p + w • e, t) = D.qt (p, t + w) := by
  have h1 := D.hasDerivAt_q (p + w • e) t
  have h2 := (D.hasDerivAt_q p (t + w)).comp_add_const t w
  rw [show (fun t => D.q (p + w • e, t)) = fun t => D.q (p, t + w) from funext fun t => hD.q p w t] at h1
  exact h1.unique h2

lemma q_add_int (D : CRData P ι) (p : P) (t : ℝ) (n : ℤ) : D.q (p, t + n) = D.q (p, t) := by
  have h : Function.Periodic (fun t => D.q (p, t)) 1 := D.periodic p
  simpa using h.int_mul n t

lemma qt_add_int (D : CRData P ι) (p : P) (t : ℝ) (n : ℤ) : D.qt (p, t + n) = D.qt (p, t) := by
  have h : Function.Periodic (fun t => D.qt (p, t)) 1 := D.periodic_qt p
  simpa using h.int_mul n t

/-- **The Cauchy–Riemann operator after the shear**: `𝒟₀(p + θe, Sh_θ k) = Sh_θ 𝒟₀^θ(p, k)`. -/
theorem shear_shCr (h : IsShearProfile χ) {D : CRData P ι} (hD : D.IsTurning e) (p : P) (θ : ℝ) (k : Option ι → (scHalfNegOff (ℓ + 1) δ h0 hmono) m) :
    D.crLvl (dpN hℓ δ h0 hmono) m (p + θ • e, fun i => shN (ℓ + 1) δ h0 hmono χ θ m (k i)) = fun i => shN ℓ δ h0 hmono χ θ m (shCr hℓ F F' e D ((p, θ), k) i) := by
  set M := SFT.Orbit.modN (ℓ + 1) δ h0 hmono
  set K := SFT.Orbit.modN ℓ δ h0 hmono
  refine K.vfn_ext ?_
  have g1 : ∀ᵐ x ∂cyl, ∀ i, x.1 ∈ Iio (0 : ℝ) → K.fn (shN ℓ δ h0 hmono χ θ m (shCr hℓ F F' e D ((p, θ), k) i)) x = K.fn (shCr hℓ F F' e D ((p, θ), k) i) (shPt χ θ x) := ae_all_iff.2 fun i => fnN_shear h θ _
  have g2 : ∀ᵐ x ∂cyl, ∀ i, x.1 ∈ Iio (0 : ℝ) → M.fn (shN (ℓ + 1) δ h0 hmono χ θ m (k i)) x = M.fn (k i) (shPt χ θ x) := ae_all_iff.2 fun i => fnN_shear h θ _
  have g3 := ae_all_iff.2 fun i => fnN_deriv_shear (h0 := h0) (hmono := hmono) h θ hℓ (k i)
  filter_upwards [D.vfn_crLvl (dpN hℓ δ h0 hmono) (p + θ • e) fun i => shN (ℓ + 1) δ h0 hmono χ θ m (k i), ae_shear h θ (vfn_shCr hℓ F F' e D p θ k), g1, g2, g3] with x e1 e2 e3 e4 e5 hx
  have hx' : (shPt χ θ x).1 ∈ Iio (0 : ℝ) := hx
  refine (e1 hx).trans (Eq.trans ?_ ((congrArg (vecE ι) (funext fun i => e3 i hx)).trans (e2 hx')).symm)
  rw [show M.vfn (fun i => shN (ℓ + 1) δ h0 hmono χ θ m (k i)) x = M.vfn k (shPt χ θ x) from congrArg (vecE ι) (funext fun i => e4 i hx),
    show K.vfn (fun o => (dpN hℓ δ h0 hmono).dt m (shN (ℓ + 1) δ h0 hmono χ θ m (k o))) x = K.vfn (fun o => (dpN hℓ δ h0 hmono).dt m (k o)) (shPt χ θ x) from congrArg (vecE ι) (funext fun i => (e5 i hx).2),
    show K.vfn (fun o => (dpN hℓ δ h0 hmono).ds m (shN (ℓ + 1) δ h0 hmono χ θ m (k o))) x = K.vfn (fun o => (dpN hℓ δ h0 hmono).ds m (k o)) (shPt χ θ x) +
      (θ * deriv χ x.1) • K.vfn (fun o => (dpN hℓ δ h0 hmono).dt m (k o)) (shPt χ θ x) from
      ((congrArg (vecE ι) (funext fun i => (e5 i hx).1)).trans (map_add (vecE ι) (fun o => K.fn ((dpN hℓ δ h0 hmono).ds m (k o)) (shPt χ θ x)) ((θ * deriv χ x.1) • fun o => K.fn ((dpN hℓ δ h0 hmono).dt m (k o)) (shPt χ θ x)))).trans
        (congrArg _ (map_smul (vecE ι) _ _))]
  change _ = D.expr (p + (θ * (1 - χ (shPt χ θ x).1)) • e) (shPt χ θ x).2 (M.vfn k (shPt χ θ x)) (K.vfn (fun o => (dpN hℓ δ h0 hmono).ds m (k o)) (shPt χ θ x)) (K.vfn (fun o => (dpN hℓ δ h0 hmono).dt m (k o)) (shPt χ θ x)) +
    (1 / 2 * θ * deriv χ (shPt χ θ x).1) • K.vfn (fun o => (dpN hℓ δ h0 hmono).dt m (k o)) (shPt χ θ x)
  obtain ⟨n, hn⟩ := shPt_eq χ θ x
  have q1 : D.q (p + (θ * (1 - χ (shPt χ θ x).1)) • e, (shPt χ θ x).2) = D.q (p + θ • e, x.2) := by
    rw [hD.q, hD.q, hn]
    change D.q (p, x.2 + θ * χ x.1 + n + θ * (1 - χ x.1)) = _
    rw [show x.2 + θ * χ x.1 + n + θ * (1 - χ x.1) = x.2 + θ + n by ring, q_add_int]
  have q2 : D.qt (p + (θ * (1 - χ (shPt χ θ x).1)) • e, (shPt χ θ x).2) = D.qt (p + θ • e, x.2) := by
    rw [hD.qt, hD.qt, hn]
    change D.qt (p, x.2 + θ * χ x.1 + n + θ * (1 - χ x.1)) = _
    rw [show x.2 + θ * χ x.1 + n + θ * (1 - χ x.1) = x.2 + θ + n by ring, qt_add_int]
  simp only [CRData.expr, q1, q2, hD.J]
  rw [show (shPt χ θ x).1 = x.1 from rfl]
  module

/-! ## 5. The linear operators -/

/-- `∂_t (Sh_θ w) = Sh_θ ∂_t w`. -/
lemma dt_shear (h : IsShearProfile χ) (θ : ℝ) (w : (scHalfNegOff (ℓ + 1) δ h0 hmono) m) : (dpN hℓ δ h0 hmono).dt m (shN (ℓ + 1) δ h0 hmono χ θ m w) = shN ℓ δ h0 hmono χ θ m ((dpN hℓ δ h0 hmono).dt m w) := by
  refine ((SFT.Orbit.modN ℓ δ h0 hmono).ext_iff _ _).2 ?_
  filter_upwards [fnN_deriv_shear (h0 := h0) (hmono := hmono) h θ hℓ w, fnN_shear (h0 := h0) (hmono := hmono) h θ ((dpN hℓ δ h0 hmono).dt m w)] with x e1 e2 hx
  exact (e1 hx).2.trans (e2 hx).symm

/-- `∂_s (Sh_θ w) = Sh_θ (∂_s w + θ χ' ∂_t w)`. -/
lemma ds_shear (h : IsShearProfile χ) (θ : ℝ) (w : (scHalfNegOff (ℓ + 1) δ h0 hmono) m) :
    (dpN hℓ δ h0 hmono).ds m (shN (ℓ + 1) δ h0 hmono χ θ m w) = shN ℓ δ h0 hmono χ θ m ((dpN hℓ δ h0 hmono).ds m w + θ • dMul hℓ F' ((dpN hℓ δ h0 hmono).dt m w)) := by
  refine ((SFT.Orbit.modN ℓ δ h0 hmono).ext_iff _ _).2 ?_
  filter_upwards [fnN_deriv_shear (h0 := h0) (hmono := hmono) h θ hℓ w, fnN_shear (h0 := h0) (hmono := hmono) h θ ((dpN hℓ δ h0 hmono).ds m w + θ • dMul hℓ F' ((dpN hℓ δ h0 hmono).dt m w)),
    ae_shear h θ ((SFT.Orbit.modN ℓ δ h0 hmono).fn_add ((dpN hℓ δ h0 hmono).ds m w) (θ • dMul hℓ F' ((dpN hℓ δ h0 hmono).dt m w))), ae_shear h θ ((SFT.Orbit.modN ℓ δ h0 hmono).fn_smul θ (dMul hℓ F' ((dpN hℓ δ h0 hmono).dt m w))),
    ae_shear h θ (fn_dMul hℓ F' ((dpN hℓ δ h0 hmono).dt m w))] with x e1 e2 e3 e4 e5 hx
  have hx' : (shPt χ θ x).1 ∈ Iio (0 : ℝ) := hx
  rw [(e1 hx).1, e2 hx]
  refine Eq.trans ?_ (e3 hx').symm
  rw [e4 hx', e5 hx', mul_assoc]
  rfl

/-- The inclusion commutes with the shears. -/
lemma incl_shear (h : IsShearProfile χ) (θ : ℝ) (w : (scHalfNegOff (ℓ + 1) δ h0 hmono) m) : (dpN hℓ δ h0 hmono).incl m (shN (ℓ + 1) δ h0 hmono χ θ m w) = shN ℓ δ h0 hmono χ θ m ((dpN hℓ δ h0 hmono).incl m w) := by
  refine ((SFT.Orbit.modN ℓ δ h0 hmono).ext_iff _ _).2 ?_
  filter_upwards [(dpN hℓ δ h0 hmono).fn_incl (shN (ℓ + 1) δ h0 hmono χ θ m w), fnN_shear (h0 := h0) (hmono := hmono) h θ w, fnN_shear (h0 := h0) (hmono := hmono) h θ ((dpN hℓ δ h0 hmono).incl m w),
    ae_shear h θ ((dpN hℓ δ h0 hmono).fn_incl w)] with x e1 e2 e3 e4 hx
  have hx' : (shPt χ θ x).1 ∈ Iio (0 : ℝ) := hx
  exact (e1 hx).trans ((e2 hx).trans ((e4 hx').symm.trans (e3 hx).symm))

/-- **The operator `∂_s + J ∂_t + S` after the shear.** -/
def shDbar (J S : LoopMat P ι ι) (x : (P × ℝ) × (ι → (scHalfNegOff (ℓ + 1) δ h0 hmono) m)) : ι → (scHalfNegOff ℓ δ h0 hmono) m :=
  (fun i => (dpN hℓ δ h0 hmono).ds m (x.2 i) + x.1.2 • dMul hℓ F' ((dpN hℓ δ h0 hmono).dt m (x.2 i))) +
    (shMul hℓ F e J (x.1, fun i => (dpN hℓ δ h0 hmono).dt m (x.2 i)) + shMul hℓ F e S (x.1, fun i => (dpN hℓ δ h0 hmono).incl m (x.2 i)))

theorem contDiff_shDbar (J S : LoopMat P ι ι) : ContDiff ℝ ∞ (shDbar hℓ F F' e J S) := by
  have hc : ∀ o, ContDiff ℝ ∞ fun x : (P × ℝ) × (ι → (scHalfNegOff (ℓ + 1) δ h0 hmono) m) => x.2 o := fun o => (contDiff_apply ℝ _ o).comp contDiff_snd
  have hθ : ContDiff ℝ ∞ fun x : (P × ℝ) × (ι → (scHalfNegOff (ℓ + 1) δ h0 hmono) m) => x.1.2 := contDiff_snd.comp contDiff_fst
  exact (contDiff_pi.2 fun i => (((dpN hℓ δ h0 hmono).ds m).contDiff.comp (hc i)).add (hθ.smul ((contDiff_dMul hℓ F').comp (((dpN hℓ δ h0 hmono).dt m).contDiff.comp (hc i))))).add
    (((contDiff_shMul hℓ F e J).comp (contDiff_fst.prodMk (contDiff_pi.2 fun i => ((dpN hℓ δ h0 hmono).dt m).contDiff.comp (hc i)))).add
      ((contDiff_shMul hℓ F e S).comp (contDiff_fst.prodMk (contDiff_pi.2 fun i => ((dpN hℓ δ h0 hmono).incl m).contDiff.comp (hc i)))))

/-- **The linear operators after the shear.** -/
theorem shear_shDbar (h : IsShearProfile χ) {J S : LoopMat P ι ι} (hJ : IsTurning J e) (hS : IsTurning S e) (p : P) (θ : ℝ) (k : ι → (scHalfNegOff (ℓ + 1) δ h0 hmono) m) :
    dbarOp (dpN hℓ δ h0 hmono) J S (p + θ • e) m (fun i => shN (ℓ + 1) δ h0 hmono χ θ m (k i)) = fun i => shN ℓ δ h0 hmono χ θ m (shDbar hℓ F F' e J S ((p, θ), k) i) := by
  funext i
  have h1 := shear_shMul hℓ F e h hJ p θ (fun i => (dpN hℓ δ h0 hmono).dt m (k i)) (dpN hℓ δ h0 hmono).two_le i
  have h2 := shear_shMul hℓ F e h hS p θ (fun i => (dpN hℓ δ h0 hmono).incl m (k i)) (dpN hℓ δ h0 hmono).two_le i
  have h3 := ds_shear hℓ F' h θ (k i)
  simp only [← dt_shear hℓ h] at h1
  simp only [← incl_shear hℓ h] at h2
  change (dpN hℓ δ h0 hmono).ds m (shN (ℓ + 1) δ h0 hmono χ θ m (k i)) + (J.lvl (SFT.Orbit.modN ℓ δ h0 hmono) (dpN hℓ δ h0 hmono).two_le (p + θ • e) m (fun i => (dpN hℓ δ h0 hmono).dt m (shN (ℓ + 1) δ h0 hmono χ θ m (k i))) i +
    S.lvl (SFT.Orbit.modN ℓ δ h0 hmono) (dpN hℓ δ h0 hmono).two_le (p + θ • e) m (fun i => (dpN hℓ δ h0 hmono).incl m (shN (ℓ + 1) δ h0 hmono χ θ m (k i))) i) = _
  rw [h1, h2, h3, ← map_add, ← map_add]
  rfl

end CR

end SFT.Filler
