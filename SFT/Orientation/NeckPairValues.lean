import SFT.Orientation.NeckPairOps
import SFT.Filler.GluedOperator

/-!
# The values of the operator `N_v` in the neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, Theorem 11.3, §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §4.4.

`neckN` is the difference between the filled operator over the trivial cylinder, divided by `2 - ρ_v`, and the pair of operators there. It is of order zero: with `u = k^x(s, t)`, `w = k^y(R - s, ϑ - t)`, the mean `κ = Σ λ_j X_j`,
`β = β(s - R/2)` and `Δ = β² + (1 - β)²`,

`N_v k = β'/(2Δ) ((2β - 1)(u - κ) - (w - κ), (u - κ) + (2β - 1)(w - κ))`.

* `IsNeckCoef`: the coefficients of the filler are those of the linearization at the trivial cylinder.
* `gluR_rhoOp`, `antR_rhoOp`: `ρ_a` keeps the glued part and removes the anti-glued part.
* **`neckN_rep`**: the formula for `0 < s < R`; `neckN_far`: `N_v k = 0` for `s ≥ R`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff glTwist glLength two_le_glLength)
open SFT.Orbit (vecE CRData)

noncomputable section

namespace SFT.Filler

variable {ι : Type} [Fintype ι]

/-! ## 1. The projection `ρ_a` on functions -/

section Rho

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} (hk : 2 ≤ ℓ + m) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
  {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}

include hβ in
theorem continuous_gluR {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : ∀ b, Continuous (f b)) (R ϑ : ℝ) (b : Bool) : Continuous (gluR β f R ϑ b) := by
  have h1 : Continuous fun y : ℝ × ℝ => β (y.1 - R / 2) := hβ.smooth.continuous.comp (by fun_prop)
  exact (h1.smul (hf b)).add ((continuous_const.sub h1).smul ((hf !b).comp (by fun_prop)))

include ha ha' in
/-- `⊕̂_a ρ_a x = ⊕̂_a x`. -/
theorem gluR_rhoOp (hf : IsRep hk x f) (hg : IsRep hk (rhoOp ℓ δ h0 hmono hβ a m x) g) {y : ℝ × ℝ} (hy : y.1 ∈ Ioo 0 (glLength a)) : gluR β g (glLength a) (glTwist a) true y = gluR β f (glLength a) (glTwist a) true y := by
  refine eqOn_of_ae' isOpen_Ioo (continuous_gluR hβ (fun b => (hg.cls b).cont) _ _ _) (continuous_gluR hβ (fun b => (hf.cls b).cont) _ _ _) (gluR_per (fun b => (hg.cls b).per) _ _ _) (gluR_per (fun b => (hf.cls b).per) _ _ _) ?_ hy
  filter_upwards [ae_glueZ hk hβ (R := glLength a) (ϑ := glTwist a) hg, ae_glueZ hk hβ (R := glLength a) (ϑ := glTwist a) hf] with y e1 e2 hy
  rw [← e1 hy, ← e2 hy, glueZ_rhoOp hβ ha ha']

include ha ha' in
/-- `⊖̂_a ρ_a x = 0`. -/
theorem antR_rhoOp (hg : IsRep hk (rhoOp ℓ δ h0 hmono hβ a m x) g) (y : ℝ × ℝ) : antR β g (glLength a) (glTwist a) y = 0 := by
  have hR := two_le_glLength ha ha'
  have e : antiL hβ hR (glTwist a) m (rhoOp ℓ δ h0 hmono hβ a m x) = 0 := by rw [rhoOp_eq hβ m ha ha', map_sub, antiL_wedL, sub_self]
  rw [← cv_antiL hk hβ hR hg, e]
  have h := cv_add_smul hk (-1) (0 : Option ι → H (ℓ + m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m)) 0 y
  rw [smul_zero, add_zero, neg_one_smul, neg_add_cancel] at h
  exact h

end Rho

/-! ## 2. The operator over the trivial cylinder -/

section Lin

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- `½ (∂_s F + J ∂_t F + S F)`: the linearization at the trivial cylinder. -/
def cylLin (D : CRData P ι) (p : P) (F : ℝ × ℝ → SFT.Orbit.Tgt ι) (y : ℝ × ℝ) : SFT.Orbit.Tgt ι :=
  (1 / 2 : ℝ) • (fderiv ℝ F y (1, 0) + D.J (p, D.q (p, y.2)) (fderiv ℝ F y (0, 1)) + D.zeroOrd (p, y.2) (F y))

theorem linAt_cyl (D : CRData P ι) (p : P) {G : ℝ × ℝ → SFT.Orbit.Tgt ι} {y : ℝ × ℝ} (hG : G =ᶠ[𝓝 y] fun _ => 0) (F : ℝ × ℝ → SFT.Orbit.Tgt ι) :
    SFT.Orbit.linAt (fun z => D.J (p, z)) (D.cylMap 0 0 p + G) F y = cylLin D p F y := by
  have e0 : D.cylMap 0 0 p + G =ᶠ[𝓝 y] D.cylMap 0 0 p := by filter_upwards [hG] with z hz; rw [Pi.add_apply, hz, add_zero]
  rw [linAt_congr e0 (Eventually.of_forall fun _ => rfl), SFT.Orbit.linAt, cylLin, (D.hasFDerivAt_cylMap 0 0 p y).fderiv, CRData.zeroOrd_apply]
  have h1 := (D.smooth_J.differentiable (by simp) (p, D.q (p, y.2))).hasFDerivAt.comp (D.q (p, y.2)) (hasFDerivAt_prodMk_right p _)
  have e2 : fderiv ℝ (fun z => D.J (p, z)) (D.q (p, y.2)) (F y).2 = fderiv ℝ D.J (p, D.q (p, y.2)) (0, (F y).2) := congrArg (fun L => L (F y).2) h1.fderiv
  change (1 / 2 : ℝ) • (_ + _ + fderiv ℝ (fun z => D.J (p, z)) (D.q (p, y.2)) (F y).2 _) = _
  rw [e2]
  simp [CRData.cylMap]

theorem cylLin_slice (D : CRData P ι) (p : P) (F : ℝ × ℝ → SFT.Orbit.Tgt ι) (y : ℝ × ℝ) : cylLin D p F y =
    (1 / 2 : ℝ) • (fderiv ℝ F y (1, 0) + D.J (p, D.q (p, y.2)) (fderiv ℝ F y (0, 1)) + fderiv ℝ (fun z => D.J (p, z)) (D.q (p, y.2)) (F y).2 (0, D.qt (p, y.2))) := by
  have h1 := (D.smooth_J.differentiable (by simp) (p, D.q (p, y.2))).hasFDerivAt.comp (D.q (p, y.2)) (hasFDerivAt_prodMk_right p _)
  have e2 : fderiv ℝ (fun z => D.J (p, z)) (D.q (p, y.2)) (F y).2 = fderiv ℝ D.J (p, D.q (p, y.2)) (0, (F y).2) := congrArg (fun L => L (F y).2) h1.fderiv
  rw [e2]; rfl

/-- The product rule for functions of `s`. -/
theorem cylLin_comb (D : CRData P ι) (p : P) {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) {F G : ℝ × ℝ → SFT.Orbit.Tgt ι} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (y : ℝ × ℝ) :
    cylLin D p (fun y => a y.1 • F y + b y.1 • G y) y = a y.1 • cylLin D p F y + b y.1 • cylLin D p G y + (1 / 2 : ℝ) • (deriv a y.1 • F y + deriv b y.1 • G y) := by
  have h1 : ∀ {a : ℝ → ℝ} (_ : Differentiable ℝ a) {F : ℝ × ℝ → SFT.Orbit.Tgt ι} (_ : Differentiable ℝ F), HasFDerivAt (fun y : ℝ × ℝ => a y.1 • F y) (a y.1 • fderiv ℝ F y + ((deriv a y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (F y))) y := fun ha F hF =>
    (((ha y.1).hasDerivAt.hasFDerivAt.comp y hasFDerivAt_fst).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [mul_comm])).smul (hF y).hasFDerivAt
  have h2 := (h1 ha hF).add (h1 hb hG)
  have h3 : fderiv ℝ (fun y : ℝ × ℝ => a y.1 • F y + b y.1 • G y) y = _ := h2.fderiv
  rw [cylLin, h3, cylLin, cylLin]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one, mul_zero, zero_smul, add_zero, map_add, map_smul]
  module

end Lin

/-! ## 3. The values of `N_v` -/

/-- The coefficients of the filler are those of the linearization at the trivial cylinder. -/
structure IsNeckCoef {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype κ] [DecidableEq κ] (N : NeckData P (Option ι) κ) (D : CRData P ι) : Prop where
  J : ∀ p t z, act N.Jx p t z = D.J (p, D.q (p, t)) z
  S : ∀ p t z, act N.Sx p t z = D.zeroOrd (p, t) z

section Values

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} (hβ : IsCutoff β) {T : ℝ} (hC : IsCRNeck N Dx Dy T) (hc : IsNeckCoef N Dx) {v : P} (hv : v ∈ N.D ∩ N.C) (ha : N.a v ≠ 0)

theorem isRep_zero {m : ℕ} {h0 : 0 ≤ δ 0} (hk : 2 ≤ ℓ + m) : IsRep hk (0 : (pairSc ℓ δ h0 hmono (Option ι)) m) fun _ _ => 0 := by
  obtain ⟨f, hf⟩ := exists_isRep_one hk (0 : (pairSc ℓ δ h0 hmono (Option ι)) m)
  have := hf.lin hf (-1)
  simpa using this

/-- The mean value of the filler, `κ = Σ_j λ_j X_j(t)`. -/
def meanR (N : NeckData P (Option ι) κ) (β : ℝ → ℝ) (v : P) (f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι) (t : ℝ) : SFT.Orbit.Tgt ι := ∑ j, lamR N β v f j • colV N.Xx j (v, t)

theorem isRep_zero_choose {m : ℕ} (hk : 2 ≤ ℓ + 1 + m) : IsRep hk (zero_mem_levels (ι := ι) δ h0 hmono m).choose fun _ _ => 0 := by
  rw [choose_zero δ h0 hmono]; exact isRep_zero hk

include hC hv ha in
/-- The second operator in the coordinates of the first end. -/
theorem cylLin_flip {F : ℝ × ℝ → SFT.Orbit.Tgt ι} (y : ℝ × ℝ) : cylLin Dy v (fun z => F (-z)) (-((glLength (N.a v), glTwist (N.a v)) - y)) = cylLin Dx v (fun z => F ((glLength (N.a v), glTwist (N.a v)) - z)) y := by
  have hm := hC.matching v hv ha
  set c : ℝ × ℝ := (glLength (N.a v), glTwist (N.a v))
  have e1 : fderiv ℝ (fun z => F (-z)) (-(c - y)) = fderiv ℝ (fun z => F (c - z)) y := by
    have h1 : (fun z => F (c - z)) = fun z => (fun z => F (-z)) (z + -c) := funext fun z => congrArg F (by abel)
    rw [h1]
    exact (congrArg (fderiv ℝ fun z => F (-z)) (by abel : -(c - y) = y + -c)).trans (fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => F (-z)) (x := y) (-c)).symm
  have e2 : (-(c - y)).2 = y.2 - glTwist (N.a v) := neg_sub _ _
  have e3 : (fun z => Dx.J (v, z)) = fun z => Dy.J (v, z) := funext hm.J_eq
  rw [cylLin_slice, cylLin_slice, e1, e2, ← hm.q_eq, ← hm.qt_eq, e3, hm.J_eq, neg_neg]

include hv in
/-- `N_v k = ½ (1 + ρ_v) 𝓛'_v k - D_v k` for representatives. -/
theorem neckN_split {m : ℕ} (hk0 : 2 ≤ ℓ + m) {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {g G G' L : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hg : IsRep hk0 (neckN N Dx Dy hℓ δ h0 hmono hβ v m k) g)
    (hG : IsRep hk0 (linGlued N Dx Dy hℓ δ h0 hmono hβ (zero_mem_levels δ h0 hmono) v m k) G)
    (hG' : IsRep hk0 (rhoOp ℓ δ h0.le hmono hβ (N.a v) m (linGlued N Dx Dy hℓ δ h0 hmono hβ (zero_mem_levels δ h0 hmono) v m k)) G')
    (hL : IsRep hk0 (linPairAt Dx Dy hℓ δ h0 hmono v (zero_mem_levels δ h0 hmono) m k) L) (i : Bool) {z : ℝ × ℝ} (hz : 0 < z.1) : g i z = (1 / 2 : ℝ) • (G i z + G' i z) - L i z := by
  have h2 := (hL.lin (hG.lin hG' 1) (-2))
  have e : neckN N Dx Dy hℓ δ h0 hmono hβ v m k = (1 / 2 : ℝ) • ((-2 : ℝ) • linPairAt Dx Dy hℓ δ h0 hmono v (zero_mem_levels δ h0 hmono) m k + ((1 : ℝ) • linGlued N Dx Dy hℓ δ h0 hmono hβ (zero_mem_levels δ h0 hmono) v m k +
      rhoOp ℓ δ h0.le hmono hβ (N.a v) m (linGlued N Dx Dy hℓ δ h0 hmono hβ (zero_mem_levels δ h0 hmono) v m k))) + 0 := by
    rw [neckN, _root_.sub_apply, ContinuousLinearMap.comp_apply, hlfOp_apply]; module
  have h3 := h2.lin (isRep_zero hk0) (1 / 2)
  rw [← e] at h3
  rw [hg.eq_on h3 i hz]; module

include hc hv ha in
/-- The anti-glued part of `𝓛'_v k` over the trivial cylinder, in terms of the operators on the two ends. -/
theorem antR_linGlued_cyl {m : ℕ} {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {f G : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep (by omega : 2 ≤ ℓ + 1 + m) k f)
    (hG : IsRep (by omega : 2 ≤ ℓ + m) (linGlued N Dx Dy hℓ δ h0 hmono hβ (zero_mem_levels δ h0 hmono) v m k) G) (y : ℝ × ℝ) :
    let R := glLength (N.a v)
    let ϑ := glTwist (N.a v)
    antR β G R ϑ y = (2 : ℝ) • ((β (y.1 - R / 2) - 1) • cylLin Dx v (f true) y + β (y.1 - R / 2) • cylLin Dx v (fun z => f false ((R, ϑ) - z)) y +
      (1 / 2 : ℝ) • (deriv β (y.1 - R / 2) • f true y + deriv β (y.1 - R / 2) • f false ((R, ϑ) - y))) - (2 * deriv β (y.1 - R / 2)) • meanR N β v f y.2 := by
  intro R ϑ
  have c1 := fun i => (cls_one hf (by omega) i).differentiable (by simp)
  have dγ : Differentiable ℝ fun s => β (s - R / 2) := (hβ.smooth.differentiable (by simp)).comp (by fun_prop)
  have dβ : ∀ s, deriv (fun s => β (s - R / 2)) s = deriv β (s - R / 2) := fun s => deriv_comp_sub_const (f := β) (R / 2) s
  have c2 : Differentiable ℝ fun z => f false ((R, ϑ) - z) := (c1 false).comp (by fun_prop)
  rw [antR_linGlued hℓ hβ (zero_mem_levels δ h0 hmono) hv ha hf hG]
  have := cylLin_comb Dx v (dγ.sub_const 1) dγ (c1 true) c2 y
  rw [deriv_sub_const, dβ] at this
  rw [← this, cylLin, hc.J, hc.S, smul_smul]
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]; rfl

include hC hv ha in
/-- The pair of operators over the trivial cylinder, both in the coordinates of the first end. -/
theorem linPairAt_cyl {m : ℕ} {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {f L : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep (by omega : 2 ≤ ℓ + 1 + m) k f)
    (hL : IsRep (by omega : 2 ≤ ℓ + m) (linPairAt Dx Dy hℓ δ h0 hmono v (zero_mem_levels δ h0 hmono) m k) L) (y : ℝ × ℝ) :
    (0 < y.1 → L true y = cylLin Dx v (f true) y) ∧ (y.1 < glLength (N.a v) → L false ((glLength (N.a v), glTwist (N.a v)) - y) = cylLin Dx v (fun z => f false ((glLength (N.a v), glTwist (N.a v)) - z)) y) := by
  have h0r := isRep_zero_choose (ι := ι) (δ := δ) (h0 := h0) (hmono := hmono) (by omega : 2 ≤ ℓ + 1 + m)
  constructor <;> intro hy
  · have l1 := (linPairAt_rep hℓ (zero_mem_levels δ h0 hmono) v h0r hf hL hy).1
    rwa [linAt_cyl Dx v (Eventually.of_forall fun _ => rfl)] at l1
  · have l2 := (linPairAt_rep hℓ (zero_mem_levels δ h0 hmono) v h0r hf hL (y := (glLength (N.a v), glTwist (N.a v)) - y) (by simpa using hy)).2
    rwa [linAt_cyl Dy v (Eventually.of_forall fun _ => rfl), cylLin_flip hC hv ha] at l2

include hC hc hv ha in
/-- **`N_v k = 0` for `s ≥ R/2 + 1`.** -/
theorem neckN_far {m : ℕ} {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hg : IsRep (by omega : 2 ≤ ℓ + m) (neckN N Dx Dy hℓ δ h0 hmono hβ v m k) g) (i : Bool) {z : ℝ × ℝ} (hz0 : 0 < z.1) (hz : glLength (N.a v) / 2 + 1 ≤ z.1) : g i z = 0 := by
  have hk0 : 2 ≤ ℓ + m := by omega
  have hd : ∀ s : ℝ, 1 ≤ |s| → deriv β s = 0 := fun s hs => by
    rcases le_abs.1 hs with h | h
    · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by rw [hβ.zero_of_ge h]; exact (hβ.mem x).1)
    · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => by rw [hβ.one_of_le s (by linarith)]; exact (hβ.mem x).2)
  obtain ⟨f, hf⟩ := exists_isRep_one (by omega : 2 ≤ ℓ + 1 + m) k
  obtain ⟨G, hG⟩ := exists_isRep_one hk0 (linGlued N Dx Dy hℓ δ h0 hmono hβ (zero_mem_levels δ h0 hmono) v m k)
  obtain ⟨G', hG'⟩ := exists_isRep_one hk0 (rhoOp ℓ δ h0.le hmono hβ (N.a v) m (linGlued N Dx Dy hℓ δ h0 hmono hβ (zero_mem_levels δ h0 hmono) v m k))
  obtain ⟨L, hL⟩ := exists_isRep_one hk0 (linPairAt Dx Dy hℓ δ h0 hmono v (zero_mem_levels δ h0 hmono) m k)
  rw [neckN_split hℓ hβ hv hk0 hg hG hG' hL i hz0]
  cases i
  · set c : ℝ × ℝ := (glLength (N.a v), glTwist (N.a v)) with hc0
    have e0 : c - (c - z) = z := sub_sub_cancel _ _
    have hy : (c - z).1 - glLength (N.a v) / 2 ≤ -1 := by change glLength (N.a v) - z.1 - _ ≤ _; linarith
    have l := (linPairAt_cyl hℓ hC hv ha hf hL (c - z)).2 (by change glLength (N.a v) - z.1 < _; linarith)
    have q1 := antR_linGlued_cyl hℓ hβ hc hv ha hf hG (c - z)
    have q2 := antR_rhoOp hk0 hβ ha (N.lt_half hv) hG' (c - z)
    simp only [antR, ← hc0, e0, hβ.one_of_le _ hy, hd _ (le_abs.2 (Or.inr (by linarith : 1 ≤ -((c - z).1 - glLength (N.a v) / 2)))), sub_self, zero_smul, one_smul, zero_add, mul_zero, add_zero, smul_zero, sub_zero] at l q1 q2
    rw [q1, q2, l]; module
  · have hy : 1 ≤ z.1 - glLength (N.a v) / 2 := by linarith
    have l := (linPairAt_cyl hℓ hC hv ha hf hL z).1 hz0
    have q1 := antR_linGlued_cyl hℓ hβ hc hv ha hf hG z
    have q2 := antR_rhoOp hk0 hβ ha (N.lt_half hv) hG' z
    simp only [antR, hβ.zero_of_ge hy, hd _ (hy.trans (le_abs_self _)), zero_sub, zero_smul, add_zero, mul_zero, smul_zero, sub_zero, neg_smul, one_smul, neg_eq_zero, smul_neg, neg_inj] at q1 q2
    rw [q1, q2, l]; module

include hC hc hv ha in
/-- **The values of `N_v` in the neck.** -/
theorem neckN_rep {m : ℕ} {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep (by omega : 2 ≤ ℓ + 1 + m) k f)
    (hg : IsRep (by omega : 2 ≤ ℓ + m) (neckN N Dx Dy hℓ δ h0 hmono hβ v m k) g) {y : ℝ × ℝ} (hy : y.1 ∈ Ioo 0 (glLength (N.a v))) :
    let b := β (y.1 - glLength (N.a v) / 2)
    let c := deriv β (y.1 - glLength (N.a v) / 2) / (2 * (b ^ 2 + (1 - b) ^ 2))
    let u := f true y - meanR N β v f y.2
    let w := f false ((glLength (N.a v), glTwist (N.a v)) - y) - meanR N β v f y.2
    g true y = c • ((2 * b - 1) • u - w) ∧ g false ((glLength (N.a v), glTwist (N.a v)) - y) = c • (u + (2 * b - 1) • w) := by
  intro b c u w
  have hR := N.two_le_R hv ha
  set R := glLength (N.a v) with hRdef
  set ϑ := glTwist (N.a v) with hϑdef
  have ha2 := N.lt_half hv
  have hk0 : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  have hy' : 0 < ((R, ϑ) - y).1 := by simpa using hy.2
  obtain ⟨G, hG⟩ := exists_isRep_one hk0 (linGlued N Dx Dy hℓ δ h0 hmono hβ (zero_mem_levels δ h0 hmono) v m k)
  obtain ⟨G', hG'⟩ := exists_isRep_one hk0 (rhoOp ℓ δ h0.le hmono hβ (N.a v) m (linGlued N Dx Dy hℓ δ h0 hmono hβ (zero_mem_levels δ h0 hmono) v m k))
  obtain ⟨L, hL⟩ := exists_isRep_one hk0 (linPairAt Dx Dy hℓ δ h0 hmono v (zero_mem_levels δ h0 hmono) m k)
  have h0r := isRep_zero_choose (ι := ι) (δ := δ) (h0 := h0) (hmono := hmono) hk1
  have g1 := fun i (z : ℝ × ℝ) (hz : 0 < z.1) => neckN_split hℓ hβ hv hk0 hg hG hG' hL i hz
  -- the glued part
  have c1 := fun i => (cls_one hf (by omega) i).differentiable (by simp)
  have dγ : Differentiable ℝ fun s => β (s - R / 2) := (hβ.smooth.differentiable (by simp)).comp (by fun_prop)
  have dβ : ∀ s, deriv (fun s => β (s - R / 2)) s = deriv β (s - R / 2) := fun s => deriv_comp_sub_const (f := β) (R / 2) s
  have c2 : Differentiable ℝ fun z => f false ((R, ϑ) - z) := (c1 false).comp (by fun_prop)
  have p1 : gluR β G R ϑ true y = b • cylLin Dx v (f true) y + (1 - b) • cylLin Dx v (fun z => f false ((R, ϑ) - z)) y + (1 / 2 : ℝ) • (deriv β (y.1 - R / 2) • f true y - deriv β (y.1 - R / 2) • f false ((R, ϑ) - y)) := by
    rw [gluR_linGlued hℓ hβ (zero_mem_levels δ h0 hmono) hC hv ha h0r hf hG hy, linAt_cyl Dx v (Eventually.of_forall fun z => by simp [gluR])]
    have := cylLin_comb Dx v dγ (dγ.const_sub 1) (c1 true) c2 y
    rw [dβ, deriv_const_sub, dβ, neg_smul, ← sub_eq_add_neg] at this
    exact this
  have p2 : gluR β G' R ϑ true y = gluR β G R ϑ true y := gluR_rhoOp hk0 hβ ha ha2 hG hG' hy
  -- the anti-glued part
  have q2 : antR β G' R ϑ y = 0 := antR_rhoOp hk0 hβ ha ha2 hG' y
  have q1 : antR β G R ϑ y = _ := antR_linGlued_cyl hℓ hβ hc hv ha hf hG y
  -- the pair of operators
  have l1 := (linPairAt_cyl hℓ hC hv ha hf hL y).1 hy.1
  have l2 := (linPairAt_cyl hℓ hC hv ha hf hL y).2 hy.2
  have hΔ : 0 < b ^ 2 + (1 - b) ^ 2 := by nlinarith [sq_nonneg (2 * b - 1)]
  rw [g1 true y hy.1, g1 false _ hy', l1, l2]
  rw [p1] at p2
  rw [gluR] at p1 p2
  rw [antR] at q1 q2
  set d := deriv β (y.1 - R / 2)
  set A := (1 / 2 : ℝ) • (G true y + G' true y) - cylLin Dx v (f true) y with hA
  set B := (1 / 2 : ℝ) • (G false ((R, ϑ) - y) + G' false ((R, ϑ) - y)) - cylLin Dx v (fun z => f false ((R, ϑ) - z)) y with hB
  have r1 : b • A + (1 - b) • B = (1 / 2 : ℝ) • (d • f true y - d • f false ((R, ϑ) - y)) := by
    rw [hA, hB]; change b • G true y + (1 - b) • G false _ = _ at p1; change b • G' true y + (1 - b) • G' false _ = _ at p2
    linear_combination (norm := module) (1 / 2 : ℝ) • p1 + (1 / 2 : ℝ) • p2
  have r2 : (b - 1) • A + b • B = (1 / 2 : ℝ) • (d • f true y + d • f false ((R, ϑ) - y)) - d • meanR N β v f y.2 := by
    rw [hA, hB]; change (b - 1) • G true y + b • G false _ = _ at q1; change (b - 1) • G' true y + b • G' false _ = _ at q2
    linear_combination (norm := module) (1 / 2 : ℝ) • q1 + (1 / 2 : ℝ) • q2
  have hc' : c * (b ^ 2 + (1 - b) ^ 2) = d / 2 := by
    change d / (2 * (b ^ 2 + (1 - b) ^ 2)) * (b ^ 2 + (1 - b) ^ 2) = d / 2
    rw [div_mul_eq_mul_div, mul_comm 2, mul_comm d, mul_div_mul_left _ _ hΔ.ne']
  constructor
  · refine smul_right_injective _ hΔ.ne' ?_
    beta_reduce
    rw [smul_smul, mul_comm _ c, hc']
    simp only [u, w]
    linear_combination (norm := module) b • r1 - (1 - b) • r2
  · refine smul_right_injective _ hΔ.ne' ?_
    beta_reduce
    rw [smul_smul, mul_comm _ c, hc']
    simp only [u, w]
    linear_combination (norm := module) (1 - b) • r1 + b • r2

end Values

end SFT.Filler
