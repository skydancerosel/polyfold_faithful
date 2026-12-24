import SFT.Filler.LoopOperators
import SFT.Orbit.CauchyRiemannGlued
import SFT.Orbit.RankOneTerms
import GWMemoir.ScSmoothHatAll

/-!
# The projection of the splicing and the filler at a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11 and §18.3; *Polyfold and SFT
Notes II*, §3.6; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4, (4.15) and Proposition 4.12, for the case of a node.

The gluing parameter is `a = a(p)`, `|a| < 1/4`, a smooth function of a finite-dimensional parameter `p ∈ D`, `D` open; the matching conditions are asked
for `p ∈ D ∩ C` only, `C = {r ≥ 0}` at a periodic orbit; `R = φ(|a|)`, `ϑ` the
rotation, `s' = s - R`, `t' = t - ϑ`, `β_a(s) = β(s - R/2)`.  `NeckData` contains, as smooth families of loops in the
coordinates `t` and `t'`:

* the coefficients `J(p, t)`, `S(p, t)` of the operator `D_p = ∂_s + J ∂_t + S`;
* the loops `X_i(p, t)`, the columns of `X`, which span the asymptotic constants `K_p`, and the dual loops `Y_i(p, t)`.

For a pair `h = (h^x, h^y)` on `ℝ⁺ × S¹` and `ℝ⁻ × S¹` let `λ_i(p, h) = ½ [∮ ⟨Y_i, h^x(R/2, ·)⟩ + ∮ ⟨Y_i, h^y(-R/2, ·)⟩]`, `κ = ∑ λ_i X_i`.

* `rhoOp a`: the projection `π̂_a` of the memoir, `(⊕̂_a, 0)` in the coordinates `(⊕̂_a, ⊖̂_a)`, for vector-valued pairs.
* **`NeckData.projOp p h = π_p h = π̂_a h - (F(s - R/2) κ, F(-s' - R/2) κ)`**, `F = β / (β² + (1 - β)²)`; it is the identity if `a = 0`.
* **`NeckData.fillOp p h = G_p h = (1 - π̂_a)(D_p h + c_p h)`**, `c_p h = (-β'(s - R/2) z, β'(-s' - R/2) z)`, `z = h^x + h^y - 2κ`; it is `0` if `a = 0`.
* **`isScFam_projOp`, `isScFam_fillOp`**: both are families in the class `IsScFam n`, for every `n`, `a = 0` included; so
  `(p, h) ↦ π_p h` and `(p, h) ↦ G_p h` are sc-smooth.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

/-! ## 1. Auxiliary families -/

section Aux

variable {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `(h^x, h^y) ↦ (h^x_i, h^y_i)_i`. -/
def zipOp : ScOperator (pairSc ℓ δ h0 hmono ι) (vecSc ι (scFHat ℓ δ h0 hmono)) :=
  piOp fun i => prodOp (SFT.projOp (fun _ => scHalfPosOff ℓ δ h0 hmono) i) (SFT.projOp (fun _ => scHalfNegOff ℓ δ h0 hmono) i)

/-- `(h^x_i, h^y_i)_i ↦ (h^x, h^y)`. -/
def unzipOp : ScOperator (vecSc ι (scFHat ℓ δ h0 hmono)) (pairSc ℓ δ h0 hmono ι) :=
  pairOp (piOp fun i => (fstSc _ _).comp (SFT.projOp (fun _ => scFHat ℓ δ h0 hmono) i))
    (piOp fun i => (sndSc _ _).comp (SFT.projOp (fun _ => scFHat ℓ δ h0 hmono) i))

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The projection `π̂_a`** for vector-valued pairs. -/
def rhoOp (a : ℂ) : ScOperator (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  (unzipOp ℓ δ h0 hmono).comp ((vecOp (piHatOp ℓ δ h0 hmono hβ a)).comp (zipOp ℓ δ h0 hmono))

lemma rhoOp_apply (a : ℂ) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) : rhoOp ℓ δ h0 hmono hβ a m x =
    (fun i => (piHatOp ℓ δ h0 hmono hβ a m (x.1 i, x.2 i)).1, fun i => (piHatOp ℓ δ h0 hmono hβ a m (x.1 i, x.2 i)).2) := rfl

theorem isScFam_rhoOp (n : ℕ) : IsScFam n ℂ (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) (Metric.ball 0 (1 / 2))
    (rhoOp ℓ δ h0 hmono hβ) := by
  have h := isScFam_vec (ι := ι) (isScFam_piHatOp ℓ δ h0 hmono hβ n)
  rw [ballπ_id] at h
  exact h.sandwich _ _

@[simp] lemma rhoOp_zero (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) : rhoOp ℓ δ h0 hmono hβ 0 m x = x := by
  have h : ∀ y, piHatOp ℓ δ h0 hmono hβ 0 m y = y := fun y => by
    change piHatT ℓ δ h0 hmono hβ m 0 y = y
    unfold piHatT
    rw [dif_neg (by simp)]; rfl
  rw [rhoOp_apply]
  exact Prod.ext (funext fun i => congrArg Prod.fst (h _)) (funext fun i => congrArg Prod.snd (h _))

/-- The four rank-one terms: `h ↦ (f(s - R/2) Λ, f(-s' - R/2) Λ)`, `Λ = ∮ h^x(R/2, ·) + ∮ h^y(-R/2, ·)`. -/
def rkOp {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N) (ℓ' : ℕ) (hℓ : 2 ≤ ℓ) (a : ℂ) :
    ScOperator (pairSc ℓ δ h0 hmono κ) (pairSc ℓ' δ h0 hmono κ) :=
  blockOp (vecOp (rkPP hf ℓ ℓ' δ h0 hmono hℓ a)) (vecOp (rkPN hf ℓ ℓ' δ h0 hmono hℓ a))
    (vecOp (rkNN hf ℓ ℓ' δ h0 hmono hℓ a)) (vecOp (rkNP hf ℓ ℓ' δ h0 hmono hℓ a))

theorem isScFam_rkOp {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N) (ℓ' : ℕ) (hℓ : 2 ≤ ℓ) (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ (pairSc ℓ δ h0 hmono κ) (pairSc ℓ' δ h0 hmono κ) (Metric.ball 0 (1 / 2)) (rkOp ℓ δ h0 hmono hf ℓ' hℓ) :=
  isScFam_block (isScFam_vec (isScFam_rkPP hf hδ n)) (isScFam_vec (isScFam_rkPN hf hδ n))
    (isScFam_vec (isScFam_rkNN hf hδ n)) (isScFam_vec (isScFam_rkNP hf hδ n))

lemma rkOp_zero {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N) (ℓ' : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) (x : (pairSc ℓ δ h0 hmono κ) m) :
    rkOp ℓ δ h0 hmono hf ℓ' hℓ 0 m x = 0 := by
  rw [rkOp, blockOp_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change rkPP hf ℓ ℓ' δ h0 hmono hℓ 0 m _ + rkPN hf ℓ ℓ' δ h0 hmono hℓ 0 m _ = 0
    rw [rkPP_zero, rkPN_zero, add_zero]
  · change rkNN hf ℓ ℓ' δ h0 hmono hℓ 0 m _ + rkNP hf ℓ ℓ' δ h0 hmono hℓ 0 m _ = 0
    rw [rkNN_zero, rkNP_zero, add_zero]

/-- The four cut-off terms: `h ↦ (f(s - R/2)(h^x + h^y), f(-s' - R/2)(h^x + h^y))`. -/
def ctOp {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N) (a : ℂ) : ScOperator (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  blockOp (vecOp (cutPP ℓ δ h0 hmono hf a)) (vecOp (cutPN ℓ δ h0 hmono hf a))
    (vecOp (cutNN ℓ δ h0 hmono hf a)) (vecOp (cutNP ℓ δ h0 hmono hf a))

theorem isScFam_ctOp {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N) (hN : N ≤ 25) (n : ℕ) :
    IsScFam n ℂ (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) (Metric.ball 0 (1 / 4)) (ctOp ℓ δ h0 hmono hf) := by
  have h1 : Metric.ball (0 : ℂ) (1 / 4) ⊆ Metric.ball 0 (1 / 2) := Metric.ball_subset_ball (by norm_num)
  have h2 : Metric.ball (0 : ℂ) (1 / 4) ⊆ Metric.ball 0 (stepRad N) := Metric.ball_subset_ball (quarter_le_stepRad hN)
  exact isScFam_block (isScFam_vec ((isScFam_cutPP hf n).mono h1)) (isScFam_vec ((isScFam_cutPN hf n).mono h2))
    (isScFam_vec ((isScFam_cutNN hf n).mono h1)) (isScFam_vec ((isScFam_cutNP hf n).mono h2))

lemma ctOp_zero {f : ℝ → ℝ} {N : ℝ} (hf : IsStep f 0 N) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) :
    ctOp ℓ δ h0 hmono hf 0 m x = 0 := by
  rw [ctOp, blockOp_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change cutPP ℓ δ h0 hmono hf 0 m _ + cutPN ℓ δ h0 hmono hf 0 m _ = 0
    rw [cutPP_zero, cutPN_zero, add_zero, zero_smul]
  · change cutNN ℓ δ h0 hmono hf 0 m _ + cutNP ℓ δ h0 hmono hf 0 m _ = 0
    rw [cutNN_zero, cutNP_zero, add_zero, zero_smul]

include hβ in
/-- `F(β)`, `F(b) = b / (b² + (1 - b)²)`, is a cut-off with the value `1` at `-∞`. -/
lemma isStep_F3 : IsStep (fun s => F3 (β s)) 1 1 :=
  ⟨contDiff_F3.comp hβ.smooth, fun s hs => by rw [hβ.one_of_le s hs]; norm_num [F3], fun s hs => by rw [hβ.zero_of_ge hs, F3_zero]⟩

include hβ in
/-- `β'` has compact support. -/
lemma isStep_deriv : IsStep (deriv β) 0 1 where
  smooth := (contDiff_infty_iff_deriv.1 hβ.smooth).2
  left s hs := by
    have hd : Continuous (deriv β) := hβ.smooth.continuous_deriv (by simp)
    have h1 : EqOn (deriv β) 0 (Iio (-1)) := fun x hx => by
      have : β =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [Iio_mem_nhds hx] with y hy using hβ.one_of_le y (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]; rfl
    have h2 := h1.closure hd continuous_const
    rw [closure_Iio] at h2; exact h2 hs
  right s hs := by
    have hd : Continuous (deriv β) := hβ.smooth.continuous_deriv (by simp)
    have h1 : EqOn (deriv β) 0 (Ioi 1) := fun x hx => by
      have : β =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [Ioi_mem_nhds hx] with y hy using hβ.zero_of_ge (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]; rfl
    have h2 := h1.closure hd continuous_const
    rw [closure_Ioi] at h2; exact h2 hs

end Aux

/-! ## 2. The data and the operators -/

variable (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (ι κ : Type) [Fintype ι] [Fintype κ]

/-- **The linear data at a neck**: the gluing parameter `a(p)` and the families of loops `J`, `S`, `X`, `Y` in the
coordinates `t` and `t' = t - ϑ`. -/
structure NeckData [DecidableEq κ] where
  /-- The gluing parameter. -/
  a : P → ℂ
  /-- The set of the parameters. -/
  D : Set P
  isOpen_D : IsOpen D
  smooth_a : ContDiffOn ℝ ∞ a D
  small : ∀ p ∈ D, ‖a p‖ < 1 / 4
  /-- The set over which the coefficients match; `{r ≥ 0}` at a periodic orbit.  For `r < 0` the smooth extension of the gluing
  parameter has the rotation `ϑ + 1/2`. -/
  C : Set P
  /-- `J` in the coordinate `t`. -/
  Jx : LoopMat P ι ι
  /-- `J` in the coordinate `t'`. -/
  Jy : LoopMat P ι ι
  /-- `S` in the coordinate `t`. -/
  Sx : LoopMat P ι ι
  /-- `S` in the coordinate `t'`. -/
  Sy : LoopMat P ι ι
  /-- The asymptotic constants in the coordinate `t`; the columns are the `X_i`. -/
  Xx : LoopMat P ι κ
  /-- The asymptotic constants in the coordinate `t'`. -/
  Xy : LoopMat P ι κ
  /-- The dual loops in the coordinate `t`; the rows are the `Y_i`. -/
  Yx : LoopMat P κ ι
  /-- The dual loops in the coordinate `t'`. -/
  Yy : LoopMat P κ ι
  match_J : ∀ p ∈ D ∩ C, a p ≠ 0 → ∀ i j t, Jx.B i j (p, t) = Jy.B i j (p, t - glTwist (a p))
  match_S : ∀ p ∈ D ∩ C, a p ≠ 0 → ∀ i j t, Sx.B i j (p, t) = Sy.B i j (p, t - glTwist (a p))
  match_X : ∀ p ∈ D ∩ C, a p ≠ 0 → ∀ i j t, Xx.B i j (p, t) = Xy.B i j (p, t - glTwist (a p))
  match_Y : ∀ p ∈ D ∩ C, a p ≠ 0 → ∀ i j t, Yx.B i j (p, t) = Yy.B i j (p, t - glTwist (a p))
  dual : ∀ p ∈ D ∩ C, a p ≠ 0 → ∀ i j, ∫ t in Ioc (0 : ℝ) 1, ∑ l, Yx.B i l (p, t) * Xx.B l j (p, t) = if i = j then 1 else 0

namespace NeckData

variable {P ι κ} [DecidableEq κ] (N : NeckData P ι κ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma two_le_P {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) : 2 ≤ (modP ℓ δ h0 hmono).k m := show 2 ≤ ℓ + m by omega
lemma two_le_N {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) : 2 ≤ (modN ℓ δ h0 hmono).k m := show 2 ≤ ℓ + m by omega

/-- `h ↦ (Y h^x, Y h^y)`. -/
def yOp (p : P) : ScOperator (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono κ) :=
  prodOp (N.Yx.op (modP ℓ δ h0 hmono) (two_le_P δ h0 hmono hℓ) p) (N.Yy.op (modN ℓ δ h0 hmono) (two_le_N δ h0 hmono hℓ) p)

/-- `h ↦ (X h^x, X h^y)`. -/
def xOp (p : P) : ScOperator (pairSc ℓ δ h0 hmono κ) (pairSc ℓ δ h0 hmono ι) :=
  prodOp (N.Xx.op (modP ℓ δ h0 hmono) (two_le_P δ h0 hmono hℓ) p) (N.Xy.op (modN ℓ δ h0 hmono) (two_le_N δ h0 hmono hℓ) p)

/-- The rank-one term `h ↦ (f(s - R/2) 2κ, f(-s' - R/2) 2κ)`, from `H^{ℓ,δ}` to `H^{ℓ',δ}`. -/
def kapOp {f : ℝ → ℝ} {c M : ℝ} (hf : IsStep f c M) {ℓ' : ℕ} (hℓ' : 2 ≤ ℓ') (p : P) :
    ScOperator (pairSc ℓ δ h0 hmono ι) (pairSc ℓ' δ h0 hmono ι) :=
  (N.xOp hℓ' δ h0 hmono p).comp ((rkOp ℓ δ h0 hmono hf ℓ' hℓ (N.a p)).comp (N.yOp hℓ δ h0 hmono p))

/-- **The projection `π_p`.** -/
def projOp (p : P) : ScOperator (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  rhoOp ℓ δ h0 hmono hβ (N.a p) + smulSc (-(1 / 2)) (N.kapOp hℓ δ h0 hmono (isStep_F3 hβ) hℓ p)

/-- `D_p = ∂_s + J ∂_t + S` on one cylinder, `H^{ℓ+1,δ} → H^{ℓ,δ}`. -/
def _root_.SFT.Filler.dbarOp {I : Set ℝ} {E F : ScBanach} {M : SobModel I E} {K : SobModel I F} (h : DerivPair M K)
    (J S : LoopMat P ι ι) (p : P) : ScOperator (vecSc ι E) (vecSc ι F) :=
  vecOp (dsOp h) + ((J.op K h.two_le p).comp (vecOp (dtOp h)) + (S.op K h.two_le p).comp (vecOp (inOp h)))

/-- `D_p` on pairs. -/
def dOp (p : P) : ScOperator (pairSc (ℓ + 1) δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  prodOp (dbarOp (dpP hℓ δ h0 hmono) N.Jx N.Sx p) (dbarOp (dpN hℓ δ h0 hmono) N.Jy N.Sy p)

/-- `(h^x, h^y) ↦ (-h^x, h^y)`. -/
def sgnOp : ScOperator (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  prodOp (smulSc (-1) (ScOperator.id _)) (ScOperator.id _)

/-- The inclusion on pairs. -/
def inPair : ScOperator (pairSc (ℓ + 1) δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  prodOp (vecOp (inOp (dpP hℓ δ h0 hmono))) (vecOp (inOp (dpN hℓ δ h0 hmono)))

/-- **The correction** `c_p h = (-β'(s - R/2) z, β'(-s' - R/2) z)`, `z = h^x + h^y - 2κ`. -/
def corOp (p : P) : ScOperator (pairSc (ℓ + 1) δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  (sgnOp δ h0 hmono).comp ((ctOp ℓ δ h0 hmono (isStep_deriv hβ) (N.a p)).comp (inPair hℓ δ h0 hmono) +
    smulSc (-1) (N.kapOp (ℓ := ℓ + 1) (by omega) δ h0 hmono (isStep_deriv hβ) hℓ p))

/-- `D_p + c_p`. -/
def dcOp (p : P) : ScOperator (pairSc (ℓ + 1) δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  N.dOp hℓ δ h0 hmono p + N.corOp hℓ δ h0 hmono hβ p

/-- **The filler `G_p = (1 - π̂_a)(D_p + c_p)`.** -/
def fillOp (p : P) : ScOperator (pairSc (ℓ + 1) δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  N.dcOp hℓ δ h0 hmono hβ p + smulSc (-1) ((rhoOp ℓ δ h0 hmono hβ (N.a p)).comp (N.dcOp hℓ δ h0 hmono hβ p))

/-! ## 3. The families are in the class for every `n` -/

variable {δ h0 hmono}

/-- A family in the class, with `a = a(p)` inserted. -/
lemma isScFam_a {X Y : ScBanach} {T : ℂ → ScOperator X Y} {r : ℝ} (hr : 1 / 4 ≤ r) {n : ℕ} (hT : IsScFam n ℂ X Y (Metric.ball 0 r) T) :
    IsScFam n P X Y N.D fun p => T (N.a p) :=
  isScFam_comp_contDiffOn hT N.isOpen_D N.smooth_a fun p hp => by
    rw [mem_ball_zero_iff]; exact (N.small p hp).trans_le hr

theorem isScFam_yOp (n : ℕ) : IsScFam n P _ _ N.D (N.yOp hℓ δ h0 hmono) :=
  isScFam_prodMap (N.Yx.isScFam_op n _ _ _) (N.Yy.isScFam_op n _ _ _)

theorem isScFam_xOp (n : ℕ) : IsScFam n P _ _ N.D (N.xOp hℓ δ h0 hmono) :=
  isScFam_prodMap (N.Xx.isScFam_op n _ _ _) (N.Xy.isScFam_op n _ _ _)

theorem isScFam_kapOp {f : ℝ → ℝ} {c M : ℝ} (hf : IsStep f c M) {ℓ' : ℕ} (hℓ' : 2 ≤ ℓ') (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n P _ _ N.D (N.kapOp hℓ δ h0 hmono hf hℓ') :=
  IsScFam.comp N.isOpen_D (N.isScFam_xOp hℓ' n)
    (IsScFam.comp N.isOpen_D (N.isScFam_a (by norm_num) (isScFam_rkOp ℓ δ h0 hmono hf ℓ' hℓ hδ n)) (N.isScFam_yOp hℓ n))

/-- **`π_p` is in the class for every `n`.** -/
theorem isScFam_projOp (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n P (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) N.D (N.projOp hℓ δ h0 hmono hβ) :=
  (N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0 hmono hβ n)).add
    (isScFam_smul _ (N.isScFam_kapOp hℓ (isStep_F3 hβ) hℓ hδ n))

lemma isScFam_dbarOp {I : Set ℝ} {E F : ScBanach} {M : SobModel I E} {K : SobModel I F} (h : DerivPair M K)
    (J S : LoopMat P ι ι) (n : ℕ) : IsScFam n P _ _ N.D (dbarOp h J S) :=
  (isScFam_const n _ _).add ((IsScFam.comp N.isOpen_D (J.isScFam_op n _ _ _) (isScFam_const n _ _)).add
    (IsScFam.comp N.isOpen_D (S.isScFam_op n _ _ _) (isScFam_const n _ _)))

theorem isScFam_dcOp (hδ : 0 < δ 0) (n : ℕ) : IsScFam n P _ _ N.D (N.dcOp hℓ δ h0 hmono hβ) :=
  (isScFam_prodMap (N.isScFam_dbarOp _ _ _ n) (N.isScFam_dbarOp _ _ _ n)).add
    (IsScFam.comp N.isOpen_D (isScFam_const n _ _) ((IsScFam.comp N.isOpen_D
      (N.isScFam_a le_rfl (isScFam_ctOp ℓ δ h0 hmono (isStep_deriv hβ) (by norm_num) n)) (isScFam_const n _ _)).add
        (isScFam_smul _ (N.isScFam_kapOp _ (isStep_deriv hβ) hℓ hδ n))))

/-- **The filler is in the class for every `n`.** -/
theorem isScFam_fillOp (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n P (pairSc (ℓ + 1) δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) N.D (N.fillOp hℓ δ h0 hmono hβ) :=
  (N.isScFam_dcOp hℓ hβ hδ n).add (isScFam_smul _ (IsScFam.comp N.isOpen_D
    (N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0 hmono hβ n)) (N.isScFam_dcOp hℓ hβ hδ n)))

/-- `π_p = id` if `a(p) = 0`. -/
theorem projOp_of_zero {p : P} (hp : N.a p = 0) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) : N.projOp hℓ δ h0 hmono hβ p m x = x := by
  change rhoOp ℓ δ h0 hmono hβ (N.a p) m x + (-(1 / 2) : ℝ) • N.xOp hℓ δ h0 hmono p m (rkOp ℓ δ h0 hmono (isStep_F3 hβ) ℓ hℓ (N.a p) m
    (N.yOp hℓ δ h0 hmono p m x)) = x
  rw [hp, rhoOp_zero, rkOp_zero, map_zero, smul_zero, add_zero]

/-- `G_p = 0` if `a(p) = 0`. -/
theorem fillOp_of_zero {p : P} (hp : N.a p = 0) (m : ℕ) (x : (pairSc (ℓ + 1) δ h0 hmono ι) m) : N.fillOp hℓ δ h0 hmono hβ p m x = 0 := by
  change N.dcOp hℓ δ h0 hmono hβ p m x + (-1 : ℝ) • rhoOp ℓ δ h0 hmono hβ (N.a p) m (N.dcOp hℓ δ h0 hmono hβ p m x) = 0
  rw [hp, rhoOp_zero, neg_one_smul, add_neg_cancel]

end NeckData

end SFT.Filler
