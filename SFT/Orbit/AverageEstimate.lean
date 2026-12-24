import SFT.Orbit.CutoffGlue
import SFT.Orbit.RankOneTerms
import SFT.Orbit.ParamComposition
import SFT.Orbit.AverageDifference

/-!
# The phase shift times a cut-off is sc-smooth

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, Lemma 3.51, and the terms of
Lemma 3.49 and Proposition 3.48.

The gluing parameter is `a = |a| e^{-2πiϑ}`, `|a| < 1/4`, `R = φ(|a|)`.  For a pair `h = (h^x, h^y)`,
`h^x ∈ H^{ℓ,δ}(ℝ⁺ × S¹, ℝ^ι)`, `h^y ∈ H^{ℓ,δ}(ℝ⁻ × S¹, ℝ^ι)` (`ℓ = 3` in the source, here `ℓ ≥ 2`), and a linear map
`T : ℝ^ι → V` (the identity for `V = ℝ^ι`) let

`e(t) = ½ T[h^x(R/2, t) + h^y(-R/2, t - ϑ)]` (`midCurve`),   `Δ = ∮ L_χ(k t + m, e(t)) e(t) dt` (`phaseShift`).

For `|e| ≤ ε/2` the phase of `γ₀(k · + m) + e` is `m + Δ` (`loopAverage_midCurve`).

* `stripMap a h = 𝓗`, `𝓗(s,t) = ½ g(s - R/2)[h^x(s,t) + h^y(s - R, t - ϑ)]`, with a smooth `g` of compact support,
  `g(0) = 1`; it is `0` at `a = 0`.  `stripPhase = 𝓔`, `𝓔(s,t) = L_χ(k t + m, T𝓗) T𝓗`, in
  `H^{ℓ,δ}(ℝ⁺ × S¹)`.
* **`avX_stripPhase`**: `∮ 𝓔(R/2, t) dt = Δ`.  So `Δ` is a linear family applied to `𝓔`.
* **`isScSmooth_phaseShift`**: `Δ` is sc-smooth.  **`isScSmooth_cutPhaseP`, `isScSmooth_cutPhaseN`**: the maps to
  `β(s - R/2 - 2) Δ ∈ H^{ℓ',δ}(ℝ⁺ × S¹)` and `β(-s' - R/2 - 2) Δ ∈ H^{ℓ',δ}(ℝ⁻ × S¹)` are sc-smooth, with
  the value `0` at `a = 0` (Lemma 3.51).  Here `δ₀ > 0` is used.

Since `L_χ` is defined for all vectors, no smallness of `e` is needed for the sc-smoothness; the condition `|e| < ε/2`
enters only when `Δ` is identified with the difference of the phases.

The theorems are stated for sc-smooth functions `a = α(x)`, `m = μ(x)`, `h = η(x)` of a point `x` of an sc-domain.
With the three projections of `ℂ ⊕ ℝ ⊕ X` this is the statement for independent variables:
`isScSmooth_phaseShift_univ`, `isScSmooth_cutPhaseP_univ`, `isScSmooth_cutPhaseN_univ`, on all of `|a| < 1/4`.  The set
`|e| < ε/2` (`smallDom`) is open and contains the points with `a = 0`.

The products with `B(k t + m, Δ)` and the first components are in `SFT.Orbit.AverageProducts`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open GWMemoir GWMemoir.Neck
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace SFT

local notation "S¹" => UnitAddCircle

/-! ## 1. The cut-off near the middle circle -/

/-- `g(s) = β(s - 2) β(-s - 2)`: smooth, with support in `[-3, 3]`, and `g(0) = 1`. -/
def gMid (β : ℝ → ℝ) (s : ℝ) : ℝ := β (s - 2) * β (-s - 2)

lemma isStep_gMid {β : ℝ → ℝ} (hβ : IsCutoff β) : IsStep (gMid β) 0 3 where
  smooth := (hβ.smooth.comp (contDiff_id.sub contDiff_const)).mul
    (hβ.smooth.comp (contDiff_neg.sub contDiff_const))
  left s hs := by rw [gMid, hβ.zero_of_ge (by linarith : 1 ≤ -s - 2), mul_zero]
  right s hs := by rw [gMid, hβ.zero_of_ge (by linarith : 1 ≤ s - 2), zero_mul]

lemma gMid_zero {β : ℝ → ℝ} (hβ : IsCutoff β) : gMid β 0 = 1 := by
  rw [gMid, hβ.one_of_le _ (by norm_num), hβ.one_of_le _ (by norm_num), one_mul]

lemma quarter_le_three : (1 / 4 : ℝ) ≤ stepRad 3 := quarter_le_stepRad (by norm_num)

/-- An element of `H^{n,d}(ℝ × S¹)`, `n ≥ 2`, has a continuous representative, `1`-periodic in `t`. -/
lemma exists_contRep {n : ℕ} (hn : 2 ≤ n) {d : ℝ} {hd : 0 ≤ d} (u : H n hd) :
    ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧ valCLM n hd u =ᵐ[cyl] g :=
  ⟨_, gwIsoQ_repH_continuous (inclH hd hd hn le_rfl u), gwIsoQ_repH_per _, gwIsoQ_repH_ae (inclH hd hd hn le_rfl u)⟩

/-- The family `(x, y) ↦ ½ (A(a) x + B(a) y)` is in the class if `A` and `B` are. -/
theorem isScFam_half {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} {X₁ X₂ Y : ScBanach} {S : Set W}
    {A : W → ScOperator X₁ Y} {B : W → ScOperator X₂ Y} (hA : IsScFam n W X₁ Y S A) (hB : IsScFam n W X₂ Y S B) :
    IsScFam n W (X₁.prod X₂) Y S fun a => smulSc (1 / 2) ((A a).comp (fstSc _ _) + (B a).comp (sndSc _ _)) :=
  isScFam_smul (1 / 2) ((hA.sandwich (ScOperator.id _) (fstSc _ _)).add (hB.sandwich (ScOperator.id _) (sndSc _ _)))

/-- A family in the class, followed by a continuous linear map, is continuous in all variables, here with an additional
real variable. -/
lemma continuousOn_family_param {W F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {X Y : ScBanach} {S : Set W} {B : W → ScOperator X Y} (hB : IsScFam 0 W X Y S B)
    (L : Y 0 →L[ℝ] F) :
    ContinuousOn (fun x : ((ScBanach.const W).prod ((ScBanach.const ℝ).prod X)) 0 => L (B x.1 0 x.2.2))
      {x | (x.1 : W) ∈ S} := by
  have h1 : ContinuousOn (fun p : W × X 0 => B p.1 0 p.2) (S ×ˢ univ) := hB 0
  have h2 : ContinuousOn (fun x : W × ℝ × X 0 => B x.1 0 x.2.2) {x | x.1 ∈ S} :=
    h1.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn fun x hx => ⟨hx, mem_univ _⟩
  exact L.continuous.comp_continuousOn h2

section Strip

variable (ℓ ℓ' : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (ι : Type) [Fintype ι]

local notation "Hp" => scHalfPosOff ℓ δ h0 hmono
local notation "Hn" => scHalfNegOff ℓ δ h0 hmono
local notation "Hp'" => scHalfPosOff ℓ' δ h0 hmono
local notation "Hn'" => scHalfNegOff ℓ' δ h0 hmono

/-- The scale `H^{ℓ+m,δ_m}(ℝ⁺ × S¹)` as a model for the composition with parameters. -/
def posModel : Orbit.SobModel (Ioi 0) (Hp) := Orbit.SobModel.restr ℓ δ h0 hmono (Ioi 0) measurableSet_Ioi

/-- The scale `H^{ℓ+m,δ_m}(ℝ⁻ × S¹)` as a model for the composition with parameters. -/
def negModel : Orbit.SobModel (Iio 0) (Hn) := Orbit.SobModel.restr ℓ δ h0 hmono (Iio 0) measurableSet_Iio

local notation "XX" => pairSc ℓ δ h0 hmono ι

/-! ## 2. The map `𝓗` -/

/-- **The map** `𝓗(s,t) = ½ g(s - R/2)[h^x(s,t) + h^y(s - R, t - ϑ)]` on `ℝ⁺ × S¹`, `0` at `a = 0`. -/
def stripMap (a : ℂ) : ScOperator (XX) (vecSc ι (Hp)) :=
  smulSc (1 / 2) ((vecOp (cutPP ℓ δ h0 hmono (isStep_gMid hβ) a)).comp (fstSc _ _) +
    (vecOp (cutPN ℓ δ h0 hmono (isStep_gMid hβ) a)).comp (sndSc _ _))

variable {ℓ ℓ' δ h0 hmono hℓ ι}

lemma stripMap_apply (a : ℂ) (m : ℕ) (x : (XX) m) (i : ι) :
    stripMap ℓ δ h0 hmono hβ ι a m x i = (1 / 2 : ℝ) • (cutPP ℓ δ h0 hmono (isStep_gMid hβ) a m (x.1 i) +
      cutPN ℓ δ h0 hmono (isStep_gMid hβ) a m (x.2 i)) := rfl

lemma stripMap_zero (m : ℕ) (x : (XX) m) : stripMap ℓ δ h0 hmono hβ ι 0 m x = 0 := by
  funext i
  rw [stripMap_apply, cutPP_zero, cutPN_zero, zero_smul, add_zero, smul_zero]; rfl

/-- `𝓗` is in the class for every `n` on `|a| < 1/4`. -/
theorem isScFam_stripMap (n : ℕ) :
    IsScFam n ℂ (XX) (vecSc ι (Hp)) (Metric.ball 0 (1 / 4)) (stripMap ℓ δ h0 hmono hβ ι) := by
  have h1 := isScFam_vec (ι := ι) ((isScFam_cutPP (ℓ := ℓ) (h0 := h0) (hmono := hmono) (isStep_gMid hβ) n).mono
    (Metric.ball_subset_ball (by norm_num) : Metric.ball (0 : ℂ) (1 / 4) ⊆ Metric.ball 0 (1 / 2)))
  have h2 := isScFam_vec (ι := ι) ((isScFam_cutPN (ℓ := ℓ) (h0 := h0) (hmono := hmono) (isStep_gMid hβ) n).mono
    (Metric.ball_subset_ball quarter_le_three))
  exact isScFam_half h1 h2

/-- `𝓗(R/2, ·) = ½ [h^x(R/2, ·) + h^y(-R/2, · - ϑ)]`. -/
theorem trX_stripMap {a : ℂ} (ha : ‖a‖ < 1 / 4) (m : ℕ) (x : (XX) m) (i : ι) :
    trX ℓ δ h0 hmono hℓ a m (stripMap ℓ δ h0 hmono hβ ι a m x i) = midLoop ℓ δ h0 hmono hℓ ι a m x i :=
  (midLoop_eq_trX ι (isStep_gMid hβ) (gMid_zero hβ) (ha.trans_le quarter_le_three) m x i).symm

/-! ## 3. The trace of a composition -/

/-- **The trace commutes with the composition**: `Ψ(p, t, h)(R/2, t) = Ψ(p, t, h(R/2, t))`. -/
theorem trX_comp {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {Ψ : P × ℝ × (ι → ℝ) → ℝ} (hΨ : Orbit.Nem Ψ) {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
    (p : P) (u : (vecSc ι (Hp)) 0) (t : ℝ) :
    (show loopLvl 0 from trX ℓ δ h0 hmono hℓ a 0
      ((posModel ℓ δ h0 hmono).comp (m := 0) hΨ hℓ (p, u))).1 0 (t : S¹) =
      Ψ (p, t, fun i => (show loopLvl 0 from trX ℓ δ h0 hmono hℓ a 0 (u i)).1 0 (t : S¹)) := by
  set M := posModel ℓ δ h0 hmono
  choose g hg hper hug using fun i => exists_contRep (hd := δ_nonneg δ h0 hmono 0) (n := ℓ + 0) hℓ (M.lift (m := 0) (u i))
  have h1 : ∀ i, (show loopLvl 0 from trX ℓ δ h0 hmono hℓ a 0 (u i)).1 0 (t : S¹) = g i (glLength a / 2, t) := fun i => by
    have h2 := trX_coe (h0 := h0) (hmono := hmono) (hℓ := hℓ) ha ha' 0 _ (hg i) (hper i) (hug i) t
    rwa [show qPo ℓ δ h0 hmono 0 (M.lift (m := 0) (u i)) = u i from M.π_lift (m := 0) (u i)] at h2
  simp only [h1]
  refine trX_coe (h0 := h0) (hmono := hmono) (hℓ := hℓ) ha ha' 0 (Orbit.nem (k := ℓ + 0) hℓ (δ_nonneg δ h0 hmono 0) hΨ
      (p, fun i => M.lift (m := 0) (u i))) (g := fun y => Ψ (p, y.2, fun i => g i y)) ?_ (fun s t => ?_) ?_ t
  · exact hΨ.smooth.continuous.comp (continuous_const.prodMk (continuous_snd.prodMk (continuous_pi hg)))
  · simp only [hΨ.periodic, hper]
  · filter_upwards [Orbit.val_nem (k := ℓ + 0) hℓ (δ_nonneg δ h0 hmono 0) hΨ (p, fun i => M.lift (m := 0) (u i)),
      ae_all_iff.2 hug] with y e1 e2
    refine e1.trans ?_
    exact congrArg (fun z => Ψ (p, y.2, z)) (funext e2)

end Strip

/-! ## 4. The map `𝓔` and the phase shift -/

section Phase

variable (ℓ ℓ' : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {ι : Type} [Fintype ι]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {γ : C(S¹, V)} {A : AveragingCoordinate γ} {ε : ℝ}

local notation "Hp" => scHalfPosOff ℓ δ h0 hmono
local notation "Hn" => scHalfNegOff ℓ δ h0 hmono
local notation "Hp'" => scHalfPosOff ℓ' δ h0 hmono
local notation "Hn'" => scHalfNegOff ℓ' δ h0 hmono
local notation "XX" => pairSc ℓ δ h0 hmono ι

/-- **The middle curve** `e(t) = ½ T[h^x(R/2, t) + h^y(-R/2, t - ϑ)]`, a loop in `V`; `0` at `a = 0`. -/
def midCurve (T : (ι → ℝ) →L[ℝ] V) (a : ℂ) (h : (XX) 0) : C(S¹, V) :=
  T.compLeftContinuous ℝ S¹ (loopBundle ι (midLoop ℓ δ h0 hmono hℓ ι a 0 h))

/-- **The map** `𝓔(s,t) = L_χ(k t + m, T𝓗(s,t)) T𝓗(s,t)` on `ℝ⁺ × S¹` (Notes II, (3.41)). -/
def stripPhase (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V)
    (a : ℂ) (m : ℝ) (h : (XX) 0) : (Hp) 0 :=
  (posModel ℓ δ h0 hmono).comp (m := 0) (nem_avgLCut hγ hε k T) hℓ (m, stripMap ℓ δ h0 hmono hβ ι a 0 h)

variable {ℓ ℓ' δ h0 hmono hℓ}

lemma midCurve_apply (T : (ι → ℝ) →L[ℝ] V) (a : ℂ) (h : (XX) 0) (t : S¹) :
    midCurve ℓ δ h0 hmono hℓ T a h t =
      T fun i => (show loopLvl 0 from midLoop ℓ δ h0 hmono hℓ ι a 0 h i).1 0 t := rfl

/-- **The value of the middle curve**, for continuous representatives `g^x`, `g^y` of `h^x`, `h^y`. -/
theorem midCurve_coe (T : (ι → ℝ) →L[ℝ] V) {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
    (u v : ι → H (ℓ + 0) (δ_nonneg δ h0 hmono 0)) {gx gy : ι → ℝ × ℝ → ℝ}
    (hx : ∀ i, Continuous (gx i)) (hy : ∀ i, Continuous (gy i))
    (px : ∀ i s t, gx i (s, t + 1) = gx i (s, t)) (py : ∀ i s t, gy i (s, t + 1) = gy i (s, t))
    (ex : ∀ i, valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) (u i) =ᵐ[cyl] gx i)
    (ey : ∀ i, valCLM (ℓ + 0) (δ_nonneg δ h0 hmono 0) (v i) =ᵐ[cyl] gy i) (t : ℝ) :
    midCurve ℓ δ h0 hmono hℓ T a (fun i => qPo ℓ δ h0 hmono 0 (u i), fun i => qNo ℓ δ h0 hmono 0 (v i)) (t : S¹) =
      T fun i => 1 / 2 * (gx i (glLength a / 2, t) + gy i (-(glLength a / 2), t - glTwist a)) := by
  rw [midCurve_apply]
  refine congrArg T (funext fun i => ?_)
  have h1 := trX_coe (h0 := h0) (hmono := hmono) (hℓ := hℓ) ha ha' 0 (u i) (hx i) (px i) (ex i) t
  have h2 := trY_coe (h0 := h0) (hmono := hmono) (hℓ := hℓ) ha ha' 0 (v i) (hy i) (py i) (ey i) t
  exact congrArg₂ (fun p q : ℝ => 1 / 2 * (p + q)) h1 h2

@[simp] lemma midCurve_zero (T : (ι → ℝ) →L[ℝ] V) (h : (XX) 0) : midCurve ℓ δ h0 hmono hℓ T 0 h = 0 := by
  ext t
  rw [midCurve_apply]
  have : (fun i => (show loopLvl 0 from midLoop ℓ δ h0 hmono hℓ ι 0 0 h i).1 0 t) = 0 := by
    funext i
    rw [midLoop_apply, trX_zero, trY_zero, add_zero, smul_zero]; rfl
  rw [this, map_zero]; rfl

/-- `𝓔(R/2, t) = L_χ(k t + m, e(t)) e(t)`. -/
theorem trX_stripPhase (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V)
    {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) (m : ℝ) (h : (XX) 0) (t : ℝ) :
    (show loopLvl 0 from trX ℓ δ h0 hmono hℓ a 0 (stripPhase ℓ δ h0 hmono hℓ hβ hγ hε k T a m h)).1 0 (t : S¹) =
      A.avgLCut hε.1 (k • (t : S¹) + (m : S¹)) (midCurve ℓ δ h0 hmono hℓ T a h t) (midCurve ℓ δ h0 hmono hℓ T a h t) := by
  refine (trX_comp (hℓ := hℓ) (nem_avgLCut hγ hε k T) ha (by linarith) m _ t).trans ?_
  simp only [trX_stripMap hβ ha']
  rfl

/-- **The phase shift is the average of `𝓔` over the middle circle**: `∮ 𝓔(R/2, t) dt = Δ`, for all `h`, and for `a = 0`,
where both sides are `0`. -/
theorem avX_stripPhase (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V)
    {a : ℂ} (ha' : ‖a‖ < 1 / 4) (m : ℝ) (h : (XX) 0) :
    avX ℓ δ h0 hmono hℓ a 0 (stripPhase ℓ δ h0 hmono hℓ hβ hγ hε k T a m h) =
      phaseShift A hε.1 k (m : S¹) (midCurve ℓ δ h0 hmono hℓ T a h) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [avX_zero, midCurve_zero, phaseShift_zero]
  · rw [avX_apply]
    refine (loopAvg_apply 0 _).trans ?_
    exact intervalIntegral.integral_congr fun t _ => trX_stripPhase hβ hγ hε k T ha ha' m h t

/-- **`Δ` is the difference of the phases**: `d(γ₀(k · + m) + e) = m + Δ` for `|e| ≤ ε/2` (Notes II, (3.38)). -/
theorem loopAverage_midCurve (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V) (a : ℂ) (m : S¹) (h : (XX) 0)
    (he : ‖midCurve ℓ δ h0 hmono hℓ T a h‖ ≤ ε / 2) :
    loopAverage A.toFun k (coveredLoop γ k m + midCurve ℓ δ h0 hmono hℓ T a h) =
      m + ((phaseShift A hε.1 k m (midCurve ℓ δ h0 hmono hℓ T a h) : ℝ) : S¹) :=
  loopAverage_eq_add_phaseShift hε k m fun t => (ContinuousMap.norm_coe_le_norm _ t).trans he

/-! ## 5. Sc-smoothness -/

section Smooth

variable {E : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U) {α : E 0 → ℂ} {μ : E 0 → ℝ} 
  {η : E 0 → (pairSc ℓ δ h0 hmono ι) 0}
  (hα : IsScSmooth (E := E) (F := ScBanach.const ℂ) U α) (hαB : ∀ x ∈ U, ‖α x‖ < 1 / 4)
  (hμ : IsScSmooth (E := E) (F := ScBanach.const ℝ) U μ)
  (hη : IsScSmooth (E := E) (F := pairSc ℓ δ h0 hmono ι) U η)

include hU hα hαB hη in
/-- `𝓗` is sc-smooth. -/
theorem isScSmooth_stripMap : IsScSmooth (E := E) (F := vecSc ι (Hp)) U
    fun x => stripMap ℓ δ h0 hmono hβ ι (α x) 0 (η x) :=
  isScSmooth_family_comp hU Metric.isOpen_ball (fun n => isScFam_stripMap hβ n) hα hη
    fun x hx => by simpa using hαB x hx

include hU hα hαB hμ hη in
/-- **`𝓔` is sc-smooth.** -/
theorem isScSmooth_stripPhase (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)
    (T : (ι → ℝ) →L[ℝ] V) : IsScSmooth (E := E) (F := Hp) U
      fun x => stripPhase ℓ δ h0 hmono hℓ hβ hγ hε k T (α x) (μ x) (η x) := by
  have hk : ∀ m, 2 ≤ (posModel ℓ δ h0 hmono).k m := fun m => show 2 ≤ ℓ + m by omega
  have h1 := (posModel ℓ δ h0 hmono).isScSmooth_compSc (κ := Unit) (fun _ => nem_avgLCut hγ hε k T) hk
  have h2 := IsScSmooth.comp hU (isScDomain_univ _) h1
    (hμ.scPair hU (isScSmooth_stripMap hβ hU hα hαB hη)) fun _ _ => mem_univ _
  exact IsScSmooth.comp hU (isScDomain_univ _) ((projOp (fun _ : Unit => Hp) ()).isScSmooth (isScDomain_univ _)) h2
    fun _ _ => mem_univ _

include hβ hU hα hαB hμ hη in
/-- **The phase shift `Δ` is sc-smooth** (Notes II, Lemma 3.51). -/
theorem isScSmooth_phaseShift (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)
    (T : (ι → ℝ) →L[ℝ] V) : IsScSmooth (E := E) (F := ScBanach.const ℝ) U
      fun x => phaseShift A hε.1 k (μ x : S¹) (midCurve ℓ δ h0 hmono hℓ T (α x) (η x)) := by
  refine IsScSmooth.congr hU (fun x hx => avX_stripPhase hβ hγ hε k T (hαB x hx) (μ x) (η x)) ?_
  exact isScSmooth_family_comp hU Metric.isOpen_ball (fun n => isScFam_avX (hℓ := hℓ) n) hα
    (isScSmooth_stripPhase hβ hU hα hαB hμ hη hγ hε k T) fun x hx => by
      have := hαB x hx
      simpa using this.trans (by norm_num)

include hU hα hαB hμ hη in
/-- **Lemma 3.51 on `ℝ⁺ × S¹`**: `β(s - R/2 - 2) Δ ∈ H^{ℓ',δ}(ℝ⁺ × S¹)` is sc-smooth. -/
theorem isScSmooth_cutPhaseP (hδ : 0 < δ 0) (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)
    (T : (ι → ℝ) →L[ℝ] V) : IsScSmooth (E := E) (F := Hp') U
      fun x => stepP (isStep_β2 hβ) ℓ' δ h0 hmono (glLength (α x) / 2) 0
        (phaseShift A hε.1 k (μ x : S¹) (midCurve ℓ δ h0 hmono hℓ T (α x) (η x))) := by
  refine IsScSmooth.congr hU (fun x hx => congrArg (stepP (isStep_β2 hβ) ℓ' δ h0 hmono (glLength (α x) / 2) 0)
    (avX_stripPhase hβ hγ hε k T (hαB x hx) (μ x) (η x))) ?_
  exact isScSmooth_family_comp hU Metric.isOpen_ball
    (fun n => isScFam_rkPP (ℓ' := ℓ') (hℓ := hℓ) (isStep_β2 hβ) hδ n) hα
    (isScSmooth_stripPhase hβ hU hα hαB hμ hη hγ hε k T) fun x hx => by
      have := hαB x hx
      simpa using this.trans (by norm_num)

include hU hα hαB hμ hη in
/-- **Lemma 3.51 on `ℝ⁻ × S¹`**: `β(-s' - R/2 - 2) Δ ∈ H^{ℓ',δ}(ℝ⁻ × S¹)` is sc-smooth. -/
theorem isScSmooth_cutPhaseN (hδ : 0 < δ 0) (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)
    (T : (ι → ℝ) →L[ℝ] V) : IsScSmooth (E := E) (F := Hn') U
      fun x => stepN (isStep_β2 hβ) ℓ' δ h0 hmono (glLength (α x) / 2) 0
        (phaseShift A hε.1 k (μ x : S¹) (midCurve ℓ δ h0 hmono hℓ T (α x) (η x))) := by
  refine IsScSmooth.congr hU (fun x hx => congrArg (stepN (isStep_β2 hβ) ℓ' δ h0 hmono (glLength (α x) / 2) 0)
    (avX_stripPhase hβ hγ hε k T (hαB x hx) (μ x) (η x))) ?_
  exact isScSmooth_family_comp hU Metric.isOpen_ball
    (fun n => isScFam_rkNP (ℓ' := ℓ') (hℓ := hℓ) (isStep_β2 hβ) hδ n) hα
    (isScSmooth_stripPhase hβ hU hα hαB hμ hη hγ hε k T) fun x hx => by
      have := hαB x hx
      simpa using this.trans (by norm_num)

end Smooth

/-! ## 6. The values, and the independent variables `(a, m, h)` -/

/-- The value of `stepP` at `r`: the function `f(s - e) r` on `ℝ⁺ × S¹`. -/
theorem fn_stepP {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N) (e r : ℝ) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) → (posModel ℓ δ h0 hmono).fn (m := 0) (stepP hf ℓ δ h0 hmono e 0 r) y =
      f (y.1 - e) * r := by
  filter_upwards [(posModel ℓ δ h0 hmono).fn_π (m := 0) (r • stepVec hf (ℓ + 0) (δ_nonneg δ h0 hmono 0) (Or.inl rfl) e),
    val_smul_ae r (stepVec hf (ℓ + 0) (δ_nonneg δ h0 hmono 0) (Or.inl rfl) e),
    val_stepVec hf (n := ℓ + 0) (hd := δ_nonneg δ h0 hmono 0) (Or.inl rfl) e] with y e1 e2 e3 hy
  refine (e1 hy).trans (e2.trans ?_)
  rw [mul_comm]
  have h := e3 (by simpa using hy)
  rw [one_mul] at h
  exact congrArg (r * ·) h

/-- The value of `stepN` at `r`: the function `f(-s' - e) r` on `ℝ⁻ × S¹`. -/
theorem fn_stepN {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N) (e r : ℝ) :
    ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → (negModel ℓ δ h0 hmono).fn (m := 0) (stepN hf ℓ δ h0 hmono e 0 r) y =
      f (-y.1 - e) * r := by
  filter_upwards [(negModel ℓ δ h0 hmono).fn_π (m := 0) (r • stepVec hf (ℓ + 0) (δ_nonneg δ h0 hmono 0) (Or.inr rfl) e),
    val_smul_ae r (stepVec hf (ℓ + 0) (δ_nonneg δ h0 hmono 0) (Or.inr rfl) e),
    val_stepVec hf (n := ℓ + 0) (hd := δ_nonneg δ h0 hmono 0) (Or.inr rfl) e] with y e1 e2 e3 hy
  refine (e1 hy).trans (e2.trans ?_)
  rw [mul_comm]
  have h := e3 (by simpa using hy)
  rw [neg_one_mul] at h
  exact congrArg (r * ·) h

/-- At `a = 0` the phase shift is `0`. -/
@[simp] lemma phaseShift_midCurve_zero (hε : 0 < ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V) (m : S¹) (h : (XX) 0) :
    phaseShift A hε k m (midCurve ℓ δ h0 hmono hℓ T 0 h) = 0 := by rw [midCurve_zero, phaseShift_zero]

/-- At `a = 0` the map of Lemma 3.51 on `ℝ⁺ × S¹` is `0`. -/
theorem cutPhaseP_zero (hε : 0 < ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V) (m : S¹) (h : (XX) 0) (e : ℝ) :
    stepP (isStep_β2 hβ) ℓ' δ h0 hmono e 0 (phaseShift A hε k m (midCurve ℓ δ h0 hmono hℓ T 0 h)) = 0 := by
  rw [phaseShift_midCurve_zero]; exact map_zero _

/-- At `a = 0` the map of Lemma 3.51 on `ℝ⁻ × S¹` is `0`. -/
theorem cutPhaseN_zero (hε : 0 < ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V) (m : S¹) (h : (XX) 0) (e : ℝ) :
    stepN (isStep_β2 hβ) ℓ' δ h0 hmono e 0 (phaseShift A hε k m (midCurve ℓ δ h0 hmono hℓ T 0 h)) = 0 := by
  rw [phaseShift_midCurve_zero]; exact map_zero _

end Phase

section Independent

variable (ℓ ℓ' : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (ι : Type) [Fintype ι]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {γ : C(S¹, V)} {A : AveragingCoordinate γ} {ε : ℝ}

/-- The space of the triples `(a, m, h)`: `ℂ ⊕ ℝ ⊕ H^{ℓ,δ}(ℝ⁺ × S¹, ℝ^ι) ⊕ H^{ℓ,δ}(ℝ⁻ × S¹, ℝ^ι)`. -/
abbrev parSc : ScBanach := (ScBanach.const ℂ).prod ((ScBanach.const ℝ).prod (pairSc ℓ δ h0 hmono ι))

/-- The domain `|a| < 1/4`. -/
def parDom : Set ((parSc ℓ δ h0 hmono ι) 0) := {x | ‖(x.1 : ℂ)‖ < 1 / 4}

/-- The domain `|a| < 1/4`, `|e| < ε/2`. -/
def smallDom (ε : ℝ) (T : (ι → ℝ) →L[ℝ] V) : Set ((parSc ℓ δ h0 hmono ι) 0) :=
  {x | ‖(x.1 : ℂ)‖ < 1 / 4 ∧ ‖midCurve ℓ δ h0 hmono hℓ T x.1 x.2.2‖ < ε / 2}

variable {ℓ ℓ' δ h0 hmono hℓ ι}

lemma isOpen_parDom : IsOpen (parDom ℓ δ h0 hmono ι) :=
  isOpen_lt (continuous_fst.norm : Continuous fun x : ℂ × ℝ × (pairSc ℓ δ h0 hmono ι) 0 => ‖x.1‖) continuous_const

/-- The middle curve depends continuously on `(a, h)`, also at `a = 0`. -/
theorem continuousOn_midCurve (T : (ι → ℝ) →L[ℝ] V) :
    ContinuousOn (fun x : (parSc ℓ δ h0 hmono ι) 0 => midCurve ℓ δ h0 hmono hℓ T x.1 x.2.2) (parDom ℓ δ h0 hmono ι) := by
  refine (continuousOn_family_param (isScFam_midLoop (hℓ := hℓ) ι 0)
    ((T.compLeftContinuous ℝ S¹).comp (loopBundle ι))).mono fun x hx => ?_
  simpa using lt_trans (show ‖(x.1 : ℂ)‖ < 1 / 4 from hx) (by norm_num)

/-- **The set `|e| < ε/2` is open.** -/
theorem isOpen_smallDom (T : (ι → ℝ) →L[ℝ] V) : IsOpen (smallDom ℓ δ h0 hmono hℓ ι ε T) :=
  (continuousOn_midCurve T).norm.isOpen_inter_preimage isOpen_parDom isOpen_Iio

/-- The set `|e| < ε/2` contains all points with `a = 0`. -/
theorem zero_mem_smallDom (hε : 0 < ε) (T : (ι → ℝ) →L[ℝ] V) (m : ℝ) (h : (pairSc ℓ δ h0 hmono ι) 0) :
    ((0 : ℂ), m, h) ∈ smallDom ℓ δ h0 hmono hℓ ι ε T := by
  refine ⟨by simp, ?_⟩
  simp only [midCurve_zero, norm_zero]
  exact half_pos hε

/-- On `|e| < ε/2`, `Δ` is the difference of the phases: `d(γ₀(k · + m) + e) = m + Δ`. -/
theorem loopAverage_of_mem_smallDom (hε : A.GoodRadius ε) (k : ℤ) (T : (ι → ℝ) →L[ℝ] V)
    {x : (parSc ℓ δ h0 hmono ι) 0} (hx : x ∈ smallDom ℓ δ h0 hmono hℓ ι ε T) :
    loopAverage A.toFun k (coveredLoop γ k ((x.2.1 : ℝ) : S¹) + midCurve ℓ δ h0 hmono hℓ T x.1 x.2.2) =
      ((x.2.1 : ℝ) : S¹) +
        ((phaseShift A hε.1 k ((x.2.1 : ℝ) : S¹) (midCurve ℓ δ h0 hmono hℓ T x.1 x.2.2) : ℝ) : S¹) :=
  loopAverage_midCurve hε k T _ _ _ hx.2.le

lemma isScDomain_parDom : IsScDomain (parSc ℓ δ h0 hmono ι) (parDom ℓ δ h0 hmono ι) :=
  Orbit.isScDomain_of_isOpen isOpen_parDom

/-- The projections `a`, `m`, `h` are sc-smooth. -/
lemma isScSmooth_parProj {U : Set ((parSc ℓ δ h0 hmono ι) 0)} (hU : IsScDomain (parSc ℓ δ h0 hmono ι) U) :
    IsScSmooth (E := parSc ℓ δ h0 hmono ι) (F := ScBanach.const ℂ) U (fun x => x.1) ∧
    IsScSmooth (E := parSc ℓ δ h0 hmono ι) (F := ScBanach.const ℝ) U (fun x => x.2.1) ∧
    IsScSmooth (E := parSc ℓ δ h0 hmono ι) (F := pairSc ℓ δ h0 hmono ι) U (fun x => x.2.2) :=
  ⟨(fstSc _ _).isScSmooth hU, ((fstSc _ _).comp (sndSc _ _)).isScSmooth hU,
    ((sndSc _ _).comp (sndSc _ _)).isScSmooth hU⟩

include hβ in
/-- **`(a, m, h) ↦ Δ` is sc-smooth** on `|a| < 1/4`. -/
theorem isScSmooth_phaseShift_univ (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)
    (T : (ι → ℝ) →L[ℝ] V) :
    IsScSmooth (E := parSc ℓ δ h0 hmono ι) (F := ScBanach.const ℝ) (parDom ℓ δ h0 hmono ι)
      fun x => phaseShift A hε.1 k ((x.2.1 : ℝ) : S¹) (midCurve ℓ δ h0 hmono hℓ T x.1 x.2.2) :=
  have h := isScSmooth_parProj (isScDomain_parDom (ℓ := ℓ) (h0 := h0) (hmono := hmono) (ι := ι))
  isScSmooth_phaseShift hβ isScDomain_parDom h.1 (fun _ hx => hx) h.2.1 h.2.2 hγ hε k T

/-- **Lemma 3.51**, `(a, m, h) ↦ β(s - R/2 - 2) Δ ∈ H^{ℓ',δ}(ℝ⁺ × S¹)` is sc-smooth on `|a| < 1/4`. -/
theorem isScSmooth_cutPhaseP_univ (hδ : 0 < δ 0) (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)
    (T : (ι → ℝ) →L[ℝ] V) :
    IsScSmooth (E := parSc ℓ δ h0 hmono ι) (F := scHalfPosOff ℓ' δ h0 hmono) (parDom ℓ δ h0 hmono ι)
      fun x => stepP (isStep_β2 hβ) ℓ' δ h0 hmono (glLength x.1 / 2) 0
        (phaseShift A hε.1 k ((x.2.1 : ℝ) : S¹) (midCurve ℓ δ h0 hmono hℓ T x.1 x.2.2)) :=
  have h := isScSmooth_parProj (isScDomain_parDom (ℓ := ℓ) (h0 := h0) (hmono := hmono) (ι := ι))
  isScSmooth_cutPhaseP hβ isScDomain_parDom h.1 (fun _ hx => hx) h.2.1 h.2.2 hδ hγ hε k T

/-- **Lemma 3.51**, `(a, m, h) ↦ β(-s' - R/2 - 2) Δ ∈ H^{ℓ',δ}(ℝ⁻ × S¹)` is sc-smooth on `|a| < 1/4`. -/
theorem isScSmooth_cutPhaseN_univ (hδ : 0 < δ 0) (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)
    (T : (ι → ℝ) →L[ℝ] V) :
    IsScSmooth (E := parSc ℓ δ h0 hmono ι) (F := scHalfNegOff ℓ' δ h0 hmono) (parDom ℓ δ h0 hmono ι)
      fun x => stepN (isStep_β2 hβ) ℓ' δ h0 hmono (glLength x.1 / 2) 0
        (phaseShift A hε.1 k ((x.2.1 : ℝ) : S¹) (midCurve ℓ δ h0 hmono hℓ T x.1 x.2.2)) :=
  have h := isScSmooth_parProj (isScDomain_parDom (ℓ := ℓ) (h0 := h0) (hmono := hmono) (ι := ι))
  isScSmooth_cutPhaseN hβ isScDomain_parDom h.1 (fun _ hx => hx) h.2.1 h.2.2 hδ hγ hε k T

end Independent

end SFT
