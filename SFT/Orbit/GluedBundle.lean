import SFT.Orbit.CutoffGlue
import SFT.Orbit.FamilyBundle

/-!
# The strong bundle `X₀^{2,δ}` over the disc of gluing parameters

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorems 2.12 and 2.14; blueprint 14.1.

`𝔹 = {|a| < 1/4} ⊂ ℂ`, `a = |a| e^{-2πiϑ}`, `R = φ(|a|)`, `Z_a = [0, R] × S¹`.  The spaces are `H^{ℓ,δ₀}`, with levels
`H^{ℓ+m,δ_m}`, for every order `ℓ` (the source has `ℓ = 2`), every increasing `δ` with `δ₀ ≥ 0`, and values in `ℝ^ι` for a finite
set `ι` (`ℂ^L = ℝ^{2L}`).

* `gFib a`: the fibre over `a`: for `a = 0` the pairs `(ξ^x, ξ^y)` of `H^{ℓ,δ₀}(ℝ^± × S¹, ℝ^ι)` (`gFib_zero`), for `a ≠ 0` the space
  `H^ℓ(Z_a, ℝ^ι)` (`gFib_ne`), as a scale `H^{ℓ+m}(Z_a, ℝ^ι)` (`GWMemoir.Neck.scFinOff`).
* `X0`: the set `({0} × H^{ℓ,δ₀}(D, ℝ^ι)) ⊔ {(a, ζ) : a ≠ 0, ζ ∈ H^ℓ(Z_a, ℝ^ι)}`; `X0.node`, `X0.cyl`: its points.
* **`hatPlus`**: `⊕̂(a, ξ)`, with `hatPlus_zero`: `⊕̂(0, ξ) = ξ`, and `hatPlus_cyl`:
  `⊕̂_a(u, v) = β(s - R/2) u(s, t) + (1 - β(s - R/2)) v(s - R, t - ϑ)`.
* **`hatCo`**: the coretraction `𝑓̂(a, ζ) = (a, β_{-2} ζ, β_{-2} ζ)`: `hatCo_node`, `hatCo_cyl`.
* `hatPlus_hatCo`: `⊕̂ ∘ 𝑓̂ = id`; `hatCo_hatPlus`: `𝑓̂ ∘ ⊕̂ = β_{-2} · ⊕_a`.
* The quotient topology on `X0` is metrizable; **`isSBImprinting_hatPlus`**: `⊕̂` is an SB-imprinting over the identity of `𝔹`;
  **`X0bundle`**, `isSBImprintedStructure_X0`, `X0bundle_unique`: the strong bundle `X₀^{ℓ,δ} → 𝔹`.
* `mem_level_zero_node`, `mem_level_zero_cyl`, `mem_level_one_node`, `mem_level_one_cyl`: **the filtrations** `i = 0, 1`: a
  point is on level `m` if and only if it is of class `(ℓ + m + i, δ_{m+i})`.

The asymptotic constants of the pairs are `0`, so no average is subtracted in `⊕̂`.  `H^{ℓ+m}(Z_a)` is the space of the restrictions of
`H^{ℓ+m,δ_m}(ℝ × S¹)` to `(0, R) × S¹`, with the quotient norm; it is compared with the intrinsic norm in `GWMemoir.ZaNormProps`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

/-! ## 1. The fibres and the maps for a fixed parameter -/

/-- The disc `𝔹 = {|a| < 1/4}`. -/
abbrev glDisc : Set ℂ := Metric.ball 0 (1 / 4)

theorem norm_lt_stepRad (a : glDisc) : ‖(a : ℂ)‖ < stepRad 3 := by
  have := ball_quarter_subset (N := 3) (by norm_num) a.2
  simpa using this

section Fibre

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (ι : Type) [Fintype ι]

/-- `ξ^x ↦ β(s - R/2) ξ^x`, restricted to `Z_a`. -/
def finP (a : ℂ) : ScOperator (scHalfPosOff ℓ δ h0 hmono) (scFinOff ℓ δ h0 hmono (glLength a)) :=
  resOp (mulSc ℓ δ h0 hmono (m1 hβ (glLength a))) (Ioi 0) (Ioo 0 (glLength a)) measurableSet_Ioi measurableSet_Ioo

/-- `ξ^y ↦ (1 - β(s - R/2)) ξ^y(s - R, t - ϑ)`, restricted to `Z_a`. -/
def finN (a : ℂ) : ScOperator (scHalfNegOff ℓ δ h0 hmono) (scFinOff ℓ δ h0 hmono (glLength a)) :=
  resOp ((mulSc ℓ δ h0 hmono (m2 hβ (glLength a))).comp (Trans257.tr257_shSc δ h0 hmono ℓ (glLength a, glTwist a)))
    (Iio 0) (Ioo 0 (glLength a)) measurableSet_Iio measurableSet_Ioo

/-- `ζ ↦ β(s - R/2 - 2) ζ`, from `Z_a` to `ℝ⁺ × S¹`. -/
def extP (a : ℂ) : ScOperator (scFinOff ℓ δ h0 hmono (glLength a)) (scHalfPosOff ℓ δ h0 hmono) :=
  resOp (mulSc ℓ δ h0 hmono ((isStep_β2 hβ).mult_shift (glLength a / 2))) (Ioo 0 (glLength a)) (Ioi 0)
    measurableSet_Ioo measurableSet_Ioi

/-- `ζ ↦ β(-s' - R/2 - 2) ζ(s' + R, t' + ϑ)`, from `Z_a` to `ℝ⁻ × S¹`. -/
def extN (a : ℂ) : ScOperator (scFinOff ℓ δ h0 hmono (glLength a)) (scHalfNegOff ℓ δ h0 hmono) :=
  resOp ((mulSc ℓ δ h0 hmono ((isStep_β2 hβ).mult_refl (glLength a / 2))).comp
    (Trans257.tr257_shSc δ h0 hmono ℓ (-glLength a, -glTwist a))) (Ioo 0 (glLength a)) (Iio 0)
    measurableSet_Ioo measurableSet_Iio

/-- The scale `H^{ℓ+m}(Z_a, ℝ^ι)`. -/
abbrev finSc (a : ℂ) : ScBanach := vecSc ι (scFinOff ℓ δ h0 hmono (glLength a))

/-- `⊕̂_a` for `a ≠ 0`. -/
def finPlus (a : ℂ) : ScOperator (pairSc ℓ δ h0 hmono ι) (finSc ℓ δ h0 hmono ι a) :=
  (vecOp (finP ℓ δ h0 hmono hβ a)).comp (fstSc _ _) + (vecOp (finN ℓ δ h0 hmono hβ a)).comp (sndSc _ _)

/-- `ζ ↦ (β_{-2} ζ, β_{-2} ζ)` for `a ≠ 0`. -/
def finCo (a : ℂ) : ScOperator (finSc ℓ δ h0 hmono ι a) (pairSc ℓ δ h0 hmono ι) :=
  pairOp (vecOp (extP ℓ δ h0 hmono hβ a)) (vecOp (extN ℓ δ h0 hmono hβ a))

/-- The class on `Z_a` of an `ι`-tuple of functions on `ℝ × S¹`. -/
def finMk (a : ℂ) (m : ℕ) (w : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) : (finSc ℓ δ h0 hmono ι a) m :=
  fun i => qZo ℓ δ h0 hmono (R := glLength a) m (w i)

variable {ℓ δ h0 hmono ι}

theorem finMk_surjective (a : ℂ) (m : ℕ) (ζ : (finSc ℓ δ h0 hmono ι a) m) :
    ∃ w, ζ = finMk ℓ δ h0 hmono ι a m w := by
  choose w hw using fun i => Submodule.mkQ_surjective _ (ζ i)
  exact ⟨w, funext fun i => (hw i).symm⟩

/-- A multiplication by `χ` maps functions vanishing on `I` to functions vanishing on `J`, if `χ = 0` on `J ∖ I`. -/
theorem keeps_mul_of {χ : ℝ → ℝ} (hχ : ∀ n, Mult n χ) {I J : Set ℝ} (h : ∀ s ∈ J, s ∉ I → χ s = 0) :
    Keeps (mulSc ℓ δ h0 hmono hχ) I J :=
  fun _ _ hu => van_mulHL hu _ h

theorem finP_mk (a : ℂ) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    finP ℓ δ h0 hmono hβ a m (qPo ℓ δ h0 hmono m u) =
      qZo ℓ δ h0 hmono m (mulHL _ (m1 hβ (glLength a) (ℓ + m)) u) := by
  have hk : Keeps (mulSc ℓ δ h0 hmono (m1 hβ (glLength a))) (Ioi 0) (Ioo 0 (glLength a)) :=
    keeps_mul_of _ fun s hs hs' => absurd hs.1 hs'
  exact resOp_mk hk _ _ m u

theorem finN_mk (a : ℂ) (m : ℕ) (v : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    finN ℓ δ h0 hmono hβ a m (qNo ℓ δ h0 hmono m v) =
      qZo ℓ δ h0 hmono m (mulHL _ (m2 hβ (glLength a) (ℓ + m)) (shH (glLength a) (glTwist a) v)) := by
  have hk : Keeps ((mulSc ℓ δ h0 hmono (m2 hβ (glLength a))).comp
      (Trans257.tr257_shSc δ h0 hmono ℓ (glLength a, glTwist a))) (Iio 0) (Ioo 0 (glLength a)) :=
    keeps_mul_shift _ _ fun s hs hs' => absurd (show s - glLength a < 0 from sub_neg.2 hs.2) hs'
  exact resOp_mk hk _ _ m v

theorem extP_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ) (w : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    extP ℓ δ h0 hmono hβ a m (qZo ℓ δ h0 hmono m w) =
      qPo ℓ δ h0 hmono m (mulHL _ ((isStep_β2 hβ).mult_shift (glLength a / 2) (ℓ + m)) w) := by
  have hR := lt_half_glLength ha ha'
  have hk : Keeps (mulSc ℓ δ h0 hmono ((isStep_β2 hβ).mult_shift (glLength a / 2))) (Ioo 0 (glLength a)) (Ioi 0) := by
    refine keeps_mul_of _ fun s hs hs' => (isStep_β2 hβ).right (s - glLength a / 2) ?_
    have h1 : glLength a ≤ s := by
      by_contra h
      exact hs' ⟨hs, not_le.1 h⟩
    linarith
  exact resOp_mk hk _ _ m w

theorem extN_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ) (w : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    extN ℓ δ h0 hmono hβ a m (qZo ℓ δ h0 hmono m w) =
      qNo ℓ δ h0 hmono m (mulHL _ ((isStep_β2 hβ).mult_refl (glLength a / 2) (ℓ + m))
        (shH (-glLength a) (-glTwist a) w)) := by
  have hR := lt_half_glLength ha ha'
  have hk : Keeps ((mulSc ℓ δ h0 hmono ((isStep_β2 hβ).mult_refl (glLength a / 2))).comp
      (Trans257.tr257_shSc δ h0 hmono ℓ (-glLength a, -glTwist a))) (Ioo 0 (glLength a)) (Iio 0) := by
    refine keeps_mul_shift _ _ fun s hs hs' => (isStep_β2 hβ).right (-s - glLength a / 2) ?_
    have hs : s < 0 := hs
    have h1 : s + glLength a ≤ 0 := by
      by_contra h
      refine hs' ⟨?_, ?_⟩ <;> simp only [sub_neg_eq_add] <;> linarith
    linarith
  exact resOp_mk hk _ _ m w

/-- **The formula for `⊕̂_a`.** -/
theorem finPlus_mk (a : ℂ) (m : ℕ) (u v : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    finPlus ℓ δ h0 hmono hβ ι a m (pairMk m u v) =
      finMk ℓ δ h0 hmono ι a m fun i => plusRep hβ (glLength a) (glTwist a) (u i) (v i) := by
  funext i
  change finP ℓ δ h0 hmono hβ a m (qPo ℓ δ h0 hmono m (u i)) + finN ℓ δ h0 hmono hβ a m (qNo ℓ δ h0 hmono m (v i)) =
    qZo ℓ δ h0 hmono m (plusRep hβ (glLength a) (glTwist a) (u i) (v i))
  rw [finP_mk, finN_mk, ← map_add]; rfl

/-- **The formula for the coretraction.** -/
theorem finCo_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ)
    (w : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    finCo ℓ δ h0 hmono hβ ι a m (finMk ℓ δ h0 hmono ι a m w) =
      pairMk m (fun i => mulHL _ ((isStep_β2 hβ).mult_shift (glLength a / 2) (ℓ + m)) (w i))
        (fun i => mulHL _ ((isStep_β2 hβ).mult_refl (glLength a / 2) (ℓ + m))
          (shH (-glLength a) (-glTwist a) (w i))) :=
  Prod.ext (funext fun i => extP_mk hβ ha ha' m (w i)) (funext fun i => extN_mk hβ ha ha' m (w i))

theorem finPlus_finCo {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ) (ζ : (finSc ℓ δ h0 hmono ι a) m) :
    finPlus ℓ δ h0 hmono hβ ι a m (finCo ℓ δ h0 hmono hβ ι a m ζ) = ζ := by
  obtain ⟨w, rfl⟩ := finMk_surjective a m ζ
  rw [finCo_mk hβ ha ha', finPlus_mk]
  simp only [plusRep_mul]

theorem finCo_finPlus {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ) (ξ : (pairSc ℓ δ h0 hmono ι) m) :
    finCo ℓ δ h0 hmono hβ ι a m (finPlus ℓ δ h0 hmono hβ ι a m ξ) = gluCut ℓ δ h0 hmono hβ ι a m ξ := by
  obtain ⟨u, v, rfl⟩ := pairMk_surjective m ξ
  rw [finPlus_mk, finCo_mk hβ ha ha', gluCut_mk hβ ha ha']

end Fibre

/-! ## 2. The family of the fibres -/

section Family

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (ι : Type) [Fintype ι]

/-- The two cases `a = 0`, `a ≠ 0`. -/
def gFibOf (a : ℂ) : Decidable (a = 0) → ScBanach
  | isTrue _ => pairSc ℓ δ h0 hmono ι
  | isFalse _ => finSc ℓ δ h0 hmono ι a

/-- `⊕̂_a` in the two cases. -/
def gPlusOf (a : ℂ) : (d : Decidable (a = 0)) → ScOperator (pairSc ℓ δ h0 hmono ι) (gFibOf ℓ δ h0 hmono ι a d)
  | isTrue _ => ScOperator.id _
  | isFalse _ => finPlus ℓ δ h0 hmono hβ ι a

/-- The coretraction in the two cases. -/
def gCoOf (a : ℂ) : (d : Decidable (a = 0)) → ScOperator (gFibOf ℓ δ h0 hmono ι a d) (pairSc ℓ δ h0 hmono ι)
  | isTrue _ => ScOperator.id _
  | isFalse _ => finCo ℓ δ h0 hmono hβ ι a

/-- **The fibre over `a`**, as a scale: see `gFib_zero`, `gFib_ne`. -/
def gFib (a : ℂ) : ScBanach := gFibOf ℓ δ h0 hmono ι a (Classical.dec _)

/-- `⊕̂_a`. -/
def gPlus (a : ℂ) : ScOperator (pairSc ℓ δ h0 hmono ι) (gFib ℓ δ h0 hmono ι a) := gPlusOf ℓ δ h0 hmono hβ ι a _

/-- `𝑓̂_a`. -/
def gCo (a : ℂ) : ScOperator (gFib ℓ δ h0 hmono ι a) (pairSc ℓ δ h0 hmono ι) := gCoOf ℓ δ h0 hmono hβ ι a _

/-- The identification over `a = 0`, in the two cases. -/
def nodeIsoOf : (d : Decidable ((0 : ℂ) = 0)) → ScIso (pairSc ℓ δ h0 hmono ι) (gFibOf ℓ δ h0 hmono ι 0 d)
  | isTrue _ => ScIso.refl _
  | isFalse h => absurd rfl h

/-- The identification over `a ≠ 0`, in the two cases. -/
def cylIsoOf {a : ℂ} (ha : a ≠ 0) : (d : Decidable (a = 0)) → ScIso (finSc ℓ δ h0 hmono ι a) (gFibOf ℓ δ h0 hmono ι a d)
  | isTrue h => absurd h ha
  | isFalse _ => ScIso.refl _

/-- **Over `a = 0` the fibre is the space of pairs** on the two half-cylinders. -/
def nodeIso : ScIso (pairSc ℓ δ h0 hmono ι) (gFib ℓ δ h0 hmono ι 0) := nodeIsoOf ℓ δ h0 hmono ι _

/-- **Over `a ≠ 0` the fibre is `H^ℓ(Z_a, ℝ^ι)`.** -/
def cylIso {a : ℂ} (ha : a ≠ 0) : ScIso (finSc ℓ δ h0 hmono ι a) (gFib ℓ δ h0 hmono ι a) := cylIsoOf ℓ δ h0 hmono ι ha _

/-- As scales, the fibre over `0` is equal to the space of pairs. -/
theorem gFib_zero : gFib ℓ δ h0 hmono ι 0 = pairSc ℓ δ h0 hmono ι := by
  unfold gFib
  cases Classical.dec ((0 : ℂ) = 0) with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

/-- As scales, the fibre over `a ≠ 0` is equal to `H^{ℓ+m}(Z_a, ℝ^ι)`. -/
theorem gFib_ne {a : ℂ} (ha : a ≠ 0) : gFib ℓ δ h0 hmono ι a = finSc ℓ δ h0 hmono ι a := by
  unfold gFib
  cases Classical.dec (a = 0) with
  | isTrue h => exact absurd h ha
  | isFalse _ => rfl

variable {ℓ δ h0 hmono ι}

theorem gPlus_zero (m : ℕ) (ξ : (pairSc ℓ δ h0 hmono ι) m) :
    gPlus ℓ δ h0 hmono hβ ι 0 m ξ = nodeIso ℓ δ h0 hmono ι m ξ := by
  unfold gPlus nodeIso gFib
  cases Classical.dec ((0 : ℂ) = 0) with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem gCo_zero (m : ℕ) (ξ : (pairSc ℓ δ h0 hmono ι) m) :
    gCo ℓ δ h0 hmono hβ ι 0 m (nodeIso ℓ δ h0 hmono ι m ξ) = ξ := by
  unfold gCo nodeIso gFib
  cases Classical.dec ((0 : ℂ) = 0) with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem gPlus_ne {a : ℂ} (ha : a ≠ 0) (m : ℕ) (ξ : (pairSc ℓ δ h0 hmono ι) m) :
    gPlus ℓ δ h0 hmono hβ ι a m ξ = cylIso ℓ δ h0 hmono ι ha m (finPlus ℓ δ h0 hmono hβ ι a m ξ) := by
  unfold gPlus cylIso gFib
  cases Classical.dec (a = 0) with
  | isTrue h => exact absurd h ha
  | isFalse _ => rfl

theorem gCo_ne {a : ℂ} (ha : a ≠ 0) (m : ℕ) (ζ : (finSc ℓ δ h0 hmono ι a) m) :
    gCo ℓ δ h0 hmono hβ ι a m (cylIso ℓ δ h0 hmono ι ha m ζ) = finCo ℓ δ h0 hmono hβ ι a m ζ := by
  unfold gCo cylIso gFib
  cases Classical.dec (a = 0) with
  | isTrue h => exact absurd h ha
  | isFalse _ => rfl

theorem gPlus_gCo {a : ℂ} (ha' : ‖a‖ < stepRad 3) (m : ℕ) (ζ : (gFib ℓ δ h0 hmono ι a) m) :
    gPlus ℓ δ h0 hmono hβ ι a m (gCo ℓ δ h0 hmono hβ ι a m ζ) = ζ := by
  unfold gPlus gCo gFib at *
  revert ζ
  cases Classical.dec (a = 0) with
  | isTrue h => exact fun _ => rfl
  | isFalse h => exact finPlus_finCo hβ h ha' m

theorem gCo_gPlus {a : ℂ} (ha' : ‖a‖ < stepRad 3) (m : ℕ) (ξ : (pairSc ℓ δ h0 hmono ι) m) :
    gCo ℓ δ h0 hmono hβ ι a m (gPlus ℓ δ h0 hmono hβ ι a m ξ) = gluCut ℓ δ h0 hmono hβ ι a m ξ := by
  unfold gPlus gCo gFib
  cases Classical.dec (a = 0) with
  | isTrue h => subst h; exact (gluCut_zero hβ m ξ).symm
  | isFalse h => exact finCo_finPlus hβ h ha' m ξ

end Family

/-! ## 3. The set `X₀` and the maps -/

section Space

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (ι : Type) [Fintype ι]

/-- The family of projections `β_{-2} · ⊕_a = 𝑓̂_a ∘ ⊕̂_a` with its splitting. -/
def gSplit : FamSplit (fun a : glDisc => (gFib ℓ δ h0 hmono ι a) 0) (gluCut ℓ δ h0 hmono hβ ι) where
  plus a := (gPlus ℓ δ h0 hmono hβ ι a 0).toLinearMap
  co a := (gCo ℓ δ h0 hmono hβ ι a 0).toLinearMap
  plus_co a := gPlus_gCo hβ (norm_lt_stepRad a) 0
  co_plus a := gCo_gPlus hβ (norm_lt_stepRad a) 0
  isOpen := Metric.isOpen_ball
  smooth n := (isScFam_gluCut hβ n).mono (ball_quarter_subset (by norm_num))

/-- **The set `X₀^{ℓ,δ}(ℝ^ι)`**, with the quotient topology of `⊕̂`. -/
abbrev X0 : Type := (gSplit ℓ δ h0 hmono hβ ι).Total

/-- The projection `X₀ → 𝔹`. -/
abbrev X0proj : X0 ℓ δ h0 hmono hβ ι → glDisc := (gSplit ℓ δ h0 hmono hβ ι).proj

/-- The point `0 ∈ 𝔹`. -/
def zeroD : glDisc := ⟨0, by simp⟩

variable {ℓ δ h0 hmono ι}

/-- The points `(0, ξ)`, `ξ = (ξ^x, ξ^y)` of class `H^{ℓ,δ₀}`. -/
def X0.node (ξ : (pairSc ℓ δ h0 hmono ι) 0) : X0 ℓ δ h0 hmono hβ ι :=
  (gSplit ℓ δ h0 hmono hβ ι).pt zeroD (nodeIso ℓ δ h0 hmono ι 0 ξ)

/-- The points `(a, ζ)`, `a ≠ 0`, `ζ ∈ H^ℓ(Z_a, ℝ^ι)`. -/
def X0.cyl (a : glDisc) (ha : (a : ℂ) ≠ 0) (ζ : (finSc ℓ δ h0 hmono ι a) 0) : X0 ℓ δ h0 hmono hβ ι :=
  (gSplit ℓ δ h0 hmono hβ ι).pt a (cylIso ℓ δ h0 hmono ι ha 0 ζ)

/-- **`X₀` is the union of the two kinds of points.** -/
theorem X0.cases (e : X0 ℓ δ h0 hmono hβ ι) : (∃ ξ, e = X0.node hβ ξ) ∨ ∃ a ha ζ, e = X0.cyl hβ a ha ζ := by
  obtain ⟨a, ζ, rfl⟩ := FamSplit.exists_pt _ e
  by_cases ha : (a : ℂ) = 0
  · obtain rfl : a = zeroD := Subtype.ext ha
    exact Or.inl ⟨(nodeIso ℓ δ h0 hmono ι 0).symm ζ, congrArg (FamSplit.pt _ zeroD)
      ((nodeIso ℓ δ h0 hmono ι 0).apply_symm_apply ζ).symm⟩
  · exact Or.inr ⟨a, ha, (cylIso ℓ δ h0 hmono ι ha 0).symm ζ, congrArg (FamSplit.pt _ a)
      ((cylIso ℓ δ h0 hmono ι ha 0).apply_symm_apply ζ).symm⟩

@[simp] theorem X0proj_node (ξ : (pairSc ℓ δ h0 hmono ι) 0) : X0proj ℓ δ h0 hmono hβ ι (X0.node hβ ξ) = zeroD := rfl

@[simp] theorem X0proj_cyl (a : glDisc) (ha : (a : ℂ) ≠ 0) (ζ : (finSc ℓ δ h0 hmono ι a) 0) :
    X0proj ℓ δ h0 hmono hβ ι (X0.cyl hβ a ha ζ) = a := rfl

theorem pt_injective (a : glDisc) : Injective ((gSplit ℓ δ h0 hmono hβ ι).pt a) := fun ζ ζ' h => by
  have h1 : (((gSplit ℓ δ h0 hmono hβ ι).fib a).symm ζ) = ((gSplit ℓ δ h0 hmono hβ ι).fib a).symm ζ' := Subtype.ext h
  exact (LinearEquiv.injective _) h1

theorem X0.node_injective : Injective (X0.node (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := ι) hβ) :=
  (pt_injective hβ zeroD).comp (nodeIso ℓ δ h0 hmono ι 0).injective

theorem X0.cyl_injective (a : glDisc) (ha : (a : ℂ) ≠ 0) :
    Injective (X0.cyl (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (ι := ι) hβ a ha) :=
  (pt_injective hβ a).comp (cylIso ℓ δ h0 hmono ι ha 0).injective

/-- The fibre over `0` is the vector space `H^{ℓ,δ₀}(D, ℝ^ι)`. -/
def X0.nodeFib : (pairSc ℓ δ h0 hmono ι) 0 ≃ₗ[ℝ] X0proj ℓ δ h0 hmono hβ ι ⁻¹' {zeroD} :=
  (nodeIso ℓ δ h0 hmono ι 0).toLinearEquiv.trans ((gSplit ℓ δ h0 hmono hβ ι).fib zeroD).symm

@[simp] theorem X0.coe_nodeFib (ξ : (pairSc ℓ δ h0 hmono ι) 0) :
    (X0.nodeFib hβ ξ : X0 ℓ δ h0 hmono hβ ι) = X0.node hβ ξ := rfl

/-- The fibre over `a ≠ 0` is the vector space `H^ℓ(Z_a, ℝ^ι)`. -/
def X0.cylFib (a : glDisc) (ha : (a : ℂ) ≠ 0) :
    (finSc ℓ δ h0 hmono ι a) 0 ≃ₗ[ℝ] X0proj ℓ δ h0 hmono hβ ι ⁻¹' {a} :=
  (cylIso ℓ δ h0 hmono ι ha 0).toLinearEquiv.trans ((gSplit ℓ δ h0 hmono hβ ι).fib a).symm

@[simp] theorem X0.coe_cylFib (a : glDisc) (ha : (a : ℂ) ≠ 0) (ζ : (finSc ℓ δ h0 hmono ι a) 0) :
    (X0.cylFib hβ a ha ζ : X0 ℓ δ h0 hmono hβ ι) = X0.cyl hβ a ha ζ := rfl

/-- **The map `⊕̂ : 𝔹 × H^{ℓ,δ₀}(D, ℝ^ι) → X₀`.** -/
def hatPlus : TrivTot glDisc (pairSc ℓ δ h0 hmono ι) → X0 ℓ δ h0 hmono hβ ι := (gSplit ℓ δ h0 hmono hβ ι).plusMap

/-- **The coretraction `𝑓̂ : X₀ → 𝔹 × H^{ℓ,δ₀}(D, ℝ^ι)`.** -/
def hatCo : X0 ℓ δ h0 hmono hβ ι → TrivTot glDisc (pairSc ℓ δ h0 hmono ι) := (gSplit ℓ δ h0 hmono hβ ι).coMap

/-- `⊕̂(0, ξ) = ξ`. -/
theorem hatPlus_zero (ξ : (pairSc ℓ δ h0 hmono ι) 0) : hatPlus hβ (zeroD, ξ) = X0.node hβ ξ :=
  congrArg (FamSplit.pt _ zeroD) (gPlus_zero hβ 0 ξ)

/-- **For `a ≠ 0`**, `⊕̂_a(u, v) = β(s - R/2) u(s, t) + (1 - β(s - R/2)) v(s - R, t - ϑ)` (`plusRep`) on `Z_a`. -/
theorem hatPlus_cyl (a : glDisc) (ha : (a : ℂ) ≠ 0) (u v : ι → H (ℓ + 0) (δ_nonneg δ h0 hmono 0)) :
    hatPlus hβ (a, pairMk 0 u v) = X0.cyl hβ a ha
      (finMk ℓ δ h0 hmono ι a 0 fun i => plusRep hβ (glLength a) (glTwist a) (u i) (v i)) :=
  congrArg (FamSplit.pt _ a) ((gPlus_ne hβ ha 0 _).trans (congrArg _ (finPlus_mk hβ a 0 u v)))

/-- `𝑓̂(0, ξ) = (0, ξ)`. -/
theorem hatCo_node (ξ : (pairSc ℓ δ h0 hmono ι) 0) : hatCo hβ (X0.node hβ ξ) = (zeroD, ξ) :=
  congrArg (Prod.mk zeroD) (gCo_zero hβ 0 ξ)

/-- **For `a ≠ 0`**, `𝑓̂(a, ζ) = (a, β(s - R/2 - 2) ζ(s, t), β(-s' - R/2 - 2) ζ(s' + R, t' + ϑ))`. -/
theorem hatCo_cyl (a : glDisc) (ha : (a : ℂ) ≠ 0) (w : ι → H (ℓ + 0) (δ_nonneg δ h0 hmono 0)) :
    hatCo hβ (X0.cyl hβ a ha (finMk ℓ δ h0 hmono ι a 0 w)) = (a, pairMk 0
      (fun i => mulHL _ ((isStep_β2 hβ).mult_shift (glLength a / 2) (ℓ + 0)) (w i))
      (fun i => mulHL _ ((isStep_β2 hβ).mult_refl (glLength a / 2) (ℓ + 0))
        (shH (-glLength a) (-glTwist a) (w i)))) :=
  congrArg (Prod.mk a) ((gCo_ne hβ ha 0 _).trans (finCo_mk hβ ha (norm_lt_stepRad a) 0 w))

/-- **`⊕̂ ∘ 𝑓̂ = id`.** -/
theorem hatPlus_hatCo (e : X0 ℓ δ h0 hmono hβ ι) : hatPlus hβ (hatCo hβ e) = e := FamSplit.plusMap_coMap _ e

/-- `𝑓̂ ∘ ⊕̂ (a, ξ) = (a, β_{-2} · ⊕_a ξ)`. -/
theorem hatCo_hatPlus (a : glDisc) (ξ : (pairSc ℓ δ h0 hmono ι) 0) :
    hatCo hβ (hatPlus hβ (a, ξ)) = (a, gluCut ℓ δ h0 hmono hβ ι a 0 ξ) := FamSplit.coMap_plusMap _ _

/-! ## 4. The strong bundle -/

variable (ℓ δ h0 hmono ι)

/-- The base `𝔹`, as an M-polyfold. -/
abbrev discPolyfold : MPolyfold glDisc := openBase Metric.isOpen_ball zeroD

/-- The trivial strong bundle `𝔹 ◁ F`, `F_m = H^{ℓ+m,δ_m}(D, ℝ^ι)`. -/
abbrev discTriv : StrongBundle discPolyfold (trivProj glDisc (pairSc ℓ δ h0 hmono ι)) :=
  trivB Metric.isOpen_ball zeroD (pairSc ℓ δ h0 hmono ι)

/-- The quotient topology on `X₀` is metrizable. -/
theorem metrizable_X0 : TopologicalSpace.MetrizableSpace (X0 ℓ δ h0 hmono hβ ι) := inferInstance

/-- **`⊕̂` is an SB-imprinting** (Notes I, Definition 5.8) over the identity of `𝔹`. -/
theorem isSBImprinting_hatPlus : IsSBImprinting (discTriv ℓ δ h0 hmono ι) (X0proj ℓ δ h0 hmono hβ ι)
    (id : glDisc → glDisc) (hatPlus hβ) := (gSplit ℓ δ h0 hmono hβ ι).isSBImprinting zeroD

/-- **The strong bundle `X₀^{ℓ,δ}(ℝ^ι) → 𝔹`** (Notes II, Theorems 2.12 and 2.14; Notes I, Theorem 5.9). -/
def X0bundle : StrongBundle discPolyfold (X0proj ℓ δ h0 hmono hβ ι) := (gSplit ℓ δ h0 hmono hβ ι).bundle zeroD

/-- The structure is imprinted by `⊕̂`; see `IsSBImprintedStructure.isStrongBundleMapOn_iff` and
`IsSBImprintedStructure.isStrongBundleMapOn_into_iff` for the maps from and to `X₀`. -/
theorem isSBImprintedStructure_X0 : IsSBImprintedStructure (discTriv ℓ δ h0 hmono ι) (id : glDisc → glDisc)
    (hatPlus hβ) (X0bundle ℓ δ h0 hmono hβ ι) := (gSplit ℓ δ h0 hmono hβ ι).isSBImprintedStructure zeroD

theorem X0bundle_unique {B' : StrongBundle discPolyfold (X0proj ℓ δ h0 hmono hβ ι)}
    (h : IsSBImprintedStructure (discTriv ℓ δ h0 hmono ι) (id : glDisc → glDisc) (hatPlus hβ) B') :
    (X0bundle ℓ δ h0 hmono hβ ι).atlas.Equiv B'.atlas := (gSplit ℓ δ h0 hmono hβ ι).bundle_unique zeroD h

/-- `⊕̂` is a strong bundle map. -/
theorem isStrongBundleMapOn_hatPlus : IsStrongBundleMapOn (discTriv ℓ δ h0 hmono ι) (X0bundle ℓ δ h0 hmono hβ ι)
    (id : glDisc → glDisc) (hatPlus hβ) univ := (gSplit ℓ δ h0 hmono hβ ι).isStrongBundleMapOn_plus zeroD

/-- **`𝑓̂` is a strong bundle map over all of `𝔹`**: a global coretraction. -/
theorem isStrongBundleMapOn_hatCo : IsStrongBundleMapOn (X0bundle ℓ δ h0 hmono hβ ι) (discTriv ℓ δ h0 hmono ι)
    (id : glDisc → glDisc) (hatCo hβ) univ := (gSplit ℓ δ h0 hmono hβ ι).isStrongBundleMapOn_co zeroD

/-! ## 5. The two filtrations -/

variable {ℓ δ h0 hmono ι}

/-- `𝑓̂_a` detects the levels. -/
theorem gCo_mem_range_iff (a : glDisc) (m : ℕ) (ζ : (gFib ℓ δ h0 hmono ι a) 0) :
    gCo ℓ δ h0 hmono hβ ι a 0 ζ ∈ range ((pairSc ℓ δ h0 hmono ι).toBase m) ↔
      ζ ∈ range ((gFib ℓ δ h0 hmono ι a).toBase m) := by
  constructor
  · rintro ⟨ξ, h⟩
    refine ⟨gPlus ℓ δ h0 hmono hβ ι a m ξ, ?_⟩
    rw [ScOperator.toBase_comm, h, gPlus_gCo hβ (norm_lt_stepRad a)]
  · rintro ⟨η, rfl⟩
    exact ⟨gCo ℓ δ h0 hmono hβ ι a m η, ScOperator.toBase_comm _ m η⟩

theorem iso_mem_range_iff {X Y : ScBanach} (T : ScIso X Y) (m : ℕ) (x : X 0) :
    T 0 x ∈ range (Y.toBase m) ↔ x ∈ range (X.toBase m) := by
  constructor
  · rintro ⟨y, h⟩
    refine ⟨(T m).symm y, (T 0).injective ?_⟩
    rw [← T.toBase_comm, (T m).apply_symm_apply, h]
  · rintro ⟨y, rfl⟩
    exact ⟨T m y, T.toBase_comm m y⟩

/-- **The filtration `i = 0` over `a = 0`**: `(0, ξ)` is on level `m` if and only if `ξ` is of class `(ℓ + m, δ_m)`. -/
theorem mem_level_zero_node (m : ℕ) (ξ : (pairSc ℓ δ h0 hmono ι) 0) :
    X0.node hβ ξ ∈ (X0bundle ℓ δ h0 hmono hβ ι).toMPolyfold0.levelSet m ↔
      ξ ∈ range ((pairSc ℓ δ h0 hmono ι).toBase m) :=
  (FamSplit.mem_levelSet_zero_iff _ _ m _).trans ((gCo_mem_range_iff hβ zeroD m _).trans (iso_mem_range_iff _ m ξ))

/-- **The filtration `i = 0` over `a ≠ 0`**: `(a, ζ)` is on level `m` if and only if `ζ ∈ H^{ℓ+m}(Z_a, ℝ^ι)`. -/
theorem mem_level_zero_cyl (m : ℕ) (a : glDisc) (ha : (a : ℂ) ≠ 0) (ζ : (finSc ℓ δ h0 hmono ι a) 0) :
    X0.cyl hβ a ha ζ ∈ (X0bundle ℓ δ h0 hmono hβ ι).toMPolyfold0.levelSet m ↔
      ζ ∈ range ((finSc ℓ δ h0 hmono ι a).toBase m) :=
  (FamSplit.mem_levelSet_zero_iff _ _ m _).trans ((gCo_mem_range_iff hβ a m _).trans (iso_mem_range_iff _ m ζ))

/-- **The filtration `i = 1` over `a = 0`**: level `m` is the class `(ℓ + m + 1, δ_{m+1})`. -/
theorem mem_level_one_node (m : ℕ) (e : (X0bundle ℓ δ h0 hmono hβ ι).One) (ξ : (pairSc ℓ δ h0 hmono ι) 0)
    (h : (X0bundle ℓ δ h0 hmono hβ ι).oneVal e = X0.node hβ ξ) :
    e ∈ (X0bundle ℓ δ h0 hmono hβ ι).toMPolyfold1.levelSet m ↔
      ξ ∈ range ((pairSc ℓ δ h0 hmono ι).toBase (m + 1)) := by
  refine (FamSplit.mem_levelSet_one_iff _ _ m e).trans ?_
  erw [h]
  exact (gCo_mem_range_iff hβ zeroD (m + 1) _).trans (iso_mem_range_iff _ (m + 1) ξ)

/-- **The filtration `i = 1` over `a ≠ 0`**: level `m` is `H^{ℓ+m+1}(Z_a, ℝ^ι)`. -/
theorem mem_level_one_cyl (m : ℕ) (e : (X0bundle ℓ δ h0 hmono hβ ι).One) (a : glDisc) (ha : (a : ℂ) ≠ 0)
    (ζ : (finSc ℓ δ h0 hmono ι a) 0) (h : (X0bundle ℓ δ h0 hmono hβ ι).oneVal e = X0.cyl hβ a ha ζ) :
    e ∈ (X0bundle ℓ δ h0 hmono hβ ι).toMPolyfold1.levelSet m ↔
      ζ ∈ range ((finSc ℓ δ h0 hmono ι a).toBase (m + 1)) := by
  refine (FamSplit.mem_levelSet_one_iff _ _ m e).trans ?_
  erw [h]
  exact (gCo_mem_range_iff hβ a (m + 1) _).trans (iso_mem_range_iff _ (m + 1) ζ)

end Space

/-- The data exist: `ℓ = 2`, `δ_m = m + 1`, a cut-off, and values in `ℂ = ℝ²`; over `a ≠ 0` and over `a = 0` there are points. -/
example : ∃ (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) (β : ℝ → ℝ) (hβ : IsCutoff β),
    Nonempty (StrongBundle discPolyfold (X0proj 2 δ h0.le hmono hβ (Fin 2))) ∧
      ∀ a : glDisc, ∃ e : X0 2 δ h0.le hmono hβ (Fin 2), X0proj 2 δ h0.le hmono hβ (Fin 2) e = a := by
  refine ⟨fun m => m + 1, by norm_num, fun a b h => ?_, stdCutoff, isCutoff_stdCutoff, ⟨X0bundle _ _ _ _ _ _⟩, fun a =>
    ⟨FamSplit.pt _ a 0, rfl⟩⟩
  have : (a : ℝ) < b := by exact_mod_cast h
  simp only
  linarith

end SFT
