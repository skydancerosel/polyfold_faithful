import Polyfold.Chapter6.UnitIntervalSections
import Polyfold.Chapter6.PathCategoryInterval
import Polyfold.Chapter12.OrientationGeneralizedIsoExample
import Polyfold.Chapter3.NonVacuity

/-!
Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*
(Memoirs AMS 248, 2017), Appendix 5.10.3, p. 182: **Lemma 5.20** for an arbitrary sc-smooth path.

# Lemma 5.20 along any sc-smooth path

## The text

> Lemma 5.20. There exists for the strong bundle `E → [0, 1] × X` an sc⁺-section `s = s(t, x)`
> which satisfies `s(t, φ(t)) = f(φ(t))` for `t ∈ [0, 1]`.
>
> The solution set, consisting of all `(t, x) ∈ [0, 1] × X` solving the equation
> `f(x) − s(t, x) = 0`, contains the graph of `φ`.

Here `E → [0, 1] × X` is the pull-back of `E → X` by the projection, `φ : [0, 1] → X` is an
sc-smooth path, and `X` admits sc-smooth partitions of unity ("a partition of unity argument").

## What is formalized

`GWMemoir.memoir_lemma_5_20` (`OrientationHomotopy.lean`) is the case of a path in the domain of
one strong bundle chart (the book's Proposition 6.6.3 (3), `proposition_6_6_3_three_interval`).
Here the path is arbitrary:

* `app520_clampFun`, `app520_clamp`: for `t₀ ∈ [0, 1]` and `r > 0` a `C^∞` map
  `ρ : [0, 1] → [0, 1]` with `ρ(t) = t` for `|t − t₀| ≤ r` and `|ρ(t) − t₀| < 2r` everywhere
  (`ρ(t) = t₀ + w(t)(t − t₀)`, `w` a smooth cut-off).
* `app520_local`: if `φ` maps the `2r`-ball about `t₀` into the domain of one chart, the
  single-chart result for the reparametrized path `φ ∘ ρ` gives an sc⁺-section `S` with
  `(f + S)(t, φ(t)) = 0` for `|t − t₀| ≤ r`.
* `app520_isZeroAt_glue`, `app520_step`: two such sections are glued by a partition of unity
  `(1 − a(t)) + a(t) = 1` in `t` alone (`IsScPlusSection.smul_left`, `IsScPlusSection.add`).
* `app520_exists_add_eq_zero`: by a Lebesgue number of the cover of `[0, 1]` by the preimages of
  the chart domains, and induction over `[0, 1]` in steps of a fixed length, an sc⁺-section `S`
  with `(f + S)(t, φ(t)) = 0` for **every** `t ∈ [0, 1]` (the sign of `sectionAdd`).
* **`GWMemoir.App520.memoir_lemma_5_20`** (the memoir's sign): `s = −S` is an sc⁺-section with
  `s(t, φ(t)) = f(φ(t))` for every `t` and the graph of `φ` lies in the solution set of
  `f(x) − s(t, x) = 0`.

## Readings

* "sc-smooth partitions of unity" is read as `PX.AdmitsBumpFunctions`, as in
  `OrientationHomotopy.lean`; only the cut-offs in `t` and the bump functions of the single-chart
  result are used.
* The memoir takes `f` sc-Fredholm and `X` without boundary; the proof uses only that `f` is an
  sc-smooth section, and no hypothesis on the boundary of `X`.
* The paracompactness of `[0, 1] × X` and of the pull-back bundle, asked as instances by the
  single-chart result, holds (`MPolyfold.paracompactSpace_prod`, `paracompactSpace_pullbackSpace`)
  and is discharged in the statement.
* The memoir's `f − s` is `f + (−1)·s` in the fibres (`sectionAdd`, `sectionSmul`).
-/

open Set Filter Topology Function Metric
open scoped ContDiff
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle

noncomputable section

namespace GWMemoir.App520

universe u v

local notation "κ" => Real.smoothTransition

/-! ### A smooth clamp of `[0, 1]` about `t₀` -/

/-- The cut-off `w(t) = κ((t − t₀ + 2r)/r)·κ((t₀ + 2r − t)/r)`: `1` for `|t − t₀| ≤ r`, `0` for
`|t − t₀| ≥ 2r`. -/
def app520_cut (t₀ r t : ℝ) : ℝ := κ ((t - t₀ + 2 * r) / r) * κ ((t₀ + 2 * r - t) / r)

/-- `ρ(t) = t₀ + w(t)(t − t₀)`. -/
def app520_clampFun (t₀ r t : ℝ) : ℝ := t₀ + app520_cut t₀ r t * (t - t₀)

lemma app520_contDiff_cut (t₀ r : ℝ) : ContDiff ℝ ∞ (app520_cut t₀ r) := by
  unfold app520_cut
  refine ((Real.smoothTransition.contDiff (n := ⊤)).comp ?_).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp ?_)
  · exact ((contDiff_id.sub contDiff_const).add contDiff_const).div_const _
  · exact (contDiff_const.sub contDiff_id).div_const _

lemma app520_contDiff_clampFun (t₀ r : ℝ) : ContDiff ℝ ∞ (app520_clampFun t₀ r) :=
  contDiff_const.add ((app520_contDiff_cut t₀ r).mul (contDiff_id.sub contDiff_const))

lemma app520_cut_nonneg (t₀ r t : ℝ) : 0 ≤ app520_cut t₀ r t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma app520_cut_le_one (t₀ r t : ℝ) : app520_cut t₀ r t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

lemma app520_cut_eq_one {t₀ r t : ℝ} (hr : 0 < r) (ht : |t - t₀| ≤ r) : app520_cut t₀ r t = 1 := by
  have h := abs_le.1 ht
  unfold app520_cut
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ hr]; linarith
  · rw [le_div_iff₀ hr]; linarith

lemma app520_abs_lt_of_cut_ne_zero {t₀ r t : ℝ} (hr : 0 < r) (h : app520_cut t₀ r t ≠ 0) :
    |t - t₀| < 2 * r := by
  rw [abs_lt]
  constructor
  · by_contra h'
    refine h ?_
    unfold app520_cut
    rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    rw [div_nonpos_iff]; right; constructor <;> linarith
  · by_contra h'
    refine h ?_
    unfold app520_cut
    rw [Real.smoothTransition.zero_of_nonpos (x := (t₀ + 2 * r - t) / r), mul_zero]
    rw [div_nonpos_iff]; right; constructor <;> linarith

lemma app520_clampFun_eq {t₀ r t : ℝ} (hr : 0 < r) (ht : |t - t₀| ≤ r) :
    app520_clampFun t₀ r t = t := by
  rw [app520_clampFun, app520_cut_eq_one hr ht]; ring

lemma app520_abs_clampFun_lt {t₀ r : ℝ} (hr : 0 < r) (t : ℝ) :
    |app520_clampFun t₀ r t - t₀| < 2 * r := by
  have hw0 := app520_cut_nonneg t₀ r t
  have hw1 := app520_cut_le_one t₀ r t
  rw [app520_clampFun, add_sub_cancel_left, abs_mul, abs_of_nonneg hw0]
  by_cases h : app520_cut t₀ r t = 0
  · rw [h, zero_mul]; linarith
  · calc app520_cut t₀ r t * |t - t₀| ≤ 1 * |t - t₀| :=
          mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
      _ < 2 * r := by rw [one_mul]; exact app520_abs_lt_of_cut_ne_zero hr h

lemma app520_clampFun_mem {t₀ r : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (t : unitInterval) :
    app520_clampFun t₀ r t ∈ Icc (0 : ℝ) 1 := by
  have hw0 := app520_cut_nonneg t₀ r t
  have hw1 := app520_cut_le_one t₀ r t
  have h0 := t.2.1
  have h1 := t.2.2
  have e : app520_clampFun t₀ r t = (1 - app520_cut t₀ r t) * t₀ + app520_cut t₀ r t * t := by
    rw [app520_clampFun]; ring
  rw [e]
  constructor
  · have := ht₀.1; positivity
  · nlinarith [ht₀.2, mul_le_mul_of_nonneg_left h1 hw0,
      mul_le_mul_of_nonneg_left ht₀.2 (sub_nonneg.2 hw1)]

/-- **The clamp `ρ : [0, 1] → [0, 1]`** about `t₀ ∈ [0, 1]`. -/
def app520_clamp (t₀ : unitInterval) (r : ℝ) (t : unitInterval) : unitInterval :=
  ⟨app520_clampFun t₀ r t, app520_clampFun_mem t₀.2 t⟩

theorem app520_isScSmoothMap_clamp (t₀ : unitInterval) (r : ℝ) :
    unitIntervalPolyfold.IsScSmoothMap unitIntervalPolyfold (app520_clamp t₀ r) :=
  isScSmoothMap_interval_of_contDiff (app520_contDiff_clampFun t₀ r) fun t =>
    app520_clampFun_mem t₀.2 t

/-! ### Gluing zeros with a partition of unity -/

section Glue

variable {Z : Type*} {W : Type*} {π : W → Z} [∀ z, AddCommGroup (π ⁻¹' {z})]
  [∀ z, Module ℝ (π ⁻¹' {z})]

omit [∀ z, Module ℝ (π ⁻¹' {z})] in
lemma app520_isZeroAt_iff {G : Z → W} (hG : IsSection π G) (z : Z) :
    IsZeroAt π G z ↔ (⟨G z, hG z⟩ : π ⁻¹' {z}) = 0 := by
  unfold IsZeroAt fiberZero
  rw [Subtype.ext_iff]

/-- **Zeros glue under a partition of unity**: if `a + b = 1` at `z`, `F + S₁` vanishes at `z` when
`a(z) ≠ 0` and `F + S₂` vanishes at `z` when `b(z) ≠ 0`, then `F + (a·S₁ + b·S₂)` vanishes at
`z`. -/
lemma app520_isZeroAt_glue {F S₁ S₂ : Z → W} (hF : IsSection π F) (h₁ : IsSection π S₁)
    (h₂ : IsSection π S₂) {a b : Z → ℝ} {z : Z} (hab : a z + b z = 1)
    (hz₁ : a z ≠ 0 → IsZeroAt π (sectionAdd π F S₁) z)
    (hz₂ : b z ≠ 0 → IsZeroAt π (sectionAdd π F S₂) z) :
    IsZeroAt π (sectionAdd π F (sectionAdd π (sectionSmul π a S₁) (sectionSmul π b S₂))) z := by
  have hs₁ := h₁.sectionSmul (f := a)
  have hs₂ := h₂.sectionSmul (f := b)
  have hT := hs₁.sectionAdd hs₂
  rw [app520_isZeroAt_iff (hF.sectionAdd hT)]
  have e1 : (⟨sectionSmul π a S₁ z, hs₁ z⟩ : π ⁻¹' {z}) = a z • ⟨S₁ z, h₁ z⟩ :=
    Subtype.ext (sectionSmul_apply h₁ z)
  have e2 : (⟨sectionSmul π b S₂ z, hs₂ z⟩ : π ⁻¹' {z}) = b z • ⟨S₂ z, h₂ z⟩ :=
    Subtype.ext (sectionSmul_apply h₂ z)
  have eT : (⟨sectionAdd π (sectionSmul π a S₁) (sectionSmul π b S₂) z, hT z⟩ : π ⁻¹' {z}) =
      a z • ⟨S₁ z, h₁ z⟩ + b z • ⟨S₂ z, h₂ z⟩ := by
    rw [← e1, ← e2]; exact Subtype.ext (sectionAdd_apply hs₁ hs₂ z)
  have e : (⟨sectionAdd π F (sectionAdd π (sectionSmul π a S₁) (sectionSmul π b S₂)) z,
      (hF.sectionAdd hT) z⟩ : π ⁻¹' {z}) =
      ⟨F z, hF z⟩ + (a z • ⟨S₁ z, h₁ z⟩ + b z • ⟨S₂ z, h₂ z⟩) := by
    rw [← eT]; exact Subtype.ext (sectionAdd_apply hF hT z)
  rw [e]
  have e₁ : a z • ((⟨F z, hF z⟩ : π ⁻¹' {z}) + ⟨S₁ z, h₁ z⟩) = 0 := by
    rcases eq_or_ne (a z) 0 with h | h
    · rw [h, zero_smul]
    · have := (app520_isZeroAt_iff (hF.sectionAdd h₁) z).1 (hz₁ h)
      have e' : (⟨sectionAdd π F S₁ z, (hF.sectionAdd h₁) z⟩ : π ⁻¹' {z}) =
          ⟨F z, hF z⟩ + ⟨S₁ z, h₁ z⟩ := Subtype.ext (sectionAdd_apply hF h₁ z)
      rw [← e', this, smul_zero]
  have e₂ : b z • ((⟨F z, hF z⟩ : π ⁻¹' {z}) + ⟨S₂ z, h₂ z⟩) = 0 := by
    rcases eq_or_ne (b z) 0 with h | h
    · rw [h, zero_smul]
    · have := (app520_isZeroAt_iff (hF.sectionAdd h₂) z).1 (hz₂ h)
      have e' : (⟨sectionAdd π F S₂ z, (hF.sectionAdd h₂) z⟩ : π ⁻¹' {z}) =
          ⟨F z, hF z⟩ + ⟨S₂ z, h₂ z⟩ := Subtype.ext (sectionAdd_apply hF h₂ z)
      rw [← e', this, smul_zero]
  calc (⟨F z, hF z⟩ : π ⁻¹' {z}) + (a z • ⟨S₁ z, h₁ z⟩ + b z • ⟨S₂ z, h₂ z⟩)
      = (a z + b z) • (⟨F z, hF z⟩ : π ⁻¹' {z}) + (a z • ⟨S₁ z, h₁ z⟩ + b z • ⟨S₂ z, h₂ z⟩) := by
        rw [hab, one_smul]
    _ = a z • ((⟨F z, hF z⟩ : π ⁻¹' {z}) + ⟨S₁ z, h₁ z⟩) +
          b z • ((⟨F z, hF z⟩ : π ⁻¹' {z}) + ⟨S₂ z, h₂ z⟩) := by
        rw [add_smul, smul_add, smul_add]; abel
    _ = 0 := by rw [e₁, e₂, add_zero]

omit [∀ z, Module ℝ (π ⁻¹' {z})] in
lemma app520_add_mk {F S : Z → W} (hF : IsSection π F) (hS : IsSection π S) (z : Z) :
    (⟨sectionAdd π F S z, (hF.sectionAdd hS) z⟩ : π ⁻¹' {z}) = ⟨F z, hF z⟩ + ⟨S z, hS z⟩ :=
  Subtype.ext (sectionAdd_apply hF hS z)

lemma app520_smul_mk {S : Z → W} (hS : IsSection π S) (a : Z → ℝ) (z : Z) :
    (⟨sectionSmul π a S z, hS.sectionSmul z⟩ : π ⁻¹' {z}) = a z • ⟨S z, hS z⟩ :=
  Subtype.ext (sectionSmul_apply hS z)

/-- If `F + S` vanishes at `z`, then `(−1)·S = F` at `z`. -/
lemma app520_neg_eq_of_isZeroAt {F S : Z → W} (hF : IsSection π F) (hS : IsSection π S) {z : Z}
    (h : IsZeroAt π (sectionAdd π F S) z) : sectionSmul π (fun _ => (-1 : ℝ)) S z = F z := by
  have h0 := (app520_isZeroAt_iff (hF.sectionAdd hS) z).1 h
  rw [app520_add_mk hF hS, add_eq_zero_iff_eq_neg] at h0
  have e := app520_smul_mk hS (fun _ => (-1 : ℝ)) z
  rw [neg_one_smul, ← h0] at e
  exact congrArg Subtype.val e

/-- If `s = F` at `z`, then `F − s = F + (−1)·s` vanishes at `z`. -/
lemma app520_isZeroAt_sub {F s : Z → W} (hF : IsSection π F) (hs : IsSection π s) {z : Z}
    (h : s z = F z) : IsZeroAt π (sectionAdd π F (sectionSmul π (fun _ => (-1 : ℝ)) s)) z := by
  rw [app520_isZeroAt_iff (hF.sectionAdd hs.sectionSmul), app520_add_mk hF hs.sectionSmul,
    app520_smul_mk hs]
  have e : (⟨s z, hs z⟩ : π ⁻¹' {z}) = ⟨F z, hF z⟩ := Subtype.ext h
  rw [e, neg_one_smul, add_neg_cancel]

end Glue

/-! ### Local sections and the induction over `[0, 1]` -/

section Sections

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

variable [ParacompactSpace (unitInterval × X)]
  [ParacompactSpace (pullbackSpace P (Prod.snd : unitInterval × X → X))]

/-- The lift `(t, x) ↦ f(x)` of `f` to the pull-back `pr₂*E` over `[0, 1] × X`. -/
abbrev app520_lift (hf : B.IsScSmoothSection f) :
    unitInterval × X → pullbackSpace P (Prod.snd : unitInterval × X → X) :=
  pullbackLift Prod.snd (f ∘ Prod.snd) fun z => hf.1 z.2

/-- The property "`(f + S)(t, φ(t)) = 0` for `t ∈ T`". -/
def app520_ZeroAlong (hf : B.IsScSmoothSection f) (φ : unitInterval → X)
    (S : unitInterval × X → pullbackSpace P (Prod.snd : unitInterval × X → X))
    (T : Set unitInterval) : Prop :=
  ∀ t ∈ T, IsZeroAt (pullbackProj P Prod.snd)
    (sectionAdd (pullbackProj P Prod.snd) (app520_lift hf) S) (t, φ t)

/-- **The local step**: if `φ` maps the `2r`-ball about `t₀` into the domain of the chart `c`, the
single-chart result (`proposition_6_6_3_three_interval`) for the reparametrized path `φ ∘ ρ`
(`ρ = app520_clamp t₀ r`, which stays in the `2r`-ball and is the identity on the `r`-ball) gives an
sc⁺-section `S` with `(f + S)(t, φ(t)) = 0` for `|t − t₀| ≤ r`. -/
theorem app520_local (hbump : PX.AdmitsBumpFunctions) (hf : B.IsScSmoothSection f)
    {φ : unitInterval → X} (hφ : unitIntervalPolyfold.IsScSmoothMap PX φ)
    {c : StrongBundleChart PX P} (hc : c ∈ B.atlas.charts) (t₀ : unitInterval) {r : ℝ}
    (hr : 0 < r) (hball : ∀ t : unitInterval, |(t : ℝ) - t₀| < 2 * r → φ t ∈ c.φ.source) :
    ∃ S : unitInterval × X → pullbackSpace P (Prod.snd : unitInterval × X → X),
      (B.pullback (MPolyfold.isScSmoothMap_snd unitIntervalPolyfold PX)).IsScPlusSection S ∧
      app520_ZeroAlong hf φ S {t | |(t : ℝ) - t₀| ≤ r} := by
  set ρ := app520_clamp t₀ r with hρ
  have hψ : unitIntervalPolyfold.IsScSmoothMap PX (φ ∘ ρ) := hφ.comp (app520_isScSmoothMap_clamp t₀ r)
  have hψc : ∀ u, (φ ∘ ρ) u ∈ c.φ.source := fun u => hball _ (app520_abs_clampFun_lt hr u)
  obtain ⟨-, S, -, -, -, hS, -, hz⟩ := proposition_6_6_3_three_interval hbump hf hc hψ hψc
  refine ⟨S, hS, fun t ht => ?_⟩
  have hρt : ρ t = t := Subtype.ext (app520_clampFun_eq hr ht)
  have := hz t
  rwa [Function.comp_apply, hρt] at this

/-- `t ↦ κ((t − T + h)/h)` is sc-smooth on `[0, 1]`. -/
lemma app520_isScSmoothMap_step (T h : ℝ) :
    unitIntervalPolyfold.IsScSmoothMap realPolyfold fun t : unitInterval => κ ((t - T + h) / h) :=
  (isScSmoothMap_rn_real_of_contDiff (g := fun v : Fin 1 → ℝ => κ ((v 0 - T + h) / h))
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_apply ℝ ℝ (0 : Fin 1)).sub contDiff_const).add contDiff_const |>.div_const _))).comp
    isScSmoothMap_unitInterval_val

/-- **The induction step**: from an sc⁺-section working for `t ≤ T` and the local sections, an
sc⁺-section working for `t ≤ T + h`, when every `t₀ ∈ [0, 1]` has a section working on
`|t − t₀| ≤ r` and `h ≤ r`.  The two are glued by `1 − a(t)`, `a(t) = κ((t − T + h)/h)`. -/
theorem app520_step (hf : B.IsScSmoothSection f) {φ : unitInterval → X} {r h : ℝ} (hh : 0 < h)
    (hhr : h ≤ r)
    (hloc : ∀ t₀ : unitInterval, ∃ S : unitInterval × X → pullbackSpace P (Prod.snd : unitInterval × X → X),
      (B.pullback (MPolyfold.isScSmoothMap_snd unitIntervalPolyfold PX)).IsScPlusSection S ∧
      app520_ZeroAlong hf φ S {t | |(t : ℝ) - t₀| ≤ r})
    {T : ℝ} {S₁ : unitInterval × X → pullbackSpace P (Prod.snd : unitInterval × X → X)}
    (hS₁ : (B.pullback (MPolyfold.isScSmoothMap_snd unitIntervalPolyfold PX)).IsScPlusSection S₁)
    (hz₁ : app520_ZeroAlong hf φ S₁ {t | (t : ℝ) ≤ T}) :
    ∃ S : unitInterval × X → pullbackSpace P (Prod.snd : unitInterval × X → X),
      (B.pullback (MPolyfold.isScSmoothMap_snd unitIntervalPolyfold PX)).IsScPlusSection S ∧
      app520_ZeroAlong hf φ S {t | (t : ℝ) ≤ T + h} := by
  set t₀ : unitInterval := projIcc 0 1 zero_le_one T with ht₀
  obtain ⟨S₂, hS₂, hz₂⟩ := hloc t₀
  set a : unitInterval × X → ℝ := fun z => κ ((z.1 - T + h) / h) with ha
  set b : unitInterval × X → ℝ := fun z => 1 - κ ((z.1 - T + h) / h) with hb
  have hsa : (unitIntervalPolyfold.prod PX).IsScSmoothMap realPolyfold a :=
    (app520_isScSmoothMap_step T h).comp (MPolyfold.isScSmoothMap_fst unitIntervalPolyfold PX)
  have hsb : (unitIntervalPolyfold.prod PX).IsScSmoothMap realPolyfold b :=
    hsa.comp_contDiff (σ := fun r => 1 - r) (contDiff_const.sub contDiff_id)
  set π := pullbackProj P (Prod.snd : unitInterval × X → X)
  refine ⟨sectionAdd π (sectionSmul π b S₁) (sectionSmul π a S₂),
    (hS₁.smul_left hsb).add (hS₂.smul_left hsa), fun t ht => ?_⟩
  refine app520_isZeroAt_glue (isSection_pullbackLift _) hS₁.1 hS₂.1 (by simp [ha, hb])
    (fun hne => hz₁ t ?_) (fun hne => hz₂ t ?_)
  · -- `1 − a(t) ≠ 0` forces `t < T`
    change (t : ℝ) ≤ T
    by_contra hlt
    refine hne ?_
    change 1 - κ (((t : ℝ) - T + h) / h) = 0
    rw [Real.smoothTransition.one_of_one_le, sub_self]
    rw [le_div_iff₀ hh]; linarith
  · -- `a(t) ≠ 0` forces `T − h < t`, so `|t − t₀| ≤ h ≤ r`
    have hgt : T - h < (t : ℝ) := by
      by_contra hle
      refine hne ?_
      change κ (((t : ℝ) - T + h) / h) = 0
      rw [Real.smoothTransition.zero_of_nonpos]
      rw [div_nonpos_iff]; right; constructor <;> linarith
    have ht' : (t : ℝ) ≤ T + h := ht
    change |(t : ℝ) - (t₀ : ℝ)| ≤ r
    have hproj : |(t : ℝ) - (t₀ : ℝ)| ≤ |(t : ℝ) - T| := by
      have e : (t : ℝ) = (projIcc 0 1 zero_le_one (t : ℝ) : ℝ) := by
        rw [projIcc_of_mem _ t.2]
      have hl := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul (t : ℝ) T
      rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at hl
      rw [ht₀]
      calc |(t : ℝ) - (projIcc 0 1 zero_le_one T : ℝ)|
          = |(projIcc 0 1 zero_le_one (t : ℝ) : ℝ) - (projIcc 0 1 zero_le_one T : ℝ)| := by
            rw [← e]
        _ ≤ |(t : ℝ) - T| := hl
    have : |(t : ℝ) - T| ≤ h := abs_le.2 ⟨by linarith, by linarith⟩
    linarith

/-- **Lemma 5.20 in the sign of `sectionAdd`**: with sc-smooth bump functions on `X`, for an
sc-smooth section `f` and any sc-smooth path `φ : [0, 1] → X` there is an sc⁺-section `S` of the
pull-back of `E` to `[0, 1] × X` with `(f + S)(t, φ(t)) = 0` for every `t ∈ [0, 1]`. -/
theorem app520_exists_add_eq_zero (hbump : PX.AdmitsBumpFunctions) (hf : B.IsScSmoothSection f)
    {φ : unitInterval → X} (hφ : unitIntervalPolyfold.IsScSmoothMap PX φ) :
    ∃ S : unitInterval × X → pullbackSpace P (Prod.snd : unitInterval × X → X),
      (B.pullback (MPolyfold.isScSmoothMap_snd unitIntervalPolyfold PX)).IsScPlusSection S ∧
      ∀ t, IsZeroAt (pullbackProj P Prod.snd)
        (sectionAdd (pullbackProj P Prod.snd) (app520_lift hf) S) (t, φ t) := by
  have hφcont : Continuous φ := continuousOn_univ.1 hφ.continuousOn
  -- a Lebesgue number of the cover of `[0, 1]` by the preimages of the chart domains
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set unitInterval))
    (c := fun c : B.atlas.charts => φ ⁻¹' (c.1.φ.source)) isCompact_univ
    (fun c => c.1.φ.isOpen_source.preimage hφcont)
    (fun t _ => by
      obtain ⟨c, hc, hy⟩ := B.atlas.cover (fiberZero P (φ t))
      have hy' : P (fiberZero P (φ t)) ∈ c.φ.source := by rw [c.source_eq] at hy; exact hy
      rw [proj_fiberZero P] at hy'
      exact mem_iUnion.2 ⟨⟨c, hc⟩, hy'⟩)
  set r := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hloc : ∀ t₀ : unitInterval, ∃ S : unitInterval × X → pullbackSpace P (Prod.snd : unitInterval × X → X),
      (B.pullback (MPolyfold.isScSmoothMap_snd unitIntervalPolyfold PX)).IsScPlusSection S ∧
      app520_ZeroAlong hf φ S {t | |(t : ℝ) - t₀| ≤ r} := fun t₀ => by
    obtain ⟨⟨c, hc⟩, hsub⟩ := hball t₀ (mem_univ _)
    refine app520_local hbump hf hφ hc t₀ hr0 fun t ht => hsub ?_
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    linarith
  -- induction over `[0, 1]` in steps of length `r`
  have hind : ∀ n : ℕ, ∃ S : unitInterval × X → pullbackSpace P (Prod.snd : unitInterval × X → X),
      (B.pullback (MPolyfold.isScSmoothMap_snd unitIntervalPolyfold PX)).IsScPlusSection S ∧
      app520_ZeroAlong hf φ S {t | (t : ℝ) ≤ -r + n * r} := by
    intro n
    induction n with
    | zero =>
      refine ⟨fiberZero (pullbackProj P Prod.snd), isScPlusSection_fiberZero, fun t ht => ?_⟩
      have h1 : (t : ℝ) ≤ -r := by simpa using ht
      have := t.2.1
      exact absurd h1 (by linarith)
    | succ n ih =>
      obtain ⟨S₁, hS₁, hz₁⟩ := ih
      obtain ⟨S, hS, hz⟩ := app520_step hf hr0 le_rfl hloc hS₁ hz₁
      refine ⟨S, hS, fun t ht => hz t ?_⟩
      have ht' : (t : ℝ) ≤ -r + ((n : ℝ) + 1) * r := by exact_mod_cast ht
      change (t : ℝ) ≤ -r + n * r + r
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + r) / r)
  obtain ⟨S, hS, hz⟩ := hind n
  refine ⟨S, hS, fun t => hz t ?_⟩
  change (t : ℝ) ≤ -r + n * r
  have h1 : 1 + r < n * r := by rwa [div_lt_iff₀ hr0] at hn
  linarith [t.2.2]

end Sections

/-! ### Lemma 5.20 -/

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **Memoir Lemma 5.20, p. 182**, for an arbitrary sc-smooth path: with sc-smooth bump functions
on `X` (the memoir's partitions of unity), for an sc-smooth section `f` of `E → X` and an sc-smooth
path `φ : [0, 1] → X`, there is an sc⁺-section `s = s(t, x)` of the pull-back `E → [0, 1] × X`
with
* `s(t, φ(t)) = f(φ(t))` for every `t ∈ [0, 1]` (as points of the pull-back over `(t, φ(t))`), and
* the solution set of `f(x) − s(t, x) = 0` contains the graph of `φ` (`f − s` is
  `f + (−1)·s` in the fibres).
The paracompactness of `[0, 1] × X` and of the pull-back holds and is discharged in the statement.
The single-chart case is `GWMemoir.memoir_lemma_5_20`. -/
theorem memoir_lemma_5_20 (hbump : PX.AdmitsBumpFunctions) (hf : B.IsScSmoothSection f)
    {φ : unitInterval → X} (hφ : unitIntervalPolyfold.IsScSmoothMap PX φ) :
    haveI := MPolyfold.paracompactSpace_prod unitIntervalPolyfold PX
    haveI := paracompactSpace_pullbackSpace (f := (Prod.snd : unitInterval × X → X))
      (unitIntervalPolyfold.prod PX) B
    ∃ s : unitInterval × X → pullbackSpace P (Prod.snd : unitInterval × X → X),
      (B.pullback (MPolyfold.isScSmoothMap_snd unitIntervalPolyfold PX)).IsScPlusSection s ∧
      (∀ t, s (t, φ t) = app520_lift hf (t, φ t)) ∧
      ∀ t, IsZeroAt (pullbackProj P Prod.snd)
        (sectionAdd (pullbackProj P Prod.snd) (app520_lift hf)
          (sectionSmul (pullbackProj P Prod.snd) (fun _ => (-1 : ℝ)) s)) (t, φ t) := by
  have := MPolyfold.paracompactSpace_prod unitIntervalPolyfold PX
  have := paracompactSpace_pullbackSpace (f := (Prod.snd : unitInterval × X → X))
    (unitIntervalPolyfold.prod PX) B
  obtain ⟨S, hS, hz⟩ := app520_exists_add_eq_zero hbump hf hφ
  have hF : IsSection (pullbackProj P Prod.snd) (app520_lift hf) := isSection_pullbackLift _
  have key : ∀ t, sectionSmul (pullbackProj P Prod.snd) (fun _ => (-1 : ℝ)) S (t, φ t) =
      app520_lift hf (t, φ t) := fun t => app520_neg_eq_of_isZeroAt hF hS.1 (hz t)
  exact ⟨_, hS.smul_left (isScSmoothMap_real_const (-1)), key,
    fun t => app520_isZeroAt_sub hF hS.1.sectionSmul (key t)⟩

/-- **The hypotheses of Lemma 5.20 are satisfiable**, with a nonzero section along a nonconstant
path: on `X = ℝ¹` (sc-smooth bump functions, `admitsBumpFunctions_rn`) with the trivial bundle
`ℝ¹ × ℝ¹ → ℝ¹`, the section `f(x) = (x, x)` (the graph of the identity) is sc-smooth (a tame
sc-Fredholm section) and `φ(t) = t` is an sc-smooth path on `[0, 1]`; so `memoir_lemma_5_20`
gives `s` with `s(t, t) = (t, t)`. -/
theorem memoir_lemma_5_20_witness :
    (rnPolyfold 1).AdmitsBumpFunctions ∧
      (TrivialBundle.bundle 1 1).IsScSmoothSection (TrivialBundle.graphSection fun v => v) ∧
      unitIntervalPolyfold.IsScSmoothMap (rnPolyfold 1) (fun t _ => (t : ℝ)) :=
  ⟨StrongBundleLocalizationExamples.admitsBumpFunctions_rn 1,
    (TrivialBundle.isScFredholmSectionTame_graphSection_wholeChart
      contDiff_id).isScFredholmSectionTame.isScSmooth,
    isScSmoothMap_unitInterval_val⟩

end GWMemoir.App520
