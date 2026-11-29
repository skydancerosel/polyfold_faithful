import GWMemoir.Reparam255
import GWMemoir.SectionSpaces

/-!
# The Sobolev scale `H^{ℓ+m}(D)` of the closed unit disc

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, p. 56: the sc-Banach
space `E` with `E_m = H^{3+m}(D, ℝⁿ)`, `D` the closed unit disc.

**The disc in a cylinder chart.**  The library's Sobolev spaces live on the cylinder `ℝ × S¹`
(functions of `(s, t) ∈ ℝ²`, `1`-periodic in `t`).  The closed unit disc
`D = {x | x₁² + x₂² ≤ 1}` is placed in the open strip `ℝ × (0, 1)` by the affine chart
`ι(x) = (x₁/4, 1/2 + x₂/4)`, with inverse `κ(y) = (4 y₁, 4 (y₂ - 1/2))`; `ι(D) = κ⁻¹(D)` is the
closed disc of radius `1/4` about `(0, 1/2)`.

**The space.**  For a measurable `S ⊆ D`, `rpD_Hon ℓ δ S` is the restriction of the scale
`H^{ℓ+m, δ_m}(ℝ × S¹)` to `ι(S)`: the quotient by the maps vanishing a.e. on `ι(S)`
(Proposition 1.1.8 of the book, `ScBanach.quotient`), exactly as `scRestrOff` restricts to
`I × S¹`.  Its level `m` is `H^{ℓ+m, δ_m}(ℝ × S¹) / {u | u = 0 a.e. on ι(S)}`.  For `S = D`
(`rpD_HD`) this is the space of restrictions to `D` of `H^{ℓ+m}` maps, with the quotient norm,
which is the usual definition of `H^{ℓ+m}(D)` on a closed domain.  Since `ι(D)` is a compact
subset of the open strip, the weights `δ_m` play no role in the norm class (multiplication by a
cut-off which is `1` on `ι(D)` is not formalized here).  The identification with the intrinsic
space of `L²(D)` maps with weak derivatives in `L²(int D)` is the extension theorem for the
Lipschitz domain `D`; it is not formalized.

* `rpD_mk_eq_iff`: two classes agree iff their representatives agree a.e. on `S` in the disc
  coordinate `x`, i.e. `u(ι x) = w(ι x)` for a.e. `x ∈ S`.  So an element of `rpD_Hon … S` is an
  a.e. class of functions `x ↦ u(ι x)` on `S`.
* `rpD_HDn n`: the `ℝⁿ`-valued space `H^{ℓ+m}(D, ℝⁿ)`, the `n`-fold product (`finPiSc`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg Zs val_toBaseOff)

noncomputable section

namespace GWMemoir.Reparam255Disc

/-! ## 1. The disc and its chart -/

/-- The closed unit disc `D`. -/
def rpD_D : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 ≤ 1}

/-- The interior of `D`, the open unit disc. -/
def rpD_intD : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 < 1}

/-- The closed disc of radius `r` about `0`. -/
def rpD_discR (r : ℝ) : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 ≤ r ^ 2}

/-- The chart `ι(x) = (x₁/4, 1/2 + x₂/4)` of the plane into the cylinder coordinates. -/
def rpD_ι (x : ℝ × ℝ) : ℝ × ℝ := (x.1 / 4, 1 / 2 + x.2 / 4)

/-- The inverse chart `κ(y) = (4 y₁, 4 (y₂ - 1/2))`. -/
def rpD_κ (y : ℝ × ℝ) : ℝ × ℝ := (4 * y.1, 4 * (y.2 - 1 / 2))

@[simp] lemma rpD_κ_ι (x : ℝ × ℝ) : rpD_κ (rpD_ι x) = x := by
  obtain ⟨a, b⟩ := x; simp only [rpD_κ, rpD_ι]; refine Prod.ext ?_ ?_ <;> simp only <;> ring

@[simp] lemma rpD_ι_κ (y : ℝ × ℝ) : rpD_ι (rpD_κ y) = y := by
  obtain ⟨a, b⟩ := y; simp only [rpD_κ, rpD_ι]; refine Prod.ext ?_ ?_ <;> simp only <;> ring

lemma rpD_contDiff_ι : ContDiff ℝ ∞ rpD_ι :=
  (contDiff_fst.div_const 4).prodMk (contDiff_const.add (contDiff_snd.div_const 4))

lemma rpD_contDiff_κ : ContDiff ℝ ∞ rpD_κ :=
  (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul (contDiff_snd.sub contDiff_const))

lemma rpD_measurableSet_D : MeasurableSet rpD_D :=
  (isClosed_le (((continuous_fst).pow 2).add ((continuous_snd).pow 2))
    continuous_const).measurableSet

lemma rpD_measurableSet_discR (r : ℝ) : MeasurableSet (rpD_discR r) :=
  (isClosed_le (((continuous_fst).pow 2).add ((continuous_snd).pow 2))
    continuous_const).measurableSet

lemma rpD_intD_sub : rpD_intD ⊆ rpD_D := fun x (hx : x.1 ^ 2 + x.2 ^ 2 < 1) =>
  (le_of_lt hx : x.1 ^ 2 + x.2 ^ 2 ≤ 1)

lemma rpD_discR_sub {r : ℝ} (hr : |r| ≤ 1) : rpD_discR r ⊆ rpD_D := fun x hx => by
  have : r ^ 2 ≤ 1 := by nlinarith [abs_nonneg r, sq_abs r]
  exact le_trans hx this

/-- `ι` maps the open disc of radius `2` into the open strip. -/
lemma rpD_ι_mem_openStrip {x : ℝ × ℝ} (hx : x.1 ^ 2 + x.2 ^ 2 < 4) : rpD_ι x ∈ openStrip := by
  refine ⟨mem_univ _, ?_, ?_⟩ <;> simp only [rpD_ι] <;> nlinarith [sq_nonneg x.1, sq_nonneg (x.2 + 2),
    sq_nonneg (x.2 - 2)]

lemma rpD_preimage_sub_strip {S : Set (ℝ × ℝ)} (hS : S ⊆ rpD_D) :
    rpD_κ ⁻¹' S ⊆ univ ×ˢ Ioc 0 1 := fun y hy => by
  have h1 := rpD_ι_mem_openStrip (x := rpD_κ y) (by have := hS hy; simp only [rpD_D, mem_ofPred_eq] at this; linarith)
  rw [rpD_ι_κ] at h1
  exact openStrip_sub h1

/-! ## 2. Null sets and the chart -/

/-- If a differentiable `g` sends a bad point of `P` onto every bad point of `Q`, then `Q` holds
a.e. when `P` does. -/
lemma rpD_ae_transfer {P Q : ℝ × ℝ → Prop} (g : ℝ × ℝ → ℝ × ℝ) (hg : Differentiable ℝ g)
    (h : ∀ y, ¬ Q y → ∃ x, ¬ P x ∧ g x = y) (hP : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), P x) :
    ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), Q y := by
  rw [ae_iff] at hP ⊢
  have h0 : volume (g '' {x | ¬ P x}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg.differentiableOn hP
  refine measure_mono_null (fun y hy => ?_) h0
  obtain ⟨x, hx, rfl⟩ := h y hy
  exact ⟨x, hx, rfl⟩

/-- On a subset of `ι(D)`, `cyl`-a.e. is Lebesgue-a.e. in the disc coordinate. -/
lemma rpD_ae_cyl_iff {S : Set (ℝ × ℝ)} (hS : S ⊆ rpD_D) {P : ℝ × ℝ → Prop} :
    (∀ᵐ y ∂cyl, y ∈ rpD_κ ⁻¹' S → P y) ↔
      ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ S → P (rpD_ι x) := by
  have hM : MeasurableSet (univ ×ˢ Ioc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioc
  have e1 : (∀ᵐ y ∂cyl, y ∈ rpD_κ ⁻¹' S → P y) ↔
      ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), y ∈ rpD_κ ⁻¹' S → P y := by
    rw [cyl_eq_vol_restrict, ae_restrict_iff' hM]
    refine eventually_congr (Eventually.of_forall fun y => ?_)
    exact ⟨fun h hy => h (rpD_preimage_sub_strip hS hy) hy, fun h _ hy => h hy⟩
  rw [e1]
  constructor
  · refine rpD_ae_transfer rpD_κ (rpD_contDiff_κ.differentiable (by simp)) fun x hx => ?_
    refine ⟨rpD_ι x, ?_, rpD_κ_ι x⟩
    intro h
    exact hx fun hxS => h (by simpa using hxS)
  · refine rpD_ae_transfer rpD_ι (rpD_contDiff_ι.differentiable (by simp)) fun y hy => ?_
    refine ⟨rpD_κ y, ?_, rpD_ι_κ y⟩
    intro h
    exact hy fun hyS => by simpa using h hyS

/-! ## 3. The maps vanishing on a set -/

/-- Multiplication by the indicator of a measurable `T ⊆ ℝ²`, on `L²(ℝ × S¹)`. -/
def rpD_indOp (T : Set (ℝ × ℝ)) (hT : MeasurableSet T) : Lp ℝ 2 cyl →L[ℝ] Lp ℝ 2 cyl :=
  mulOp (T.indicator 1) ((measurable_one.indicator hT).aestronglyMeasurable) 1
    (fun x => by by_cases h : x ∈ T <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h])

/-- The `L²` maps vanishing a.e. on `T`. -/
def rpD_vanLp (T : Set (ℝ × ℝ)) (hT : MeasurableSet T) : Submodule ℝ (Lp ℝ 2 cyl) :=
  LinearMap.ker (rpD_indOp T hT : Lp ℝ 2 cyl →ₗ[ℝ] Lp ℝ 2 cyl)

lemma rpD_mem_vanLp {T : Set (ℝ × ℝ)} {hT : MeasurableSet T} {f : Lp ℝ 2 cyl} :
    f ∈ rpD_vanLp T hT ↔ ∀ᵐ x ∂cyl, x ∈ T → f x = 0 := by
  rw [rpD_vanLp, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Lp.eq_zero_iff_ae_eq_zero]
  have h := coeFn_mulOp (T.indicator 1) ((measurable_one.indicator hT).aestronglyMeasurable) 1
    (fun x => by by_cases h : x ∈ T <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]) f
  constructor
  · intro h0'
    filter_upwards [h, h0'] with x h1 h2 hx
    have := h1.symm.trans h2
    simpa [Set.indicator_of_mem hx] using this
  · intro h0'
    filter_upwards [h, h0'] with x h1 h2
    change rpD_indOp T hT f x = 0
    rw [show rpD_indOp T hT f x = _ from h1]
    by_cases hx : x ∈ T
    · simp [Set.indicator_of_mem hx, h2 hx]
    · simp [Set.indicator_of_notMem hx]

lemma rpD_isClosed_vanLp (T : Set (ℝ × ℝ)) (hT : MeasurableSet T) :
    IsClosed (rpD_vanLp T hT : Set (Lp ℝ 2 cyl)) :=
  ContinuousLinearMap.isClosed_ker (rpD_indOp T hT)

/-! ## 4. The restriction scale -/

section Scale

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma rpD_measurableSet_pre {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (rpD_κ ⁻¹' S) :=
  rpD_contDiff_κ.continuous.measurable hS

/-- The maps of `E₀ = H^{ℓ,δ₀}(ℝ × S¹)` vanishing on `ι(S)`. -/
def rpD_van (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) : Submodule ℝ ((Zs δ h0 hmono ℓ) 0) :=
  (rpD_vanLp (rpD_κ ⁻¹' S) (rpD_measurableSet_pre hS)).comap
    (valCLM ℓ (δ_nonneg δ h0 hmono 0) : H ℓ _ →ₗ[ℝ] Lp ℝ 2 cyl)

lemma rpD_isClosed_van (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    IsClosed (rpD_van ℓ δ h0 hmono S hS : Set ((Zs δ h0 hmono ℓ) 0)) :=
  (rpD_isClosed_vanLp _ _).preimage (valCLM ℓ _).continuous

/-- **`H^{ℓ+m}(S)` for a measurable `S ⊆ D`**: the restriction of `H^{ℓ+m,δ_m}(ℝ × S¹)` to
`ι(S)`, i.e. the quotient by the maps vanishing on `ι(S)`, with the filtration of
Proposition 1.1.8. -/
abbrev rpD_Hon (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) : ScBanach :=
  (Zs δ h0 hmono ℓ).quotient (rpD_isClosed_van ℓ δ h0 hmono S hS)

/-- **`H^{ℓ+m}(D)`**, `D` the closed unit disc (the memoir: `ℓ = 3`). -/
abbrev rpD_HD : ScBanach := rpD_Hon ℓ δ h0 hmono rpD_D rpD_measurableSet_D

/-- **`H^{ℓ+m}(D, ℝⁿ)`**: `n` copies of `H^{ℓ+m}(D)`. -/
abbrev rpD_HDn (n : ℕ) : ScBanach := finPiSc fun _ : Fin n => rpD_HD ℓ δ h0 hmono

/-- The restriction map `H^{ℓ+m,δ_m}(ℝ × S¹) → H^{ℓ+m}(S)`, `u ↦ [u]`. -/
def rpD_mk (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    ScOperator (Zs δ h0 hmono ℓ) (rpD_Hon ℓ δ h0 hmono S hS) :=
  (Zs δ h0 hmono ℓ).quotientMap _

lemma rpD_mk_surjective (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (m : ℕ) :
    Function.Surjective (rpD_mk ℓ δ h0 hmono S hS m) :=
  Submodule.mkQ_surjective _

variable {ℓ δ h0 hmono}

lemma rpD_mem_levelSub {S : Set (ℝ × ℝ)} {hS : MeasurableSet S} {m : ℕ}
    {u : (Zs δ h0 hmono ℓ) m} :
    u ∈ (Zs δ h0 hmono ℓ).levelSub (rpD_van ℓ δ h0 hmono S hS) m ↔
      ∀ᵐ y ∂cyl, y ∈ rpD_κ ⁻¹' S → valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u y = 0 := by
  rw [ScBanach.mem_levelSub]
  have := val_toBaseOff ℓ δ h0 hmono m u
  exact (Iff.of_eq (congrArg (· ∈ rpD_vanLp (rpD_κ ⁻¹' S) (rpD_measurableSet_pre hS)) this)).trans
    rpD_mem_vanLp

/-- The level-`m` kernel in the disc coordinate: `u` vanishes on `ι(S)` iff `u ∘ ι = 0` a.e. on
`S`. -/
lemma rpD_mem_levelSub_iff {S : Set (ℝ × ℝ)} (hSD : S ⊆ rpD_D) {hS : MeasurableSet S} {m : ℕ}
    {u : (Zs δ h0 hmono ℓ) m} :
    u ∈ (Zs δ h0 hmono ℓ).levelSub (rpD_van ℓ δ h0 hmono S hS) m ↔
      ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ S →
        valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u (rpD_ι x) = 0 :=
  rpD_mem_levelSub.trans (rpD_ae_cyl_iff hSD)

/-- **Two classes agree iff the representatives agree a.e. on `S`** (in the disc coordinate). -/
theorem rpD_mk_eq_iff {S : Set (ℝ × ℝ)} (hSD : S ⊆ rpD_D) (hS : MeasurableSet S) {m : ℕ}
    (u w : (Zs δ h0 hmono ℓ) m) :
    rpD_mk ℓ δ h0 hmono S hS m u = rpD_mk ℓ δ h0 hmono S hS m w ↔
      ∀ᵐ x ∂(volume.restrict S), valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u (rpD_ι x) =
        valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) w (rpD_ι x) := by
  change Submodule.Quotient.mk u = Submodule.Quotient.mk w ↔ _
  rw [Submodule.Quotient.eq, rpD_mem_levelSub, ae_restrict_iff' hS]
  have hsub : (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (u - w) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u y -
        valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) w y := by
    have := Lp.coeFn_sub (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u)
      (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) w)
    have e0 : valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (u - w) =
        valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u - valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) w :=
      map_sub _ _ _
    rw [e0]; exact this
  have e : (∀ᵐ y ∂cyl, y ∈ rpD_κ ⁻¹' S →
      valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (u - w) y = 0) ↔ ∀ᵐ y ∂cyl, y ∈ rpD_κ ⁻¹' S →
      valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u y = valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) w y := by
    refine eventually_congr ?_
    filter_upwards [hsub] with y hy
    rw [hy, sub_eq_zero]
  rw [e]
  exact rpD_ae_cyl_iff hSD

end Scale

end GWMemoir.Reparam255Disc
