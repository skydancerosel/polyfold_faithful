import GWMemoir.Cor255Base

/-!
# The corollary after Theorem 2.55, for embeddings without compact support

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, p. 57.

**Statement in the memoir.**  `S`, `S'` are pieces of Riemann surfaces with points `z`, `z'`,
open neighbourhoods `O(z)`, `O(z')`, and `V × O(z') → S`, `(v, s) ↦ φ_v(s)`, is a smooth map with
`φ_v(O(z')) ⊂ O(z)`, each `φ_v : O(z') → S` a smooth embedding.  `E` is the space of `H³` maps
`O(z) → ℝⁿ` with the sc-structure `H^{3+m}`, and `F` the space of the same type on a compact
subdomain `K ⊂ O(z')` with smooth boundary.  Then `Ψ : V ⊕ E → F`, `Ψ(v, u) = (u ∘ φ_v)|K`, is
sc-smooth.

**How we read it.**
* The pieces of Riemann surfaces are taken in holomorphic charts: `O(z)` and `O(z')` are open
  subsets of the plane `ℝ² = ℂ`.  They are bounded, and after an affine (hence holomorphic) change
  of the charts we take them inside the closed unit disc `D` (`rpD_D`).  The complex structure and
  the points `z`, `z'` play no role in the statement.  The proof needs less: `O(z)`, `O(z')` may be
  any open subsets of the band `ℝ × (-2, 2)`, which `ι` maps into the open strip; for an unbounded
  set the restriction space carries the weights `δ_m` in the `s`-direction, and this is the form
  used for the noded version (`GWMemoir.Cor255Node`).
* `V` is open in a finite-dimensional real normed space `W` (for instance `ℝ^N`).  The family is
  a function `φ : W × ℝ² → ℝ²` which is smooth on `V × O(z')` (`ContDiffOn`); its values off
  `V × O(z')` play no role.
* "`φ_v` is a smooth embedding of `O(z')`" is read as: `φ_v` is injective on `O(z')` and its
  derivative is invertible at every point of `O(z')`.  In equal dimensions an injective immersion
  of an open set is an open embedding (inverse function theorem), so this is the same class of
  maps.  No compact support is asked for, and `φ_v` need not extend to a diffeomorphism.
* `E_m = H^{ℓ+m}(O(z), ℝⁿ)` (the memoir: `ℓ = 3`) is the space of restrictions to `O(z)` of
  `H^{ℓ+m}` maps, with the quotient norm (`rpD_Hon` of `GWMemoir.Reparam255DiscSpace`, in the
  cylinder chart `ι(x) = (x₁/4, 1/2 + x₂/4)`).  For `O(z)` with smooth boundary this is the
  intrinsic `H^{ℓ+m}(O(z))` by the extension theorem, which is not formalized here.  Likewise
  `F_m = H^{ℓ+m}(K, ℝⁿ)` for a compact `K ⊆ O(z')`; the smooth boundary of `K` is not used.

**Proof.**  Choose a cut-off `b = 1` on `K` with support in a compact `K₁ ⊂ O(z')`, and a cut-off
`χ = 1` near `K₁` with support in `O(z')`.  On `K`, `u ∘ φ_v = b · (u ∘ (χ φ_v))`, and
`χ φ_v` (extended by `0`) is a smooth map of the plane which agrees with `φ_v` near `K₁`, so it is
a change of disc charts on `K₁` in the sense of `GWMemoir.ChartChange`.  In the cylinder chart,
`v ↦ b · (· ∘ χ φ_v)` is the family `rp255_core` of the proof of Theorem 2.55, which is in the
class `IsScFam n` for every `n` near every `v₀ ∈ V`: there `χ φ_v` is replaced by `ρ(v) χ φ_v`
with a cut-off `ρ = 1` near `v₀` and `tsupport ρ ⊆ V`, which is smooth in `(v, x)` on all of
`W × ℝ²`.  The class is local in the parameter (`c255_isScFam_local`).  The operators map the
maps vanishing on `O(z)` to maps vanishing on `K` (the change of variables of `χ φ_v` on `K₁`),
so they descend to `E → F`, and `IsScFam.isSck` gives sc-smoothness.

## Main results

* `c255_EmbFamily`: the hypotheses on `(V, O(z), O(z'), φ)`.
* **`memoir_corollary_2_55`**: `Ψ` is sc-smooth on `V ⊕ H^{ℓ+m}(O(z), ℝⁿ)`, and
  `Ψ(v, [u]) = [w]` with `wᵢ(ι x) = uᵢ(ι(φ_v x))` for a.e. `x ∈ K`.
* `c255_shiftFamily`: a witness, `φ_v(x) = x/2 + (sin v / 4, 0)` on the open unit disc; it is not
  the identity outside any compact subset of the open disc (`c255_shift_not_compactSupport`), so it
  is not covered by Theorem 2.55.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg Zs famMap famDom IsScFam)
open GWMemoir.Reparam255 GWMemoir.Reparam255Disc

noncomputable section

namespace GWMemoir.Cor255

/-! ## 1. The band, and the hypotheses -/

/-- The band `ℝ × (-2, 2)`, the set of `x` with `ι(x)` in the open strip `ℝ × (0, 1)`. -/
def c255_band : Set (ℝ × ℝ) := {x | -2 < x.2 ∧ x.2 < 2}

lemma c255_ι_mem {x : ℝ × ℝ} (hx : x ∈ c255_band) : rpD_ι x ∈ openStrip := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨mem_univ _, ?_, ?_⟩ <;> simp only [rpD_ι] <;> linarith

lemma c255_D_sub_band : rpD_D ⊆ c255_band := fun x hx => by
  have hx' : x.1 ^ 2 + x.2 ^ 2 ≤ 1 := hx
  constructor <;> nlinarith [sq_nonneg x.1, sq_nonneg (x.2 + 2), sq_nonneg (x.2 - 2)]

lemma c255_preimage_sub_strip {S : Set (ℝ × ℝ)} (hS : S ⊆ c255_band) :
    rpD_κ ⁻¹' S ⊆ univ ×ˢ Ioc 0 1 := fun y hy => by
  have h1 := c255_ι_mem (hS hy)
  rw [rpD_ι_κ] at h1
  exact openStrip_sub h1

/-- On a subset of `ι(band)`, `cyl`-a.e. is Lebesgue-a.e. in the disc coordinate. -/
lemma c255_ae_cyl_iff {S : Set (ℝ × ℝ)} (hS : S ⊆ c255_band) {P : ℝ × ℝ → Prop} :
    (∀ᵐ y ∂cyl, y ∈ rpD_κ ⁻¹' S → P y) ↔
      ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ S → P (rpD_ι x) := by
  have hM : MeasurableSet (univ ×ˢ Ioc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioc
  have e1 : (∀ᵐ y ∂cyl, y ∈ rpD_κ ⁻¹' S → P y) ↔
      ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), y ∈ rpD_κ ⁻¹' S → P y := by
    rw [cyl_eq_vol_restrict, ae_restrict_iff' hM]
    refine eventually_congr (Eventually.of_forall fun y => ?_)
    exact ⟨fun h hy => h (c255_preimage_sub_strip hS hy) hy, fun h _ hy => h hy⟩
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

section Data

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **A smooth family of embeddings `φ_v : O(z') → O(z)`**, `v ∈ V`, in the reading of the module
docstring: `O(z), O(z')` open subsets of the band `ℝ × (-2, 2)` (for the memoir's pieces, of the
closed unit disc, `c255_D_sub_band`), `φ` smooth on `V × O(z')`, and each `φ_v` injective on
`O(z')` with invertible derivative there. -/
structure c255_EmbFamily (V : Set W) (O O' : Set (ℝ × ℝ)) (φ : W × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  isOpen : IsOpen V
  isOpen_O : IsOpen O
  isOpen_O' : IsOpen O'
  sub_O : O ⊆ c255_band
  sub_O' : O' ⊆ c255_band
  smooth : ContDiffOn ℝ ∞ φ (V ×ˢ O')
  mapsTo : ∀ v ∈ V, MapsTo (fun x => φ (v, x)) O' O
  injOn : ∀ v ∈ V, InjOn (fun x => φ (v, x)) O'
  det_ne : ∀ v ∈ V, ∀ x ∈ O', (fderiv ℝ (fun x => φ (v, x)) x).det ≠ 0

variable {V : Set W} {O O' : Set (ℝ × ℝ)} {φ : W × (ℝ × ℝ) → ℝ × ℝ}

lemma c255_EmbFamily.contDiffOn_slice (hF : c255_EmbFamily V O O' φ) {v : W} (hv : v ∈ V) :
    ContDiffOn ℝ ∞ (fun x => φ (v, x)) O' :=
  hF.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hv, hx⟩

end Data

/-! ## 2. The cut-offs -/

/-- **Cut-offs for `K ⊂ O(z')`**: `b = 1` on `K` with `tsupport b ⊆ K₁`, `K₁ ⊂ O(z')` compact,
and `χ = 1` near `K₁` with `tsupport χ ⊆ O(z')`. -/
structure c255_Cut (O' K : Set (ℝ × ℝ)) where
  K₁ : Set (ℝ × ℝ)
  b : ℝ × ℝ → ℝ
  χ : ℝ × ℝ → ℝ
  isCompact : IsCompact K₁
  sub : K₁ ⊆ O'
  sub_K : K ⊆ K₁
  smooth_b : ContDiff ℝ ∞ b
  tsupp_b : tsupport b ⊆ K₁
  b_one : ∀ x ∈ K, b x = 1
  smooth_χ : ContDiff ℝ ∞ χ
  tsupp_χ : tsupport χ ⊆ O'
  χ_one : ∀ᶠ x in 𝓝ˢ K₁, χ x = 1

lemma c255_Cut.nonempty {O' K : Set (ℝ × ℝ)} (hO' : IsOpen O') (hK : IsCompact K)
    (hKO' : K ⊆ O') : Nonempty (c255_Cut O' K) := by
  obtain ⟨K₁, b, hK₁, hK₁O, hKK₁, hb, hbK, hb1⟩ := c255_exists_cutoff hO' hK hKO'
  obtain ⟨K₂, χ, -, hK₂O, -, hχ, hχK, hχ1⟩ := c255_exists_cutoff hO' hK₁ hK₁O
  exact ⟨⟨K₁, b, χ, hK₁, hK₁O, hKK₁, hb, hbK, fun x hx => hb1.self_of_nhdsSet x hx, hχ,
    hχK.trans hK₂O, hχ1⟩⟩

/-- A choice of cut-offs. -/
def c255_cut {O' K : Set (ℝ × ℝ)} (hO' : IsOpen O') (hK : IsCompact K) (hKO' : K ⊆ O') :
    c255_Cut O' K :=
  Classical.choice (c255_Cut.nonempty hO' hK hKO')

/-! ## 3. The family in the cylinder chart -/

section Chart

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {V : Set W} {O O' K : Set (ℝ × ℝ)} {φ : W × (ℝ × ℝ) → ℝ × ℝ}
variable (C : c255_Cut O' K)

/-- `ι(K₁)`, a compact subset of the open strip. -/
def c255_Kt : Set (ℝ × ℝ) := rpD_ι '' C.K₁

lemma c255_isCompact_Kt : IsCompact (c255_Kt C) := C.isCompact.image rpD_contDiff_ι.continuous

lemma c255_Kt_sub (hO' : O' ⊆ c255_band) : c255_Kt C ⊆ openStrip := by
  rintro _ ⟨x, hx, rfl⟩
  exact c255_ι_mem (hO' (C.sub hx))

/-- The cut-off `b` in the chart. -/
def c255_bt : ℝ × ℝ → ℝ := fun y => C.b (rpD_κ y)

lemma c255_contDiff_bt : ContDiff ℝ ∞ (c255_bt C) := C.smooth_b.comp rpD_contDiff_κ

lemma c255_tsupport_bt : tsupport (c255_bt C) ⊆ c255_Kt C := by
  refine closure_minimal (fun y hy => ?_) (c255_isCompact_Kt C).isClosed
  exact ⟨rpD_κ y, C.tsupp_b (subset_tsupport _ hy), rpD_ι_κ y⟩

/-- `χ φ_v`, extended by `0`. -/
def c255_f (φ : W × (ℝ × ℝ) → ℝ × ℝ) (v : W) : ℝ × ℝ → ℝ × ℝ := fun x => C.χ x • φ (v, x)

/-- `ι ∘ χ φ_v ∘ κ`: the family in the chart. -/
def c255_ψ (φ : W × (ℝ × ℝ) → ℝ × ℝ) (v : W) : ℝ × ℝ → ℝ × ℝ :=
  fun y => rpD_ι (c255_f C φ v (rpD_κ y))

variable {C}

lemma c255_f_eq (v : W) {x : ℝ × ℝ} (hx : x ∈ C.K₁) : c255_f C φ v x = φ (v, x) := by
  simp [c255_f, C.χ_one.self_of_nhdsSet x hx]

lemma c255_f_eventuallyEq (v : W) {x : ℝ × ℝ} (hx : x ∈ C.K₁) :
    c255_f C φ v =ᶠ[𝓝 x] fun x => φ (v, x) := by
  filter_upwards [C.χ_one.filter_mono (nhds_le_nhdsSet hx)] with y hy
  simp [c255_f, hy]

lemma c255_ψ_ι (v : W) {x : ℝ × ℝ} (hx : x ∈ C.K₁) :
    c255_ψ C φ v (rpD_ι x) = rpD_ι (φ (v, x)) := by
  simp only [c255_ψ, rpD_κ_ι, c255_f_eq v hx]

lemma c255_contDiff_f (hF : c255_EmbFamily V O O' φ) {v : W} (hv : v ∈ V) :
    ContDiff ℝ ∞ (c255_f C φ v) :=
  c255_contDiff_smul hF.isOpen_O' C.smooth_χ (hF.contDiffOn_slice hv) C.tsupp_χ

lemma c255_contDiff_ψ (hF : c255_EmbFamily V O O' φ) {v : W} (hv : v ∈ V) :
    ContDiff ℝ ∞ (c255_ψ C φ v) :=
  rpD_contDiff_ι.comp ((c255_contDiff_f hF hv).comp rpD_contDiff_κ)

/-- **`ι ∘ χ φ_v ∘ κ` is a change of disc charts on `ι(K₁)`.** -/
theorem c255_cond (hF : c255_EmbFamily V O O' φ) {v : W} (hv : v ∈ V) :
    rp255_Cond (c255_Kt C) (c255_ψ C φ v) := by
  refine ⟨c255_contDiff_ψ hF hv, ?_, ?_, ?_⟩
  · rintro _ ⟨x₁, h₁, rfl⟩ _ ⟨x₂, h₂, rfl⟩ he
    rw [c255_ψ_ι v h₁, c255_ψ_ι v h₂] at he
    have e := congrArg rpD_κ he
    simp only [rpD_κ_ι] at e
    rw [hF.injOn v hv (C.sub h₁) (C.sub h₂) e]
  · rintro _ ⟨x, hx, rfl⟩
    have hfd : DifferentiableAt ℝ (c255_f C φ v) (rpD_κ (rpD_ι x)) :=
      (c255_contDiff_f hF hv).differentiable (by simp) _
    have e : fderiv ℝ (c255_ψ C φ v) (rpD_ι x) =
        (fderiv ℝ rpD_ι (c255_f C φ v (rpD_κ (rpD_ι x)))).comp
          ((fderiv ℝ (c255_f C φ v) (rpD_κ (rpD_ι x))).comp (fderiv ℝ rpD_κ (rpD_ι x))) := by
      have h : c255_ψ C φ v = rpD_ι ∘ (c255_f C φ v ∘ rpD_κ) := rfl
      rw [h, fderiv_comp _ (rpD_contDiff_ι.differentiable (by simp) _)
        (hfd.comp _ (rpD_contDiff_κ.differentiable (by simp) _)),
        fderiv_comp _ hfd (rpD_contDiff_κ.differentiable (by simp) _)]
      rfl
    rw [e, c255_det_comp, c255_det_comp]
    simp only [rpD_κ_ι]
    rw [(c255_f_eventuallyEq v hx).fderiv_eq]
    exact mul_ne_zero (rp255_det_ne_zero rpD_contDiff_ι rpD_contDiff_κ rpD_κ_ι _)
      (mul_ne_zero (hF.det_ne v hv x (C.sub hx))
        (rp255_det_ne_zero rpD_contDiff_κ rpD_contDiff_ι rpD_ι_κ _))
  · rintro _ ⟨x, hx, rfl⟩
    rw [c255_ψ_ι v hx]
    exact c255_ι_mem (hF.sub_O (hF.mapsTo v hv (C.sub hx)))

lemma c255_ok (hF : c255_EmbFamily V O O' φ) {v : W} (hv : v ∈ V) :
    rp255_Ok (K := c255_Kt C) (c255_bt C) (c255_ψ C φ v) :=
  ⟨⟨c255_contDiff_bt C, c255_tsupport_bt C⟩, c255_cond hF hv⟩

end Chart

/-! ## 4. The operators on the cylinder scale -/

section Ops

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {V : Set W} {O O' K : Set (ℝ × ℝ)} {φ : W × (ℝ × ℝ) → ℝ × ℝ}
variable (hF : c255_EmbFamily V O O' φ) (C : c255_Cut O' K)
variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The operator `u ↦ b · (u ∘ χ φ_v)`** on `H^{ℓ+m,δ_m}(ℝ × S¹)`, in the chart. -/
def c255_T (v : W) : ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  rp255_opSc (c255_isCompact_Kt C) (c255_Kt_sub C hF.sub_O') ℓ δ h0 hmono (c255_bt C)
    (c255_ψ C φ v)

variable {hF C ℓ δ h0 hmono}

lemma c255_coeFn_T {v : W} (hv : v ∈ V) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    (valCLM _ _ (c255_T hF C ℓ δ h0 hmono v m u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => c255_bt C y * valCLM _ _ u (c255_ψ C φ v y) :=
  rp255_coeFn_opH (c255_isCompact_Kt C) (c255_Kt_sub C hF.sub_O') (c255_ok hF hv) _ _ u

/-- **In the disc coordinate, `T(v) u = u ∘ φ_v` a.e. on `K`.** -/
theorem c255_coeFn_T_disc (hKO' : K ⊆ O') {v : W} (hv : v ∈ V) (m : ℕ)
    (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ K →
      valCLM _ _ (c255_T hF C ℓ δ h0 hmono v m u) (rpD_ι x) =
        valCLM _ _ u (rpD_ι (φ (v, x))) := by
  have h := (c255_ae_cyl_iff (S := K) (hKO'.trans hF.sub_O')).1
    ((c255_coeFn_T (hF := hF) (C := C) (h0 := h0) (hmono := hmono) hv m u).mono
      fun y hy _ => hy)
  filter_upwards [h] with x hx hxK
  rw [hx hxK, c255_ψ_ι v (C.sub_K hxK)]
  simp [c255_bt, C.b_one x hxK]

/-- **`T(v)` maps the maps vanishing on `ι(O(z))` to maps vanishing on `ι(K)`.** -/
theorem c255_pres {hO : MeasurableSet O} {hK : MeasurableSet K} {v : W} (hv : v ∈ V) (m : ℕ)
    (u : (Zs δ h0 hmono ℓ) m)
    (hu : u ∈ (Zs δ h0 hmono ℓ).levelSub (rpD_van ℓ δ h0 hmono O hO) m) :
    c255_T hF C ℓ δ h0 hmono v m u ∈ (Zs δ h0 hmono ℓ).levelSub (rpD_van ℓ δ h0 hmono K hK) m := by
  rw [rpD_mem_levelSub] at hu ⊢
  set D := rp255_cc (c255_isCompact_Kt C) (c255_Kt_sub C hF.sub_O') (c255_cond (C := C) hF hv)
  have h1 := ae_of_ae_map D.continuous_ψ.aemeasurable (D.ν_ac hu)
  rw [ae_restrict_iff' D.measurableSet_K] at h1
  have h2 := Measure.AbsolutelyContinuous.ae_le
    (Measure.absolutelyContinuous_of_le cyl_le_vol) h1
  filter_upwards [c255_coeFn_T (hF := hF) (C := C) (h0 := h0) (hmono := hmono) hv m u, h2]
    with y hy1 hy2 hyK
  have hyK1 : rpD_κ y ∈ C.K₁ := C.sub_K hyK
  have hyt : y ∈ c255_Kt C := ⟨rpD_κ y, hyK1, rpD_ι_κ y⟩
  rw [hy1]
  have e : c255_ψ C φ v y = rpD_ι (φ (v, rpD_κ y)) := by
    conv_lhs => rw [← rpD_ι_κ y]
    exact c255_ψ_ι v hyK1
  have hmem : D.ψ y ∈ rpD_κ ⁻¹' O := by
    change c255_ψ C φ v y ∈ rpD_κ ⁻¹' O
    rw [e, mem_preimage, rpD_κ_ι]
    exact hF.mapsTo v hv (C.sub hyK1)
  have := hy2 hyt hmem
  change c255_bt C y * valCLM _ _ u (D.ψ y) = 0
  rw [this, mul_zero]

end Ops

/-! ## 5. The family on the restriction spaces -/

section Desc

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {V : Set W} {O O' K : Set (ℝ × ℝ)} {φ : W × (ℝ × ℝ) → ℝ × ℝ}
variable (hF : c255_EmbFamily V O O' φ) (C : c255_Cut O' K)
variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable (hO : MeasurableSet O) (hK : MeasurableSet K)

open Classical in
/-- **The family `v ↦ (u ↦ (u ∘ φ_v)|K)`, `H^{ℓ+m}(O(z)) → H^{ℓ+m}(K)`** (`0` for `v ∉ V`). -/
def c255_TD (v : W) : ScOperator (rpD_Hon ℓ δ h0 hmono O hO) (rpD_Hon ℓ δ h0 hmono K hK) :=
  if hv : v ∈ V then
    c255_descOp (rpD_isClosed_van ℓ δ h0 hmono O hO) (rpD_isClosed_van ℓ δ h0 hmono K hK)
      (c255_T hF C ℓ δ h0 hmono v) (fun m u hu => c255_pres hv m u hu)
  else ScOperator.zeroOp _ _

lemma c255_TD_mk {v : W} (hv : v ∈ V) (m : ℕ) (u : (Zs δ h0 hmono ℓ) m) :
    c255_TD hF C ℓ δ h0 hmono hO hK v m (rpD_mk ℓ δ h0 hmono O hO m u) =
      rpD_mk ℓ δ h0 hmono K hK m (c255_T hF C ℓ δ h0 hmono v m u) := by
  unfold c255_TD
  rw [dif_pos hv]
  rfl

/-- `ρ(v) χ φ_v` in the chart, a jointly smooth family near `v₀`. -/
def c255_Ψρ (ρ : W → ℝ) (z : W × (ℝ × ℝ)) : ℝ × ℝ :=
  rpD_ι ((ρ z.1 * C.χ (rpD_κ z.2)) • φ (z.1, rpD_κ z.2))

variable [FiniteDimensional ℝ W]

/-- **The family on the cylinder scale is in the class `IsScFam n` on `V`, for every `n`.** -/
theorem c255_isScFam_T (n : ℕ) :
    IsScFam n W (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) V (c255_T hF C ℓ δ h0 hmono) := by
  refine c255_isScFam_local n fun v₀ hv₀ => ?_
  obtain ⟨r, hr, ρ, hρ, hρV, hBV, hρ1⟩ := c255_exists_bump hF.isOpen hv₀
  have hslice : ∀ p ∈ Metric.ball v₀ r,
      (fun x => c255_Ψρ (φ := φ) C ρ (p, x)) = c255_ψ C φ p := fun p hp => by
    funext y
    simp only [c255_Ψρ, c255_ψ, c255_f, hρ1 p hp, one_mul]
  have hg : tsupport (fun z : W × (ℝ × ℝ) => ρ z.1 * C.χ z.2) ⊆ V ×ˢ O' := by
    refine (closure_minimal (fun z hz => ?_) ((isClosed_tsupport ρ).prod
      (isClosed_tsupport C.χ))).trans (prod_mono hρV C.tsupp_χ)
    have hz' : ρ z.1 * C.χ z.2 ≠ 0 := hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz'),
      subset_tsupport _ (right_ne_zero_of_mul hz')⟩
  have hG : ContDiff ℝ ∞ fun z : W × (ℝ × ℝ) => (ρ z.1 * C.χ z.2) • φ z :=
    c255_contDiff_smul (hF.isOpen.prod hF.isOpen_O')
      ((hρ.comp contDiff_fst).mul (C.smooth_χ.comp contDiff_snd)) hF.smooth hg
  have hyp : rp255_Hyp (c255_Kt C) (Metric.ball v₀ r) (fun z : W × (ℝ × ℝ) => c255_bt C z.2)
      (c255_Ψρ (φ := φ) C ρ) :=
    { isOpen := Metric.isOpen_ball
      smooth_b := (c255_contDiff_bt C).comp contDiff_snd
      supp_b := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (c255_tsupport_bt C h)
      smooth_Ψ := rpD_contDiff_ι.comp
        (hG.comp (contDiff_fst.prodMk (rpD_contDiff_κ.comp contDiff_snd)))
      cond := fun p hp => by
        rw [hslice p hp]
        exact c255_cond hF (hBV hp) }
  refine ⟨Metric.ball v₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr, hBV, _,
    rp255_isScFam (c255_isCompact_Kt C) (c255_Kt_sub C hF.sub_O') ℓ δ h0 hmono n hyp,
    fun p hp => ?_⟩
  change rp255_opSc _ _ ℓ δ h0 hmono (fun x => c255_bt C x) (fun x => c255_Ψρ C ρ (p, x)) = _
  rw [hslice p hp]
  rfl

/-- The family on the restriction spaces is in the class `IsScFam n`. -/
theorem c255_isScFam_TD (n : ℕ) :
    IsScFam n W (rpD_Hon ℓ δ h0 hmono O hO) (rpD_Hon ℓ δ h0 hmono K hK) V
      (c255_TD hF C ℓ δ h0 hmono hO hK) :=
  IsScFam.descend hF.isOpen (rpD_mk ℓ δ h0 hmono O hO) (rpD_mk_surjective ℓ δ h0 hmono O hO)
    (S := fun a => (rpD_mk ℓ δ h0 hmono K hK).comp
      ((c255_T hF C ℓ δ h0 hmono a).comp (ScOperator.id _)))
    (fun _ ha m x => c255_TD_mk hF C ℓ δ h0 hmono hO hK ha m x)
    ((c255_isScFam_T hF C ℓ δ h0 hmono n).sandwich _ _)

end Desc

/-! ## 6. The corollary -/

section Main

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **`H^{ℓ+m}(S, ℝⁿ)`** for a measurable `S ⊆ D`: `n` copies of the restriction space. -/
abbrev c255_Hn (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) (n : ℕ) : ScBanach :=
  finPiSc fun _ : Fin n => rpD_Hon ℓ δ h0 hmono S hS

open Classical in
/-- **The map `Ψ(v, u) = (u ∘ φ_v)|K`** on `V ⊕ H^{ℓ+m}(O(z), ℝⁿ)`, with values in
`H^{ℓ+m}(K, ℝⁿ)` (`0` if the hypotheses do not hold). -/
def c255_Ψ (φ : W × (ℝ × ℝ) → ℝ × ℝ) (V : Set W) (O O' K : Set (ℝ × ℝ)) (hO : MeasurableSet O)
    (hK : MeasurableSet K) (n ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ((ScBanach.const W).prod (c255_Hn ℓ δ h0 hmono O hO n)) 0 →
      (c255_Hn ℓ δ h0 hmono K hK n) 0 :=
  if h : c255_EmbFamily V O O' φ ∧ IsCompact K ∧ K ⊆ O' then
    famMap fun v => rpD_diagOp
      (c255_TD h.1 (c255_cut h.1.isOpen_O' h.2.1 h.2.2) ℓ δ h0 hmono hO hK v)
  else fun _ => 0

variable {V : Set W} {O O' K : Set (ℝ × ℝ)} {φ : W × (ℝ × ℝ) → ℝ × ℝ}

/-- **The corollary after Theorem 2.55** (HWZ, *Applications of Polyfold Theory I*, p. 57), for
embeddings without compact support, in the reading of the module docstring: for a smooth family
`φ_v : O(z') → O(z)`, `v ∈ V`, of embeddings and a compact `K ⊆ O(z')`, the map
`Ψ : V ⊕ H^{ℓ+m}(O(z), ℝⁿ) → H^{ℓ+m}(K, ℝⁿ)`, `Ψ(v, u) = (u ∘ φ_v)|K`, is sc-smooth (the memoir:
`ℓ = 3`).  The second part says what `Ψ` does: for representatives `uᵢ`, `Ψ(v, [u]) = [w]` with
`wᵢ(ι x) = uᵢ(ι(φ_v x))` for a.e. `x ∈ K`. -/
theorem memoir_corollary_2_55 (hF : c255_EmbFamily V O O' φ) (hKc : IsCompact K) (hKO' : K ⊆ O')
    (hO : MeasurableSet O) (hK : MeasurableSet K) (n ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    IsScSmooth (famDom (c255_Hn ℓ δ h0 hmono O hO n) V) (c255_Ψ φ V O O' K hO hK n ℓ δ h0 hmono) ∧
      ∀ v ∈ V, ∀ u : Fin n → (Zs δ h0 hmono ℓ) 0, ∃ w : Fin n → (Zs δ h0 hmono ℓ) 0,
        c255_Ψ φ V O O' K hO hK n ℓ δ h0 hmono (v, fun i => rpD_mk ℓ δ h0 hmono O hO 0 (u i)) =
          (fun i => rpD_mk ℓ δ h0 hmono K hK 0 (w i)) ∧
        ∀ i, ∀ᵐ x ∂(volume.restrict K),
          valCLM _ _ (w i) (rpD_ι x) = valCLM _ _ (u i) (rpD_ι (φ (v, x))) := by
  have h : c255_EmbFamily V O O' φ ∧ IsCompact K ∧ K ⊆ O' := ⟨hF, hKc, hKO'⟩
  set C := c255_cut h.1.isOpen_O' h.2.1 h.2.2
  have e : c255_Ψ φ V O O' K hO hK n ℓ δ h0 hmono =
      famMap fun v => rpD_diagOp (c255_TD hF C ℓ δ h0 hmono hO hK v) := by
    rw [c255_Ψ, dif_pos h]
  rw [e]
  refine ⟨fun k => (rpD_isScFam_diag (c255_isScFam_TD hF C ℓ δ h0 hmono hO hK k)).isSck
    hF.isOpen, fun v hv u => ?_⟩
  refine ⟨fun i => c255_T hF C ℓ δ h0 hmono v 0 (u i), funext fun i => ?_, fun i => ?_⟩
  · exact c255_TD_mk hF C ℓ δ h0 hmono hO hK hv 0 (u i)
  · rw [ae_restrict_iff' hK]
    exact c255_coeFn_T_disc hKO' hv 0 (u i)

end Main

/-! ## 7. A witness without compact support -/

/-- The open unit disc is open. -/
lemma c255_isOpen_intD : IsOpen rpD_intD :=
  isOpen_lt (((continuous_fst).pow 2).add ((continuous_snd).pow 2)) continuous_const

/-- The contraction `φ_v(x) = x/2 + (sin v / 4, 0)`. -/
def c255_shift (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ := (z.2.1 / 2 + Real.sin z.1 / 4, z.2.2 / 2)

lemma c255_contDiff_shift : ContDiff ℝ ∞ c255_shift :=
  (((contDiff_fst.comp contDiff_snd).div_const 2).add
    ((Real.contDiff_sin.comp contDiff_fst).div_const 4)).prodMk
    ((contDiff_snd.comp contDiff_snd).div_const 2)

/-- The inverse of `φ_v` on the plane. -/
def c255_shiftInv (v : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (2 * (y.1 - Real.sin v / 4), 2 * y.2)

lemma c255_shiftInv_left (v : ℝ) :
    Function.LeftInverse (c255_shiftInv v) fun x => c255_shift (v, x) := fun x => by
  obtain ⟨a, b⟩ := x
  simp only [c255_shiftInv, c255_shift]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- **The witness**: `φ_v(x) = x/2 + (sin v / 4, 0)` on the open unit disc, `V = ℝ`. -/
theorem c255_shiftFamily : c255_EmbFamily (univ : Set ℝ) rpD_intD rpD_intD c255_shift where
  isOpen := isOpen_univ
  isOpen_O := c255_isOpen_intD
  isOpen_O' := c255_isOpen_intD
  sub_O := rpD_intD_sub.trans c255_D_sub_band
  sub_O' := rpD_intD_sub.trans c255_D_sub_band
  smooth := c255_contDiff_shift.contDiffOn
  mapsTo v _ x hx := by
    have hx' : x.1 ^ 2 + x.2 ^ 2 < 1 := hx
    change (x.1 / 2 + Real.sin v / 4) ^ 2 + (x.2 / 2) ^ 2 < 1
    nlinarith [Real.sin_sq_le_one v, sq_nonneg (x.1 / 2 - Real.sin v / 4)]
  injOn v _ := (c255_shiftInv_left v).injective.injOn
  det_ne v _ x _ := rp255_det_ne_zero (c255_contDiff_shift.comp
    (contDiff_const.prodMk contDiff_id))
    ((by
      have : ContDiff ℝ ∞ fun y : ℝ × ℝ => (2 * (y.1 - Real.sin v / 4), 2 * y.2) :=
        (contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
          (contDiff_const.mul contDiff_snd)
      exact this) : ContDiff ℝ ∞ (c255_shiftInv v)) (c255_shiftInv_left v) x

/-- **The witness has no compact support**: `φ_0` is not the identity outside any compact subset
of the open unit disc. -/
theorem c255_shift_not_compactSupport :
    ¬ ∃ K₀ : Set (ℝ × ℝ), IsCompact K₀ ∧ K₀ ⊆ rpD_intD ∧
      ∀ x ∈ rpD_intD, x ∉ K₀ → c255_shift (0, x) = x := by
  rintro ⟨K₀, hK₀, hK₀s, hid⟩
  have hf : Continuous fun x : ℝ × ℝ => x.1 ^ 2 + x.2 ^ 2 :=
    ((continuous_fst).pow 2).add ((continuous_snd).pow 2)
  -- a radius `s < 1` beyond which `K₀` has no points
  obtain ⟨s, hs0, hs1, hsK⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ x ∈ K₀, x.1 ^ 2 + x.2 ^ 2 < s ^ 2 := by
    rcases K₀.eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp [he]⟩
    obtain ⟨x₀, hx₀, hmax⟩ := hK₀.exists_isMaxOn hne hf.continuousOn
    have h1 : x₀.1 ^ 2 + x₀.2 ^ 2 < 1 := hK₀s hx₀
    have h0 : 0 ≤ x₀.1 ^ 2 + x₀.2 ^ 2 := by positivity
    refine ⟨(1 + (x₀.1 ^ 2 + x₀.2 ^ 2)) / 2, by linarith, by linarith, fun x hx => ?_⟩
    have := hmax hx
    simp only [mem_ofPred_eq] at this
    nlinarith
  have hp : ((s, 0) : ℝ × ℝ) ∈ rpD_intD := by
    change s ^ 2 + 0 ^ 2 < 1
    nlinarith
  have hpK : ((s, 0) : ℝ × ℝ) ∉ K₀ := fun h => by
    have := hsK _ h
    simp at this
  have := congrArg Prod.fst (hid _ hp hpK)
  simp only [c255_shift, Real.sin_zero, zero_div, add_zero] at this
  linarith

/-- The disc of radius `1/2` is a compact subset of the open unit disc. -/
lemma c255_isCompact_discR : IsCompact (rpD_discR (1 / 2)) := by
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
    (isClosed_le (((continuous_fst).pow 2).add ((continuous_snd).pow 2)) continuous_const)
    (fun x hx => ?_)
  have hx' : x.1 ^ 2 + x.2 ^ 2 ≤ (1 / 2) ^ 2 := hx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

lemma c255_discR_sub_intD : rpD_discR (1 / 2) ⊆ rpD_intD := fun x hx => by
  have hx' : x.1 ^ 2 + x.2 ^ 2 ≤ (1 / 2) ^ 2 := hx
  change x.1 ^ 2 + x.2 ^ 2 < 1
  linarith

/-- The corollary applies to the witness, with `K` the closed disc of radius `1/2`, maps into
`ℝ²`, `ℓ = 3` and the weights `δ_m = m`. -/
example : IsScSmooth (famDom (c255_Hn 3 (fun m : ℕ => (m : ℝ)) (Nat.cast_nonneg 0)
    Nat.strictMono_cast rpD_intD c255_isOpen_intD.measurableSet 2) (univ : Set ℝ))
    (c255_Ψ c255_shift univ rpD_intD rpD_intD (rpD_discR (1 / 2))
      c255_isOpen_intD.measurableSet (rpD_measurableSet_discR (1 / 2)) 2 3
      (fun m : ℕ => (m : ℝ)) (Nat.cast_nonneg 0) Nat.strictMono_cast) :=
  (memoir_corollary_2_55 c255_shiftFamily c255_isCompact_discR c255_discR_sub_intD _ _ 2 3 _ _
    _).1

end GWMemoir.Cor255
